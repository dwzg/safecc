#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Mutation check: would the proofs, and would the tests, notice a bug?

Each mutant of scripts/mutants.txt is one deliberate bug, planted in a copy
of the repository; the checkout is never touched. There are three kinds:

  elaborator  a bug in the elaborator (safecc/Front/Elab)
  backend     a bug in the compiler: its passes, the encoder, the ELF writer,
              the 64-bit integers on RV32, the floating-point functions, and
              the @[csimp] twins that the compiled compiler runs
  spec        a bug in the specification, and the same one in the elaborator
              or the compiler where they have a definition of their own. No
              theorem says that the specification is the standard, so only a
              test can notice such a bug for certain.

For each mutant, two questions:

  proofs  The library is built (`lake build safecc_lib`) up to the first
          module that fails.
            caught    a theorem fails, or a proof inside a definition: the
                      definitions alone do type-check, which the build for
                      the tests shows
            SURVIVED  everything builds
  tests   The compiler is built from the definitions alone, without checking
          the proofs (Lean's option debug.byAsSorry; where an elaborated
          statement needs its proof, the proof is replaced by `sorry`). Each
          suite then runs on it: `caught` at its first failure, or `missed`.

A mutant of the elaborator or the back end that the proofs miss is a gap in
the theorems. A mutant that the tests miss is a gap in the tests. Report
both; never hide one by removing the mutant. For a mutant that the tests
miss, the script also counts the executables of the test programs that it
changes (`0/N`: the tests could not see it, as it does nothing there; else
the code differs, and no test looks where). `invalid` means that the
mutant does not apply (the code changed: update it) or does not type-check, or
that a run ended without telling a failure, as one that was killed.

The suite `goals` is for the specifications of the preprocessor, of the tokens and of
the scopes, which the compiler does not contain: examples of the standard, stated
and proved about them (safecc_tests/Macros.lean, Directives.lean, Files.lean,
Scopes.lean, Refused.lean, Phase7.lean). Theorems that the mutant breaks are assumed there.

A mutant that is caught shows less than one that survives: the proofs also
fail to build after many changes that would be correct.

Usage: scripts/check-mutants.sh [OPTION ...] [MUTANT ...]
  MUTANT          run only these (default: all)
  --kind KIND     run only the mutants of this kind
  --list          print the mutants
  --check         only check that every mutant applies
  --proofs        only build the proofs
  --tests         only run the tests
  --setup         only prepare the two trees that the mutants are copied from
  --baseline      run the tests without a mutant: they must all pass. --record asks for it, in the
                  same scratch directory: a suite that fails on the machine anyway catches nothing
  --record FILE   put the results into FILE (paper/data/mutants.tsv), in the
                  place of those of the same mutants; with --proofs or
                  --tests, the other half of a result stays as it is
  --keep          keep the copies

Environment:
  MUTANT_DIR      the scratch directory. Its trees `proofs` and `tests` are
                  used again if they are there and made from the same commit.
  MUTANT_LIMIT    the seconds after which a suite is stopped, which is no result (7200)
  MUTANT_SUITES   the test suites to run (default: by the kind, see SUITES)

The tests need qemu-riscv64 and qemu-riscv32 in the path. A run of all takes many hours, one build at a time. Not part of ci.sh, but
for --check. The exit status is 1 if a mutant is invalid, or one of the
elaborator or the back end survived the proofs.
"""
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIST = ROOT / "scripts/mutants.txt"
KINDS = ["elaborator", "backend", "spec"]
ALL = {
    # `lake test`, but for the modules that do not build without the proofs
    "unit": "lake build $(cat unit.modules)",
    "static": "scripts/difftest-static.sh",
    "volatile": "lake build safecc && scripts/volatile-accesses.py",
    "run": "scripts/difftest-run.sh",
    "random": "scripts/difftest-random.sh 0 40",
    "heldout": "scripts/difftest-heldout.sh",
    # programs that take the evaluator longer than the limit are not compared
    "surface": "SURFACE_LIMIT=${SURFACE_LIMIT:-10} SURFACE_JOBS=${SURFACE_JOBS:-2} scripts/difftest-surface.sh",
}
# The examples of the standard as theorems about the specification of the
# preprocessor. They are proved, so this suite runs with the proofs, but for
# those that the mutant breaks.
GOALS = "safecc_tests.Macros safecc_tests.Directives safecc_tests.Files safecc_tests.Scopes safecc_tests.Refused safecc_tests.Phase7"
# The back end has no part in `static` and `surface`.
SUITES = {"backend": ["unit", "volatile", "run", "random", "heldout"], "elaborator": list(ALL), "spec": list(ALL)}
# Seconds after which a suite counts as failed: a mutant may make a compiled
# program run for ever, which a test notices by not ending. Without a mutant
# the slowest suite took 13 minutes on a busy machine.
LIMIT = int(os.environ.get("MUTANT_LIMIT", "7200"))
COLUMNS = ["mutant", "kind", "proofs", "where", "proof s", "tests", "first", "test s", "changed"]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                  r"(theorem|lemma|def|instance|abbrev|structure|inductive|example)\b\s*([^\s:({\[]*)")


class Mutant:
    def __init__(self, name):
        self.name, self.kind, self.what, self.follow, self.suites, self.edits = name, "", "", "", "", []


def parse(path):
    out = []
    for n, line in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
        if line.startswith("#") or not line.strip():
            continue
        if line[0] in "-+":
            out[-1].edits[-1][1 if line[0] == "-" else 2].append(line[1:])
            continue
        key, _, rest = line.partition(" ")
        if key == "mutant":
            out.append(Mutant(rest))
        elif key in ("kind", "what", "follow", "suites"):
            setattr(out[-1], key, rest)
        elif key == "edit":
            out[-1].edits.append((rest, [], []))
        else:
            sys.exit(f"{path}:{n}: unknown line")
    for m in out:
        if m.kind not in KINDS or not m.what or not m.edits:
            sys.exit(f"{path}: the mutant {m.name} has no kind, text or edit")
    if len({m.name for m in out}) != len(out):
        sys.exit(f"{path}: two mutants have one name")
    return out


def apply(m, tree):
    """Plant m in the tree; what is wrong with it, or None."""
    for file, old, new in m.edits:
        p = tree / file
        text = "\n" + p.read_text(encoding="utf-8")
        o, w = "\n" + "\n".join(old) + "\n", "\n" + "\n".join(new) + "\n"
        if text.count(o) != 1:
            return f"{file}: the old lines occur {text.count(o)} times"
        p.write_text(text.replace(o, w)[1:], encoding="utf-8")
    return None


def fits(m):
    """What is wrong with m in this checkout, or None."""
    with tempfile.TemporaryDirectory() as d:
        for file in {e[0] for e in m.edits}:
            (Path(d) / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / file, Path(d) / file)
        return apply(m, Path(d))


def clone(src, dst):
    if dst.exists():
        shutil.rmtree(dst)
    how = ["cp", "-c", "-R"] if sys.platform == "darwin" else ["cp", "-R", "--reflink=auto"]
    if subprocess.run(how + [str(src), str(dst)], stderr=subprocess.DEVNULL).returncode != 0:
        if dst.exists():
            shutil.rmtree(dst)
        subprocess.run(["cp", "-R", str(src), str(dst)], check=True)


def run(cmd, cwd, log, stop, limit=None):
    """Run the shell command in its own process group, and stop that group at
    the first line that matches `stop`. The exit status (None if stopped, or
    after `limit` seconds) and the seconds."""
    start = time.time()
    with open(log, "wb") as f, open(log, "rb") as new:
        p = subprocess.Popen(cmd, cwd=cwd, shell=True, stdout=f, stderr=subprocess.STDOUT,
                             stdin=subprocess.DEVNULL, start_new_session=True)
        last = b""  # the line that is not finished yet
        while p.poll() is None:
            time.sleep(1)
            text = last + new.read()
            last = text[text.rfind(b"\n") + 1:]
            if re.search(stop, text.decode(errors="replace"), re.M) or \
                    (limit and time.time() - start > limit):
                time.sleep(1)
                if p.poll() is None:
                    os.killpg(p.pid, signal.SIGTERM)
                    p.wait()
                    return None, round(time.time() - start)
    return p.returncode, round(time.time() - start)


ERR = r"^error: (\S+\.lean):(\d+):"


class NoResult(Exception):
    """A run that ended without telling a failure, as one that was killed: it
    shows nothing about the mutant, and is neither `caught` nor `missed`."""


def killed(code):
    """Whether a signal ended the command, or one that its shell ran"""
    return code is not None and (code < 0 or code > 128)


def build(targets, tree, log, stop, scratch):
    """`lake build` in the tree, one at a time for each scratch directory:
    the proofs and the tests of the mutants may run side by side."""
    with open(scratch / "build.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return run(f"lake build {targets}", tree, log, stop)


def find(lines, line):
    """The index of the first line of the declaration that the line is in, or
    None. Lean may name the line of its doc comment, above it."""
    at = min(int(line), len(lines)) - 1
    if lines[at].startswith("/--"):
        for i in range(at, len(lines)):
            if DECL.match(lines[i]):
                return i
    for i in range(at, -1, -1):
        if DECL.match(lines[i]):
            return i
    return None


def declaration(tree, file, line):
    """The kind and the name of the declaration that the line is in."""
    lines = (tree / file).read_text(encoding="utf-8").split("\n")
    i = find(lines, line)
    return DECL.match(lines[i]).groups() if i is not None else ("?", "?")


def unprove(tree, file, line):
    """Replace the proof of the theorem at the line by `sorry`."""
    p = tree / file
    lines = p.read_text(encoding="utf-8").split("\n")
    i = find(lines, line)
    if i is None or DECL.match(lines[i]).group(1) not in ("theorem", "lemma"):
        return False
    j = i + 1
    while j < len(lines) and (lines[j] == "" or lines[j][0] in " \t"):
        j += 1
    body, depth, k = "\n".join(lines[i:j]), 0, 0
    while k < len(body):
        if body.startswith("--", k):
            k = body.find("\n", k)
            if k < 0:
                return False
        if body[k] in "([{⟨":
            depth += 1
        elif body[k] in ")]}⟩":
            depth -= 1
        elif depth == 0 and (body.startswith(":=", k) or body.startswith("\n  | ", k)):
            lines[i:j] = (body[:k].rstrip() + " := by sorry\n").split("\n")
            p.write_text("\n".join(lines), encoding="utf-8")
            return True
        k += 1
    return False


def build_definitions(tree, scratch):
    """Build the compiler and the test drivers without the proofs; the first
    error that is not in the proof of a theorem, or None."""
    log = tree / "definitions.log"
    for _ in range(12):
        code, _ = build("safecc difftest-run difftest-static", tree, log, r"(?!)", scratch)
        if code == 0:
            return None
        text = log.read_text(errors="replace")
        # the last error of a file first, so that the lines stay right
        errors = sorted(set(re.findall(ERR, text, re.M)), key=lambda e: (e[0], -int(e[1])))
        if not errors:
            return "the build fails without an error in a module"
        done = set()
        for file, line in errors:
            d = declaration(tree, file, line)
            if (file, d) in done:
                continue
            done.add((file, d))
            if not unprove(tree, file, line):
                return f"{file}:{line}: {d[0]} {d[1]}"
    return "too many rounds"


def setup(scratch):
    """The two trees that the mutants are copied from."""
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    for name in ("proofs", "tests"):
        tree = scratch / name
        stamp = tree / "mutants.commit"
        if stamp.exists() and stamp.read_text() == commit:
            continue
        print(f"mutants: preparing {tree}", flush=True)
        if tree.exists():
            shutil.rmtree(tree)
        tree.mkdir(parents=True)
        subprocess.run(f"git archive HEAD | tar -x -C '{tree}'", cwd=ROOT, shell=True, check=True)
        if name == "proofs":
            if (ROOT / ".lake").exists():
                clone(ROOT / ".lake", tree / ".lake")
            code, _ = build("safecc_lib", tree, scratch / "proofs.log", r"(?!)", scratch)
            if code != 0:
                sys.exit("mutants: the library does not build without a mutant")
        else:
            toml = tree / "lakefile.toml"
            opt = "relaxedAutoImplicit = false\n"
            toml.write_text(toml.read_text().replace(opt, opt + "debug.byAsSorry = true\n", 1))
            bad = build_definitions(tree, scratch)
            if bad:
                sys.exit(f"mutants: the definitions do not build without a mutant: {bad}")
            unit_modules(tree, scratch)
        stamp.write_text(commit)


def unit_modules(tree, scratch):
    """The modules of unit tests that build in the tree of the definitions,
    written to unit.modules. (An `example` or `theorem` with a proof by a
    tactic says nothing there; `#guard` and `#eval` do.)"""
    names = sorted(p.stem for p in (tree / "safecc_tests").glob("*.lean"))
    log = scratch / "unit.log"
    build(" ".join("safecc_tests." + n for n in names), tree, log, r"(?!)", scratch)
    bad = {Path(e[0]).stem for e in re.findall(ERR, log.read_text(errors="replace"), re.M)}
    # and those that import one of them
    uses = {n: set(re.findall(r"^import safecc_tests\.(\w+)", (tree / f"safecc_tests/{n}.lean").read_text(encoding="utf-8"), re.M))
            for n in names}
    while more := {n for n in names if n not in bad and uses[n] & bad}:
        bad |= more
    print(f"mutants: unit tests left out, as they need the proofs: {' '.join(sorted(bad)) or 'none'}", flush=True)
    (tree / "unit.modules").write_text(" ".join("safecc_tests." + n for n in names if n not in bad))
    # a test that fails without a mutant would seem to catch each of them
    if build("$(cat unit.modules)", tree, log, r"(?!)", scratch)[0] != 0:
        sys.exit(f"mutants: the unit tests fail without a mutant: {log}")


def plant(m, scratch, base):
    """A copy of the base tree with the mutant; the tree, and what is wrong."""
    tree = scratch / f"{m.name}.{base}"
    clone(scratch / base, tree)
    bad = apply(m, tree)
    # the evaluator of the semantics is written from its text
    if bad is None and any(e[0].startswith("safecc/Front/Sem/") for e in m.edits):
        if subprocess.run(["scripts/gen-fast.py"], cwd=tree).returncode != 0:
            bad = "gen-fast.py fails"
    return tree, bad


def check_proofs(m, scratch):
    """(verdict, where, seconds)"""
    tree, bad = plant(m, scratch, "proofs")
    if bad:
        return "invalid", bad, 0
    log = scratch / f"{m.name}.proofs.log"
    code, secs = build("safecc_lib", tree, log, ERR, scratch)
    if code == 0:
        return "SURVIVED", "-", secs
    e = re.search(ERR, log.read_text(errors="replace"), re.M)
    if not e or killed(code):
        return "invalid", f"the build fails without an error in a module (exit {code})", secs
    kind, name = declaration(tree, e.group(1), e.group(2))
    return ("caught" if kind in ("theorem", "lemma") else "definition"), f"{e.group(1)}:{name}", secs


def check_tests(tree, suites, scratch, name):
    """The suites that fail, the first failure, and the seconds"""
    caught, first, total = [], "-", 0
    for s in suites:
        log = scratch / f"{name}.{s}.log"
        stop = r"\bFAIL\b|" + ERR
        code, secs = run(ALL[s], tree, log, stop, limit=LIMIT)
        total += secs
        if code == 0:
            continue
        text = log.read_text(errors="replace")
        # `run` stops a suite at its first failure, too, which is a result
        if code is None and not re.search(stop, text, re.M):
            # on a machine with other work this says nothing of the mutant; a program that does
            # not end is a failure of the suite itself, which has limits of its own
            raise NoResult(f"{s}: no end after {secs} s")
        # lake says these two also of a Lean that was killed; and a message of
        # safecc, for a program that it has to take, ends a script by itself
        hit = re.search(r"^.*\bFAIL\b.*$", text, re.M) or \
            re.search(r"^(?!error: (?:build failed|.*exited with code)).*error.*$", text, re.M) or \
            re.search(r"^safecc: .*(?=\s*\Z)", text, re.M)
        if killed(code) or not hit:
            raise NoResult(f"{s}: exit {code} without a failure")
        caught.append(s)
        if first == "-":
            first = s + ": " + hit.group(0)
            # without the names of scratch directories
            first = re.sub(r"\S*/tmp\.\w+/", "", first.replace(str(tree) + "/", ""))
            first = re.sub(r"\s+", " ", re.sub(r": error: (\S+?:\d+):0: Expression.*", r": \1", first))[:160]
    return caught, first, total


def check_goals(m, scratch):
    """As check_tests, for the suite `goals`"""
    tree, bad = plant(m, scratch, "proofs")
    if bad:
        return [], bad, 0
    log, total, out = scratch / f"{m.name}.goals.log", 0, None
    for _ in range(20):
        code, secs = build(GOALS, tree, log, r"(?!)", scratch)
        total += secs
        if code == 0:
            out = [], "-", total
            break
        if killed(code):
            raise NoResult(f"goals: exit {code}")
        # the last error of a file first, so that the lines stay right
        errors = sorted(set(re.findall(ERR, log.read_text(errors="replace"), re.M)), key=lambda e: (e[0], -int(e[1])))
        lib = [e for e in errors if not e[0].startswith("safecc_tests/")]
        if errors and not lib:
            out = ["goals"], "goals: " + ":".join(errors[-1][:2]), total
            break
        done = set()
        # the declarations before any proof is taken out, which moves the lines
        for file, line, d in [(f, n, declaration(tree, f, n)) for f, n in lib]:
            if (file, d) not in done and not unprove(tree, file, line):
                out = ["goals"], f"goals: {file}:{line}: {d[0]} {d[1]}", total
                break
            done.add((file, d))
        if not errors:
            raise NoResult(f"goals: exit {code} without an error in a module")
        if out:
            break
    shutil.rmtree(tree, ignore_errors=True)
    return out or (["goals"], "goals: does not build", total)


def changed(tree, scratch):
    """How many executables of the test programs are not those of the compiler
    without a mutant, of how many: `n/N`."""
    def digests(where):
        out, elf = {}, scratch / f"{where.name}.elf"
        for d in ("tests/Run", "tests/Run/ordinary", "tests/Heldout", "tests/Heldout2", "tests/Heldout3"):
            for f in sorted((where / d).glob("*.c")):
                for t in ("rv64", "rv32"):
                    elf.unlink(missing_ok=True)
                    subprocess.run([".lake/build/bin/safecc", str(f.relative_to(where)), "-o", str(elf),
                                    "--target", t], cwd=where, capture_output=True, stdin=subprocess.DEVNULL)
                    out[f"{f.relative_to(where)} {t}"] = \
                        hashlib.sha256(elf.read_bytes()).hexdigest() if elf.exists() else "rejected"
        elf.unlink(missing_ok=True)
        return out
    base = scratch / "tests" / "digests.json"
    if not base.exists():
        base.write_text(json.dumps(digests(scratch / "tests")))
    want, got = json.loads(base.read_text()), digests(tree)
    return f"{sum(want[k] != got[k] for k in want)}/{len(want)}"


def record(path, rows, commit):
    """Put the rows into the table, in the order of the list of mutants."""
    head, old = [], {}
    if path.exists():
        for line in path.read_text(encoding="utf-8").split("\n"):
            if line.startswith("#@") or line.startswith("# mutant\t") or not line:
                continue
            if line.startswith("#"):
                head.append(line)
            else:
                old[line.split("\t")[0]] = line
    for new in rows:
        new = [str(x) for x in new]
        was = old.get(new[0], "").split("\t")
        # a run of the proofs alone keeps what is known of the tests, and conversely
        if len(was) == len(new):
            new[2:5] = was[2:5] if new[2] == "-" else new[2:5]
            new[5:] = was[5:] if new[5] == "-" else new[5:]
        old[new[0]] = "\t".join(new)
    order = [m.name for m in parse(LIST)]
    body = [old[n] for n in order if n in old]
    path.write_text("\n".join(
        head + [f"#@ {commit}\t{time.strftime('%Y-%m-%d')}", "# " + "\t".join(COLUMNS)] + body) + "\n",
        encoding="utf-8")


def main():
    args, names, opts = sys.argv[1:], [], {}
    while args:
        a = args.pop(0)
        if a in ("--kind", "--record"):
            if not args:
                sys.exit(f"{a} needs a value")
            opts[a] = args.pop(0)
        elif a in ("--list", "--check", "--proofs", "--tests", "--setup", "--baseline", "--keep"):
            opts[a] = True
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        elif a.startswith("-"):
            sys.exit(f"unknown option {a}")
        else:
            names.append(a)
    mutants = parse(LIST)
    for n in names:
        if n not in {m.name for m in mutants}:
            sys.exit(f"unknown mutant {n}")
    if opts.get("--kind", KINDS[0]) not in KINDS:
        sys.exit(f"unknown kind {opts['--kind']}")
    mutants = [m for m in mutants if (not names or m.name in names) and opts.get("--kind", m.kind) == m.kind]
    if "--list" in opts:
        for m in mutants:
            print(f"{m.name}: {m.kind}: {m.what}")
        return 0
    bad = [(m.name, fits(m)) for m in mutants]
    bad = [b for b in bad if b[1]]
    for n, why in bad:
        print(f"{n}: invalid: {why}")
    if "--check" in opts or bad:
        if not bad:
            print(f"mutants ok   {len(mutants)} mutants apply")
        return 1 if bad else 0

    # without QEMU the suites do not run what the mutant compiles, and pass
    if "--proofs" not in opts and "--setup" not in opts:
        for q in ("qemu-riscv64", "qemu-riscv32"):
            if not shutil.which(q):
                sys.exit(f"mutants: {q} is not in PATH: the tests would miss what they can catch (use --proofs)")

    given = os.environ.get("MUTANT_DIR")
    scratch = Path(given if given else tempfile.mkdtemp()).resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    print(f"mutants: scratch directory {scratch}", flush=True)
    setup(scratch)
    if "--setup" in opts:
        return 0
    env = os.environ.get("MUTANT_SUITES")

    def suites_of(m):
        return env.split() if env else m.suites.split() if m.suites else SUITES[m.kind]
    if "--baseline" in opts:
        caught, first, secs = check_tests(scratch / "tests", env.split() if env else list(ALL), scratch, "baseline")
        print(f"baseline: {'fails: ' + first if caught else 'every suite passes'} ({secs} s)")
        if not caught:
            note = scratch / "tests" / "baseline.json"
            old = json.loads(note.read_text()) if note.exists() else []
            note.write_text(json.dumps(sorted({*old, *(env.split() if env else ALL)})))
        return 1 if caught else 0

    # a suite that fails without a mutant, for a reason of the machine, would catch every one
    if "--record" in opts and "--proofs" not in opts:
        note = scratch / "tests" / "baseline.json"
        passed = set(json.loads(note.read_text())) if note.exists() else set()
        need = {x for m in mutants for x in suites_of(m)} - {"goals"} - passed
        if need:
            sys.exit(f"mutants: --record needs suites that pass without a mutant: run --baseline first "
                     f"(MUTANT_SUITES='{' '.join(sorted(need))}')")

    commit = (scratch / "proofs/mutants.commit").read_text()[:7]
    rows, status = [], 0

    def check(m, made):
        """The row of the mutant; `made` gets the kinds of trees that it leaves."""
        verdict, where, psecs, tests, first, tsecs, diff = ["-"] * 7
        if "--tests" not in opts:
            made.append("proofs")
            verdict, where, psecs = check_proofs(m, scratch)
        suites = [s for s in suites_of(m) if s != "goals"]
        if "--proofs" not in opts and "goals" in suites_of(m):
            caught, first, tsecs = check_goals(m, scratch)
            tests = ",".join(caught) or "missed"
        if ("--proofs" not in opts and suites) or verdict == "definition":
            made.append("tests")
            tree, wrong = plant(m, scratch, "tests")
            wrong = wrong or build_definitions(tree, scratch)
            if wrong:
                verdict, where = "invalid", wrong
            else:
                if verdict == "definition":
                    verdict = "caught"
                if "--proofs" not in opts:
                    before, first0, secs0 = ([tests] if tests == "goals" else []), first, tsecs
                    caught, first, tsecs = check_tests(tree, suites, scratch, m.name)
                    caught = before + caught
                    if before:
                        first = first0
                    if secs0 != "-":
                        tsecs += secs0
                    tests = ",".join(caught) or "missed"
                    if not caught:
                        diff = changed(tree, scratch)
        return verdict, where, psecs, tests, first, tsecs, diff

    for m in mutants:
        made = []
        try:
            verdict, where, psecs, tests, first, tsecs, diff = check(m, made)
        except NoResult as e:
            verdict, where, psecs, tests, first, tsecs, diff = "invalid", str(e), *["-"] * 5
        if verdict == "invalid" or (verdict == "SURVIVED" and m.kind != "spec"):
            status = 1
        rows.append([m.name, m.kind, verdict.lower(), where, psecs, tests, first, tsecs, diff])
        print("\t".join(str(x) for x in rows[-1]), flush=True)
        if "--record" in opts:
            record(Path(opts["--record"]), rows, commit)
        if "--keep" not in opts:
            # those of this run: another one may work on the other tree
            for base in made:
                shutil.rmtree(scratch / f"{m.name}.{base}", ignore_errors=True)
    if not given and "--keep" not in opts:
        shutil.rmtree(scratch, ignore_errors=True)
    return status


if __name__ == "__main__":
    sys.exit(main())
