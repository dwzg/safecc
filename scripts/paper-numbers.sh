#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Generates paper/generated/numbers.tex (one \newcommand per number the
# paper quotes) and paper/generated/fragment.tex (the table of test
# programs inside the proved fragment). The paper quotes no number that
# is not here. The generated files are committed, so that the paper
# builds without Lean; run this script again before publishing.
#
# Needs the Lean build: it builds and runs `lake exe paper-fragment`
# (paper/tools/Fragment.lean), which checks the computable hypotheses of
# elabUnit_compile_exit on each program of tests/Run.
#
# Usage: scripts/paper-numbers.sh
set -euo pipefail
cd "$(dirname "$0")/.."

out=paper/generated
mkdir -p "$out"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo "paper-numbers: building the fragment tool" >&2
lake build paper-fragment >/dev/null
git ls-files 'tests/Run/*.c' 'tests/Run/**/*.c' | sort -u >"$tmp/run.txt"
echo "paper-numbers: checking $(wc -l <"$tmp/run.txt" | tr -d ' ') programs of tests/Run" >&2
# shellcheck disable=SC2046
.lake/build/bin/paper-fragment $(cat "$tmp/run.txt") >"$tmp/fragment.tsv"
# shellcheck disable=SC2046
.lake/build/bin/paper-fragment --rv32 $(cat "$tmp/run.txt") >"$tmp/fragment32.tsv"
# Why each program is outside the fragment: the first hypothesis that
# fails and, for lunit, the first construct the surface semantics rejects
# (paper/tools/Why.lean, a diagnostic twin of lunit; not verified).
# shellcheck disable=SC2046
.lake/build/bin/paper-fragment --why $(cat "$tmp/run.txt") >"$tmp/why.tsv"

scripts/check-mutants.sh --list >"$tmp/mutants-list.txt"

# The program of the overview: the fragment check, what the interpreter
# returns, and the size of its executable.
lake build safecc >/dev/null

# The programs of tests/Run/safe that return and those that a check ends
# (trap), and what `safecc --profile` says of each: the hypothesis of
# Safe.driver_compileSafe_src on the inserted checks (Front.Guard.relProgram).
for t in rv64 rv32; do
  for f in tests/Run/safe/*.c tests/Run/safe/recursive/*.c tests/Run/safe/trap/*.c; do
    git ls-files --error-unmatch "$f" >/dev/null 2>&1 || continue
    set +e; .lake/build/bin/safecc --profile "$f" --target "$t" >"$tmp/profile.txt" 2>&1; set -e
    case "$(cat "$tmp/profile.txt")" in
      *"checks: each fires only"*) v=sure ;;
      *"checks: one may fire"*) v=loose ;;
      *"a limit or a fault of safecc"*) v=unrelated ;;
      *) v=outside ;;
    esac
    printf '%s\t%s\t%s\n' "$t" "$f" "$v"
  done
done >"$tmp/guards.tsv"

# The held-out programs that are in the safe profile. They were written
# without knowledge of it, so this says how far the profile is from the C that
# people write; the programs of tests/Run/safe were written for it.
for f in tests/Heldout/*.c tests/Heldout2/*.c; do
  if .lake/build/bin/safecc --profile "$f" >/dev/null 2>&1; then echo "$f"; fi
done >"$tmp/held-safe.txt"

ex=paper/examples/overview.c
.lake/build/bin/paper-fragment "$ex" >"$tmp/ex-fragment.tsv"
set +e; .lake/build/bin/safecc --run "$ex"; echo $? >"$tmp/ex-run.txt"; set -e
.lake/build/bin/safecc "$ex" -o "$tmp/ex.elf"
wc -c <"$tmp/ex.elf" | tr -d ' ' >"$tmp/ex-size.txt"
.lake/build/bin/safecc "$ex" -o "$tmp/ex32.elf" --target rv32
wc -c <"$tmp/ex32.elf" | tr -d ' ' >"$tmp/ex32-size.txt"

python3 - "$tmp" "$out" <<'PY'
import os, re, subprocess, sys
tmp, out = sys.argv[1], sys.argv[2]

def git(*a):
    return subprocess.run(["git", *a], check=True, capture_output=True, text=True).stdout

files = git("ls-files").split("\n")
files = [f for f in files if f]

def code_lines(path):
    """Lines of Lean that are neither blank nor only comment (line
    comments `--`, nested block comments `/- -/`, doc comments
    included). String literals are skipped so that `--` in a string is
    not a comment."""
    n = 0
    depth = 0
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            i, code = 0, False
            L = len(line)
            while i < L:
                c = line[i]
                two = line[i:i+2]
                if depth > 0:
                    if two == "/-": depth += 1; i += 2; continue
                    if two == "-/": depth -= 1; i += 2; continue
                    i += 1; continue
                if two == "/-": depth += 1; i += 2; continue
                if two == "--": break
                if c == '"':
                    code = True; i += 1
                    while i < L and line[i] != '"':
                        i += 2 if line[i] == "\\" else 1
                    i += 1; continue
                if not c.isspace(): code = True
                i += 1
            if code: n += 1
    return n

thm_re = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|nonrec|noncomputable)\s+)*(theorem|lemma)\s")
def theorems(path):
    with open(path, encoding="utf-8") as fh:
        return sum(1 for l in fh if thm_re.match(l))

lean = [f for f in files if f.endswith(".lean")]
def group(prefix):
    fs = [f for f in lean if f.startswith(prefix)]
    return len(fs), sum(code_lines(f) for f in fs), sum(theorems(f) for f in fs)

macros = []
def m(name, val):
    assert re.fullmatch(r"[A-Za-z]+", name), name
    macros.append((name, val))

def fmt(n):
    s = f"{n:,}"
    return s.replace(",", "{,}")

comps = [
    ("C", "safecc/C/"), ("Compiler", "safecc/Compiler/"), ("Rv", "safecc/Rv/"),
    ("Front", "safecc/Front/"), ("Sem", "safecc/Front/Sem/"), ("Elab", "safecc/Front/Elab/"),
    ("Safe", "safecc/Safe/"), ("Lib", "safecc/"), ("Tests", "safecc_tests/"),
    ("Bridge", "bridge/SailBridge"), ("Lint", "Lint/"),
]
for name, prefix in comps:
    nf, nl, nt = group(prefix)
    m(f"files{name}", fmt(nf)); m(f"lines{name}", fmt(nl)); m(f"thms{name}", fmt(nt))
# Rounded to thousands, for prose.
for name, prefix in comps:
    nl = group(prefix)[1]
    m(f"klines{name}", f"{nl/1000:.1f}k")
m("klinesLibRound", str(round(group("safecc/")[1] / 1000)))

# Test programs per directory of tests/ (C files).
cfiles = [f for f in files if f.startswith("tests/") and f.endswith(".c")]
dirs = {}
for f in cfiles:
    d = f.split("/")[1]
    dirs[d] = dirs.get(d, 0) + 1
for d, n in sorted(dirs.items()):
    m("tests" + d.replace("2", "Two").replace("3", "Three"), fmt(n))  # no digits in a macro
m("testsAll", fmt(len(cfiles)))
guards = 0
for f in lean:
    if f.startswith("safecc_tests/"):
        with open(f, encoding="utf-8") as fh:
            guards += sum(1 for l in fh if l.lstrip().startswith("#guard"))
m("guardsTests", fmt(guards))

# What the inserted checks of the safe profile have to do with the source, per
# target, for the programs that return (Ret) and those that a check ends (Trap).
# Covered: related, and in the fragment of the surface semantics.
in_frag = set()
for tg, name in (("rv64", "fragment.tsv"), ("rv32", "fragment32.tsv")):
    with open(os.path.join(tmp, name), encoding="utf-8") as fh:
        for l in fh:
            c = l.rstrip("\n").split("\t")
            if all(int(x) for x in c[1:7]):
                in_frag.add((tg, c[0]))
guard = {}
with open(os.path.join(tmp, "guards.tsv"), encoding="utf-8") as fh:
    for l in fh:
        tg, f, v = l.rstrip("\n").split("\t")
        guard[tg, f] = v
for tg, tn in (("rv64", ""), ("rv32", "RvThree")):
    for kn, trap in (("Ret", False), ("Trap", True)):
        vs = [(f, v) for (g, f), v in guard.items() if g == tg and ("/trap/" in f) == trap and v != "outside"]
        m(f"guard{kn}All{tn}", str(len(vs)))
        m(f"guard{kn}Related{tn}", str(sum(v in ("sure", "loose") for _, v in vs)))
        m(f"guard{kn}Sure{tn}", str(sum(v == "sure" for _, v in vs)))
        m(f"guard{kn}Covered{tn}", str(sum(v in ("sure", "loose") and (tg, f) in in_frag for f, v in vs)))

# The statement lock.
kinds = {"theorem": 0, "def": 0, "type": 0}
with open("docs/statements.lock", encoding="utf-8") as fh:
    for l in fh:
        if l.startswith("kind: "):
            k = l.split()[1]; kinds[k] = kinds.get(k, 0) + 1
m("lockedAll", str(sum(kinds.values())))
m("lockedThms", str(kinds["theorem"]))
with open("docs/statements-under.lock", encoding="utf-8") as fh:
    m("lockedUnder", fmt(sum(1 for l in fh if not l.startswith("#"))))
lock_commits = [l for l in git("log", "--format=%h", "--", "docs/statements.lock").split() if l]
m("lockChanges", str(len(lock_commits) - 1))  # rewrites after the first
m("lockedDefs", str(kinds.get("def", 0) + kinds.get("type", 0)))

# Planted faults of the linter and of the statement lock.
src = open("scripts/check-lint-fixtures.sh", encoding="utf-8").read()
arr = re.search(r"expected=\(\s*(.*?)\)", src, re.S).group(1).split()
m("lintFaults", str(len(arr)))
src = open("scripts/check-statements-fixtures.sh", encoding="utf-8").read()
arr = re.search(r"expected=\(\s*(.*?)\n\)", src, re.S).group(1)
want = re.search(r'^want="(.*)"$', src, re.M).group(1).split()  # under the statements
m("lockFaults", str(len(re.findall(r'^\s*"', arr, re.M)) + len(want)))

# Mutants: the list is the script's; the results are recorded.
names = [l.split(":")[0] for l in open(f"{tmp}/mutants-list.txt") if l.strip()]
res, mcommit, mdate = {}, "", ""
for l in open("paper/data/mutants.tsv", encoding="utf-8"):
    if l.startswith("#@"):
        mcommit, mdate = l[2:].split()
    elif l.strip() and not l.startswith("#"):
        # name, kind, proofs, where, seconds, tests, first, seconds, changed
        r = l.rstrip("\n").split("\t")
        if len(r) != 9 or r[2] not in ("caught", "survived") or r[5] == "-":
            sys.exit(f"paper-numbers: paper/data/mutants.tsv: no result in {l!r}")
        res[r[0]] = r
if sorted(res) != sorted(names):
    sys.exit(f"paper-numbers: paper/data/mutants.tsv does not match scripts/check-mutants.sh --list: {sorted(res)} vs {sorted(names)}")
# of each kind: how many, and how many the proofs and the tests caught
for pre, kind in (("mutants", "elaborator"), ("mutantsBack", "backend"), ("mutantsSpec", "spec")):
    of = [r for r in res.values() if r[1] == kind]
    m(pre + "All", str(len(of)))
    m(pre + "Caught", str(sum(r[2] == "caught" for r in of)))
    m(pre + "Survived", str(sum(r[2] == "survived" for r in of)))
    m(pre + "Tested", str(sum(r[5] != "missed" for r in of)))
    m(pre + "Neither", str(sum(r[2] == "survived" and r[5] == "missed" for r in of)))
m("mutantsCommit", mcommit)
m("mutantsDate", mdate)
icommit, idate, ilocked, ithms, iver = [l.rstrip("\n").split("\t") for l in
    open("paper/data/independent.tsv", encoding="utf-8") if not l.startswith("#")][-1]
m("indepCommit", icommit)
m("indepDate", idate)
m("indepLocked", ilocked)
m("indepThms", fmt(int(ithms)))
m("indepVersion", iver)
cts = [l.rstrip("\n").split("\t") for l in open("paper/data/ctestsuite.tsv", encoding="utf-8")]
m("ctsCommit", next(r[0] for r in cts if r[0].startswith("#@")).split()[1])
cts = [r for r in cts if not r[0].startswith("#")]
why = {}
for l in open("tests/CTestSuite/KNOWN.tsv", encoding="utf-8"):
    if not l.startswith("#"):
        r = l.rstrip("\n").split("\t")
        why[r[0]] = (r[2], "gcc" in r[3].split(", ")[-1:])
good = {r[0] for r in cts if r[2] == r[3] == "ok"}
if {r[0] for r in cts} - good != set(why):
    sys.exit("paper-numbers: paper/data/ctestsuite.tsv and tests/CTestSuite/KNOWN.tsv differ")
m("ctsAll", str(len(cts)))
m("ctsGood", str(len(good)))
m("ctsRejected", str(sum(r[2] == "rejected" for r in cts)))
m("ctsInside", str(sum(r[5] == "inside" for r in cts)))
m("ctsLibrary", str(sum(r[1] == "library" for r in cts)))
for g in ("invalid", "optional", "library", "choice"):
    m("ctsWhy" + g.capitalize(), str(sum(w[0] == g for w in why.values())))
m("ctsGcc", str(sum(w[1] for w in why.values())))
m("ctsGoodOutside", str(sum(r[0] in good and r[5] != "inside" for r in cts)))
for name, pre in (("gcctorture-first", "gtFirst"), ("gcctorture", "gt")):
    gt = [l.rstrip("\n").split("\t") for l in open(f"paper/data/{name}.tsv", encoding="utf-8")]
    m(pre + "Commit", next(r[0] for r in gt if r[0].startswith("#@")).split()[1])
    gt = [r for r in gt if not r[0].startswith("#")]
    runs = [r for r in gt if r[1] == "c17" and r[2] == r[3] == "ok"]
    good = [r for r in runs if r[4] == r[5] == "ok"]
    m(pre + "All", fmt(len(gt)))
    m(pre + "Runs", fmt(len(runs)))
    m(pre + "Good", fmt(len(good)))
    m(pre + "Inside", fmt(sum(r[6] == "inside" for r in good)))
    m(pre + "Outside", fmt(sum(r[6] != "inside" for r in good)))
    for k in ("c17", "extension", "invalid"):
        m(pre + {"c17": "Std"}.get(k, k.capitalize()), fmt(sum(r[1] == k for r in gt)))
known = {r[0]: r[2] for r in (l.rstrip("\n").split("\t")
         for l in open("tests/GccTorture/KNOWN.tsv", encoding="utf-8") if not l.startswith("#"))}
if {r[0] for r in runs} - {r[0] for r in good} != set(known):
    sys.exit("paper-numbers: paper/data/gcctorture.tsv and tests/GccTorture/KNOWN.tsv differ")
m("gtWhyAll", str(len(known)))
for g in ("invalid", "optional", "choice"):
    m("gtWhy" + g.capitalize(), str(sum(w == g for w in known.values())))
bcommit, bdate, bmach, bwall, bcpu = [l.rstrip("\n").split("\t") for l in
    open("paper/data/build.tsv", encoding="utf-8") if not l.startswith("#")][-1]
m("buildCommit", bcommit)
m("buildDate", bdate)
m("buildMachine", bmach)
m("buildMinutes", str(round(int(bwall) / 60)))
m("buildCpuMinutes", str(round(int(bcpu) / 60)))
surf = [l.rstrip("\n").split("\t") for l in open("paper/data/surface.tsv", encoding="utf-8")
        if l.startswith("tests/")]
surf = [r for r in surf if r[1] == "rv64"]
apart = [r for r in surf if r[0].startswith("tests/Surface/apart/")]
surf = [r for r in surf if r not in apart]
if any(r[2] not in ("ok", "known", "slow", "outside") for r in surf + apart):
    sys.exit("paper-numbers: paper/data/surface.tsv has a difference that is not listed")
m("surfAll", fmt(len(surf)))
m("surfApart", fmt(len(apart)))
for k, n in (("ok", "Agree"), ("known", "Differ"), ("slow", "Slow"), ("outside", "Outside")):
    m("surf" + n, fmt(sum(1 for r in surf if r[2] == k)))
hows = [l.split("\t")[1] for l in open("paper/data/faults.tsv", encoding="utf-8") if not l.startswith("#")]
kinds = ["proof", "planning", "compare", "outside", "unknown"]
if not set(hows) <= set(kinds):
    sys.exit(f"paper-numbers: paper/data/faults.tsv has the kinds {sorted(set(hows))}")
m("faultsAll", str(len(hows)))
for h in kinds:
    m("faults" + h.capitalize(), str(hows.count(h)))

# The agent log and the audits.
log = open("docs/paper/agent-log.md", encoding="utf-8").read()
m("agentLogEntries", str(len(re.findall(r"^\| 20\d\d-", log, re.M))))
m("audits", str(len([f for f in files if re.match(r"docs/audits/\d{4}-.*\.md$", f)])))

# History.
m("commitsAll", str(int(git("rev-list", "--count", "HEAD"))))
trail = git("log", "--format=%(trailers:key=Co-Authored-By,valueonly)").split("\n")
m("commitsOpus", str(sum(1 for t in trail if "Opus" in t)))
m("commitsFable", str(sum(1 for t in trail if "Fable" in t)))
dates = git("log", "--format=%ad", "--date=short").split()
m("dateFirst", min(dates)); m("dateLast", max(dates))
import datetime
d0 = datetime.date.fromisoformat(min(dates)); d1 = datetime.date.fromisoformat(max(dates))
m("daysAll", str((d1 - d0).days + 1))
m("commitNumbers", git("rev-parse", "--short=7", "HEAD").strip())
m("toolchain", open("lean-toolchain").read().strip().split(":")[-1])

# The program of the overview.
bits = open(f"{tmp}/ex-fragment.tsv").read().split("\t")[1:]
if not all(int(x) for x in bits[:6]):
    sys.exit("paper-numbers: the overview's program is not inside the fragment")
m("exStatus", open(f"{tmp}/ex-run.txt").read().strip())
m("exElfSize", fmt(int(open(f"{tmp}/ex-size.txt").read())))
m("exElfSizeThirtyTwo", fmt(int(open(f"{tmp}/ex32-size.txt").read())))

# The fragment: tests/Run against the hypotheses of elabUnit_compile_exit.
def sub(p):
    d = os.path.dirname(p)[len("tests/Run"):].lstrip("/")
    return d if d else "."
rows = []
for l in open(f"{tmp}/fragment.tsv", encoding="utf-8"):
    p, *bits = l.rstrip("\n").split("\t")
    rows.append((p, [int(b) for b in bits]))
COLS = ["parse", "elab", "compile", "start", "lunit", "main", "lunit0"]
def inside(b):  # every computable hypothesis holds
    return all(b[:6])
groups = {}
for p, b in rows:
    groups.setdefault(sub(p), []).append(b)
tot = [p for p, b in rows]
m("runAll", fmt(len(rows)))
m("runInside", fmt(sum(1 for _, b in rows if inside(b))))
m("runElab", fmt(sum(1 for _, b in rows if b[1])))
m("runCompile", fmt(sum(1 for _, b in rows if all(b[:4]))))
# Programs with defined behaviour that are expected to run and return:
# tests/Run itself and the accepted programs of the safe profile. The
# others have undefined behaviour (ub, trap, safe/trap), are constraint
# violations (reject), or are outside the safe profile (safe/reject, some
# of them with undefined behaviour); the theorem says nothing of a
# program without a returning execution.
DEFINED = {".", "ordinary", "safe", "safe/recursive"}
dfn = [(p, b) for p, b in rows if sub(p) in DEFINED]
m("runDefined", fmt(len(dfn)))
m("runDefinedInside", fmt(sum(1 for _, b in dfn if inside(b))))
m("runDefinedCompile", fmt(sum(1 for _, b in dfn if all(b[:4]))))
m("runDefinedLunit", fmt(sum(1 for _, b in dfn if b[6])))
# The same on RV32, where the lowering of 64-bit integers has to be proved too.
in32 = {}
for l in open(f"{tmp}/fragment32.tsv", encoding="utf-8"):
    p, *bits = l.rstrip("\n").split("\t")
    in32[p] = all(int(x) for x in bits[:6])
m("runDefinedInsideThirtyTwo", fmt(sum(1 for p, _ in dfn if in32[p])))
m("runOrdinaryInsideThirtyTwo", fmt(sum(1 for p, _ in rows if sub(p) == "ordinary" and in32[p])))
only = sorted(p for p, b in dfn if inside(b) != in32[p])
with open("paper/generated/fragment-rv32.txt", "w", encoding="utf-8") as fh:
    fh.write("# Programs with defined behaviour that are inside the fragment on one target only.\n")
    for p in only:
        fh.write(f"{p}\t{'RV32' if in32[p] else 'RV64'}\n")
m("runTrap", fmt(len(groups.get("trap", []))))
m("runTrapInside", fmt(sum(1 for b in groups.get("trap", []) if inside(b))))
rej = [(p, b) for p, b in rows if "/reject" in p and "safe/" not in p]
m("runReject", fmt(len(rej)))
m("runRejectLunit", fmt(sum(1 for _, b in rej if b[6])))
m("runRejectElab", fmt(sum(1 for _, b in rej if b[1])))
ordn = groups.get("ordinary", [])
m("runOrdinary", fmt(len(ordn)))
m("runOrdinaryInside", fmt(sum(1 for b in ordn if inside(b))))
top = groups.get(".", [])
m("runTop", fmt(len(top)))
m("runTopInside", fmt(sum(1 for b in top if inside(b))))

# The functions for floating-point arithmetic that fp_correct and fp_correct128 speak of.
nfp = 0
for f, d in (("Correct.lean", "def sigs "), ("Correct128.lean", "def sigsQ ")):
    sig = open("safecc/Front/Fp/" + f, encoding="utf-8").read()
    sig = sig[sig.index(d):]
    nfp += len(re.findall(r'\("[a-z0-9]+",', sig[:sig.index("\n\n")]))
m("fpProved", str(nfp))

# The held-out programs (tests/Heldout): the first measurement, recorded
# before anything was changed because of them.
held = [l.rstrip("\n").split("\t") for l in open("paper/data/heldout-first.tsv", encoding="utf-8")
        if l.startswith("tests/")]
if len(held) != len([f for f in cfiles if f.startswith("tests/Heldout/")]):
    sys.exit("paper-numbers: paper/data/heldout-first.tsv does not match tests/Heldout")
m("heldAll", fmt(len(held)))
m("heldFirstInside", fmt(sum(1 for r in held if r[2] == "inside")))
held2 = [l.rstrip("\n").split("\t") for l in open("paper/data/heldout2-first.tsv", encoding="utf-8")
         if l.startswith("tests/")]
if len(held2) != len([f for f in cfiles if f.startswith("tests/Heldout2/")]):
    sys.exit("paper-numbers: paper/data/heldout2-first.tsv does not match tests/Heldout2")
m("heldTwoAll", fmt(len(held2)))
m("heldBothAll", fmt(len(held) + len(held2)))
with open(os.path.join(tmp, "held-safe.txt"), encoding="utf-8") as fh:
    m("heldSafe", fmt(sum(1 for _ in fh)))
m("heldTwoFirstInside", fmt(sum(1 for r in held2 if r[2] == "inside")))
held3 = [l.rstrip("\n").split("\t") for l in open("paper/data/heldout3-first.tsv", encoding="utf-8")
         if l.startswith("tests/")]
if len(held3) != len([f for f in cfiles if f.startswith("tests/Heldout3/")]):
    sys.exit("paper-numbers: paper/data/heldout3-first.tsv does not match tests/Heldout3")
m("heldThreeAll", fmt(len(held3)))
m("heldThreeFirstInside", fmt(sum(1 for r in held3 if r[2] == "inside")))
m("heldThreeFirstSafe", fmt(sum(1 for r in held3 if r[5] == "1")))

desc = {
    ".": "feature tests, defined behaviour",
    "reject": "programs the compiler must reject",
    "trap": "arithmetic undefined behaviour, trapped by \\texttt{--checked}",
    "ub": "other undefined behaviour",
    "ordinary": "ordinary programs, defined behaviour",
    "safe": "safe profile, accepted",
    "safe/recursive": "safe profile, recursive",
    "safe/reject": "outside the safe profile",
    "safe/unrelated": "correct, but checks not related to the source",
    "safe/trap": "safe profile, index or arithmetic trap",
    "safe/zero": "safe profile, with objects set to zero",
    "safe/zero/recursive": "the same, recursive",
}
with open(f"{out}/fragment.tex", "w", encoding="utf-8") as fh:
    fh.write("% Generated by scripts/paper-numbers.sh. Do not edit.\n")
    fh.write("% Columns: directory, what it holds, programs, parsed, elaborated,\n")
    fh.write("% compiled and started, lunit (with the compiled frames and addresses),\n")
    fh.write("% inside (every computable hypothesis), lunit alone (lunit0).\n")
    for d in sorted(groups, key=lambda d: (d != ".", d)):
        bs = groups[d]
        name = "\\texttt{tests/Run" + ("" if d == "." else "/" + d) + "}"
        cells = [name, desc.get(d, ""), str(len(bs)),
                 str(sum(b[0] for b in bs)), str(sum(b[1] for b in bs)),
                 str(sum(1 for b in bs if all(b[:4]))),
                 str(sum(1 for b in bs if all(b[:5]))),
                 str(sum(1 for b in bs if inside(b))),
                 str(sum(b[6] for b in bs))]
        fh.write(" & ".join(cells) + " \\\\\n")
    fh.write("\\midrule\n")
    bs = [b for _, b in rows]
    cells = ["all", "", str(len(bs)), str(sum(b[0] for b in bs)), str(sum(b[1] for b in bs)),
             str(sum(1 for b in bs if all(b[:4]))), str(sum(1 for b in bs if all(b[:5]))),
             str(sum(1 for b in bs if inside(b))), str(sum(b[6] for b in bs))]
    fh.write(" & ".join(cells) + " \\\\\n")
# Why: one row per program, and the count of each category, over all
# programs and over those with defined behaviour.
why = []
for l in open(f"{tmp}/why.tsv", encoding="utf-8"):
    p, stage, cat, line, detail = l.rstrip("\n").split("\t")
    why.append((p, stage, cat, line, detail))
with open(f"{out}/fragment-reasons.tsv", "w", encoding="utf-8") as fh:
    fh.write("# Generated by scripts/paper-numbers.sh: per program of tests/Run, the first\n")
    fh.write("# hypothesis of elabUnit_compile_exit that fails (RV64) and, where it is lunit,\n")
    fh.write("# the first construct the surface semantics rejects (paper/tools/Why.lean).\n")
    fh.write("path\tstage\tcategory\tline\tdetail\n")
    for r in why:
        fh.write("\t".join(r) + "\n")
cats = {}
for p, stage, cat, line, detail in why:
    c = cats.setdefault(cat, [0, 0, 0])
    c[0] += 1
    if sub(p) in DEFINED: c[1] += 1
    if sub(p) == "ordinary": c[2] += 1
with open(f"{out}/fragment-reasons-summary.tsv", "w", encoding="utf-8") as fh:
    fh.write("# Generated by scripts/paper-numbers.sh: programs of tests/Run per first reason\n")
    fh.write("# (see fragment-reasons.tsv); all, those with defined behaviour, tests/Run/ordinary.\n")
    fh.write("category\tall\tdefined\tordinary\n")
    for cat, (a, d, o) in sorted(cats.items(), key=lambda kv: (-kv[1][1], -kv[1][0], kv[0])):
        fh.write(f"{cat}\t{a}\t{d}\t{o}\n")
# The table of the paper: the categories with a program of defined
# behaviour, in the order of the summary.
with open(f"{out}/fragment-reasons.tex", "w", encoding="utf-8") as fh:
    fh.write("% Generated by scripts/paper-numbers.sh. Do not edit.\n")
    fh.write("% Columns: first reason, programs of tests/Run, with defined behaviour,\n")
    fh.write("% of tests/Run/ordinary (from fragment-reasons-summary.tsv).\n")
    for l in open(f"{out}/fragment-reasons-summary.tsv", encoding="utf-8"):
        if l.startswith("#") or l.startswith("category\t"): continue
        cat, a, d, o = l.rstrip("\n").split("\t")
        if d == "0": continue
        name = "\\emph{inside the fragment}" if cat == "inside" else "\\lean{" + cat + "}"
        fh.write(f"{name} & {a} & {d} & {o} \\\\\n")
        if cat == "inside": fh.write("\\midrule\n")
with open(f"{out}/fragment-programs.txt", "w", encoding="utf-8") as fh:
    fh.write("# Generated by scripts/paper-numbers.sh: the programs of tests/Run for which\n")
    fh.write("# every computable hypothesis of elabUnit_compile_exit holds (RV64).\n")
    for p, b in rows:
        if inside(b): fh.write(p + "\n")

with open(f"{out}/numbers.tex", "w", encoding="utf-8") as fh:
    fh.write("% Generated by scripts/paper-numbers.sh. Do not edit.\n")
    fh.write("% Every number the paper quotes is one of these macros.\n")
    for k, v in macros:
        fh.write(f"\\newcommand{{\\{k}}}{{{v}}}\n")
print(f"paper-numbers: wrote {out}/numbers.tex ({len(macros)} macros), fragment.tex, fragment-programs.txt, fragment-reasons.tsv, fragment-reasons-summary.tsv, fragment-reasons.tex", file=sys.stderr)
PY
