#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs the programs of c-testsuite, which other people wrote
(https://github.com/c-testsuite/c-testsuite, commit COMMIT).

  scripts/difftest-c-testsuite.py DIR [OUT]   DIR: a checkout of it

Each program is compiled by safecc for RV64 and RV32 and runs under QEMU, and
has to give the expected output and exit with 0. Nothing of the suite is in
this repository: get it with git. safecc has no library, so a program that
uses one gets the functions it names from tests/CTestSuite/standin.c, which
compares the output with the expected one, and its `main` is called by
another. The host's compiler runs the same text, to test the stand-in
(`host`). `inside` says whether the text is in the proved fragment
(paper/tools/Why.lean, for RV64).

The table goes to OUT. Every program that does not do so has to be in
tests/CTestSuite/KNOWN.tsv with its verdict and the reason; any difference
from that list fails. Needs qemu-riscv64 and qemu-riscv32. Not part of
scripts/ci.sh, which needs no network.
"""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

COMMIT = "5c7275656d751de0e68b2d340a95b5681858ed07"
HEADERS = ("stdio", "stdlib", "string")
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
parts = {}
for p in open(f"{root}/tests/CTestSuite/standin.c", encoding="utf-8").read().split("/*- ")[1:]:
    name, text = p.split(" */\n", 1)
    parts[name] = text


def program(src, want):
    """The text that is compiled, and whether it has the stand-in."""
    bare = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"', " ", src, flags=re.S)
    # some programs declare `printf` or `strlen` themselves
    if not re.search(r"^#include <(%s)\.h>" % "|".join(HEADERS), src, flags=re.M) and not any(
            re.search(r"\b%s\s*\(" % n, bare) and not re.search(r"\b%s\s*\([^;{}]*\)\s*\{" % n, bare) for n in parts):
        return src, False
    src = re.sub(r'^#include <(%s)\.h>.*$' % "|".join(HEADERS), "", src, flags=re.M)
    bare = re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"', " ", src, flags=re.S)
    names = set(re.findall(r"[A-Za-z_]\w*", bare))
    use = [n for n in parts if n in names and not re.search(r"\b%s\s*\([^;{}]*\)\s*\{" % n, bare)]
    if "NULL" in names:
        use.append("NULL")
    if "fprintf" in use or names & {"stdout", "stderr"}:
        use.append("FILE")
    if set(use) & {"printf", "fprintf", "sprintf"}:
        use.append("vprintf_")
    shim = "#include <stdarg.h>\n" + "static const unsigned char want_[] = { %s };\n" % ", ".join(
        str(b) for b in want + b"\0")
    shim += "".join(parts[n] for n in parts if n == "base" or n in use)
    args = re.search(r"\bmain\s*\(([^)]*)\)", bare)
    args = "1, argv" if args and "," in args.group(1) else ""
    # the value of `main` counts where it ends in a `return`
    value = re.search(r"return[^;]*;\s*\}\s*$", bare) is not None
    return (shim + "#define main test_main\n" + src + "\n#undef main\nint main(void) {\n"
            + ('  static char name[] = "test"; static char *argv[] = { name, 0 }; (void)argv;\n')
            + ("  if (test_main(%s)) return 2;\n" if value else "  test_main(%s);\n") % args
            + "  return want_bad_ || want_at_ != sizeof want_ - 1;\n}\n"), True


def run(cmd, limit=60):
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=limit)
        return r.returncode, r.stderr.decode("utf-8", "replace").strip()
    except subprocess.TimeoutExpired:
        return "time", ""


def main():
    suite = sys.argv[1]
    head = subprocess.run(["git", "-C", suite, "rev-parse", "HEAD"], stdout=subprocess.PIPE, text=True).stdout.strip()
    if head != COMMIT:
        sys.exit(f"c-testsuite: {suite} is at {head}, not {COMMIT}")
    os.chdir(root)
    subprocess.run(["lake", "build", "safecc", "paper-fragment"], stdout=subprocess.DEVNULL, check=True)
    tests = f"{suite}/tests/single-exec"
    with tempfile.TemporaryDirectory() as tmp:
        def one(f):
            src = open(f"{tests}/{f}", encoding="utf-8").read()
            want = open(f"{tests}/{f}.expected", "rb").read()
            text, libc = program(src, want)
            c = f"{tmp}/{f}"
            open(c, "w", encoding="utf-8").write(text)
            got, why = [], ""
            r, _ = run(["gcc", "-w", "-std=gnu11", c, "-o", c + ".host"])
            host = "ok" if r == 0 and run([c + ".host"])[0] == 0 else "fails"
            for t in ("64", "32"):
                r, e = run([".lake/build/bin/safecc", c, "-o", f"{c}.{t}", "--target", "rv" + t])
                if r:
                    got.append("rejected")
                    why = why or e.split("\n")[0].replace(c, f)
                else:
                    r, _ = run(["qemu-riscv" + t, f"{c}.{t}"])
                    got.append("ok" if r == 0 else f"exit {r}")
            r = subprocess.run([".lake/build/bin/paper-fragment", "--why", c], stdout=subprocess.PIPE, text=True)
            w = r.stdout.rstrip("\n").split("\t")
            inside = "inside" if w[1:2] == ["inside"] else ":".join(w[1:3])
            return [f, "library" if libc else "alone", got[0], got[1], host, inside, why]
        files = sorted(x for x in os.listdir(tests) if x.endswith(".c"))
        with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as ex:
            rows = list(ex.map(one, files))
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w", encoding="utf-8") as out:
            out.write("# file\tkind\trv64\trv32\thost\tfragment\tmessage\n")
            out.writelines("\t".join(r) + "\n" for r in rows)
    known = {}
    for l in open("tests/CTestSuite/KNOWN.tsv", encoding="utf-8"):
        if not l.startswith("#"):
            k = l.rstrip("\n").split("\t")
            known[k[0]] = k[1]
    bad = False
    for r in rows:
        verdict = r[2] if r[2] == r[3] else f"{r[2]}, {r[3]}"
        if verdict != known.pop(r[0], "ok"):
            print(f"c-testsuite FAIL {r[0]}: {verdict} {r[6]}")
            bad = True
    if known:
        print("c-testsuite FAIL listed and not there:", *known)
    ok = sum(r[2] == r[3] == "ok" for r in rows)
    print(f"c-testsuite {len(rows)} programs, {ok} as expected on both targets, "
          f"{sum(r[2] == 'rejected' for r in rows)} rejected, {sum(r[5] == 'inside' for r in rows)} in the proved fragment")
    sys.exit(bad or bool(known))


main()
