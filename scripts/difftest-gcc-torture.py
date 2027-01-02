#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs the torture tests of GCC, which other people wrote: the folder
gcc/testsuite/gcc.c-torture/execute of GCC 14.2.0 (commit COMMIT), and `ieee` in it.

  scripts/difftest-gcc-torture.py DIR [OUT [NAME...]]   DIR: a checkout of GCC

They are under the GPL and not in this repository; they are data here. Get
the folder alone with
  git clone --depth 1 --filter=blob:none --sparse --branch releases/gcc-14.2.0 \\
    https://github.com/gcc-mirror/gcc.git DIR
  git -C DIR sparse-checkout set --no-cone \\
    /gcc/testsuite/gcc.c-torture/execute/ /gcc/testsuite/gcc.dg/

Many of them are older than C90 or use extensions in passing. `prepare` lists
all that is changed in a program before anything reads it. What is C17 then
is what gcc takes with -std=c17 -pedantic-errors and has no extension left.
Each program is compiled by gcc -O0 and by safecc for RV64 and RV32 and has to
exit with 0 under QEMU. `inside` says whether the text, with the stand-in, is in
the proved fragment (paper/tools/Why.lean, for RV64).

The table goes to OUT. A program of C17 that gcc runs as expected and safecc
does not has to be in tests/GccTorture/KNOWN.tsv with the verdict and the
reason; any difference from that list fails. Needs qemu-riscv64, qemu-riscv32
and gcc for RISC-V (RISCV_GCC, as scripts/difftest-gcc-riscv.sh). Not part of
scripts/ci.sh, which needs no network.
"""
import os, re, shlex, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

COMMIT = "04696df09633baf97cdbbdd6e9929b9d472161d3"
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GCC = shlex.split(os.environ.get("RISCV_GCC", "riscv64-unknown-elf-gcc"))
ABI = {"64": ["-march=rv64gc", "-mabi=lp64d"], "32": ["-march=rv32gc", "-mabi=ilp32d"]}

parts = {}
for p in open(f"{root}/tests/GccTorture/standin.c", encoding="utf-8").read().split("/*- ")[1:]:
    head, text = p.split(" */\n", 1)
    name, needs = head.split(" :")
    parts[name] = needs.split(), text
protos = {n: re.search(r"^[\w ]*\*?%s\([^{]*\)" % n, parts[n][1], re.M).group(0) + ";"
          for n in parts if n != "format_"}
LIBRARY = ("stdio", "stdlib", "string")
# macros that gcc defines and no standard names, with gcc's values
MACROS = """#ifndef __GNUC__
#define __SIZE_TYPE__ SIZE
#define __PTRDIFF_TYPE__ PTRDIFF
#define __INTPTR_TYPE__ PTRDIFF
#define __UINTPTR_TYPE__ SIZE
#define __INT8_TYPE__ signed char
#define __UINT8_TYPE__ unsigned char
#define __INT16_TYPE__ short
#define __UINT16_TYPE__ unsigned short
#define __INT32_TYPE__ int
#define __UINT32_TYPE__ unsigned int
#define __INT64_TYPE__ LONG64
#define __UINT64_TYPE__ unsigned LONG64
#define __INT_MAX__ 2147483647
#define __SHRT_MAX__ 32767
#define __SCHAR_MAX__ 127
#define __LONG_MAX__ LONGMAX
#define __LONG_LONG_MAX__ 9223372036854775807LL
#endif
"""
# attributes that do not change what a program of C17 means
HARMLESS = {"noinline", "noclone", "noipa", "always_inline", "unused", "used", "noreturn", "pure", "const",
            "nothrow", "leaf", "nonnull", "optimize", "cold", "hot", "malloc", "flatten", "artificial", "warn_unused_result"}
SPELL = {"__inline__": "inline", "__inline": "inline", "__volatile__": "volatile", "__volatile": "volatile",
         "__const__": "const", "__const": "const", "__signed__": "signed", "__signed": "signed",
         "__restrict__": "restrict", "__restrict": "restrict", "__extension__": "", "__alignof__": "_Alignof"}
NOISE = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', re.S)
EXTENSION = re.compile(r"\b(?:asm|typeof|alloca|__(?!STDC|LINE__|FILE__|DATE__|TIME__|func__|VA_ARGS__|CHAR_BIT__|SIZEOF_|"
                       r"BYTE_ORDER__|ORDER_|FLT_|DBL_|LDBL_|(?:SIZE|PTRDIFF|U?INT(?:8|16|32|64|PTR))_TYPE__|"
                       r"(?:INT|SHRT|SCHAR|LONG|LONG_LONG)_MAX__)[a-zA-Z]\w*)")


def attributes(src):
    """Takes the harmless attributes out."""
    out, at = "", 0
    for m in re.finditer(r"\b__attribute(?:__)?\s*\(\(", src):
        if m.start() < at:
            continue
        depth, i = 2, m.end()
        while depth and i < len(src):
            depth += {"(": 1, ")": -1}.get(src[i], 0)
            i += 1
        inner = re.sub(r"\([^()]*\)", "", src[m.end():i - 2])
        names = {n.strip().strip("_") for n in inner.split(",")}
        if names <= HARMLESS:
            out += src[at:m.start()]
            at = i
    return out + src[at:]


def prepare(src, t, folder):
    """The text that the compilers get, and the extensions that are left."""
    # files of the suite that a program includes
    for _ in range(3):
        src = re.sub(r'^[ \t]*#[ \t]*include[ \t]*"([^"]+)"',
                     lambda m: open(f"{folder}/{m.group(1)}", encoding="latin-1").read(), src, flags=re.M)
    src = re.sub(r"^[ \t]*#[ \t]*include[ \t]*<(%s)\.h>.*$" % "|".join(LIBRARY), "", src, flags=re.M)
    src = attributes(src)
    src = re.sub(r"\b__builtin_(%s)\b" % "|".join(protos), r"\1", src)
    src = re.sub(r"\b__\w+\b", lambda m: SPELL.get(m.group(0), m.group(0)), src)
    blank = NOISE.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), src)
    blank = re.sub(r"^[ \t]*#.*$", lambda m: " " * len(m.group(0)), blank, flags=re.M)
    m = re.search(r"^main\s*\(", blank, re.M)
    if m and blank[:m.start()].rstrip()[-1:] in ("", ";", "}"):
        src = src[:m.start()] + "int " + src[m.start():]
    bare = NOISE.sub(" ", src)
    code = re.sub(r"^[ \t]*#(?:[^\n]*\\\n)*[^\n]*$", "", bare, flags=re.M)
    names = set(re.findall(r"[A-Za-z_]\w*", bare))
    need = [n for n in protos if n in names and not re.search(r"\b%s\s*\([^;{}]*\)\s*(?:[\w \*,;]*;\s*)?\{" % n, code)]
    declared = [n for n in need if re.search(
        r"(?:^|[;}\n])[ \t]*(?:extern\s+)?(?:const\s+)?(?:void|int|char|long|unsigned|size_t|__SIZE_TYPE__)\b[\w \t\*]*\b%s\s*\([^;{}]*\)[^;{}()]*;"
        % n, code)]
    todo, used = list(need), set()
    while todo:
        n = todo.pop()
        if n not in used:
            used.add(n)
            todo += parts[n][0]
    pre = MACROS.replace("SIZE\n", "unsigned long\n" if t == "64" else "unsigned int\n").replace(
        "PTRDIFF\n", "long\n" if t == "64" else "int\n").replace("LONG64", "long" if t == "64" else "long long").replace(
        "LONGMAX", "9223372036854775807L" if t == "64" else "2147483647L")
    # __DBL_MAX__ is DBL_MAX of <float.h>, and so on
    limits = sorted(set(re.findall(r"\b__((?:FLT|DBL|LDBL)_\w+?)__\b", bare)))
    if limits:
        pre += "#ifndef __GNUC__\n#include <float.h>\n" + "".join(f"#define __{n}__ {n}\n" for n in limits) + "#endif\n"
    first = " ".join(protos[n] for n in need if n not in declared)
    text = pre + "#line 1\n" + first + src + "\n#include <stdarg.h>\n"
    after = "".join(protos[n] + "\n" for n in parts if n in used and n != "format_")
    return text + after, "".join(parts[n][1] for n in parts if n in used), sorted(set(EXTENSION.findall(NOISE.sub(" ", src))))


def run(cmd, limit=60):
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=limit)
        return r.returncode, r.stderr.decode("utf-8", "replace").strip()
    except subprocess.TimeoutExpired:
        return "time", ""


def executable_data(f):
    """Lets the data of an ELF file run, for `exit` in the stand-in."""
    b = bytearray(open(f, "rb").read())
    wide = b[4] == 2
    off, = struct.unpack_from("<Q" if wide else "<I", b, 32 if wide else 28)
    size, n = struct.unpack_from("<HH", b, 54 if wide else 42)
    for i in range(n):
        b[off + size * i + (4 if wide else 24)] |= 1
    open(f, "wb").write(b)


def main():
    suite = sys.argv[1]
    head = subprocess.run(["git", "-C", suite, "rev-parse", "HEAD"], stdout=subprocess.PIPE, text=True).stdout.strip()
    if head != COMMIT:
        sys.exit(f"gcc-torture: {suite} is at {head}, not {COMMIT}")
    os.chdir(root)
    subprocess.run(["lake", "build", "safecc", "paper-fragment"], stdout=subprocess.DEVNULL, check=True)
    tests = f"{os.path.abspath(suite)}/gcc/testsuite/gcc.c-torture/execute"
    with tempfile.TemporaryDirectory(dir=os.environ.get("TORTURE_TMP")) as tmp:
        tmp = os.environ.get("TORTURE_KEEP") or tmp
        # the functions of the stand-in that gcc calls by itself (memcpy for a structure)
        start = f"{tmp}/start.S"
        open(start, "w", encoding="utf-8").write(
            ".globl _start\n_start:\n.option push\n.option norelax\nla gp, __global_pointer$\n.option pop\n"
            "call main\nli a7, 93\necall\n")
        for n in ("memcpy", "memset", "memcmp", "memmove"):
            open(f"{tmp}/{n}.c", "w", encoding="utf-8").write(
                "__attribute__((weak))\n" + parts[n][1])
        weak = [f"{tmp}/{n}.c" for n in ("memcpy", "memset", "memcmp", "memmove")]

        def one(f):
            src = open(f"{tests}/{f}", encoding="latin-1").read()
            b = f"{tmp}/{f[:-2].replace('/', '_')}"
            kind, want, got, why, inside = "c17", [], [], "", "-"
            for t in ("64", "32"):
                text, lib, ext = prepare(src, t, os.path.dirname(f"{tests}/{f}"))
                c = f"{b}.{t}.c"
                open(c, "w", encoding="latin-1").write(text + lib)
                open(f"{b}.{t}.alone.c", "w", encoding="latin-1").write(text)
                r, e = run(GCC + ["-std=c17", "-pedantic-errors", "-ffreestanding", "-fsyntax-only", f"{b}.{t}.alone.c"] + ABI[t])
                if ext:
                    return [f, "extension", "-", "-", "-", "-", "-", " ".join(ext)]
                if r:
                    m = re.search(r"error: (.*)", e)
                    return [f, "invalid", "-", "-", "-", "-", "-", m.group(1) if m else e[:80]]
                r, e = run(GCC + ["-std=c17", "-w", "-O0", "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", *ABI[t],
                                  start, c, *weak, "-lgcc", "-o", f"{b}.{t}.gcc"])
                if r:
                    want.append("rejected")
                    why = why or (re.search(r"(undefined reference.*|error: .*)", e) or [e[:80]])[0]
                else:
                    executable_data(f"{b}.{t}.gcc")
                    r, _ = run(["qemu-riscv" + t, f"{b}.{t}.gcc"])
                    want.append("ok" if r == 0 else f"exit {r}")
                r, e = run([".lake/build/bin/safecc", c, "-o", f"{b}.{t}.elf", "--target", "rv" + t], 120)
                if r:
                    got.append("rejected" if r != "time" else "slow")
                    why = why or e.split("\n")[0].replace(c + ":", "")
                else:
                    executable_data(f"{b}.{t}.elf")
                    r, _ = run(["qemu-riscv" + t, f"{b}.{t}.elf"])
                    got.append("ok" if r == 0 else f"exit {r}")
            # the fragment has no machine code: `exit` runs for ever there
            c = f"{b}.why.c"
            text, lib, _ = prepare(src, "64", os.path.dirname(f"{tests}/{f}"))
            lib = re.sub(r"static const unsigned exit_code_.*\n.*\n", "void exit(int n) { (void)n; for (;;) ; }\n", lib)
            open(c, "w", encoding="latin-1").write(text + lib)
            try:
                r = subprocess.run([".lake/build/bin/paper-fragment", "--why", c], stdout=subprocess.PIPE, text=True, timeout=120)
                w = r.stdout.rstrip("\n").split("\t")
                inside = "inside" if w[1:2] == ["inside"] else ":".join(w[1:])
            except subprocess.TimeoutExpired:
                inside = "slow"
            return [f, kind, *want, *got, inside, why]
        files = sorted(x for x in os.listdir(tests) if x.endswith(".c")) + sorted(
            "ieee/" + x for x in os.listdir(tests + "/ieee") if x.endswith(".c"))
        if sys.argv[3:]:
            files = [f for f in files if f in sys.argv[3:]]
        with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as ex:
            rows = list(ex.map(one, files))
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w", encoding="utf-8") as out:
            out.write("# file\tkind\tgcc rv64\tgcc rv32\trv64\trv32\tfragment\tmessage\n")
            out.writelines("\t".join(r) + "\n" for r in rows)
    known = {}
    if os.path.exists("tests/GccTorture/KNOWN.tsv"):
        for l in open("tests/GccTorture/KNOWN.tsv", encoding="utf-8"):
            if not l.startswith("#"):
                k = l.rstrip("\n").split("\t")
                known[k[0]] = k[1]
    bad, n, good, inside = False, 0, 0, 0
    for r in rows:
        if r[1] != "c17" or r[2:4] != ["ok", "ok"]:
            continue
        n += 1
        good += r[4:6] == ["ok", "ok"]
        inside += r[4:6] == ["ok", "ok"] and r[6] == "inside"
        verdict = r[4] if r[4] == r[5] else f"{r[4]}, {r[5]}"
        if verdict != known.pop(r[0], "ok"):
            print(f"gcc-torture FAIL {r[0]}: {verdict} {r[7]}")
            bad = True
    if known and not sys.argv[3:]:
        print("gcc-torture FAIL listed and not there:", *known)
        bad = True
    print(f"gcc-torture {len(rows)} programs, {n} of C17 that gcc runs as expected, "
          f"{good} as expected with safecc on both targets, {inside} of these in the proved fragment")
    sys.exit(bad)


main()
