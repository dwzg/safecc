#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""How often, and how wide, the machine code accesses a volatile object.

C17 5.1.2.3p6 asks that accesses to volatile objects are evaluated strictly as
the abstract machine does; 6.7.3p7 leaves to the implementation what an access is.
safecc's answer is in docs/planning/10-volatile.md. The events of the core program
follow it, but accesses to objects in ordinary memory are not in the trace of the
executable, and no theorem speaks of them. So this runs executables, in a small
simulator of RV64IM and RV32IM, and compares every load and store of a volatile
object with what the rule asks (`cases`, TYPES, BITS). That is written from the rule,
not from what the compiler does; KNOWN lists where the compiler does not follow it.

This is a test: it checks executables against a rule. No theorem depends on it, and
neither it nor its simulator belongs to what has to be trusted. An instruction or a
system call that the simulator does not know ends the test with a failure.

    scripts/volatile-accesses.py [-v] [--target rv64|rv32]

A difference that is not known fails, and so does a known one that is gone.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SAFECC = os.environ.get("SAFECC", str(ROOT / ".lake/build/bin/safecc"))

# ---------------------------------------------------------------- the simulator


def sx(v, b):
    return v - (1 << b) if v >> (b - 1) & 1 else v


class Machine:
    """User mode of RV64IM or RV32IM, as much as safecc's code needs."""

    def __init__(self, elf):
        a = Path(elf).read_bytes()
        self.x64 = a[4] == 2
        self.xl = 64 if self.x64 else 32
        self.mask = (1 << self.xl) - 1
        self.pages = {}
        if self.x64:
            self.pc, ph = struct.unpack_from("<QQ", a, 24)
            n = struct.unpack_from("<H", a, 56)[0]
        else:
            self.pc, ph = struct.unpack_from("<II", a, 24)
            n = struct.unpack_from("<H", a, 44)[0]
        self.data = b""
        for i in range(n):
            if self.x64:
                t, _, off, va, _, fs, ms, _ = struct.unpack_from("<IIQQQQQQ", a, ph + 56 * i)
            else:
                t, off, va, _, fs, ms, _, _ = struct.unpack_from("<IIIIIIII", a, ph + 32 * i)
            if t == 1:
                self.write(va, a[off:off + fs])
        self.regs = [0] * 32
        self.log = []          # (address, size, "R" or "W")

    def page(self, a):
        return self.pages.setdefault(a >> 12, bytearray(4096))

    def write(self, a, bs):
        while bs:
            o = a & 4095
            n = min(len(bs), 4096 - o)
            self.page(a)[o:o + n] = bs[:n]
            a, bs = a + n, bs[n:]

    def read(self, a, n):
        o = a & 4095
        if o + n <= 4096:
            return bytes(self.page(a)[o:o + n])
        return self.read(a, 4096 - o) + self.read(a + 4096 - o, n - (4096 - o))

    def find(self, bs):
        return [(p << 12) + m.start() for p, d in self.pages.items() for m in re.finditer(re.escape(bs), bytes(d))]

    def alu(self, f3, f7, a, b, w, imm):
        """Register or immediate arithmetic on `w` bits, but for M."""
        m = (1 << w) - 1
        a, b = a & m, b & m
        sh = b & (w - 1)
        if f3 == 0:
            return a - b if f7 == 0x20 and not imm else a + b
        if f3 == 1:
            return a << sh
        if f3 == 2:
            return int(sx(a, w) < sx(b, w))
        if f3 == 3:
            return int(a < b)
        if f3 == 4:
            return a ^ b
        if f3 == 5:
            return sx(a, w) >> sh if f7 & 0x20 else a >> sh
        return a | b if f3 == 6 else a & b

    def muldiv(self, f3, a, b, w):
        m = (1 << w) - 1
        a, b = a & m, b & m
        sa, sb = sx(a, w), sx(b, w)
        if f3 == 0:
            return sa * sb
        if f3 < 4:
            return (sa * sb if f3 == 1 else sa * b if f3 == 2 else a * b) >> w
        p, q = (sa, sb) if f3 in (4, 6) else (a, b)
        if q == 0:
            return -1 if f3 < 6 else p
        d = abs(p) // abs(q) * (1 if (p < 0) == (q < 0) else -1)
        return d if f3 < 6 else p - d * q

    def run(self, limit=20_000_000):
        r, M = self.regs, self.mask
        for _ in range(limit):
            r[0] = 0
            w = struct.unpack("<I", self.read(self.pc, 4))[0]
            op, rd, f3, r1, r2, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
            imm, nx, v = sx(w >> 20, 12), self.pc + 4, None
            if op == 0x03:
                a = r[r1] + imm & M
                n = 1 << (f3 & 3)
                self.log.append((a, n, "R"))
                v = int.from_bytes(self.read(a, n), "little", signed=f3 < 4)
            elif op == 0x23:
                a = r[r1] + sx(f7 << 5 | rd, 12) & M
                n = 1 << f3
                self.log.append((a, n, "W"))
                self.write(a, (r[r2] & (1 << 8 * n) - 1).to_bytes(n, "little"))
            elif op == 0x13:
                f = (w >> 26 << 1) if f3 == 5 else 0
                v = self.alu(f3, f, r[r1], imm if f3 not in (1, 5) else w >> 20 & self.xl - 1, self.xl, True)
            elif op == 0x33:
                v = self.muldiv(f3, r[r1], r[r2], self.xl) if f7 == 1 else self.alu(f3, f7, r[r1], r[r2], self.xl, False)
            elif op == 0x1B:
                v = sx(self.alu(f3, f7, r[r1], imm if f3 not in (1, 5) else r2, 32, True) & 0xFFFFFFFF, 32)
            elif op == 0x3B:
                x = self.muldiv(f3, r[r1], r[r2], 32) if f7 == 1 else self.alu(f3, f7, r[r1], r[r2], 32, False)
                v = sx(x & 0xFFFFFFFF, 32)
            elif op == 0x37:
                v = sx(w & 0xFFFFF000, 32)
            elif op == 0x17:
                v = self.pc + sx(w & 0xFFFFF000, 32)
            elif op == 0x6F:
                v = nx
                j = w >> 31 << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1
                nx = self.pc + sx(j, 21)
            elif op == 0x67:
                v, nx = nx, r[r1] + imm & ~1
            elif op == 0x63:
                a, b = r[r1], r[r2]
                if f3 < 6:
                    a, b = sx(a, self.xl), sx(b, self.xl)
                if (a == b if f3 < 2 else a < b) != bool(f3 & 1):
                    j = w >> 31 << 12 | (w >> 7 & 1) << 11 | (f7 & 63) << 5 | (rd >> 1) << 1
                    nx = self.pc + sx(j, 13)
            elif w == 0x73:
                if r[17] == 93:
                    return r[10] & 255
                sys.exit(f"volatile: system call {r[17]}")
            else:
                sys.exit(f"volatile: instruction {w:#010x} at {self.pc:#x}")
            if v is not None and rd:
                r[rd] = v & M
            self.pc = nx & M
        sys.exit("volatile: the program does not end")


# ------------------------------------------------------------------- the rule

# The volatile object `o.v` lies between two marks. `o.k` says which case runs.
HEAD = """struct guard {{ unsigned long long first; {decl}; unsigned long long last; int k; }};
static struct guard o = {{ 0x5afec0de1badd00d, {init}, 0x5afec0de2badd00d, 0 }};
{pre}
static {plain} r;
static int one(void) {{ return 1; }}
"""


def cases(kind):
    """The statements for an object of the kind, with what the rule asks: R is
    one read of the object, W one write."""
    c = "f2" if kind == "fn" else "&a[2]" if kind == "ptr" else "2"
    t = [("r = o.v;", "R"), ("o.v;", "R"), ("(void)o.v;", "R"), (f"o.v = {c};", "W"),
         (f"r = o.v = {c};", "W"), ("if (o.v) r = r;", "R"), ("o.v = o.v;", "RW"), ("r = (one(), o.v);", "R"),
         ("r = o.v; r = o.v;", "RR")]
    if kind != "bits":
        t.append(("(void)sizeof o.v;", ""))
    if kind == "fn":
        return t + [("o.v();", "R")]
    t += [("o.v += 1;", "RW"), ("r = o.v += 1;", "RW"), ("o.v -= one();", "RW"), ("++o.v;", "RW"),
          ("r = ++o.v;", "RW"), ("o.v--;", "RW"), ("r = o.v--;", "RW")]
    if kind != "bits":
        t += [("z = o.v == o.w;", "R"), ("*(&o.v + one() - 1) += 1;", "RW"), ("r = *(&o.v + one() - 1);", "R"), (f"(&o.v)[one() - 1] = {c};", "W")]
    if kind == "ptr":
        t += [("r = o.v + 1;", "R"), ("x = *o.v;", "R"), ("x = *o.v++;", "RW"), ("x = o.v[1];", "R")]
    if kind == "bits":
        t += [("o.v = one();", "W"), ("z = o.v == 1;", "R")]
    if kind in ("int", "bits"):
        t += [("o.v |= 1;", "RW"), ("o.v <<= one();", "RW")]
    return t


# Bit-fields. An access is one access of the unit of the declared type, or of the widest
# narrower one in which no other member has a byte, or of the bytes that hold the
# bit-field: name, declaration, initializer, type of a plain copy, the accesses (offset,
# size) of a read, those that an assignment loads before it stores, and the expression.
# The object starts at a multiple of 8.
U4 = [(0, 4)]
WORDS = [(0, 4), (4, 4)]
BITS = [
    ("in a unit", "volatile unsigned v : 3; unsigned w : 9", "1, 0", "unsigned", U4, U4, "o.v"),
    ("over two bytes", "volatile unsigned v : 12; unsigned w : 9", "1, 0", "unsigned", U4, U4, "o.v"),
    ("that is a unit", "volatile unsigned v : 32; unsigned w : 9", "1, 0", "unsigned", U4, [], "o.v"),
    ("signed", "unsigned w : 9; volatile int v : 5", "0, 1", "int", U4, U4, "o.v"),
    ("alone", "volatile unsigned v : 3", "1", "unsigned", U4, U4, "o.v"),
    ("in the second unit", "unsigned w : 30; volatile unsigned v : 4", "0, 1", "unsigned", [(4, 4)], [(4, 4)], "o.v"),
    ("of type short", "volatile unsigned short v : 5; unsigned short w : 3", "1, 0", "unsigned short", [(0, 2)], [(0, 2)], "o.v"),
    ("of type char", "volatile unsigned char v : 5; unsigned char w : 3", "1, 0", "unsigned char", [(0, 1)], [(0, 1)], "o.v"),
    ("of type _Bool", "unsigned w : 9; volatile _Bool v : 1", "0, 1", "_Bool", [(1, 1)], [(1, 1)], "o.v"),
    ("of 40 bits", "volatile unsigned long long v : 40; unsigned long long w : 9", "1, 0", "unsigned long long",
     {"rv64": [(0, 8)], "rv32": WORDS}, {"rv64": [(0, 8)], "rv32": WORDS}, "o.v"),
    ("of 64 bits", "volatile unsigned long long v : 64", "1", "unsigned long long", {"rv64": [(0, 8)], "rv32": WORDS}, [], "o.v"),
    # another member in the unit
    ("after a char", "char w; volatile unsigned v : 3; unsigned x : 9", "0, 1, 0", "unsigned", [(1, 1)], [(1, 1)], "o.v"),
    ("before a char", "volatile unsigned v : 3; char w", "1, 0", "unsigned", [(0, 1)], [(0, 1)], "o.v"),
    ("before a short", "volatile unsigned v : 3; short w", "1, 0", "unsigned", [(0, 2)], [(0, 2)], "o.v"),
    ("that crosses", "char w; volatile unsigned v : 12; char x", "0, 1, 0", "unsigned", [(1, 1), (2, 1)], [(2, 1)], "o.v"),
    # another memory location (3.14p3)
    ("before : 0", "volatile unsigned v : 3; char : 0; unsigned w : 9", "1, 0", "unsigned", [(0, 1)], [(0, 1)], "o.v"),
    ("after : 0", "unsigned w : 9; short : 0; volatile unsigned v : 3", "0, 1", "unsigned", [(2, 2)], [(2, 2)], "o.v"),
    ("before a flexible array member", "unsigned long long raw", "1", "unsigned", [(0, 1)], [], "FLEX->v"),
    # the other members of a union share the unit
    ("of a union", "union { volatile unsigned v : 4; unsigned char w[4]; }", "{ 1 }", "unsigned", U4, U4, "o.v"),
    # nothing volatile but the structure
    ("of a volatile structure", "volatile struct { unsigned v : 3; unsigned w : 9; }", "{ 1, 0 }", "unsigned", U4, U4, "o.v"),
]

# name, declaration, initializer, type of a plain copy, kind, sizes of one access
# on RV64 and RV32, in order
TYPES = [
    ("_Bool", "volatile _Bool v; char w", "1, 0", "_Bool", "int", [1], [1]),
    ("signed char", "volatile signed char v; char w", "1, 0", "signed char", "int", [1], [1]),
    ("unsigned char", "volatile unsigned char v; char w", "1, 0", "unsigned char", "int", [1], [1]),
    ("short", "volatile short v; char w", "1, 0", "short", "int", [2], [2]),
    ("unsigned short", "volatile unsigned short v; char w", "1, 0", "unsigned short", "int", [2], [2]),
    ("int", "volatile int v; char w", "1, 0", "int", "int", [4], [4]),
    ("unsigned", "volatile unsigned v; char w", "1, 0", "unsigned", "int", [4], [4]),
    ("long", "volatile long v; char w", "1, 0", "long", "int", [8], [4]),
    ("long long", "volatile long long v; char w", "1, 0", "long long", "int", [8], [4, 4]),
    ("unsigned long long", "volatile unsigned long long v; char w", "1, 0", "unsigned long long", "int", [8], [4, 4]),
    ("float", "volatile float v; char w", "1, 0", "float", "flt", [4], [4]),
    ("double", "volatile double v; char w", "1, 0", "double", "flt", [8], [4, 4]),
    ("long double", "volatile long double v; char w", "1, 0", "long double", "flt", [8, 8], [4, 4, 4, 4]),
    ("int *", "int *volatile v; int *w", "a + 1, a", "int *", "ptr", [8], [4]),
    ("struct s *", "struct s *volatile v; struct s *w", "b + 1, b", "struct s *", "ptrs", [8], [4]),
    ("int (*)(void)", "int (*volatile v)(void); int (*w)(void)", "f1, f1", "int (*%s)(void)", "fn", [8], [4]),
] + [("bit-field " + n, d, i, p, "bits", None, None) for n, d, i, p, _, _, _ in BITS]
PRE = """struct s { int m; }; struct f { volatile unsigned v : 8; char d[]; };
static int a[4]; static struct s b[4]; static int x, z;
static int f1(void) { return 1; }
static int f2(void) { return 0; }
"""

def expected(name, sizes, pattern, stmt, target):
    out = []
    for n, _, _, _, unit, shared, _ in BITS:
        if "bit-field " + n == name:
            unit, shared = (x[target] if isinstance(x, dict) else x for x in (unit, shared))
            for i, ch in enumerate(pattern):
                # a simple assignment loads the bits that stay, after the right operand
                if ch == "W" and (i == 0 or stmt == "o.v = o.v;"):
                    out += [("R", o, k) for o, k in shared]
                out += [(ch, o, k) for o, k in unit]
            return out
    for ch in pattern:
        off = 0
        for n in sizes:
            out.append((ch, off, n))
            off += n
    return out


# Where the compiler does otherwise, by the kind of the type: what it does for a read
# and for a write that the rule asks. Pointers were here until 2026-12-26, with "RR"
# for a read and "WWR" for a write.
KNOWN = {}


def show(t):
    return " ".join(f"{c}{n}@{o}" for c, o, n in t) or "none"


def main():
    args = sys.argv[1:]
    verbose = "-v" in args
    targets = [args[args.index("--target") + 1]] if "--target" in args else ["rv64", "rv32"]
    bad = done = known = 0
    seen = set()
    modes = [[], ["--checked"]]
    with tempfile.TemporaryDirectory() as d:
        for name, decl, init, plain, kind, s64, s32 in TYPES:
            lval = next((b[6] for b in BITS if "bit-field " + b[0] == name), "o.v").replace("FLEX", "((struct f *)&o.raw)")
            cs = [(s.replace("a[2]", "b[2]").replace("x = *o.v++", "x = o.v++->m").replace("x = *o.v", "x = o.v->m")
                   .replace("x = o.v[1]", "x = o.v[1].m") if kind == "ptrs" else s, p)
                  for s, p in cases("ptr" if kind == "ptrs" else kind)]
            decls = HEAD.format(decl=decl, init=init, pre="", plain=plain if "%s" not in plain else "@")
            decls = decls.replace("static @ r;", "static " + plain.replace("%s", "r") + ";")
            fs = "".join(f"static void c{i}(void) {{ {s.replace('o.v', lval)} }}\n" for i, (s, _) in enumerate(cs))
            calls = "".join(f"  o.k = {i + 1}; c{i}();\n" for i in range(len(cs)))
            src = Path(d) / "v.c"
            src.write_text(PRE + decls + fs + f"int main(void) {{\n{calls}  o.k = 0;\n  return 0;\n}}\n")
            for t, mode in ((t, m) for t in targets for m in modes):
                exe = Path(d) / "v.x"
                p = subprocess.run([SAFECC, src, "-o", exe, "--target", t, *mode], capture_output=True, text=True)
                if p.returncode:
                    sys.exit(f"volatile: {name} ({t}): {p.stderr.strip()}\n{src.read_text()}")
                m = Machine(exe)
                first, last = (m.find(struct.pack("<Q", x)) for x in (0x5AFEC0DE1BADD00D, 0x5AFEC0DE2BADD00D))
                # the marks are in the text of no function, as those build them from parts
                assert len(first) == 1 and len(last) == 1, (first, last)
                lo, mark = first[0] + 8, last[0] + 8
                sizes = s64 if t == "rv64" else s32
                size = sum(sizes) if sizes else 8
                al = min(size, 8 if t == "rv64" or name in ("long long", "unsigned long long", "double") else size)
                if name == "long double":
                    al = 16
                lo = (lo + al - 1) // al * al
                if m.run() != 0:
                    sys.exit(f"volatile: {name} ({t}): the program fails")
                k, got = 0, {i: [] for i in range(len(cs) + 1)}
                for a, n, ch in m.log:
                    if a == mark and ch == "W":
                        k += 1
                    elif lo <= a < lo + size and 0 < k <= len(cs):
                        got[k].append((ch, a - lo, n))
                for i, (s, pat) in enumerate(cs):
                    want = expected(name, sizes, pat, s, t)
                    where = " ".join([t, *mode, name]) + f": {s:32} {show(got[i + 1])}"
                    done += 1
                    if got[i + 1] == want:
                        if verbose:
                            print(f"volatile ok    {where}")
                    elif kind in KNOWN and got[i + 1] == expected(name, sizes, "".join(KNOWN[kind][c] for c in pat), s, t):
                        known += 1
                        seen.add(kind)
                        if verbose:
                            print(f"volatile known {where}, expected {show(want)}")
                    else:
                        bad += 1
                        print(f"volatile FAIL  {where}, expected {show(want)}")
    gone = set(KNOWN) - seen if len(targets) == 2 else set()
    for g in sorted(gone):
        bad += 1
        print(f"volatile FAIL  the known difference for {g} is gone: take it out of KNOWN")
    if bad:
        sys.exit(f"volatile: {bad} of {done} statements access the object otherwise than the rule asks")
    print(f"volatile ok   {done} statements on {' and '.join(targets)}, with and without run-time checks: "
          + ("each accesses the object as the rule asks" if not known else
             f"{done - known} access the object as the rule asks, {known} as known otherwise"))


if __name__ == "__main__":
    main()
