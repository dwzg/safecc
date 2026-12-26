#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs that add up the sizes, signs and values of constants and
string literals, for translation phases 5 to 7 (C17 5.1.1.2p1): integer constants
near the limits of the types (6.4.4.1p5), character constants with escape
sequences and universal character names (6.4.4.4), adjacent string literals with
encoding prefixes (6.4.5p5), digraphs (6.4.6p3).

There is no suffix `L`, since `long` has 32 bits on RV32. What is
implementation-defined is what gcc and clang do on RISC-V, but for character
constants of several characters, which differ, so there are none.

usage: gen_tokens.py FROM TO DIR   writes DIR/rSSSS.c for the seeds FROM to TO-1
"""
import random
import re
import sys

EDGES = [0, 1, 7, 8, 9, 127, 128, 255, 256, 32767, 65535, 65536, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**63 - 1]
SIMPLE = {"\\n": 10, "\\t": 9, "\\\\": 92, "\\'": 39, '\\"': 34, "\\?": 63, "\\a": 7, "\\v": 11}
# characters of one to four bytes in UTF-8
WIDE = ["a", "0", "7", "f", "G", " ", "#", "é", "€", "中", "\U0001f600"]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(f"tokens{seed}")

    def pick(self, xs):
        return self.r.choice(xs)

    def integer(self):
        v = max(0, self.pick(EDGES) + self.r.randint(-2, 2)) if self.r.random() < .7 else self.r.getrandbits(63)
        u = self.r.random() < .4
        if u and self.r.random() < .3:
            v = 2**64 - 1 - self.r.randint(0, 3)
        v = min(v, 2**64 - 1 if u else 2**63 - 1)
        s = self.pick([str(v), f"0{v:o}", f"0x{v:x}", f"0X{v:X}"])
        t = self.pick(["", "ll", "LL"])
        return s + (self.pick([self.pick("uU") + t, t + self.pick("uU")]) if u else t)

    def escape(self, bits):
        """A numeric escape sequence for an element of `bits` bits."""
        k = self.r.random()
        if k < .5:
            v = self.r.randrange(min(2**bits, 512))
            return "\\" + f"{v:o}".rjust(self.pick([1, 2, 3]), "0")[:3]
        return "\\x" + f"{self.r.randrange(2**bits if bits < 32 else 2**31):x}"

    def char(self, bits, narrow):
        k = self.r.random()
        if k < .3:
            return self.pick(sorted(SIMPLE))
        if k < .6:
            return self.escape(bits)
        c = self.pick(WIDE[:7] if narrow else WIDE)
        if ord(c) >= 0xA0 and self.r.random() < .5:
            return f"\\u{ord(c):04x}" if ord(c) < 0x10000 else f"\\U{ord(c):08x}"
        return c

    def constant(self):
        p = self.pick(["", "", "L", "u", "U"])
        c = self.char({"": 8, "u": 16}.get(p, 32), p == "" or p == "u")
        return f"{p}'{c}'"

    def string(self):
        """Adjacent literals, some with the prefix of the string."""
        p = self.pick(["", "u8", "L", "u", "U"])
        n = self.r.randint(1, 4)
        have = [p != "" and self.r.random() < .5 for _ in range(n)]
        if p and not any(have):
            have[self.r.randrange(n)] = True
        bits = {"u": 16, "L": 32, "U": 32}.get(p, 8)
        out = []
        for h in have:
            cs = ""
            for _ in range(self.r.randint(0, 4)):
                c, last = self.char(bits, False), cs.rfind("\\x")
                # a hexadecimal escape sequence takes all digits that follow (6.4.4.4p7)
                if last >= 0 and all(d in "0123456789abcdef" for d in cs[last + 2:] + c):
                    cs += " "
                # and an octal one up to three
                elif c[0] in "01234567" and re.search(r"\\[0-7]{1,2}$", cs):
                    cs += " "
                cs += c
            out.append((p if h else "") + '"' + cs + '"')
        return self.pick([" ", "", " /**/ "]).join(out) if n > 1 and all(not h for h in have[1:]) else " ".join(out)

    def program(self):
        o = ["#define CON(c) (h = h * 31u + (unsigned)sizeof(c) * 2u + ((c) * 0 - 1 < 0), h = h * 31u + (unsigned)(c),"
             " h = h * 31u + (unsigned)((unsigned long long)(c) >> 32))",
             "#define STR(s) (h = h * 31u + (unsigned)sizeof(s) * 8u + (unsigned)sizeof((s)[0]), \\",
             "  n = (int)(sizeof(s) / sizeof((s)[0])), sum(s, (int)sizeof((s)[0]), n))",
             "static unsigned h = 1u; static int n;",
             "static void sum(const void *p, int size, int n) <%",
             "  for (int i = 0; i < n; i++)",
             "    h = h * 31u + (size == 1 ? (unsigned)((const unsigned char *)p)<:i:>",
             "      : size == 2 ? (unsigned)((const unsigned short *)p)[i] : ((const unsigned *)p)[i]);",
             "%>", "int main(void) {"]
        for _ in range(self.r.randint(6, 14)):
            k = self.r.random()
            o.append(f"  CON({self.integer()});" if k < .4 else f"  CON({self.constant()});" if k < .65
                     else f"  STR({self.string()});")
        return "\n".join(o + ["  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 127u);", "}"]) + "\n"


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for seed in range(a, b):
        with open(f"{d}/r{seed:04d}.c", "w", encoding="utf-8") as fh:
            fh.write(Gen(seed).program())


if __name__ == "__main__":
    main()
