# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs that compute with the values of bit-fields as they are.

Usage: gen_promote.py FROM TO DIR writes DIR/rNNNN.c for the seeds FROM to
TO - 1. gen_bits.py casts every value of a bit-field, so nothing there depends
on the type that it has in an expression (C17 6.3.1.1p2, 6.7.2.1p10). Here it
does: the operands of the operators, of comma and ?:, and the values of
assignments are bit-fields of all declared types, of 1 to 32 bits, and the
programs look at signs, values and sizes. Wider ones are left out, as gcc and
clang give them different types, and so is x.f++, which clang does not promote.

The last part of a program with an odd seed is about volatile bit-fields (6.7.3p7) and the members
beside them: assignments whose right operands store to a neighbour, which often
lies in the same byte, by a call, an assignment or an increment. All members are
looked at after each. Until 2026-12-26 safecc read the bytes that a volatile
bit-field shares before it evaluated the right operand, and lost what that stored
there; no generator made such a program.

The generator knows the type and a range of the values of each expression and
takes another operator where a signed one could overflow, so no program has
undefined behaviour. With the rule safecc had until 2026-12-25, by which a
bit-field declared `long long` stayed one, 39 of the seeds 0 to 39 fail.
"""
import os
import random
import sys

DECLS = [("int", 32, True), ("unsigned", 32, False), ("long", 64, True), ("unsigned long", 64, False),
         ("long long", 64, True), ("unsigned long long", 64, False), ("short", 16, True),
         ("unsigned short", 16, False), ("signed char", 8, True), ("unsigned char", 8, False), ("_Bool", 1, False)]
# the types of values, by rank: their bits and whether they are signed
TYPES = {"int": (32, True), "uint": (32, False), "llong": (64, True), "ullong": (64, False)}
ORDER = ["int", "uint", "llong", "ullong"]
CONSTS = [("0", "int", 0), ("1", "int", 1), ("5", "int", 5), ("7", "int", 7), ("3u", "uint", 3),
          ("2LL", "llong", 2), ("1ULL", "ullong", 1), ("(short)4", "int", 4)]


def full(bits, signed):
    return (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)


def convert(t, lo, hi):
    """The range after the conversion to the type t (6.3.1.3p2)."""
    a, b = full(*TYPES[t])
    return (lo, hi) if a <= lo and hi <= b else (a, b)


def common(t, u):
    """The usual arithmetic conversions (6.3.1.8)."""
    return max(t, u, key=ORDER.index)


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.fields = []
        for _ in range(8):
            name, bits, signed = self.r.choice(DECLS)
            top = min(bits, 32)
            self.fields.append((name, 1 if bits == 1 else self.r.choice([1, 3, top, top, self.r.randint(1, top)]), signed))

    def value(self, i):
        """The type and the range of field i in an expression."""
        _, width, signed = self.fields[i]
        return ("int" if signed or width < 32 else "uint", *full(width, signed))

    def binary(self, op, a, b):
        """The expression a op b, or none where it could overflow."""
        (s, t, lo, hi), (s2, t2, lo2, hi2) = a, b
        text = f"({s} {op} {s2})"
        if op in ("<", ">", ">=", "=="):
            return text, "int", 0, 1
        u = common(t, t2)
        lo, hi = convert(u, lo, hi)
        lo2, hi2 = convert(u, lo2, hi2)
        signed = TYPES[u][1]
        if op in "&|^":
            k = max(x.bit_length() if x >= 0 else (~x).bit_length() for x in (lo, hi, lo2, hi2))
            return text, u, 0 if lo >= 0 and lo2 >= 0 else -(1 << k), (1 << k) - 1
        if op == "+":
            ends = [lo + lo2, hi + hi2]
        elif op == "-":
            ends = [lo - hi2, hi - lo2]
        else:
            ends = [x * y for x in (lo, hi) for y in (lo2, hi2)]
        a, b = full(*TYPES[u])
        if a <= min(ends) and max(ends) <= b:
            return text, u, min(ends), max(ends)
        return None if signed else (text, u, a, b)

    def leaf(self):
        r, i = self.r, self.r.randrange(8)
        q = r.random()
        if q < 0.6:
            return (f"x.f{i}", *self.value(i))
        if q < 0.7:
            return (f"p->f{i}", *self.value(i))
        if q < 0.8:
            return (f"(0, x.f{i})", *self.value(i))
        if q < 0.9:
            j = r.randrange(8)
            (t, lo, hi), (t2, lo2, hi2) = self.value(i), self.value(j)
            u = common(t, t2)
            lo, hi = convert(u, lo, hi)
            lo2, hi2 = convert(u, lo2, hi2)
            return f"(k ? x.f{i} : x.f{j})", u, min(lo, lo2), max(hi, hi2)
        s, t, v = r.choice(CONSTS)
        return s, t, v, v

    def expr(self, depth):
        r = self.r
        if depth == 0:
            return self.leaf()
        q = r.random()
        a = self.expr(depth - 1)
        s, t, lo, hi = a
        bits, signed = TYPES[t]
        if q < 0.15 and not (signed and lo == full(bits, True)[0]):
            return (f"(-{s})", t, -hi, -lo) if signed else (f"(-{s})", t, *full(bits, False))
        if q < 0.25:
            return (f"(~{s})", t, ~hi, ~lo) if signed else (f"(~{s})", t, *full(bits, False))
        if q < 0.33:
            n = r.randint(0, 7)
            return f"({s} >> {n})", t, lo >> n, hi >> n
        if q < 0.4:
            d, u, v = r.choice([("3", "int", 3), ("-2", "int", -2), ("5u", "uint", 5), ("7LL", "llong", 7)])
            u = common(t, u)
            lo, hi = convert(u, lo, hi)
            w = v if TYPES[u][1] or v >= 0 else v + (1 << TYPES[u][0])
            ends = [abs(x) // abs(w) * (1 if (x < 0) == (w < 0) else -1) for x in (lo, hi)]
            return f"({s} / {d})", u, min(ends + [0]), max(ends + [0])
        b = self.expr(depth - 1)
        op = r.choice(["+", "-", "*", "&", "|", "^", "<", ">", ">=", "==", "-", "-"])
        return self.binary(op, a, b) or self.binary(r.choice("&|^"), a, b)

    def sign(self, e):
        """Whether e - 5 is negative, where e - 5 is defined."""
        d = self.binary("-", e, ("5", "int", 5, 5))
        return f"mix({d[0]} < 0);" if d else f"mix({e[0]} < 5u);"

    def volatiles(self, seed):
        """The declarations and the statements for volatile bit-fields, from random
        numbers of their own."""
        r = random.Random(f"volatile {seed}")
        n = r.randint(3, 7)
        fs = []
        for _ in range(n):
            name, bits, signed = r.choice(DECLS)
            top = min(bits, 32)
            fs.append((name, 1 if bits == 1 else min(top, r.choice([1, 2, 3, 5, 7, 9, 12, top])), signed, r.random() < 0.5))
        whole = r.random() < 0.3
        if not whole and not any(v for _, _, _, v in fs):
            # one at least is volatile. Without one the program is in the fragment of the surface
            # semantics, which takes `y.f0 ^= (y.f1 = 5)` for unsequenced if the two share a byte
            fs[0] = (*fs[0][:3], True)
        members = " ".join(f"{'volatile ' if v and not whole else ''}{d} f{i} : {w};" for i, (d, w, _, v) in enumerate(fs))
        const = lambda: str(r.choice([0, 1, 2, 5, 21, 85, 341, 5461, 1431655765]))
        # a function for each member, which stores in it
        out = [f"struct v {{ {members} }};", f"static {'volatile ' if whole else ''}struct v y;"]
        out += [f"static int s{j}(int c) {{ y.f{j} = c; return c >> 1; }}" for j in range(n)]
        stmts = []
        for _ in range(14):
            i, j = r.sample(range(n), 2)
            _, w, signed, _ = fs[i]
            op = r.choice(["=", "=", "=", "|=", "^=", "&=", "+=" if w < 31 else "="])
            e = r.choice([f"s{j}({const()})", f"(s{j}({const()}), {const()})", f"(y.f{j} = {const()}, {const()})",
                          f"(y.f{j} = {const()})", f"(k = s{j}({const()})) + 1", f"s{j}({const()}) + 0.5"])
            if op[0] in "|^&" and e.endswith("0.5"):
                op = "="
            if "0.5" in e and (w < 32 or signed or op != "="):
                e = f"(s{j}(5), 6.5)"        # in the range of the type (6.3.1.4p1)
                op = "=" if w > 3 else "|="
                e = e if w > 3 else f"s{j}(5)"
            lhs = r.choice([f"y.f{i}", f"y.f{i}", f"q->f{i}", f"(k++, q)->f{i}" if "k" not in e else f"q->f{i}"])
            stmts.append(f"  {lhs} {op} {e}; " + " ".join(f"mix(y.f{k});" for k in range(n)))
        return out, [f"  {'volatile ' if whole else ''}struct v *q = &y; k = 0;"] + stmts + ["  mix(k);"]

    def program(self, seed):
        r = self.r
        # only those of odd seeds: a program with volatile bit-fields is not in the fragment
        # of the surface semantics, and the others are to be run in it
        decls, stmts = self.volatiles(seed) if seed % 2 else ([], [])
        members = " ".join(f"{d} f{i} : {w};" for i, (d, w, _) in enumerate(self.fields))
        out = ["static unsigned h;",
               "static void mix(unsigned long long v) { h = h * 31u + (unsigned)v; h = h * 31u + (unsigned)(v >> 32); }",
               f"struct s {{ {members} }};", *decls, "int main(void)", "{", "  struct s x = { 0 }, *p = &x;", "  int k = 0;",
               "  for (int t = 0; t < 4; t++) {", "    k = t & 1;"]
        for i in range(8):
            out.append(f"    x.f{i} = {r.randrange(1 << 31)} >> {r.randint(0, 30)};")
        for _ in range(12):
            e = self.expr(r.randint(1, 3))
            out.append(f"    mix({e[0]} < 0); mix({e[0]}); mix(sizeof({self.expr(1)[0]}));")
        for _ in range(4):
            i = r.randrange(8)
            e, op = self.expr(1), r.choice(["", "+", "-", "^", "|"])
            if op and not self.binary(op, (f"x.f{i}", *self.value(i)), e):
                op = ""
            out.append("    " + self.sign((f"(x.f{i} {op}= {e[0]})", *self.value(i))))
            j = r.randrange(8)
            if self.binary("+", (f"x.f{j}", *self.value(j)), ("1", "int", 1, 1)):
                out.append(f"    mix(++x.f{j} > 3); " + self.sign((f"(--x.f{j})", *self.value(j)))
                           if self.binary("-", (f"x.f{j}", *self.value(j)), ("1", "int", 1, 1)) else f"    mix(++x.f{j} > 3);")
        out += ["  }", *stmts, "  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255u);", "}", ""]
        return "\n".join(out)


def main():
    first, last, where = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(where, exist_ok=True)
    for seed in range(first, last):
        with open(os.path.join(where, f"r{seed:04d}.c"), "w", encoding="utf-8") as f:
            f.write(Gen(seed).program(seed))


if __name__ == "__main__":
    main()
