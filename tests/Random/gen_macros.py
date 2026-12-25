# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random texts for the preprocessor (C17 6.10), for scripts/difftest-random.sh.

Usage: gen_macros.py FROM TO DIR   (one file for each seed)

Each file has
- object-like and function-like macros that use each other, themselves, `#`,
  `##`, empty arguments and `__VA_ARGS__`, and text that uses them: nested
  invocations, over several lines, with a name at the end of an expansion whose
  `(` comes from the rest of the text. The macros `xs` and `s` turn some of the
  results into strings, so that the white space counts too;
- `#if` expressions, whose value the generator computes itself: in intmax_t
  and uintmax_t (6.10.1p4), with undefined operations only in operands that are
  not evaluated. A wrong value puts the token WRONG into the text;
- nested conditional groups, of which the generator knows which are taken.

The texts are not C programs. The test is that the preprocessing tokens after
phase 4 are those of another preprocessor. The pastes always give a token. The
standard leaves open whether a macro is replaced in its own replacement when
its arguments come partly from the text after it (6.10.3.4p4); such texts occur
too, and gcc, clang and safecc make the same choice.
"""
import random
import sys

M = 1 << 64


def signed(v):
    return v - M if v >= 1 << 63 else v


class Bad(Exception):
    pass


class If:
    """Random #if expressions with their values: (text, thunk) where the thunk
    gives (value, unsigned) or raises Bad where the operation is undefined."""

    def __init__(self, r):
        self.r = r

    def const(self):
        r = self.r
        k = r.randrange(9)
        if k == 0:
            v = r.choice([(1 << 63) - 1, 1 << 62, (1 << 63) - 2, 1 << 32])
            return str(v), v, False
        if k == 1:
            v = r.choice([M - 1, 1 << 63, M - 2, 1])
            return r.choice(["%du", "%dU", "%duLL", "%dul"]) % v, v, True
        if k == 2:
            v = r.choice([M - 1, 1 << 63, 255, 0x7fff])
            return r.choice(["0x%x", "0X%X"]) % v, v, v >= 1 << 63
        if k == 3:
            v = r.randrange(1 << 12)
            return "0%o" % v, v, False
        if k == 4:
            return r.choice(["undef", "int", "MACRO_NO"]), 0, False
        v = r.randrange(9)
        return str(v), v, False

    def gen(self, d):
        """text, type is unsigned, thunk for the value"""
        r = self.r
        k = r.randrange(12) if d > 0 else 0
        if k <= 1:
            t, v, u = self.const()
            return t, u, lambda: v
        if k == 2:
            t, u, f = self.gen(d - 1)
            op = r.choice("+-~!")

            def un():
                v = f()
                if op == "+":
                    return v
                if op == "!":
                    return int(v == 0)
                w = -v if op == "-" else (M - 1 - v if u else -v - 1)
                return self.fit(w, u)
            return op + " " + self.par(t), (False if op == "!" else u), un
        if k == 3:
            c, _, fc = self.gen(d - 1)
            a, ua, fa = self.gen(d - 1)
            b, ub, fb = self.gen(d - 1)
            u = ua or ub
            return ("%s ? %s : %s" % (self.par(c), self.par(a), self.par(b)), u,
                    lambda: self.conv(fa() if fc() != 0 else fb(), u))
        a, ua, fa = self.gen(d - 1)
        b, ub, fb = self.gen(d - 1)
        op = r.choice(["+", "-", "*", "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=",
                       "&", "^", "|", "&&", "||"])
        t = "%s %s %s" % (self.par(a), op, self.par(b))
        if op == "&&":
            return t, False, lambda: int(fa() != 0 and fb() != 0)
        if op == "||":
            return t, False, lambda: int(fa() != 0 or fb() != 0)
        if op in ("<<", ">>"):
            def sh():
                x, y = fa(), fb()
                if not 0 <= y < 64:
                    raise Bad
                if op == ">>":
                    if x < 0:
                        raise Bad  # implementation-defined (6.5.7p5)
                    return x >> y
                if x < 0:
                    raise Bad
                return self.fit(x << y, ua)
            return t, ua, sh
        u = ua or ub

        def ar():
            x, y = self.conv(fa(), u), self.conv(fb(), u)
            if op in ("<", ">", "<=", ">=", "==", "!="):
                return int({"<": x < y, ">": x > y, "<=": x <= y, ">=": x >= y, "==": x == y,
                            "!=": x != y}[op])
            if op in ("/", "%"):
                if y == 0 or (x == -(1 << 63) and y == -1):
                    raise Bad
                q = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
                return q if op == "/" else x - q * y
            if op in "&^|":
                w = {"&": x & y, "^": x ^ y, "|": x | y}[op]
                return w
            return self.fit({"+": x + y, "-": x - y, "*": x * y}[op], u)
        return t, u and op not in ("<", ">", "<=", ">=", "==", "!="), ar

    def par(self, t):
        return t if t.isalnum() else "(" + t + ")"

    @staticmethod
    def conv(v, u):
        return v % M if u else v

    @staticmethod
    def fit(v, u):
        if u:
            return v % M
        if not -(1 << 63) <= v < 1 << 63:
            raise Bad
        return v

    def one(self):
        while True:
            t, u, f = self.gen(self.r.randrange(1, 5))
            try:
                return t, bool(f())
            except Bad:
                pass


class Macros:
    def __init__(self, r):
        self.r = r
        self.obj = ["A", "B", "C", "D"][:r.randrange(1, 5)]
        self.fn = {}
        for n in ["f", "g", "h", "k"][:r.randrange(1, 5)]:
            self.fn[n] = (["x", "y", "z"][:r.randrange(0, 4)], r.random() < 0.25)

    def ws(self):
        return self.r.choice(["", " ", " ", "  "])

    def word(self):
        r = self.r
        return r.choice(["p", "q", "1", "2", "+", "-", "[", "]", ";", "'c'", '"s"', "E", "&"])

    def body(self, ps, va):
        """a replacement list"""
        r = self.r
        names = ps + (["__VA_ARGS__"] if va else [])
        out = []
        for _ in range(r.randrange(0, 6)):
            k = r.randrange(10)
            if k == 0 and ps:
                # a paste: a parameter that is an identifier, a number or empty
                # at the ends gives a token with letters and digits around it
                a = r.choice(["w", "w1"])
                b = r.choice(["2", "v"])
                out.append(r.choice(["%s ## %s", "%s##%s", "%s ##%s"]) % (a, b))
            elif k == 1 and names:
                out.append(r.choice(["#", "# "]) + r.choice(names))
            elif k <= 4 and names:
                out.append(r.choice(names))
            elif k == 5:
                out.append(r.choice(self.obj))
            elif k == 6:
                out.append(self.call(0, names))
            elif k == 7:
                out.append(r.choice(list(self.fn)))
            else:
                out.append(self.word())
            out.append(self.ws())
        t = "".join(self.join(out))
        return t.strip()

    def join(self, parts):
        """put white space where two parts would be one token"""
        out = []
        for p in parts:
            if not p:
                continue
            if out and (out[-1][-1].isalnum() or out[-1][-1] == "_") and \
                    (p[0].isalnum() or p[0] in "_'\""):
                out.append(" ")
            if out and out[-1][-1] in "+-&#" and p[0] == out[-1][-1]:
                out.append(" ")
            out.append(p)
        return out

    def arg(self, d, extra):
        r = self.r
        out = []
        for _ in range(r.randrange(0, 4)):
            k = r.randrange(9)
            if k <= 2:
                out.append(self.word())
            elif k == 3:
                out.append(r.choice(self.obj))
            elif k == 4:
                out.append(r.choice(list(self.fn)))
            elif k == 5 and d > 0:
                out.append(self.call(d - 1, extra))
            elif k == 6:
                out.append("(" + r.choice(["p,q", ",", "", "A B", "(1)"]) + ")")
            elif extra:
                out.append(r.choice(extra))
            out.append(self.ws())
        return "".join(self.join(out))

    def call(self, d, extra=()):
        r = self.r
        n = r.choice(list(self.fn))
        ps, va = self.fn[n]
        k = len(ps) + (r.randrange(1, 4) if va else 0)
        args = [self.arg(d, list(extra)) for _ in range(k)]
        if not ps and not va:
            return n + r.choice(["()", " ( )", "()"])
        sep = r.choice([",", ", ", " ,"])
        return n + r.choice(["", "", " "]) + "(" + self.ws() + sep.join(args) + self.ws() + ")"

    def paste(self):
        """definitions and text with `##` on parameters, which always gives a token"""
        r = self.r
        o = ["#define cat(x,y) x ## y", "#define cat3(x,y,z) x##y ##z",
             "#define xcat(x,y) cat(x,y)", "#define wA A B", "#define pf f"]
        a = ["", "w", "p", "A", "f", "x1"]
        b = ["", "A", "f", "1", "23", "v w", "q +"]
        for _ in range(3):
            k = r.randrange(3)
            if k == 0:
                o.append("cat(%s,%s) s(cat(%s,%s))" % (r.choice(a), r.choice(b), r.choice(a), r.choice(b)))
            elif k == 1:
                o.append("cat3(%s, %s,%s)" % (r.choice(a), r.choice(["", "A", "1", "z"]), r.choice(b)))
            else:
                o.append("xcat(%s,%s)(1) xs(xcat(E,%s))" % (r.choice(["w", "p", "E"]), r.choice(["E", "q", "7"]),
                                                              r.choice(["E", "q", "7"])))
        return o

    def text(self):
        r = self.r
        o = ["#define s(x) #x", "#define xs(x) s(x)" if r.random() < 0.7 else "#define xs(...) s((__VA_ARGS__))",
             "#define E"]
        for n in self.obj:
            o.append("#define %s %s" % (n, self.body([], False)))
        for n, (ps, va) in self.fn.items():
            o.append("#define %s(%s) %s" % (n, ",".join(ps + (["..."] if va else [])), self.body(ps, va)))
        for _ in range(r.randrange(3, 8)):
            t = self.call(2) if r.random() < 0.7 else self.arg(2, [])
            if r.random() < 0.4:
                t += r.choice(["(1)", " (p)(2)", "(,)", "()"])
            if r.random() < 0.3:
                t = "(" + t + ")"
            if r.random() < 0.4:
                t = "xs((" + t + "))"
            if r.random() < 0.2:
                t = t.replace(" ", "\n", 1)
            o.append(t)
            if r.random() < 0.15:
                n = r.choice(self.obj)
                o += ["#undef " + n, "#define %s %s" % (n, self.body([], False))]
            if r.random() < 0.2:
                o += self.paste()
                o += ["#undef " + n for n in ("cat", "cat3", "xcat", "wA", "pf")]
        return o


def groups(r, d, e, o, on):
    """nested if-sections; `on` says whether the text around is taken"""
    for _ in range(r.randrange(1, 4)):
        if d == 0 or r.random() < 0.4:
            o.append("ok%d" % r.randrange(100) if on else r.choice(["WRONG", "#error WRONG", "#include", "#foo 3"]))
            continue
        taken = False
        for i in range(r.randrange(1, 4)):
            word = "if" if i == 0 else "elif"
            if i == 0 and r.random() < 0.3:
                neg, nm = r.random() < 0.5, r.choice(["DEF", "NODEF"])
                o.append(("#ifndef " if neg else "#ifdef ") + nm)
                v = (nm == "DEF") != neg
            elif not on or taken:
                # not evaluated: it may be anything (6.10.1p6)
                o.append("#%s %s" % (word, r.choice(["1/0", "1", "0", "x y z"])))
                v = False
            else:
                t, v = e.one()
                if r.random() < 0.3:
                    c = r.random() < 0.5
                    t = "(%s) %s defined%s" % (t, "&&" if c else "||", r.choice([" DEF", "(DEF)", " ( NODEF )"]))
                    dv = "NODEF" not in t
                    v = (v and dv) if c else (v or dv)
                o.append("#%s %s" % (word, t))
            groups(r, d - 1, e, o, on and v and not taken)
            taken = taken or v
        if r.random() < 0.6:
            o.append("#else")
            groups(r, d - 1, e, o, on and not taken)
        o.append("#endif")


def main():
    lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for seed in range(lo, hi):
        r = random.Random(seed)
        o = ["#define DEF 0"]
        o += Macros(r).text()
        o += ["#undef E", "#define E"]
        groups(r, 3, If(r), o, True)
        open("%s/r%04d.c" % (out, seed), "w").write("\n".join(o) + "\n")


if __name__ == "__main__":
    main()
