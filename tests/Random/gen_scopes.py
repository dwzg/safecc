#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs in which three names, T, U and V, are typedef names,
objects, enumeration constants, parameters, members and tags in nested scopes
(C17 6.2.1, 6.2.3), to test which declaration an identifier refers to. Enumeration
constants are declared where an expression, a parameter or a member can have a
type: in sizeof, casts, controlling expressions, for clauses. Each use of a name adds
its value or its size to a sum. Each typedef has a type of another size.

usage: gen_scopes.py FROM TO DIR   writes DIR/rSSSS.c for the seeds FROM to TO-1
"""
import random
import sys

NAMES = ["T", "U", "V"]


class Gen:
    """The classes of a name: td (typedef name), en (enumeration constant), va
    (object of an arithmetic type), pt (pointer), ob (another object). The size of
    a pointer is not that of the host on RV32, so it is not used alone."""

    def __init__(self, seed):
        self.r = random.Random(f"scopes{seed}")
        self.count = 0
        self.scopes = [{}]
        # an expression that has to be constant has no value of an object
        self.constant = False

    def pick(self, xs):
        return self.r.choice(xs)

    def chance(self, p):
        return self.r.random() < p

    def num(self):
        self.count += 1
        return self.count

    def look(self, x):
        for s in reversed(self.scopes):
            if x in s:
                return s[x]
        return None

    def free(self):
        return [x for x in NAMES if x not in self.scopes[-1]]

    def typedefs(self, xs=None):
        return [x for x in (NAMES if xs is None else xs) if self.look(x) == "td"]

    def declare(self, x, c):
        self.scopes[-1][x] = c

    def inside(self, f, *a):
        self.scopes.append({})
        s = f(*a)
        self.scopes.pop()
        return s

    def use(self):
        """An expression of type int that uses a name."""
        x = self.pick(NAMES)
        c = self.look(x)
        if c is None:
            return str(self.r.randint(1, 9))
        if c == "td":
            return self.pick(["(int)sizeof(%s)", "(int)sizeof(struct { %s m; })", "(int)sizeof(const %s)",
                              "(int)sizeof(%s[2])", "(int)(sizeof(int (*)(%s)) / sizeof(void *))",
                              "(int)sizeof((%s *)0)[0]"]) % x
        if c == "pt":
            return self.pick(["(int)(sizeof %s / sizeof(void *))", "(int)(sizeof(%s) / sizeof(void *))"]) % x
        if c == "ob" or c == "va" and self.constant:
            return self.pick(["(int)sizeof %s", "(int)sizeof(%s)"]) % x
        return self.pick(["%s", "(%s)", "(int)sizeof(char[%s + 1])" if c == "en" else "%s * 1",
                          "(%s) + (1)", "-%s", "(%s) - 1", "(%s) * 2"]) % x

    def enum(self):
        """An enumeration specifier that declares one or two of the names, or nothing."""
        xs = self.free()
        self.r.shuffle(xs)
        xs = xs[:self.r.randint(1, 2)]
        if not xs:
            return None
        tag = f"E{self.num()} " if self.chance(.5) else ""
        items = []
        for x in xs:
            v = str(self.r.randint(1, 9))
            if self.chance(.4):
                c = self.look(x)
                v = {"td": f"(int)sizeof({x}) + 1", "en": f"{x} + 2"}.get(c, v)
            self.declare(x, "en")
            items.append(f"{x} = {v}")
        return "enum %s{ %s%s }" % (tag, ", ".join(items), self.pick(["", ","]))

    def expr(self, depth=2):
        a = self.r.random()
        if a < .05:
            # a function prototype has a scope of its own
            return "(int)(sizeof(int (*)(int, %s *)) / sizeof(void *))" % (self.inside(self.enum) or "int")
        if a < .25:
            e = self.enum()
            if e:
                return self.pick(["(int)sizeof(%s)", "(int)(%s)2", "(int)sizeof(struct { %s m; int n; })",
                                  "(int)_Alignof(%s)"]) % e
        if a < .55 and depth:
            left = self.expr(depth - 1)
            return "(%s) %s (%s)" % (left, self.pick("+-*"), self.expr(depth - 1))
        return self.use()

    def param(self, named):
        """A parameter and an argument for it."""
        a = self.r.random()
        xs = self.free()
        y = f"q{self.num()}"
        if a < .35 and xs:
            x = self.pick(xs)
            if self.look(x) == "td" and self.chance(.3):
                self.declare(x, "pt")
                return f"{x} *{x}", "0"
            d = self.pick(["int %s", "int *%s", "int (*%s)"] + ["int (%s)"] * (self.look(x) != "td"))
            self.declare(x, "pt" if "*" in d else "va")
            return d % x, "0" if "*" in d else "3"
        if a < .6 and xs:
            e = self.enum()
            return f"{e} {y}", "1"
        td = self.typedefs()
        if a < .8 and td:
            x = self.pick(td)
            if not named:
                return self.pick(["int (%s)", "int ((%s))", "%s", "int (*(%s))", "int (%s[2])"]) % x, ""
            return self.pick([f"{x} *{y}", f"int {y}({x})", f"int (*{y})({x})"]), "0"
        if self.chance(.4):
            old, self.constant = self.constant, True
            e = self.expr(1)
            self.constant = old
            return f"char (*{y})[({e}) * 0 + 3]", "0"
        return f"int {y}", "2"

    def params(self, named):
        """A parameter type list, its scope and the arguments."""
        self.scopes.append({})
        ps = [self.param(named) for _ in range(self.r.randint(1, 3))]
        return ", ".join(p for p, _ in ps), self.scopes.pop(), ", ".join(a for _, a in ps)

    def typedef(self, x):
        self.declare(x, "td")
        return "typedef struct { char c[%d]; } %s;" % (self.r.randint(5, 40), x)

    def decl(self):
        a = self.r.random()
        xs = self.free()
        if a < .2 and xs:
            return self.typedef(self.pick(xs))
        if a < .5 and xs:
            x = self.pick(xs)
            t = self.pick(["int", "unsigned", "const int", "long long"])
            d = self.pick(["%s", "(%s)"]) % x
            self.declare(x, "va")
            return "%s %s = %s;" % (t, d, self.pick([str(self.r.randint(1, 9)), f"(int)sizeof({x})",
                                                     f"(int)sizeof {x}"]))
        if a < .6 and self.typedefs(xs):
            x = self.pick(self.typedefs(xs))
            self.declare(x, "ob")
            return f"{x} {x} = {{ {{ 1 }} }}; r += sizeof {x};"
        if a < .7:
            if self.typedefs():
                y = f"v{self.num()}"
                d = self.pick(["%s *%s;", "%s (%s);", "%s const *%s;"])
                return d % (self.pick(self.typedefs()), y) + f" r += sizeof {'*' * ('*' in d)}{y};"
            va = [x for x in NAMES if self.look(x) in ("va", "en")]
            if va:
                return f"r += {self.pick(va)} * r;"
        if a < .8:
            x = self.pick(NAMES)
            td = self.typedefs()
            m = f"{self.pick(td)} {x};" if td else f"int {x};"
            return "struct %s { unsigned %s : 3; %s } s%d; r += sizeof s%d;" % (
                self.pick([f"S{self.num()}", ""]), self.pick([y for y in NAMES if y != x]), m,
                self.count, self.count)
        if a < .9:
            return "int p%d(%s);" % (self.num(), self.params(False)[0])
        e = self.enum()
        return e + ";" if e else ";"

    def step(self):
        return f"r = r * 3 + ({self.expr()});"

    def items(self, depth, n):
        return " ".join(self.pick([self.step, self.decl, lambda: self.stmt(depth)])()
                        for _ in range(self.r.randint(1, n)))

    def sub(self, depth):
        return self.inside(self.stmt, depth)

    def stmt(self, depth):
        a = self.r.random()
        if depth == 0 or a < .2:
            return self.step()
        if a < .3:
            return "{ %s }" % self.inside(self.items, depth - 1, 4)
        return self.inside(self.control, depth)

    def control(self, depth):
        k = self.pick(["if", "if", "else", "else", "switch", "while", "do", "for", "forD"])
        if k == "do":
            b = self.sub(depth - 1)
            return f"do {b} while (({self.expr()}, w++ < 2));"
        if k in ("for", "forD"):
            if k == "forD":
                x = self.pick(NAMES)
                self.declare(x, "va")
                i = f"int {x} = 1"
            else:
                i = f"r += {self.expr()}"
            c = self.expr()
            e = self.expr()
            return f"for ({i}; ({c}, w++ < 2); r += {e}) {self.sub(depth - 1)}"
        c = self.expr()
        b = self.sub(depth - 1)
        if k == "while":
            return f"while (({c}, w++ < 2)) {b}"
        if k == "switch":
            return f"switch ({c}) default: {b}"
        if k == "if":
            return f"if ({c}) {b}"
        if "if" in b:
            b = "{ %s }" % b
        return f"if ({c}) {b} else {self.sub(depth - 1)}"

    def fun(self, i):
        ps, scope, args = self.params(True)
        if self.chance(.4):
            # a pointer to a function is returned: its parameters are not in scope in the body
            head = f"int (*f{i}({ps}))({self.params(False)[0]})"
        else:
            head = self.pick(["unsigned f%d(%s)", "unsigned (f%d)(%s)", "unsigned ((f%d))(%s)"]) % (i, ps)
        self.scopes.append(scope)
        b = " ".join(self.stmt(2) if self.chance(.6) else self.decl() for _ in range(self.r.randint(2, 5)))
        self.scopes.pop()
        return f"{head} {{ {b} return 0; }}", f"w = 0; f{i}({args});"

    def program(self):
        out, calls = ["unsigned r = 1; int w;"], []
        for i in range(3):
            if self.free() and self.chance(.8):
                out.append(self.typedef(self.pick(self.free())))
            f, c = self.fun(i)
            out.append(f)
            calls.append(c)
        return "\n".join(out + ["int main(void) { %s return (r ^ r >> 8 ^ r >> 16) & 127; }" % " ".join(calls)]) + "\n"


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for seed in range(a, b):
        with open(f"{d}/r{seed:04d}.c", "w", encoding="utf-8") as fh:
            fh.write(Gen(seed).program())


if __name__ == "__main__":
    main()
