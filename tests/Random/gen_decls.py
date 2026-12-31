#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with declarations that safecc writes in another way before
it compiles them or gives them a meaning (safecc.Front.Rewrite, NameLits):
functions with up to 14 parameters of all kinds of types, declared before or
not; objects and functions declared with extern in blocks; register and auto;
compound literals outside functions; types that a typedef in a block defines;
static assertions in blocks; bit-fields of the values of calls, of objects
without an initializer, and in the initializers of static objects; functions that
are only declared, whose names the program gives to other things as well;
pointers at file scope to a structure that is completed later; and arrays at file
scope that are used before a declaration gives them a size; and type names with function
and array declarators in casts, sizeof and generic selections; and structure and union types,
with a tag or without, that a declaration with several declarators defines, after qualifiers,
typedef or static, in nested blocks and in for statements. All behaviour is defined: arithmetic is unsigned, and
converted by assignment.

usage: gen_decls.py FROM TO DIR   writes DIR/rSSSS.c for the seeds FROM to TO-1
"""
import random
import sys

INTS = ["int", "unsigned", "unsigned char", "short", "signed char", "unsigned short", "long long", "_Bool", "unsigned long long"]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(f"decls{seed}")
        self.n = 0
        # its own numbers, so that the rest of a program is that of its seed
        self.more = random.Random(f"more{seed}")
        self.sizes = random.Random(f"sizes{seed}")
        self.types = random.Random(f"types{seed}")

    def pick(self, xs):
        return self.r.choice(xs)

    def num(self):
        return self.pick([0, 1, 2, 3, 7, 100, 127, 200, 255, 256, 1000, 32767, 65535, 70000])

    def param(self, x):
        """A parameter named x: its declaration, a use of it that is an unsigned
        number, a statement that changes it, and how to make an argument."""
        r = self.r
        k = r.randrange(10)
        q = self.pick(["", "", "", "register ", "const "])
        if k < 4:
            t = self.pick(INTS)
            ch = f"{x} += {r.randrange(1, 9)};" if q != "const " and t != "_Bool" else ""
            if ch and q == "" and r.random() < 0.4:
                ch = f"{{ {t} *q = &{x}; *q ^= {r.randrange(1, 100)}; }}" if t != "_Bool" else ch
            return f"{q}{t} {x}", f"(unsigned){x}", ch, lambda: f"{self.num()}" if r.random() < 0.6 else self.arg()
        if k == 4:
            return f"struct s {x}", f"({x}.a + (unsigned){x}.c * 3u)", f"{x}.a++;", lambda: self.pick(["gs", "mk(9)", "(struct s){ 4, 5 }"])
        if k == 5:
            n = self.pick(["", "4", "static 2", "const"])
            return f"int {x}[{n}]", f"((unsigned){x}[1] + (unsigned)sizeof {x} % 2u)", f"{x}[0] += 3;" + ("" if n == "const" else f" {x}++;" if r.random() < 0.3 else ""), \
                lambda: self.pick(["ga", "(int[]){ 1, 2, 3, 4 }", "gl"])
        if k == 6:
            return f"const char *{x}", f"(unsigned){x}[0]", "", lambda: self.pick(['"abc"', '"z" "y"', "gc"])
        if k == 7:
            return f"unsigned (*{x})(unsigned)", f"{x}(3)", "", lambda: self.pick(["twice", "&half", "twice"])
        if k == 8:
            t = self.pick(["double", "float"])
            return f"{t} {x}", f"(unsigned){x}", f"{x} += 1.5;", lambda: self.pick(["2.5", "7", "100.25", "0.5f"])
        return f"const int {x}[][2]", f"(unsigned){x}[1][0]", "", lambda: self.pick(["gm", "gm"])

    def arg(self):
        return self.pick(["ga[2]", "gs.a", "twice(5)", "mk(3).b", "mk(70).c", "gl[1]", "(int)gc[1]", "gu.f"])

    def function(self, i):
        r = self.r
        n = self.pick([3, 7, 8, 9, 9, 10, 11, 12, 14])
        ps = [self.param(f"p{j}") for j in range(n)]
        head = f"static unsigned f{i}({', '.join(p[0] for p in ps)})"
        proto = ", ".join(p[0].replace("register ", "") for p in ps) if r.random() < 0.5 else None
        b = []
        b.append(f"  {self.pick(['', 'register ', 'auto '])}unsigned r = {r.randrange(100)}u;")
        if r.random() < 0.4:
            b.append("  extern int later; r += (unsigned)later;")
        if r.random() < 0.3:
            b.append("  unsigned beyond(unsigned x); r += beyond(r);")
        if r.random() < 0.3:
            b.append("  { extern int later; later++; }")
        if r.random() < 0.4:
            m = r.randrange(1, 60)
            b.append(f"  typedef struct {{ unsigned char x; int y[2]; unsigned z : 6; }} loc; loc v; v.z = {m}; v.y[1] = {m}; r += v.z + (unsigned)v.y[1];")
            b.append("  _Static_assert(sizeof(loc) == 16 && sizeof v.y == 8, \"layout\");")
        if r.random() < 0.5:
            b.append(f"  struct bf w; w.lo = {r.randrange(8)}; w.hi = r; w.lo ^= 5u; r = r * 7u + w.lo + w.hi + gt[2].hi + gt[0].lo;")
        order = list(range(n))
        r.shuffle(order)
        for j in order:
            if ps[j][2] and r.random() < 0.5:
                b.append(f"  {ps[j][2]}")
            b.append(f"  r = r * 31u + {ps[j][1]};")
        if i and r.random() < 0.6:
            b.append(f"  if (r % 2u) r ^= {self.call(r.randrange(i))};")
        b.append("  return r;")
        self.args[i] = [p[3] for p in ps]
        return (f"{head[:head.index('(')]}({proto});" if proto else None), head + "\n{\n" + "\n".join(b) + "\n}"

    def call(self, i):
        return f"f{i}({', '.join(a() for a in self.args[i])})"

    def unused(self):
        """Declarations of functions that the program neither defines nor uses. Their names are those of
        parameters, members, objects and types of blocks, or of nothing else."""
        m = self.more
        out = []
        for f in m.sample(["p0", "p2", "p5", "v", "w", "q", "lo", "hi", "loc", "h", "r", "e", "nobody", "x", "next"], m.randrange(5)):
            ps = m.sample(["int a", "const char *restrict fmt", "struct s v", "unsigned (*cb)(unsigned r, int)", "int m[][2]", "int n[static 3]", "register char x",
                           "struct bf *w", "double", "const struct link *p0", "long long y", "void *"], m.randrange(1, 11))
            t = m.choice(["int ", "void ", "struct s ", "const char *", "struct link *", "double ", "_Bool "])
            d = f"{m.choice(['', '', 'extern ', 'static '])}{m.choice(['', '', '', '_Noreturn '])}{t}{f}({', '.join(ps)}{m.choice(['', '', ', ...'])});"
            out += [d] * m.choice([1, 1, 2])
        return out

    def later(self):
        """Pointers to a structure before its definition: what stands before the functions, and what main does with them."""
        m = self.more
        al = m.random() < 0.5
        t = "node" if al else "struct node"
        zero = m.choice(["", " = 0", " = (void *)0"])
        out = ["struct node;"] if m.random() < 0.6 else []
        out += ["typedef struct node node;"] if al else []
        out.append(m.choice([f"static {t} *head{zero}, *tab[3];", f"static {t} *head{zero}; {t} *tab[3];", f"{t} *tab[3]; static {t} *const none = 0, *head{zero};"]))
        out += m.choice([[], ["static int between;"], [f"int length(const {t} *p);"] if al or out[0] == "struct node;" else []])
        out.append("struct node { int v; struct node *next; _Bool last; };")
        k = m.randrange(3)
        return out, [f"  {t} n1 = {{ {m.randrange(90)}, head, head }}, n2 = {{ {m.randrange(90)}, &n1, tab[1] }};", f"  head = &n2; tab[{k}] = head->next;",
                     f"  _Bool full = tab[{m.randrange(3)}]; n1.last = head;",
                     f"  h = h * 7u + (unsigned)(tab[{k}]->v + 3 * head->v) + n1.last * 2u + n2.last + full * 5u;"]

    def open(self):
        """Arrays without a size: their declarations with a function that uses them, and the declarations that complete them."""
        m = self.sizes
        n = m.randrange(2, 6)
        ints = ", ".join(str(m.randrange(90)) for _ in range(n))
        ks = {
            "oi": ("int", "[]", m.choice([f"[{n}] = {{ {ints} }}", f"[] = {{ {ints} }}", f"[{n}u] = {{ [1] = 7 }}", f"[{n}]"]), "(unsigned)oi[{i}]"),
            "os": ("struct s", "[]", m.choice([f"[{n}]", "[] = { " + ", ".join(f"{{ {m.randrange(90)}, 1, {m.randrange(32)} }}" for _ in range(n)) + " }"]), "os[{i}].a + os[{i}].b"),
            "oc": ("const char *const", "[]", "[] = { " + ", ".join(f'"{m.choice("abcxyz")}{k}"' for k in range(n)) + " }", "(unsigned)oc[{i}][1]"),
            "om": ("unsigned", "[][2]", m.choice([f"[{n}][2]", f"[{n} + 1][2] = {{ {ints} }}", "[][2] = { " + ", ".join(f"{{ {k}, {m.randrange(90)} }}" for k in range(n)) + " }"]), "*(*(om + {i}) + 1)"),
        }
        first, last, use = [], [], []
        for x in m.sample(sorted(ks), m.randrange(1, 5)):
            t, d, full, e = ks[x]
            first += [f"{m.choice(['', 'extern '])}{t} {x}{d};"] * m.choice([1, 1, 2])
            last += [f"{t} {x}{full};"] + ([f"extern {t} {x}{d};"] if m.random() < 0.3 else [])
            use.append(e.format(i=m.randrange(n)))
            if t in ("int", "unsigned") and m.random() < 0.6:
                use.append(f"(unsigned)++{x}{'[0]' if t == 'int' else '[1][0]'}")
        first.append("int lone[];")
        # what the names in these type names mean is the same in each program, but not each time in the same declaration
        types = ["((unsigned (*)(unsigned))twice)(h)", "((unsigned (*)(unsigned x))(void (*)(void))half)(h)", "(*(const int (*)[2])gm[1])[1]", "((const int (*)[2])(const void *)gm)[1][0]",
                 f"sizeof(short[{m.randrange(1, 9)}])", f"sizeof(struct s (*[{m.randrange(1, 9)}])(struct bf *)) / sizeof(void *)", "_Alignof(struct s[2])",
                 "_Generic(half, unsigned (*)(int): 3, unsigned (*)(unsigned): 4)", "_Generic(&gm, int (*)[2][2]: 5, const int (*)[2][2]: 6, default: 7)",
                 "((int (*)(void))0 == 0)"]
        use += [f"(unsigned){t}" for t in m.sample(types, m.randrange(1, 6))]
        m.shuffle(use)
        body = " ".join(f"h = h * 31u + ({u});" for u in use)
        return first + [f"static unsigned opened(unsigned h) {{ {body} return h + (unsigned)lone[0]++; }}"], last

    def define(self, k, use):
        """A declaration that defines a type and declares up to four things of it, with the uses of them."""
        m = self.types
        u = m.choice(["struct", "struct", "union"])
        ms = [(f"m{i}", m.choice(INTS), m.choice(["", "", "[2]", "[3]"])) for i in range(m.randrange(1, 4))]
        su = f"{u} {m.choice(['', '', f't{k} '])}{{ {' '.join(f'{ty} {x}{a};' for x, ty, a in ms)} }}"
        x, ty, a = ms[0]
        elem = f".{x}" + ("[1]" if a else "")
        val = lambda: "{ " + (f"{{ {m.randrange(100)}, {self.small(ty)} }}" if a else self.small(ty)) + " }"
        if m.random() < 0.35:
            q = m.choice(["", "", "const ", "volatile "])
            out = [f"typedef {q}{su} T{k}, *P{k}, A{k}[2];", f"T{k} v{k} = {val()}; A{k} a{k} = {{ {val()}, {val()} }}; P{k} p{k} = a{k} + 1;"]
            use += [f"v{k}{elem}", f"(*p{k}){elem}", f"a{k}[0]{elem}", f"sizeof(T{k})", f"sizeof *p{k}"]
            return out
        q = m.choice(["", "const ", "volatile ", "const volatile ", "volatile const ", "static ", "static const ", "static volatile "])
        ds = [f"v{k} = {val()}"]
        use += [f"v{k}{elem}", f"sizeof v{k}"]
        for d in m.sample("wpa", m.randrange(4)):
            if d == "w":
                ds.append(f"w{k} = {val()}")
                use += [f"w{k}{elem}", f"sizeof w{k}"]
            elif d == "p":
                ds.append(f"*p{k} = &v{k}")
                use += [f"p{k}->{elem[1:]}", f"sizeof *p{k}"]
            else:
                ds.append(f"a{k}[2] = {{ {val()}, {val()} }}")
                use += [f"a{k}[1]{elem}", f"sizeof a{k}"]
        return [f"{q}{su} {', '.join(ds)};"]

    def small(self, ty):
        return str(self.types.choice([0, 1] if ty == "_Bool" else [0, 1, 2, 77, 127] if "char" in ty else [3, 255, 300, 1000, 32767]))

    def kinds(self):
        """A function whose blocks define such types."""
        m = self.types
        b, use, end = [], [], ""
        for k in range(m.randrange(2, 7)):
            if m.random() < 0.25:
                b += [f"  h = h * 31u + (unsigned)({u});" for u in use] + ["  {"]
                use, end = [u for u in use if m.random() < 0.5], end + "  }"
            b += [f"  {l}" for l in self.define(k, use)]
        b += [f"  h = h * 31u + (unsigned)({u});" for u in use]
        if m.random() < 0.5:
            b.append(f"  for ({m.choice(['', 'const '])}struct {{ short i, n; }} lo = {{ 1, 2 }}, hi = {{ {m.randrange(9)}, 3 }}, *e = &hi; h % 16u > (unsigned)e->i; ) h = h / 2u + (unsigned)lo.i - 1u;")
        return "static unsigned kinds(unsigned h)\n{\n" + "\n".join(b) + f"\n{end}\n  return h;\n}}"

    def program(self):
        r = self.r
        self.args = {}
        out = [
            "struct s { unsigned a; signed char c; unsigned b : 5; };",
            "struct bf { unsigned lo : 3, hi : 13; };",
            "static struct s mk(unsigned x) { struct s v; v.b = x; v.a = x * 2; v.c = 1; return v; }",
            "static unsigned twice(unsigned x) { return 2 * x; }",
            "static unsigned half(unsigned x) { return x / 2; }",
            f"static int ga[4] = {{ {self.num()}, {self.num()}, 5, 6 }};",
            f"static int *gl = (int[]){{ 9, {self.num()}, [3] = 8 }};",
            f"static const char *gc = (const char[]){{ \"xyz\" }};",
            f"static struct s gs = {{ {self.num()}, .b = {r.randrange(40)} }};",
            "static const int gm[2][2] = { { 1, 2 }, { 3, 4 } };",
            f"static union {{ struct {{ unsigned e : 4, g : 4; }} b; unsigned char f; }} gu = {{ {{ {r.randrange(16)}, {r.randrange(16)} }} }};",
            f"static const struct bf gt[3] = {{ {{ {r.randrange(8)}, {self.num()} }}, [2] = {{ .hi = {self.num()} }} }};",
            "struct link { const int *v; struct link *next; };",
            f"static struct link chain = {{ (int[]){{ 1, 2 }}, &(struct link){{ &(int){{ {self.num()} }} }} }};",
        ]
        protos, funs = [], []
        for i in range(r.randrange(2, 5)):
            p, f = self.function(i)
            if p:
                protos.append(p)
            funs.append(f)
        if r.random() < 0.7:
            out.insert(r.randrange(len(out)), "extern int later;")
        before, use = self.later()
        k = self.more.randrange(len(out) + 1)
        out[k:k] = before
        # after the types that the parameters name
        k = next(i for i, l in enumerate(out) if l.startswith("struct link "))
        for d in self.unused():
            out.insert(self.more.randrange(k + 1, len(out) + 1), d)
        first, last = self.open()
        out += first + protos + funs
        m = ["int main(void)", "{", "  extern int later;", "  unsigned h = 17u;",
             f"  h += gs.b + gu.f; gs.a = {self.num()}u; gs.c = -3; gu.b.e = {r.randrange(16)};"]
        for i in range(len(funs)):
            m.append(f"  h = h * 131u + {self.call(i)};")
            if r.random() < 0.5:
                m.append(f"  h ^= mk(h).b + (h % 3u ? mk(h + 1u) : mk(2)).b;")
        m += use
        funs = [self.kinds()]
        k = m.index("int main(void)")
        m[k:k] = funs
        m += ["  h = opened(opened(h));", "  h = kinds(h);"]
        m += ["  h += (unsigned)(ga[0] + gl[0] + later) + gs.a + (unsigned)chain.v[1] + (unsigned)*chain.next->v;",
              "  return (int)((h ^ h >> 8 ^ h >> 16) & 127u);", "}",
              f"int later = {r.randrange(50)};", "unsigned beyond(unsigned x) { return x >> 3; }"]
        k = self.sizes.randrange(2)
        if k:  # before main, or at the end
            i = m.index("int main(void)")
            m[i:i] = last
        else:
            m += last
        return "\n".join(out + m) + "\n"


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for seed in range(a, b):
        with open(f"{d}/r{seed:04d}.c", "w", encoding="utf-8") as fh:
            fh.write(Gen(seed).program())


if __name__ == "__main__":
    main()
