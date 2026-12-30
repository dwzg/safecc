# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_assign.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

`E1 = E2`, `E1 op= E2`, `++` and `--` where E1 has side effects of many forms, as
in `d[(int)x++] *= y++` (C17 6.5.16p3, 6.5.16.2p3: E1 is evaluated once, and its
evaluation and that of E2 are unsequenced), on elements of integer and floating
types and on bit-fields. Which object of the implementation keeps the address of
E1 or the value of E2 depends on the forms of both, so the forms are combined at
random. Written after a miscompilation of just that had gone unnoticed (3eea51d):
the compiler before it fails for 28 of the seeds 0 to 199.
The last statements nest: up to four assignments, each the right operand of the one
before, with calls in all operands and more assignments in the left ones, so that an
address is kept while others are, and while functions run that keep addresses too.
The operands have no object in common, but for a call on one side; a value that
is converted is in the range of the new type (6.3.1.4p1); what is computed in a
floating type is exact, or the same in each IEC 60559 implementation. main
returns a checksum.
"""
import random, re, sys

# subscripts from 0 to 3, on objects of their own
INDEX = """i++;++i;i--;i = 2;i += 1;i -= 1;i <<= 1;(int)x++;(int)++x;(int)(x = 2);(int)(x += 1);(int)xf--;(int)--xf
(int)xl++;(int)(xl *= 2);(i++, i);(i++, x++, i);x++ ? 1 : 2;b ? i++ : 2;b && i++;!x++;(int)x++ ? i++ : 2;f1();f2(i)
i = f1();*pi;(*pi)++;++*pi;a[i]++;a[i++];(int)(d2[1] += 1);uc++;uc = 2;uc += 1;bo++;ll++;ll *= 2;(int)(x + x2);i = x > 0
i = (x++ > 0);(int)(xf = x++);*p1++;*++p1;(p1++)[1];s.f++;s.g += 1;vi++;vi += 1;(int)vx++;i = uc = 2;i""".replace("\n", ";").split(";")
# those that keep an old value of a floating type, more often
INDEX += ["(int)x++", "(int)xf--", "(int)xl++", "(int)vx++", "x++ ? 1 : 2"] * 2
# right operands, on others, with values from 1 to 8 but for !y
RIGHT = """5.0;5.0f;2.5L;3;j++;y++;++y;yf += 1;yl++;g1();g2();(double)j;u.f;u.f++;u.f = 3;d3[j++];d3[1] *= 2;e[(int)y++] *= 2
(j++, y);y > 0 ? y++ : 2;ud[j++].f += 1.5;ud[j].g = 2.5;(y = 3);!y + 1;j += 2;d3[j];vj++;vy += 1""".replace("\n", ";").split(";")
OBJS = ["D[%s]"] * 3 + ["F[%s]"] * 2 + ["L[%s]", "I[%s]", "C[%s]", "J[%s]", "VD[%s]", "VI[%s]"] + [
    t % m for m in ("f", "g", "w", "h", "t") for t in ("B[%%s].%s", "(B + (%%s))->%s")]
PRE = """static unsigned hash = 17u;
static void mix(unsigned v) { hash = hash * 31u + v; hash ^= hash >> 13; }
/* the bits of a value, as an operation on it is slow in the interpreter */
static void mixd(double v) { union { double d; unsigned long long b; } c; c.d = v; mix((unsigned)c.b); mix((unsigned)(c.b >> 32)); }
struct s { unsigned f : 3; int g : 5; };
struct bs { unsigned f : 7; int g : 12; _Bool t : 1; long long w : 20; unsigned short h : 9; };
static double D[4] = {1, 2, 3, 4}, d2[4] = {0, 0.75, 1.5, 2.25}, d3[8] = {1.25, 2.25, 3.25, 4.25, 5, 6, 7, 8}, e[8] = {2, 3, 4, 5, 6, 7, 8, 9};
static float F[4] = {2, 3, 4, 5}, xf, yf; static long double L[4] = {3, 4, 5, 6}, xl, yl;
static int I[4] = {40, 41, 42, 43}, i, j, a[4], arr1[8] = {0, 1, 2, 3, 1, 2, 3, 0}, calls, b = 1, *pi = &i, *p1;
static unsigned char C[4] = {9, 10, 11, 12}, uc; static long long J[4] = {100, 200, 300, 400}, ll; static _Bool bo;
static volatile int VI[4] = {60, 61, 62, 63}, vi, vj;
static struct bs B[4] = {{3, -9, 0, -5, 20}, {4, -8, 1, 995, 21}, {5, -7, 0, 1995, 22}, {6, -6, 1, 2995, 23}}, ud[8];
static double x, x2, y; static struct s s, u;
static int f1(void) { double t = calls++; D[3] += t * 2; F[3] += 1.5f; I[3] += 3.5; B[3].f += 1; B[3].g += 1.5; return 1; }
static int f2(int k) { D[3]--; VI[3] += 2; return k; }
static double g1(void) { D[3] += 2; B[3].g -= 1.5; F[3]--; return 2; }
static int g2(void) { B[3].h = 7.5; I[3] += 1.5; L[3]++; return 3; }
static void start(void)
{
  int k;
  i = 1; j = 1; x = 1; x2 = 1; y = 2; xf = 2; yf = 1; xl = 1; yl = 2; p1 = arr1; uc = 1; bo = 0; ll = 1; vi = 1; vj = 1;
  s.f = 1; s.g = 1; u.f = 3; u.g = 1; d2[1] = 0.75; d3[1] = 2.25; e[2] = 4; e[3] = 5;
  for (k = 0; k < 4; k++) { a[k] = k; ud[k].f = k + 1; ud[k].g = k; }
}
"""


def statement(r, vol):
    # volatile objects of a floating type are not in the proved fragment
    pick = lambda c: r.choice([t for t in c if vol or not re.search(r"VD|v[xy]", t)])
    o, ix = pick(OBJS), pick(INDEX)
    l = o % ix
    # an unsigned object may be too small to subtract from
    grows = o.startswith("C") or o[-1] in "fh"
    if r.random() < 0.15:
        return r.choice(["%s++", "++%s"] if grows else ["%s++", "--%s", "%s--", "++%s"]) % l
    op, right = r.choice(["*=", "+=", "-=", "/=", "="]), pick(RIGHT)
    # the products stay in the range of the type
    if op == "-=" and grows or op == "*=" and (grows or o[-1] in "gw"):
        op = "+="
    # the calls of both sides would change the same objects, in either order
    if ("f1" in ix or "f2" in ix) and right in ("g1()", "g2()"):
        right = "2.5"
    return f"{l} {op} {right}"


FLOATS = {"D", "d2", "d3", "e", "F", "L", "VD", "x", "x2", "y", "xf", "yf", "xl", "yl", "vx", "vy"}
ARRAYS = {"D": 4, "F": 4, "L": 4, "I": 4, "C": 4, "J": 4, "VD": 4, "VI": 4, "d2": 2, "d3": 2, "e": 4, "a": 4}
CALLS = {"f1": "calls D F I B", "f2": "D VI", "g1": "D B F", "g2": "B I L"}


def objects(text):
    """The objects that a statement may change."""
    names = set(re.findall(r"[A-Za-z_]\w*", text))
    for f in names & set(CALLS):
        names |= set(CALLS[f].split())
    return names | ({"i"} if "pi" in names else set())


def checks(names):
    out = []
    for x in sorted(names & (FLOATS | set(ARRAYS) | set("i j calls uc bo ll vi vj".split()))):
        f = "mixd((double)%s);" if x in FLOATS else "mix((unsigned)%s);"
        out += [f % (f"{x}[{k}]" if x in ARRAYS else x) for k in range(ARRAYS.get(x, 1))]
    if "B" in names:
        out += [f"mix(B[{k}].f + B[{k}].h * 128u + B[{k}].t * 65536u); mix((unsigned)B[{k}].g); mix((unsigned)B[{k}].w);" for k in range(4)]
    if "ud" in names:
        out += [f"mix(ud[{k}].f); mix((unsigned)ud[{k}].g);" for k in (1, 2)]
    out += [f"mix({x}.f); mix((unsigned){x}.g);" for x in ("s", "u") if x in names]
    return " ".join(out + (["mix((unsigned)(p1 - arr1));"] if "p1" in names else []))


# for the nested ones: an object, subscripts and a function for each level
LEVEL = ["P[%s]", "Q[%s]", "R[%s]", "S[%s].w", "(S + (%s))->w", "sel(%s)->w"]
STEP = """c{n}();c{n}() + 1;(int)z{n}++;(int)++z{n};k{n}++;(k{n}++, z{n}++, 2);id((int)(z{n} += 1));c{n}() ? (int)z{n}++ : 0
id((int)(V{n}[one()] = 2));id((int)(V{n}[one()] += W{n}[one()] += 1) - 2);(int)(W{n}[id(2)] -= c{n}());*(int *)id2(&k{n})""".replace("\n", ";").split(";")
NESTED = """static double P[4], V1[4], V2[4], V3[4], V4[4], W1[4], W2[4], W3[4], W4[4], U[4], X[4], z1, z2, z3, z4; static float Q[4]; static int R[4], k1, k2, k3, k4, n1, n2, n3, n4;
static struct bs S[4];
static int one(void) { return 1; }
/* what these change does not depend on the order of the calls */
static int id(int k) { U[one()] += X[one()] *= one(); U[one()] -= X[one()]; return k; }
static void *id2(void *p) { S[one() - 1].f += U[one()] - U[1] + one(); return p; }
static struct bs *sel(int k) { return &S[id(k)]; }
static int c1(void) { n1++; return 1; }
static int c2(void) { n2++; return id(1); }
static int c3(void) { X[one() + 2] += (n3 += 1) * 0.5; return 1; }
static int c4(void) { n4++; return sel(1) == &S[1]; }
static void nest(void)
{
  int k;
  for (k = 0; k < 4; k++) { P[k] = k + 1; Q[k] = k + 2; R[k] = k + 3; V1[k] = V2[k] = V3[k] = V4[k] = U[k] = 1; W1[k] = W2[k] = W3[k] = W4[k] = X[k] = k + 1; S[k].f = 1; S[k].w = k + 4; }
  z1 = z2 = z3 = z4 = 1; k1 = k2 = k3 = k4 = 1; n1 = n2 = n3 = n4 = 0;
}
"""


def nested(r):
    """Assignments of a random depth, each with an object of its own."""
    objs, depth = r.sample(["P[%s]", "Q[%s]", "R[%s]", r.choice(LEVEL[3:])], 4), r.randrange(1, 5)
    e = r.choice(["2", "1.0", "one()", "id(2)", "c4() + 0.0", "3.0f"])
    for n in range(depth, 0, -1):
        # one floating type or bit-field at least, as only those keep an address
        e = f"{objs[n - 1] % r.choice(STEP).format(n=n)} {r.choice(['+=', '-=', '*=', '+=', '='])} {e}"
    return e


NCHECK = " ".join(f"mixd({x}[{k}]);" for x in "P Q R U X".split() for k in range(4)) + " " + " ".join(
    f"mixd(V{n}[1]); mixd(W{n}[1]); mixd(W{n}[2]);" for n in range(1, 5)) + " " + " ".join(
    f"mix((unsigned)S[{k}].w * 8u + S[{k}].f); mixd(z{k + 1}); mix((unsigned)(k{k + 1} * 16 + n{k + 1}));" for k in range(4))


def prog(seed):
    r = random.Random(seed)
    vol = r.random() < 0.2
    rn = random.Random(f"nested {seed}")
    out = [PRE + NESTED] + ["static volatile double VD[4] = {6, 7, 8, 9}, vx = 1, vy = 2;"] * vol + ["int main(void)", "{"]
    for _ in range(r.randrange(5, 9)):
        e = statement(r, vol)
        out.append(f"  start(); mixd((double)({e})); {checks(objects(e))}")
    for _ in range(rn.randrange(2, 5)):
        out.append(f"  nest(); mixd((double)({nested(rn)})); {NCHECK}")
    out += ["  return (int)((hash ^ hash >> 16) & 127u);", "}"]
    return "\n".join(out) + "\n"


for n in range(int(sys.argv[1]), int(sys.argv[2])):
    with open(f"{sys.argv[3]}/r{n:04}.c", "w", encoding="utf-8") as f:
        f.write(prog(n))
