-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide
import safecc.Front.Elab.Link
import safecc.C.Interp

/-!
# Programs of several translation units

Linkage (§6.2.2), the types of two translation units (§6.2.7), inline
definitions (§6.7.4) and the definitions of a program (§6.9p5), on small
programs: `safecc.Front.Elab.Link`. `tests/Link` has longer ones, which
`scripts/difftest-run.sh` also compiles with gcc and clang and runs as
executables under qemu.
-/

namespace LinkTests

open safecc safecc.Front safecc.C

/-- The core program of the source texts, each a translation unit: the
files `u0.c`, `u1.c`, ... -/
def core (srcs : List String) (t : Target := Target.rv64) : Except String Program :=
  Id.run (elabFiles t (fun _ => (none : Option String))
    ((List.range srcs.length).zip srcs |>.map fun (i, s) => (s!"u{i}.c", s ++ "\n")))

/-- What running a program gives: `exit N`, `UB name`, or the error. -/
def run (srcs : List String) (t : Target := Target.rv64) : String :=
  match core srcs t with
  | .error e => s!"error: {e}"
  | .ok prog =>
    match runProgram t prog with
    | .ok v => s!"exit {v}"
    | .error (.ub u) => s!"UB {((reprStr u).splitOn ".").getLastD ""}"
    | .error e => s!"stop: {reprStr e}"

/-- Whether the program is rejected with a message that contains `frag`. -/
def rejects (srcs : List String) (frag : String) : Bool :=
  match core srcs with
  | .error e => (e.splitOn frag).length > 1
  | .ok _ => false

/-- The names of the functions, of the objects and of the structure and
union types of the core program. -/
def funs (srcs : List String) : List String := match core srcs with
  | .ok p => p.funs.map (·.name)
  | .error _ => []
def objs (srcs : List String) : List String := match core srcs with
  | .ok p => p.globals.map (·.name)
  | .error _ => []
def tags (srcs : List String) : List String := match core srcs with
  | .ok p => p.composites.map (·.tag)
  | .error _ => []

/-! ## Linkage (§6.2.2) -/

-- external linkage: one object and one function for the program
#guard run ["int x = 3; int f(void); int main(void) { return x + f(); }",
            "extern int x; int f(void) { return x * 2; }"] = "exit 9"
#guard run ["extern int x; int f(void) { return x * 2; }",
            "int x = 3; int f(void); int main(void) { return x + f(); }"] = "exit 9"
-- internal linkage: an object and a function of each unit (§6.2.2p2)
#guard run ["static int x = 1; static int f(void) { return x; } int g(void); int main(void) { return f() + g(); }",
            "static int x = 20; static int f(void) { return x + 1; } int g(void) { return f(); }"] = "exit 22"
#guard funs ["static int f(void) { return 1; } int g(void); int main(void) { return f() + g(); }",
             "static int f(void) { return 2; } int g(void) { return f(); }"] = ["f.u0", "main", "f.u1", "g"]
#guard objs ["static int x; int y; int main(void) { return x + y; }", "static int x; extern int y; int g(void) { return x + y; }"]
  = ["x.u0", "y", "x.u1"]
-- the names of a program of one unit are those of the source
#guard funs ["static int f(void) { return 1; } int main(void) { return f(); }"] = ["f", "main"]
-- an object with internal linkage in one unit, external in another
#guard run ["static int v = 1; int g(void); int main(void) { return v + g(); }", "int v = 8; int g(void) { return v; }"]
  = "exit 9"
-- objects of a block with static: one of each function, in each unit
#guard run ["static int n(void) { static int c; return ++c; } int m(void); int main(void) { n(); n(); return n() * 10 + m(); }",
            "static int n(void) { static int c = 5; return ++c; } int m(void) { return n(); }"] = "exit 36"
-- §6.2.2p4: extern takes the linkage of a visible declaration
#guard run ["static int x = 5; int main(void) { extern int x; return x; }", "int x = 9;"] = "exit 5"
#guard run ["static int x = 5; static int f(void) { extern int x; return x; } int main(void) { return f(); }"] = "exit 5"
-- no declaration is visible at the place: external linkage
#guard run ["int f(void) { extern int x; return x; } int main(void) { return f(); }", "int x = 4;"] = "exit 4"
-- §6.2.2p5: a function without a storage-class specifier, as with extern
#guard run ["static int f(void); int f(void) { return 6; } int main(void) { return f(); }", "int f(void) { return 7; }"] = "exit 6"
-- §6.2.2p7: both linkages in one unit
#guard rejects ["int x; static int x; int main(void) { return x; }"] "6.2.2p7"
#guard rejects ["static int x; int x; int main(void) { return x; }"] "6.2.2p7"
#guard rejects ["int f(void); static int f(void) { return 0; } int main(void) { return f(); }"] "6.2.2p7"
#guard rejects ["static int x; int main(void) { int x = 0; { extern int x; return x; } }"] "6.2.2p7"
#guard rejects ["int f(void) { extern int x; return x; } static int x; int main(void) { return f(); }"] "6.2.2p7"
#guard run ["static int x; static int x = 2; extern int x; int main(void) { return x; }"] = "exit 2"
-- the function of the other unit has internal linkage: none is defined for this one
-- `_Thread_local` in all units or in none (§6.7.1p3), but for an object with
-- internal linkage (§6.2.2p3)
#guard rejects ["_Thread_local int t = 1; int get(void); int main(void) { return get(); }", "extern int t; int get(void) { return t; }"] "6.7.1p3"
#guard rejects ["int get(void) { extern _Thread_local int t; return t; } int main(void) { return get(); }", "int t;"] "6.7.1p3"
#guard run ["_Thread_local int t = 1; int get(void); int main(void) { int r = get(); return r + t; }", "extern _Thread_local int t; int get(void) { return ++t; }"] = "exit 4"
#guard run ["static _Thread_local int t = 1; int get(void); int main(void) { return get() + t; }", "int t = 5; int get(void) { return t; }"] = "exit 6"
#guard rejects ["int g(void); int main(void) { return g(); }", "static int g(void) { return 1; }"]
  "'g' is used but not defined"
#guard rejects ["extern int q; int main(void) { return q; }", "static int q = 3;"] "'q' is used but not defined"
#guard rejects ["static int g(void); int main(void) { return g(); }"] "u0.c: the function 'g' is used but not defined" = false
#guard rejects ["static int g(void); int main(void) { return g(); }"] "the function 'g' is used but not defined"
#guard rejects ["int main(void) { return 0; }", "static int g(void); int h(void) { return g(); }"]
  "u1.c: the function 'g' is used but not defined"
-- main has external linkage
#guard rejects ["static int main(void) { return 0; }"] "no function 'main'"
#guard run ["int f(void) { return 3; }", "int f(void); int main(void) { return f(); }"] = "exit 3"
-- _Thread_local on every declaration of the object or on none (§6.7.1p3)
#guard rejects ["_Thread_local int t; int main(void) { return t; }", "extern int t; int g(void) { return t; }"]
  "6.7.1p3"

/-! ## Definitions (§6.9p5, §6.9.2) -/

#guard rejects ["int f(void) { return 1; } int main(void) { return f(); }", "int f(void) { return 2; }"]
  "the function 'f' is defined in u0.c and in u1.c (C17 6.9p5)"
-- a tentative definition is a definition of its unit (§6.9.2p2)
#guard rejects ["int x; int main(void) { return x; }", "int x;"] "the object 'x' is defined in u0.c and in u1.c"
#guard rejects ["int x = 1; int main(void) { return x; }", "int x = 1;"] "6.9p5"
#guard run ["int x; int x; extern int x; int main(void) { return x; }", "extern int x; void set(void) { x = 1; }"] = "exit 0"
#guard rejects ["int main(void) { return 0; }", "int main(void) { return 1; }"] "6.9p5"
#guard rejects ["int f; int main(void) { return f; }", "int f(void) { return 0; }"]
  "declared as an object and as a function"
#guard rejects ["extern int x; int main(void) { return x; }", "extern int x; int g(void) { return x; }"]
  "the object 'x' is used but not defined"
-- what is declared and not used needs no definition
#guard run ["extern int x; int f(void); int main(void) { return 2; }", "extern int x; int f(void);"] = "exit 2"
-- an error in a unit names the file
#guard rejects ["int main(void) { return 0; }", "int f(void) { return y; }"] "u1.c: line 1: in function 'f':"
#guard rejects ["int main(void) { return 0; }", "int k = ;"] "u1.c: line 1: syntax error"
-- the size of an array from another unit is not known in this one
#guard rejects ["int a[3]; int g(void); int main(void) { return g(); }", "extern int a[]; int g(void) { return sizeof a; }"]
  "u1.c"
#guard run ["int a[3] = { 1, 2, 3 }; int g(void); int main(void) { return g(); }",
            "extern int a[]; int g(void) { return a[2]; }"] = "exit 3"
-- a function without a prototype in one unit (§6.7.6.3p15)
#guard run ["int f(); int main(void) { return f(2, 3L); }", "int f(int a, long b) { return a + (int)b; }"] = "exit 5"
#guard run ["int f(int, long); int main(void) { return f(2, 3); }", "int f(a, b) int a; long b; { return a + (int)b; }"]
  = "exit 5"

/-! ## Declarations in two units (§6.2.7p2) -/

-- §6.7.5p7: an alignment specifier on the definition, and on no other declaration unless the same
#guard run ["_Alignas(16) char c; int g(void); int main(void) { return g(); }",
            "extern char c; int g(void) { return (unsigned long)&c % 16 == 0; }"] = "exit 1"
#guard run ["_Alignas(16) char c; int g(void); int main(void) { return g(); }",
            "extern _Alignas(16) char c; int g(void) { return (unsigned long)&c % 16 == 0; }"] = "exit 1"
#guard rejects ["char c; int main(void) { return c; }", "extern _Alignas(16) char c;"] "6.7.5p7"
#guard rejects ["_Alignas(8) char c; int main(void) { return c; }", "extern _Alignas(16) char c;"] "6.7.5p7"

#guard rejects ["int x = 1; int main(void) { return x; }", "extern long x; long g(void) { return x; }"]
  "'x' is declared with the type int in u0.c and with the type long in u1.c (C17 6.2.7p2)"
#guard rejects ["const int c = 1; int main(void) { return c; }", "extern int c;"] "the type const int in u0.c"
#guard rejects ["int f(int); int main(void) { return f(1); }", "int f(long x) { return (int)x; }"] "6.2.7p2"
#guard rejects ["int f(); int main(void) { return f(1); }", "int f(char c) { return c; }"] "6.2.7p2"
#guard rejects ["int f(int, long); int main(void) { return f(2, 3); }", "int f(a, b) int a; int b; { return a + b; }"]
  "6.2.7p2"
#guard rejects ["int a[4]; int main(void) { return a[0]; }", "extern int a[5];"] "6.2.7p2"
-- three units: each pair is checked
#guard rejects ["extern int a[]; int main(void) { return a[0]; }", "int a[4];", "extern int a[5];"]
  "in u1.c and with the type int[5] in u2.c"

/-! ## The types of two units (§6.2.7p1) -/

/-- A header: structures that refer to each other, a structure without
a tag, and one that stays incomplete in a unit that does not define it. -/
def hdr : String :=
  "struct b; struct a { struct b *pb; int va; }; struct b { struct a *pa; int vb; }; " ++
  "typedef struct { int k; struct a in; } T; struct o; " ++
  "int geta(struct a *p); int getb(struct b *p); int gett(T *t); int geto(struct o *p); " ++
  "extern struct o *op; extern T tt; "

#guard run [hdr ++ "struct a x = { 0, 3 }; struct b y = { &x, 4 }; " ++
              "int main(void) { x.pb = &y; return geta(&x) * 100 + getb(&y) * 10 + gett(&tt) + geto(op); }",
            hdr ++ "int geta(struct a *p) { return p->va + p->pb->vb; } int getb(struct b *p) { return p->pa->va; } " ++
              "T tt = { 1, { 0, 1 } }; int gett(T *t) { return t->k + t->in.va; } " ++
              "struct o { int secret; }; static struct o it = { 5 }; struct o *op = &it; " ++
              "int geto(struct o *p) { return p->secret; }"] = "exit 737"
-- the compatible types of the two units are one type of the core program
#guard tags [hdr ++ "int main(void) { return 0; }", hdr ++ "struct o { int secret; };"]
  = ["a", "b", ".anon.b0", "o__1"]
#guard tags [hdr ++ "int main(void) { return 0; }"] = ["a", "b", ".anon.b0"]
-- types with the tag and other members are two types
#guard tags ["struct p { int x; }; int main(void) { struct p v = { 1 }; return v.x; }",
             "struct p { long x; }; long g(void) { struct p v = { 2 }; return v.x; }"] = ["p", "p__1"]
#guard run ["struct p { int x; }; long g(void); int main(void) { struct p v = { 1 }; return v.x + (int)g(); }",
            "struct p { long x; char c; }; long g(void) { struct p v = { 2, 3 }; return v.x + v.c + sizeof v; }"]
  = "exit 22"
-- and an object or function of both is not declared with compatible types
#guard rejects ["struct p { int x, y; }; struct p v; int main(void) { return v.x; }",
                "struct p { long x, y; }; extern struct p v;"]
  "'v' is declared with the type struct p in u0.c and with the type struct p in u1.c (C17 6.2.7p2)"
#guard rejects ["struct p { int x, y; }; int get(struct p *q); int main(void) { return get(0); }",
                "struct p { int y, x; }; int get(struct p *q) { return q->x; }"] "6.2.7p2"
#guard rejects ["struct s { int v; }; struct s o; int main(void) { return o.v; }",
                "struct t { int v; }; extern struct t o;"] "6.2.7p2"
#guard rejects ["struct f { unsigned a : 3, b : 5; }; extern struct f fl; int main(void) { return fl.a; }",
                "struct f { unsigned a : 4, b : 4; }; struct f fl;"] "6.2.7p2"
#guard rejects ["struct q { const int a; }; extern struct q v; int main(void) { return v.a; }",
                "struct q { int a; }; struct q v;"] "6.2.7p2"
#guard rejects ["struct q { int n; int d[]; }; extern struct q v; int main(void) { return v.n; }",
                "struct q { int n; }; struct q v;"] "6.2.7p2"
#guard rejects ["union q { int a; char c; }; extern union q v; int main(void) { return v.a; }",
                "struct q { int a; char c; }; struct q v;"] "6.2.7p2"
#guard rejects ["struct q { _Alignas(16) int a; }; extern struct q v; int main(void) { return v.a; }",
                "struct q { int a; }; struct q v;"] "6.2.7p2"
-- a difference deep in the types that a type refers to
#guard rejects ["struct l { int v; }; struct m { struct l *p; }; struct n { struct m *p; }; struct n *r; int main(void) { return r == 0; }",
                "struct l { long v; }; struct m { struct l *p; }; struct n { struct m *p; }; extern struct n *r;"]
  "6.2.7p2"
#guard run ["struct l { int v; }; struct m { struct l *p; }; struct n { struct m *p; }; struct n *r; int main(void) { return r == 0; }",
            "struct l { int v; }; struct m { struct l *p; }; struct n { struct m *p; }; extern struct n *r;"]
  = "exit 1"
-- a type that one unit does not complete is the type of the other
#guard run ["struct s; extern struct s *p; int get(struct s *); int main(void) { return get(p); }",
            "struct s { int v; }; static struct s o = { 7 }; struct s *p = &o; int get(struct s *q) { return q->v; }"]
  = "exit 7"
-- functions that take a block of arguments: its tag spells the types
#guard run ["struct s { int v; }; int f(int, int, int, int, int, int, int, int, struct s *, ...); " ++
              "int main(void) { struct s o = { 4 }; return f(1, 1, 1, 1, 1, 1, 1, 1, &o, &o); }",
            "#include <stdarg.h>\nstruct s { int v; }; int f(int a, int b, int c, int d, int e, int g, int h, int i, struct s *p, ...) " ++
              "{ va_list ap; va_start(ap, p); struct s *q = va_arg(ap, struct s *); va_end(ap); return a + i + p->v + q->v; }"]
  = "exit 10"
#guard Elab.renameTag (fun t => if t == "p__1" then "p" else t)
    ".args(struct p__1 *, union p__1, struct p__10 const *, struct mystruct p__1, ...)"
  = ".args(struct p *, union p, struct p__10 const *, struct mystruct p__1, ...)"
#guard Elab.renameTag (fun t => if t == "p__1" then "p" else t) "p__1" = "p"

/-! ## Inline functions (§6.7.4) -/

-- an inline definition is no external definition (§6.7.4p7)
#guard rejects ["inline int f(void) { return 3; } int main(void) { return f(); }"] "only an inline definition"
#guard rejects ["inline int f(void) { return 3; } int main(void) { return f(); }",
                "inline int f(void) { return 4; } int g(void) { return f(); }"] "6.7.4p7"
#guard run ["inline int f(void) { return 3; } int main(void) { return 0; }"] = "exit 0"
-- a declaration without inline, or with extern, makes it one
#guard run ["inline int f(void) { return 3; } int f(void); int main(void) { return f(); }"] = "exit 3"
#guard run ["extern inline int f(void) { return 3; } int main(void) { return f(); }"] = "exit 3"
#guard run ["inline int f(void) { return 3; } extern inline int f(void); int main(void) { return f(); }"] = "exit 3"
-- every call uses the external definition
#guard run ["inline int f(void) { return 3; } int main(void) { return f(); }",
            "inline int f(void) { return 4; } extern int f(void);"] = "exit 4"
#guard funs ["inline int f(void) { return 3; } int main(void) { return f(); }",
             "inline int f(void) { return 4; } extern int f(void);"] = ["main", "f"]
-- internal linkage: a function of the unit
#guard run ["static inline int f(void) { return 3; } int g(void); int main(void) { return f() + g(); }",
            "static inline int f(void) { return 4; } int g(void) { return f(); }"] = "exit 7"
-- §6.7.4p3: what an inline definition with external linkage may not have
#guard rejects ["static int s; inline int f(void) { return s; } int main(void) { return 0; }"]
  "refers to 's', which has internal linkage (C17 6.7.4p3)"
#guard rejects ["inline int f(void) { static int n; return n++; } int main(void) { return 0; }"]
  "defines the object 'n' with static storage duration (C17 6.7.4p3)"
#guard run ["inline int f(void) { static const int n = 2; return n; } int main(void) { return 0; }"] = "exit 0"
#guard run ["static int s = 2; extern inline int f(void) { static int n; return s + n++; } int main(void) { return f() + f(); }"]
  = "exit 5"
#guard run ["static int s = 2; static inline int f(void) { static int n; return s + n++; } int main(void) { return f() + f(); }"]
  = "exit 5"
-- §6.7.4p7: declared with inline, so defined in the unit
#guard rejects ["inline int f(void); int main(void) { return 0; }"] "6.7.4p7"
#guard rejects ["inline int f(void); int main(void) { return f(); }", "int f(void) { return 1; }"] "6.7.4p7"
-- §6.7.4p2, p4: function specifiers are for functions, and not for main
#guard rejects ["inline int x; int main(void) { return x; }"] "6.7.4p2"
#guard rejects ["int main(void) { _Noreturn int y = 0; return y; }"] "6.7.4p2"
#guard rejects ["int f(inline int a) { return a; } int main(void) { return f(0); }"] "6.7.4p2"
#guard rejects ["int f(a) inline int a; { return a; } int main(void) { return f(0); }"] "6.7.4p2"
#guard rejects ["typedef inline int T(void); int main(void) { return 0; }"] "6.7.4p2"
#guard rejects ["inline struct s { int x; }; int main(void) { return 0; }"] "6.7.4p2"
#guard rejects ["inline int main(void) { return 0; }"] "6.7.4p4"
#guard rejects ["_Noreturn int main(void) { for (;;) {} }"] "6.7.4p4"
#guard rejects ["int main(void); inline int main(void) { return 0; }"] "6.7.4p4"
#guard run ["_Noreturn void stop(void); static inline int two(void) { return 2; } int main(void) { return two(); }"]
  = "exit 2"

end LinkTests
