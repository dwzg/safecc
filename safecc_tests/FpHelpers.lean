-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Checked
import safecc.Front.Fp.Correct128
import safecc.Front.Fp.Map
import safecc.Front.Elab.Link

/-!
# The functions for floating-point arithmetic that are linked

`safecc/Front/Fp/Helpers.lean` has the functions that `elabProgram` adds
to a program as terms of the core language. These tests check that they
are what the elaborator gives for the C text of `Elab.Fp.helpers`, on both
targets, and that a program gets the functions that the text calls. After
a change of the text, run `scripts/fp-helpers.lean`.
-/

namespace FpHelpersTests

open safecc safecc.C safecc.Front safecc.Front.Elab

deriving instance BEq for Expr
deriving instance BEq for Stmt
deriving instance BEq for Fun
deriving instance BEq for Value

/-- The functions of the C text, elaborated for the target `t`. -/
def ofText (t : Target) (used : List String) : Except String (List FunDef) := do
  let tu ← Id.run (parseFile t (fun _ => (none : Option String)) "<floating-point arithmetic>"
    (Fp.source used))
  let (p, _) ← elabUnit t.dataModel tu
  return (Fp.helperProgram p).funs.filter (·.name != "main")

def same (t : Target) (used : List String) (fs : List FunDef) : Bool :=
  match ofText t used with
  | .ok gs => gs == fs
  | .error _ => false

-- the comparison is not trivial
#guard !same .rv64 ["len"] [Front.Fp.Core.round]
#guard same .rv64 (Fp.helpers.map (·.1)) Front.Fp.Core.funs
#guard same .rv32 (Fp.helpers.map (·.1)) Front.Fp.Core.funs
#guard Fp.helpers.map (Fp.pre ++ ·.1) == Front.Fp.Core.funs.map (·.name)

-- the functions that each one needs, by its text and by its term
#guard Fp.helpers.all fun h =>
  (Fp.closure Fp.pre Fp.helpers [h.1]).map (Fp.pre ++ ·.1) == (Front.Fp.needed [h.1]).map (·.name)
#guard (Front.Fp.needed []).isEmpty
#guard (Front.Fp.needed ["lt64", "u2f"]).map (·.name) ==
  ["len", "round", "cmp", "lt64", "u2f"].map (Fp.pre ++ ·)

/-! ## A call in the interpreter

`fp_correct` allows a call to find no room. Here is one that finds it: a
program of the functions alone, and the value of the model. -/

/-- The value of a call of the function `name`, started in the memory of
start-up. -/
def call (name : String) (k : IntKind) (ks : List IntKind) (args : List Int) :
    Except Stop Int := do
  let main : FunDef :=
    { name := "main", ret := .int .int, params := [], body := .return (some (.intConst .int 0)) }
  let (ctx, m, _) ← startProgram .rv64 { funs := Front.Fp.needed [name] ++ [main] } {}
  match ctx.funPtrs.lookup (Fp.pre ++ name) with
  | some p =>
    let (v, _) ← Interp.callFun ctx 1000 (.function (.int k) (ks.map .int) false) (.ptr p)
      (List.zipWith Value.int ks args) m
    match v with
    | .int k' v => if k' = k then .ok v else .error (.stuck "kind")
    | _ => .error (.stuck "value")
  | none => .error (.stuck "function")

def agrees (name : String) (args : List Int) : Bool :=
  match Front.Fp.sigs.lookup name, Fp.evalInt name args with
  | some (k, ks), some (k', v) =>
    k = k' && (match call name k ks args with | .ok w => w == v | .error _ => false)
  | _, _ => false

-- 0.1 + 0.2, a tie in a subnormal number, 1 / 3, -2.5 to an integer
#guard agrees "add64" [0x3fb999999999999a, 0x3fc999999999999a]
#guard agrees "mul64" [3, 0x3fe0000000000000]
#guard agrees "div32" [0x3f800000, 0x40400000]
#guard agrees "sub32" [0x3f800000, 0x3f800000]
#guard agrees "d2i" [0xc004000000000000]
#guard agrees "d2f" [0x3690000000000001]
#guard agrees "ge64" [0x7ff8000000000000, 0]
#guard agrees "i2f" [-16777217]

/-! ## The checked conversions to integer types

`fp_checked` allows a call to find no room; here it finds it. -/

/-- What a checked conversion of the encoding `a` to the kind `k` gives. -/
def conv (fk : FloatKind) (k : IntKind) (a : Nat) : Except Stop Int :=
  let dm := Target.rv64.dataModel
  let f := Fp.format fk
  let enc := Front.Fp.encKind fk
  call (Front.Fp.ckName dm fk k) (Front.Fp.viaKind dm k) [enc, enc, enc]
    [a, (Fp.limPos f (dm.isSigned k) (dm.width k) : Nat), (Fp.limNeg f (dm.isSigned k) (dm.width k) : Nat)]

def gives (fk : FloatKind) (k : IntKind) (a : Nat) (v : Int) : Bool :=
  match conv fk k a with | .ok w => w == v | .error _ => false

def traps (fk : FloatKind) (k : IntKind) (a : Nat) : Bool :=
  match conv fk k a with | .error (.ub .divByZero) => true | _ => false

-- 2147483647.75 and 2^31, -2147483648.75 and -(2^31 + 1)
#guard gives .double .int 0x41dffffffff00000 2147483647
#guard traps .double .int 0x41e0000000000000
#guard gives .double .int 0xc1e0000000180000 (-2147483648)
#guard traps .double .int 0xc1e0000000200000
-- -0.75, -1, the greatest double below 2^64, 2^64, an infinity, a NaN
#guard gives .double .ullong 0xbfe8000000000000 0
#guard traps .double .ullong 0xbff0000000000000
#guard gives .double .ullong 0x43efffffffffffff 18446744073709549568
#guard traps .double .ullong 0x43f0000000000000
#guard traps .double .llong 0x7ff0000000000000
#guard traps .float .uchar 0x7fc00000
-- 255.99998 and 256, -2^63 and the next float
#guard gives .float .uchar 0x437fffff 255
#guard traps .float .uchar 0x43800000
#guard gives .float .llong 0xdf000000 (-9223372036854775808)
#guard traps .float .llong 0xdf000001

/-! ## The functions for `long double`

Calls as `fp_correct128` has them, and the structure `struct .ld` that it
asks a program for. -/

/-- The value of a call of the function `name` for `long double`. -/
def callQ (name : String) (ty : CType) (ts : List CType) (args : List Int) : Except Stop Value := do
  let main : FunDef :=
    { name := "main", ret := .int .int, params := [], body := .return (some (.intConst .int 0)) }
  let (ctx, m, _) ← startProgram .rv64
    { composites := [Fp.ldDef], funs := Front.Fp.needed [name] ++ [main] } {}
  match ctx.funPtrs.lookup (Fp.pre ++ name) with
  | some p =>
    let (v, _) ← Interp.callFun ctx 5000 (.function ty ts false) (.ptr p)
      (List.zipWith Front.Fp.argVal ts args) m
    return v
  | none => .error (.stuck "function")

def agreesQ (name : String) (args : List Int) : Bool :=
  match Front.Fp.sigsQ.lookup name, Fp.eval name args with
  | some (ty, ts), some r =>
    (match callQ name ty ts args with | .ok w => w == Front.Fp.resVal r | .error _ => false)
  | _, _ => false

/-- 1, 3 and the least subnormal number, as binary128. -/
def one : Int := 0x3fff0000000000000000000000000000
def three : Int := 0x40008000000000000000000000000000
def tiny : Int := 1

#guard agreesQ "mk128" [5, 7]
#guard agreesQ "lo128" [three + 9]
#guard agreesQ "hi128" [three + 9]
#guard agreesQ "neg128" [one]
#guard agreesQ "add128" [one, three + 1]
#guard agreesQ "sub128" [one, one]
#guard agreesQ "mul128" [three + 1, three + 3]
#guard agreesQ "mul128" [tiny, 0x3ffe0000000000000000000000000001]
#guard agreesQ "div128" [one, three]
#guard agreesQ "div128" [0, 0]
#guard agreesQ "lt128" [one, three]
#guard agreesQ "ge128" [0x7fff8000000000000000000000000000, one]
#guard agreesQ "nz128" [tiny]
#guard agreesQ "f2q" [0x3dcccccd]
#guard agreesQ "d2q" [1]
#guard agreesQ "q2f" [three + 1]
#guard agreesQ "q2d" [0x3fff0000000000000800000000000000]
#guard agreesQ "q2i" [0x80000000000000000000000000000000 + three]
#guard agreesQ "q2u" [three]
#guard agreesQ "i2q" [-9223372036854775808]
#guard agreesQ "u2q" [18446744073709551615]
-- the comparison is not trivial
#guard (match callQ "add128" Front.Fp.ldTy [Front.Fp.ldTy, Front.Fp.ldTy] [one, one] with
  | .ok w => w != Front.Fp.ldVal one.toNat | .error _ => false)

/-- What `fp_program128` asks: the program of the sources uses the
function `name`, and it has the structure of a `long double`. -/
def hasLd (name : String) (srcs : List String) : Bool :=
  [Target.rv64, Target.rv32].all fun t =>
    let r : Except String Bool := do
      let tus ← srcs.mapM fun s => do
        return ("t.c", ← Id.run (parseFile t (fun _ => (none : Option String)) "t.c" s))
      let (_, used) ← elabUnits t.dataModel tus
      let p ← elabProgram t tus
      return used.contains name && p.composites.contains Fp.ldDef && (p.funs.map (·.name)).Nodup
    match r with | .ok b => b | .error _ => false

#guard hasLd "add128" ["long double f(long double a) { return a + a; }\nint main(void) { return f(1) != 2; }\n"]
#guard hasLd "mk128" ["int main(void) { return 1.0L != 1.0L; }\n"]
#guard hasLd "d2q" ["double d;\nint main(void) { return d < 1.0L; }\n"]
#guard hasLd "mul128" ["int g(void) { return 0; }\n",
  "int g(void);\nint main(void) { long double x = g(); return x * x != 0; }\n"]
#guard hasLd "sub128" ["struct s { long double x; } u;\nint main(void) { return (int)(u.x - 1); }\n"]

/-! ## Objects of floating type in the core language

The program before `Elab.Fp.coreProgram` runs too: an object of floating
type is one of its encoding (`runMain_core`). -/

/-- What the program of the source returns from `main` before and after
the floating types are replaced. -/
def both (src : String) : Option (Except Stop Int × Except Stop Int) := do
  let tu ← (Id.run (parseFile .rv64 (fun _ => (none : Option String)) "t.c" src)).toOption
  let (p, _) ← (elabUnit Target.rv64.dataModel tu).toOption
  return (runProgram .rv64 p 1000 {}, runProgram .rv64 (Fp.coreProgram p) 1000 {})

def returns (src : String) (v : Int) : Bool :=
  match both src with
  | some (.ok a, .ok b) => a == v && b == v
  | _ => false

-- 1.5 is 0x3ff8000000000000 and 0x3fc00000 (IEC 60559)
#guard returns "union { double d; unsigned long long u; } x;\nint main(void) { double y = 1.5; x.d = y; return (int)(x.u >> 48); }\n" 0x3ff8
#guard returns "union { float f; unsigned u; } x;\nfloat id(float f) { return f; }\nint main(void) { x.f = id(1.5f); return (int)(x.u >> 16); }\n" 0x3fc0
#guard returns "struct s { char c; double d; } a[2];\nint main(void) { a[1].d = 2.0; struct s b = a[1]; union { double d; unsigned long long u; } x; x.d = b.d; return (int)(x.u >> 60) + (int)sizeof a; }\n" 36
-- the check of `elabProgram` is not trivial
#guard Front.Fp.ldOk {} [] && !Front.Fp.ldOk {} ["add128"]
#guard !Front.Fp.ldOk { globals := [{ name := "x", ty := .float .longDouble }] } []
#guard Front.Fp.ldOk { composites := [Fp.ldDef], globals := [{ name := "x", ty := .float .longDouble }] } ["add128"]

end FpHelpersTests
