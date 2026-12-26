-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax

/-!
# Printing the core language as C

This renders core programs as C17 source, for differential testing against
other compilers (`scripts/difftest-run.sh`). The output relies on the core
program being well-typed, so that C's own implicit conversions coincide with
the explicit ones in the core. Every integer constant is printed with an
explicit cast to its kind.

Initialisers of objects with static storage duration are printed as
designated initialisers. This is supported for scalar objects, and for
arrays and structs of scalars.

This module is test infrastructure. It is not part of any correctness
claim.
-/

namespace safecc.C.Print

/-- A C literal for any value representable in `long long` or
`unsigned long long`. -/
def lit (v : Int) : String :=
  if v ≥ 0 then s!"{v}ULL"
  else if v = -9223372036854775808 then "(-9223372036854775807LL-1)"
  else s!"({v}LL)"

def quals (q : Quals) : String :=
  (if q.const then "const " else "") ++ (if q.volatile then "volatile " else "") ++
    (if q.restrict then "restrict " else "")

mutual
/-- `declare t d` declares the declarator `d` with type `t`, for example
`declare (pointer int) "p" = "int (*p)"`. An empty `d` gives a type name,
for use in casts. -/
def declare (t : CType) (d : String) : String :=
  match t with
  | .pointer q t' => declare t' s!"(*{quals q}{d})"
  | .array t' n => declare t' s!"{d}[{n}]"
  | .function r ps v =>
    let params := if ps.isEmpty then (if v then "" else "void")
      else declareParams ps ++ (if v then ", ..." else "")
    declare r s!"{d}({params})"
  | .void => if d.isEmpty then "void" else s!"void {d}"
  | .int k => if d.isEmpty then k.cName else s!"{k.cName} {d}"
  | .float _ => if d.isEmpty then t.render else s!"{t.render} {d}"
  | .composite .struct tag => if d.isEmpty then s!"struct {tag}" else s!"struct {tag} {d}"
  | .composite .union tag => if d.isEmpty then s!"union {tag}" else s!"union {tag} {d}"

def declareParams (ps : List CType) : String :=
  match ps with
  | [] => ""
  | [t] => declare t ""
  | t :: ts => declare t "" ++ ", " ++ declareParams ts
end

def binSym : DataModel.ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%"
  | .shl => "<<" | .shr => ">>" | .band => "&" | .bor => "|" | .bxor => "^"

def cmpSym : DataModel.CmpOp → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def isOne : Expr → Bool
  | .intConst _ 1 => true
  | _ => false

mutual
def expr (e : Expr) : String :=
  match e with
  | .intConst k v => s!"(({k.cName}){lit v})"
  | .nullPtr t => s!"(({declare t ""})0)"
  | .var x => x
  | .deref e => s!"(*{expr e})"
  | .member e _ _ f => s!"({expr e}).{f}"
  | .load _ e => expr e
  | .addrOf e => s!"(&{expr e})"
  | .decay e => expr e
  | .funcAddr f => s!"(&{f})"
  | .unop .neg _ e => s!"(-{expr e})"
  | .unop .bnot _ e => s!"(~{expr e})"
  | .lnot e => s!"(!{expr e})"
  | .binop op _ e1 e2 => s!"({expr e1} {binSym op} {expr e2})"
  | .cmp op _ e1 e2 => s!"({expr e1} {cmpSym op} {expr e2})"
  | .ptrCmp op e1 e2 => s!"({expr e1} {cmpSym op} {expr e2})"
  | .ptrAdd _ p n => s!"({expr p} + {expr n})"
  | .ptrDiff _ p q => s!"({expr p} - {expr q})"
  | .cast _ dst e => s!"(({declare dst ""})({expr e}))"
  | .logAnd e1 e2 => s!"({expr e1} && {expr e2})"
  | .logOr e1 e2 => s!"({expr e1} || {expr e2})"
  | .cond c e1 e2 => s!"({expr c} ? {expr e1} : {expr e2})"
  | .assign _ l r => s!"({expr l} = {expr r})"
  | .assignOp _ op _ post l r =>
    if post && op == .add && isOne r then s!"({expr l}++)"
    else if post && op == .sub && isOne r then s!"({expr l}--)"
    else s!"({expr l} {binSym op}= {expr r})"
  | .ptrAssignAdd _ post l n =>
    if post && isOne n then s!"({expr l}++)" else s!"({expr l} += {expr n})"
  | .vload (.int k) e => s!"(*(volatile {k.cName} *)&{expr e})"
  | .vload t e => s!"(*({t} volatile *)&{expr e})"
  | .vstore (.int k) l r => s!"(*(volatile {k.cName} *)&{expr l} = {expr r})"
  | .vstore t l r => s!"(*({t} volatile *)&{expr l} = {expr r})"
  | .comma e1 e2 => s!"({expr e1}, {expr e2})"
  | .call _ f args => s!"({expr f})({exprs args})"

def exprs (es : List Expr) : String :=
  match es with
  | [] => ""
  | [e] => expr e
  | e :: es => expr e ++ ", " ++ exprs es
end

def indent (n : Nat) : String := String.ofList (List.replicate (2 * n) ' ')

def stmt (n : Nat) (s : Stmt) : String :=
  match s with
  | .skip => s!"{indent n};\n"
  | .expr e => s!"{indent n}{expr e};\n"
  | .seq s1 s2 => stmt n s1 ++ stmt n s2
  | .ite c s1 s2 =>
    s!"{indent n}if ({expr c}) \{\n" ++ stmt (n + 1) s1 ++ s!"{indent n}} else \{\n" ++
      stmt (n + 1) s2 ++ s!"{indent n}}\n"
  | .while c b => s!"{indent n}while ({expr c}) \{\n" ++ stmt (n + 1) b ++ s!"{indent n}}\n"
  | .doWhile b c => s!"{indent n}do \{\n" ++ stmt (n + 1) b ++ s!"{indent n}} while ({expr c});\n"
  | .for c st b =>
    let cs := (c.map expr).getD ""
    let sts := (st.map expr).getD ""
    s!"{indent n}for (; {cs}; {sts}) \{\n" ++ stmt (n + 1) b ++ s!"{indent n}}\n"
  | .break => s!"{indent n}break;\n"
  | .continue => s!"{indent n}continue;\n"
  | .return none => s!"{indent n}return;\n"
  | .return (some e) => s!"{indent n}return {expr e};\n"
  | .block ds b =>
    s!"{indent n}\{\n" ++ String.join (ds.map fun (x, t) => s!"{indent (n + 1)}{declare t x};\n") ++
      stmt (n + 1) b ++ s!"{indent n}}\n"
  | .labeled l b =>
    let lbl := match l with
      | .named x => s!"{x}:"
      | .caseOf v => s!"case {lit v}:"
      | .defaultCase => "default:"
    -- braces keep the label attached to the whole core statement
    s!"{indent n}{lbl} \{\n" ++ stmt (n + 1) b ++ s!"{indent n}}\n"
  | .switch _ e b => s!"{indent n}switch ({expr e}) \{\n" ++ stmt (n + 1) b ++ s!"{indent n}}\n"
  | .goto l => s!"{indent n}goto {l};\n"
  -- Dropping this preserves every execution without UB: there, `x` is
  -- written again before it is read.
  | .uninit x _ => s!"{indent n}; /* {x} becomes indeterminate */\n"

def funHeader (f : FunDef) : String :=
  let ps := if f.params.isEmpty then "void"
    else ", ".intercalate (f.params.map fun (x, t) =>
      match f.counts.lookup x with
      | some n => declare t x ++ s!" /* __counted_by({n}) */"
      | none => declare t x)
  declare f.ret s!"{f.name}({ps})"

/-- A designated initialiser for a global, if it can be expressed. -/
def initializer (dm : DataModel) (tenv : TypeEnv) (g : GlobalVar) : Option String := do
  if g.init.isEmpty then return ""
  let item (i : InitItem) : Option (Nat × String) := match i with
    | .int off k v => some (off, s!"(({k.cName}){lit v})")
    | .addr off x delta =>
      some (off, if delta = 0 then s!"(&{x})" else s!"((void *)((unsigned char *)(&{x}) + {delta}))")
  let items ← g.init.mapM item
  match g.ty with
  | .int _ | .pointer .. =>
    match items with
    | [(0, v)] => return s!" = {v}"
    | _ => none
  | .array elem _ =>
    let (s, _) ← sizeAlign dm tenv elem
    let ds ← items.mapM fun (off, v) => if off % s = 0 then some s!"[{off / s}] = {v}" else none
    return s!" = \{{", ".intercalate ds}}"
  | .composite k tag =>
    let ci ← tenv.find? k tag
    let ds ← items.mapM fun (off, v) => do
      let (m, _) ← (ci.decl.members.zip ci.offsets).find? (fun (_, o) => o == off)
      some s!".{m.name} = {v}"
    return s!" = \{{", ".intercalate ds}}"
  | _ => none

/-- Print a whole program as a C translation unit. -/
def program (dm : DataModel) (p : Program) : String := Id.run do
  let mut out := "/* generated by safecc (core language printer) */\n"
  let mut tenv : TypeEnv := []
  for d in p.composites do
    let kw := if d.kind == .struct then "struct" else "union"
    -- the least alignment of the type is asked for at its first member (§6.7.5)
    let ms := String.join ((List.range d.members.length).zip d.members |>.map fun (i, m) =>
      let al := if i == 0 && d.align > 1 then s!"_Alignas({d.align}) " else ""
      s!"  {al}{declare m.ty m.name};\n")
    out := out ++ s!"{kw} {d.tag} \{\n{ms}};\n"
    tenv := (TypeEnv.define dm tenv d).getD tenv
  for f in p.funs do
    out := out ++ s!"{funHeader f};\n"
  for g in p.globals do
    let q := (if g.align > 1 then s!"_Alignas({g.align}) " else "") ++ if g.readOnly then "const " else ""
    match initializer dm tenv g with
    | some i => out := out ++ s!"static {q}{declare g.ty g.name}{i};\n"
    | none => out := out ++ s!"#error \"cannot print initialiser of {g.name}\"\n"
  for f in p.funs do
    out := out ++ s!"{funHeader f} \{\n" ++ stmt 1 f.body ++ "}\n"
  return out

end safecc.C.Print
