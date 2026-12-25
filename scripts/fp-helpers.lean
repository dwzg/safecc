-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Link
import safecc.Front.Wide.Text

/-!
Writes `safecc/Front/Fp/Helpers.lean`: the functions for floating-point
arithmetic as terms of the core language, from their C text
(`safecc.Front.Elab.Fp.helpers`). To be run after a change of the text:

    lake env lean --run scripts/fp-helpers.lean > /tmp/Helpers.lean
    mv /tmp/Helpers.lean safecc/Front/Fp/Helpers.lean

`safecc_tests/FpHelpers.lean` checks that the file is up to date. With the
argument `wide` it writes `safecc/Front/Wide/Core.lean`, the functions on
64-bit integers for RV32 (`safecc.Front.Wide.helpers`), in the same way;
`safecc_tests/WideHelpers.lean` checks that one.
-/

open safecc safecc.C safecc.Front safecc.Front.Elab

def kind (k : IntKind) : String := "." ++ ((reprStr k).splitOn ".").getLast!

partial def ty : CType → String
  | .void => ".void"
  | .int k => s!"(.int {kind k})"
  | .pointer ⟨false, false, false⟩ t => s!"(.pointer \{} {ty t})"
  | .composite .struct t => s!"(.composite .struct {t.quote})"
  | .function r ps false => s!"(.function {ty r} [{", ".intercalate (ps.map ty)}] false)"
  | t => panic! s!"type {t}"

def last (s : String) : String := "." ++ (s.splitOn ".").getLast!

partial def ex : Expr → String
  | .intConst k v => s!"(.intConst {kind k} {if v < 0 then s!"({v})" else s!"{v}"})"
  | .nullPtr t => s!"(.nullPtr {ty t})"
  | .var x => s!"(.var {x.quote})"
  | .deref e => s!"(.deref {ex e})"
  | .member e k t f => s!"(.member {ex e} {last (reprStr k)} {t.quote} {f.quote})"
  | .load t e => s!"(.load {ty t} {ex e})"
  | .addrOf e => s!"(.addrOf {ex e})"
  | .funcAddr f => s!"(.funcAddr {f.quote})"
  | .unop op k e => s!"(.unop {last (reprStr op)} {kind k} {ex e})"
  | .lnot e => s!"(.lnot {ex e})"
  | .binop op k a b => s!"(.binop {last (reprStr op)} {kind k} {ex a} {ex b})"
  | .cmp op k a b => s!"(.cmp {last (reprStr op)} {kind k} {ex a} {ex b})"
  | .ptrAdd t a b => s!"(.ptrAdd {ty t} {ex a} {ex b})"
  | .cast s t e => s!"(.cast {ty s} {ty t} {ex e})"
  | .comma a b => s!"(.comma {ex a} {ex b})"
  | .ptrCmp op a b => s!"(.ptrCmp {last (reprStr op)} {ex a} {ex b})"
  | .logAnd a b => s!"(.logAnd {ex a} {ex b})"
  | .logOr a b => s!"(.logOr {ex a} {ex b})"
  | .cond c a b => s!"(.cond {ex c} {ex a} {ex b})"
  | .assign t l r => s!"(.assign {ty t} {ex l} {ex r})"
  | .assignOp lk op ck p l r =>
    s!"(.assignOp {kind lk} {last (reprStr op)} {kind ck} {p} {ex l} {ex r})"
  | .call t f args => s!"(.call {ty t} {ex f} [{", ".intercalate (args.map ex)}])"
  | _ => panic! "expression"

def op (e : Option Expr) : String := match e with | none => "none" | some e => s!"(some {ex e})"

def decls (ds : List (Ident × CType)) : String :=
  "[" ++ ", ".intercalate (ds.map fun d => s!"({d.1.quote}, {ty d.2})") ++ "]"

partial def st (ind : String) : Stmt → String
  | .skip => ".skip"
  | .expr e => s!".expr {ex e}"
  | .seq a b => s!".seq ({st (ind ++ " ") a}) <|\n{ind}{st ind b}"
  | .ite c a b => s!".ite {ex c}\n{ind}  ({st (ind ++ "   ") a})\n{ind}  ({st (ind ++ "   ") b})"
  | .for c s b => s!".for {op c} {op s}\n{ind}  ({st (ind ++ "   ") b})"
  | .return e => s!".return {op e}"
  | .block ds b => s!".block {decls ds} <|\n{ind}{st ind b}"
  | .uninit x t => s!".uninit {x.quote} {ty t}"
  | _ => panic! "statement"

/-- Breaks a line after a space or an opening parenthesis, so that no line
is longer than 100 characters. A string has no space in it. -/
partial def wrap (l : String) : List String :=
  let ind := (l.toList.takeWhile (· == ' ')).length
  let rec go (acc : List String) (cs : List Char) : List String :=
    if cs.length ≤ 100 then acc ++ [String.ofList cs] else
      let hd := cs.take 100
      let k := 100 - (hd.reverse.takeWhile (· != ' ')).length
      go (acc ++ [(String.ofList (cs.take (k - 1)))]) (List.replicate (ind + 4) ' ' ++ cs.drop k)
  go [] l.toList

/-- What is written: the C text, the prefix of the names, and the head of
the file, up to its namespace. -/
structure Job where
  text : String
  pre : String
  head : String
  ns : String

def fpJob : Job where
  text := Fp.source (Fp.helpers.map (·.1))
  pre := Fp.pre
  head := "# The functions for floating-point arithmetic

The functions of `safecc.Front.Elab.Fp.helpers` as terms of the core
language: what `elabProgram` adds to a program (`safecc.Front.Fp.Link`).
Written by `scripts/fp-helpers.lean` from their C text, which says what
they are; `safecc_tests/FpHelpers.lean` checks that these are the terms
the elaborator gives for it. Do not edit."
  ns := "safecc.Front.Fp.Core"

def wideJob : Job where
  text := Wide.source Wide.helpers
  pre := "__safecc_ll_"
  head := "# The functions on 64-bit integers for RV32

The functions of `safecc.Front.Wide.helpers` as terms of the core
language: what `Wide.lower` adds to a program. Written by
`scripts/fp-helpers.lean` (argument `wide`) from their C text, which says
what they are; `safecc_tests/WideHelpers.lean` checks that these are the
terms the elaborator gives for it. Do not edit."
  ns := "safecc.Front.Wide.Core"

/-- The name of the definition: that of the function without the prefix. -/
def short (j : Job) (f : FunDef) : String :=
  (f.name.drop j.pre.length).toString

def main (args : List String) : IO Unit := do
  let j := if args == ["wide"] then wideJob else fpJob
  match Id.run (parseFile .rv64 (fun _ => (none : Option String)) "<functions>" j.text) with
  | .error e => throw (.userError e)
  | .ok tu =>
    match elabUnit Target.rv64.dataModel tu with
    | .error e => throw (.userError e)
    | .ok (p, _) =>
      let funs := (Fp.helperProgram p).funs.filter (·.name != "main")
      IO.println s!"-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax

/-!
{j.head}
-/

namespace {j.ns}

open safecc.C
"
      for f in funs do
        IO.println s!"/-- `{f.name}`. -/"
        IO.println s!"def {short j f} : FunDef where"
        IO.println s!"  name := {f.name.quote}"
        IO.println s!"  ret := {ty f.ret}"
        for l in (s!"  params := {decls f.params}" :: ("  body := " ++ st "    " f.body).splitOn "\n") do
          for w in wrap l do IO.println w
        IO.println ""
      IO.println "/-- The functions, each after those it calls. -/"
      for w in wrap s!"def funs : List FunDef := [{", ".intercalate (funs.map (short j))}]" do IO.println w
      IO.println s!"\nend {j.ns}"
