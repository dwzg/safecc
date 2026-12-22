-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast

/-!
# The compound literals of a block item

A compound literal in the body of a function is an unnamed object with
automatic storage duration, whose lifetime is that of the enclosing block
(§6.5.2.5p5): the block allocates it as it is entered, as it allocates the
objects it declares (§6.2.4p6). The elaborator declares it at the head of
the core block. For a block item that has exactly one compound literal,
in the expression of an expression statement or a `return` statement or
in a declaration (`itemLit`), it names the object before the item, under
the identifier `litName`, which no identifier of the source is
(§6.4.2.1p1), and declares it after the item; the literal designates it.
The literals of other items are declared where the elaborator meets them.
Either way the object is the same: one per literal, allocated as the
block is entered, initialized each time the literal is evaluated.

`lits` counts the compound literals of a syntax tree, wherever they are,
in type names and declarators too.
-/

namespace safecc.Front.Elab

/-- The identifier that names the object of the compound literal of a
block item (`itemLit`); not an identifier of the source (§6.4.2.1p1), nor
the name of the array of a string literal, which starts with `.lit`
(`strName`; that of `""` is `.lit`). -/
def litName : String := ".compound"

mutual
/-- The number of compound literals in an expression (§6.5.2.5). -/
def litsE : Ast.Expr → Nat
  | .ident _ | .const _ | .string _ => 0
  | .paren e | .member e _ _ | .postfix _ e | .prefix _ e | .unary _ e | .sizeofE e => litsE e
  | .generic c assocs => litsE c + litsG assocs
  | .index a i => litsE a + litsE i
  | .call f args => litsE f + litsL args
  | .compound t items _ => 1 + litsT t + litsI items
  | .sizeofT t | .alignofT t => litsT t
  | .cast t e => litsT t + litsE e
  | .binary _ a b | .assign _ a b | .comma a b => litsE a + litsE b
  | .cond c a b => litsE c + litsE a + litsE b

def litsL : List Ast.Expr → Nat
  | [] => 0
  | e :: es => litsE e + litsL es

def litsG : List Ast.GenericAssoc → Nat
  | [] => 0
  | .mk (some t) e :: as => litsT t + litsE e + litsG as
  | .mk none e :: as => litsE e + litsG as

def litsT : Ast.TypeName → Nat
  | .mk specs d => litsS specs + litsD d

def litsS : List Ast.Spec → Nat
  | [] => 0
  | .su _ _ members :: ss => litsM members + litsS ss
  | .enum _ items _ :: ss => litsN items + litsS ss
  | .alignasT t :: ss => litsT t + litsS ss
  | .alignasE e :: ss => litsE e + litsS ss
  | _ :: ss => litsS ss

def litsM : List Ast.StructDecl → Nat
  | [] => 0
  | .field specs ds :: ms => litsS specs + litsSD ds + litsM ms
  | .assert e _ :: ms => litsE e + litsM ms

def litsSD : List Ast.StructDeclarator → Nat
  | [] => 0
  | .mk d (some w) :: ds => litsD d + litsE w + litsSD ds
  | .mk d none :: ds => litsD d + litsSD ds

def litsN : List Ast.Enumerator → Nat
  | [] => 0
  | .mk _ (some e) :: ns => litsE e + litsN ns
  | .mk _ none :: ns => litsN ns

def litsD : Ast.Declarator → Nat
  | .mk _ d => litsDD d

def litsDD : Ast.DirectDecl → Nat
  | .none | .ident _ => 0
  | .paren d => litsD d
  | .array d _ (some e) => litsDD d + litsE e
  | .array d _ none => litsDD d
  | .func d ps _ => litsDD d + litsP ps

def litsP : List Ast.Param → Nat
  | [] => 0
  | .mk specs d :: ps => litsS specs + litsD d + litsP ps

def litsInit : Ast.Init → Nat
  | .expr e => litsE e
  | .list items _ => litsI items

def litsI : List Ast.InitItem → Nat
  | [] => 0
  | .mk desig i :: items => litsDs desig + litsInit i + litsI items

def litsDs : List Ast.Designator → Nat
  | [] => 0
  | .index e :: ds => litsE e + litsDs ds
  | .field _ :: ds => litsDs ds
end

/-- The number of compound literals in the declarators of a declaration
and their initializers. -/
def litsIDs : List Ast.InitDeclarator → Nat
  | [] => 0
  | d :: ds => litsD d.d + (d.init.map litsInit).getD 0 + litsIDs ds

/-- The number of compound literals in a declaration. -/
def litsDecl : Ast.Decl → Nat
  | .decl specs ds => litsS specs + litsIDs ds
  | .assert e _ => litsE e

mutual
/-- The first compound literal in an expression, if any. -/
def findE : Ast.Expr → Option Ast.Expr
  | .ident _ | .const _ | .string _ => none
  | .paren e | .member e _ _ | .postfix _ e | .prefix _ e | .unary _ e | .sizeofE e => findE e
  | .generic c assocs => findE c <|> findG assocs
  | .index a i => findE a <|> findE i
  | .call f args => findE f <|> findL args
  | .compound t items c => some (.compound t items c)
  | .sizeofT t | .alignofT t => findT t
  | .cast t e => findT t <|> findE e
  | .binary _ a b | .assign _ a b | .comma a b => findE a <|> findE b
  | .cond c a b => findE c <|> findE a <|> findE b

def findL : List Ast.Expr → Option Ast.Expr
  | [] => none
  | e :: es => findE e <|> findL es

def findG : List Ast.GenericAssoc → Option Ast.Expr
  | [] => none
  | .mk (some t) e :: as => findT t <|> findE e <|> findG as
  | .mk none e :: as => findE e <|> findG as

def findT : Ast.TypeName → Option Ast.Expr
  | .mk specs d => findS specs <|> findD d

def findS : List Ast.Spec → Option Ast.Expr
  | [] => none
  | .su _ _ members :: ss => findM members <|> findS ss
  | .enum _ items _ :: ss => findN items <|> findS ss
  | .alignasT t :: ss => findT t <|> findS ss
  | .alignasE e :: ss => findE e <|> findS ss
  | _ :: ss => findS ss

def findM : List Ast.StructDecl → Option Ast.Expr
  | [] => none
  | .field specs ds :: ms => findS specs <|> findSD ds <|> findM ms
  | .assert e _ :: ms => findE e <|> findM ms

def findSD : List Ast.StructDeclarator → Option Ast.Expr
  | [] => none
  | .mk d (some w) :: ds => findD d <|> findE w <|> findSD ds
  | .mk d none :: ds => findD d <|> findSD ds

def findN : List Ast.Enumerator → Option Ast.Expr
  | [] => none
  | .mk _ (some e) :: ns => findE e <|> findN ns
  | .mk _ none :: ns => findN ns

def findD : Ast.Declarator → Option Ast.Expr
  | .mk _ d => findDD d

def findDD : Ast.DirectDecl → Option Ast.Expr
  | .none | .ident _ => none
  | .paren d => findD d
  | .array d _ (some e) => findDD d <|> findE e
  | .array d _ none => findDD d
  | .func d ps _ => findDD d <|> findP ps

def findP : List Ast.Param → Option Ast.Expr
  | [] => none
  | .mk specs d :: ps => findS specs <|> findD d <|> findP ps

def findInit : Ast.Init → Option Ast.Expr
  | .expr e => findE e
  | .list items _ => findI items

def findI : List Ast.InitItem → Option Ast.Expr
  | [] => none
  | .mk desig i :: items => findDs desig <|> findInit i <|> findI items

def findDs : List Ast.Designator → Option Ast.Expr
  | [] => none
  | .index e :: ds => findE e <|> findDs ds
  | .field _ :: ds => findDs ds
end

/-- The first compound literal of the declarators of a declaration and
their initializers, if any. -/
def findIDs : List Ast.InitDeclarator → Option Ast.Expr
  | [] => none
  | d :: ds => findD d.d <|> (d.init.bind findInit) <|> findIDs ds

/-- The first compound literal of a declaration, if any. -/
def findDecl : Ast.Decl → Option Ast.Expr
  | .decl specs ds => findS specs <|> findIDs ds
  | .assert e _ => findE e

/-- The compound literal of a block item that has exactly one, in the
expression of an expression statement or of a `return` statement, or in
a declaration, whose type name defines no structure, union or
enumeration type (§6.7.2.1, §6.7.2.2, §6.7.2.3): the elaborator then
names its object before the item (`litName`). -/
def itemLit? (it : Ast.BlockItem) : Option (Ast.TypeName × List Ast.InitItem × Bool) :=
  let one : Option Ast.Expr := match it with
    | .stmt _ (.expr (some e)) | .stmt _ (.return (some e)) =>
      if litsE e == 1 then findE e else none
    | .decl _ d => if litsDecl d == 1 then findDecl d else none
    | .stmt _ _ => none
  match one with
  | some (.compound (.mk specs d) items c) =>
    let defines : Ast.Spec → Bool
      | .su _ _ _ | .enum .. => true
      | _ => false
    if specs.any defines then none else some (.mk specs d, items, c)
  | _ => none

/-- Whether the elaborator names the object of the compound literal of a
block item before the item (`itemLit?`). -/
def itemLit (it : Ast.BlockItem) : Bool := (itemLit? it).isSome

/-- Whether a block item has no compound literal where `itemLit?` looks
for one: then the elaborator names no object before it. -/
def itemNoLit : Ast.BlockItem → Bool
  | .stmt _ (.expr (some e)) | .stmt _ (.return (some e)) => litsE e == 0
  | .decl _ d => litsDecl d == 0
  | .stmt _ _ => true

theorem itemLit_of_noLit {it : Ast.BlockItem} (h : itemNoLit it = true) : itemLit it = false := by
  unfold itemLit itemLit?
  cases it with
  | decl l d =>
    simp only [itemNoLit, beq_iff_eq] at h
    simp [h]
  | stmt l st =>
    cases st with
    | expr e =>
      cases e with
      | none => rfl
      | some e => simp only [itemNoLit, beq_iff_eq] at h; simp [h]
    | «return» e =>
      cases e with
      | none => rfl
      | some e => simp only [itemNoLit, beq_iff_eq] at h; simp [h]
    | _ => rfl

theorem itemNoLit_suRef {l : Nat} {u u' : Bool} {o : Option String} {members : List Ast.StructDecl}
    {y : String} {ds : List Ast.InitDeclarator}
    (h : itemNoLit (.decl l (.decl [.su u o members] ds)) = true) :
    itemNoLit (.decl l (.decl [.suRef u' y] ds)) = true := by
  simp only [itemNoLit, litsDecl, litsS, beq_iff_eq] at h ⊢
  omega

end safecc.Front.Elab
