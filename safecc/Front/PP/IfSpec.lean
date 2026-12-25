-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Spec
import safecc.Front.PPExpr

/-!
# What the condition of `#if` is (C17 §6.10.1p1 to p4)

`Controls` relates the text after `#if` or `#elif` to whether the condition
holds. It has the steps of §6.10.1p4, in their order:

1. the `defined` operators are evaluated (`Defineds`);
2. the macros are replaced (`Repl`), and no token `defined` may be left. So a
   `defined` that a replacement makes has no meaning, whatever stands behind it:
   the behaviour is undefined;
3. each preprocessing token becomes a token, an identifier the constant 0
   (`IfTok`);
4. the tokens are a `constant-expression` of the grammar (`Derives`), and its
   value is that of an integer constant expression (`IfVal`).

**Values.** `IfVal` is written on derivation trees of the grammar, one rule for
each production of §6.5 that an integer constant expression can have (§6.6p3,
p6). Every signed type behaves as `intmax_t` and every unsigned one as
`uintmax_t` (`MaxTy`). An operand that is not evaluated has a type (`HasTy`),
which can decide the type of the whole, and no value. An operation without a
defined result has no rule, and so the expression no value; in an operand that
is not evaluated it does no harm. The operations are those of the program
(`DataModel.arith`), with the two implementation-defined choices made there:
`>>` of a negative number is an arithmetic shift (§6.5.7p5), and `&`, `|`, `^`
and `~` work on the two's complement (§6.5p4).

**What the standard leaves open.** §6.10.1p4 does not say what a `defined` in an
argument of a macro is, as in `f(defined X)`. Here it is evaluated first, and
the macro gets 1 or 0. One can also read that the token `defined` is then
"generated as a result of this replacement process", which is undefined.
Character constants have the value that they have in the program
(implementation-defined, §6.10.1p4).
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Token Tree Term NT Sym Derives MaxTy arithSym cmpSym)

/-! ## `defined` (§6.10.1p1) -/

/-- The name is that of a macro: one with a definition, or `__LINE__` or
`__FILE__`, which are predefined (§6.10.8.1). -/
def Ctx.defined (Γ : Ctx) (n : String) : Bool :=
  (Γ.macros n).isSome || n = "__LINE__" || n = "__FILE__"

/-- The token `defined`. -/
def PTok.IsDefined (t : PTok) : Prop := t.kind = .ident ∧ t.s = "defined"

/-- What stands for a `defined` operator: the number 1 or 0 (§6.10.1p1). -/
def Ctx.answer (Γ : Ctx) (t x : PTok) : PTok :=
  { t with kind := .ppNumber, s := if Γ.defined x.s then "1" else "0" }

/-- The `defined` operators of a text are evaluated: `defined X` and
`defined ( X )`. For any other use of `defined` there is no rule, as the
behaviour is undefined (§6.10.1p4). -/
inductive Defineds (Γ : Ctx) : Text → Text → Prop
  | nil : Defineds Γ [] []
  | skip {e : Elt} {ts out : Text} : (∀ t, e = .tok t → ¬ t.IsDefined) → Defineds Γ ts out →
      Defineds Γ (e :: ts) (e :: out)
  | name {t x : PTok} {b ts out : Text} : t.IsDefined → Blank b → x.kind = .ident →
      Defineds Γ ts out → Defineds Γ (.tok t :: b ++ .tok x :: ts) (.tok (Γ.answer t x) :: out)
  | paren {t l x r : PTok} {a b c ts out : Text} : t.IsDefined → Blank a → l.Is "(" → Blank b →
      x.kind = .ident → Blank c → r.Is ")" → Defineds Γ ts out →
      Defineds Γ (.tok t :: a ++ .tok l :: b ++ .tok x :: c ++ .tok r :: ts)
        (.tok (Γ.answer t x) :: out)

/-! ## Tokens (§6.10.1p2, p4) -/

/-- The token that a preprocessing token becomes. A string literal, a floating
constant and any other character become none that can be an operand (§6.6p6). -/
inductive IfTok (dm : DataModel) : PTok → Token → Prop
  /-- "all remaining identifiers (including those lexically identical to
  keywords) are replaced with the pp-number 0" -/
  | ident {t : PTok} : t.kind = .ident → IfTok dm t (.int 0 .int)
  /-- An integer constant has the first type of its list (§6.4.4.1p5) that can
  represent its value, where the types have the ranges of `intmax_t` and
  `uintmax_t`. If there is none, it has no meaning (§6.4.4p2). -/
  | int {t : PTok} {c : IntConst} {k : C.IntKind} : t.kind = .ppNumber → intConst t.s.toList = some c →
      (intConstKinds c).find? (fun k => (c.value : Int) ≤ dm.maxValue (MaxTy.of dm k).kind) = some k →
      IfTok dm t (.int c.value k)
  /-- A character constant (§6.4.4.4p10, p11). -/
  | char {t : PTok} {v : Int} {k : C.IntKind} : t.kind = .charConst → charToken dm t.s = .ok (.char v k) →
      IfTok dm t (.char v k)
  /-- A digraph is the punctuator that it stands for (§6.4.6p3). -/
  | punct {t : PTok} : t.kind = .punct → IfTok dm t (.punct (undigraph t.s))

/-- The tokens of a text. -/
inductive IfToks (dm : DataModel) : Text → List Token → Prop
  | nil : IfToks dm [] []
  | ws {ts : Text} {ks : List Token} : IfToks dm ts ks → IfToks dm (.ws :: ts) ks
  | tok {t : PTok} {k : Token} {ts : Text} {ks : List Token} : IfTok dm t k → IfToks dm ts ks →
      IfToks dm (.tok t :: ts) (k :: ks)

/-! ## Values (§6.6, §6.5) -/

/-- The tree of a punctuator. -/
abbrev p (s : String) : Tree := .leaf (.punct s)

/-- The tree of a unary operator. -/
abbrev u (s : String) : Tree := .node .unaryOperator [p s]

/-- The type of an expression, evaluated or not. There is none if it has an
operator that an integer constant expression cannot have (§6.6p3, p6); a comma
operator it can have where it is not evaluated. -/
inductive HasTy (dm : DataModel) : Tree → MaxTy → Prop
  | int {v : Nat} {k : C.IntKind} : HasTy dm (.leaf (.int v k)) (.of dm k)
  | char {v : Int} {k : C.IntKind} : HasTy dm (.leaf (.char v k)) (.of dm k)
  /-- A production with one symbol on the right-hand side. -/
  | unit {x : NT} {a : Tree} {s : MaxTy} : HasTy dm a s → HasTy dm (.node x [a]) s
  /-- §6.5.1p5 -/
  | paren {x : NT} {a : Tree} {s : MaxTy} : HasTy dm a s → HasTy dm (.node x [p "(", a, p ")"]) s
  /-- §6.5.3.3p2 to p4: the promoted operand's. -/
  | sign {x : NT} {o : String} {a : Tree} {s : MaxTy} : o ∈ ["+", "-", "~"] → HasTy dm a s →
      HasTy dm (.node x [u o, a]) s
  /-- §6.5.3.3p5: `int`. -/
  | not {x : NT} {a : Tree} {s : MaxTy} : HasTy dm a s → HasTy dm (.node x [u "!", a]) .intmax
  /-- §6.5.5p3, §6.5.6p4, §6.5.10p3, §6.5.11p3, §6.5.12p3: the common type
  (§6.3.1.8). -/
  | arith {x : NT} {o : DataModel.ArithOp} {a b : Tree} {s t : MaxTy} : o.isShift = false →
      HasTy dm a s → HasTy dm b t → HasTy dm (.node x [a, p (arithSym o), b]) (.common s t)
  /-- §6.5.7p3: that of the left operand. -/
  | shift {x : NT} {o : DataModel.ArithOp} {a b : Tree} {s t : MaxTy} : o.isShift = true →
      HasTy dm a s → HasTy dm b t → HasTy dm (.node x [a, p (arithSym o), b]) s
  /-- §6.5.8p6, §6.5.9p3: `int`. -/
  | cmp {x : NT} {o : DataModel.CmpOp} {a b : Tree} {s t : MaxTy} :
      HasTy dm a s → HasTy dm b t → HasTy dm (.node x [a, p (cmpSym o), b]) .intmax
  /-- §6.5.13p3, §6.5.14p3: `int`. -/
  | logic {x : NT} {o : String} {a b : Tree} {s t : MaxTy} : o ∈ ["&&", "||"] →
      HasTy dm a s → HasTy dm b t → HasTy dm (.node x [a, p o, b]) .intmax
  /-- §6.5.17p2: that of the right operand. -/
  | comma {x : NT} {a b : Tree} {s t : MaxTy} :
      HasTy dm a s → HasTy dm b t → HasTy dm (.node x [a, p ",", b]) t
  /-- §6.5.15p5: the common type of the second and the third operand. -/
  | cond {x : NT} {c a b : Tree} {r s t : MaxTy} : HasTy dm c r → HasTy dm a s → HasTy dm b t →
      HasTy dm (.node x [c, p "?", a, p ":", b]) (.common s t)

/-- The value and the type of an expression that is evaluated. -/
inductive IfVal (dm : DataModel) : Tree → Int → MaxTy → Prop
  | int {v : Nat} {k : C.IntKind} : IfVal dm (.leaf (.int v k)) v (.of dm k)
  | char {v : Int} {k : C.IntKind} : IfVal dm (.leaf (.char v k)) v (.of dm k)
  | unit {x : NT} {a : Tree} {v : Int} {s : MaxTy} : IfVal dm a v s → IfVal dm (.node x [a]) v s
  | paren {x : NT} {a : Tree} {v : Int} {s : MaxTy} : IfVal dm a v s →
      IfVal dm (.node x [p "(", a, p ")"]) v s
  /-- §6.5.3.3p2 -/
  | plus {x : NT} {a : Tree} {v : Int} {s : MaxTy} : IfVal dm a v s → IfVal dm (.node x [u "+", a]) v s
  /-- §6.5.3.3p3; overflow is undefined (§6.5p5). -/
  | neg {x : NT} {a : Tree} {v r : Int} {s : MaxTy} : IfVal dm a v s → dm.neg s.kind v = .ok r →
      IfVal dm (.node x [u "-", a]) r s
  /-- §6.5.3.3p4 -/
  | compl {x : NT} {a : Tree} {v : Int} {s : MaxTy} : IfVal dm a v s →
      IfVal dm (.node x [u "~", a]) (dm.bnot s.kind v) s
  /-- §6.5.3.3p5 -/
  | not {x : NT} {a : Tree} {v : Int} {s : MaxTy} : IfVal dm a v s →
      IfVal dm (.node x [u "!", a]) (if v = 0 then 1 else 0) .intmax
  /-- §6.5.5, §6.5.6, §6.5.10 to §6.5.12: after the usual arithmetic conversions
  (§6.3.1.8). There is no rule if the result is undefined: a division by zero
  (§6.5.5p5), or overflow (§6.5p5, §6.5.5p6). -/
  | arith {x : NT} {o : DataModel.ArithOp} {a b : Tree} {v w r : Int} {s t : MaxTy} : o.isShift = false →
      IfVal dm a v s → IfVal dm b w t →
      dm.arith o (MaxTy.common s t).kind (dm.convert (MaxTy.common s t).kind v)
        (dm.convert (MaxTy.common s t).kind w) = .ok r →
      IfVal dm (.node x [a, p (arithSym o), b]) r (.common s t)
  /-- §6.5.7p3 to p5. There is no rule if the count is negative or 64 or more,
  or if a negative number or one that is too large is shifted to the left. -/
  | shift {x : NT} {o : DataModel.ArithOp} {a b : Tree} {v w r : Int} {s t : MaxTy} : o.isShift = true →
      IfVal dm a v s → IfVal dm b w t → dm.arith o s.kind v w = .ok r →
      IfVal dm (.node x [a, p (arithSym o), b]) r s
  /-- §6.5.8p6, §6.5.9p3 -/
  | cmp {x : NT} {o : DataModel.CmpOp} {a b : Tree} {v w : Int} {s t : MaxTy} :
      IfVal dm a v s → IfVal dm b w t →
      IfVal dm (.node x [a, p (cmpSym o), b])
        (DataModel.cmp o (dm.convert (MaxTy.common s t).kind v) (dm.convert (MaxTy.common s t).kind w))
        .intmax
  /-- §6.5.13p4: the second operand is not evaluated if the first is 0. -/
  | andFalse {x : NT} {a b : Tree} {s t : MaxTy} : IfVal dm a 0 s → HasTy dm b t →
      IfVal dm (.node x [a, p "&&", b]) 0 .intmax
  | andTrue {x : NT} {a b : Tree} {v w : Int} {s t : MaxTy} : IfVal dm a v s → v ≠ 0 → IfVal dm b w t →
      IfVal dm (.node x [a, p "&&", b]) (if w = 0 then 0 else 1) .intmax
  /-- §6.5.14p4: the second operand is not evaluated if the first is not 0. -/
  | orTrue {x : NT} {a b : Tree} {v : Int} {s t : MaxTy} : IfVal dm a v s → v ≠ 0 → HasTy dm b t →
      IfVal dm (.node x [a, p "||", b]) 1 .intmax
  | orFalse {x : NT} {a b : Tree} {w : Int} {s t : MaxTy} : IfVal dm a 0 s → IfVal dm b w t →
      IfVal dm (.node x [a, p "||", b]) (if w = 0 then 0 else 1) .intmax
  /-- §6.5.15p4, p5: only one of the second and the third operand is evaluated;
  the result is converted to the common type of both. -/
  | condTrue {x : NT} {c a b : Tree} {v w : Int} {r s t : MaxTy} : IfVal dm c v r → v ≠ 0 →
      IfVal dm a w s → HasTy dm b t →
      IfVal dm (.node x [c, p "?", a, p ":", b]) (dm.convert (MaxTy.common s t).kind w) (.common s t)
  | condFalse {x : NT} {c a b : Tree} {w : Int} {r s t : MaxTy} : IfVal dm c 0 r →
      HasTy dm a s → IfVal dm b w t →
      IfVal dm (.node x [c, p "?", a, p ":", b]) (dm.convert (MaxTy.common s t).kind w) (.common s t)

/-- **The condition of `#if`** (§6.10.1p3, p4): with the definitions `Γ`, the
text `ts` after `#if` holds or not. -/
inductive Controls (χ : Choices) (dm : DataModel) (Γ : Ctx) : Text → Bool → Prop
  | mk {ts ts1 ts2 : Text} {ks : List Token} {t : Tree} {v : Int} {s : MaxTy} :
      Defineds Γ ts ts1 → Repl χ Γ [] ts1 ts2 → (∀ t, .tok t ∈ ts2 → ¬ t.IsDefined) →
      IfToks dm ts2 ks → Derives (.n .constantExpression) ks t → IfVal dm t v s →
      Controls χ dm Γ ts (decide (v ≠ 0))

end safecc.Front.PP
