-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.IfSpec

/-!
# The value of an `#if` expression

`PExpr.eval` gives the value that the specification gives to the derivation tree
of the expression (`safecc.Front.PP.IfVal`), and fails where that gives none
(`ifVal_iff`). The type and the value of a tree are unique.
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Token Tree Term NT Sym Derives MaxTy arithSym cmpSym PExpr IfBin IfUn liftTree)

variable {dm : DataModel}

/-! ## Operators by their spelling -/

/-- All binary operators. -/
def allBins : List IfBin := .comma :: binOps

theorem mem_allBins (o : IfBin) : o ∈ allBins := by
  cases o with
  | arith o => cases o <;> decide
  | cmp o => cases o <;> decide
  | _ => decide

theorem sym_inj {o o' : IfBin} (h : o.sym = o'.sym) : o = o' := by
  have key : ∀ a ∈ allBins, ∀ b ∈ allBins, a.sym = b.sym → a = b := by decide
  exact key _ (mem_allBins o) _ (mem_allBins o') h

theorem unSym_inj {o o' : IfUn} (h : o.sym = o'.sym) : o = o' := by
  revert h; cases o <;> cases o' <;> decide

/-! ## Inversion -/

theorem ty_punct {q : String} {s : MaxTy} : ¬ HasTy dm (p q) s := by intro h; cases h

theorem val_punct {q : String} {v : Int} {s : MaxTy} : ¬ IfVal dm (p q) v s := by intro h; cases h

theorem ty_unit {x : NT} {a : Tree} {s : MaxTy} : HasTy dm (.node x [a]) s ↔ HasTy dm a s :=
  ⟨fun h => by cases h; assumption, .unit⟩

theorem val_unit {x : NT} {a : Tree} {v : Int} {s : MaxTy} : IfVal dm (.node x [a]) v s ↔ IfVal dm a v s :=
  ⟨fun h => by cases h; assumption, .unit⟩

theorem ty_lift : ∀ (n l : Nat) {t : Tree} {s : MaxTy}, HasTy dm (liftTree n l t) s ↔ HasTy dm t s
  | 0, _, _, _ => Iff.rfl
  | n + 1, l, _, _ => ty_unit.trans (ty_lift n (l + 1))

theorem val_lift : ∀ (n l : Nat) {t : Tree} {v : Int} {s : MaxTy},
    IfVal dm (liftTree n l t) v s ↔ IfVal dm t v s
  | 0, _, _, _, _ => Iff.rfl
  | n + 1, l, _, _, _ => val_unit.trans (val_lift n (l + 1))

/-- The type of an operation, from those of its operands. -/
def binTy : IfBin → MaxTy → MaxTy → MaxTy
  | .arith o, s, t => if o.isShift then s else .common s t
  | .cmp _, _, _ | .land, _, _ | .lor, _, _ => .intmax
  | .comma, _, t => t

theorem ty_bin {x : NT} {o : IfBin} {a b : Tree} {s t : MaxTy} (ha : HasTy dm a s) (hb : HasTy dm b t) :
    HasTy dm (.node x [a, p o.sym, b]) (binTy o s t) := by
  cases o with
  | arith o =>
    cases h : o.isShift with
    | false => simp only [binTy, h]; exact .arith h ha hb
    | true => simp only [binTy, h]; exact .shift h ha hb
  | cmp o => exact .cmp ha hb
  | land => exact .logic (by decide) ha hb
  | lor => exact .logic (by decide) ha hb
  | comma => exact .comma ha hb

theorem ty_bin_inv {x : NT} {q : String} {a b : Tree} {r : MaxTy} (h : HasTy dm (.node x [a, p q, b]) r) :
    ∃ o s t, q = IfBin.sym o ∧ HasTy dm a s ∧ HasTy dm b t ∧ r = binTy o s t := by
  generalize hT : Tree.node x [a, p q, b] = T at h
  cases h with
  | paren h => cases hT; exact absurd h ty_punct
  | arith ho h1 h2 => cases hT; exact ⟨.arith _, _, _, rfl, h1, h2, by simp [binTy, ho]⟩
  | shift ho h1 h2 => cases hT; exact ⟨.arith _, _, _, rfl, h1, h2, by simp [binTy, ho]⟩
  | cmp h1 h2 => cases hT; exact ⟨.cmp _, _, _, rfl, h1, h2, rfl⟩
  | logic ho h1 h2 =>
    cases hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨.land, _, _, rfl, h1, h2, rfl⟩
    · exact ⟨.lor, _, _, rfl, h1, h2, rfl⟩
  | comma h1 h2 => cases hT; exact ⟨.comma, _, _, rfl, h1, h2, rfl⟩
  | _ => cases hT

theorem ty_paren_inv {x : NT} {a : Tree} {r : MaxTy} (h : HasTy dm (.node x [p "(", a, p ")"]) r) :
    HasTy dm a r := by
  generalize hT : Tree.node x [p "(", a, p ")"] = T at h
  cases h with
  | paren h => cases hT; exact h
  | arith _ h1 _ | shift _ h1 _ | cmp h1 _ | logic _ h1 _ | comma h1 _ => cases hT; exact absurd h1 ty_punct
  | _ => cases hT

/-- The type of a unary operation. -/
def unTy : IfUn → MaxTy → MaxTy
  | .not, _ => .intmax
  | _, s => s

theorem ty_un {x : NT} {o : IfUn} {a : Tree} {s : MaxTy} (h : HasTy dm a s) :
    HasTy dm (.node x [u o.sym, a]) (unTy o s) := by
  cases o with
  | not => exact .not h
  | _ => exact .sign (by decide) h

theorem ty_un_inv {x : NT} {q : String} {a : Tree} {r : MaxTy} (h : HasTy dm (.node x [u q, a]) r) :
    ∃ o s, q = IfUn.sym o ∧ HasTy dm a s ∧ r = unTy o s := by
  generalize hT : Tree.node x [u q, a] = T at h
  cases h with
  | sign ho h =>
    cases hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨.plus, _, rfl, h, rfl⟩
    · exact ⟨.neg, _, rfl, h, rfl⟩
    · exact ⟨.compl, _, rfl, h, rfl⟩
  | not h => cases hT; exact ⟨.not, _, rfl, h, rfl⟩
  | _ => cases hT

theorem ty_cond_inv {x : NT} {c a b : Tree} {q : MaxTy} (h : HasTy dm (.node x [c, p "?", a, p ":", b]) q) :
    ∃ r s t, HasTy dm c r ∧ HasTy dm a s ∧ HasTy dm b t ∧ q = .common s t := by
  generalize hT : Tree.node x [c, p "?", a, p ":", b] = T at h
  cases h with
  | cond h1 h2 h3 => cases hT; exact ⟨_, _, _, h1, h2, h3, rfl⟩
  | _ => simp at hT

/-- The type of an expression is unique. -/
theorem ty_unique {t : Tree} {s : MaxTy} (h : HasTy dm t s) : ∀ {s' : MaxTy}, HasTy dm t s' → s = s' := by
  have hb : ∀ {x : NT} {o : IfBin} {a b : Tree} {s t r : MaxTy},
      (∀ {s'}, HasTy dm a s' → s = s') → (∀ {s'}, HasTy dm b s' → t = s') →
      HasTy dm (.node x [a, p o.sym, b]) r → binTy o s t = r := by
    intro x o a b s t r h1 h2 h
    obtain ⟨o', s', t', ho, h3, h4, rfl⟩ := ty_bin_inv h
    rw [sym_inj ho, h1 h3, h2 h4]
  induction h with
  | int => intro s' h; cases h; rfl
  | char => intro s' h; cases h; rfl
  | unit _ ih => intro s' h; exact ih (ty_unit.1 h)
  | paren _ ih => intro s' h; exact ih (ty_paren_inv h)
  | sign ho _ ih =>
    intro s' h
    obtain ⟨o', t, rfl, h1, rfl⟩ := ty_un_inv h
    rw [ih h1]
    cases o' with
    | not => exact absurd ho (by decide)
    | _ => rfl
  | not _ ih =>
    intro s' h
    obtain ⟨o', t, ho, h1, rfl⟩ := ty_un_inv h
    rw [← unSym_inj (o := .not) ho]; rfl
  | arith ho _ _ ih1 ih2 => intro s' h; have := hb (o := .arith _) ih1 ih2 h; simpa [binTy, ho] using this
  | shift ho _ _ ih1 ih2 => intro s' h; have := hb (o := .arith _) ih1 ih2 h; simpa [binTy, ho] using this
  | cmp _ _ ih1 ih2 => intro s' h; exact hb (o := .cmp _) ih1 ih2 h
  | logic ho _ _ ih1 ih2 =>
    intro s' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hb (o := .land) ih1 ih2 h
    · exact hb (o := .lor) ih1 ih2 h
  | comma _ _ ih1 ih2 => intro s' h; exact hb (o := .comma) ih1 ih2 h
  | cond _ _ _ _ ih1 ih2 =>
    intro s' h
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := ty_cond_inv h
    rw [ih1 h1, ih2 h2]

/-! ## The type and the value of an expression -/

theorem core_ty : ∀ e : PExpr, HasTy dm e.core (e.ty dm)
  | .int _ _ => .unit .int
  | .char _ _ => .unit .char
  | .paren a => .paren ((ty_lift _ _).2 (core_ty a))
  | .un o a => by
    have := ty_un (x := .unaryExpression) (o := o) ((ty_lift (a.lv - 13) 13).2 (core_ty a))
    cases o <;> exact this
  | .bin o a b => by
    have := ty_bin (x := lvNT o.lv) (o := o) ((ty_lift (a.lv - o.lv) o.lv).2 (core_ty a))
      ((ty_lift (b.lv - (o.lv + 1)) (o.lv + 1)).2 (core_ty b))
    cases o <;> exact this
  | .cond c a b => .cond ((ty_lift _ _).2 (core_ty c)) ((ty_lift _ _).2 (core_ty a)) ((ty_lift _ _).2 (core_ty b))

/-- An expression that has a value has a type. -/
theorem val_ty {t : Tree} {v : Int} {s : MaxTy} (h : IfVal dm t v s) : HasTy dm t s := by
  induction h with
  | int => exact .int
  | char => exact .char
  | unit _ ih => exact .unit ih
  | paren _ ih => exact .paren ih
  | plus _ ih => exact .sign (by decide) ih
  | neg _ _ ih => exact .sign (by decide) ih
  | compl _ ih => exact .sign (by decide) ih
  | not _ ih => exact .not ih
  | arith h _ _ _ ih1 ih2 => exact .arith h ih1 ih2
  | shift h _ _ _ ih1 ih2 => exact .shift h ih1 ih2
  | cmp _ _ ih1 ih2 => exact .cmp ih1 ih2
  | andFalse _ h ih => exact .logic (by decide) ih h
  | andTrue _ _ _ ih1 ih2 => exact .logic (by decide) ih1 ih2
  | orTrue _ _ h ih => exact .logic (by decide) ih h
  | orFalse _ _ ih1 ih2 => exact .logic (by decide) ih1 ih2
  | condTrue _ _ _ h ih1 ih2 => exact .cond ih1 ih2 h
  | condFalse _ h _ ih1 ih2 => exact .cond ih1 h ih2

theorem ifUB_ok {α : Type} {x : Except C.UB α} {a : α} : ifUB x = .ok a ↔ x = .ok a := by
  unfold ifUB; split <;> simp_all

theorem ex_bind {α β : Type} {x : Except String α} {f : α → Except String β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

theorem ex_pure {α : Type} {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem ifVal_paren {x : NT} {a : Tree} {v : Int} {s : MaxTy} :
    IfVal dm (.node x [p "(", a, p ")"]) v s ↔ IfVal dm a v s := by
  refine ⟨fun h => ?_, .paren⟩
  generalize hT : Tree.node x [p "(", a, p ")"] = T at h
  cases h with
  | paren h => cases hT; exact h
  | arith _ h1 | shift _ h1 | cmp h1 | andFalse h1 | andTrue h1 | orTrue h1 | orFalse h1 =>
    cases hT; exact absurd h1 val_punct
  | _ => cases hT

theorem ifVal_un {x : NT} {o : IfUn} {a : Tree} {r : Int} {s : MaxTy} :
    IfVal dm (.node x [u o.sym, a]) r s ↔ ∃ v t, IfVal dm a v t ∧ s = unTy o t ∧
      (match o with
        | .plus => r = v
        | .neg => dm.neg t.kind v = .ok r
        | .compl => r = dm.bnot t.kind v
        | .not => r = if v = 0 then 1 else 0) := by
  constructor
  · intro h
    generalize hq : o.sym = q at h
    generalize hT : Tree.node x [u q, a] = T at h
    cases h with
    | plus h => cases hT; cases unSym_inj (o' := .plus) hq; exact ⟨_, _, h, rfl, rfl⟩
    | neg h h1 => cases hT; cases unSym_inj (o' := .neg) hq; exact ⟨_, _, h, rfl, h1⟩
    | compl h => cases hT; cases unSym_inj (o' := .compl) hq; exact ⟨_, _, h, rfl, rfl⟩
    | not h => cases hT; cases unSym_inj (o' := .not) hq; exact ⟨_, _, h, rfl, rfl⟩
    | _ => cases hT
  · rintro ⟨v, t, h, rfl, h1⟩
    cases o with
    | plus => cases h1; exact .plus h
    | neg => exact .neg h h1
    | compl => cases h1; exact .compl h
    | not => cases h1; exact .not h

/-- The value of a binary operation from its operands. -/
def BinVal (dm : DataModel) (a b : Tree) (r : Int) (s t : MaxTy) : IfBin → Prop
  | .arith o => ∃ v w, IfVal dm a v s ∧ IfVal dm b w t ∧
      (if o.isShift then dm.arith o s.kind v w else dm.arith o (MaxTy.common s t).kind
        (dm.convert (MaxTy.common s t).kind v) (dm.convert (MaxTy.common s t).kind w)) = .ok r
  | .cmp o => ∃ v w, IfVal dm a v s ∧ IfVal dm b w t ∧
      r = DataModel.cmp o (dm.convert (MaxTy.common s t).kind v) (dm.convert (MaxTy.common s t).kind w)
  | .land => ∃ v, IfVal dm a v s ∧ if v = 0 then r = 0 else ∃ w, IfVal dm b w t ∧ r = if w = 0 then 0 else 1
  | .lor => ∃ v, IfVal dm a v s ∧ if v ≠ 0 then r = 1 else ∃ w, IfVal dm b w t ∧ r = if w = 0 then 0 else 1
  | .comma => False

theorem ifVal_bin {x : NT} {o : IfBin} {a b : Tree} {r : Int} {q : MaxTy} :
    IfVal dm (.node x [a, p o.sym, b]) r q ↔
      ∃ s t, HasTy dm a s ∧ HasTy dm b t ∧ q = binTy o s t ∧ BinVal dm a b r s t o := by
  constructor
  · intro h
    generalize hy : o.sym = y at h
    generalize hT : Tree.node x [a, p y, b] = T at h
    cases h with
    | paren h => cases hT; exact absurd h val_punct
    | arith ho h1 h2 h3 =>
      cases hT; cases sym_inj (o' := .arith _) hy
      exact ⟨_, _, val_ty h1, val_ty h2, by simp [binTy, ho], _, _, h1, h2, by simpa [ho] using h3⟩
    | shift ho h1 h2 h3 =>
      cases hT; cases sym_inj (o' := .arith _) hy
      exact ⟨_, _, val_ty h1, val_ty h2, by simp [binTy, ho], _, _, h1, h2, by simpa [ho] using h3⟩
    | cmp h1 h2 =>
      cases hT; cases sym_inj (o' := .cmp _) hy
      exact ⟨_, _, val_ty h1, val_ty h2, rfl, _, _, h1, h2, rfl⟩
    | andFalse h1 h2 =>
      cases hT; cases sym_inj (o' := .land) hy
      exact ⟨_, _, val_ty h1, h2, rfl, _, h1, by simp⟩
    | andTrue h1 h h2 =>
      cases hT; cases sym_inj (o' := .land) hy
      exact ⟨_, _, val_ty h1, val_ty h2, rfl, _, h1, by rw [ite_eq_right h]; exact ⟨_, h2, rfl⟩⟩
    | orTrue h1 h h2 =>
      cases hT; cases sym_inj (o' := .lor) hy
      exact ⟨_, _, val_ty h1, h2, rfl, _, h1, by rw [ite_eq_left h]⟩
    | orFalse h1 h2 =>
      cases hT; cases sym_inj (o' := .lor) hy
      exact ⟨_, _, val_ty h1, val_ty h2, rfl, _, h1, by rw [ite_eq_right (by simp)]; exact ⟨_, h2, rfl⟩⟩
    | _ => cases hT
  · rintro ⟨s, t, hs, ht, rfl, h⟩
    cases o with
    | arith o =>
      obtain ⟨v, w, h1, h2, h3⟩ := h
      cases ho : o.isShift with
      | false => simp only [binTy, ho] at h3 ⊢; exact .arith ho h1 h2 h3
      | true => simp only [binTy, ho] at h3 ⊢; exact .shift ho h1 h2 h3
    | cmp o => obtain ⟨v, w, h1, h2, rfl⟩ := h; exact .cmp h1 h2
    | land =>
      obtain ⟨v, h1, h⟩ := h
      split at h
      · rename_i hv; subst hv; subst h; exact .andFalse h1 ht
      · rename_i hv; obtain ⟨w, h2, rfl⟩ := h; exact .andTrue h1 hv h2
    | lor =>
      obtain ⟨v, h1, h⟩ := h
      split at h
      · rename_i hv; subst h; exact .orTrue h1 hv ht
      · rename_i hv; obtain ⟨w, h2, rfl⟩ := h
        simp only [ne_eq, Decidable.not_not] at hv; subst hv; exact .orFalse h1 h2
    | comma => cases h

theorem ifVal_cond {x : NT} {c a b : Tree} {v : Int} {q : MaxTy} :
    IfVal dm (.node x [c, p "?", a, p ":", b]) v q ↔ ∃ w s t, HasTy dm a s ∧ HasTy dm b t ∧
      (∃ k r, IfVal dm c k r ∧ if k ≠ 0 then IfVal dm a w s else IfVal dm b w t) ∧
      q = .common s t ∧ v = dm.convert (MaxTy.common s t).kind w := by
  constructor
  · intro h
    generalize hT : Tree.node x [c, p "?", a, p ":", b] = T at h
    cases h with
    | condTrue h1 h h2 h3 =>
      cases hT
      exact ⟨_, _, _, val_ty h2, h3, ⟨_, _, h1, by rw [ite_eq_left h]; exact h2⟩, rfl, rfl⟩
    | condFalse h1 h2 h3 =>
      cases hT
      exact ⟨_, _, _, h2, val_ty h3, ⟨_, _, h1, by rw [ite_eq_right (by simp)]; exact h3⟩, rfl, rfl⟩
    | _ => simp at hT
  · rintro ⟨w, s, t, h1, h2, ⟨k, r, h3, h4⟩, rfl, rfl⟩
    split at h4
    · rename_i h; exact .condTrue h3 h h4 h2
    · rename_i h; simp only [ne_eq, Decidable.not_not] at h; subst h; exact .condFalse h3 h1 h4

/-- `PExpr.eval` gives the value of the specification, or none if that has none. -/
theorem core_val : ∀ (e : PExpr) {v : Int} {s : MaxTy},
    IfVal dm e.core v s ↔ e.eval dm = .ok v ∧ s = e.ty dm
  | .int n k, v, s => by
    refine val_unit.trans ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨h, rfl⟩; cases h; exact .int
  | .char n k, v, s => by
    refine val_unit.trans ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨h, rfl⟩; cases h; exact .char
  | .paren a, v, s => ifVal_paren.trans ((val_lift _ _).trans (core_val a))
  | .un o a, v, s => by
    have ih := @core_val a
    refine ifVal_un.trans ?_
    simp only [val_lift, ih, PExpr.eval, ex_bind]
    constructor
    · rintro ⟨x, t, ⟨h1, rfl⟩, rfl, h2⟩
      refine ⟨⟨x, h1, ?_⟩, by cases o <;> rfl⟩
      cases o with
      | neg => exact ifUB_ok.2 h2
      | _ => exact ex_pure.2 h2.symm
    · rintro ⟨⟨x, h1, h2⟩, rfl⟩
      refine ⟨x, _, ⟨h1, rfl⟩, by cases o <;> rfl, ?_⟩
      cases o with
      | neg => exact ifUB_ok.1 h2
      | _ => exact (ex_pure.1 h2).symm
  | .bin o a b, v, s => by
    have iha := @core_val a
    have ihb := @core_val b
    refine ifVal_bin.trans ?_
    simp only [ty_lift]
    have key : (∃ s' t, HasTy dm a.core s' ∧ HasTy dm b.core t ∧ s = binTy o s' t ∧
        BinVal dm (liftTree (a.lv - o.lv) o.lv a.core) (liftTree (b.lv - (o.lv + 1)) (o.lv + 1) b.core) v s' t o) ↔
        s = binTy o (a.ty dm) (b.ty dm) ∧ BinVal dm (liftTree (a.lv - o.lv) o.lv a.core)
          (liftTree (b.lv - (o.lv + 1)) (o.lv + 1) b.core) v (a.ty dm) (b.ty dm) o := by
      constructor
      · rintro ⟨s', t, h1, h2, h3, h4⟩
        cases ty_unique h1 (core_ty a); cases ty_unique h2 (core_ty b); exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨_, _, core_ty a, core_ty b, h3, h4⟩
    rw [key]
    have hty : (PExpr.bin o a b).ty dm = binTy o (a.ty dm) (b.ty dm) := by cases o <;> rfl
    rw [hty, and_comm]
    refine and_congr_left fun _ => ?_
    cases o with
    | arith o =>
      simp only [BinVal, val_lift, iha, ihb, PExpr.eval, ex_bind, and_true]
      constructor
      · rintro ⟨x, y, h1, h2, h3⟩
        refine ⟨x, h1, y, h2, ?_⟩
        split at h3 <;> rename_i ho <;> simp only [ho] <;> exact ifUB_ok.2 h3
      · rintro ⟨x, h1, y, h2, h3⟩
        refine ⟨x, y, h1, h2, ?_⟩
        split at h3 <;> rename_i ho <;> simp only [ho] <;> exact ifUB_ok.1 h3
    | cmp o =>
      simp only [BinVal, val_lift, iha, ihb, PExpr.eval, ex_bind, ex_pure, and_true]
      constructor
      · rintro ⟨x, y, h1, h2, h3⟩; exact ⟨x, h1, y, h2, h3.symm⟩
      · rintro ⟨x, h1, y, h2, h3⟩; exact ⟨x, y, h1, h2, h3.symm⟩
    | land =>
      simp only [BinVal, val_lift, iha, ihb, PExpr.eval, ex_bind, and_true]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      split
      · rw [ex_pure]; exact eq_comm
      · simp only [ex_bind, ex_pure]
        exact exists_congr fun y => and_congr_right fun _ => eq_comm
    | lor =>
      simp only [BinVal, val_lift, iha, ihb, PExpr.eval, ex_bind, and_true]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      split
      · rw [ex_pure]; exact eq_comm
      · simp only [ex_bind, ex_pure]
        exact exists_congr fun y => and_congr_right fun _ => eq_comm
    | comma => simp [BinVal, PExpr.eval]
  | .cond c a b, v, s => by
    have ihc := @core_val c
    have iha := @core_val a
    have ihb := @core_val b
    refine ifVal_cond.trans ?_
    simp only [ty_lift, val_lift, ihc, PExpr.eval, ex_bind]
    constructor
    · rintro ⟨w, s', t, h1, h2, ⟨k, r, ⟨h3, rfl⟩, h4⟩, rfl, rfl⟩
      cases ty_unique h1 (core_ty a); cases ty_unique h2 (core_ty b)
      refine ⟨⟨k, h3, ?_⟩, rfl⟩
      by_cases hk : k ≠ 0
      · rw [ite_eq_left hk] at h4 ⊢; exact ex_bind.2 ⟨w, (iha.1 h4).1, rfl⟩
      · rw [ite_eq_right hk] at h4 ⊢; exact ex_bind.2 ⟨w, (ihb.1 h4).1, rfl⟩
    · rintro ⟨⟨k, h3, h4⟩, rfl⟩
      by_cases hk : k ≠ 0
      · rw [ite_eq_left hk] at h4
        obtain ⟨w, h4, h5⟩ := ex_bind.1 h4
        exact ⟨w, _, _, core_ty a, core_ty b, ⟨k, _, ⟨h3, rfl⟩, by rw [ite_eq_left hk]; exact iha.2 ⟨h4, rfl⟩⟩,
          rfl, (ex_pure.1 h5).symm⟩
      · rw [ite_eq_right hk] at h4
        obtain ⟨w, h4, h5⟩ := ex_bind.1 h4
        exact ⟨w, _, _, core_ty a, core_ty b, ⟨k, _, ⟨h3, rfl⟩, by rw [ite_eq_right hk]; exact ihb.2 ⟨h4, rfl⟩⟩,
          rfl, (ex_pure.1 h5).symm⟩

theorem ifVal_iff {e : PExpr} {v : Int} {s : MaxTy} :
    IfVal dm e.tree v s ↔ e.eval dm = .ok v ∧ s = e.ty dm :=
  val_unit.trans ((val_lift _ _).trans (core_val e))

end safecc.Front.PP
