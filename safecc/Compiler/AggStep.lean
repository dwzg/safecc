-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AggRel

/-!
# Pass 8, struct values: operations and states

An operation other than a move, a call and a store of a struct value reads
its operands as words, as addresses or not at all: where the source does
not get stuck, the target reads the same values (`eval_regs`). The states
of the source and the target are related by `SS`, with the suspended
activations related by `SK`.
-/

namespace safecc.Compiler.AggProof

open safecc.C (Ident CType Ctx Slot Placement)
open Sel (Op)
open Agg (Kind KMap)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

/-! ## Operations -/

/-- The operands an operation uses as addresses. -/
def addrs : Op → List Nat
  | .load _ _ a _ | .store _ a _ _ | .vload _ _ a | .vstore _ a _ => [a]
  | _ => []

theorem isAgg_of_isWord {v : Raw.Val} (h : v.isWord = true) : isAgg v = false := by
  cases v <;> first | rfl | cases h

section Eval

variable {B : Type} (ctx : Ctx B)

theorem storeVal_word {t : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem} {u : Unit}
    (h : Raw.storeVal ctx t a v M = .ok (u, M1)) (ht : Agg.isComposite t = false) :
    isAgg v = false := by
  unfold Raw.storeVal at h
  obtain ⟨p, M2, -, h2⟩ := rbind_ok h
  rcases p with ⟨s, al⟩
  dsimp only at h2
  cases t <;> cases v <;> first
    | rfl
    | (obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3)
    | cases ht

theorem volatileStore_word {k : safecc.C.IntKind} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    {u : Unit} (h : Raw.volatileStore ctx k a v M = .ok (u, M1)) : isAgg v = false := by
  unfold Raw.volatileStore at h
  obtain ⟨p, M2, -, h2⟩ := rbind_ok h
  rcases p with ⟨s, al⟩
  dsimp only at h2
  cases v with
  | int n => rfl
  | agg bs => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
  | undef => rfl

/-- An operation other than a move, a call and a store of a struct value
does the same where the target agrees on the operands the source reads as
words and on its addresses. -/
theorem eval_regs (env : Raw.Env) {o : Op} {r rT : Raw.Regs} {M M1 : Raw.Mem}
    {v : Option Raw.Val} (h : Raw.Op.eval ctx env r o M = .ok (v, M1))
    (hmv : ∀ d s, o ≠ .mv d s)
    (hst : ∀ t a off b, o = .store t a off b → Agg.isComposite t = false)
    (hr : ∀ l ∈ Allocate.Op.uses o, isAgg (r l) = false → rT l = r l)
    (ha : ∀ l ∈ addrs o, rT l = r l) :
    Raw.Op.eval ctx env rT o M = .ok (v, M1) := by
  cases o with
  | li => exact h
  | mv d s => exact absurd rfl (hmv d s)
  | alu op d a b =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : ((r a).isWord && (r b).isWord) = true
    · simp only [Bool.and_eq_true] at hc
      have ea := hr a (by simp [Allocate.Op.uses]) (isAgg_of_isWord hc.1)
      have eb := hr b (by simp [Allocate.Op.uses]) (isAgg_of_isWord hc.2)
      rw [ea, eb]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | alui op d a imm =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · rw [hr a (by simp [Allocate.Op.uses]) (isAgg_of_isWord hc)]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | ext d a sg w =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · rw [hr a (by simp [Allocate.Op.uses]) (isAgg_of_isWord hc)]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | la => exact h
  | lfun => exact h
  | toInt d a =>
    simp only [Raw.Op.eval] at h ⊢
    cases e : r a with
    | int n =>
      rw [hr a (by simp [Allocate.Op.uses]) (by rw [e]; rfl), e]
      rw [e] at h
      exact h
    | agg bs => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | toPtr d a =>
    simp only [Raw.Op.eval] at h ⊢
    cases e : r a with
    | int n =>
      rw [hr a (by simp [Allocate.Op.uses]) (by rw [e]; rfl), e]
      rw [e] at h
      exact h
    | agg bs => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | load d t a off =>
    simp only [Raw.Op.eval] at h ⊢
    rw [ha a (by simp [addrs])]
    exact h
  | store t a off b =>
    simp only [Raw.Op.eval] at h ⊢
    rw [ha a (by simp [addrs])]
    by_cases hw : (r a).isWord = true
    · simp only [hw, ↓reduceIte] at h ⊢
      obtain ⟨u, M2, h1, -⟩ := rbind_ok h
      have eb := hr b (by simp [Allocate.Op.uses])
        (storeVal_word ctx h1 (hst t a off b rfl))
      rw [eb]
      exact h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | vload d k a =>
    simp only [Raw.Op.eval] at h ⊢
    rw [ha a (by simp [addrs])]
    exact h
  | vstore k a b =>
    simp only [Raw.Op.eval] at h ⊢
    rw [ha a (by simp [addrs])]
    by_cases hw : (r a).isWord = true
    · simp only [hw, ↓reduceIte] at h ⊢
      obtain ⟨u, M2, h1, -⟩ := rbind_ok h
      rw [hr b (by simp [Allocate.Op.uses]) (volatileStore_word ctx h1)]
      exact h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | call => cases h

/-- The value of a load of a type other than a struct is no struct value. -/
theorem loadVal_word {t : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    (h : Raw.loadVal ctx t a M = .ok (v, M1)) (ht : Agg.isComposite t = false) :
    isAgg v = false := by
  unfold Raw.loadVal at h
  obtain ⟨p, M2, -, h2⟩ := rbind_ok h
  obtain ⟨u, M3, -, h3⟩ := rbind_ok h2
  obtain ⟨m, M4, -, h4⟩ := rbind_ok h3
  cases t <;> (try dsimp only at h4) <;> first | (cases h4; rfl) | (cases h4; done) | (cases ht; done)

/-- The value an operation other than a move, a call and a load of a struct
writes is no struct value. -/
theorem eval_word (env : Raw.Env) {o : Op} {r : Raw.Regs} {M M1 : Raw.Mem} {v : Raw.Val}
    (h : Raw.Op.eval ctx env r o M = .ok (some v, M1)) (hmv : ∀ d s, o ≠ .mv d s)
    (hld : ∀ d t a off, o = .load d t a off → Agg.isComposite t = false) :
    isAgg v = false := by
  cases o with
  | mv d s => exact absurd rfl (hmv d s)
  | load d t a off =>
    simp only [Raw.Op.eval] at h
    split at h
    case isFalse => cases h
    obtain ⟨w, M2, h1, h2⟩ := rbind_ok h
    cases h2
    exact loadVal_word ctx h1 (hld d t a off rfl)
  | alu =>
    simp only [Raw.Op.eval] at h
    split at h <;> cases h; rfl
  | alui =>
    simp only [Raw.Op.eval] at h
    split at h <;> cases h; rfl
  | ext =>
    simp only [Raw.Op.eval] at h
    split at h <;> cases h; rfl
  | li => cases h; rfl
  | la =>
    simp only [Raw.Op.eval] at h
    obtain ⟨w, M2, -, h2⟩ := rbind_ok h
    cases h2; rfl
  | lfun =>
    simp only [Raw.Op.eval] at h
    obtain ⟨w, M2, -, h2⟩ := rbind_ok h
    cases h2; rfl
  | toInt d a =>
    simp only [Raw.Op.eval] at h
    generalize r a = w at h
    cases w <;> cases h <;> rfl
  | toPtr d a =>
    simp only [Raw.Op.eval] at h
    generalize r a = w at h
    cases w <;> cases h <;> rfl
  | store =>
    simp only [Raw.Op.eval] at h
    split at h
    case isFalse => cases h
    obtain ⟨w, M2, -, h2⟩ := rbind_ok h
    cases h2
  | vload =>
    simp only [Raw.Op.eval] at h
    split at h
    case isFalse => cases h
    obtain ⟨w, M2, h1, h2⟩ := rbind_ok h
    cases h2
    unfold Raw.volatileLoad at h1
    obtain ⟨p, M3, -, h3⟩ := rbind_ok h1
    dsimp only at h3
    split at h3
    · obtain ⟨_, _, -, h4⟩ := rbind_ok h3
      obtain ⟨_, _, -, h5⟩ := rbind_ok h4
      obtain ⟨_, _, -, h6⟩ := rbind_ok h5
      cases h6; rfl
    · obtain ⟨_, _, -, h4⟩ := rbind_ok h3
      obtain ⟨_, _, -, h5⟩ := rbind_ok h4
      obtain ⟨_, _, -, h6⟩ := rbind_ok h5
      obtain ⟨_, _, -, h7⟩ := rbind_ok h6
      cases h7; rfl
  | vstore =>
    simp only [Raw.Op.eval] at h
    split at h
    case isFalse => cases h
    obtain ⟨w, M2, -, h2⟩ := rbind_ok h
    cases h2
  | call => cases h

end Eval

end safecc.Compiler.AggProof
