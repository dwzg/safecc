-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Elem

/-!
# Actions that leave the memory as it is

The primitive actions of the interpreter that only read, and what they give: used for
expressions without side effects (`safecc.Safe.Still`) and for the checks of the elaborator
(`safecc.Front.Guard.Sim`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

/-! ## The memory stays as it is -/

/-- The action leaves the memory as it is, if it completes. -/
structure Idle {α : Type} (x : Act α) : Prop where
  run : ∀ m a m', x m = .ok (a, m') → m' = m

/-- The computation leaves the memory as it is, if it completes. -/
structure IdleM {α : Type} (x : M α) : Prop where
  run : ∀ m a m', x m = .ok (a, m') → m' = m

section

variable {α β : Type}

theorem idle_pure (a : α) : Idle (pure a : Act α) := ⟨fun _ _ _ h => by cases h; rfl⟩
theorem idle_throw (f : Fault) : Idle (throw f : Act α) := ⟨fun _ _ _ h => by cases h⟩
theorem idle_stuck (msg : String) : Idle (stuck msg : Act α) := ⟨fun _ _ _ h => by cases h⟩
theorem idle_get : Idle (get : Act Mem) := ⟨fun _ _ _ h => by cases h; rfl⟩

theorem idle_bind {x : Act α} {f : α → Act β} (hx : Idle x) (hf : ∀ a, Idle (f a)) : Idle (x >>= f) :=
  ⟨fun m a m' h => by
    obtain ⟨b, m1, h1, h2⟩ := Act_bind_ok h
    exact ((hf b).run _ _ _ h2).trans (hx.run _ _ _ h1)⟩

theorem idle_liftUB (x : Except UB α) : Idle (liftUB x) := ⟨fun _ _ _ h => (liftUB_inv h).2⟩

theorem idleM_act {x : Act α} (h : Idle x) : IdleM (act x) := ⟨fun _ _ _ e => h.run _ _ _ (act_ok e)⟩
theorem idleM_pure (a : α) : IdleM (pure a : M α) := ⟨fun _ _ _ h => by cases h; rfl⟩
theorem idleM_fuel : IdleM (throw Stop.outOfFuel : M α) := ⟨fun _ _ _ h => by cases h⟩

theorem idleM_bind {x : M α} {f : α → M β} (hx : IdleM x) (hf : ∀ a, IdleM (f a)) : IdleM (x >>= f) :=
  ⟨fun m a m' h => by
    obtain ⟨b, m1, h1, h2⟩ := M_bind_ok h
    exact ((hf b).run _ _ _ h2).trans (hx.run _ _ _ h1)⟩

end

/-- Take an action apart. -/
macro "idle" : tactic => `(tactic| repeat' first
  | exact idle_pure _ | exact idle_throw _ | exact idle_stuck _ | exact idle_get | exact idle_liftUB _
  | assumption | refine idle_bind ?_ fun _ => ?_ | split)

section

variable [PtrInv] {ctx : Ctx Stmt}

omit [PtrInv] in
theorem idle_tagInt (x : Int) (t : ByteTag) : Idle (tagInt x t) := by unfold tagInt; idle
omit [PtrInv] in
theorem idle_asInt (v : Value) : Idle (asInt v) := by
  unfold asInt; split <;> first | exact idle_tagInt _ _ | idle
omit [PtrInv] in
theorem idle_asPromInt (v : Value) : Idle (asPromInt v) := by unfold asPromInt; idle
omit [PtrInv] in
theorem idle_asIntOf (k : IntKind) (v : Value) : Idle (asIntOf k v) := by unfold asIntOf; idle
omit [PtrInv] in
theorem idle_asPtr (v : Value) : Idle (asPtr v) := by unfold asPtr; idle
omit [PtrInv] in
theorem idle_sizeAlignOf (t : CType) : Idle (sizeAlignOf ctx t) := by unfold sizeAlignOf; idle
omit [PtrInv] in
theorem idle_truth (v : Value) : Idle (truth v) := by
  unfold truth
  have := idle_tagInt
  split
  · idle
  · exact idle_bind (this _ _) fun _ => idle_pure _
  · idle
  · idle
  · idle
omit [PtrInv] in
theorem idle_constVal (k : IntKind) (v : Int) : Idle (constVal ctx k v) := by unfold constVal; idle
omit [PtrInv] in
theorem idle_funcVal (f : Ident) : Idle (funcVal ctx f) := by unfold funcVal; idle
omit [PtrInv] in
theorem idle_unopVal (op : UnOp) (k : IntKind) (v : Value) : Idle (unopVal ctx op k v) := by
  unfold unopVal; exact idle_bind (idle_asIntOf _ _) fun _ => by idle
omit [PtrInv] in
theorem idle_lnotVal (v : Value) : Idle (lnotVal v) := by
  unfold lnotVal; exact idle_bind (idle_truth _) fun _ => idle_pure _
omit [PtrInv] in
theorem idle_truthVal (v : Value) : Idle (truthVal v) := by
  unfold truthVal; exact idle_bind (idle_truth _) fun _ => idle_pure _
omit [PtrInv] in
theorem idle_binopVal (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) : Idle (binopVal ctx op k a v) := by
  unfold binopVal
  refine idle_bind ?_ fun _ => by idle
  split
  · exact idle_asPromInt _
  · exact idle_asIntOf _ _
omit [PtrInv] in
theorem idle_cmpVal (op : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) : Idle (cmpVal op k a v) := by
  unfold cmpVal; exact idle_bind (idle_asIntOf _ _) fun _ => idle_pure _
omit [PtrInv] in
theorem idle_ptrCmpVal (op : DataModel.CmpOp) (p : Pointer) (v : Value) : Idle (ptrCmpVal op p v) := by
  unfold ptrCmpVal; exact idle_bind (idle_asPtr _) fun _ => by idle
omit [PtrInv] in
theorem idle_ptrAddVal (t : CType) (p : Pointer) (v : Value) : Idle (ptrAddVal ctx t p v) := by
  unfold ptrAddVal; exact idle_bind (idle_asInt _) fun _ => idle_bind (idle_sizeAlignOf _) fun _ => by idle
omit [PtrInv] in
theorem idle_ptrDiffVal (t : CType) (p : Pointer) (v : Value) : Idle (ptrDiffVal ctx t p v) := by
  unfold ptrDiffVal; exact idle_bind (idle_asPtr _) fun _ => idle_bind (idle_sizeAlignOf _) fun _ => by idle
omit [PtrInv] in
theorem idle_memberPtr (p : Pointer) (k : CompositeKind) (tag f : String) : Idle (memberPtr ctx p k tag f) := by
  unfold memberPtr; idle
omit [PtrInv] in
theorem idle_lookupVar (env : Env) (x : Ident) : Idle (lookupVar ctx env x) := by unfold lookupVar; idle
omit [PtrInv] in
theorem idle_loadVal (t : CType) (p : Pointer) : Idle (loadVal ctx t p) := by
  unfold loadVal; exact idle_bind (idle_sizeAlignOf _) fun _ => by idle

omit [PtrInv] in
/-- A conversion exposes no object unless it takes a pointer to an integer (§6.3.2.3p6). -/
theorem idle_castVal (t : CType) (v : Value) (h : (∀ p, v ≠ .ptr p) ∨ ∀ k, t ≠ .int k) : Idle (castVal ctx t v) := by
  unfold castVal
  split <;> first
    | exact idle_pure _
    | exact idle_throw _
    | exact idle_stuck _
    | exact absurd rfl (h.elim (fun h => h _) fun h _ => h _ rfl)
    | exact idle_bind (idle_truth _) fun _ => idle_pure _
    | exact idle_bind idle_get fun _ => idle_pure _
    | exact idle_bind (idle_tagInt _ _) fun _ => idle_bind idle_get fun _ => idle_pure _
    | (split <;> first
        | exact idle_pure _
        | exact idle_bind (idle_tagInt _ _) fun _ => idle_pure _
        | (split <;> first | exact idle_pure _ | exact idle_throw _))

/-- The action gives no pointer. -/
structure NoPtr (x : Act Value) : Prop where
  run : ∀ m v m', x m = .ok (v, m') → ∀ p, v ≠ .ptr p

omit [PtrInv] in
theorem noPtr_int (k : IntKind) (x : Int) : NoPtr (pure (.int k x)) := ⟨fun _ _ _ h => by cases h; simp⟩
omit [PtrInv] in
theorem noPtr_byte (k : IntKind) (x : Int) (t : ByteTag) : NoPtr (pure (.byte k x t)) := ⟨fun _ _ _ h => by cases h; simp⟩
omit [PtrInv] in
theorem noPtr_throw (f : Fault) : NoPtr (throw f) := ⟨fun _ _ _ h => by cases h⟩
omit [PtrInv] in
theorem noPtr_stuck (msg : String) : NoPtr (stuck msg) := ⟨fun _ _ _ h => by cases h⟩
omit [PtrInv] in
theorem noPtr_bind {α : Type} {x : Act α} {f : α → Act Value} (hf : ∀ a, NoPtr (f a)) : NoPtr (x >>= f) :=
  ⟨fun m a m' h => by
    obtain ⟨b, m1, h1, h2⟩ := Act_bind_ok h
    exact (hf b).run _ _ _ h2⟩

macro "noptr" : tactic => `(tactic| repeat' first
  | exact noPtr_int _ _ | exact noPtr_byte _ _ _ | exact noPtr_throw _ | exact noPtr_stuck _
  | refine noPtr_bind fun _ => ?_ | split)

omit [PtrInv] in
theorem noPtr_castVal (k : IntKind) (v : Value) : NoPtr (castVal ctx (.int k) v) := by
  unfold castVal
  split <;> rename_i h <;> first
    | (cases h; done)
    | noptr

end

end safecc.Safe
