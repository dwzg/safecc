-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.FpCall
import safecc.Front.Sem.Eval
import safecc.C.InterpMono
import safecc.C.PlaceKept

/-!
# The storage of the operations on floating types, computed

The storage that a program uses for an operation on floating types
(`callStore`) is what the call of the implementation's function leaves
behind, a definition by choice. Here it is computed (`fpStore`): the call
runs in the interpreter of the core semantics, and what it leaves behind is
read off the memory. What this gives is `callStore`'s (`fpStore_ok`); it
gives nothing where the call does not return within the fuel.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front

deriving instance DecidableEq for Allocation

/-- Whether two values of the core semantics are the same integer or the
same bytes: the values of the functions for floating-point arithmetic. -/
def sameVal : Value → Value → Bool
  | .int k v, .int k' v' => k == k' && v == v'
  | .agg bs, .agg bs' => bs == bs'
  | _, _ => false

theorem sameVal_eq {v w : Value} (h : sameVal v w = true) : v = w := by
  unfold sameVal at h
  split at h <;> simp_all

/-- The storage of an operation in the program `ctx` (`callStore`),
computed: the call of the function runs with the fuel `fuel` in the memory;
if it returns the value of the operation, and left the memory as it was but
for objects that it added, all of them dead, those are the storage. -/
def fpStore (fuel : Nat) (ctx : Ctx Stmt) : FpStore := fun o m =>
  match o.callOf ctx.dm, o.val ctx.dm with
  | none, _ => some []
  | some _, none => none
  | some (name, t, ts, args), some v =>
    match ctx.funPtrs.lookup (Elab.Fp.pre ++ name) with
    | none => none
    | some p =>
      match callFun ctx fuel (.function t ts false) (.ptr p) (List.zipWith fArg ts args) m with
      | .error _ => none
      | .ok (w, m') =>
        let as := m'.allocs.drop m.allocs.length
        if sameVal w (v.ret t) = true ∧ m'.allocs.take m.allocs.length = m.allocs ∧ m'.limit = m.limit ∧
            m'.events = m.events ∧ m'.frames = m.frames ∧ m'.floor = m.floor ∧
            as.all (fun a => !a.live && a.kind == .object &&
              decide ((a.size : Int) ≤ ctx.dm.maxValue (Front.ptrKind ctx.dm)) &&
              decide (a.base + a.size ≤ m.limit) && a.bytes.length == a.size) then some as
        else none

/-- **The storage computed is the program's** (`callStore`): where the call
returns within the fuel, what it leaves behind is what `callStore` says. -/
theorem fpStore_ok (fuel : Nat) (ctx : Ctx Stmt) : StoreOk ctx (fpStore fuel ctx) := by
  intro o m as h
  unfold fpStore at h
  unfold callStore
  split at h
  · rename_i hc; rw [hc]; exact h
  · cases h
  · rename_i name t ts args v hc hv
    rw [hc, hv]
    dsimp only
    split at h
    · cases h
    rename_i p hp
    split at h
    · cases h
    rename_i w m' hr
    dsimp only at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hq
      have hpl := callFun_place hr
      have e : m' = { m with allocs := m.allocs ++ m'.allocs.drop m.allocs.length } := by
        have h2' : m.allocs ++ m'.allocs.drop m.allocs.length = m'.allocs := by
          conv => lhs; rw [← h2]
          rw [h2]; exact (congrArg (· ++ _) h2).symm.trans (List.take_append_drop ..)
        rw [h2']
        cases m; cases m'
        simp_all
      have hL : LeavesDead ctx name t ts args (v.ret t) m (m'.allocs.drop m.allocs.length) := by
        refine ⟨p, fuel, hp, fun f hf => ?_, fun a ha => ?_⟩
        · rw [← e, ← sameVal_eq h1]
          rw [callFun_mono _ _ _ hf m (by rw [hr]; simp)]; exact hr
        · have := List.all_eq_true.1 h7 a ha
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at this
          obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := this
          exact ⟨g1, g2, g3, g4, g5⟩
      have he : ∃ as, LeavesDead ctx name t ts args (v.ret t) m as := ⟨_, hL⟩
      rw [dite_eq_left he, he.choose_spec.unique hL]
    · cases h

end safecc.Front.Sem
