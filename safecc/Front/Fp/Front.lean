-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Map
import safecc.Front.Elab.Link

/-!
# What `elabProgram` gives

The core program of `elabUnits` with the functions for floating-point
arithmetic that it uses in front (`needed`), and then the floating types
replaced by those of their encodings (`elabProgram_eq`). The functions
have no floating type themselves, so the order of the two does not
matter.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp safecc.Front.Elab.Fp

/-- The program with the functions `hs` before its own. -/
def withFuns (hs : List FunDef) (p : Program) : Program := { p with funs := hs ++ p.funs }

theorem map_fix {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, h => by cases h
  | a :: l, h, x, hx => by
    rw [List.map_cons] at h
    injection h with h1 h2
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact map_fix h2 x hx

/-- The functions for floating-point arithmetic have no floating type:
they work on the encodings. -/
theorem coreFun_funs : ∀ f ∈ Core.funs, coreFun f = f := map_fix rfl

theorem funs_noLd : ∀ f ∈ Core.funs, (stmtOk false f.body && f.params.all fun d => tyOk false d.2) = true := by
  have h : (Core.funs.all fun f => stmtOk false f.body && f.params.all fun d => tyOk false d.2) = true := by
    decide +kernel
  exact fun f hf => List.all_eq_true.1 h f hf

/-- A program that uses none of the functions has none in front. -/
theorem needed_nil : needed [] = [] := by decide +kernel

theorem needed_sub {used : List String} : ∀ f ∈ needed used, f ∈ Core.funs := fun f hf => needs_sub _ _ f hf

/-- Replacing the floating types leaves functions in front that have none
as they are. -/
theorem coreProgram_withFuns {hs : List FunDef} (h : ∀ f ∈ hs, coreFun f = f) (p : Program) :
    coreProgram (withFuns hs p) = withFuns hs (coreProgram p) := by
  have h : hs.map coreFun = hs := by
    conv => rhs; rw [← List.map_id hs]
    exact List.map_congr_left h
  have e : (hs ++ p.funs).map coreFun = hs ++ p.funs.map coreFun := by
    rw [List.map_append, h]
  show ({ coreProgram p with funs := (hs ++ p.funs).map coreFun } : Program) = _
  rw [e]; rfl

theorem ProgOk.withFuns {ld : Bool} {p : Program} (h : ProgOk ld p) {hs : List FunDef}
    (hh : ∀ f ∈ hs, (stmtOk false f.body && f.params.all fun d => tyOk false d.2) = true) :
    ProgOk ld (withFuns hs p) := by
  cases ld with
  | true => exact ⟨typesOk_true _, h.2⟩
  | false =>
    refine ⟨?_, h.2⟩
    have h1 := h.1
    simp only [typesOk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    show (hs ++ p.funs).all _ = true
    rw [List.all_append, h1.2, Bool.and_true, List.all_eq_true]
    exact hh

/-- A program that `elabUnits` gives has the structure that holds a `long
double` where it needs it. -/
theorem elabUnits_ldOk {dm : DataModel} {tus : List (String × Ast.TransUnit)} {guard : Bool}
    {p0 : Program} {used : List String} (h0 : Elab.elabUnits dm tus guard = .ok (p0, used)) :
    ldOk p0 used = true := by
  unfold Elab.elabUnits at h0
  simp only [bind, Except.bind] at h0
  split at h0
  · cases h0
  split at h0
  · cases h0
  cases h0
  exact withLd_ok _ _

/-- **What `elabProgram` gives** is the core program with the functions it
uses in front, and the floating types replaced. -/
theorem elabProgram_eq {t : Target} {tus : List (String × Ast.TransUnit)} {guard : Bool}
    {prog p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard = .ok prog)
    (h0 : Elab.elabUnits t.dataModel tus guard = .ok (p0, used)) :
    prog = coreProgram (withFuns (needed used) p0) ∧ ∃ ld, ProgOk ld (withFuns (needed used) p0) := by
  unfold Elab.elabProgram at h
  simp only [h0, bind, Except.bind] at h
  obtain ⟨ld, hp⟩ := ldOk_progOk (elabUnits_ldOk h0)
  refine ⟨?_, ld, hp.withFuns fun f hf => funs_noLd f (needed_sub f hf)⟩
  rw [coreProgram_withFuns fun f hf => coreFun_funs f (needed_sub f hf)]
  split at h
  · rename_i hu
    obtain rfl : used = [] := by simpa using hu
    cases h
    rw [needed_nil]; rfl
  · split at h
    · cases h
    · cases h; rfl

theorem needs_sublist (used : List Ident) : ∀ fs, ((needs used fs).2).Sublist fs
  | [] => .slnil
  | f :: fs => by
    rw [needs_cons]
    split
    · exact (needs_sublist used fs).cons_cons f
    · exact (needs_sublist used fs).cons f

/-- The names of the functions in front are distinct, and reserved for the
implementation (§7.1.3p1). -/
theorem needed_names (used : List String) : ((needed used).map (·.name)).Nodup ∧
    ∀ y ∈ (needed used).map (·.name), y.startsWith Elab.Fp.pre = true := by
  refine ⟨((needs_sublist _ _).map _).nodup funs_nodup, fun y hy => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
  have h : (Core.funs.all fun f => f.name.startsWith Elab.Fp.pre) = true := by decide +kernel
  exact List.all_eq_true.1 h f (needed_sub f hf)

end safecc.Front.Fp
