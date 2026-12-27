-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Guard.Program
import safecc.Front.Wide.MachThm

/-!
# The program with checks, and the functions in front

On RV32 the core program has functions in front that nobody calls, at the
addresses of those that the lowering of 64-bit integers adds
(`Wide.withAdded`). A program with checks and the program without them
(`relProgram`) stay related when the same such functions are put before
both. Which ones depends on the program with checks, which is compiled.
-/

namespace safecc.Front.Guard

open safecc.C

/-- A function that does nothing is itself with checks put in. -/
theorem relF_skip {loose : Bool} {dm : DataModel} {T : TypeEnv} {main : Ident} {Γ : Scope} {f : FunDef}
    (hb : f.body = .skip) (hn : f.name ≠ main) : relF loose dm T main Γ f f = true := by
  unfold relF
  rw [hb]
  simp [hn, relS]

theorem zip_front {α β : Type} (as : List α) (f : α → β) (bs : List α) (cs : List β) :
    (as ++ bs).zip (as.map f ++ cs) = as.map (fun a => (a, f a)) ++ bs.zip cs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Checks put in, with functions in front. -/
theorem relChecks_withFuns {loose : Bool} {dm : DataModel} {p q : Program} {ds : List FunDef}
    (hd : ∀ d ∈ ds, d.body = .skip ∧ d.name ≠ q.main) (h : relChecks loose dm p q = true) :
    relChecks loose dm (Fp.withFuns ds p) (Fp.withFuns ds q) = true := by
  unfold relChecks at h ⊢
  have e : (Fp.withFuns ds p).funs.zip (Fp.withFuns ds q).funs = ds.map (fun a => (a, a)) ++ p.funs.zip q.funs := by
    have := zip_front ds id p.funs q.funs
    simpa [Fp.withFuns] using this
  have hl : layouts dm (Fp.withFuns ds q) = layouts dm q := rfl
  have hg : globalScope (Fp.withFuns ds q) = globalScope q := rfl
  rw [e, hl, hg]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨h1, h2, by simp [Fp.withFuns, h3]⟩, h4⟩, ?_⟩
  cases hT : layouts dm q with
  | none => rw [hT] at h5; cases h5
  | some T =>
    rw [hT] at h5
    simp only [Bool.and_eq_true, List.all_append] at h5 ⊢
    refine ⟨h5.1, ?_, h5.2⟩
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g1, g2⟩ := hd d hdm
    exact relF_skip g1 g2

/-- **The two programs stay related with functions in front** that do nothing. -/
theorem relProgram_withFuns {loose : Bool} {dm : DataModel} {p q : Program} {ds : List FunDef}
    (hd : ∀ d ∈ ds, d.body = .skip ∧ d.name ≠ q.main) (h : relProgram loose dm p q = true) :
    relProgram loose dm (Fp.withFuns ds p) (Fp.withFuns ds q) = true := by
  unfold relProgram at h ⊢
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rw [relChecks_withFuns hd h]; rfl
  · have hl : layouts dm (Fp.withFuns ds q) = layouts dm q := rfl
    rw [hl]
    cases hT : layouts dm q with
    | none => rw [hT] at h; cases h
    | some T =>
      rw [hT] at h
      have hz : zeroedIn (Fp.withFuns ds p) (Fp.withFuns ds q) = zeroedIn p q := by
        unfold zeroedIn
        have e := zip_front ds id p.funs q.funs
        have e : (Fp.withFuns ds p).funs.zip (Fp.withFuns ds q).funs = ds.map (fun a => (a, a)) ++ p.funs.zip q.funs := by
          simpa [Fp.withFuns] using e
        rw [e, List.flatMap_append]
        have : (ds.map (fun a => (a, a))).flatMap (fun r : FunDef × FunDef =>
            (zeroed r.1.body r.2.body).map fun x => (r.2.name, x)) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro x hx
          obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hx
          simp [(hd d hdm).1, zeroed]
        rw [this, List.nil_append]
      have hput : ∀ xs, Zero.putProg dm T xs (Fp.withFuns ds q) = Fp.withFuns ds (Zero.putProg dm T xs q) := fun xs => by
        unfold Zero.putProg Fp.withFuns
        simp only [List.map_append]
        congr 2
        refine (List.map_congr_left fun d hdm => ?_).trans (List.map_id ds)
        have hb : ∀ ys, Zero.put dm T ys d.body = d.body := fun ys => by rw [(hd d hdm).1]; rfl
        unfold Zero.putFun
        rw [hb]; rfl
      simp only at h ⊢
      rw [hz, hput, relChecks_withFuns (q := Zero.putProg dm T (zeroedIn p q) q) hd h, Bool.or_true]

/-- Related programs have the same names of functions and of objects of static storage duration. -/
theorem relProgram_names {loose : Bool} {dm : DataModel} {p q : Program} (h : relProgram loose dm p q = true) :
    p.funs.map (·.name) = q.funs.map (·.name) ∧ p.globals = q.globals ∧ p.main = q.main := by
  rcases relProgram_cases h with h | ⟨T, xs, -, h⟩ <;> obtain ⟨-, h2, h3, h4, T', -, -, h5⟩ := relChecks_ok h
  · exact ⟨names_rel h4 h5, h2, h3⟩
  · refine ⟨(names_rel h4 h5).trans ?_, h2, h3⟩
    simp [Zero.putProg, Zero.putFun, Function.comp_def]

/-- The functions in front of a program that the lowering changes (`Wide.addedFuns`) are such functions, if none has the
name of `main`. -/
theorem dummies_skip {fs : List FunDef} {main : Ident} (h : main ∉ fs.map (·.name)) :
    ∀ d ∈ fs.map Wide.dummy, d.body = .skip ∧ d.name ≠ main := by
  intro d hd
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hd
  exact ⟨rfl, fun e => h ((show g.name = main from e) ▸ List.mem_map_of_mem hg)⟩

end safecc.Front.Guard
