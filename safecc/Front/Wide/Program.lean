-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide
import safecc.Front.Wide.Start
import safecc.C.InterpMono

/-!
# The program that the driver hands to the compiler

What `forTarget` gives does what the program does (`forTarget_run`): on a
target with registers of 64 bits, and for a program without wider
integers, it is the program itself; otherwise it is the lowered program
(`runMain_low`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-- Whether the program is changed for the target `t`. -/
def changes (t : Target) (p : Program) : Bool := decide (t.xlen < 64) && !narrowProg t.dataModel p

/-- The functions that are put in front of the program for the target `t`. -/
def addedFuns (t : Target) (p : Program) : List FunDef :=
  if changes t p then inFront t.dataModel p else []

/-- The program with a function in front for each one that is added. -/
def withAdded (t : Target) (p : Program) : Program := Fp.withFuns ((addedFuns t p).map dummy) p

theorem target_narrow : ∀ t ∈ Target.all, t.xlen < 64 → t.dataModel = .ilp32 ∧ t.xlen = 32 := by
  decide +kernel

/-- What `lower` checks. -/
theorem lower_ok {t : Target} {p p' : Program} (hn : narrowProg t.dataModel p = false) (h : lower t p = .ok p') :
    p' = lowered t.dataModel p ∧ (∀ d ∈ p.composites, d.tag ≠ tag) ∧
      ((lowered t.dataModel p).funs.map (·.name)).Nodup ∧
      ∀ g ∈ p.globals, g.name ∉ (inFront t.dataModel p).map (·.name) := by
  unfold lower at h
  simp only [hn, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true, decide_eq_false_iff_not,
    Classical.not_not, List.any_eq_false] at h1 h2
  refine ⟨rfl, fun d hd e => ?_, h2.1, fun g hg hm => ?_⟩
  · have := h1.2 d hd
    rw [e] at this
    exact absurd this (by decide +kernel)
  · have := h2.2 g hg
    rw [List.contains_iff_mem.2 hm] at this; cases this

theorem forTarget_cases {t : Target} (ht : t ∈ Target.all) {p p' : Program} (h : forTarget t p = .ok p') :
    (changes t p = false ∧ p' = p) ∨
    (changes t p = true ∧ t.dataModel = .ilp32 ∧ t.xlen = 32 ∧ p' = lowered .ilp32 p ∧
      (∀ d ∈ p.composites, d.tag ≠ tag) ∧ ((lowered .ilp32 p).funs.map (·.name)).Nodup ∧
      ∀ g ∈ p.globals, g.name ∉ (inFront .ilp32 p).map (·.name)) := by
  by_cases hx : t.xlen < 64
  · cases hn : narrowProg t.dataModel p with
    | true => exact .inl ⟨by simp [changes, hn], forTarget_eq (fun _ => hn) h⟩
    | false =>
      obtain ⟨hd, hx'⟩ := target_narrow t ht hx
      unfold forTarget at h
      rw [ite_eq_left hx] at h
      have := lower_ok hn h
      rw [hd] at this
      exact .inr ⟨by simp [changes, hn, hx], hd, hx', this⟩
  · exact .inl ⟨by simp [changes, hx], forTarget_eq (fun h => absurd h hx) h⟩

/-- **The compiler's program does what the program does.** The program
`p` with functions in front that it does not call (`withAdded`; none if
the program is not changed) starts as `p'`, and when its `main` returns an
integer, `main` of `p'` returns it too, with the same events, unless a
run of `p'` stops at a limit (`Lim`). -/
theorem forTarget_run {t : Target} (ht : t ∈ Target.all) {p p' : Program} (h : forTarget t p = .ok p')
    (hw : changes t p = true → okProg t.dataModel p = true) {pf : Platform} {top : Nat} (hp : pf.place = .stack top)
    {ctx : Ctx Stmt} {m : Mem} {q : Pointer} (hs : startProgram t p' pf = .ok (ctx, m, q)) :
    ∃ ctx0, startProgram t (withAdded t p) pf = .ok (ctx0, m, q) ∧ ctx0.globals = ctx.globals ∧
      ∀ {n : Nat} {x : Int} {m1 : Mem}, runMain t (withAdded t p) pf n = .ok (.int .int x, m1) →
        (changes t p = true → ∀ k e, runMain t p' pf k = .error e → ¬ Lim e) →
        ∃ k m2, runMain t p' pf k = .ok (.int .int x, m2) ∧ m2.events = m1.events := by
  rcases forTarget_cases ht h with ⟨hc, rfl⟩ | ⟨hc, hd, hx, rfl, h1, h2, -⟩
  · have e : withAdded t p' = p' := by simp [withAdded, addedFuns, hc, Fp.withFuns]
    rw [e]
    exact ⟨ctx, hs, rfl, fun h _ => ⟨_, _, h, rfl⟩⟩
  · have e : withAdded t p = withDummies p := by simp [withAdded, addedFuns, hc, hd, withDummies]
    have hok := hw hc
    rw [hd] at hok
    rw [e]
    obtain ⟨_, ctx0, h3, h4, -⟩ := start_rel hd hx hp hok h1 h2 hs
    refine ⟨ctx0, h3, h4.globals.symm, fun hr hl => ?_⟩
    obtain ⟨N, ⟨e, he, h5⟩ | ⟨m2, h5, h6⟩⟩ := runMain_low hd hx hp hok h1 h2 hr hs
    · exact absurd he (hl hc N e (h5 N (Nat.le_refl N)))
    · exact ⟨N, m2, h5 N (Nat.le_refl N), h6⟩

/-- A program whose `main` returns with some fuel stops at a limit with
none: that is what `forTarget_run` and the end-to-end theorems ask. -/
theorem no_limit {t : Target} {p : Program} {pf : Platform} {n : Nat} {r : Value × Mem}
    (h : runMain t p pf n = .ok r) (k : Nat) (e : Stop) (he : runMain t p pf k = .error e) : ¬ Lim e := by
  unfold runMain at h he
  cases hs : startProgram t p pf with
  | error _ => rw [hs] at h; cases h
  | ok s =>
    obtain ⟨ctx, m, q⟩ := s
    rw [hs] at h he
    have h : callFun ctx n mainType (.ptr q) [] m = .ok r := h
    have he : callFun ctx k mainType (.ptr q) [] m = .error e := he
    rcases Nat.le_total k n with hk | hk
    · by_cases hf : e = .outOfFuel
      · subst hf; exact id
      · have := callFun_mono (ctx := ctx) mainType (.ptr q) [] hk m (by rw [he]; simpa using hf)
        rw [h, he] at this; cases this
    · have := callFun_mono (ctx := ctx) mainType (.ptr q) [] hk m (by rw [h]; simp)
      rw [h, he] at this; cases this

end safecc.Front.Wide
