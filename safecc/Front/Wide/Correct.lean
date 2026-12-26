-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.CodeOk
import safecc.Front.Fp.Link

/-!
# The functions on 64-bit integers in a program

A program has the functions that it needs, not all of them. `needs_calls`:
if it has those that `Fp.needs` finds for the names it uses, each of these
does what its specification says when it is called.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp
open Fp (callees calleesL calleesS needs ordered)

/-! ## Only the functions that are called matter -/

section
variable {F G : Fns}

mutual
theorem ev_congr (σ : Store) : ∀ e : Expr, (∀ g ∈ callees e, F g = G g) →
    ev F σ e = ev G σ e ∧ (ok F σ e ↔ ok G σ e)
  | .intConst k _, _ => ⟨by cases k <;> simp only [ev], by simp only [ok]⟩
  | .load .., _ => ⟨by simp only [ev], by simp only [ok]⟩
  | .unop _ _ a, h | .cast _ _ a, h | .lnot a, h => by
    obtain ⟨h1, h2⟩ := ev_congr σ a (by simpa only [callees] using h)
    exact ⟨by simp only [ev, h1], by simp only [ok, h1, h2]⟩
  | .binop _ _ a b, h | .cmp _ _ a b, h | .logAnd a b, h | .logOr a b, h => by
    simp only [callees, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ev_congr σ a fun g hg => h g (.inl hg)
    obtain ⟨h3, h4⟩ := ev_congr σ b fun g hg => h g (.inr hg)
    exact ⟨by simp only [ev, h1, h3], by simp only [ok, h1, h2, h3, h4]⟩
  | .cond c a b, h => by
    simp only [callees, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ev_congr σ a fun g hg => h g (.inl (.inr hg))
    obtain ⟨h3, h4⟩ := ev_congr σ b fun g hg => h g (.inr hg)
    obtain ⟨h5, h6⟩ := ev_congr σ c fun g hg => h g (.inl (.inl hg))
    exact ⟨by simp only [ev, h1, h3, h5], by simp only [ok, h2, h4, h5, h6]⟩
  | .call t f args, h => by
    cases f with
    | funcAddr g =>
      simp only [callees, List.mem_append, List.mem_singleton] at h
      obtain ⟨h1, h2⟩ := evs_congr σ args fun x hx => h x (.inr hx)
      exact ⟨by simp only [ev, h g (.inl rfl), h1], by simp only [ok, h g (.inl rfl), h1, h2]⟩
    | _ => exact ⟨by simp only [ev], by simp only [ok]⟩
  | .nullPtr _, _ | .var _, _ | .deref _, _ | .member .., _ | .decay _, _ | .funcAddr _, _ | .addrOf _, _
  | .ptrCmp .., _ | .ptrAdd .., _ | .ptrDiff .., _ | .assign .., _ | .assignOp .., _ | .ptrAssignAdd .., _
  | .vload .., _ | .vstore .., _ | .comma .., _ => ⟨by simp only [ev], by simp only [ok]⟩
theorem evs_congr (σ : Store) : ∀ es : List Expr, (∀ g ∈ calleesL es, F g = G g) →
    evs F σ es = evs G σ es ∧ (oks F σ es ↔ oks G σ es)
  | [], _ => ⟨by simp only [evs], by simp only [oks]⟩
  | e :: es, h => by
    simp only [calleesL, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ev_congr σ e fun g hg => h g (.inl hg)
    obtain ⟨h3, h4⟩ := evs_congr σ es fun g hg => h g (.inr hg)
    exact ⟨by simp only [evs, h1, h3], by simp only [oks, h2, h4]⟩
end

theorem wpX_congr (σ : Store) (Q : Store → Prop) (e : Expr) (h : ∀ g ∈ callees e, F g = G g) :
    wpX F σ Q e ↔ wpX G σ Q e := by
  cases e with
  | assign t l r =>
    simp only [callees, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ev_congr σ r fun g hg => h g (.inr hg)
    simp only [wpX, h1, h2]
  | assignOp lk op ck p l r =>
    simp only [callees, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ev_congr σ r fun g hg => h g (.inr hg)
    simp only [wpX, h1, h2]
  | _ => simp only [wpX]

theorem wp_congr : ∀ (s : Stmt) (σ : Store) (Q : End → Store → Prop), (∀ g ∈ calleesS s, F g = G g) →
    (wp F s σ Q ↔ wp G s σ Q)
  | .skip, _, _, _ => by simp only [wp]
  | .expr e, σ, Q, h => by simp only [wp]; exact wpX_congr σ _ e (by simpa only [calleesS] using h)
  | .seq a b, σ, Q, h => by
    simp only [calleesS, List.mem_append] at h
    simp only [wp]
    rw [wp_congr a σ _ fun g hg => h g (.inl hg)]
    refine Iff.of_eq (congrArg (wp G a σ) (funext fun o => funext fun σ' => ?_))
    cases o with
    | norm => exact propext (wp_congr b σ' Q fun g hg => h g (.inr hg))
    | ret v => rfl
  | .ite c a b, σ, Q, h => by
    simp only [calleesS, List.mem_append] at h
    obtain ⟨h1, h2⟩ := ev_congr σ c fun g hg => h g (.inl (.inl hg))
    simp only [wp, h1, h2, wp_congr a σ Q fun g hg => h g (.inl (.inr hg)),
      wp_congr b σ Q fun g hg => h g (.inr hg)]
  | .return (some e), σ, Q, h => by
    obtain ⟨h1, h2⟩ := ev_congr σ e (by simpa only [calleesS] using h)
    simp only [wp, h1, h2]
  | .block ds b, σ, Q, h => by
    simp only [wp, wp_congr b _ _ (by simpa only [calleesS] using h)]
  | .uninit .., _, _, _ => by simp only [wp]
  | .for (some c) (some st) b, σ, Q, h => by
    simp only [calleesS, List.mem_append, Option.elim_some] at h
    simp only [wp]
    refine exists_congr fun I => exists_congr fun n => and_congr_right fun _ => forall_congr' fun k =>
      forall_congr' fun τ => imp_congr_right fun _ => ?_
    obtain ⟨h1, h2⟩ := ev_congr τ c fun g hg => h g (.inl (.inl hg))
    simp only [h1, h2, wp_congr b τ _ fun g hg => h g (.inr hg)]
    have e : ∀ k, (fun (o : End) σ' => o = .norm ∧ wpX F σ' (I k) st) =
        fun (o : End) σ' => o = .norm ∧ wpX G σ' (I k) st := fun k => by
      funext o σ'
      rw [wpX_congr σ' (I k) st fun g hg => h g (.inl (.inr hg))]
    simp only [e]
  | .while .., _, _, _ | .doWhile .., _, _, _ | .break, _, _, _ | .continue, _, _, _ | .return none, _, _, _
  | .labeled .., _, _, _ | .switch .., _, _, _ | .goto _, _, _, _ | .for none _ _, _, _, _
  | .for (some _) none _, _, _, _ => by simp only [wp]

end

/-! ## The functions a program needs -/

theorem funs_ordered : ordered Core.funs = true := by decide +kernel
theorem funs_nodup : (Core.funs.map (·.name)).Nodup := by decide +kernel
theorem specs_names : specs.map (·.1) = Core.funs.map (·.name) := by decide +kernel

theorem mem_of_F {g : Ident} {s : HFn} (h : F g = some s) : ∃ fd ∈ Core.funs, fd.name = g := by
  have h1 : g ∈ specs.map (·.1) := List.mem_map.2 ⟨(g, s), lookup_mem h, rfl⟩
  rw [specs_names] at h1
  exact List.mem_map.1 h1

/-- Every function that the program has for the names `used` does what its specification says. -/
theorem needs_all {ctx : Ctx Stmt} (hT : TC ctx) {used : List Ident}
    (hl : ∀ fd ∈ (needs used Core.funs).2, Linked ctx fd) :
    ∀ fd ∈ Core.funs, fd ∈ (needs used Core.funs).2 → ∀ s, F fd.name = some s → Calls ctx fd.name s := by
  have key : ∀ (rest done : List FunDef), done ++ rest = Core.funs → ordered rest = true →
      (∀ fd ∈ done, fd ∈ (needs used Core.funs).2 → ∀ s, F fd.name = some s → Calls ctx fd.name s) →
      ∀ fd ∈ Core.funs, fd ∈ (needs used Core.funs).2 → ∀ s, F fd.name = some s → Calls ctx fd.name s := by
    intro rest
    induction rest with
    | nil => intro done hd _ ih fd hfd; exact ih fd (by rw [← hd] at hfd; simpa using hfd)
    | cons fd rest ih =>
      intro done hd ho hdone
      simp only [ordered, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ho
      refine ih (done ++ [fd]) (by simpa using hd) ho.2 fun h hh hN s hs => ?_
      rcases List.mem_append.1 hh with hh | hh
      · exact hdone h hh hN s hs
      · simp only [List.mem_singleton] at hh
        subst hh
        have hmem : h ∈ Core.funs := Fp.needs_sub _ _ _ hN
        obtain ⟨s', hs', hok⟩ := specs_ok h hmem
        rw [hs] at hs'; cases hs'
        let G : Fns := fun g => if g ∈ calleesS h.body then F g else none
        have hG : FnOk G h s := by
          obtain ⟨h1, h2, h3, h4⟩ := hok
          refine ⟨h1, h2, h3, fun args ha => ?_⟩
          obtain ⟨k1, k2, k3, k4⟩ := h4 args ha
          refine ⟨k1, k2, k3, (wp_congr h.body _ _ fun g hg => ?_).1 k4⟩
          simp only [G, hg, ite_true]
        refine hG.calls hT (fun g t hg => ?_) (hl h hN)
        simp only [G] at hg
        split at hg
        · rename_i hgc
          obtain ⟨c, hc, rfl⟩ := mem_of_F hg
          have hcN := Fp.needs_closed used _ funs_ordered h hN c hc hgc
          refine hdone c ?_ hcN t hg
          rw [← hd] at hc
          rcases List.mem_append.1 hc with hc | hc
          · exact hc
          · exact absurd rfl (ho.1 _ hgc c hc)
        · cases hg
  exact key Core.funs [] rfl funs_ordered (by simp)

/-- **The functions on 64-bit integers are correct.** If the program has
the functions that are needed for the names `used`, a call of one of these
functions, on arguments that meet the condition of its specification,
returns the value of the specification and leaves the memory as it was,
with dead objects added (`Dead`), or stops at a limit. -/
theorem needs_calls {ctx : Ctx Stmt} (hT : TC ctx) {used : List Ident}
    (hl : ∀ fd ∈ (needs used Core.funs).2, Linked ctx fd) :
    ∀ g ∈ used, ∀ s, F g = some s → Calls ctx g s := by
  intro g hg s hs
  obtain ⟨fd, hfd, rfl⟩ := mem_of_F hs
  exact needs_all hT hl fd hfd (Fp.needs_mem used _ fd hfd hg) s hs

/-- The same of the functions that those of the names `used` call. -/
theorem needs_callees {ctx : Ctx Stmt} (hT : TC ctx) {used : List Ident}
    (hl : ∀ fd ∈ (needs used Core.funs).2, Linked ctx fd) :
    ∀ fd ∈ Core.funs, fd.name ∈ used → Linked ctx fd ∧ ∀ g ∈ calleesS fd.body, ∀ s, F g = some s → Calls ctx g s := by
  intro fd hfd hu
  have hN := Fp.needs_mem used _ fd hfd hu
  refine ⟨hl fd hN, fun g hg s hs => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_of_F hs
  exact needs_all hT hl c hc (Fp.needs_closed used _ funs_ordered fd hN c hc hg) s hs

end safecc.Front.Wide
