-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.SoundLv
import safecc.C.InterpMono

/-!
# The safe profile: the objects that static pointers point to

A static pointer (`Ty.ptr`) is null or points to an object of static storage duration, or to a part
of one (`StaticP`). The check does not know which, so an lvalue that starts from such a pointer has
no place in the scope (`Scope.far`): the check only knows the type of the subobject and whether the
pointer is to a `const` type (`chkFar`). That is enough, as all of these objects are assigned from
the start of the program (§6.7.9p10) and live as long as it runs (§6.2.4p3): a read gives a value of
the type (§6.3.2.1p2), and a store leaves every object one of its type.
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

variable [PtrInv]

section

variable {ctx : Ctx Stmt} {funs : List FunDef} {G : Scope} {dev : Nat → Nat → Bool} {outs : Sig}
variable {Θ : Typing} {N : Nat}

omit [PtrInv] in
theorem StaticP.mono_ro {U : CType} {c c' : Bool} {q : Pointer} (h : StaticP ctx G U c q)
    (hc : c' = false → c = false) : StaticP ctx G U c' q := by
  rcases h with (rfl | ⟨i, w, x, id, base, o, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩) | h
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨i, w, x, id, base, o, h1, h2, h3, h4, h5, h6, h7, h8, fun e => h9 (hc e)⟩)
  · exact .inr h

omit [PtrInv] in
/-- A function has no parts. -/
theorem Sub.of_fn {dm : DataModel} {tenv : TypeEnv} {U T : CType} {o : Nat} (h : Sub dm tenv U o T) (hU : isFn U = true) :
    T = U ∧ o = 0 := by
  induction h with
  | root => exact ⟨rfl, rfl⟩
  | elem _ _ _ ih => rw [← ih.1] at hU; cases hU
  | mem _ _ ih => rw [← ih.1] at hU; cases hU

omit [PtrInv] in
/-- A part of an object of static storage duration is one. -/
theorem StaticP.sub {U T : CType} {c : Bool} {q : Pointer} {o : Nat} (h : StaticP ctx G U c q)
    (hn : q ≠ Pointer.null) (hs : Sub ctx.dm ctx.tenv U o T) : StaticP ctx G T c ⟨q.prov, q.addr + o⟩ := by
  rcases h with (rfl | ⟨i, w, x, id, base, o0, h1, h2, h3, h4, h5, h6, h7, rfl, h9⟩) | h
  · exact absurd rfl hn
  · exact .inl (.inr ⟨i, w, x, id, base, o0 + o, h1, h2, h3, h4, h5, h6, h7.trans hs, by simp [Nat.add_assoc], h9⟩)
  · obtain ⟨rfl, rfl⟩ := hs.of_fn h.isFn
    exact .inr h

omit [PtrInv] in
theorem Ty.goes_spec {τ : Ty} {q : Quals} {U : CType} (h : τ.goes q U = true) :
    ∃ q', τ = .ptr q' U ∧ (q.const = false → q'.const = false) := by
  unfold Ty.goes at h
  split at h
  · rename_i q' U'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨q', rfl, fun e => h.resolve_right (by rw [e]; exact Bool.false_ne_true)⟩
  · cases h

/-- The value of a static pointer that goes to an object of the type pointer to `U` qualified `q`. -/
theorem HasTy.goes {τ : Ty} {q : Quals} {U : CType} {v : Value} (hv : HasTy ctx G τ v) (h : τ.goes q U = true) :
    ∃ qv, v = .ptr qv ∧ StaticP ctx G U q.const qv := by
  obtain ⟨q', rfl, hc⟩ := Ty.goes_spec h
  obtain ⟨qv, rfl, hs⟩ := hv
  exact ⟨qv, rfl, hs.mono_ro hc⟩

/-- What an object that a pointer the function may use points to holds, and how a store in it leaves
what the scope says: every object there was is one of its type. -/
theorem Pointee.store {m : Mem} {Γ : Scope} {env : Env} (hg : Good ctx funs Θ N m Γ env) {U : CType} {c : Bool}
    {q : Pointer} (h : Pointee ctx.dm ctx.tenv Θ N m U c q) :
    ∃ id base o, q = ⟨.alloc id, base + o⟩ ∧ Sub ctx.dm ctx.tenv (Θ id) o U ∧
      HoldsG ctx.dm ctx.tenv m (Θ id) (fun _ => true) c id ⟨.alloc id, base⟩ ∧
      ∀ m', Upd id m m' → Pres ctx.dm ctx.tenv (Θ id) id m m' →
        Good ctx funs Θ N m' Γ env ∧ Frame ctx.dm ctx.tenv Θ N m m' := by
  obtain ⟨id, base, o, -, rfl, hs, hh⟩ := h
  refine ⟨id, base, o, rfl, hs, hh, fun m' hu hpr => ?_⟩
  have hpres : ∀ j, Pres ctx.dm ctx.tenv (Θ j) j m m' := fun j => by
    by_cases ej : j = id
    · subst ej; exact hpr
    · exact Pres.of_eq (hu.2 j ej)
  have hv : Vars ctx.dm ctx.tenv Θ N m' Γ (env ++ ctx.globals) :=
    hg.1.pres (fun i _ => hpres i) (fun i _ hk => hu.2 i fun ei => by
      rw [ei, hh.ok] at hk
      cases hk) (fun j _ => hpres j) (hu.cell ctx.dm)
  have ⟨a, S, A, ha, _, _, hka, _⟩ := hh
  have hf : Frame ctx.dm ctx.tenv Θ N m m' := hu.frame (.inr hpr) hh.ok ⟨a, ha, hka⟩
  exact ⟨hg.keep hf hv (.refl _) (hu.keep hh rfl), hf⟩

/-- After an lvalue `Scope.far` says: a pointer, not null, to an object of static storage duration of
the type or a part of one, and every such object is assigned. -/
abbrev FarPost (ctx : Ctx Stmt) (funs : List FunDef) (G : Scope) (Θ : Typing) (n : Nat) (env : Env) (m : Mem)
    (U : CType) (ro : Bool) (Γ' : Scope) (q : Pointer) (m' : Mem) : Prop :=
  Good ctx funs Θ n m' Γ' env ∧ Frame ctx.dm ctx.tenv Θ n m m' ∧ q ≠ Pointer.null ∧ StaticP ctx G U ro q ∧
    Scope.globsLive G Γ' = true

omit [PtrInv] in
/-- A pointer that is checked not to be null (`nullGuard`) and whose evaluation changes nothing: the
second evaluation gives what the first gave (`evalRv_mono`). -/
theorem evalRv_guarded (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {e : Expr} {t : CType} {m : Mem}
    (hs : still e = true) {P : Pointer → Mem → Prop} (fuel : Nat)
    (hv : ∀ f, f ≤ fuel → OkM (evalRv ctx env f e m) (fun v m1 => ∃ qv, v = .ptr qv ∧ LiveP m1 qv ∧ P qv m1)) :
    OkM (evalRv ctx env fuel (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne e (.nullPtr t))) e) m)
      (fun v m1 => ∃ qv, v = .ptr qv ∧ qv ≠ Pointer.null ∧ P qv m1) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F _ >>= fun _ => evalRv ctx env F _) m) _
    refine OkM.bind (P := fun _ m1 => m1 = m ∧ ∃ f qv, f ≤ F ∧ evalRv ctx env f e m = .ok (.ptr qv, m) ∧
      qv ≠ Pointer.null ∧ P qv m) ?_ ?_
    · cases F with
      | zero => exact OkM.fuel
      | succ F1 =>
        show OkM ((evalRv ctx env F1 (.intConst .int 1) >>= fun v1 => act (asIntOf .int v1) >>=
          fun a => evalRv ctx env F1 (.ptrCmp .ne e (.nullPtr t))
            >>= fun v2 => act (binopVal ctx .div .int a v2)) m) _
        cases F1 with
        | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
        | succ F2 =>
          refine OkM.bind (P := fun v m1 => v = .int .int 1 ∧ m1 = m)
            (OkM.act (OkA.of_eq (constVal_ok (int_one hpos) m) ⟨rfl, rfl⟩)) ?_
          rintro _ m1 ⟨rfl, hm1⟩
          rw [hm1]
          refine OkM.eq_abind (asIntOf_ok .int 1 _) ?_
          refine OkM.bind (P := fun v m1 => ∃ qv, v = intVal !(qv.addr == 0) ∧ m1 = m ∧
            evalRv ctx env F2 e m = .ok (.ptr qv, m) ∧ P qv m) ?_ ?_
          · show OkM ((evalRv ctx env F2 e >>= fun v1 => act (asPtr v1) >>= fun p =>
              evalRv ctx env F2 (.nullPtr t) >>= fun v2 => act (ptrCmpVal .ne p v2)) m) _
            refine OkM.bind ((hv F2 (by omega)).and_ok fun v m1 h => h) ?_
            rintro _ m1 ⟨⟨qv, rfl, hl, hP⟩, he⟩
            have hm1 : m1 = m := (still_mem F2 e hs).1.run _ _ _ he
            rw [hm1] at he hl hP ⊢
            refine OkM.eq_abind (asPtr_ptr qv _) ?_
            refine OkM.bind (evalRv_nullPtr _ F2 _) ?_
            rintro _ m2 ⟨rfl, hm2⟩
            rw [hm2]
            refine OkM.act (OkA.of_eq ?_ ⟨qv, rfl, rfl, he, hP⟩)
            have hq : _ = Except.ok (qv.addr == 0) := ptrEq_live hl (LiveP.null _)
            simp [ptrCmpVal, asPtr, hq, liftUB, bind, StateT.bind, Except.bind, get,
              getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
          · rintro _ m2 ⟨qv, rfl, hm2, he, hP⟩
            rw [hm2]
            exact OkM.act ((binopVal_guard hpos _ _).mono fun _ m' h =>
              ⟨h.2, F2, qv, by omega, he, fun e => by subst e; simp [Pointer.null] at h, hP⟩)
    · rintro _ m1 ⟨hm1, f, qv, hf, he, hn, hP⟩
      rw [hm1]
      have h2 := evalRv_mono (ctx := ctx) env e hf _ (by rw [he]; exact fun h => by cases h)
      rw [h2, he]
      exact ⟨qv, rfl, hn, hP⟩

/-- The object that an lvalue of the profile designates that starts from a static pointer
(`chkFar`). -/
theorem sound_far (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) : ∀ (fuel : Nat),
    (∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) → ∀ (lv : Expr)
    (env : Env) (m : Mem) (Γ : Scope) (U : CType) (ro : Bool) (Γ1 : Scope), Good ctx funs Θ N m Γ env →
    chkFar ctx.dm ctx.tenv funs G dev outs Γ lv = .ok ((U, ro), Γ1) →
    OkM (evalLv ctx env fuel lv m) (FarPost ctx funs G Θ N env m U ro Γ1) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel IH =>
    intro ihs lv env m Γ U ro Γ1 hg hc
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      unfold chkFar at hc
      split at hc
      · -- the object the pointer points to (§6.5.3.2p4)
        rename_i e' t e
        split at hc
        · rename_i hcond
          obtain rfl := sameE_eq _ _ hcond.1
          obtain ⟨⟨τ, Γ2⟩, hr, hc⟩ := exc_bind hc
          dsimp only at hc
          split at hc
          · rename_i q U'
            split at hc
            · rename_i hgo
              cases hc
              show OkM ((evalRv ctx env F _ >>= fun v => act (asPtr v)) m) _
              refine OkM.bind (evalRv_guarded hpos hcond.2 (P := fun qv m1 => StaticP ctx G U q.const qv ∧
                Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) F fun f hf => ?_) ?_
              · refine ((ihs f (by omega)).rv _ _ _ _ _ _ _ _ hg hr).mono ?_
                rintro v m1 ⟨⟨qv, rfl, hsp⟩, hg1, hf1⟩
                exact ⟨qv, rfl, (hsp.live hg1 hG hgo).1, hsp, hg1, hf1⟩
              · rintro _ m1 ⟨qv, rfl, hn, hsp, hg1, hf1⟩
                exact OkM.act (OkA.of_eq (asPtr_ptr qv _) ⟨hg1, hf1, hn, hsp, hgo⟩)
            · cases hc
          · cases hc
        · cases hc
      · -- a member (§6.5.2.3p3)
        rename_i lv' ck tag f
        obtain ⟨⟨⟨U', ro'⟩, Γ2⟩, hr, hc⟩ := exc_bind hc
        dsimp only at hc
        split at hc
        · rename_i mo tm hm
          split at hc
          · rename_i hcond
            obtain ⟨rfl, hgo⟩ := hcond
            cases hc
            show OkM ((evalLv ctx env F lv' >>= fun p => act (memberPtr ctx p ck tag f)) m) _
            refine OkM.bind (IH F (by omega) (fun f hf => ihs f (by omega)) lv' env m Γ _ _ _ hg hr) ?_
            rintro q m1 ⟨hg1, hf1, hn, hsp, -⟩
            obtain ⟨id, base, o, -, rfl, hs, hh⟩ := (hsp.pointee_live hg1 hG hgo rfl).resolve_left hn
            have hmp := memberPtr_sub hh hs hm
            rw [← Nat.add_assoc] at hmp
            exact OkM.act (OkA.of_eq hmp ⟨hg1, hf1, by simp [Pointer.null], hsp.sub hn (Sub.mem .root hm |> fun h => by
              simpa using h), hgo⟩)
          · cases hc
        · cases hc
      · -- an element, by a checked index (§6.5.2.1p2)
        rename_i te lv' g
        obtain ⟨⟨⟨U', ro'⟩, Γ0⟩, hr, hc⟩ := exc_bind hc
        obtain ⟨⟨τi, Γi⟩, hri, hc⟩ := exc_bind hc
        dsimp only at hri hc
        split at hc
        · rename_i te' n ub hub _
          split at hc
          · rename_i hcond
            obtain ⟨rfl, hlt, hgo⟩ := hcond
            cases hc
            cases F with
            | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
            | succ F1 =>
              show OkM ((evalRv ctx env (F1 + 1) (.ptrAdd U (.decay lv') g) >>= fun v =>
                act (asPtr v)) m) _
              refine OkM.bind (P := fun v m2 => ∃ q, v = .ptr q ∧ FarPost ctx funs G Θ N env m U ro Γ1 q m2) ?_ ?_
              · show OkM ((evalRv ctx env F1 (.decay lv') >>= fun v1 => act (asPtr v1) >>= fun q =>
                  evalRv ctx env F1 g >>= fun v2 => act (ptrAddVal ctx U q v2)) m) _
                refine OkM.bind (P := fun v m1 => ∃ q, v = .ptr q ∧
                  FarPost ctx funs G Θ N env m (.array U n) ro Γ0 q m1) ?_ ?_
                · cases F1 with
                  | zero => exact OkM.fuel
                  | succ F2 =>
                    show OkM ((evalLv ctx env F2 lv' >>= fun q => pure (Value.ptr q)) m) _
                    refine OkM.bind (IH F2 (by omega) (fun f hf => ihs f (by omega)) lv' env m Γ _ _ _ hg hr) ?_
                    intro q m1 h
                    exact OkM.pure ⟨q, rfl, h⟩
                · rintro _ m1 ⟨q, rfl, hg1, hf1, hn, hsp, -⟩
                  refine OkM.eq_abind (a := q) (m1 := m1) rfl ?_
                  refine OkM.bind (((ihs F1 (by omega)).rv _ _ _ _ _ _ _ _ hg1 hri).and_ok
                    fun v m2 h => guard_bound hub h) ?_
                  rintro v m2 ⟨⟨-, hg2, hf2⟩, k', x, rfl, h0, hx⟩
                  obtain ⟨id, base, o, -, rfl, hs, hh⟩ := (hsp.pointee_live hg2 hG hgo rfl).resolve_left hn
                  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
                  have hi : i < n := by omega
                  obtain ⟨s, al, hsz⟩ := (holdsG_sub_wf hh hs).elem_size
                  have hpa := ptrAddVal_sub hh hs hsz hi k'
                  rw [← Nat.add_assoc] at hpa
                  exact OkM.act (OkA.of_eq hpa ⟨_, rfl, hg2, hf1.trans hf2, by simp [Pointer.null],
                    hsp.sub hn (by simpa using Sub.elem .root hsz hi), hgo⟩)
              · rintro v m2 ⟨q, rfl, h⟩
                exact OkM.act (OkA.of_eq (a := q) (m' := m2) rfl h)
          · cases hc
        · cases hc
      · -- `*&lv` (§6.5.3.2p3)
        rename_i lv'
        cases F with
        | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
        | succ F1 =>
          show OkM ((evalRv ctx env (F1 + 1) (.addrOf lv') >>= fun v => act (asPtr v)) m) _
          refine OkM.bind (P := fun v m1 => ∃ q, v = .ptr q ∧ FarPost ctx funs G Θ N env m U ro Γ1 q m1) ?_ ?_
          · show OkM ((evalLv ctx env F1 lv' >>= fun q => pure (Value.ptr q)) m) _
            refine OkM.bind (IH F1 (by omega) (fun f hf => ihs f (by omega)) lv' env m Γ _ _ _ hg hc) ?_
            intro q m1 h
            exact OkM.pure ⟨q, rfl, h⟩
          · rintro v m2 ⟨q, rfl, h⟩
            exact OkM.act (OkA.of_eq (a := q) (m' := m2) rfl h)
      · -- the object whose address the elaborator's object holds (`Adr.far`)
        rename_i q1 T x
        split at hc
        · rename_i U' ro' hx
          split at hc
          · rename_i hgo
            cases hc
            obtain ⟨id, p, hl, hcell, -, q, hP, hn, hi⟩ := hg.1.find_adr hx
            show OkM ((evalRv ctx env F (.load (.pointer q1 T) (.var x)) >>= fun v => act (asPtr v)) m) _
            refine OkM.bind (evalRv_ptrVar hptr hl hcell hP q1 T F) ?_
            rintro _ m1 ⟨rfl, rfl⟩
            exact OkM.act (OkA.of_eq (asPtr_ptr q _) ⟨hg, Frame.refl _ _ _, hn, (hG.inv _ _ _).1 hi, hgo⟩)
          · cases hc
        · cases hc
      · cases hc

/-- The value of an object that a static pointer points to (§6.3.2.1p2). -/
theorem sound_farLoad (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {t : CType} {e : Expr}
    {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : farLoad G t (chkFar ctx.dm ctx.tenv funs G dev outs Γ e) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.load t e) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold farLoad at hc
  obtain ⟨⟨⟨U, ro⟩, Γ1⟩, hr, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  · rename_i hcond
    obtain ⟨rfl, hgo⟩ := hcond
    have hU : isFn U = false := by cases U <;> first | rfl | cases hc
    refine OkM.bind (sound_far hpos hptr hG fuel ihs _ _ _ _ _ _ _ hg hr) ?_
    rintro q m1 ⟨hg1, hf1, hn, hsp, -⟩
    obtain ⟨id, base, o, -, rfl, hs, hh⟩ := (hsp.pointee_live hg1 hG hgo hU).resolve_left hn
    split at hc <;> cases hc
    · obtain ⟨y, hy⟩ := loadVal_leaf hh hs.leaf_int rfl
      exact OkM.act (OkA.of_eq hy ⟨.mk_int _ y, hg1, hf1⟩)
    · obtain ⟨qv, hy, hi, -⟩ := loadVal_ptrLeaf hptr hh hs.scalar_ptr rfl
      exact OkM.act (OkA.of_eq hy ⟨⟨qv, rfl, (hG.inv _ _ _).1 hi⟩, hg1, hf1⟩)
    · obtain ⟨bs, hy, hbv⟩ := loadVal_agg hh hs fun _ _ _ => rfl
      exact OkM.act (OkA.of_eq hy ⟨⟨bs, rfl, hbv⟩, hg1, hf1⟩)
  · cases hc

/-- An assignment to an object that a static pointer points to (§6.5.16p2, p3). -/
theorem sound_farAssign (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {t : CType} {lhs rhs : Expr}
    {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : farAssign G t (chkFar ctx.dm ctx.tenv funs G dev outs Γ lhs)
      (fun Δ => chkRv ctx.dm ctx.tenv funs G dev outs Δ rhs) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.assign t lhs rhs) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold farAssign at hc
  obtain ⟨⟨⟨U, ro⟩, Γ1⟩, hrl, hc⟩ := exc_bind hc
  obtain ⟨⟨τ1, Γ2⟩, hr, hc2⟩ := exc_bind hc
  clear hc
  dsimp only at hr hc2
  split at hc2
  · rename_i hcond
    obtain ⟨rfl, rfl, hgo⟩ := hcond
    split at hc2
    · rename_i τ' hst
      cases hc2
      have hU : isFn U = false := by cases U <;> first | rfl | cases hst
      refine OkM.bind (sound_far hpos hptr hG fuel ihs _ _ _ _ _ _ _ hg hrl) ?_
      rintro q m1 ⟨hg1, hf1, hn, hsp, -⟩
      refine OkM.bind ((ihs fuel (Nat.le_refl _)).rv _ _ _ _ _ _ _ _ hg1 hr) ?_
      rintro u m2 ⟨hu, hg2, hf2⟩
      obtain ⟨id, base, o, rfl, hs, hh, hk⟩ := ((hsp.pointee_live hg2 hG hgo hU).resolve_left hn).store hg2
      unfold storeTy at hst
      split at hst
      · split at hst <;> cases hst
        rename_i hi
        obtain ⟨k', y, rfl⟩ := hu.int hi
        obtain ⟨z, m3, has, -, hu3, hpr⟩ := assignVal_leaf hpos (k' := k') y hh hs.scalar_int
        obtain ⟨hg3, hf3⟩ := hk m3 hu3 hpr
        exact OkM.act (OkA.of_eq has ⟨.mk_int _ _, hg3, (hf1.trans hf2).trans hf3⟩)
      · split at hst <;> cases hst
        rename_i hgs
        obtain ⟨qv, rfl, hv⟩ := hu.goes hgs
        obtain ⟨m3, has, -, hu3, hpr⟩ := assignVal_ptrLeaf hpos hG.one hh hs.scalar_ptr
          (hv.live hg2 hG hgo).2 ((hG.inv _ _ _).2 hv)
        obtain ⟨hg3, hf3⟩ := hk m3 hu3 hpr
        exact OkM.act (OkA.of_eq has ⟨⟨qv, rfl, hv⟩, hg3, (hf1.trans hf2).trans hf3⟩)
      · split at hst <;> cases hst
        rename_i ht
        subst ht
        obtain ⟨bs, rfl, hbv⟩ := hu
        obtain ⟨m3, has, -, hu3, hpr⟩ := assignVal_agg hpos hh hs hbv
        obtain ⟨hg3, hf3⟩ := hk m3 hu3 hpr
        exact OkM.act (OkA.of_eq has ⟨⟨bs, rfl, hbv⟩, hg3, (hf1.trans hf2).trans hf3⟩)
      · cases hst
    · cases hc2
  · cases hc2

/-- A compound assignment to such an object (§6.5.16.2p3), or `++` or `--` (§6.5.2.4p2). -/
theorem sound_farAssignOp (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {lk ck : IntKind}
    {op : DataModel.ArithOp} {post : Bool} {lhs rhs : Expr}
    {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : farAssignOp G lk op ck (chkFar ctx.dm ctx.tenv funs G dev outs Γ lhs)
      (fun Δ => chkRv ctx.dm ctx.tenv funs G dev outs Δ rhs) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.assignOp lk op ck post lhs rhs) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold farAssignOp at hc
  obtain ⟨⟨⟨U, ro⟩, Γ1⟩, hrl, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  · rename_i hcond
    obtain ⟨rfl, rfl, -⟩ := hcond
    obtain ⟨⟨τ1, Γ2⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hr hc
    split at hc
    · rename_i hcond
      obtain ⟨hgo, hty⟩ := hcond
      cases hc
      refine OkM.bind (sound_far hpos hptr hG fuel ihs _ _ _ _ _ _ _ hg hrl) ?_
      rintro q m1 ⟨hg1, hf1, hn, hsp, -⟩
      refine OkM.bind ((ihs fuel (Nat.le_refl _)).rv _ _ _ _ _ _ _ _ hg1 hr) ?_
      rintro u m2 ⟨hu, hg2, hf2⟩
      obtain ⟨id, base, o, rfl, hs, hh, hk⟩ := ((hsp.pointee_live hg2 hG hgo rfl).resolve_left hn).store hg2
      obtain ⟨old, hold⟩ := loadVal_leaf hh hs.leaf_int rfl
      refine OkM.eq_abind hold ?_
      have hop : Operand op ck u := by
        rcases hty with rfl | ⟨hs, hi⟩
        · exact .inl hu.elim_int
        · exact .inr ⟨hs, hu.int hi⟩
      have hres := assignOpVal_leaf hpos (post := post) (old := old) hh hs.scalar_int rfl hop
      exact OkM.act (hres.mono fun r m' h => by
        obtain ⟨⟨y, rfl⟩, -, hu3, hpr⟩ := h
        obtain ⟨hg3, hf3⟩ := hk m' hu3 hpr
        exact ⟨.mk_int _ _, hg3, (hf1.trans hf2).trans hf3⟩)
    · cases hc
  · cases hc

/-- The address of such an object (§6.5.3.2p3). -/
theorem sound_farAddr (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {lv : Expr}
    {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : farAddr (chkFar ctx.dm ctx.tenv funs G dev outs Γ lv) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.addrOf lv) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold farAddr at hc
  obtain ⟨⟨⟨U, ro⟩, Γ1⟩, hr, hc⟩ := exc_bind hc
  cases hc
  refine OkM.bind (sound_far hpos hptr hG fuel ihs _ _ _ _ _ _ _ hg hr) ?_
  rintro q m1 ⟨hg1, hf1, hn, hsp, -⟩
  exact OkM.pure ⟨⟨q, rfl, hsp⟩, hg1, hf1⟩

/-- Such an array converted to a pointer to its first element (§6.3.2.1p3). -/
theorem sound_farDecay (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {lv : Expr}
    {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : farDecay G (chkFar ctx.dm ctx.tenv funs G dev outs Γ lv) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.decay lv) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold farDecay at hc
  obtain ⟨⟨⟨U, ro⟩, Γ1⟩, hr, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  · split at hc
    · rename_i hcond
      cases hc
      refine OkM.bind (sound_far hpos hptr hG fuel ihs _ _ _ _ _ _ _ hg hr) ?_
      rintro q m1 ⟨hg1, hf1, hn, hsp, -⟩
      obtain ⟨id, base, o, -, rfl, hs, hh⟩ := (hsp.pointee_live hg1 hG hcond.2 rfl).resolve_left hn
      obtain ⟨s, al, hsz⟩ := (holdsG_sub_wf hh hs).elem_size
      exact OkM.pure ⟨⟨_, rfl, by simpa using hsp.sub hn (Sub.elem .root hsz hcond.1)⟩, hg1, hf1⟩
    · cases hc
  · cases hc

omit [PtrInv] in
/-- The object of pointer type in a subobject that `Place.isPtr` takes: the subobject, or the one
element of a cell. -/
theorem Place.isPtr_sub {r : Place} {q : Quals} {U : CType} (h : r.isPtr q U = true) {T : CType} {o : Nat}
    (hs : Sub ctx.dm ctx.tenv T o r.sub) (hw : Wf ctx.dm ctx.tenv T) : Sub ctx.dm ctx.tenv T o (.pointer q U) := by
  simp only [Place.isPtr, decide_eq_true_eq] at h
  rcases h with h | h <;> rw [h] at hs
  · exact hs
  · simpa using Sub.elem hs (show sizeAlign ctx.dm ctx.tenv (.pointer q U) = some (_, _) from rfl) Nat.one_pos

/-- The pointer an aggregate or a cell holds (§6.3.2.1p2). -/
theorem sound_ptrLoad (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {q : Quals} {U : CType}
    {lv : Expr} {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : ptrLoad q U (chkLv ctx.dm ctx.tenv funs G dev outs Γ lv) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.load (.pointer q U) lv) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold ptrLoad at hc
  obtain ⟨⟨pl, Γ1⟩, hr, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  · rename_i w hw
    split at hc
    · rename_i hcond
      obtain ⟨hsub, hwa⟩ := hcond
      split at hc
      · rename_i hrd
        cases hc
        refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hr) ?_
        rintro p m1 ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, hoff⟩
        rw [hw] at hw'
        cases hw'
        obtain ⟨id, base, o0, B, rfl, hs0, hh, hB, -⟩ := hg1.1.find_obj hptr hw hwa hroot
        have hb : w.has o = true := by
          cases ho : pl.off with
          | none => rw [ho] at hrd; exact Var.has_init hrd o
          | some c => rw [ho] at hrd; rw [hoff c ho]; exact hrd
        have hs' := Place.isPtr_sub hsub (hs0.trans hs) hh.wf
        obtain ⟨qv, hy, hi, -⟩ := loadVal_ptrLeaf hptr hh hs'.scalar_ptr (hB o hb)
        rw [← Nat.add_assoc] at hy
        exact OkM.act (OkA.of_eq hy ⟨⟨qv, rfl, (hG.inv _ _ _).1 hi⟩, hg1, hf1⟩)
      · cases hc
    · cases hc
  · cases hc

/-- A static pointer stored in an aggregate or a cell (§6.5.16.1p1). -/
theorem sound_ptrAssign (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : GlobOK ctx G) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ' : Scope} {q : Quals} {U : CType}
    {lv rhs : Expr} {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : ptrAssign ctx.dm ctx.tenv G q U (chkLv ctx.dm ctx.tenv funs G dev outs Γ lv)
      (fun Δ => chkRv ctx.dm ctx.tenv funs G dev outs Δ rhs) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.assign (.pointer q U) lv rhs) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold ptrAssign at hc
  obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
  obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
  dsimp only at hr hc
  split at hc
  · rename_i w hw
    split at hc
    · rename_i hcond
      obtain ⟨hsub, hwa, hgs, hgo⟩ := hcond
      split at hc
      · rename_i hro
        cases hc
        refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hrl) ?_
        rintro p m1 ⟨hg1, hf1, q0, o, w1, -, -, hroot, hs, rfl, hoff⟩
        refine OkM.bind ((ihs fuel (Nat.le_refl _)).rv _ _ _ _ _ _ _ _ hg1 hr) ?_
        rintro u m2 ⟨hu1, hg2, hf2⟩
        obtain ⟨qv, rfl, hv⟩ := hu1.goes hgs
        obtain ⟨id, base, o0, B, rfl, hs0, hh, -, hm⟩ :=
          hg2.1.find_obj hptr hw hwa (hroot.frame hf2)
        rw [hro] at hh
        have hsT := Place.isPtr_sub hsub hs (holdsG_sub_wf hh hs0)
        obtain ⟨m3, has, hh3, hu, hpr⟩ := assignVal_ptrLeaf hpos hG.one hh (hs0.trans hsT).scalar_ptr
          (hv.live hg2 hG hgo).2 ((hG.inv _ _ _).2 hv)
        rw [← Nat.add_assoc] at has
        obtain ⟨hv3, hfr⟩ := hm m3 pl.off o _ (hsT.scalar_ptr.leaf (holdsG_sub_wf hh hs0)) hoff hu hpr
          (by rw [hro]; exact hh3)
        exact OkM.act (OkA.of_eq has ⟨⟨qv, rfl, hv⟩, hg2.keep hfr hv3 (.mark hg2.mvs.ptr _ _) (hu.keep hh rfl),
          (hf1.trans hf2).trans hfr⟩)
      · cases hc
    · cases hc
  · cases hc

/-- An equality of static pointers (§6.5.9p6). -/
theorem sound_statCmp (hG : GlobOK ctx G) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env}
    {m : Mem} {Γ Γ' : Scope} {op : DataModel.CmpOp} {e1 e2 : Expr} {τ : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hc : statCmp G op (chkRv ctx.dm ctx.tenv funs G dev outs Γ e1)
      (fun Δ => chkRv ctx.dm ctx.tenv funs G dev outs Δ e2) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.ptrCmp op e1 e2) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold statCmp at hc
  obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
  obtain ⟨⟨τ2, Γ2⟩, hr2, hc⟩ := exc_bind hc
  dsimp only at hr2 hc
  split at hc
  · split at hc
    · rename_i hcond
      cases hc
      show OkM ((evalRv ctx env fuel e1 >>= fun v1 => act (asPtr v1) >>= fun p =>
        evalRv ctx env fuel e2 >>= fun v2 => act (ptrCmpVal op p v2)) m) _
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr1) ?_
      rintro _ m1 ⟨⟨p, rfl, hp⟩, hg1, hf1⟩
      refine OkM.eq_abind (asPtr_ptr p _) ?_
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr2) ?_
      rintro _ m2 ⟨⟨q, rfl, hq⟩, hg2, hf2⟩
      refine (ptrCmp_live hcond.1 (hp.live hg2 hG hcond.2).1 (hq.live hg2 hG hcond.2).1).mono ?_
      rintro v m' ⟨⟨b, rfl⟩, rfl⟩
      exact ⟨.mk_int _ _, hg2, hf1.trans hf2⟩
    · cases hc
  · cases hc

/-! ## Static parameters -/

omit [PtrInv] in
theorem plainTy_eq {t t' : CType} (h : plainTy t = t') (hv : t' ≠ .void) : t = t' ∧ isCellTy t = false := by
  unfold plainTy at h
  split at h
  · exact absurd h.symm hv
  · rename_i hc; exact ⟨h, by simpa using hc⟩

omit [PtrInv] in
/-- An argument that is checked as one for a pointer is for a parameter of that type. -/
theorem argTy_ptr {st : List Ident} {p : Ident × CType} {q : Quals} {U : CType} (h : argTy st p = .pointer q U) :
    p.2 = .pointer q U := by
  unfold argTy at h
  split at h
  · split at h
    · cases h
    · rename_i e _; rw [e]; exact h
  · exact (plainTy_eq h nofun).1

/-- The argument for a parameter is as the type of the parameter asks: a static pointer is one to
an object of its type, where the objects of static storage duration are assigned. -/
theorem ArgOK.plain {env : Env} {m : Mem} {Γ : Scope} {roots : Roots} {st : List Ident} {p : Ident × CType}
    {nd : Option Bound} {v : Value} {cn : Ident → Int} (hg : Good ctx funs Θ N m Γ env) (hG : GlobOK ctx G)
    (hst : st = [] ∨ Scope.globsOk G Γ = true)
    (h : ArgOK ctx funs { Θ with cnt0 := cn } N env m roots (argTy st p, nd) v) :
    ArgOK ctx funs { Θ with cnt0 := cn } N env m roots (p.2, nd) v := by
  unfold argTy at h
  split at h
  · rename_i q U e
    split at h
    · rename_i hc
      have hgo := hst.resolve_left fun e => by rw [e] at hc; simp at hc
      obtain ⟨rfl, qv, rfl, hi⟩ := h
      rw [e]
      refine ⟨qv, rfl, ?_⟩
      simp only [hc.2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ => (((hG.inv _ _ _).1 hi).pointee hg hG hgo hc.2).imp_right .inl, fun b e => by cases e⟩
    · rw [e]; exact h
  · unfold plainTy at h
    split at h
    · exact h.elim
    · exact h

theorem ArgOK.notCell {env : Env} {m : Mem} {roots : Roots} {st : List Ident} {p : Ident × CType}
    {nd : Option Bound} {v : Value} (h : ArgOK ctx funs Θ N env m roots (argTy st p, nd) v) :
    isCellTy p.2 = false := by
  unfold argTy at h
  split at h
  · rename_i e; rw [e]; rfl
  · unfold plainTy at h
    split at h
    · exact h.elim
    · rename_i hc; simpa using hc

/-- The argument for a static parameter is a static pointer. -/
theorem ArgOK.stat {env : Env} {m : Mem} {roots : Roots} {st : List Ident} {x : Ident} {q : Quals} {U : CType}
    {nd : Option Bound} {qv : Pointer} (hc : st.contains x = true) (hU : isFn U = false)
    (h : ArgOK ctx funs Θ N env m roots (argTy st (x, .pointer q U), nd) (.ptr qv)) : PtrInv.ok U q.const qv := by
  simp only [argTy, hc, hU, and_self, ↓reduceIte] at h
  obtain ⟨-, qv', e, hi⟩ := h
  cases e
  exact hi

end

end safecc.Safe
