-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Run

/-!
# The verification conditions are sound

What `safecc.Front.Fp.Vc` says of an expression, a statement and a
function, the interpreter of the core language does (`ev_sound`,
`wpX_sound`, `wp_sound`, `call_sound`), up to running out of memory
(`Run`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

set_option linter.unusedSectionVars false

variable {ctx : Ctx Stmt}

theorem two_pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-! ## Objects by index -/

theorem St.get?_eq (S : St) (i : Nat) : S.get? i = S.H[i]? := by
  unfold St.get? St.H
  split
  · rename_i h; rw [List.getElem?_append_left h]
  · rename_i h; rw [List.getElem?_append_right (by omega)]

theorem St.set_H (S : St) (i : Nat) (c : Cell) : (S.set i c).H = S.H.set i c := by
  unfold St.set St.H
  split
  · rename_i h; rw [List.set_append_left _ _ h]
  · rename_i h; rw [List.set_append_right _ _ (by omega)]

theorem St.set_O (S : St) (i : Nat) (c : Cell) : (S.set i c).O.length = S.O.length := by
  unfold St.set; split <;> simp

theorem St.set_L (S : St) (i : Nat) (c : Cell) : (S.set i c).L.length = S.L.length := by
  unfold St.set; split <;> simp

theorem St.H_length (S : St) : S.H.length = S.O.length + S.L.length := by simp [St.H]

/-- The names of the interpreter designate the objects of the cells. -/
def EnvOk (env : Env) (ρ : List Pointer) (E : Names) (nO : Nat) : Prop :=
  ∀ x i, E.lookup x = some i → ∃ p, env.lookup x = some p ∧ ρ[nO + i]? = some p

/-- A call does what a function of `Fns` says. -/
def CallsP (ctx : Ctx Stmt) (g : Ident) (s : PFn) : Prop :=
  ∃ p, ctx.funPtrs.lookup g = some p ∧ ∀ m0 fr ρ H m, Rep ctx m0 fr ρ H m → ∀ args,
    s.pre args → (∀ v ∈ args, v.good H.length) →
    Run (fun f => callFun ctx f s.ty (.ptr p) (args.map (conc ρ))) m fun r m' =>
      r = conc ρ (s.val args) ∧ (s.val args).good H.length ∧ Rep ctx m0 fr ρ H m'

def CallsE (ctx : Ctx Stmt) (g : Ident) (s : EFn) : Prop :=
  ∃ p, ctx.funPtrs.lookup g = some p ∧ ∀ m0 fr ρ H m, Rep ctx m0 fr ρ H m → ∀ args,
    s.pre args H → (∀ v ∈ args, v.good H.length) →
    Run (fun f => callFun ctx f s.ty (.ptr p) (args.map (conc ρ))) m fun r m' =>
      r = conc ρ (s.out args H).1 ∧ (s.out args H).1.good H.length ∧
        Rep ctx m0 fr ρ (s.out args H).2 m'

/-- The functions of `F` are functions of the program that do what `F`
says. -/
structure FnsOk (ctx : Ctx Stmt) (F : Fns) : Prop where
  p : ∀ g s, F.p g = some s → CallsP ctx g s
  e : ∀ g s, F.e g = some s → CallsE ctx g s

section expr

variable {F : Fns} (hF : FnsOk ctx F) (hd : DmOk ctx.dm)
variable {m0 : Mem} {fr : Nat} {ρ : List Pointer} {env : Env} {E : Names} {S : St}
variable (hE : EnvOk env ρ E S.O.length)
include hF hd hE

omit hF in
theorem var_sound {m : Mem} {x : Ident} {j : Nat} (hx : E.lookup x = some j) :
    lookupVar ctx env x m = .ok (ρ.getD (S.O.length + j) .null, m) := by
  obtain ⟨p, h1, h2⟩ := hE x j hx
  simp only [lookupVar, h1, List.getD_eq_getElem?_getD, h2]
  rfl

omit hF in
/-- The value of an object of pointer type that has a name (§6.3.2.1p2),
and the object it points to. -/
theorem ptrVar_sound {m : Mem} (hm : Rep ctx m0 fr ρ S.H m) {x : Ident} {j k : Nat} {t : CType}
    (hx : E.lookup x = some j) (hk : S.L[j]? = some ⟨t, some (.ptr k)⟩) :
    Run (fun f => evalRv ctx env f (.load t (.var x))) m
      (fun v m' => v = .ptr (ρ.getD k .null) ∧ m' = m) ∧ k < S.H.length := by
  have hc : S.H[S.O.length + j]? = some ⟨t, some (.ptr k)⟩ := by
    unfold St.H; rw [List.getElem?_append_right (by omega), ← hk]; congr 1; omega
  obtain ⟨hl, -, hg⟩ := hm.loadVal hd hc
  refine ⟨?_, Nat.lt_trans hg (List.getElem?_eq_some_iff.1 hc).1⟩
  refine Run.succ (d := fun f => evalLv ctx env f (.var x) >>= fun p => act (loadVal ctx t p))
    (fun f => by rw [evalRv]) ?_
  refine Run.andThen (P := fun p m' => p = ρ.getD (S.O.length + j) .null ∧ m' = m) ?_ ?_
  · exact Run.succ (d := fun _ => act (lookupVar ctx env x)) (fun f => by rw [evalLv])
      (Run.act (var_sound (S := S) hd hE hx) ⟨rfl, rfl⟩)
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, hl, rfl, rfl⟩

omit hF hE in
/-- A pointer to an object is not a null pointer (§6.3.2.3p3). -/
theorem ptrNe_sound {m : Mem} (hm : Rep ctx m0 fr ρ S.H m) {k : Nat} (hk : k < S.H.length) :
    ptrCmpVal .ne (ρ.getD k .null) (.ptr .null) m = .ok (.int .int 1, m) := by
  obtain ⟨p, id, a, h1, h2, -, h4, h5, -, h7⟩ := hm.cells k _ (List.getElem?_eq_getElem hk)
  have hp : ρ.getD k .null = p := by rw [List.getD_eq_getElem?_getD, h1]; rfl
  have h0 : (p.addr == 0) = false := by have := h7.pos; simp; omega
  rw [hp]
  simp [ptrCmpVal, asPtr, Mem.ptrEq, Pointer.null, h2, h4, h7.live, h0, liftUB, intVal, bind, StateT.bind,
    Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

omit hF in
/-- The check that a pointer is not null, `1 / (p != 0)`, has a value where
the pointer points to an object, and changes nothing (§6.5.5p5). -/
theorem nullTest_sound {m : Mem} (hm : Rep ctx m0 fr ρ S.H m) {x : Ident} {j k : Nat} {t t' : CType}
    (hx : E.lookup x = some j) (hk : S.L[j]? = some ⟨t, some (.ptr k)⟩) :
    Run (fun f => evalRv ctx env f (.binop .div .int (.intConst .int 1)
      (.ptrCmp .ne (.load t (.var x)) (.nullPtr t')))) m fun _ m' => m' = m := by
  obtain ⟨hv, hkl⟩ := ptrVar_sound hd hE hm hx hk
  have h1 : inI32 1 := by unfold inI32; omega
  refine Run.succ (d := fun f => evalRv ctx env f (.intConst .int 1) >>= fun v1 =>
    act (asIntOf .int v1) >>= fun a => evalRv ctx env f (.ptrCmp .ne (.load t (.var x)) (.nullPtr t')) >>=
      fun v2 => act (binopVal ctx .div .int a v2)) (fun f => by rw [evalRv]) ?_
  refine Run.bind (P := fun v m' => v = .int .int 1 ∧ m' = m) ?_ ?_
  · exact Run.succ (d := fun _ => act (constVal ctx .int 1)) (fun f => by rw [evalRv])
      (Run.act (m' := m) (a := .int .int 1) (by
        simp [constVal, (inRange_int hd 1).2 h1, pure, StateT.pure, Except.pure]) ⟨rfl, rfl⟩)
  rintro _ m ⟨rfl, rfl⟩
  refine Run.bind (P := fun a m' => a = 1 ∧ m' = m) (Run.act (by
    simp [asIntOf, pure, StateT.pure, Except.pure]) ⟨rfl, rfl⟩) ?_
  rintro _ m ⟨rfl, rfl⟩
  refine Run.andThen (P := fun v m' => v = .int .int 1 ∧ m' = m) ?_ ?_
  · refine Run.succ (d := fun f => evalRv ctx env f (.load t (.var x)) >>= fun v1 =>
      act (asPtr v1) >>= fun p => evalRv ctx env f (.nullPtr t') >>= fun v2 =>
        act (ptrCmpVal .ne p v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind hv ?_
    rintro _ m ⟨rfl, rfl⟩
    refine Run.bind (P := fun p m' => p = ρ.getD k .null ∧ m' = m) (Run.act rfl ⟨rfl, rfl⟩) ?_
    rintro _ m ⟨rfl, rfl⟩
    refine Run.andThen (P := fun v m' => v = .ptr .null ∧ m' = m)
      (Run.succ (d := fun _ => pure (.ptr .null)) (fun f => by rw [evalRv]) (Run.pure ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, ptrNe_sound hd hm hkl, rfl, rfl⟩
  · rintro _ m ⟨rfl, rfl⟩
    refine ⟨.int .int 1, m, ?_, rfl⟩
    have h2 : ctx.dm.arith .div .int 1 1 = .ok 1 := by
      have := (inRange_int hd 1).2 h1
      simp [DataModel.arith, this]
    simp [binopVal, DataModel.ArithOp.isShift, asIntOf, h2, liftUB, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure]

omit hF in
/-- An lvalue designates the object `lvI` says. -/
theorem lvI_sound {m : Mem} (hm : Rep ctx m0 fr ρ S.H m) {e : Expr} {i : Nat}
    (h : lvI E S e = some i) :
    Run (fun f => evalLv ctx env f e) m fun p m' => p = ρ.getD i .null ∧ m' = m := by
  have deref : ∀ e, Run (fun f => evalRv ctx env f e) m
        (fun v m' => v = .ptr (ρ.getD i .null) ∧ m' = m) →
      Run (fun f => evalLv ctx env f (.deref e)) m fun p m' => p = ρ.getD i .null ∧ m' = m := fun e h => by
    refine Run.succ (d := fun f => evalRv ctx env f e >>= fun v => act (asPtr v))
      (fun f => by rw [evalLv]) (Run.andThen h ?_)
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, rfl⟩
  unfold lvI at h
  split at h
  · rename_i x
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Run.succ (d := fun _ => act (lookupVar ctx env x)) (fun f => by rw [evalLv])
      (Run.act (var_sound (S := S) hd hE hj) ⟨rfl, rfl⟩)
  · split at h
    · rename_i j hj
      split at h
      · rename_i t' k hk
        obtain ⟨h1, h4⟩ := Option.ite_none_right_eq_some.1 h
        subst h1; cases h4
        exact deref _ (ptrVar_sound hd hE hm hj hk).1
      · cases h
    · cases h
  · split at h
    · rename_i j hj
      split at h
      · rename_i t' k hk
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := Option.ite_none_right_eq_some.1 h
        subst h1 h2 h3; cases h4
        refine deref _ (Run.succ (d := fun f => evalRv ctx env f _ >>= fun _ => evalRv ctx env f _)
          (fun f => by rw [evalRv]) ?_)
        refine Run.bind (nullTest_sound hd hE hm hj hk) ?_
        rintro _ _ rfl
        exact (ptrVar_sound hd hE hm hj hk).1
      · cases h
    · cases h
  · cases h

omit hF hE in
theorem readV_sound {m : Mem} (hm : Rep ctx m0 fr ρ S.H m) {t : CType} {i : Nat}
    (h : (readV S t (some i)).1) :
    loadVal ctx t (ρ.getD i .null) m = .ok (conc ρ (readV S t (some i)).2, m) ∧
      (readV S t (some i)).2.good i ∧ (readV S t (some i)).2.hasTy t ∧ i < S.H.length := by
  unfold readV at h ⊢
  simp only at h ⊢
  split at h
  · rename_i t' v hc
    simp only at h
    subst h
    rw [St.get?_eq] at hc
    obtain ⟨h1, h2, h3⟩ := hm.loadVal hd hc
    exact ⟨h1, h3, h2, (List.getElem?_eq_some_iff.1 hc).1⟩
  · exact h.elim

omit hF hd hE in
theorem ok_call {t : CType} {f : Expr} {args : List Expr} (h : ok F E S (.call t f args)) :
    ∃ g s, f = .funcAddr g ∧ F.p g = some s ∧ s.ty = t ∧ oks F E S args ∧ s.pre (evs F E S args) ∧
      ev F E S (.call t f args) = s.val (evs F E S args) := by
  cases f <;> simp only [ok] at h
  rename_i g
  split at h
  · rename_i s hs
    exact ⟨g, s, rfl, hs, h.1, h.2.1, h.2.2, by simp only [ev, hs]⟩
  · exact h.elim

mutual
/-- An expression without side effects has the value `ev`, if `ok` holds. -/
theorem ev_sound : ∀ (e : Expr) {m : Mem}, Rep ctx m0 fr ρ S.H m → ok F E S e →
    Run (fun f => evalRv ctx env f e) m fun r m' =>
      r = conc ρ (ev F E S e) ∧ (ev F E S e).good S.H.length ∧ Rep ctx m0 fr ρ S.H m'
  | .intConst k v, m, hm, h => by
    simp only [ok] at h
    obtain ⟨h1, h2⟩ := const_sound hd rfl (ρ := ρ) (n := S.H.length) h m
    exact Run.succ (d := fun _ => act (constVal ctx k v)) (fun f => by rw [evalRv])
      (Run.act h1 ⟨by simp only [ev], by simpa only [ev] using h2, hm⟩)
  | .load t e, m, hm, h => by
    simp only [ok] at h
    rcases hi : lvI E S e with _ | i
    · rw [hi] at h; exact h.elim
    rw [hi] at h
    obtain ⟨h1, h2, h3, h4⟩ := readV_sound hd hm h
    refine Run.succ (d := fun f => evalLv ctx env f e >>= fun p => act (loadVal ctx t p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (lvI_sound hd hE hm hi) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨_, _, h1, ?_⟩
    simp only [ev, hi]
    exact ⟨trivial, h2.mono (by omega), hm⟩
  | .addrOf e, m, hm, h => by
    simp only [ok] at h
    obtain ⟨i, hi, hl⟩ := h
    refine Run.succ (d := fun f => evalLv ctx env f e >>= fun p => pure (.ptr p))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (lvI_sound hd hE hm hi) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.pure ?_
    simp only [ev, hi, Option.getD_some]
    exact ⟨rfl, by rw [St.H_length]; exact hl, hm⟩
  | .unop op k a, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v => act (unopVal ctx op k v))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ev_sound a hm h.1) ?_
    rintro _ m1 ⟨rfl, hg, hm1⟩
    obtain ⟨h1, h2, -⟩ := neg_sound hd rfl (ρ := ρ) hg h.2 m1
    exact ⟨_, _, h1, by simp only [ev], by simpa only [ev] using h2, hm1⟩
  | .binop op k a b, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (asIntOf k v1) >>= fun x =>
      evalRv ctx env f b >>= fun v2 => act (binopVal ctx op k x v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro _ m1 ⟨rfl, ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = (ev F E S a).val ∧ m' = m1)
      (bin_left h.2.2 m1) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.andThen (ev_sound b hm1 h.2.1) ?_
    rintro _ m2 ⟨rfl, hb, hm2⟩
    obtain ⟨h1, h2, -⟩ := bin_sound hd rfl (ρ := ρ) ha hb h.2.2 m2
    exact ⟨_, _, h1, by simp only [ev], by simpa only [ev] using h2, hm2⟩
  | .cmp op k a b, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (asIntOf k v1) >>= fun x =>
      evalRv ctx env f b >>= fun v2 => act (cmpVal op k x v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro _ m1 ⟨rfl, ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = (ev F E S a).val ∧ m' = m1)
      (cmp_left h.2.2 m1) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.andThen (ev_sound b hm1 h.2.1) ?_
    rintro _ m2 ⟨rfl, hb, hm2⟩
    obtain ⟨h1, h2, -⟩ := cmp_sound (ρ := ρ) (n := S.H.length) h.2.2 m2
    exact ⟨_, _, h1, by simp only [ev], by simpa only [ev] using h2, hm2⟩
  | .cast s t a, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v => act (castVal ctx t v))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ev_sound a hm h.1) ?_
    rintro _ m1 ⟨rfl, hg, hm1⟩
    obtain ⟨h1, h2, -⟩ := cast_sound hd rfl (ρ := ρ) hg h.2 m1
    exact ⟨_, _, h1, by simp only [ev], by simpa only [ev] using h2, hm1⟩
  | .logAnd a b, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (truth v1) >>= fun c =>
      if c then evalRv ctx env f b >>= fun v2 => act (truthVal v2) else pure (intVal false))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro _ m1 ⟨rfl, ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F E S a).truth ∧ m' = m1)
      (truth_sound h.2.1 m1) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    by_cases ht : (ev F E S a).truth
    · simp only [ht, decide_true, ite_true]
      refine Run.andThen (ev_sound b hm1 (h.2.2 ht).1) ?_
      rintro _ m2 ⟨rfl, hb, hm2⟩
      refine ⟨_, _, by simp only [truthVal, bind, StateT.bind, Except.bind,
        truth_sound (h.2.2 ht).2 m2, pure, StateT.pure, Except.pure]; rfl, ?_, ofProp_good _ _, hm2⟩
      rw [intVal_ofProp ρ]; simp only [ev, ht, true_and]
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      refine Run.pure ⟨?_, ofProp_good _ _, hm1⟩
      rw [show false = decide False from rfl, intVal_ofProp ρ]; simp only [ev, ht, false_and]
  | .logOr a b, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (truth v1) >>= fun c =>
      if c then pure (intVal true) else evalRv ctx env f b >>= fun v2 => act (truthVal v2))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro _ m1 ⟨rfl, ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F E S a).truth ∧ m' = m1)
      (truth_sound h.2.1 m1) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    by_cases ht : (ev F E S a).truth
    · simp only [ht, decide_true, ite_true]
      refine Run.pure ⟨?_, ofProp_good _ _, hm1⟩
      rw [show true = decide True from rfl, intVal_ofProp ρ]; simp only [ev, ht, true_or]
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      refine Run.andThen (ev_sound b hm1 (h.2.2 ht).1) ?_
      rintro _ m2 ⟨rfl, hb, hm2⟩
      refine ⟨_, _, by simp only [truthVal, bind, StateT.bind, Except.bind,
        truth_sound (h.2.2 ht).2 m2, pure, StateT.pure, Except.pure]; rfl, ?_, ofProp_good _ _, hm2⟩
      rw [intVal_ofProp ρ]; simp only [ev, ht, false_or]
  | .cond c a b, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f c >>= fun v => act (truth v) >>= fun t =>
      evalRv ctx env f (if t then a else b)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound c hm h.1) ?_
    rintro _ m1 ⟨rfl, ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F E S c).truth ∧ m' = m1)
      (truth_sound h.2.1 m1) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [ev, sel_eq]
    by_cases ht : (ev F E S c).truth
    · simp only [ht, decide_true, ite_true]
      exact ev_sound a hm1 (h.2.2.1 ht)
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      exact ev_sound b hm1 (h.2.2.2 ht)
  | .call t f args, m, hm, h => by
    obtain ⟨g, s, rfl, hs, rfl, h1, h2, h3⟩ := ok_call h
    rw [h3]
    obtain ⟨p, hp, hc⟩ := hF.p g s hs
    refine Run.succ (d := fun f => evalRv ctx env f (.funcAddr g) >>= fun fv =>
      evalArgs ctx env f args >>= fun vs => callFun ctx f s.ty fv vs) (fun f => by rw [evalRv]) ?_
    refine Run.bind (P := fun v m' => v = .ptr p ∧ m' = m) ?_ ?_
    · exact Run.succ (d := fun _ => act (funcVal ctx g)) (fun f => by rw [evalRv])
        (Run.act (by simp only [funcVal, hp]; rfl) ⟨rfl, rfl⟩)
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.bind (evs_sound args hm h1) ?_
    rintro _ m1 ⟨rfl, hg, hm1⟩
    exact hc m0 fr ρ S.H m1 hm1 _ h2 hg
  | .nullPtr _, _, _, h | .var _, _, _, h | .deref _, _, _, h | .member .., _, _, h
  | .decay _, _, _, h | .funcAddr _, _, _, h | .lnot _, _, _, h | .ptrCmp .., _, _, h
  | .ptrAdd .., _, _, h | .ptrDiff .., _, _, h | .assign .., _, _, h | .assignOp .., _, _, h
  | .ptrAssignAdd .., _, _, h | .vload .., _, _, h | .vstore .., _, _, h | .comma .., _, _, h => by
    simp only [ok] at h
theorem evs_sound : ∀ (es : List Expr) {m : Mem}, Rep ctx m0 fr ρ S.H m → oks F E S es →
    Run (fun f => evalArgs ctx env f es) m fun rs m' =>
      rs = (evs F E S es).map (conc ρ) ∧ (∀ v ∈ evs F E S es, v.good S.H.length) ∧
        Rep ctx m0 fr ρ S.H m'
  | [], m, hm, _ =>
    Run.succ (d := fun _ => pure []) (fun f => by rw [evalArgs])
      (Run.pure ⟨by simp [evs], by simp [evs], hm⟩)
  | e :: es, m, hm, h => by
    simp only [oks] at h
    refine Run.succ (d := fun f => evalRv ctx env f e >>= fun v => evalArgs ctx env f es >>= fun vs =>
      pure (v :: vs)) (fun f => by rw [evalArgs]) ?_
    refine Run.bind (ev_sound e hm h.1) ?_
    rintro _ m1 ⟨rfl, hg, hm1⟩
    refine Run.bind (evs_sound es hm1 h.2) ?_
    rintro _ m2 ⟨rfl, hg', hm2⟩
    refine Run.pure ⟨by simp [evs], ?_, hm2⟩
    intro v hv
    simp only [evs, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hg
    · exact hg' v hv
end

/-- What an evaluation that `Q` describes leaves: the value and the
objects. -/
def Post (ctx : Ctx Stmt) (m0 : Mem) (fr : Nat) (ρ : List Pointer) (S : St) (Q : V → St → Prop)
    (r : Value) (m' : Mem) : Prop :=
  ∃ v S', r = conc ρ v ∧ v.good S.H.length ∧ S'.O.length = S.O.length ∧
    S'.L.length = S.L.length ∧ Rep ctx m0 fr ρ S'.H m' ∧ Q v S'

theorem wpX_pure {Q : V → St → Prop} {e : Expr} {m : Mem} (hm : Rep ctx m0 fr ρ S.H m)
    (h : ok F E S e ∧ Q (ev F E S e) S) :
    Run (fun f => evalRv ctx env f e) m (Post ctx m0 fr ρ S Q) :=
  (ev_sound hF hd hE e hm h.1).mono fun _ _ ⟨h1, h2, h3⟩ => ⟨_, S, h1, h2, rfl, rfl, h3, h.2⟩

omit hF hE in
/-- Storing a value (§6.5.16.1p2). -/
theorem set_sound {S : St} {m : Mem} (hm : Rep ctx m0 fr ρ S.H m) {i : Nat} {t : CType} {v : V}
    (hg : v.good S.H.length) (h : okSet S i t v) :
    ∃ m', storeVal ctx t (ρ.getD i .null) (conc ρ v) m = .ok ((), m') ∧
      Rep ctx m0 fr ρ (S.set i ⟨t, some v⟩).H m' ∧ v.good i ∧ v.hasTy t ∧ i < S.H.length := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c, hc, hct⟩ := Option.map_eq_some_iff.1 h1
  rw [St.get?_eq] at hc
  subst hct
  have hg' : v.good i := by cases v <;> first | exact hg | exact h3
  obtain ⟨m', e1, e2⟩ := hm.storeVal hd hc h2 hg'
  exact ⟨m', e1, by rw [St.set_H]; exact e2, hg', h2, (List.getElem?_eq_some_iff.1 hc).1⟩

/-- An expression evaluated as a statement does what `wpX` says. -/
theorem wpX_sound : ∀ (e : Expr) {Q : V → St → Prop} {m : Mem}, Rep ctx m0 fr ρ S.H m →
    wpX F E S Q e → Run (fun f => evalRv ctx env f e) m (Post ctx m0 fr ρ S Q)
  | .assign t l r, Q, m, hm, h => by
    simp only [wpX] at h
    split at h
    · rename_i i hi
      refine Run.succ (d := fun f => evalLv ctx env f l >>= fun p => evalRv ctx env f r >>= fun v =>
        act (assignVal ctx t p v)) (fun f => by rw [evalRv]) ?_
      refine Run.bind (lvI_sound hd hE hm hi) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine Run.andThen (wpX_sound r hm h) ?_
      rintro _ m1 ⟨v, S', rfl, hg, hO, hL, hm1, hs, hQ⟩
      have hlen : S'.H.length = S.H.length := by rw [St.H_length, St.H_length, hO, hL]
      obtain ⟨m2, e1, e2, e3, e4, e5⟩ := set_sound hd hm1 (hlen ▸ hg) hs
      have hget : (S'.set i ⟨t, some v⟩).H[i]? = some ⟨t, some v⟩ := by
        rw [St.set_H, List.getElem?_set_self e5]
      obtain ⟨e6, -, -⟩ := e2.loadVal hd hget
      refine ⟨conc ρ v, m2, by simp only [assignVal, bind, StateT.bind, Except.bind, e1, e6], ?_⟩
      exact ⟨v, _, rfl, hg, by rw [St.set_O, hO], by rw [St.set_L, hL], e2, hQ⟩
    · exact h.elim
  | .assignOp lk op ck post l r, Q, m, hm, h => by
    simp only [wpX] at h
    split at h
    · rename_i i hi
      obtain ⟨rfl, hr, hok, hb, ht, hQ⟩ := h
      refine Run.succ (d := fun f => evalLv ctx env f l >>= fun p => evalRv ctx env f r >>=
        fun v => act (loadVal ctx (.int lk) p) >>= fun o => act (assignOpVal ctx lk op lk post p o v))
        (fun f => by rw [evalRv]) ?_
      refine Run.bind (lvI_sound hd hE hm hi) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine Run.bind (ev_sound hF hd hE r hm hok) ?_
      rintro _ m1 ⟨rfl, hg, hm1⟩
      obtain ⟨h1, h2, h3, h4⟩ := readV_sound hd hm1 hr
      generalize hold : (readV S (.int lk) (some i)).2 = old at h1 h2 h3 hb ht hQ
      have hnum : conc ρ old = .int lk old.val ∧
          ctx.dm.convert lk old.val = old.val := by
        cases old <;> cases lk <;> first
          | exact h3.elim
          | exact ⟨rfl, conv_int hd h2⟩
          | exact ⟨rfl, conv_uint hd h2⟩
          | exact ⟨rfl, conv_llong hd h2⟩
          | exact ⟨rfl, conv_ullong hd h2⟩
      obtain ⟨n2, n3⟩ := hnum
      refine Run.andThen (Run.act (P := fun o m'' => o = conc ρ old ∧ m'' = m1) (m' := m1)
        h1 ⟨rfl, rfl⟩) ?_
      rintro _ m1 ⟨rfl, rfl⟩
      obtain ⟨b1, b2, b3⟩ := bin_sound hd rfl (ρ := ρ) (h2.mono (Nat.le_of_lt h4)) hg hb m1
      generalize hnew : (V.bin op lk old (ev F E S r)).2 = new at *
      have hset : okSet S i (.int lk) new := by
        refine ⟨?_, ht, by cases new <;> first | trivial | exact b3.elim⟩
        unfold readV at hr
        simp only at hr
        split at hr
        · rename_i t' v hc
          simp only at hr; subst hr
          rw [hc]; rfl
        · exact hr.elim
      obtain ⟨m2, e1, e2, e3, e4, e5⟩ := set_sound hd hm1 b2 hset
      have hnew' : conc ρ new = .int lk new.val ∧ ctx.dm.convert lk new.val = new.val := by
        cases new <;> cases lk <;> first
          | exact ht.elim
          | exact ⟨rfl, conv_int hd b2⟩
          | exact ⟨rfl, conv_uint hd b2⟩
          | exact ⟨rfl, conv_llong hd b2⟩
          | exact ⟨rfl, conv_ullong hd b2⟩
      obtain ⟨k1, k2⟩ := hnew'
      refine ⟨if post then conc ρ old else conc ρ new, m2, ?_, ?_⟩
      · unfold binopVal at b1
        unfold assignOpVal
        rw [n2, show opLeft ctx.dm lk (.int lk old.val) = pure old.val from by
          show pure (ctx.dm.convert lk old.val) = _; rw [n3]]
        simp only [bind, StateT.bind, Except.bind] at b1 ⊢
        split at b1
        · cases b1
        rename_i x hx
        split at b1
        · cases b1
        rename_i y hy
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, k1,
          Value.int.injEq, true_and] at b1 ⊢
        rw [hx]
        dsimp only
        rw [hy]
        simp only [b1.1, b1.2, k2]
        rw [← k1, e1]
      · refine ⟨if post then old else new, _, by cases post <;> rfl, ?_, by rw [St.set_O],
          by rw [St.set_L], e2, hQ⟩
        cases post
        · exact b2
        · exact h2.mono (Nat.le_of_lt h4)
    · exact h.elim
  | .call t f args, Q, m, hm, h => by
    cases f with
    | funcAddr g =>
      simp only [wpX] at h
      split at h
      · rename_i s hs
        obtain ⟨rfl, h1, h2, hQ⟩ := h
        obtain ⟨p, hp, hc⟩ := hF.e g s hs
        refine Run.succ (d := fun f => evalRv ctx env f (.funcAddr g) >>= fun fv =>
          evalArgs ctx env f args >>= fun vs => callFun ctx f s.ty fv vs) (fun f => by rw [evalRv]) ?_
        refine Run.bind (P := fun v m' => v = .ptr p ∧ m' = m) ?_ ?_
        · exact Run.succ (d := fun _ => act (funcVal ctx g)) (fun f => by rw [evalRv])
            (Run.act (by simp only [funcVal, hp]; rfl) ⟨rfl, rfl⟩)
        rintro _ _ ⟨rfl, rfl⟩
        refine Run.bind (evs_sound hF hd hE args hm h1) ?_
        rintro _ m1 ⟨rfl, hg, hm1⟩
        refine (hc m0 fr ρ S.H m1 hm1 _ h2 hg).mono ?_
        rintro _ m2 ⟨rfl, g1, g2⟩
        have hlen : (s.out (evs F E S args) S.H).2.length = S.O.length + S.L.length := by
          rw [← g2.len, hm1.len, St.H_length]
        refine ⟨_, _, rfl, g1, ?_, ?_, ?_, hQ⟩
        · simp only [List.length_take]; omega
        · simp only [List.length_drop]; omega
        · simp only [St.H, List.take_append_drop]; exact g2
      · exact wpX_pure hF hd hE hm h
    | _ => simp only [wpX, ok, false_and] at h
  | .logAnd a b, Q, m, hm, h => by
    simp only [wpX] at h
    rcases h with h | ⟨hok, hn, h1, h2⟩
    · exact wpX_pure hF hd hE hm h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (truth v1) >>= fun c =>
      if c then evalRv ctx env f b >>= fun v2 => act (truthVal v2) else pure (intVal false))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound hF hd hE a hm hok) ?_
    rintro _ m1 ⟨rfl, ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F E S a).truth ∧ m' = m1)
      (truth_sound hn m1) ⟨rfl, rfl⟩) ?_
    rintro _ m1 ⟨rfl, rfl⟩
    by_cases ht : (ev F E S a).truth
    · simp only [ht, decide_true, ite_true]
      refine Run.andThen (wpX_sound b hm1 (h1 ht)) ?_
      rintro _ m2 ⟨v, S', rfl, hg, hO, hL, hm2, hnv, hQ⟩
      refine ⟨conc ρ (ofProp v.truth), m2, ?_, _, S', rfl, ofProp_good _ _, hO, hL, hm2, hQ⟩
      simp only [truthVal, bind, StateT.bind, Except.bind, truth_sound hnv m2, pure, StateT.pure,
        Except.pure]
      rw [intVal_ofProp ρ]
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      exact Run.pure ⟨.i32 0, S, rfl, by simp [V.good, inI32], rfl, rfl, hm1, h2 ht⟩
  | .intConst .., _, _, hm, h | .nullPtr _, _, _, hm, h | .var _, _, _, hm, h
  | .deref _, _, _, hm, h | .member .., _, _, hm, h | .load .., _, _, hm, h
  | .addrOf _, _, _, hm, h | .decay _, _, _, hm, h | .funcAddr _, _, _, hm, h
  | .unop .., _, _, hm, h | .lnot _, _, _, hm, h | .binop .., _, _, hm, h
  | .cmp .., _, _, hm, h | .ptrCmp .., _, _, hm, h | .ptrAdd .., _, _, hm, h
  | .ptrDiff .., _, _, hm, h | .cast .., _, _, hm, h
  | .logOr .., _, _, hm, h | .cond .., _, _, hm, h | .ptrAssignAdd .., _, _, hm, h
  | .vload .., _, _, hm, h | .vstore .., _, _, hm, h | .comma .., _, _, hm, h => by
    simp only [wpX] at h
    exact wpX_pure hF hd hE hm h

end expr

/-! ## Statements -/

/-- How the interpreter says that a statement ended. -/
def concE (ρ : List Pointer) : End → Outcome
  | .norm => .normal
  | .ret v => .ret (some (conc ρ v))

/-- What an execution that `Q` describes leaves. -/
def PostS (ctx : Ctx Stmt) (m0 : Mem) (fr : Nat) (ρ : List Pointer) (S : St) (Q : End → St → Prop)
    (r : Outcome) (m' : Mem) : Prop :=
  ∃ o S', r = concE ρ o ∧ (∀ v, o = .ret v → v.flat ∧ v.good S.H.length) ∧
    S'.O.length = S.O.length ∧ S'.L.length = S.L.length ∧ Rep ctx m0 fr ρ S'.H m' ∧ Q o S'

/-- The handler of `goto` has nothing to do: no function has one. -/
theorem run_stmt {env : Env} {s : Stmt} {d : Nat → M Outcome} {m m0 : Mem} {fr : Nat}
    {ρ : List Pointer} {S : St} {Q : End → St → Prop}
    (h : ∀ f, execStmt ctx env (f + 1) s none = d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env f s (some (.named l)) else pure o
      | o => pure o) (hd : Run d m (PostS ctx m0 fr ρ S Q)) :
    Run (fun f => execStmt ctx env f s none) m (PostS ctx m0 fr ρ S Q) := by
  refine Run.succ (d := fun f => d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env f s (some (.named l)) else pure o
      | o => pure o) h ?_
  refine Run.bind hd ?_
  rintro r m' ⟨o, S', rfl, h2⟩
  cases o <;> exact Run.pure ⟨_, S', rfl, h2⟩

/-- A step of the allocation of the objects of a block. -/
def allocStep' (ctx : Ctx Stmt) : Env × List AllocId → Ident × CType → Act (Env × List AllocId) :=
  fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    let (id, base) ← allocObject s a (freshBytes t s)
    return ((x, ⟨.alloc id, base⟩) :: env, id :: ids)

/-- The objects of a block are allocated, or there is no room
(§6.2.4p6). -/
theorem allocs_sound {m0 : Mem} {fr nO : Nat} :
    ∀ (ds : List (Ident × CType)) (env : Env) (ids : List AllocId) (E : Names) (n : Nat)
      (ρ : List Pointer) (H : List Cell) (m : Mem),
    Rep ctx m0 fr ρ H m → (∀ d ∈ ds, Sized ctx d.2) → EnvOk env ρ E nO → H.length = nO + n →
    ds.foldlM (allocStep' ctx) (env, ids) m = .error .outOfMemory ∨
    ∃ env' ids' ps m', ds.foldlM (allocStep' ctx) (env, ids) m = .ok ((env', ids' ++ ids), m') ∧
      Rep ctx m0 fr (ρ ++ ps) (H ++ ds.map fun d => ⟨d.2, none⟩) m' ∧
      EnvOk env' (ρ ++ ps) (binds n ds E) nO ∧ ps.length = ds.length ∧
      ids'.map Provenance.alloc = (ps.map (·.prov)).reverse
  | [], env, ids, E, n, ρ, H, m, hm, _, hE, _ =>
    .inr ⟨env, [], [], m, rfl, by simpa using hm, by simpa [binds] using hE, rfl, rfl⟩
  | (x, t) :: ds, env, ids, E, n, ρ, H, m, hm, ht, hE, hn => by
    obtain ⟨s, hs, h0, h16, hld⟩ := ht (x, t) List.mem_cons_self
    simp only [List.foldlM_cons, allocStep', bind, StateT.bind, Except.bind, sizeAlignOf, hs, pure,
      StateT.pure, Except.pure]
    rcases hm.alloc hs h0 h16 hld (freshBytes t s) with h | ⟨id, b, m1, h, hm1⟩
    · left; rw [h]
    · rw [h]
      simp only
      have hlen := hm.len
      have hE1 : EnvOk ((x, ⟨.alloc id, b⟩) :: env) (ρ ++ [⟨.alloc id, b⟩]) ((x, n) :: E) nO := by
        intro y i hy
        by_cases hxy : y = x
        · subst hxy
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy
          subst hy
          refine ⟨⟨.alloc id, b⟩, by simp, ?_⟩
          rw [← hn, ← hlen]; simp
        · have : (y == x) = false := by simpa using hxy
          simp only [List.lookup_cons, this] at hy ⊢
          obtain ⟨p, h1, h2⟩ := hE y i hy
          exact ⟨p, h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2⟩
      rcases allocs_sound ds _ (id :: ids) _ (n + 1) _ _ m1 hm1
          (fun d hd => ht d (List.mem_cons_of_mem _ hd)) hE1
          (by simp only [List.length_append, List.length_singleton]; omega) with h' | ⟨env', ids', ps, m', g1, g2, g3, g4, g5⟩
      · left; exact h'
      · right
        refine ⟨env', ids' ++ [id], ⟨.alloc id, b⟩ :: ps, m', ?_, ?_, ?_, by simp [g4], by simp [g5]⟩
        · rw [List.append_assoc]; exact g1
        · simpa using g2
        · simpa [binds] using g3

/-- The lifetimes of the objects of a block end (§6.2.4p2). -/
theorem kills_sound {m0 : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell} :
    ∀ (ids : List AllocId) (ps : List Pointer) (cs : List Cell) (m : Mem),
    Rep ctx m0 fr (ρ ++ ps) (H ++ cs) m → ps.length = cs.length →
    ids.map Provenance.alloc = (ps.map (·.prov)).reverse →
    Rep ctx m0 fr ρ H (ids.foldl Mem.kill m)
  | [], ps, cs, m, hm, hl, hi => by
    have : ps = [] := by simpa using hi.symm
    subst this
    have : cs = [] := by simpa using hl.symm
    subst this
    simpa using hm
  | id :: ids, ps, cs, m, hm, hl, hi => by
    rcases List.eq_nil_or_concat ps with rfl | ⟨ps', p, rfl⟩
    · simp at hi
    rcases List.eq_nil_or_concat cs with rfl | ⟨cs', c, rfl⟩
    · simp at hl
    simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons.injEq] at hi
    simp only [List.concat_eq_append, ← List.append_assoc] at hm
    exact kills_sound ids ps' cs' _ (hm.kill hi.1.symm) (by simpa using hl) hi.2

section stmt

variable {F : Fns} (hF : FnsOk ctx F) (hd : DmOk ctx.dm) {m0 : Mem} {fr : Nat}
include hF hd

/-- A statement does what `wp` says. -/
theorem wp_sound : ∀ (s : Stmt) {ρ : List Pointer} {env : Env} {E : Names} {S : St}
    {Q : End → St → Prop} {m : Mem}, EnvOk env ρ E S.O.length → Rep ctx m0 fr ρ S.H m →
    wp F s E S Q → Run (fun f => execStmt ctx env f s none) m (PostS ctx m0 fr ρ S Q)
  | .skip, ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun _ => pure .normal) (fun f => by rw [execStmt.eq_def]; rfl) ?_
    exact Run.pure ⟨.norm, S, rfl, nofun, rfl, rfl, hm, h⟩
  | .expr e, ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun f => evalRv ctx env f e >>= fun _ => pure .normal)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    refine Run.bind (wpX_sound hF hd hE e hm h) ?_
    rintro _ m1 ⟨v, S', rfl, hg, hO, hL, hm1, hQ⟩
    exact Run.pure ⟨.norm, S', rfl, nofun, hO, hL, hm1, hQ⟩
  | .seq a b, ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun f => execStmt ctx env f a none >>= fun o =>
      match o with
      | .normal => execStmt ctx env f b none
      | o => pure o) (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    refine Run.bind (wp_sound a hE hm h) ?_
    rintro _ m1 ⟨o, S', rfl, hg, hO, hL, hm1, hQ⟩
    cases o with
    | norm =>
      refine (wp_sound b (hO ▸ hE) hm1 hQ).mono ?_
      rintro _ m2 ⟨o, S'', rfl, hg', hO', hL', hm2, hQ'⟩
      refine ⟨o, S'', rfl, fun v hv => ?_, hO'.trans hO, hL'.trans hL, hm2, hQ'⟩
      have := hg' v hv
      rwa [St.H_length, hO, hL, ← St.H_length] at this
    | ret v => exact Run.pure ⟨.ret v, S', rfl, hg, hO, hL, hm1, hQ⟩
  | .ite c a b, ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun f => evalRv ctx env f c >>= fun v => act (truth v) >>= fun t =>
      execStmt ctx env f (if t then a else b) none) (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    refine Run.bind (wpX_sound hF hd hE c hm h) ?_
    rintro _ m1 ⟨v, S', rfl, hg, hO, hL, hm1, hn, h1, h2⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide v.truth ∧ m' = m1)
      (truth_sound hn m1) ⟨rfl, rfl⟩) ?_
    rintro _ m1 ⟨rfl, rfl⟩
    have key : ∀ (s : Stmt), Run (fun f => execStmt ctx env f s none) m1 (PostS ctx m0 fr ρ S' Q) →
        Run (fun f => execStmt ctx env f s none) m1 (PostS ctx m0 fr ρ S Q) := fun s hs => hs.mono (by
      rintro _ m2 ⟨o, S'', rfl, hg', hO', hL', hm2, hQ'⟩
      refine ⟨o, S'', rfl, fun v hv => ?_, hO'.trans hO, hL'.trans hL, hm2, hQ'⟩
      have := hg' v hv
      rwa [St.H_length, hO, hL, ← St.H_length] at this)
    by_cases ht : v.truth
    · simp only [ht, decide_true, ite_true]
      exact key a (wp_sound a (hO ▸ hE) hm1 (h1 ht))
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      exact key b (wp_sound b (hO ▸ hE) hm1 (h2 ht))
  | .return (some e), ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun f => evalRv ctx env f e >>= fun v => pure (.ret (some v)))
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    refine Run.bind (wpX_sound hF hd hE e hm h) ?_
    rintro _ m1 ⟨v, S', rfl, hg, hO, hL, hm1, hn, hQ⟩
    exact Run.pure ⟨.ret v, S', rfl, fun w hw => by cases hw; exact ⟨hn, hg⟩, hO, hL, hm1, hQ⟩
  | .block ds b, ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun f => act (allocObjects ctx env ds) >>= fun r =>
      execStmt ctx r.1 f b none >>= fun o => act (killAll r.2) >>= fun _ => pure o)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    obtain ⟨hds, h⟩ := h
    have e0 : allocObjects ctx env ds = ds.foldlM (allocStep' ctx) (env, []) := rfl
    rcases allocs_sound (nO := S.O.length) ds env [] E S.L.length ρ S.H m hm
        (fun d hd' => okTy_size hd (List.all_eq_true.1 hds d hd')) hE
        (by rw [St.H_length]) with h' | ⟨env', ids, ps, m1, g1, g2, g3, g4, g5⟩
    · refine Run.bind (P := fun _ _ => False) (Run.actOom (by rw [e0]; exact h')) ?_
      intro _ _ hf; exact hf.elim
    refine Run.bind (Run.act (P := fun r m' => r = (env', ids) ∧ m' = m1)
      (by rw [e0, g1, List.append_nil]) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    have hH : S.H ++ (ds.map fun d => (⟨d.2, none⟩ : Cell)) =
        St.H { S with L := S.L ++ ds.map fun d => ⟨d.2, none⟩ } := by simp [St.H]
    rw [hH] at g2
    refine Run.bind (wp_sound b (S := { S with L := S.L ++ ds.map fun d => ⟨d.2, none⟩ }) g3 g2 h) ?_
    rintro _ m2 ⟨o, S', rfl, hg, hO, hL, hm2, hQ⟩
    simp only at hO hL
    have hsp : S'.H = St.H { S' with L := S'.L.take S.L.length } ++ S'.L.drop S.L.length := by
      simp only [St.H, List.append_assoc, List.take_append_drop]
    rw [hsp] at hm2
    simp only [List.length_append, List.length_map] at hL
    have hk := kills_sound ids ps _ m2 hm2 (by simp only [List.length_drop]; omega) g5
    refine Run.bind (Run.act (P := fun _ m' => m' = ids.foldl Mem.kill m2)
      (x := killAll ids) (a := ()) rfl rfl) ?_
    rintro _ _ rfl
    refine Run.pure ⟨o, { S' with L := S'.L.take S.L.length }, ?_,
      fun v hv => ⟨(hg v hv).1, (hg v hv).2.flat (hg v hv).1⟩, hO, ?_, hk, hQ⟩
    · cases o with
      | norm => rfl
      | ret v => simp only [concE]; rw [conc_flat (hg v rfl).1]
    · simp only [List.length_take]; omega
  | .uninit x t, ρ, env, E, S, Q, m, hE, hm, h => by
    refine run_stmt (d := fun _ => act (uninitVar ctx env x t) >>= fun _ => pure .normal)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    split at h
    · rename_i i hi
      obtain ⟨h1, hQ⟩ := h
      obtain ⟨c, hc, hct⟩ := Option.map_eq_some_iff.1 h1
      subst hct
      have hc' : S.H[S.O.length + i]? = some c := by
        unfold St.H; rw [List.getElem?_append_right (by omega), ← hc]; congr 1; omega
      obtain ⟨p, hp, hpi⟩ := hE x i hi
      obtain ⟨p', id, a, e1, -, -, -, -, -, e2⟩ := hm.cells _ c hc'
      obtain ⟨s, hs, h0, -⟩ := e2.size
      obtain ⟨m', g1, g2⟩ := hm.storeBytes (c' := ⟨c.ty, none⟩) (bs := staleBytes c.ty s)
        hc' rfl hs (by simp [staleBytes]) (fun v hv => by cases hv)
      have hpp : ρ.getD (S.O.length + i) .null = p := by rw [List.getD_eq_getElem?_getD, hpi]; rfl
      rw [hpp] at g1
      refine Run.bind (Run.act (P := fun _ m1 => m1 = m') (a := ()) ?_ rfl) ?_
      · simp only [uninitVar, uninitAt, lookupVar, hp, sizeAlignOf, hs, bind, StateT.bind, Except.bind,
          pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, set,
          StateT.set, MonadStateOf.set, HOrElse.hOrElse, OrElse.orElse, Option.orElse, g1]
      rintro _ _ rfl
      refine Run.pure ⟨.norm, { S with L := S.L.set i ⟨c.ty, none⟩ }, rfl, nofun, rfl, by simp, ?_, hQ⟩
      have : (S.O ++ S.L).set (S.O.length + i) ⟨c.ty, none⟩ = S.O ++ S.L.set i ⟨c.ty, none⟩ := by
        rw [List.set_append_right _ _ (by omega)]; congr 2; omega
      simp only [St.H] at g2 ⊢
      rw [this] at g2; exact g2
    · exact h.elim
  | .for (some c) (some st) b, ρ, env, E, S, Q, m, hE, hm, h => by
    simp only [wp] at h
    obtain ⟨I, n, hI, hstep⟩ := h
    have step : ∀ n (S : St) (m : Mem), EnvOk env ρ E S.O.length → Rep ctx m0 fr ρ S.H m → I n S →
        (∀ k (S : St) (m : Mem), n = k + 1 → EnvOk env ρ E S.O.length → Rep ctx m0 fr ρ S.H m → I k S →
          Run (fun f => execStmt ctx env f (.for (some c) (some st) b) none) m (PostS ctx m0 fr ρ S Q)) →
        Run (fun f => execStmt ctx env f (.for (some c) (some st) b) none) m (PostS ctx m0 fr ρ S Q) := by
      intro n S m hE hm hI ih
      refine run_stmt (d := fun f => evalRv ctx env f c >>= fun v => act (truth v) >>= fun t =>
        if t then execStmt ctx env f b none >>= fun o =>
          match o with
          | .normal | .cont => evalRv ctx env f st >>= fun _ =>
              execStmt ctx env f (.for (some c) (some st) b) none
          | .brk => pure .normal
          | o => pure o
        else pure .normal) (fun f => by rw [execStmt.eq_def]; rfl) ?_
      obtain ⟨hc, hn, h1, h2⟩ := hstep _ S hI
      refine Run.bind (ev_sound hF hd hE c hm hc) ?_
      rintro _ m1 ⟨rfl, hg, hm1⟩
      refine Run.bind (Run.act (P := fun x m' => x = decide (ev F E S c).truth ∧ m' = m1)
        (truth_sound hn m1) ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      by_cases ht : (ev F E S c).truth
      · simp only [ht, decide_true, ite_true]
        obtain ⟨k, hk, hb⟩ := h1 ht
        refine Run.bind (wp_sound b hE hm1 hb) ?_
        rintro _ m2 ⟨o, S', rfl, -, hO, hL, hm2, rfl, hQ⟩
        have hE' : EnvOk env ρ E S'.O.length := hO ▸ hE
        refine Run.bind (wpX_sound hF hd hE' st hm2 hQ) ?_
        rintro _ m3 ⟨v, S'', rfl, -, hO', hL', hm3, hQ'⟩
        have hE'' : EnvOk env ρ E S''.O.length := hO' ▸ hE'
        refine (ih k S'' m3 hk hE'' hm3 hQ').mono ?_
        rintro _ m4 ⟨o, S3, rfl, hg', hO3, hL3, hm4, hQ4⟩
        refine ⟨o, S3, rfl, fun v hv => ?_, by omega, by omega, hm4, hQ4⟩
        have := hg' v hv
        rwa [St.H_length, hO', hL', hO, hL, ← St.H_length] at this
      · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
        exact Run.pure ⟨.norm, S, rfl, nofun, rfl, rfl, hm1, h2 ht⟩
    induction n generalizing S m with
    | zero => exact step 0 S m hE hm hI (fun k _ _ hk => by omega)
    | succ n ih =>
      refine step (n + 1) S m hE hm hI (fun k S m hk hE hm hI => ?_)
      obtain rfl : n = k := by omega
      exact ih _ _ hE hm hI
  | .while .., _, _, _, _, _, _, _, _, h | .doWhile .., _, _, _, _, _, _, _, _, h
  | .break, _, _, _, _, _, _, _, _, h | .continue, _, _, _, _, _, _, _, _, h
  | .return none, _, _, _, _, _, _, _, _, h | .labeled .., _, _, _, _, _, _, _, _, h
  | .switch .., _, _, _, _, _, _, _, _, h | .goto _, _, _, _, _, _, _, _, _, h
  | .for none _ _, _, _, _, _, _, _, _, _, h | .for (some _) none _, _, _, _, _, _, _, _, _, h => by
    simp only [wp] at h

/-! ## Calls -/

omit hF hd in
theorem binds_lookup : ∀ (ds : List (Ident × CType)) (n : Nat) (E : Names),
    (ds.map (·.1)).Nodup → ∀ j d, ds[j]? = some d → (binds n ds E).lookup d.1 = some (n + j)
  | [], _, _, _, _, _, h => by simp at h
  | (x, t) :: ds, n, E, hn, j, d, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [binds]
      have : ∀ (ds : List (Ident × CType)) (n : Nat) (E : Names), x ∉ ds.map (·.1) →
          (binds n ds E).lookup x = E.lookup x := by
        intro ds
        induction ds with
        | nil => intros; rfl
        | cons d ds ih =>
          intro n E hx
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          obtain ⟨y, t⟩ := d
          simp only [binds]
          rw [ih _ _ hx.2]
          have : (x == y) = false := by simpa using hx.1
          simp only [List.lookup_cons, this]
      rw [this ds _ _ hn.1]
      simp
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp only [binds]
      rw [binds_lookup ds (n + 1) _ hn.2 j d h]
      congr 1; omega

omit hF in
/-- The parameters get the values of the arguments (§6.9.1p10). -/
theorem args_sound {ρ : List Pointer} {env : Env} {O : List Cell} :
    ∀ (ds : List (Ident × CType)) (vs : List V) (done : List Cell) (m : Mem),
    Rep ctx m0 fr ρ (O ++ done ++ ds.map fun d => ⟨d.2, none⟩) m →
    argsOk vs (ds.map (·.2)) → (∀ v ∈ vs, v.good O.length) →
    (∀ j d, ds[j]? = some d → ∃ p, env.lookup d.1 = some p ∧ ρ[O.length + done.length + j]? = some p) →
    ∃ m', forIn (ds.zip (vs.map (conc ρ))) PUnit.unit (fun x _ =>
      match x with
      | ((x, t), v) =>
        match env.lookup x with
        | some p => do
          storeVal ctx t p v
          pure (ForInStep.yield PUnit.unit)
        | none => do
          stuck "parameter"
          pure (ForInStep.yield PUnit.unit) : _ → _ → Act _) m = .ok (PUnit.unit, m') ∧
      Rep ctx m0 fr ρ (O ++ done ++ cells ds vs) m'
  | [], [], done, m, hm, _, _, _ => ⟨m, rfl, by simpa [cells] using hm⟩
  | (x, t) :: ds, v :: vs, done, m, hm, ha, hg, hp => by
    simp only [List.map_cons, argsOk] at ha
    obtain ⟨p, h1, h2⟩ := hp 0 (x, t) rfl
    simp only [Nat.add_zero] at h2
    have hc : (O ++ done ++ ((x, t) :: ds).map fun d => (⟨d.2, none⟩ : Cell))[O.length + done.length]? =
        some ⟨t, none⟩ := by
      rw [List.getElem?_append_right (by simp)]; simp
    obtain ⟨m1, e1, e2⟩ := hm.storeVal hd hc ha.1 ((hg v List.mem_cons_self).mono (by omega))
    have hpp : ρ.getD (O.length + done.length) .null = p := by rw [List.getD_eq_getElem?_getD, h2]; rfl
    rw [hpp] at e1
    have hset : (O ++ done ++ ((x, t) :: ds).map fun d => (⟨d.2, none⟩ : Cell)).set
        (O.length + done.length) ⟨t, some v⟩ =
        O ++ (done ++ [⟨t, some v⟩]) ++ ds.map fun d => ⟨d.2, none⟩ := by
      rw [List.set_append_right _ _ (by simp)]; simp
    simp only at e2
    rw [hset] at e2
    obtain ⟨m', g1, g2⟩ := args_sound ds vs (done ++ [⟨t, some v⟩]) m1 e2 ha.2
      (fun w hw => hg w (List.mem_cons_of_mem _ hw)) (fun j d hj => by
        obtain ⟨q, q1, q2⟩ := hp (j + 1) d (by simpa using hj)
        refine ⟨q, q1, ?_⟩
        rw [← q2]; congr 1
        simp only [List.length_append, List.length_singleton]; omega)
    refine ⟨m', ?_, by simpa [cells] using g2⟩
    simp only [List.map_cons, List.zip_cons_cons, List.forIn_cons]
    simp only [bind, StateT.bind, Except.bind, pure] at g1 ⊢
    simp only [h1, StateT.bind, e1, StateT.pure]
    exact g1
  | [], _ :: _, _, _, _, ha, _, _ => ha.elim
  | _ :: _, [], _, _, _, ha, _, _ => ha.elim

omit hF hd in
theorem argsOk_length : ∀ {vs : List V} {ts : List CType}, argsOk vs ts → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [argsOk_length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

omit hF hd in
theorem cells_length : ∀ {ds : List (Ident × CType)} {vs : List V}, vs.length = ds.length →
    (cells ds vs).length = ds.length
  | [], [], _ => rfl
  | _ :: ds, _ :: vs, h => by simp [cells, cells_length (ds := ds) (vs := vs) (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- What a body of the function `fd` does that ends as `e`: the value of
the call is `r`, that of the `return` statement (§6.8.6.4p3), or none for a
function that returns `void` and reaches its `}` (§6.9.1p12). -/
def Ends (fd : FunDef) (e : End) (r : V) : Prop :=
  r.flat ∧ r.hasTy fd.ret ∧ (e = .ret r ∧ fd.ret ≠ .void ∨ e = .norm ∧ r = .void)

/-- A call finds the function, takes its frame and gives its parameters the
values of the arguments (§6.5.2.2p4, §6.9.1p10), or there is no room. -/
theorem call_enter {fd : FunDef} {g : Ident} {p : Pointer} {id : AllocId}
    (hp : ctx.funPtrs.lookup g = some p) (hid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (hpars : (fd.params.map (·.1)).Nodup)
    (hsz : ∀ d ∈ fd.params, Sized ctx d.2)
    {ρ : List Pointer} {O : List Cell} {m : Mem} (hm : Rep ctx m0 fr ρ O m)
    {args : List V} (ha : argsOk args (fd.params.map (·.2))) (hg : ∀ v ∈ args, v.good O.length) :
    enterFun ctx fd.type (.ptr p) (args.map (conc ρ)) m = .error .outOfMemory ∨
    ∃ env ids ps m3, enterFun ctx fd.type (.ptr p) (args.map (conc ρ)) m = .ok ((fd, env, ids), m3) ∧
      EnvOk env (ρ ++ ps) (binds 0 fd.params []) O.length ∧
      Rep ctx m0 (m.frames + ctx.platform.frame fd.name) (ρ ++ ps) (O ++ cells fd.params args) m3 ∧
      ps.length = fd.params.length ∧ ids.map Provenance.alloc = (ps.map (·.prov)).reverse := by
  have hal : args.length = fd.params.length := by simpa using argsOk_length ha
  -- the function is found, and its frame is taken
  obtain ⟨id', a, e1, e2, e3⟩ := hm.toBase.funs g p hp
  rw [hid] at e1; cases e1
  have hlk : lookupFun ctx p m = pushFrame ctx fd m >>= fun x => .ok (fd, x.2) := by
    simp only [lookupFun, hid, hf, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, e2, e3, beq_self_eq_true, ite_true, StateT.pure]
  by_cases hroom : ctx.platform.frameRoom < m.frames + ctx.platform.frame fd.name
  · left
    simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk]
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hroom, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  have hpush : pushFrame ctx fd m = .ok ((), { m with frames := m.frames + ctx.platform.frame fd.name }) := by
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hroom, set, StateT.set, MonadStateOf.set]
  -- the parameters are allocated and get the arguments
  have hm1 := hm.setFrames (m.frames + ctx.platform.frame fd.name)
  generalize hm1' : ({ m with frames := m.frames + ctx.platform.frame fd.name } : Mem) = m1 at *
  have htys' : (!callable fd.type fd.type ∨ fd.params.length != (args.map (conc ρ)).length) ↔ False := by
    simp [hal]
  rcases allocs_sound (nO := O.length) fd.params [] [] [] 0 ρ O m1 hm1 hsz (by intro _ _ h; simp at h) rfl
    with h' | ⟨env, ids, ps, m2, g1, g2, g3, g4, g5⟩
  · left
    have h'' : allocObjects ctx [] fd.params m1 = .error .outOfMemory := h'
    simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk,
      hpush, bindParams, htys', ite_false, h'']
  have g1' : allocObjects ctx [] fd.params m1 = .ok ((env, ids), m2) := by
    rw [← List.append_nil ids]; exact g1
  have hargs : args.map (conc (ρ ++ ps)) = args.map (conc ρ) :=
    List.map_congr_left fun v hv => conc_append (n := O.length) (by rw [hm.len]; omega) (hg v hv) ps
  obtain ⟨m3, k1, k2⟩ := args_sound hd (env := env) (O := O) fd.params args [] m2 (by simpa using g2) ha hg
    (fun j d hj => by
      obtain ⟨q, q1, q2⟩ := g3 d.1 j (by rw [binds_lookup fd.params 0 [] hpars j d hj]; simp)
      exact ⟨q, q1, by simpa using q2⟩)
  rw [hargs] at k1
  simp only [List.append_nil] at k2
  refine .inr ⟨env, ids, ps, m3, ?_, g3, k2, g4, g5⟩
  simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk,
    hpush, bindParams, htys', ite_false, g1']
  simp only [bind, pure] at k1
  erw [k1]

/-- A call of a function whose body ends as `e` with the value `r` and
leaves the objects `O'` of its callers. -/
theorem call_run {fd : FunDef} {g : Ident} {p : Pointer} {id : AllocId}
    (hp : ctx.funPtrs.lookup g = some p) (hid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (hpars : (fd.params.map (·.1)).Nodup)
    (hsz : ∀ d ∈ fd.params, Sized ctx d.2)
    {ρ : List Pointer} {O O' : List Cell} {m : Mem} (hm : Rep ctx m0 fr ρ O m)
    {args : List V} {e : End} {r : V} (ha : argsOk args (fd.params.map (·.2))) (he : Ends fd e r)
    (hw : ∀ env ρ' fr' m', EnvOk env ρ' (binds 0 fd.params []) O.length →
      Rep ctx m0 fr' ρ' (O ++ cells fd.params args) m' →
      Run (fun f => execStmt ctx env f fd.body none) m'
        (PostS ctx m0 fr' ρ' ⟨O, cells fd.params args⟩ fun o S => o = e ∧ S.O = O'))
    (hg : ∀ v ∈ args, v.good O.length) :
    Run (fun f => callFun ctx f fd.type (.ptr p) (args.map (conc ρ))) m fun v m' =>
      v = conc ρ r ∧ r.good O.length ∧ Rep ctx m0 fr ρ O' m' := by
  obtain ⟨hrf, hrt, he⟩ := he
  have hal : args.length = fd.params.length := by simpa using argsOk_length ha
  refine Run.succ (d := fun f => act (enterFun ctx fd.type (.ptr p) (args.map (conc ρ))) >>= fun r =>
    execStmt ctx r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_
  rcases call_enter hF hd hp hid hf hpars hsz hm ha hg with h' | ⟨env, ids, ps, m3, k1, g3, k2, g4, g5⟩
  · exact Run.bind (P := fun _ _ => False) (Run.actOom h') (fun _ _ h => h.elim)
  refine Run.bind (Run.act (P := fun r m' => r = (fd, env, ids) ∧ m' = m3) k1 ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  -- the body
  refine Run.andThen (hw env (ρ ++ ps) _ _ g3 k2) ?_
  rintro _ m4 ⟨o, S', rfl, hr, hO, hL, hm4, rfl, rfl⟩
  have hk := kills_sound ids ps _ _ (hm4.setFrames fr) (by
    rw [g4, hL]; simp only; rw [cells_length (by simpa using hal)]) g5
  have hfr : m4.frames - ctx.platform.frame fd.name = fr := by
    rw [hm4.frames, hm.frames]; omega
  have hr2 : r.good O.length := by
    rcases he with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact (hr r rfl).2.flat hrf
    · trivial
  refine ⟨conc ρ r, _, ?_, rfl, hr2, hk⟩
  rcases he with ⟨rfl, hv⟩ | ⟨rfl, rfl⟩
  · have hchk : retCheck fd.ret (conc ρ r) = pure () := by
      revert hrt hv
      generalize fd.ret = t
      intro hrt hv
      cases r <;> unfold V.hasTy at hrt <;> split at hrt <;> first
        | exact hrt.elim
        | exact hrf.elim
        | exact absurd rfl hv
        | simp_all [conc, retCheck]
    simp only [leaveFun, popFrame, killAll, concE, modify, modifyGet, MonadStateOf.modifyGet, bind,
      StateT.bind, Except.bind, StateT.modifyGet, pure, Except.pure, StateT.pure, hfr,
      conc_flat hrf (ρ ++ ps) ρ, hchk]
  · have hv : (fd.ret == CType.void) = true := by
      revert hrt
      generalize fd.ret = t
      intro hrt
      unfold V.hasTy at hrt
      split at hrt <;> simp_all
    simp only [leaveFun, popFrame, killAll, concE, modify, modifyGet, MonadStateOf.modifyGet, bind,
      StateT.bind, Except.bind, StateT.modifyGet, pure, Except.pure, StateT.pure, hfr, hv, ite_true,
      conc]

/-- The parameters of a function have sizes. -/
theorem parsOk_sized {fd : FunDef} (h : parsOk fd = true)
    (hl : (fd.params.all fun d => okTy d.2) = true ∨ LdOk ctx) :
    (fd.params.map (·.1)).Nodup ∧ ∀ d ∈ fd.params, Sized ctx d.2 := by
  simp only [parsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun d hd' => okPar_size hd (List.all_eq_true.1 h.2 d hd')
    (hl.imp (fun h => List.all_eq_true.1 h d hd') id)⟩

/-- A call of a function whose body is `bodyOk` returns the value and
leaves the objects of its callers as it says. -/
theorem call_sound {fd : FunDef} {g : Ident} {p : Pointer} {id : AllocId}
    (hp : ctx.funPtrs.lookup g = some p) (hid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (hpars : parsOk fd = true)
    (hl : (fd.params.all fun d => okTy d.2) = true ∨ LdOk ctx)
    {ρ : List Pointer} {O O' : List Cell} {m : Mem} (hm : Rep ctx m0 fr ρ O m)
    {args : List V} {r : V} (hv : fd.ret ≠ .void) (hb : bodyOk F fd args O r O')
    (hg : ∀ v ∈ args, v.good O.length) :
    Run (fun f => callFun ctx f fd.type (.ptr p) (args.map (conc ρ))) m fun v m' =>
      v = conc ρ r ∧ r.good O.length ∧ Rep ctx m0 fr ρ O' m' := by
  obtain ⟨ha, hrt, hrn, hw⟩ := hb
  obtain ⟨h1, h2⟩ := parsOk_sized hF hd hpars hl
  exact call_run hF hd hp hid hf h1 h2 hm ha ⟨hrn, hrt, .inl ⟨rfl, hv⟩⟩
    (fun env ρ' fr' m' hE hm' => wp_sound hF hd fd.body (S := ⟨O, cells fd.params args⟩) hE hm' hw)
    hg

end stmt

/-- The function `fd` is in the program under the name `g` (§6.5.2.2p1). -/
structure Linked (ctx : Ctx Stmt) (g : Ident) (fd : FunDef) : Prop where
  ptr : ∃ p id, ctx.funPtrs.lookup g = some p ∧ p.prov = .alloc id ∧ ctx.funcs.lookup id = some fd

/-- Without void values: a function with a flat value returns one. -/
theorem ret_ne_void {r : V} {t : CType} (h : r.hasTy t) (hr : r ≠ .void) : t ≠ .void := by
  rintro rfl
  cases r <;> first | exact h | exact hr rfl

/-- A function without side effects on the objects of its caller, by what
a call of it does while it has none. -/
theorem calls_frame {g : Ident} {s : PFn} {p : Pointer} (h1 : ctx.funPtrs.lookup g = some p)
    (hfl : ∀ args, s.pre args → (∀ v ∈ args, v.flat) ∧ (s.val args).flat)
    (h : ∀ m, Base ctx m → ∀ args, s.pre args → (∀ v ∈ args, v.good 0) →
      Run (fun f => callFun ctx f s.ty (.ptr p) (args.map (conc []))) m fun v m' =>
        v = conc [] (s.val args) ∧ (s.val args).good 0 ∧ Rep ctx m m.frames [] [] m') :
    CallsP ctx g s := by
  refine ⟨p, h1, fun m0 fr ρ H m hm args hpre hg => ?_⟩
  obtain ⟨hn, hrn⟩ := hfl args hpre
  have := h m hm.toBase args hpre (fun v hv => (hg v hv).flat (hn v hv))
  have e : args.map (conc []) = args.map (conc ρ) :=
    List.map_congr_left fun v hv => conc_flat (hn v hv) _ _
  rw [e] at this
  exact this.mono fun v m' ⟨k1, k2, k3⟩ => ⟨by rw [k1, conc_flat hrn], k2.flat hrn, hm.frame k3⟩

/-- A function of the program that is `POk` does what its specification
says when it is called. -/
theorem POk.calls {F : Fns} (hF : FnsOk ctx F) (hd : DmOk ctx.dm) {fd : FunDef} {g : Ident} {s : PFn}
    (hl : Linked ctx g fd) (h : POk F fd s)
    (hld : (fd.params.all fun d => okTy d.2) = true ∨ LdOk ctx := by first | exact .inl rfl | assumption)
    (hv : fd.ret ≠ .void := by decide) : CallsP ctx g s := by
  obtain ⟨p, id, h1, h2, h3⟩ := hl.ptr
  obtain ⟨hty, hpars, hb⟩ := h
  refine calls_frame h1 (fun args hpre => ⟨(hb args hpre).1, (hb args hpre).2.2.2.1⟩)
    fun m hm args hpre hg => ?_
  rw [hty]
  exact call_sound hF hd h1 h2 h3 hpars hld (Rep.start hm) hv (hb args hpre).2 hg

theorem EOk.calls {F : Fns} (hF : FnsOk ctx F) (hd : DmOk ctx.dm) {fd : FunDef} {g : Ident} {s : EFn}
    (hl : Linked ctx g fd) (h : EOk F fd s)
    (hld : (fd.params.all fun d => okTy d.2) = true ∨ LdOk ctx := by first | exact .inl rfl | assumption)
    (hv : fd.ret ≠ .void := by decide) : CallsE ctx g s := by
  obtain ⟨p, id, h1, h2, h3⟩ := hl.ptr
  obtain ⟨hty, hpars, hb⟩ := h
  refine ⟨p, h1, fun m0 fr ρ H m hm args hpre hg => ?_⟩
  rw [hty]
  exact call_sound hF hd h1 h2 h3 hpars hld hm hv (hb args H hpre) hg

theorem VOk.calls {F : Fns} (hF : FnsOk ctx F) (hd : DmOk ctx.dm) {fd : FunDef} {g : Ident} {s : EFn}
    (hl : Linked ctx g fd) (h : VOk F fd s)
    (hld : (fd.params.all fun d => okTy d.2) = true ∨ LdOk ctx := by first | exact .inl rfl | assumption) :
    CallsE ctx g s := by
  obtain ⟨p, id, h1, h2, h3⟩ := hl.ptr
  obtain ⟨hty, hpars, hv, hb⟩ := h
  refine ⟨p, h1, fun m0 fr ρ H m hm args hpre hg => ?_⟩
  obtain ⟨ha, hr, hw⟩ := hb args H hpre
  obtain ⟨k1, k2⟩ := parsOk_sized hF hd hpars hld
  rw [hty, hr]
  exact call_run hF hd h1 h2 h3 k1 k2 hm ha ⟨trivial, by rw [hv]; trivial, .inr ⟨rfl, rfl⟩⟩
    (fun env ρ' fr' m' hE hm' => wp_sound hF hd fd.body (S := ⟨H, cells fd.params args⟩) hE hm' hw) hg

end safecc.Front.Fp
