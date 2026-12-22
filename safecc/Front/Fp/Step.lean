-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Vc

/-!
# Proofs of verification conditions, statement by statement

Rules that take the condition `wp` of a statement apart, one statement of
the function at a time. The value that an assignment stores and the
meaning of a condition are given by the proof, and `vc` computes that the
expression has it.
-/

namespace safecc.Front.Fp

open safecc.C

theorem add_lt_self (a k : Nat) : (a + k < a) = False := by simp

theorem natCast_add_toNat (a b : Nat) : ((a : Int) + b).toNat = a + b := by omega

/-- Computes the values and conditions of expressions in a state that is
given as a list of cells. -/
macro "vc" : tactic => `(tactic| simp [ok, oks, ev, evs, lvI, readV, St.get?, St.set, okSet, binds,
  cells, V.bin, V.cmp, V.cast, V.neg, V.sel, V.hasTy, V.num, V.flat, V.truth, constV, opU, shU, opI, cmpN,
  cmpI, ofProp, okTy, List.lookup, inI32, inI64, add_lt_self, natCast_add_toNat,
  -Int.natCast_ediv, -Int.natCast_emod, -Int.natCast_pow])

/-- `vc` with more facts. -/
macro "vc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [ok, oks, ev, evs,
  lvI, readV, St.get?, St.set, okSet, binds,
  cells, V.bin, V.cmp, V.cast, V.neg, V.sel, V.hasTy, V.num, V.flat, V.truth, constV, opU, shU, opI, cmpN,
  cmpI, ofProp, okTy, List.lookup, inI32, inI64, add_lt_self, natCast_add_toNat,
  -Int.natCast_ediv, -Int.natCast_emod, -Int.natCast_pow, $ts,*])

variable {F : Fns} {E : Names} {S : St} {Q : End → St → Prop}

/-- What holds of the end of a statement that `Q` describes holds of it. -/
theorem wpX_mono {Q Q' : V → St → Prop} (h : ∀ v S, Q v S → Q' v S) :
    ∀ (e : Expr) (S : St), wpX F E S Q e → wpX F E S Q' e
  | .assign t l r, S, hw => by
    simp only [wpX] at hw ⊢
    split at hw
    · exact wpX_mono (fun v S' ⟨h1, h2⟩ => ⟨h1, h _ _ h2⟩) r S hw
    · exact hw
  | .assignOp .., S, hw => by
    simp only [wpX] at hw ⊢
    split at hw
    · exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, h _ _ hw.2.2.2.2.2⟩
    · exact hw
  | .call t f args, S, hw => by
    cases f <;> simp only [wpX] at hw ⊢ <;> try exact ⟨hw.1, h _ _ hw.2⟩
    split at hw
    · exact ⟨hw.1, hw.2.1, hw.2.2.1, h _ _ hw.2.2.2⟩
    · exact ⟨hw.1, h _ _ hw.2⟩
  | .logAnd a b, S, hw => by
    simp only [wpX] at hw ⊢
    exact hw.imp (fun h' => ⟨h'.1, h _ _ h'.2⟩) fun h' => ⟨h'.1, h'.2.1,
      fun t => wpX_mono (fun _ _ ⟨h1, h2⟩ => ⟨h1, h _ _ h2⟩) b S (h'.2.2.1 t), fun t => h _ _ (h'.2.2.2 t)⟩
  | .intConst .., _, hw | .nullPtr _, _, hw | .var _, _, hw | .deref _, _, hw
  | .member .., _, hw | .load .., _, hw | .addrOf _, _, hw | .decay _, _, hw
  | .funcAddr _, _, hw | .unop .., _, hw | .lnot _, _, hw | .binop .., _, hw
  | .cmp .., _, hw | .ptrCmp .., _, hw | .ptrAdd .., _, hw | .ptrDiff .., _, hw
  | .cast .., _, hw | .logOr .., _, hw | .cond .., _, hw
  | .ptrAssignAdd .., _, hw | .vload .., _, hw | .vstore .., _, hw | .comma .., _, hw => by
    simp only [wpX] at hw ⊢
    exact ⟨hw.1, h _ _ hw.2⟩

theorem wp_mono : ∀ (s : Stmt) {E : Names} {S : St} {Q Q' : End → St → Prop},
    (∀ o S, Q o S → Q' o S) → wp F s E S Q → wp F s E S Q'
  | .skip, _, _, _, _, h, hw => h _ _ hw
  | .expr e, _, S, _, _, h, hw => by
    simp only [wp] at hw ⊢; exact wpX_mono (fun _ _ => h _ _) e S hw
  | .seq a b, _, _, _, _, h, hw => by
    simp only [wp] at hw ⊢
    refine wp_mono a (fun o S' hq => ?_) hw
    cases o with
    | norm => exact wp_mono b h hq
    | ret v => exact h _ _ hq
  | .ite c a b, _, S, _, _, h, hw => by
    simp only [wp] at hw ⊢
    exact wpX_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, fun t => wp_mono a h (h2 t), fun t => wp_mono b h (h3 t)⟩)
      c S hw
  | .return (some e), _, S, _, _, h, hw => by
    simp only [wp] at hw ⊢; exact wpX_mono (fun _ _ ⟨h1, h2⟩ => ⟨h1, h _ _ h2⟩) e S hw
  | .block ds b, _, _, _, _, h, hw => by
    simp only [wp] at hw ⊢; exact ⟨hw.1, wp_mono b (fun _ _ => h _ _) hw.2⟩
  | .uninit x t, _, _, _, _, h, hw => by
    simp only [wp] at hw ⊢
    split at hw
    · exact ⟨hw.1, h _ _ hw.2⟩
    · exact hw
  | .for (some c) (some st) b, _, _, _, _, h, hw => by
    simp only [wp] at hw ⊢
    obtain ⟨I, n, h1, h2⟩ := hw
    refine ⟨I, n, h1, fun n S hI => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := h2 n S hI
    exact ⟨g1, g2, g3, fun t => h _ _ (g4 t)⟩
  | .while .., _, _, _, _, _, hw | .doWhile .., _, _, _, _, _, hw | .break, _, _, _, _, _, hw
  | .continue, _, _, _, _, _, hw | .return none, _, _, _, _, _, hw
  | .labeled .., _, _, _, _, _, hw | .switch .., _, _, _, _, _, hw | .goto _, _, _, _, _, _, hw
  | .for none _ _, _, _, _, _, _, hw | .for (some _) none _, _, _, _, _, _, hw => by
    simp only [wp] at hw

/-- The two kinds of function have different names. -/
def Fns.Sep (F : Fns) : Prop := ∀ g s, F.e g = some s → F.p g = none

/-- An expression without side effects as one that is evaluated for them. -/
theorem wpX_ok (hF : F.Sep) {Q : V → St → Prop} {e : Expr} (h : ok F E S e) (hq : Q (ev F E S e) S) :
    wpX F E S Q e := by
  cases e <;> first
    | exact ⟨h, hq⟩
    | exact .inl ⟨h, hq⟩
    | (simp only [ok] at h; done)
    | skip
  rename_i t f args
  cases f <;> first
    | (simp only [ok] at h; done)
    | skip
  rename_i g
  simp only [wpX]
  split
  · rename_i s hs
    simp only [ok, hF g s hs] at h
  · exact ⟨h, hq⟩

/-- A block: its objects are indeterminate at first. -/
theorem wp_block {ds : List (Ident × CType)} {b : Stmt} (h : (ds.all fun d => okTy d.2) = true)
    (hb : wp F b (binds S.L.length ds E) ⟨S.O, S.L ++ ds.map fun d => ⟨d.2, none⟩⟩
      fun o S' => Q o { S' with L := S'.L.take S.L.length }) : wp F (.block ds b) E S Q := ⟨h, hb⟩

/-- An assignment. -/
theorem wp_set (hF : F.Sep) {t : CType} {l r : Expr} (i : Nat) (v : V)
    (h : lvI E S l = some i ∧ ok F E S r ∧ ev F E S r = v ∧ okSet S i t v)
    (k : Q .norm (S.set i ⟨t, some v⟩)) : wp F (.expr (.assign t l r)) E S Q := by
  obtain ⟨h1, h2, rfl, h4⟩ := h
  simp only [wp, wpX, h1]
  exact wpX_ok hF h2 ⟨h4, k⟩

theorem wp_let (hF : F.Sep) {t : CType} {l r : Expr} {b : Stmt} (i : Nat) (v : V)
    (h : lvI E S l = some i ∧ ok F E S r ∧ ev F E S r = v ∧ okSet S i t v)
    (k : wp F b E (S.set i ⟨t, some v⟩) Q) : wp F (.seq (.expr (.assign t l r)) b) E S Q :=
  wp_set (Q := fun o S' => match o with | .norm => wp F b E S' Q | .ret v => Q (.ret v) S')
    hF i v h k

/-- A compound assignment, used as a statement. -/
theorem wp_op {lk : IntKind} {op : DataModel.ArithOp} {post : Bool} {l r : Expr}
    (i : Nat) (v : V) (h : lvI E S l = some i ∧ (readV S (.int lk) (some i)).1 ∧ ok F E S r ∧
      (V.bin op lk (readV S (.int lk) (some i)).2 (ev F E S r)).1 ∧
      (V.bin op lk (readV S (.int lk) (some i)).2 (ev F E S r)).2 = v ∧ v.hasTy (.int lk))
    (k : Q .norm (S.set i ⟨.int lk, some v⟩)) : wp F (.expr (.assignOp lk op lk post l r)) E S Q := by
  obtain ⟨h1, h2, h3, h4, rfl, h6⟩ := h
  simp only [wp, wpX, h1]
  exact ⟨trivial, h2, h3, h4, h6, k⟩

theorem wp_letop {lk : IntKind} {op : DataModel.ArithOp} {post : Bool} {l r : Expr} {b : Stmt}
    (i : Nat) (v : V) (h : lvI E S l = some i ∧ (readV S (.int lk) (some i)).1 ∧ ok F E S r ∧
      (V.bin op lk (readV S (.int lk) (some i)).2 (ev F E S r)).1 ∧
      (V.bin op lk (readV S (.int lk) (some i)).2 (ev F E S r)).2 = v ∧ v.hasTy (.int lk))
    (k : wp F b E (S.set i ⟨.int lk, some v⟩) Q) :
    wp F (.seq (.expr (.assignOp lk op lk post l r)) b) E S Q :=
  wp_op (Q := fun o S' => match o with | .norm => wp F b E S' Q | .ret v => Q (.ret v) S')
    i v h k

/-- An assignment of the value of a call that changes objects. -/
theorem wp_letcall {t t' : CType} {l : Expr} {g : Ident} {args : List Expr} {b : Stmt} (s : EFn)
    (i : Nat) (vs : List V) (v : V) (O' L' : List Cell) (hs : F.e g = some s)
    (h : lvI E S l = some i ∧ s.ty = t' ∧ oks F E S args ∧ evs F E S args = vs) (hp : s.pre vs S.H)
    (ho : s.out vs S.H = (v, O' ++ L')) (hO : O'.length = S.O.length)
    (hv : okSet ⟨O', L'⟩ i t v) (k : wp F b E (St.set ⟨O', L'⟩ i ⟨t, some v⟩) Q) :
    wp F (.seq (.expr (.assign t l (.call t' (.funcAddr g) args))) b) E S Q := by
  obtain ⟨h1, h2, h3, rfl⟩ := h
  simp only [wp, wpX, h1, hs, ho]
  refine ⟨h2, h3, hp, ?_⟩
  rw [← hO, List.take_left, List.drop_left]
  exact ⟨hv, k⟩

/-- `if`, on the value of a call that changes objects, and what follows. -/
theorem wp_ifcall {t' : CType} {g : Ident} {args : List Expr} {a a' b : Stmt} (s : EFn)
    (vs : List V) (v : V) (O' L' : List Cell) (p : Prop) (hs : F.e g = some s)
    (h : s.ty = t' ∧ oks F E S args ∧ evs F E S args = vs) (hp : s.pre vs S.H)
    (ho : s.out vs S.H = (v, O' ++ L')) (hO : O'.length = S.O.length)
    (hv : v.num ∧ (v.truth ↔ p)) (h1 : p → wp F (.seq a b) E ⟨O', L'⟩ Q)
    (h2 : ¬ p → wp F (.seq a' b) E ⟨O', L'⟩ Q) :
    wp F (.seq (.ite (.call t' (.funcAddr g) args) a a') b) E S Q := by
  obtain ⟨h3, h4, rfl⟩ := h
  show wp F (.ite (.call t' (.funcAddr g) args) a a') E S _
  simp only [wp, wpX, hs, ho]
  refine ⟨h3, h4, hp, ?_⟩
  rw [← hO, List.take_left, List.drop_left]
  exact ⟨hv.1, fun t => h1 (hv.2.1 t), fun t => h2 fun hp => t (hv.2.2 hp)⟩

/-- The declaration of an object without an initializer. -/
theorem wp_uninit {x : Ident} {t : CType} {b : Stmt} (i : Nat)
    (h : E.lookup x = some i ∧ (S.L[i]?).map (·.ty) = some t)
    (k : wp F b E { S with L := S.L.set i ⟨t, none⟩ } Q) : wp F (.seq (.uninit x t) b) E S Q := by
  simp only [wp, h.1]
  exact ⟨h.2, k⟩

/-- `return e;` -/
theorem wp_ret (hF : F.Sep) {e : Expr} (v : V) (h : ok F E S e ∧ ev F E S e = v ∧ v.flat)
    (k : Q (.ret v) S) : wp F (.return (some e)) E S Q := by
  obtain ⟨h1, rfl, h3⟩ := h
  simp only [wp]
  exact wpX_ok hF h1 ⟨h3, k⟩

theorem wp_retseq (hF : F.Sep) {e : Expr} {b : Stmt} (v : V) (h : ok F E S e ∧ ev F E S e = v ∧ v.flat)
    (k : Q (.ret v) S) : wp F (.seq (.return (some e)) b) E S Q :=
  wp_ret (Q := fun o S' => match o with | .norm => wp F b E S' Q | .ret v => Q (.ret v) S') hF v h k

/-- `if`, with the condition `p`. -/
theorem wp_ite (hF : F.Sep) {c : Expr} {a b : Stmt} (p : Prop)
    (h : ok F E S c ∧ (ev F E S c).num ∧ ((ev F E S c).truth ↔ p))
    (h1 : p → wp F a E S Q) (h2 : ¬ p → wp F b E S Q) : wp F (.ite c a b) E S Q := by
  obtain ⟨g1, g2, g3⟩ := h
  simp only [wp]
  exact wpX_ok hF g1 ⟨g2, fun t => h1 (g3.1 t), fun t => h2 (fun hp => t (g3.2 hp))⟩

/-- `if` and what follows it, for each branch. -/
theorem wp_iteseq (hF : F.Sep) {c : Expr} {a b s : Stmt} (p : Prop)
    (h : ok F E S c ∧ (ev F E S c).num ∧ ((ev F E S c).truth ↔ p))
    (h1 : p → wp F (.seq a s) E S Q) (h2 : ¬ p → wp F (.seq b s) E S Q) :
    wp F (.seq (.ite c a b) s) E S Q := wp_ite hF p h h1 h2

/-- `if (c) return e;` and what follows it. -/
theorem wp_ifret (hF : F.Sep) {c e : Expr} {s : Stmt} (p : Prop) (v : V)
    (h : ok F E S c ∧ (ev F E S c).num ∧ ((ev F E S c).truth ↔ p))
    (h1 : p → (ok F E S e ∧ ev F E S e = v ∧ v.flat) ∧ Q (.ret v) S) (h2 : ¬ p → wp F s E S Q) :
    wp F (.seq (.ite c (.return (some e)) .skip) s) E S Q :=
  wp_ite hF p h (fun hp => wp_ret hF v (h1 hp).1 (h1 hp).2) h2

/-- What holds between two statements. -/
theorem wp_seq {a b : Stmt} (R : St → Prop)
    (h1 : wp F a E S fun o S' => match o with | .norm => R S' | .ret v => Q (.ret v) S')
    (h2 : ∀ S', R S' → wp F b E S' Q) : wp F (.seq a b) E S Q :=
  wp_mono a (fun o S' h => by cases o with | norm => exact h2 S' h | ret v => exact h) h1

/-- `for`, with an invariant that counts the steps that are left. -/
theorem wp_for {c st : Expr} {b : Stmt} (I : Nat → St → Prop) (n : Nat) (p : Nat → Prop) (h0 : I n S)
    (hc : ∀ n S, I n S → ok F E S c ∧ (ev F E S c).num ∧ ((ev F E S c).truth ↔ p n))
    (hp : ∀ n, p n → n ≠ 0)
    (hb : ∀ n S, p (n + 1) → I (n + 1) S → wp F b E S fun o S' => o = .norm ∧
      wp F (.expr st) E S' fun _ S'' => I n S'')
    (hq : ∀ n S, ¬ p n → I n S → Q .norm S) : wp F (.for (some c) (some st) b) E S Q := by
  simp only [wp]
  refine ⟨I, n, h0, fun n S h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc n S h
  refine ⟨h1, h2, fun t => ?_, fun t => hq n S (fun hh => t (h3.2 hh)) h⟩
  have hpn := h3.1 t
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hp n hpn; omega⟩
  have := hb k S hpn h
  simp only [wp] at this
  exact ⟨k, rfl, this⟩

theorem wp_skipseq {s : Stmt} (h : wp F s E S Q) : wp F (.seq .skip s) E S Q := h

theorem wp_assoc {a b s : Stmt} (h : wp F (.seq a (.seq b s)) E S Q) :
    wp F (.seq (.seq a b) s) E S Q := by
  simp only [wp] at h ⊢
  refine wp_mono a (fun o S' hq => ?_) h
  cases o <;> exact hq

/-- A call that changes objects, used as a statement. -/
theorem wp_docall {t' : CType} {g : Ident} {args : List Expr} (s : EFn)
    (vs : List V) (v : V) (O' L' : List Cell) (hs : F.e g = some s)
    (h : s.ty = t' ∧ oks F E S args ∧ evs F E S args = vs) (hp : s.pre vs S.H)
    (ho : s.out vs S.H = (v, O' ++ L')) (hO : O'.length = S.O.length) (k : Q .norm ⟨O', L'⟩) :
    wp F (.expr (.call t' (.funcAddr g) args)) E S Q := by
  obtain ⟨h3, h4, rfl⟩ := h
  simp only [wp, wpX, hs, ho]
  refine ⟨h3, h4, hp, ?_⟩
  rw [← hO, List.take_left, List.drop_left]
  exact k

theorem wp_docallseq {t' : CType} {g : Ident} {args : List Expr} {b : Stmt} (s : EFn)
    (vs : List V) (v : V) (O' L' : List Cell) (hs : F.e g = some s)
    (h : s.ty = t' ∧ oks F E S args ∧ evs F E S args = vs) (hp : s.pre vs S.H)
    (ho : s.out vs S.H = (v, O' ++ L')) (hO : O'.length = S.O.length)
    (k : wp F b E ⟨O', L'⟩ Q) :
    wp F (.seq (.expr (.call t' (.funcAddr g) args)) b) E S Q :=
  wp_docall (Q := fun o S' => match o with | .norm => wp F b E S' Q | .ret v => Q (.ret v) S')
    s vs v O' L' hs h hp ho hO k

theorem truth_ofProp {p : Prop} [Decidable p] : (ofProp p).truth ↔ p := by
  show (if p then (1 : Int) else 0) ≠ 0 ↔ p
  split <;> simp_all

/-- `if (c && g(...))`, where the call changes objects, and what follows. -/
theorem wp_ifand {t' : CType} {g : Ident} {args : List Expr} {c : Expr} {a a' b : Stmt} (s : EFn)
    (pc : Prop) (vs : List V) (v : V) (O' L' : List Cell) (p : Prop) (hs : F.e g = some s)
    (hc : ok F E S c ∧ (ev F E S c).num ∧ ((ev F E S c).truth ↔ pc))
    (h : pc → (s.ty = t' ∧ oks F E S args ∧ evs F E S args = vs) ∧ s.pre vs S.H ∧
      s.out vs S.H = (v, O' ++ L') ∧ O'.length = S.O.length ∧ v.num ∧ (v.truth ↔ p))
    (h1 : pc → p → wp F (.seq a b) E ⟨O', L'⟩ Q) (h2 : pc → ¬ p → wp F (.seq a' b) E ⟨O', L'⟩ Q)
    (h3 : ¬ pc → wp F (.seq a' b) E S Q) :
    wp F (.seq (.ite (.logAnd c (.call t' (.funcAddr g) args)) a a') b) E S Q := by
  obtain ⟨c1, c2, c3⟩ := hc
  show wp F (.ite (.logAnd c (.call t' (.funcAddr g) args)) a a') E S _
  simp only [wp, wpX, hs]
  refine .inr ⟨c1, c2, fun t => ?_, fun t => ?_⟩
  · have hpc := c3.1 t
    obtain ⟨⟨h4, h5, rfl⟩, hp, ho, hO, hv, hvp⟩ := h hpc
    refine ⟨h4, h5, hp, ?_⟩
    rw [ho, ← hO, List.take_left, List.drop_left]
    exact ⟨hv, trivial, fun t => h1 hpc (hvp.1 (truth_ofProp.1 t)),
      fun t => h2 hpc fun hp => t (truth_ofProp.2 (hvp.2 hp))⟩
  · exact ⟨trivial, fun t => by simp [V.truth] at t, fun _ => h3 fun hh => t (c3.2 hh)⟩

end safecc.Front.Fp
