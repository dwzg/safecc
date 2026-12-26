-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackMem

/-!
# Pass 8: actions that do not look at the slots

The stack-pointer machine runs on the raw memory but keeps only the slots
of start-up's allocations. Every operation of `Raw.Op.eval` other than
`la` of an automatic object, and every action that ends a lifetime, reads
and writes the bytes and the events only: it is **blind** to the slots
(`Blind`), so it gives the same result on the stack-pointer machine's
memory. Allocation is the exception: its effect on the slots is described
by the blocks of `StackMem`, here for a list of declarations
(`allocObjects_good`).
-/

namespace safecc.Compiler.StackProof

open safecc.C (Ident CType Ctx Slot Placement AllocId)
open Sel (Op)

/-! ## Raw actions -/

theorem rbind_def {α β : Type} (x : Raw.Act α) (f : α → Raw.Act β) (M : Raw.Mem) :
    (x >>= f) M = (match x M with
      | .ok (a, M1) => f a M1
      | .error e => .error e) := by
  show (do let (a, M1) ← x M; f a M1) = _
  cases x M <;> rfl

theorem rbind_ok {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β} {M M' : Raw.Mem} {b : β}
    (h : (x >>= f) M = .ok (b, M')) : ∃ a M1, x M = .ok (a, M1) ∧ f a M1 = .ok (b, M') := by
  rw [rbind_def] at h
  cases hx : x M with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem rbind_of {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β} {M M1 : Raw.Mem} {a : α}
    (hx : x M = .ok (a, M1)) : (x >>= f) M = f a M1 := by
  rw [rbind_def, hx]

theorem rpure_ok {α : Type} {a b : α} {M M' : Raw.Mem}
    (h : (pure a : Raw.Act α) M = .ok (b, M')) : b = a ∧ M' = M := by
  cases h; exact ⟨rfl, rfl⟩

/-- The memory `M` with the slots `S`, the oracle `P`, the range
`[lo, hi)` of automatic objects and the allocations of functions `F`
(by default, `M`'s). -/
abbrev withSP (M : Raw.Mem) (S : List Slot) (P : Placement) (lo hi : Nat)
    (F : List AllocId := M.funs) : Raw.Mem :=
  { M with slots := S, place := P, autoLo := lo, autoHi := hi, funs := F }

/-! ## Blindness -/

/-- An action that neither reads nor writes the slots, the oracle and the
range of automatic objects. -/
def Blind {α : Type} (x : Raw.Act α) : Prop :=
  ∀ (M : Raw.Mem) (S : List Slot) (P : Placement) (lo hi : Nat) (F : List AllocId),
    x (withSP M S P lo hi F) = (x M).map fun p => (p.1, withSP p.2 S P lo hi F)

/-- The memory `M'` differs from `M` at most in its slots. -/
abbrev Only (M M' : Raw.Mem) : Prop := M' = withSP M M'.slots M.place M.autoLo M.autoHi

theorem Blind.keeps {α : Type} {x : Raw.Act α} (h : Blind x) {M M1 : Raw.Mem} {a : α}
    (hx : x M = .ok (a, M1)) : M1 = withSP M1 M.slots M.place M.autoLo M.autoHi M.funs := by
  have e := h M M.slots M.place M.autoLo M.autoHi M.funs
  have : withSP M M.slots M.place M.autoLo M.autoHi M.funs = M := rfl
  rw [this, hx] at e
  simp only [Except.map, Except.ok.injEq] at e
  exact (Prod.mk.injEq _ _ _ _ ▸ e).2

theorem Blind.run {α : Type} {x : Raw.Act α} (h : Blind x) {M M1 : Raw.Mem} {a : α}
    (hx : x M = .ok (a, M1)) (S : List Slot) (P : Placement) (lo hi : Nat) :
    x (withSP M S P lo hi) = .ok (a, withSP M1 S P lo hi) := by
  have e : M1.funs = M.funs := by rw [h.keeps hx]
  rw [h M S P lo hi M.funs, hx, ← e]; rfl

theorem blind_pure {α : Type} (a : α) : Blind (pure a : Raw.Act α) := fun _ _ _ _ _ _ => rfl

theorem blind_throw {α : Type} (e : safecc.C.Fault) : Blind (throw e : Raw.Act α) :=
  fun _ _ _ _ _ _ => rfl

theorem blind_stuck {α : Type} (msg : String) : Blind (Raw.stuck msg : Raw.Act α) :=
  fun _ _ _ _ _ _ => rfl

theorem blind_bind {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β} (hx : Blind x)
    (hf : ∀ a, Blind (f a)) : Blind (x >>= f) := by
  intro M S P lo hi F
  rw [rbind_def, rbind_def, hx M S P lo hi F]
  cases x M with
  | error e => rfl
  | ok p => exact hf p.1 p.2 S P lo hi F

theorem blind_ite {α : Type} {c : Prop} [Decidable c] {x y : Raw.Act α} (hx : Blind x)
    (hy : Blind y) : Blind (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem blind_modify (f : Raw.Mem → Raw.Mem)
    (hf : ∀ M S P lo hi F, f (withSP M S P lo hi F) = withSP (f M) S P lo hi F) :
    Blind (modify f : Raw.Act PUnit) := by
  intro M S P lo hi F
  show Except.ok ((), f (withSP M S P lo hi F)) = Except.ok ((), withSP (f M) S P lo hi F)
  rw [hf]

/-- Reading the memory for something other than the slots. -/
theorem blind_get {α : Type} (f : Raw.Mem → Raw.Act α)
    (hf : ∀ M S P lo hi F, f (withSP M S P lo hi F) = f M) (hb : ∀ M, Blind (f M)) :
    Blind (get >>= f) := by
  intro M S P lo hi F
  show f (withSP M S P lo hi F) (withSP M S P lo hi F) = (f M M).map _
  rw [hf, hb]

/-! ## Accesses

A load or store checks that its bytes may be accessed (`Raw.Mem.canAccess`),
so it is not blind. It succeeds as well on a memory that allows more
accesses (`Fwd`). -/

/-- The slots `S` and the range `[lo, hi)` allow every access `M` allows. -/
def Wider (M : Raw.Mem) (S : List Slot) (lo hi : Nat) : Prop :=
  ∀ a n, M.canAccess a n = true → (withSP M S M.place lo hi).canAccess a n = true

/-- An action that writes neither the slots, nor the oracle, nor the range
of automatic objects, and that does the same on a memory that allows more
accesses. -/
def Fwd {α : Type} (x : Raw.Act α) : Prop :=
  ∀ (M : Raw.Mem) (a : α) (M1 : Raw.Mem), x M = .ok (a, M1) →
    M1 = withSP M1 M.slots M.place M.autoLo M.autoHi M.funs ∧
      ∀ (S : List Slot) (P : Placement) (lo hi : Nat), Wider M S lo hi →
        x (withSP M S P lo hi) = .ok (a, withSP M1 S P lo hi)

theorem Fwd.keeps {α : Type} {x : Raw.Act α} (h : Fwd x) {M M1 : Raw.Mem} {a : α}
    (hx : x M = .ok (a, M1)) : M1 = withSP M1 M.slots M.place M.autoLo M.autoHi M.funs :=
  (h M a M1 hx).1

theorem Fwd.run {α : Type} {x : Raw.Act α} (h : Fwd x) {M M1 : Raw.Mem} {a : α}
    (hx : x M = .ok (a, M1)) {S : List Slot} {lo hi : Nat} (hw : Wider M S lo hi)
    (P : Placement) : x (withSP M S P lo hi) = .ok (a, withSP M1 S P lo hi) :=
  (h M a M1 hx).2 S P lo hi hw

theorem Blind.fwd {α : Type} {x : Raw.Act α} (h : Blind x) : Fwd x :=
  fun _ _ _ hx => ⟨h.keeps hx, fun S P lo hi _ => h.run hx S P lo hi⟩

theorem wider_keeps {M M1 : Raw.Mem}
    (e : M1 = withSP M1 M.slots M.place M.autoLo M.autoHi M.funs)
    {S : List Slot} {lo hi : Nat} (hw : Wider M S lo hi) : Wider M1 S lo hi := by
  intro a n h
  have : M1.canAccess a n = M.canAccess a n := by rw [e]; rfl
  have ef : M1.funs = M.funs := by rw [e]
  rw [this] at h
  show (withSP M1 S M1.place lo hi M1.funs).canAccess a n = true
  rw [ef]
  exact hw a n h

theorem fwd_bind {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β} (hx : Fwd x)
    (hf : ∀ a, Fwd (f a)) : Fwd (x >>= f) := by
  intro M b M2 h
  obtain ⟨a, M1, h1, h2⟩ := rbind_ok h
  have k1 := hx.keeps h1
  have k2 := (hf a).keeps h2
  refine ⟨?_, fun S P lo hi hw => ?_⟩
  · rw [k2]
    have e1 : M1.slots = M.slots := by rw [k1]
    have e2 : M1.place = M.place := by rw [k1]
    have e3 : M1.autoLo = M.autoLo := by rw [k1]
    have e4 : M1.autoHi = M.autoHi := by rw [k1]
    have e5 : M1.funs = M.funs := by rw [k1]
    rw [e1, e2, e3, e4, e5]
  · rw [rbind_of (hx.run h1 hw P)]
    exact (hf a).run h2 (wider_keeps k1 hw) P

theorem fwd_ite {α : Type} {c : Prop} [Decidable c] {x y : Raw.Act α} (hx : Fwd x)
    (hy : Fwd y) : Fwd (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem fwd_access (a n : Nat) : Fwd (Raw.access a n) := by
  intro M u M1 h
  unfold Raw.access at h
  obtain ⟨M2, M3, h1, h2⟩ := rbind_ok h
  cases h1
  revert h2
  cases hc : M.canAccess a n with
  | false => intro h2; cases h2
  | true =>
    intro h2
    obtain ⟨-, e⟩ := rpure_ok h2
    subst M1
    refine ⟨rfl, fun S P lo hi hw => ?_⟩
    unfold Raw.access
    have hc' : (withSP M S P lo hi).canAccess a n = true := hw a n hc
    change (if (withSP M S P lo hi).canAccess a n = true then (pure () : Raw.Act Unit)
      else Raw.stuck "raw: access outside every object") (withSP M S P lo hi) = _
    simp only [hc', ↓reduceIte]
    rfl

/-! ## The primitive actions -/

section Actions

variable {B : Type} (ctx : Ctx B)

theorem blind_sizeAlignOf (t : CType) : Blind (Raw.sizeAlignOf ctx t) := by
  unfold Raw.sizeAlignOf
  split
  · exact blind_pure _
  · exact blind_stuck _

theorem blind_sizeAt (t : CType) (a : Nat) : Blind (Raw.sizeAt ctx t a) := by
  unfold Raw.sizeAt
  split
  · exact blind_ite (blind_stuck _) (blind_pure _)
  · exact blind_stuck _

theorem fwd_loadVal (t : CType) (a : Nat) : Fwd (Raw.loadVal ctx t a) := by
  unfold Raw.loadVal
  refine fwd_bind (blind_sizeAt ctx t a).fwd fun p => ?_
  rcases p with ⟨s, al⟩
  refine fwd_bind (fwd_access a s) fun _ => Blind.fwd ?_
  refine blind_get _ (fun _ _ _ _ _ _ => rfl) fun M => ?_
  cases t <;> first | exact blind_pure _ | exact blind_stuck _

theorem blind_write (a : Nat) (bs : List UInt8) :
    Blind (modify fun m => m.write a bs : Raw.Act PUnit) :=
  blind_modify _ fun _ _ _ _ _ _ => rfl

theorem fwd_storeVal (t : CType) (a : Nat) (v : Raw.Val) : Fwd (Raw.storeVal ctx t a v) := by
  unfold Raw.storeVal
  refine fwd_bind (blind_sizeAt ctx t a).fwd fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  have hw : ∀ bs : List UInt8, Fwd (Raw.access a s >>= fun _ => modify fun m => m.write a bs) :=
    fun bs => fwd_bind (fwd_access a s) fun _ => (blind_write _ _).fwd
  cases t <;> cases v <;> first
    | exact fwd_bind (blind_pure _).fwd fun bs => hw bs
    | exact fwd_bind (blind_stuck _).fwd fun bs => hw bs
    | exact fwd_ite (fwd_bind (blind_pure _).fwd fun bs => hw bs)
        (fwd_bind (blind_stuck _).fwd fun bs => hw bs)

theorem blind_events (f : List safecc.C.Event → List safecc.C.Event) :
    Blind (modify fun m => { m with events := f m.events } : Raw.Act PUnit) :=
  blind_modify _ fun _ _ _ _ _ _ => rfl

theorem fwd_volatileLoad (k : safecc.C.IntKind) (a : Nat) :
    Fwd (Raw.volatileLoad ctx k a) := by
  unfold Raw.volatileLoad
  refine fwd_bind (blind_sizeAt ctx _ a).fwd fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  refine fwd_ite ?_ ?_
  · exact (blind_get _ (fun _ _ _ _ _ _ => rfl) fun _ => blind_bind (blind_pure _) fun _ =>
      blind_bind (blind_events _) fun _ => blind_pure _).fwd
  · exact fwd_bind (fwd_access a s) fun _ => (blind_get _ (fun _ _ _ _ _ _ => rfl) fun _ =>
      blind_bind (blind_pure _) fun _ => blind_bind (blind_events _) fun _ => blind_pure _).fwd

theorem fwd_volatileStore (k : safecc.C.IntKind) (a : Nat) (v : Raw.Val) :
    Fwd (Raw.volatileStore ctx k a v) := by
  unfold Raw.volatileStore
  refine fwd_bind (blind_sizeAt ctx _ a).fwd fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  cases v <;> first
    | exact fwd_bind (blind_pure _).fwd fun _ => fwd_ite (blind_events _).fwd
        (fwd_bind (fwd_access a s) fun _ => (blind_bind (blind_write _ _) fun _ =>
          blind_events _).fwd)
    | exact fwd_bind (blind_stuck _).fwd fun _ => fwd_ite (blind_events _).fwd
        (fwd_bind (fwd_access a s) fun _ => (blind_bind (blind_write _ _) fun _ =>
          blind_events _).fwd)

theorem fwd_volatileRead (t : CType) (a : Nat) : Fwd (Raw.volatileRead ctx t a) := by
  unfold Raw.volatileRead; split
  · exact fwd_volatileLoad ctx _ a
  · exact (blind_stuck _).fwd

theorem fwd_volatileWrite (t : CType) (a : Nat) (v : Raw.Val) :
    Fwd (Raw.volatileWrite ctx t a v) := by
  unfold Raw.volatileWrite; split
  · exact fwd_volatileStore ctx _ a v
  · exact (blind_stuck _).fwd

theorem blind_lookupVar (env : Raw.Env) (x : Ident) : Blind (Raw.lookupVar ctx env x) := by
  unfold Raw.lookupVar
  split
  · exact blind_pure _
  · exact blind_stuck _

theorem blind_funcVal (f : Ident) : Blind (Raw.funcVal ctx f) := by
  unfold Raw.funcVal
  split
  · exact blind_pure _
  · exact blind_stuck _

/-- Every operation does the same on a memory that allows more accesses. -/
theorem fwd_eval (env : Raw.Env) (r : Raw.Regs) (o : Op) : Fwd (Raw.Op.eval ctx env r o) := by
  cases o with
  | li => exact (blind_pure _).fwd
  | mv => exact (blind_pure _).fwd
  | alu => exact (blind_ite (blind_pure _) (blind_stuck _)).fwd
  | alui => exact (blind_ite (blind_pure _) (blind_stuck _)).fwd
  | ext => exact (blind_ite (blind_pure _) (blind_stuck _)).fwd
  | la d x => exact (blind_bind (blind_lookupVar ctx env x) fun _ => blind_pure _).fwd
  | lfun d f => exact (blind_bind (blind_funcVal ctx f) fun _ => blind_pure _).fwd
  | toInt d a =>
    simp only [Raw.Op.eval]
    split
    · exact (blind_pure _).fwd
    · exact (blind_stuck _).fwd
  | toPtr d a =>
    simp only [Raw.Op.eval]
    split
    · exact (blind_pure _).fwd
    · exact (blind_stuck _).fwd
  | load d t a off =>
    simp only [Raw.Op.eval]
    split
    · exact fwd_bind (fwd_loadVal ctx t _) fun _ => (blind_pure _).fwd
    · exact (blind_stuck _).fwd
  | store t a off b =>
    simp only [Raw.Op.eval]
    split
    · exact fwd_bind (fwd_storeVal ctx t _ _) fun _ => (blind_pure _).fwd
    · exact (blind_stuck _).fwd
  | vload d k a =>
    simp only [Raw.Op.eval]
    split
    · exact fwd_bind (fwd_volatileRead ctx k _) fun _ => (blind_pure _).fwd
    · exact (blind_stuck _).fwd
  | vstore k a b =>
    simp only [Raw.Op.eval]
    split
    · exact fwd_bind (fwd_volatileWrite ctx k _ _) fun _ => (blind_pure _).fwd
    · exact (blind_stuck _).fwd
  | call => exact (blind_stuck _).fwd

/-- Operations do not look at the function bodies. -/
theorem eval_ctx {B' : Type} (ctx' : Ctx B') (h1 : ctx'.platform = ctx.platform)
    (h2 : ctx'.dm = ctx.dm) (h3 : ctx'.tenv = ctx.tenv) (h4 : ctx'.globals = ctx.globals)
    (h5 : ctx'.funPtrs = ctx.funPtrs) (env : Raw.Env) (r : Raw.Regs) (o : Op) :
    Raw.Op.eval ctx' env r o = Raw.Op.eval ctx env r o := by
  have hx : Raw.xlen ctx' = Raw.xlen ctx := by simp [Raw.xlen, h2]
  cases o <;> simp only [Raw.Op.eval, hx, Raw.loadVal, Raw.storeVal, Raw.volatileRead, Raw.volatileWrite,
    Raw.volatileLoad,
    Raw.volatileStore, Raw.lookupVar, Raw.funcVal, Raw.sizeAt, h1, h2, h3, h4, h5]

end Actions

/-! ## Allocation of declarations -/

/-- The variables of a layout, at frame base `E`. -/
def emap (E : Nat) (env : List (Ident × Nat)) : Raw.Env := env.map fun e => (e.1, E - e.2)

theorem sizeAlignOf_ok {B : Type} {ctx : Ctx B} {t : CType} {M M' : Raw.Mem} {p : Nat × Nat}
    (h : Raw.sizeAlignOf ctx t M = .ok (p, M')) :
    safecc.C.sizeAlign ctx.dm ctx.tenv t = some p ∧ M' = M := by
  unfold Raw.sizeAlignOf at h
  revert h
  cases hq : safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | none => intro h; cases h
  | some q =>
    intro h
    obtain ⟨e1, e2⟩ := rpure_ok h
    subst e1 e2
    exact ⟨rfl, rfl⟩

theorem allocObject_ok {s a : Nat} {M M' : Raw.Mem} {r : AllocId × Nat}
    (h : Raw.allocObject s a M = .ok (r, M')) : M.alloc s a = some (M', r.1, r.2) := by
  unfold Raw.allocObject at h
  obtain ⟨M1, M2, h1, h2⟩ := rbind_ok h
  cases h1
  revert h2
  cases hm : M.alloc s a with
  | none => intro h2; cases h2
  | some q =>
    obtain ⟨m', id, base⟩ := q
    intro h2
    obtain ⟨u, M3, h3, h4⟩ := rbind_ok h2
    cases h3
    cases h4
    rfl

/-- Allocating the declarations of a block puts them where the layout says,
in the last block, which grows down by their bytes. -/
theorem allocObjects_good {B : Type} (ctx : Ctx B) (sz : CType → Nat)
    (hsz : ∀ t s a, safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, a) → sz t = s)
    {top : Nat} {S0 : List Slot} (hi E : Nat) (bs : List Blk) (decls : List (Ident × CType))
    (Lenv : List (Ident × Nat)) (d : Nat) {M M' : Raw.Mem} {r : Raw.Env × List AllocId}
    (hp : ∃ code, M.place = Placement.stack top code) (hg : Good top S0 M (bs ++ [⟨[], E - d, hi⟩]))
    (hd : d ≤ E) (hx : Raw.allocObjects ctx (emap E Lenv) decls M = .ok (r, M')) :
    r.1 = emap E (Stack.place sz decls Lenv d).1 ∧ d ≤ (Stack.place sz decls Lenv d).2 ∧
      (Stack.place sz decls Lenv d).2 ≤ E ∧
      (d < (Stack.place sz decls Lenv d).2 →
        max 4096 M.floor ≤ E - (Stack.place sz decls Lenv d).2) ∧
      Good top S0 M' (bs ++ [⟨r.2, E - (Stack.place sz decls Lenv d).2, hi⟩]) ∧
      Only M M' := by
  unfold Raw.allocObjects at hx
  generalize hI : ([] : List AllocId) = ids0 at hx hg
  clear hI
  induction decls generalizing Lenv ids0 d M with
  | nil =>
    simp only [List.foldlM_nil] at hx
    obtain ⟨e1, e2⟩ := rpure_ok hx
    subst e1 e2
    exact ⟨rfl, Nat.le_refl _, hd, fun h => absurd h (Nat.lt_irrefl _), hg, rfl⟩
  | cons dc ds ih =>
    obtain ⟨x, t⟩ := dc
    simp only [List.foldlM_cons] at hx
    obtain ⟨acc, M1, h1, h2⟩ := rbind_ok hx
    clear hx
    obtain ⟨sa, M2, h3, h4⟩ := rbind_ok h1
    clear h1
    obtain ⟨hsa, e⟩ := sizeAlignOf_ok h3
    subst M2
    obtain ⟨q, M3, h5, h6⟩ := rbind_ok h4
    clear h4
    obtain ⟨e1, e2⟩ := rpure_ok h6
    subst e1 e2
    have ha := allocObject_ok h5
    obtain ⟨eb, hr, h4096, -, eM, hg'⟩ := alloc_good hp hg ha
    have hs : sz t = sa.1 := hsz t sa.1 sa.2 hsa
    have hroom := room_pos (sz t)
    simp only at eb hr
    rw [← hs] at eb hr
    have eb' : q.2 = E - (d + Stack.room (sz t)) := by omega
    have hp' : ∃ code, M1.place = Placement.stack top code := by rw [eM]; exact hp
    have henv : (x, q.2) :: emap E Lenv = emap E ((x, d + Stack.room (sz t)) :: Lenv) := by
      simp only [emap, List.map_cons, eb']
    rw [eb'] at hg'
    rw [henv] at h2
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (Lenv := (x, d + Stack.room (sz t)) :: Lenv)
      (ids0 := q.1 :: ids0) (d := d + Stack.room (sz t)) (hp := hp') (hg := hg')
      (hd := by omega) (hx := h2)
    have hfl : M1.floor = M.floor := by rw [eM]
    rw [hfl] at i4
    refine ⟨i1, by simp only [Stack.place] at i2 ⊢; omega, i3, fun hlt => ?_, i5, ?_⟩
    · rcases Nat.lt_or_ge (d + Stack.room (sz t)) (Stack.place sz ds
        ((x, d + Stack.room (sz t)) :: Lenv) (d + Stack.room (sz t))).2 with h | h
      · exact i4 h
      · have : (Stack.place sz ds ((x, d + Stack.room (sz t)) :: Lenv)
            (d + Stack.room (sz t))).2 = d + Stack.room (sz t) := by omega
        show max 4096 M.floor ≤ E - (Stack.place sz ds ((x, d + Stack.room (sz t)) :: Lenv)
          (d + Stack.room (sz t))).2
        rw [this, ← eb']
        exact h4096
    · rw [i6, eM]

end safecc.Compiler.StackProof
