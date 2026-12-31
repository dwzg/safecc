-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackAct

/-!
# Pass 8, struct values: actions below `top`

The translation of `safecc.Compiler.Agg` keeps struct values in buffers from
`top` up, where no object lies. The target memory is the source memory
with other bytes from `top` up (`mixB`). Every access the program makes is
checked (`Raw.access`) to lie in an object, and every object lies below
`top` (`Fits`), so every operation does the same on both memories
(`LowP`).
-/

namespace safecc.Compiler.AggProof

open safecc.C (Ident CType Ctx Slot Placement)
open Sel (Op)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable (top : Nat)

/-- `M` with the bytes `B` from `top` up. -/
def mixB (M : Raw.Mem) (B : Nat → UInt8) : Raw.Mem :=
  { M with bytes := fun x => if x < top then M.bytes x else B x }

/-- Every object and the range of automatic objects lie below `top`. A
function is not an object (§6.2.5p1) and may lie elsewhere. -/
def Fits (M : Raw.Mem) : Prop := M.autoHi ≤ top ∧ 
  ∀ (i : Nat) (s : Slot), M.slots[i]? = some s → i ∉ M.funs → s.base + s.size ≤ top

variable {top}

theorem fits_access {M : Raw.Mem} (h : Fits top M) {a n : Nat}
    (hc : M.canAccess a n = true) : a + n ≤ top := by
  rcases (Raw.Mem.canAccess_iff M a n).1 hc with ⟨-, -, h3⟩ | ⟨i, s, hs, hf, -, -, h4⟩
  · exact Nat.le_trans h3 h.1
  · exact Nat.le_trans h4 (h.2 i s hs hf)

theorem mixB_canAccess (M : Raw.Mem) (B : Nat → UInt8) (a n : Nat) :
    (mixB top M B).canAccess a n = M.canAccess a n := rfl

theorem mixB_read {M : Raw.Mem} {B : Nat → UInt8} {a n : Nat} (h : a + n ≤ top) :
    (mixB top M B).read a n = M.read a n := by
  unfold Raw.Mem.read
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  simp only [mixB, show a + i < top by omega, ↓reduceIte]

theorem mixB_write {M : Raw.Mem} {B : Nat → UInt8} {a : Nat} {bs : List UInt8}
    (h : a + bs.length ≤ top) : (mixB top M B).write a bs = mixB top (M.write a bs) B := by
  simp only [mixB, Raw.Mem.write]
  congr 1
  funext x
  by_cases hx : x < top
  · simp only [hx, ↓reduceIte]
  · have : ¬(a ≤ x ∧ x < a + bs.length) := by omega
    simp only [hx, this, ↓reduceIte]

theorem mixB_mixB (M : Raw.Mem) (B B' : Nat → UInt8) :
    mixB top (mixB top M B) B' = mixB top M B' := by
  simp only [mixB]
  congr 1
  funext x
  by_cases hx : x < top <;> simp [hx]

theorem mixB_self (M : Raw.Mem) : mixB top M M.bytes = M := by
  simp only [mixB]
  cases M
  congr 1
  funext x
  by_cases hx : x < top <;> simp [hx]

/-! ## Actions below `top` -/

/-- An action that, from a memory satisfying `P`, keeps `Fits` and does the
same on a memory whose bytes from `top` up differ. -/
def LowP (P : Raw.Mem → Prop) {α : Type} (x : Raw.Act α) : Prop :=
  ∀ M a M1, Fits top M → P M → x M = .ok (a, M1) →
    Fits top M1 ∧ ∀ B, x (mixB top M B) = .ok (a, mixB top M1 B)

/-- An action below `top` from any memory. -/
abbrev Low {α : Type} (x : Raw.Act α) : Prop := LowP (top := top) (fun _ => True) x

variable {P Q : Raw.Mem → Prop}

theorem LowP.mono {α : Type} {x : Raw.Act α} (h : LowP (top := top) P x)
    (hq : ∀ M, Q M → P M) : LowP (top := top) Q x :=
  fun M a M1 hf hp hx => h M a M1 hf (hq M hp) hx

theorem LowP.run {α : Type} {x : Raw.Act α} (h : LowP (top := top) P x) {M M1 : Raw.Mem}
    {a : α} (hf : Fits top M) (hp : P M) (hx : x M = .ok (a, M1)) (B : Nat → UInt8) :
    x (mixB top M B) = .ok (a, mixB top M1 B) :=
  (h M a M1 hf hp hx).2 B

theorem LowP.fits {α : Type} {x : Raw.Act α} (h : LowP (top := top) P x) {M M1 : Raw.Mem}
    {a : α} (hf : Fits top M) (hp : P M) (hx : x M = .ok (a, M1)) : Fits top M1 :=
  (h M a M1 hf hp hx).1

theorem lowP_pure {α : Type} (a : α) : LowP (top := top) P (pure a : Raw.Act α) := by
  intro M b M1 hf _ hx
  obtain ⟨rfl, rfl⟩ := rpure_ok hx
  exact ⟨hf, fun _ => rfl⟩

theorem lowP_throw {α : Type} (e : safecc.C.Fault) :
    LowP (top := top) P (throw e : Raw.Act α) := by
  intro M b M1 _ _ hx
  cases hx

theorem lowP_stuck {α : Type} (msg : String) :
    LowP (top := top) P (Raw.stuck msg : Raw.Act α) := lowP_throw _

theorem lowP_bind {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β}
    (hx : LowP (top := top) P x) (hk : ∀ M a M1, P M → x M = .ok (a, M1) → P M1)
    (hf : ∀ a, LowP (top := top) P (f a)) : LowP (top := top) P (x >>= f) := by
  intro M b M2 hfm hp h
  obtain ⟨a, M1, h1, h2⟩ := rbind_ok h
  have f1 := hx.fits hfm hp h1
  have p1 := hk M a M1 hp h1
  refine ⟨(hf a).fits f1 p1 h2, fun B => ?_⟩
  rw [rbind_of (hx.run hfm hp h1 B)]
  exact (hf a).run f1 p1 h2 B

theorem low_bind {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β}
    (hx : Low (top := top) x) (hf : ∀ a, Low (top := top) (f a)) : Low (top := top) (x >>= f) :=
  lowP_bind hx (fun _ _ _ _ _ => trivial) hf

theorem lowP_ite {α : Type} {c : Prop} [Decidable c] {x y : Raw.Act α}
    (hx : LowP (top := top) P x) (hy : LowP (top := top) P y) :
    LowP (top := top) P (if c then x else y) := by
  split
  · exact hx
  · exact hy

/-- A change of the memory that keeps the slots and the range of automatic
objects and commutes with `mixB`. -/
theorem lowP_modify (f : Raw.Mem → Raw.Mem)
    (hk : ∀ M, P M → Fits top M → Fits top (f M))
    (hf : ∀ M B, P M → Fits top M → f (mixB top M B) = mixB top (f M) B) :
    LowP (top := top) P (modify f : Raw.Act PUnit) := by
  intro M u M1 hfm hp hx
  cases hx
  exact ⟨hk M hp hfm, fun B => by
    show Except.ok ((), f (mixB top M B)) = Except.ok ((), mixB top (f M) B)
    rw [hf M B hp hfm]⟩

/-- Reading the memory, where what is read does not depend on the bytes
from `top` up. -/
theorem lowP_get {α : Type} (f : Raw.Mem → Raw.Act α)
    (hf : ∀ M B, P M → Fits top M → f (mixB top M B) = f M)
    (hb : ∀ M0, LowP (top := top) P (f M0)) : LowP (top := top) P (get >>= f) := by
  intro M a M1 hfm hp hx
  have hx' : f M M = .ok (a, M1) := hx
  refine ⟨(hb M).fits hfm hp hx', fun B => ?_⟩
  show f (mixB top M B) (mixB top M B) = _
  rw [hf M B hp hfm]
  exact (hb M).run hfm hp hx' B

/-- An access check, then an action that may rely on it. -/
theorem lowP_access {β : Type} (a n : Nat) {y : Unit → Raw.Act β}
    (hy : LowP (top := top) (fun M => P M ∧ M.canAccess a n = true) (y ())) :
    LowP (top := top) P (Raw.access a n >>= y) := by
  intro M b M1 hfm hp hx
  obtain ⟨u, M2, h1, h2⟩ := rbind_ok hx
  unfold Raw.access at h1
  obtain ⟨M3, M4, h3, h4⟩ := rbind_ok h1
  cases h3
  revert h4
  cases hc : M.canAccess a n with
  | false => intro h4; cases h4
  | true =>
    intro h4
    obtain ⟨-, e⟩ := rpure_ok h4
    subst M2
    refine ⟨hy.fits hfm ⟨hp, hc⟩ h2, fun B => ?_⟩
    have ha : Raw.access a n (mixB top M B) = .ok ((), mixB top M B) := by
      unfold Raw.access
      change (if (mixB top M B).canAccess a n = true then (pure () : Raw.Act Unit)
        else Raw.stuck "raw: access outside every object") (mixB top M B) = _
      rw [mixB_canAccess, hc]
      rfl
    rw [rbind_of ha]
    exact hy.run hfm ⟨hp, hc⟩ h2 B

theorem lowP_write (a n : Nat) (bs : List UInt8) (hl : bs.length ≤ n) :
    LowP (top := top) (fun M => P M ∧ M.canAccess a n = true)
      (modify fun m => m.write a bs : Raw.Act PUnit) :=
  lowP_modify _ (fun _ _ hf => hf) fun M B hp hf => by
    have := fits_access hf hp.2
    exact mixB_write (by omega)

theorem lowP_events (f : List safecc.C.Event → List safecc.C.Event) :
    LowP (top := top) P (modify fun m => { m with events := f m.events } : Raw.Act PUnit) :=
  lowP_modify _ (fun _ _ hf => hf) fun _ _ _ _ => rfl

/-! ## The primitive actions -/

section Actions

variable {B : Type} (ctx : Ctx B)

theorem lowP_sizeAlignOf (t : CType) : LowP (top := top) P (Raw.sizeAlignOf ctx t) := by
  unfold Raw.sizeAlignOf
  cases safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | some p => exact lowP_pure _
  | none => exact lowP_stuck _

/-- Binding a pure-or-stuck size. -/
theorem lowP_size_bind {β : Type} (t : CType) {f : Nat × Nat → Raw.Act β}
    (hf : ∀ p, LowP (top := top) P (f p)) : LowP (top := top) P (Raw.sizeAlignOf ctx t >>= f) := by
  refine lowP_bind (lowP_sizeAlignOf ctx t) (fun M a M1 hp h => ?_) hf
  unfold Raw.sizeAlignOf at h
  revert h
  cases safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | some p => intro h; cases h; exact hp
  | none => intro h; cases h

/-- Binding the size for an access. -/
theorem lowP_sizeAt_bind {β : Type} (t : CType) (a : Nat) {f : Nat × Nat → Raw.Act β}
    (hf : ∀ p, LowP (top := top) P (f p)) : LowP (top := top) P (Raw.sizeAt ctx t a >>= f) := by
  have h1 : LowP (top := top) P (Raw.sizeAt ctx t a) := by
    unfold Raw.sizeAt
    cases safecc.C.sizeAlign ctx.dm ctx.tenv t with
    | some p => exact lowP_ite (lowP_stuck _) (lowP_pure _)
    | none => exact lowP_stuck _
  refine lowP_bind h1 (fun M x M1 hp h => ?_) hf
  unfold Raw.sizeAt at h
  revert h
  cases safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | some p =>
    intro h
    dsimp only at h
    split at h
    · cases h
    · cases h; exact hp
  | none => intro h; cases h

theorem low_loadVal (t : CType) (a : Nat) : Low (top := top) (Raw.loadVal ctx t a) := by
  unfold Raw.loadVal
  refine lowP_sizeAt_bind ctx t a fun p => ?_
  rcases p with ⟨s, al⟩
  refine lowP_access a s (lowP_get _ (fun M B hp hf => ?_) fun M => ?_)
  · rw [mixB_read (fits_access hf hp.2)]
  · cases t <;> first | exact lowP_pure _ | exact lowP_stuck _

theorem low_storeVal (t : CType) (a : Nat) (v : Raw.Val) :
    Low (top := top) (Raw.storeVal ctx t a v) := by
  unfold Raw.storeVal
  refine lowP_sizeAt_bind ctx t a fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  have hw : ∀ bs : List UInt8, bs.length ≤ s → LowP (top := top) (fun _ => True)
      (Raw.access a s >>= fun _ => modify fun m => m.write a bs) :=
    fun bs hl => lowP_access a s (lowP_write a s bs hl)
  have hb : ∀ (x : Raw.Act (List UInt8)), LowP (top := top) (fun _ => True) x →
      (∀ M bs M1, x M = .ok (bs, M1) → bs.length = s ∧ M1 = M) →
      LowP (top := top) (fun _ => True)
        (x >>= fun bs => Raw.access a s >>= fun _ => modify fun m => m.write a bs) := by
    intro x hx hl M u M2 hfm hp h
    obtain ⟨bs, M1, h1, h2⟩ := rbind_ok h
    obtain ⟨e1, rfl⟩ := hl M bs M1 h1
    refine ⟨(hw bs (by omega)).fits hfm trivial h2, fun B => ?_⟩
    rw [rbind_of (hx.run hfm trivial h1 B)]
    exact (hw bs (by omega)).run hfm trivial h2 B
  cases t <;> cases v <;> (try dsimp only) <;> first
    | exact hb _ (lowP_pure _) fun M bs M1 h => by
        cases h; exact ⟨safecc.C.Mem.leBytes_length _ _, rfl⟩
    | exact hb _ (lowP_stuck _) fun M bs M1 h => by cases h
    | (split
       · rename_i hlen
         exact hb _ (lowP_pure _) fun M bs M1 h => by
           cases h; exact ⟨hlen, rfl⟩
       · exact hb _ (lowP_stuck _) fun M bs M1 h => by cases h)

theorem keepP_pure {α : Type} (x : α) :
    ∀ M a M1, P M → (pure x : Raw.Act α) M = .ok (a, M1) → P M1 := by
  intro M a M1 hp h; cases h; exact hp

theorem low_volatileLoad (k : safecc.C.IntKind) (a : Nat) :
    Low (top := top) (Raw.volatileLoad ctx k a) := by
  unfold Raw.volatileLoad
  refine lowP_sizeAt_bind ctx _ a fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  refine lowP_ite ?_ ?_
  · refine lowP_get _ (fun _ _ _ _ => rfl) fun M0 => ?_
    exact lowP_bind (lowP_pure _) (keepP_pure _) fun x =>
      lowP_bind (lowP_events _) (fun _ _ _ hp h => by cases h; exact hp) fun _ => lowP_pure _
  · refine lowP_access a s (lowP_get _ (fun M B hp hf => ?_) fun M0 => ?_)
    · simp only [mixB_read (fits_access hf hp.2)]
    · exact lowP_bind (lowP_pure _) (keepP_pure _) fun x =>
        lowP_bind (lowP_events _) (fun _ _ _ hp h => by cases h; exact hp) fun _ => lowP_pure _

theorem low_volatileStore (k : safecc.C.IntKind) (a : Nat) (v : Raw.Val) :
    Low (top := top) (Raw.volatileStore ctx k a v) := by
  unfold Raw.volatileStore
  refine lowP_sizeAt_bind ctx _ a fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  have hj : ∀ x : Int, Low (top := top)
      (if safecc.C.Interp.inDevice ctx.platform a s = true then
        (modify fun m => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vwrite a s x ++ m.events } : Raw.Act Unit)
      else do
        Raw.access a s
        let r ← (modify fun m => m.write a (safecc.C.Mem.leBytes s (x % 2 ^ (8 * s)).toNat) :
          Raw.Act PUnit)
        (modify fun m => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vwrite a s x ++ m.events } : Raw.Act Unit)) :=
    fun x => lowP_ite (lowP_events _) (lowP_access a s (lowP_bind
      (lowP_write a s _ (Nat.le_of_eq (safecc.C.Mem.leBytes_length _ _)))
      (fun _ _ _ hp h => by cases h; exact hp) fun _ => lowP_events _))
  cases v <;> first
    | exact lowP_bind (lowP_pure _) (keepP_pure _) fun x => hj x
    | exact lowP_bind (lowP_stuck _) (fun _ _ _ _ h => by cases h) fun x => hj x

theorem low_volatileRead (t : CType) (a : Nat) :
    Low (top := top) (Raw.volatileRead ctx t a) := by
  unfold Raw.volatileRead; split
  · exact low_volatileLoad ctx _ a
  · exact lowP_stuck _

theorem low_volatileWrite (t : CType) (a : Nat) (v : Raw.Val) :
    Low (top := top) (Raw.volatileWrite ctx t a v) := by
  unfold Raw.volatileWrite; split
  · exact low_volatileStore ctx _ a v
  · exact lowP_stuck _

theorem low_lookupVar (env : Raw.Env) (x : Ident) : Low (top := top) (Raw.lookupVar ctx env x) := by
  unfold Raw.lookupVar
  split
  · exact lowP_pure _
  · exact lowP_stuck _

theorem low_funcVal (f : Ident) : Low (top := top) (Raw.funcVal ctx f) := by
  unfold Raw.funcVal
  split
  · exact lowP_pure _
  · exact lowP_stuck _

/-- Every operation does the same on a memory whose bytes from `top` up
differ. -/
theorem low_eval (env : Raw.Env) (r : Raw.Regs) (o : Op) :
    Low (top := top) (Raw.Op.eval ctx env r o) := by
  cases o with
  | li => exact lowP_pure _
  | mv => exact lowP_pure _
  | alu => exact lowP_ite (lowP_pure _) (lowP_stuck _)
  | alui => exact lowP_ite (lowP_pure _) (lowP_stuck _)
  | ext => exact lowP_ite (lowP_pure _) (lowP_stuck _)
  | la d x => exact low_bind (low_lookupVar ctx env x) fun _ => lowP_pure _
  | lfun d f => exact low_bind (low_funcVal ctx f) fun _ => lowP_pure _
  | toInt d a =>
    simp only [Raw.Op.eval]
    split
    · exact lowP_pure _
    · exact lowP_stuck _
  | toPtr d a =>
    simp only [Raw.Op.eval]
    split
    · exact lowP_pure _
    · exact lowP_stuck _
  | load d t a off =>
    exact lowP_ite (low_bind (low_loadVal ctx t _) fun _ => lowP_pure _) (lowP_stuck _)
  | store t a off b =>
    exact lowP_ite (low_bind (low_storeVal ctx t _ _) fun _ => lowP_pure _) (lowP_stuck _)
  | vload d k a =>
    exact lowP_ite (low_bind (low_volatileRead ctx k _) fun _ => lowP_pure _) (lowP_stuck _)
  | vstore k a b =>
    exact lowP_ite (low_bind (low_volatileWrite ctx k _ _) fun _ => lowP_pure _) (lowP_stuck _)
  | call => exact lowP_stuck _

end Actions

end safecc.Compiler.AggProof
