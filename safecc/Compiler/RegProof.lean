-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Registerise
import safecc.Compiler.RegAct
import safecc.Compiler.Kit

/-!
# Pass 3: correctness of Registerise

The simulation between a flat program and its registerised form
(`safecc.Compiler.Registerise`). The target memory is the source memory
with the registerised objects' bytes erased (`RegMem.erase`); every
action the two programs share commutes with that erasure
(`RegAct`). This file lifts that to flat instructions and builds the
simulation.
-/

namespace safecc.Compiler.RegProof

open safecc.C (Ident CType Value Pointer Env Ctx Act Mem AllocId)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps)
open RegMem RegAct

variable {R : AllocId → Bool}

/-! ## Instructions -/

/-- The precondition for running an instruction normally: the context and
the temporaries it mentions are good, and so is the object an `addrOf`
names. -/
def InstrG (R : AllocId → Bool) (ctx : Ctx Stmt) (env : Env) (tmp : Temps) (i : Instr)
    (m : Mem) : Prop :=
  CtxG R ctx m ∧ (∀ a ∈ i.temps, VG R m (tmp a)) ∧
    ∀ d x, i = .addrOf d x → ∀ q, (env.lookup x <|> ctx.globals.lookup x) = some q →
      PG R m q.prov

theorem stable_InstrG (ctx : Ctx Stmt) (env : Env) (tmp : Temps) (i : Instr) :
    Stable R (InstrG R ctx env tmp i) := by
  intro m m' h ho hl
  exact ⟨stable_CtxG ctx m m' h.1 ho hl, fun a ha => VG.mono (h.2.1 a ha) hl,
    fun d x e q hq => PG.mono (h.2.2 d x e q hq) hl⟩

/-- Carry a stable precondition across an action valid under any
precondition. -/
theorem commQ_keep {α : Type} {F : Mem → Prop} {Q : α → Mem → Prop} {x : Act α}
    (h : CommQ R F Q x) (hF : Stable R F) : CommQ R F (fun a m => Q a m ∧ F m) x :=
  commQ_frame' h hF

/-- `asPtr` of a temporary that the precondition makes good. -/
theorem asPtr_keep {F : Mem → Prop} {v : Value} (hv : ∀ m, F m → VG R m v) (hF : Stable R F) :
    CommQ R F (fun p m => PG R m p.prov ∧ F m) (asPtr v) :=
  commQ_keep (commQ_mono commQ_asPtr hv fun _ _ h => h) hF

/-- Use the goodness of a pointer as the fact that it is outside `R`. -/
theorem commQ_outside {α : Type} {F : Mem → Prop} {Q : α → Mem → Prop} {x : Act α} {p : Pointer}
    (h : Outside R p → CommQ R (fun m => PG R m p.prov ∧ F m) Q x) :
    CommQ R (fun m => PG R m p.prov ∧ F m) Q x :=
  commQ_of_pre (fun _ hm => PG.outside hm.1) h

/-- An instruction other than a call, run on good operands, commutes with
erasure and gives a good value. -/
theorem commQ_eval (ctx : Ctx Stmt) (env : Env) (tmp : Temps) (i : Instr)
    (hc : ∀ d fty f args, i ≠ .call d fty f args) :
    CommQ R (InstrG R ctx env tmp i) (fun v m => VG R m v) (i.eval ctx env tmp) := by
  have hF := stable_InstrG (R := R) ctx env tmp i
  have ht : ∀ a ∈ i.temps, ∀ m, InstrG R ctx env tmp i m → VG R m (tmp a) :=
    fun a ha m h => h.2.1 a ha
  cases i with
  | const d k v => exact commQ_constVal ctx k v
  | bool d b => exact commQ_pure fun _ _ _ => trivial
  | null d => exact commQ_pure fun _ _ _ => trivial
  | addrOf d x =>
    refine commQ_bind (commQ_keep (commQ_lookupVar ctx env x) hF) fun q => ?_
    exact commQ_pure fun m _ h => h.2.2.2 d x rfl q h.1
  | funcAddr d f => exact commQ_mono (commQ_funcVal ctx f) (fun _ h => h.1) fun _ _ h => h
  | member d a kd tag f =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_bind (commQ_keep (commQ_memberPtr ctx p kd tag f) (stable_PG p.prov |>.and hF)
      |> fun h => commQ_mono h (fun _ h => h) fun _ _ h => h) fun q => ?_
    exact commQ_pure fun m _ h => show PG R m q.prov by rw [h.1]; exact h.2.1
  | load d t a =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    exact commQ_outside fun hp => commQ_loadVal ctx t hp
  | unop d op k a => exact commQ_unopVal ctx op k _
  | lnot d a => exact commQ_lnotVal _
  | truth d a => exact commQ_truthVal _
  | cast d dst a =>
    exact commQ_mono (commQ_castVal ctx dst _) (ht a (by simp [Instr.temps])) fun _ _ h => h
  | binop d op k a b =>
    exact commQ_bind (comm_asInt _) fun x => commQ_binopVal ctx op k x _
  | cmp d op a b => exact commQ_bind (comm_asInt _) fun x => commQ_cmpVal op x _
  | ptrCmp d op a b => exact commQ_bind (comm_asPtr _) fun p => commQ_ptrCmpVal op p _
  | ptrAdd d elem a b =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    exact commQ_mono (commQ_ptrAddVal ctx elem p _) (fun _ h => h.1) fun _ _ h => h
  | ptrDiff d elem a b => exact commQ_bind (comm_asPtr _) fun p => commQ_ptrDiffVal ctx elem p _
  | store d t a b =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    exact commQ_outside fun hp => commQ_mono (commQ_assignVal ctx t hp _)
      (fun m h => ht b (by simp [Instr.temps]) m h.2) fun _ _ h => h
  | loadInt d k a =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_outside fun hp => ?_
    exact commQ_bind (commQ_loadInt ctx k hp) fun _ => commQ_pure fun _ _ _ => trivial
  | loadPtr d elem a =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_outside fun hp => ?_
    exact commQ_bind (commQ_loadPtr ctx elem hp) fun q => commQ_pure fun m _ h => (h : PG R m q.prov)
  | assignOp d lk op ck post a old b =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_outside fun hp => ?_
    exact commQ_bind (comm_asInt _) fun o => commQ_assignOpVal ctx lk op ck post hp o _
  | ptrAssignAdd d elem post a old b =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_outside fun hp => ?_
    refine commQ_bind (asPtr_keep (fun m h => ht old (by simp [Instr.temps]) m h.2)
      ((stable_PG _).and hF)) fun o => ?_
    exact commQ_mono (commQ_ptrAssignAddVal ctx elem post hp o _) (fun _ h => h.1) fun _ _ h => h
  | vload d k a =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    exact commQ_outside fun hp => commQ_volatileLoad ctx k hp
  | vstore d k a b =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    exact commQ_outside fun hp => commQ_volatileStore ctx k hp _
  | copy d a => exact commQ_pure fun m _ h => ht a (by simp [Instr.temps]) m h
  | norm d t a =>
    exact commQ_mono (commQ_regVal ctx t _) (ht a (by simp [Instr.temps])) fun _ _ h => h
  | call d fty f args => exact absurd rfl (hc d fty f args)

/-! ## Registerised objects: encoding and decoding -/

open safecc.C (MemByte Allocation DataModel IntKind)

/-- Integer and pointer types have a positive size, as in every target's
data model. -/
def DMPos (dm : DataModel) : Prop := (∀ k, 0 < dm.sizeOf k) ∧ 0 < dm.sizeofPointer

theorem sizeAlignOf_ok {B : Type} {ctx : Ctx B} {t : CType} {m m' : Mem} {r : Nat × Nat}
    (h : sizeAlignOf ctx t m = .ok (r, m')) :
    safecc.C.sizeAlign ctx.dm ctx.tenv t = some r ∧ m' = m := by
  unfold sizeAlignOf at h
  cases hs : safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | none => simp only [hs] at h; cases h
  | some r' => simp only [hs] at h; cases h; exact ⟨rfl, rfl⟩

theorem regType_size {dm : DataModel} {tenv} {t : CType} {s a : Nat} (hdm : DMPos dm)
    (ht : Registerise.regType t = true) (h : safecc.C.sizeAlign dm tenv t = some (s, a)) :
    0 < s := by
  cases t with
  | int k => simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at h
             rw [← h.1]; exact hdm.1 k
  | pointer q t' => simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at h
                    rw [← h.1]; exact hdm.2
  | _ => simp [Registerise.regType] at ht

theorem decodeInt_encodeInt_ok (dm : DataModel) (k : IntKind) (s : Nat) (x : Int) (hs : 0 < s) :
    ∃ n, Mem.decodeInt dm k (Mem.encodeInt s (dm.convert k x)) = .ok n := by
  unfold Mem.decodeInt Mem.encodeInt
  rw [Mem.byteValues_map]
  simp only [bind, Except.bind]
  split
  · rename_i hk
    subst hk
    rw [Mem.leValue_leBytes]
    have hb : dm.convert .bool x = 0 ∨ dm.convert .bool x = 1 := by
      unfold DataModel.convert; simp only [↓reduceIte]; split <;> simp
    have hpow : (2 : Int) ≤ 2 ^ (8 * s) := by
      have h1 : 0 < (2 : Int) ^ (8 * s - 1) := Int.pow_pos (by decide)
      have h2 : (2 : Int) ^ (8 * s) = 2 ^ (8 * s - 1) * 2 := by
        rw [← Int.pow_succ]; congr 1; omega
      omega
    have hle : ((dm.convert .bool x % 2 ^ (8 * s)).toNat % 256 ^ s) ≤ 1 := by
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      rcases hb with hb | hb <;> rw [hb]
      · simp
      · rw [Int.emod_eq_of_lt (by decide) (by omega)]; decide
    simp only [hle, ↓reduceIte]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Decoding the bytes of an encoded integer or pointer succeeds, with a
value that does not depend on the rest of memory. -/
theorem decode_encode {B : Type} {ctx : Ctx B} {t : CType} {s : Nat} {v : Value}
    {bs : List MemByte} {m m' : Mem} (hs : 0 < s) (ht : Registerise.regType t = true)
    (h : encodeVal ctx t s v m = .ok (bs, m')) :
    m' = m ∧ bs.length = s ∧ ∃ w, ∀ m0, decodeVal ctx t bs m0 = .ok (w, m0) := by
  cases t with
  | int k =>
    cases v with
    | int k' x =>
      simp only [encodeVal] at h
      cases h
      refine ⟨rfl, by simp [Mem.encodeInt, Mem.leBytes_length], ?_⟩
      obtain ⟨n, hn⟩ := decodeInt_encodeInt_ok ctx.dm k s x hs
      exact ⟨.int k n, fun m0 => by simp [decodeVal, hn, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, liftUB, pure, StateT.pure, Except.pure, Except.bind]⟩
    | _ => simp [encodeVal, stuck, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h <;> cases h
  | pointer q t' =>
    cases v with
    | ptr p =>
      simp only [encodeVal] at h
      cases h
      refine ⟨rfl, by simp [Mem.encodePtr, Mem.leBytes_length], ?_⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      refine ⟨.ptr ⟨p.prov, Mem.leValue (Mem.leBytes (s' + 1) p.addr)⟩, fun m0 => ?_⟩
      have hd : m0.decodePtr (Mem.encodePtr (s' + 1) p) =
          .ok ⟨p.prov, Mem.leValue (Mem.leBytes (s' + 1) p.addr)⟩ := by
        unfold Mem.decodePtr Mem.encodePtr
        rw [Mem.byteValues_map]
        simp only [bind, Except.bind, Mem.leBytes, List.map_cons]
        rw [ite_eq_left]
        · rfl
        · simp
      simp [decodeVal, hd, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftUB,
        pure, StateT.pure, Except.pure, Except.bind]
    | _ => simp [encodeVal, stuck, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h <;> cases h
  | _ => simp [Registerise.regType] at ht

end safecc.Compiler.RegProof
