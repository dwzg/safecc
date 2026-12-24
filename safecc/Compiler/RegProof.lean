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

theorem commQ_arithOkVal {P : Mem → Prop} (ctx : Ctx Stmt) (op : safecc.C.DataModel.ArithOp)
    (k : safecc.C.IntKind) (a : Int) (v : Value) :
    CommQ R P (fun w m => VG R m w) (Flat.arithOkVal ctx op k a v) := by
  unfold Flat.arithOkVal; comm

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
    exact commQ_bind (comm_asIntOf _ _) fun x => commQ_binopVal ctx op k x _
  | cmp d op k a b => exact commQ_bind (comm_asIntOf _ _) fun x => commQ_cmpVal op k x _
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
    exact commQ_loadVal ctx (.int k) hp
  | loadPtr d elem a =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_outside fun hp => ?_
    exact commQ_bind (commQ_loadPtr ctx elem hp) fun q => commQ_pure fun m _ h => (h : PG R m q.prov)
  | assignOp d lk op ck post a old b =>
    refine commQ_bind (asPtr_keep (ht a (by simp [Instr.temps])) hF) fun p => ?_
    refine commQ_outside fun hp => ?_
    exact commQ_mono (commQ_assignOpVal ctx lk op ck post hp _ _)
      (fun m h => ht old (by simp [Instr.temps]) m h.2) fun _ _ h => h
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
    exact commQ_outside fun hp => commQ_mono (commQ_volatileStore ctx k hp _)
      (fun m h => ht b (by simp [Instr.temps]) m h.2) fun _ _ h => h
  | copy d a => exact commQ_pure fun m _ h => ht a (by simp [Instr.temps]) m h
  | norm d t a =>
    exact commQ_mono (commQ_regVal ctx t _) (ht a (by simp [Instr.temps])) fun _ _ h => h
  | arithOk d op k a b =>
    exact commQ_bind (comm_asIntOf _ _) fun x => commQ_arithOkVal ctx op k x _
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
    (hk : ∀ k, t = .int k → s = ctx.dm.sizeOf k)
    (h : encodeVal ctx t s v m = .ok (bs, m')) :
    m' = m ∧ bs.length = s ∧ (∀ m0, encodeVal ctx t s v m0 = .ok (bs, m0)) ∧
      ∃ w, ∀ m0, decodeVal ctx t bs m0 = .ok (w, m0) := by
  cases t with
  | int k =>
    cases v with
    | int k' x =>
      simp only [encodeVal] at h
      cases h
      refine ⟨rfl, by simp [Mem.encodeInt, Mem.leBytes_length], fun _ => rfl, ?_⟩
      obtain ⟨n, hn⟩ := decodeInt_encodeInt_ok ctx.dm k s x hs
      refine ⟨.int k n, fun m0 => Kit.bind_ok_of (m1 := m0) rfl ?_⟩
      show liftUB (decodeIntVal ctx.dm k _) m0 = _
      rw [Kit.decodeIntVal_encodeInt, hn]; rfl
    | byte k' x tg =>
      simp only [encodeVal] at h
      split at h
      · rename_i hc
        cases h
        refine ⟨rfl, ?_, fun _ => by simp only [encodeVal, hc, ↓reduceIte]; rfl, ?_⟩
        · have hc' : k.isChar = true := (Bool.and_eq_true _ _ ▸ hc).1
          rw [hk k rfl]
          cases k <;> first | rfl | cases hc'
        · obtain ⟨y, hy⟩ := Kit.decodeIntVal_tagByte (dm := ctx.dm) hc x tg
          refine ⟨.byte k y tg, fun m0 => Kit.bind_ok_of (m1 := m0) rfl ?_⟩
          show liftUB (decodeIntVal ctx.dm k _) m0 = _
          rw [hy]; rfl
      · cases h
    | _ => simp [encodeVal, stuck, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h <;> cases h
  | pointer q t' =>
    cases v with
    | ptr p =>
      simp only [encodeVal] at h
      cases h
      refine ⟨rfl, by simp [Mem.encodePtr, Mem.leBytes_length], fun _ => rfl, ?_⟩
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

/-! ## Registerised objects in memory -/

open safecc.C (Allocation)

theorem liftUB_ok {α : Type} {e : Except safecc.C.UB α} {a : α} {m m' : Mem}
    (h : liftUB e m = .ok (a, m')) : e = .ok a ∧ m' = m := by
  cases e with
  | error u => cases h
  | ok b => cases h; exact ⟨rfl, rfl⟩

theorem get_ok {m m1 m' : Mem} (h : (get : Act Mem) m = .ok (m1, m')) : m1 = m ∧ m' = m := by
  cases h; exact ⟨rfl, rfl⟩

theorem set_ok {m m1 m' : Mem} {u : PUnit} (h : (set m1 : Act PUnit) m = .ok (u, m')) : m' = m1 := by
  cases h; rfl

theorem decodeVal_state {B : Type} {ctx : Ctx B} {t : CType} {bs : List MemByte} {v : Value}
    {m m' : Mem} (h : decodeVal ctx t bs m = .ok (v, m')) : m' = m := by
  unfold decodeVal at h
  obtain ⟨m1, m2, hg, h0⟩ := Kit.bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok hg
  cases t with
  | int k => exact (liftUB_ok h0).2
  | pointer q t' =>
    obtain ⟨x, m3, h1, h2⟩ := Kit.bind_ok h0
    obtain ⟨-, rfl⟩ := liftUB_ok h1
    cases h2; rfl
  | composite kd tag => cases h0; rfl
  | float k =>
    cases k with
    | longDouble => cases h0; rfl
    | _ =>
      obtain ⟨x, m3, h1, h2⟩ := Kit.bind_ok h0
      obtain ⟨-, rfl⟩ := liftUB_ok h1
      cases h2; rfl
  | _ => cases h0

/-- The bytes of a registerised object `a` of type `t` hold `T`: every
successful decoding of them gives `T`. Uninitialised bytes, which never
decode, hold every value. -/
def RegObj {B : Type} (ctx : Ctx B) (t : CType) (T : Value) (a : Allocation) : Prop :=
  ∀ s al, safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, al) →
    ∀ v m0 m1, decodeVal ctx t (a.bytes.take s) m0 = .ok (v, m1) → v = T

theorem check_base {m : Mem} {i : AllocId} {a : Allocation} {n al : Nat} {r : AllocId × Nat}
    (ha : m.allocs[i]? = some a) (h : m.check ⟨.alloc i, a.base⟩ n al = .ok r) : r = (i, 0) := by
  unfold Mem.check at h
  simp only [ha] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; simp

theorem loadBytes_base {m : Mem} {i : AllocId} {a : Allocation} {n al : Nat}
    {bs : List MemByte} (ha : m.allocs[i]? = some a)
    (h : m.loadBytes ⟨.alloc i, a.base⟩ n al = .ok bs) : bs = a.bytes.take n := by
  unfold Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain rfl := check_base ha hr
    simp only [ha] at h
    cases h; simp

theorem storeBytes_base {m m' : Mem} {i : AllocId} {a : Allocation} {bs : List MemByte} {al : Nat}
    (ha : m.allocs[i]? = some a) (h : m.storeBytes ⟨.alloc i, a.base⟩ bs al = .ok m') :
    m' = { m with allocs := m.allocs.set i { a with bytes := bs ++ a.bytes.drop bs.length } } := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain rfl := check_base ha hr
    simp only [ha] at h
    split at h
    · cases h
    · cases h; simp [Mem.writeAt]

/-- Loading a registerised object gives the value it holds. -/
theorem loadVal_reg {B : Type} {ctx : Ctx B} {t : CType} {T v : Value} {m m' : Mem} {i : AllocId}
    {a : Allocation} (ha : m.allocs[i]? = some a) (hr : RegObj ctx t T a)
    (h : loadVal ctx t ⟨.alloc i, a.base⟩ m = .ok (v, m')) : v = T ∧ m' = m := by
  unfold loadVal at h
  obtain ⟨⟨s, al⟩, m1, h1, h2⟩ := Kit.bind_ok h
  obtain ⟨hsa, rfl⟩ := sizeAlignOf_ok h1
  obtain ⟨m2, m3, hg, h3⟩ := Kit.bind_ok h2
  obtain ⟨rfl, rfl⟩ := get_ok hg
  obtain ⟨bs, m4, hl, h4⟩ := Kit.bind_ok h3
  obtain ⟨hl, rfl⟩ := liftUB_ok hl
  obtain rfl := loadBytes_base ha hl
  have hd := h4
  exact ⟨hr s al hsa v _ _ hd, decodeVal_state hd⟩

/-- What loading a registerised object reads is good. -/
theorem loadVal_reg_good {B : Type} {ctx : Ctx B} {t : CType} {v : Value} {m m' : Mem}
    {i : AllocId} {a : Allocation} (ho : Ok R m) (ha : m.allocs[i]? = some a)
    (h : loadVal ctx t ⟨.alloc i, a.base⟩ m = .ok (v, m')) : VG R m v := by
  unfold loadVal at h
  obtain ⟨⟨s, al⟩, m1, h1, h2⟩ := Kit.bind_ok h
  obtain ⟨hsa, rfl⟩ := sizeAlignOf_ok h1
  obtain ⟨m2, m3, hg, h3⟩ := Kit.bind_ok h2
  obtain ⟨rfl, rfl⟩ := get_ok hg
  obtain ⟨bs, m4, hl, h4⟩ := Kit.bind_ok h3
  obtain ⟨hl, rfl⟩ := liftUB_ok hl
  obtain rfl := loadBytes_base ha hl
  have hd := h4
  have hbs : ∀ b ∈ a.bytes.take s, BG R _ b := fun b hb =>
    ho.bytes a (List.mem_of_getElem? ha) b (List.mem_of_mem_take hb)
  have := ((commQ_decodeVal (R := R) ctx t (a.bytes.take s)) _ ho hbs).2 v m' hd
  rw [← decodeVal_state hd]
  exact this.2.2.2

theorem loadVal_int {B : Type} {ctx : Ctx B} {k : safecc.C.IntKind} {p : Pointer} {v : Value}
    {m m' : Mem} (h : loadVal ctx (.int k) p m = .ok (v, m')) :
    (∃ n, v = .int k n) ∨ ∃ n t, v = .byte k n t := by
  unfold loadVal at h
  obtain ⟨_, _, _, h2⟩ := Kit.bind_ok h
  obtain ⟨_, _, _, h3⟩ := Kit.bind_ok h2
  obtain ⟨_, _, _, h4⟩ := Kit.bind_ok h3
  rcases Kit.decodeIntVal_ok (liftUB_ok h4).1 with ⟨n, h, -⟩ | ⟨n, t, h, -⟩
  · exact .inl ⟨n, h⟩
  · exact .inr ⟨n, t, h⟩

theorem loadVal_ptr {B : Type} {ctx : Ctx B} {q : safecc.C.Quals} {t : CType} {p : Pointer}
    {v : Value} {m m' : Mem} (h : loadVal ctx (.pointer q t) p m = .ok (v, m')) :
    ∃ p', v = .ptr p' := by
  unfold loadVal at h
  obtain ⟨_, _, _, h2⟩ := Kit.bind_ok h
  obtain ⟨_, _, _, h3⟩ := Kit.bind_ok h2
  obtain ⟨_, _, _, h4⟩ := Kit.bind_ok h3
  obtain ⟨n, _, _, h5⟩ := Kit.bind_ok h4
  cases h5
  exact ⟨n, rfl⟩

theorem storeVal_eq {B : Type} (ctx : Ctx B) (t : CType) (p : Pointer) (v : Value) :
    storeVal ctx t p v = (do
      let (s, a) ← sizeAlignOf ctx t
      let bs ← encodeVal ctx t s v
      let m ← get
      set (← liftUB (m.storeBytes p bs a))) := by
  unfold storeVal encodeVal
  congr 1; funext sa; obtain ⟨s, a⟩ := sa
  cases t with
  | float k => cases k <;> cases v <;> first | rfl | (dsimp only; split <;> rfl)
  | _ => cases v <;> first | rfl | (dsimp only; split <;> rfl)

theorem erase_set_reg {m : Mem} {i : AllocId} {a : Allocation} (hi : R i = true)
    (ha : m.allocs[i]? = some a) (bs : List MemByte) :
    erase R { m with allocs := m.allocs.set i { a with bytes := bs } } = erase R m := by
  refine mem_ext (fun j => ?_) rfl rfl rfl rfl rfl
  rw [erase_get, erase_get]
  simp only [List.getElem?_set]
  split
  · rename_i hj
    subst hj
    have hlt : i < m.allocs.length := (List.getElem?_eq_some_iff.mp ha).1
    rw [ha]
    simp [eraseA, hi, hlt]
  · rfl

theorem get_set_ne {m : Mem} {i j : AllocId} {a : Allocation} (hj : j ≠ i) :
    ({ m with allocs := m.allocs.set i a } : Mem).allocs[j]? = m.allocs[j]? := by
  simp only [List.getElem?_set]
  split
  · rename_i h; exact absurd h.symm hj
  · rfl

/-- Storing into a registerised object: the target computes the value the
object then holds with `regVal`, on any memory; the erased memory does not
change; and the object holds that value. -/
theorem storeVal_reg {B : Type} {ctx : Ctx B} {t : CType} {v : Value} {m m' : Mem} {i : AllocId}
    {a : Allocation} (hdm : DMPos ctx.dm) (ht : Registerise.regType t = true)
    (ha : m.allocs[i]? = some a) (hi : R i = true) (ho : Ok R m) (hv : VG R m v)
    (h : storeVal ctx t ⟨.alloc i, a.base⟩ v m = .ok ((), m')) :
    ∃ w, (∀ m0, regVal ctx t v m0 = .ok (w, m0)) ∧ erase R m' = erase R m ∧ Ok R m' ∧
      m'.allocs.length = m.allocs.length ∧ (∀ j, j ≠ i → m'.allocs[j]? = m.allocs[j]?) ∧
      ∃ bs, m'.allocs[i]? = some { a with bytes := bs } ∧ RegObj ctx t w { a with bytes := bs } := by
  rw [storeVal_eq] at h
  obtain ⟨⟨s, al⟩, m1, h1, h2⟩ := Kit.bind_ok h
  obtain ⟨hsa, e1⟩ := sizeAlignOf_ok h1
  subst m1
  have hs := regType_size hdm ht hsa
  obtain ⟨bs, m2, h3, h4⟩ := Kit.bind_ok h2
  obtain ⟨e2, hlen, henc, w, hw⟩ := decode_encode hs ht (fun k hk => by
    subst hk; simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hsa; exact hsa.1.symm) h3
  subst m2
  have hgood : ∀ b ∈ bs, BG R m b :=
    ((encodeVal_good (R := R) ctx (t := t) (s := s) (v := v)) m ho hv).2 bs m h3 |>.2.2.2
  obtain ⟨m3, m4, hg, h5⟩ := Kit.bind_ok h4
  obtain ⟨e3, e4⟩ := get_ok hg
  subst m3 m4
  obtain ⟨m5, m6, h6, h7⟩ := Kit.bind_ok h5
  obtain ⟨hst, e6⟩ := liftUB_ok h6
  subst m6
  have e7 := set_ok h7
  subst m'
  have e8 := storeBytes_base ha hst
  subst m5
  refine ⟨w, fun m0 => ?_, erase_set_reg hi ha _, (Ok.store ho hgood hst).1, by simp,
    fun j hj => get_set_ne hj, bs ++ a.bytes.drop bs.length,
    by simp [(List.getElem?_eq_some_iff.mp ha).1], ?_⟩
  · unfold regVal
    exact Kit.bind_ok_of (m1 := m0) (by simp [sizeAlignOf, hsa]; rfl)
      (Kit.bind_ok_of (henc m0) (hw m0))
  · intro s' al' hsa' v' m0 m1 hd
    rw [hsa] at hsa'
    cases hsa'
    have : (bs ++ a.bytes.drop bs.length).take s = bs := by
      rw [← hlen]; simp
    simp only [this] at hd
    rw [hw m0] at hd
    cases hd; rfl

/-- A scalar object that has not been stored to holds every value: it cannot be
read (§6.3.2.1p2, §6.2.6.1p5). -/
theorem regObj_uninit {B : Type} {ctx : Ctx B} {t : CType} {a : Allocation} (T : Value)
    (hdm : DMPos ctx.dm) (ht : Registerise.regType t = true)
    (hb : ∀ s al, safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, al) →
      ∃ rest, a.bytes.take s = startByte s :: rest) : RegObj ctx t T a := by
  intro s al hsa v m0 m1 hd
  obtain ⟨rest, hr⟩ := hb s al hsa
  rw [hr] at hd
  have hbv : ∀ rest, Mem.byteValues (startByte s :: rest) = .error .uninitialized := by
    intro rest; unfold startByte; split <;> rfl
  unfold decodeVal at hd
  obtain ⟨m2, m3, hg, h0⟩ := Kit.bind_ok hd
  obtain ⟨e1, e2⟩ := get_ok hg
  subst m2 m3
  cases t with
  | int k =>
    exfalso
    obtain ⟨h1, -⟩ := liftUB_ok h0
    rcases Kit.decodeIntVal_ok h1 with ⟨x, -, h1⟩ | ⟨x, t, -, hc, h1⟩
    · simp [Mem.decodeInt, hbv, bind, Except.bind] at h1
    · have hs1 : s = 1 := by
        simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hsa
        rw [← hsa.1]
        cases k <;> first | rfl | cases hc
      subst hs1
      have : startByte 1 = .uninit := rfl
      rw [this] at h1
      unfold Mem.byteTag at h1
      split at h1 <;> simp_all
  | pointer q t' =>
    obtain ⟨x, m4, h1, -⟩ := Kit.bind_ok h0
    obtain ⟨h1, -⟩ := liftUB_ok h1
    simp [Mem.decodePtr, hbv, bind, Except.bind] at h1
  | _ => simp [Registerise.regType] at ht

theorem staleBytes_scalar {t : CType} (ht : Registerise.regType t = true) (s : Nat) :
    staleBytes t s = List.replicate s (startByte s) := by
  cases t <;> first | rfl | cases ht

/-- What a scalar object starts with (`Mem.alloc`). -/
theorem freshBytes_scalar {t : CType} (ht : Registerise.regType t = true) {s : Nat} (hs : 0 < s) :
    (freshBytes t s ++ List.replicate (max s 1) MemByte.uninit).take (max s 1) =
      List.replicate (max s 1) (startByte (max s 1)) := by
  have h1 : max s 1 = s := by omega
  have hr : readable t s = (s != 1) := by cases t <;> first | rfl | cases ht
  rw [h1]
  unfold freshBytes startByte
  rw [hr]
  split <;> simp

theorem uninitAt_eq {B : Type} (ctx : Ctx B) (p : Pointer) (t : CType) :
    uninitAt ctx p t = (do
      let (s, a) ← sizeAlignOf ctx t
      let m ← get
      set (← liftUB (m.storeBytes p (staleBytes t s) a))) := rfl

/-- Making a registerised object indeterminate: the erased memory does not
change, and the object holds every value. -/
theorem uninitAt_reg {B : Type} {ctx : Ctx B} {t : CType} {m m' : Mem} {i : AllocId}
    {a : Allocation} (hdm : DMPos ctx.dm) (ht : Registerise.regType t = true)
    (ha : m.allocs[i]? = some a) (hi : R i = true) (ho : Ok R m)
    (h : uninitAt ctx ⟨.alloc i, a.base⟩ t m = .ok ((), m')) :
    erase R m' = erase R m ∧ Ok R m' ∧
      m'.allocs.length = m.allocs.length ∧ (∀ j, j ≠ i → m'.allocs[j]? = m.allocs[j]?) ∧
      ∃ bs, m'.allocs[i]? = some { a with bytes := bs } ∧
        ∀ T, RegObj ctx t T { a with bytes := bs } := by
  rw [uninitAt_eq] at h
  obtain ⟨⟨s, al⟩, m1, h1, h2⟩ := Kit.bind_ok h
  obtain ⟨hsa, e1⟩ := sizeAlignOf_ok h1
  subst m1
  have hs := regType_size hdm ht hsa
  dsimp only at h2
  rw [staleBytes_scalar ht] at h2
  obtain ⟨m3, m4, hg, h5⟩ := Kit.bind_ok h2
  obtain ⟨e3, e4⟩ := get_ok hg
  subst m3 m4
  obtain ⟨m5, m6, h6, h7⟩ := Kit.bind_ok h5
  obtain ⟨hst, e6⟩ := liftUB_ok h6
  subst m6
  have e7 := set_ok h7
  subst m'
  have e8 := storeBytes_base ha hst
  subst m5
  have hgood : ∀ b ∈ List.replicate s (startByte s), BG R m b := by
    intro b hb; rw [(List.mem_replicate.1 hb).2]; unfold startByte; split <;> trivial
  refine ⟨erase_set_reg hi ha _, (Ok.store ho hgood hst).1, by simp,
    fun j hj => get_set_ne hj,
    List.replicate s (startByte s) ++ a.bytes.drop (List.replicate s (startByte s)).length,
    by simp [(List.getElem?_eq_some_iff.mp ha).1], fun T => ?_⟩
  refine regObj_uninit T hdm ht fun s' al' hs' => ?_
  rw [hsa] at hs'
  cases hs'
  obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
  exact ⟨_, by rw [List.replicate_succ, List.cons_append, List.take_succ_cons]⟩

/-! ## Allocating registerised objects -/

/-- The result of `allocObject`: a fresh allocation at the end of the list. -/
theorem allocObject_shape {s al : Nat} {init : List MemByte} {m m1 : Mem} {id : AllocId} {base : Nat}
    (h : allocObject s al init m = .ok ((id, base), m1)) :
    id = m.allocs.length ∧ ∃ a : Allocation, m1.allocs = m.allocs ++ [a] ∧ a.base = base ∧
      a.size = max s 1 ∧ a.bytes = (init ++ List.replicate (max s 1) MemByte.uninit).take (max s 1) ∧
      a.exposed = false := by
  rw [allocObject_eq] at h
  revert h
  cases ha : m.alloc .object s al false init with
  | none => intro h; cases h
  | some r =>
    obtain ⟨m', id'⟩ := r
    intro h
    cases h
    unfold Mem.alloc at ha
    dsimp only at ha
    split at ha
    · cases ha
      refine ⟨rfl, _, rfl, by simp, rfl, rfl, rfl⟩
    · cases ha

/-- Adding an allocation as it started to `R` keeps the invariant and
the erased memory. -/
theorem Ok.add {m m1 : Mem} {a : Allocation} (ho : Ok R m)
    (h1 : m1.allocs = m.allocs ++ [a]) (hb : a.bytes = List.replicate a.size (startByte a.size))
    (he : a.exposed = false) :
    Ok (fun j => R j || j == m.allocs.length) m1 ∧
      erase (fun j => R j || j == m.allocs.length) m1 = erase R m1 := by
  have hR : R m.allocs.length = false := by
    cases h : R m.allocs.length
    · rfl
    · exact absurd (ho.bounded _ h) (Nat.lt_irrefl _)
  have hl : m1.allocs.length = m.allocs.length + 1 := by simp [h1]
  refine ⟨⟨fun j hj => ?_, fun a' ha' b hb' => ?_, fun j a' ha' hex => ?_⟩, ?_⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with hj | rfl
    · exact hl ▸ Nat.lt_succ_of_lt (ho.bounded j hj)
    · rw [hl]; exact Nat.lt_succ_self _
  · rw [h1, List.mem_append, List.mem_singleton] at ha'
    rcases ha' with ha' | rfl
    · have := ho.bytes a' ha' b hb'
      cases b with
      | uninit | indet => trivial
      | byte v pr =>
        cases pr with
        | empty => trivial
        | alloc j =>
          obtain ⟨hj, hRj⟩ := (this : j < m.allocs.length ∧ R j = false)
          have hne : (j == m.allocs.length) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hj)
          exact ⟨by rw [hl]; exact Nat.lt_succ_of_lt hj, by simp only [hRj, hne, Bool.false_or]⟩
    · rw [hb, List.mem_replicate] at hb'
      rw [hb'.2]; unfold startByte; split <;> trivial
  · rw [h1, List.getElem?_append] at ha'
    split at ha'
    · rename_i hj
      have hne : (j == m.allocs.length) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hj)
      simp only [ho.exposed j a' ha' hex, hne, Bool.false_or]
    · simp only [List.getElem?_singleton] at ha'
      split at ha'
      · cases ha'; rw [he] at hex; cases hex
      · cases ha'
  · refine mem_ext (fun j => ?_) rfl rfl rfl rfl rfl
    rw [erase_get, erase_get]
    cases hj : m1.allocs[j]? with
    | none => rfl
    | some a' =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hjl : j = m.allocs.length
      · subst hjl
        rw [h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        simp only [eraseA, hR, Bool.false_or, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        rw [← hb]
      · simp [eraseA, hjl]

end safecc.Compiler.RegProof
