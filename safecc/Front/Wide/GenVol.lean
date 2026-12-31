-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.GenCall

/-!
# Volatile objects of 64 bits

A volatile access to an integer of 64 bits is two of words, the lower address first
(`Interp.accessEvents`, §6.7.3p7). In the lowered program a function makes them: `Gen.vld`
reads the two words and gives the pair, `Gen.vst` writes them. This file proves that a call of
one does what the access of the core program does (`vld_call`, `vst_call`).
A write of the core program is first two writes of words of the core program
(`volatileStore_split`), for each of which there is the lemma of a volatile word
(`volatileWrite_rel`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}
variable {L : Prop}
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

/-! ## The access of the core program -/

/-- The word `w` of the representation `n`, and where it is in the object. -/
abbrev half (n : Nat) (w : String) : Nat := if w = "lo" then n % 4294967296 else n / 4294967296
abbrev halfAt (a : Nat) (w : String) : Nat := a + if w = "lo" then 0 else 4

/-- The two events of an access to the number `x`. -/
def wordEvents (ev : Nat → Nat → Int → Event) (a : Nat) (n : Nat) : List Event :=
  [ev (a + 4) 4 (n / 4294967296 : Nat), ev a 4 (n % 4294967296 : Nat)]

theorem accessEvents_wide (ev : Nat → Nat → Int → Event) (a : Nat) (x : Int) :
    accessEvents 4 ev a 8 x = wordEvents ev a (rep x) := by
  unfold accessEvents wordEvents rep
  rw [ite_eq_right (by decide)]
  have h1 : x / (2 : Int) ^ (8 * 4) % (2 : Int) ^ (8 * (8 - 4)) =
      ((x % 18446744073709551616).toNat / 4294967296 : Nat) := by
    show x / 4294967296 % 4294967296 = _
    omega
  have h2 : x % (2 : Int) ^ (8 * 4) = ((x % 18446744073709551616).toNat % 4294967296 : Nat) := by
    show x % 4294967296 = _
    omega
  rw [h1, h2]

section
variable {ctx : Ctx Stmt}

theorem not_dev_wide (hd : ctx.dm = .ilp32) (p : Pointer) : isDeviceAccess ctx p 8 = false := by
  unfold isDeviceAccess
  rw [hd]
  have : decide (8 ≤ DataModel.ilp32.sizeofPointer) = false := rfl
  rw [this]; simp

/-- A wide integer is loaded as a number. -/
theorem loadVal_wide (hd : ctx.dm = .ilp32) {k : IntKind} (hk : wide .ilp32 k = true) {p : Pointer} {v : Value}
    {m m1 : Mem} (hwf : m.WF) (h : loadVal ctx (.int k) p m = .ok (v, m1)) :
    m1 = m ∧ ∃ x, v = .int k x ∧ DataModel.ilp32.inRange k x := by
  obtain ⟨h1, h2, h3, s, al, bs, hs, hb, hl, hdc⟩ := loadVal_src hd (t := .int k) rfl hwf h
  refine ⟨h1, ?_⟩
  cases v with
  | int k' x =>
    cases h2
    refine ⟨x, rfl, ?_⟩
    simp only [decodeVal, hd, Compiler.Kit.decodeIntVal_num (k := k) (by cases k <;> first | rfl | exact absurd hk (by decide)),
      bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      liftUB, Functor.map, Except.map] at hdc
    cases hx : Mem.decodeInt .ilp32 k bs with
    | error e => rw [hx] at hdc; cases hdc
    | ok y => rw [hx] at hdc; cases hdc; exact (decodeInt_ok hx).choose_spec.2.1
  | byte k' x tg => cases h2.1; rcases wide_iff.1 hk with rfl | rfl <;> exact absurd h2.2 (by decide)
  | missing => exact absurd rfl h3
  | ptr | agg | void => exact absurd rfl ((show ∀ k', CType.int k ≠ .int k' from h2) k)

/-- A volatile read of a wide integer: the value, and the two events (§6.7.3p7). -/
theorem volatileLoad_wide (hd : ctx.dm = .ilp32) {k : IntKind} (hk : wide .ilp32 k = true) {p : Pointer} {r : Value}
    {m m1 : Mem} (hwf : m.WF) (h : volatileLoad ctx k p m = .ok (r, m1)) :
    ∃ x, r = .int k x ∧ DataModel.ilp32.inRange k x ∧ loadVal ctx (.int k) p m = .ok (.int k x, m) ∧
      m1 = { m with events := wordEvents .vread p.addr (rep x) ++ m.events } := by
  unfold volatileLoad at h
  obtain ⟨⟨s, a⟩, m2, h1, h2⟩ := bind_ok h
  have hs : s = 8 ∧ m2 = m := by
    simp only [sizeAlignOf, sizeAlign, hd, width_wide hk] at h1
    cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hs
  simp only [not_dev_wide hd, Bool.false_eq_true, ite_false] at h2
  obtain ⟨v, m3, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, x, rfl, hx⟩ := loadVal_wide hd hk hwf h3
  obtain ⟨y, m4, h5, h6⟩ := bind_ok h4
  cases h5
  obtain ⟨u, m5, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok h8
  refine ⟨x, rfl, hx, h3, ?_⟩
  cases h7
  rw [hd, show DataModel.ilp32.sizeofPointer = 4 from rfl, accessEvents_wide]

/-- What a volatile write of a wide integer stores is a wide integer. -/
theorem vstore_operand (hd : ctx.dm = .ilp32) {k : IntKind} (hk : wide .ilp32 k = true) {p : Pointer} {v r : Value}
    {m m1 : Mem} (hf : Fit (.int k) v) (h : volatileStore ctx k p v m = .ok (r, m1)) :
    ∃ k' y, v = .int k' y ∧ wide .ilp32 k' = true := by
  have hch : k.isChar = false := by rcases wide_iff.1 hk with rfl | rfl <;> rfl
  unfold volatileStore at h
  obtain ⟨⟨s, a⟩, m2, -, h2⟩ := bind_ok h
  obtain ⟨y', m3, h3, -⟩ := bind_ok h2
  unfold asIntFor at h3
  rw [hch] at h3
  cases v with
  | int k' y => exact ⟨k', y, rfl, (hf k k' y rfl rfl).1.symm.trans hk⟩
  | _ => cases h3

/-- The events so far do not matter for a load of an integer. -/
theorem loadVal_events (hd : ctx.dm = .ilp32) {k : IntKind} {p : Pointer} {v : Value} {m : Mem} (hwf : m.WF)
    (h : loadVal ctx (.int k) p m = .ok (v, m)) (es : List Event) :
    loadVal ctx (.int k) p { m with events := es } = .ok (v, { m with events := es }) := by
  obtain ⟨-, -, -, s, al, bs, hs, hb, -, hdc⟩ := loadVal_src hd (t := .int k) rfl hwf h
  rw [loadVal_bytes hs (show Mem.loadBytes { m with events := es } p s al = .ok bs from hb)]
  simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure] at hdc ⊢
  revert hdc
  cases decodeIntVal ctx.dm k bs with
  | error e => intro hdc; cases hdc
  | ok y => intro hdc; cases hdc; rfl

/-- A volatile read of a word that can be loaded. -/
theorem volatileLoad_word (hd : ctx.dm = .ilp32) {p : Pointer} {n : Nat} {m : Mem}
    (h : loadVal ctx U p m = .ok (.int .uint n, m)) :
    volatileRead ctx U p m = .ok (.int .uint n, { m with events := .vread p.addr 4 n :: m.events }) := by
  have hp : (p.prov == .empty) = false := by
    cases hp : p.prov with
    | alloc i => rfl
    | empty =>
      unfold loadVal at h
      simp [sizeAlignOf, sizeAlign, U, hd, Mem.loadBytes, Mem.check, hp, bind, StateT.bind, Except.bind, get, getThe,
        MonadStateOf.get, StateT.get, liftUB, pure, StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        StateT.lift] at h
  show volatileLoad ctx .uint p m = _
  have hda : isDeviceAccess ctx p 4 = false := by unfold isDeviceAccess; rw [hp]; rfl
  unfold volatileLoad
  simp only [sizeAlignOf, sizeAlign, hd, show DataModel.ilp32.sizeOf .uint = 4 from rfl, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, hda, Bool.false_eq_true, ite_false, emitAccess_word hd (Nat.le_refl 4)]
  rw [show loadVal ctx (.int .uint) p m = .ok (.int .uint n, m) from h]
  rfl

/-! ### A write is two writes -/

theorem leBytes_split : ∀ (a b n : Nat), Mem.leBytes (a + b) n = Mem.leBytes a n ++ Mem.leBytes b (n / 256 ^ a)
  | 0, b, n => by simp [Mem.leBytes]
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [Mem.leBytes, List.cons_append]
    rw [leBytes_split a b (n / 256), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

theorem encode_split (x : Int) : Mem.encodeInt 8 x =
    Mem.encodeInt 4 (rep x % 4294967296 : Nat) ++ Mem.encodeInt 4 (rep x / 4294967296 : Nat) := by
  have h1 : (((rep x % 4294967296 : Nat) : Int) % (2 : Int) ^ (8 * 4)).toNat = rep x % 4294967296 := by
    show (((rep x % 4294967296 : Nat) : Int) % 4294967296).toNat = _
    omega
  have h2 : (((rep x / 4294967296 : Nat) : Int) % (2 : Int) ^ (8 * 4)).toNat = rep x / 4294967296 := by
    have := rep_lt x
    show (((rep x / 4294967296 : Nat) : Int) % 4294967296).toNat = _
    omega
  have h3 : (x % (2 : Int) ^ (8 * 8)).toNat = rep x := rfl
  unfold Mem.encodeInt
  rw [h1, h2, h3, ← List.map_append]
  congr 1
  rw [show (8 : Nat) = 4 + 4 from rfl, leBytes_split 4 4 (rep x)]
  congr 1
  simp only [Mem.leBytes]
  have e : ∀ n : Nat, UInt8.ofNat (n % 256) = UInt8.ofNat n := fun n => by
    apply UInt8.toNat_inj.1; simp [UInt8.toNat_ofNat']
  refine List.cons_eq_cons.2 ⟨by congr 1; omega, List.cons_eq_cons.2 ⟨by congr 1; omega,
    List.cons_eq_cons.2 ⟨by congr 1; omega, List.cons_eq_cons.2 ⟨by congr 1; omega, rfl⟩⟩⟩⟩

theorem writeAt_two {l a b : List MemByte} {o : Nat} (ho : o ≤ l.length) :
    Mem.writeAt (Mem.writeAt l o a) (o + a.length) b = Mem.writeAt l o (a ++ b) := by
  have h1 : (List.take o l ++ a).length = o + a.length := by simp; omega
  have h2 : List.take (o + a.length) (List.take o l ++ a ++ List.drop (o + a.length) l) = List.take o l ++ a :=
    List.take_left' h1
  have h3 : List.drop (o + a.length + b.length) (List.take o l ++ a ++ List.drop (o + a.length) l) =
      List.drop (o + (a.length + b.length)) l := by
    rw [← List.drop_drop, List.drop_left' h1, List.drop_drop]
    congr 1; omega
  unfold Mem.writeAt
  rw [h2, h3, List.length_append]
  simp only [List.append_assoc]

/-- A store of eight bytes is one of four, and one of the other four. -/
theorem storeBytes_split {m m1 : Mem} {p : Pointer} {a b : List MemByte} (ha : a.length = 4) (hb : b.length = 4)
    (hwf : m.WF) (h : m.storeBytes p (a ++ b) 8 = .ok m1) : ∃ m2, m.storeBytes p a 4 = .ok m2 ∧ ∀ es,
      Mem.storeBytes { m2 with events := es } { p with addr := p.addr + 4 } b 4 = .ok { m1 with events := es } ∧
        m1.events = m.events ∧ m2.events = m.events := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  cases hc : m.check p (a ++ b).length 8 with
  | error e => rw [hc] at h; cases h
  | ok r =>
    obtain ⟨id, off⟩ := r
    simp only [hc] at h
    obtain ⟨al, hal, hp, hl, hk, hb1, hb2, hb3, hoff⟩ := Mem.check_some hc
    simp only [hal] at h
    split at h
    · cases h
    rename_i hro
    cases h
    obtain ⟨pp, pa⟩ := p
    simp only at hp hb1 hb2 hb3 hoff ⊢
    subst hp
    simp only [List.length_append, ha, hb] at hb1 hb2
    have hlen : al.bytes.length = al.size := hwf al (List.mem_of_getElem? hal)
    have ep : pa = al.base + off := by omega
    subst ep
    have e4 : (al.base + off) % 8 = 0 := by omega
    have s1 := store_in (m := m) (o := off) (al := 4) (bs := a) hal hl (by simpa using hk) (by simpa using hro)
      (by omega) (by omega)
    refine ⟨_, s1, fun es => ⟨?_, by simp, by simp⟩⟩
    have hid := (List.getElem?_eq_some_iff.1 hal).1
    have hal2 : (({ ({ m with allocs := m.allocs.set id { al with bytes := Mem.writeAt al.bytes off a } } : Mem) with
        events := es } : Mem)).allocs[id]? = some { al with bytes := Mem.writeAt al.bytes off a } :=
      List.getElem?_set_self hid
    have s2 := store_in (o := off + 4) (al := 4) (bs := b) hal2 hl (by simpa using hk) (by simpa using hro)
      (by simp only; omega) (by simp only; omega)
    rw [show al.base + (off + 4) = al.base + off + 4 by omega] at s2
    rw [s2]
    simp only [List.set_set]
    congr 4
    have := writeAt_two (l := al.bytes) (o := off) (a := a) (b := b) (by omega)
    rw [ha] at this
    exact this

/-- **A volatile write of a wide integer is two of words**, the lower address first (§6.7.3p7). -/
theorem volatileStore_split (hd : ctx.dm = .ilp32) {k k' : IntKind} (hk : wide .ilp32 k = true)
    {p : Pointer} {y : Int} {r : Value} {m m1 : Mem} (hwf : m.WF)
    (h : volatileStore ctx k p (.int k' y) m = .ok (r, m1)) :
    r = .int k (DataModel.ilp32.convert k y) ∧ (∃ i a, p.prov = .alloc i ∧ m.allocs[i]? = some a ∧ a.live = true ∧
        p.addr + 8 ≤ a.base + a.size) ∧ ∃ m2,
      volatileWrite ctx U p (.int .uint (rep y % 4294967296 : Nat)) m = .ok (.int .uint (rep y % 4294967296 : Nat), m2) ∧
      volatileWrite ctx U { p with addr := p.addr + 4 } (.int .uint (rep y / 4294967296 : Nat)) m2 =
        .ok (.int .uint (rep y / 4294967296 : Nat), m1) := by
  have hy := rep_lt y
  have hrc := rep_convert (wide_iff.1 hk) y
  unfold volatileStore at h
  obtain ⟨⟨s, a⟩, m2, h1, h2⟩ := bind_ok h
  have hs : s = 8 ∧ a = 8 ∧ m = m2 := by
    simp only [sizeAlignOf, sizeAlign, hd, width_wide hk] at h1
    cases h1; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs
  obtain ⟨y', m3, h3, h4⟩ := bind_ok h2
  rw [Compiler.Kit.asIntFor_int] at h3
  cases h3
  simp only [not_dev_wide hd, Bool.false_eq_true, ite_false, hd, convTag_int] at h4
  generalize DataModel.ilp32.convert k y = x at h4 hrc ⊢
  obtain ⟨u, m4, h5, h6⟩ := bind_ok h4
  obtain ⟨u', m5, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok h8
  -- the bytes
  have hch : k.isChar = false := by rcases wide_iff.1 hk with rfl | rfl <;> rfl
  have h9 : m.storeBytes p (Mem.encodeInt 8 (DataModel.ilp32.convert k x)) 8 = .ok m4 := by
    unfold storeVal at h5
    simp only [sizeAlignOf, sizeAlign, hd, width_wide hk, hch, asPromInt, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, Bool.false_eq_true, ite_false] at h5
    cases hb : m.storeBytes p (Mem.encodeInt 8 (DataModel.ilp32.convert k x)) 8 with
    | error e => rw [hb] at h5; cases h5
    | ok m6 => rw [hb] at h5; cases h5; rfl
  have hrx : rep (DataModel.ilp32.convert k x) = rep y := (rep_convert (wide_iff.1 hk) x).trans hrc
  have hin : ∃ i a, p.prov = .alloc i ∧ m.allocs[i]? = some a ∧ a.live = true ∧ p.addr + 8 ≤ a.base + a.size := by
    unfold Mem.storeBytes at h9
    simp only [bind, Except.bind] at h9
    cases hck : m.check p (Mem.encodeInt 8 (DataModel.ilp32.convert k x)).length 8 with
    | error e => rw [hck] at h9; cases h9
    | ok r =>
      obtain ⟨a, ha, hp, hl, -, -, hb2, -⟩ := Mem.check_some hck
      exact ⟨r.1, a, hp, ha, hl, by simpa [Mem.encodeInt, Mem.leBytes_length] using hb2⟩
  rw [encode_split, hrx] at h9
  obtain ⟨m6, s1, s2⟩ := storeBytes_split (by simp [Mem.encodeInt, Mem.leBytes_length])
    (by simp [Mem.encodeInt, Mem.leBytes_length]) hwf h9
  have hpr : ∃ i, p.prov = .alloc i := by
    cases hp : p.prov with
    | alloc i => exact ⟨i, rfl⟩
    | empty => simp [Mem.storeBytes, Mem.check, hp, bind, Except.bind] at s1
  -- a volatile write of a word that can be stored
  have key : ∀ (q : Pointer) (n : Nat) (m m' : Mem), n < 4294967296 → (∃ i, q.prov = .alloc i) →
      m.storeBytes q (Mem.encodeInt 4 n) 4 = .ok m' →
      volatileWrite ctx U q (.int .uint n) m =
        .ok (.int .uint n, { m' with events := .vwrite q.addr 4 n :: m'.events }) := by
    intro q n m m' hn ⟨i, hi⟩ hs
    have hda : isDeviceAccess ctx q 4 = false := by unfold isDeviceAccess; rw [hi]; rfl
    have hc : DataModel.ilp32.convert .uint (n : Int) = n := by rw [convU]; omega
    have hst : storeVal ctx (.int .uint) q (.int .uint n) m = .ok ((), m') := by
      unfold storeVal
      simp only [sizeAlignOf, sizeAlign, hd, show DataModel.ilp32.sizeOf .uint = 4 from rfl,
        show IntKind.isChar .uint = false from rfl, asPromInt, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, Bool.false_eq_true, ite_false, hc, hs, set,
        StateT.set, MonadStateOf.set]
    show volatileStore ctx .uint q (.int .uint n) m = _
    unfold volatileStore
    simp only [sizeAlignOf, sizeAlign, hd, show DataModel.ilp32.sizeOf .uint = 4 from rfl, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, Compiler.Kit.asIntFor_int, hda, Bool.false_eq_true, ite_false, hc, convTag_int, hst,
      emitAccess_word hd (Nat.le_refl 4)]
    rfl
  refine ⟨rfl, hin, _, key p _ m m6 (by omega) hpr s1, ?_⟩
  obtain ⟨s3, e1, e2⟩ := s2 (.vwrite p.addr 4 (rep y % 4294967296 : Nat) :: m6.events)
  rw [key { p with addr := p.addr + 4 } _ _ _ (by omega) hpr s3]
  cases h7
  rw [hd, show DataModel.ilp32.sizeofPointer = 4 from rfl, accessEvents_wide, hrc]
  simp only [wordEvents, e1, e2, List.cons_append, List.nil_append]

end

/-! ## The calls -/

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RX" => R (ctx := ctx) (ctx' := ctx')
local notation "PX" => PostM (ctx := ctx) (ctx' := ctx')
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx')

/-- The end of a call of a function with two parameters that returned `v`. -/
theorem gen_leave2 {fd : FunDef} {lk : IntKind} {nf : Nat} (hfr : ctx'.platform.frame fd.name = nf)
    (hret : fd.ret = ty .ilp32 (.int lk)) {ip ir : AllocId} {ap ar : Allocation} (hne : ip ≠ ir) {f : AllocId → AllocId}
    {m m1 m3 : Mem} {r v : Value} (hkr : KT (.int lk) r) (hmr : r ≠ .missing)
    (h : PV ⟨[(ir, ar), (ip, ap)], nf⟩ f m m1 r v m3) :
    Does True (leaveFun ctx' fd [ir, ip] (.ret (some v))) m3 (PV {} f m m1 r) := by
  obtain ⟨f1, l1, l2, l3⟩ := h
  have hfrm : m3.frames - nf = m1.frames := by
    have : m3.frames = m1.frames + nf := l2.mr.frames
    omega
  have l4 : RX ⟨[(ir, ar), (ip, ap)], 0⟩ f1 m1 { m3 with frames := m3.frames - nf } := l2.locFrames (by omega)
  have l5 := (l4.killLoc (by simp; exact hne)).killLoc (by simp)
  refine .ok (a := v) (m' := [ir, ip].foldl Mem.kill { m3 with frames := m3.frames - nf }) ?_ ⟨f1, l1, l5, l3⟩
  simp only [leaveFun, popFrame, killAll, modify, modifyGet, MonadStateOf.modifyGet, bind, StateT.bind, Except.bind,
    StateT.modifyGet, pure, Except.pure, StateT.pure, hfr, hret, retCheck_int hkr hmr l1]

/-- As `gen_leave2`, with one parameter. -/
theorem gen_leave1 {fd : FunDef} {lk : IntKind} {nf : Nat} (hfr : ctx'.platform.frame fd.name = nf)
    (hret : fd.ret = ty .ilp32 (.int lk)) {ip : AllocId} {ap : Allocation} {f : AllocId → AllocId}
    {m m1 m3 : Mem} {r v : Value} (hkr : KT (.int lk) r) (hmr : r ≠ .missing)
    (h : PV ⟨[(ip, ap)], nf⟩ f m m1 r v m3) :
    Does True (leaveFun ctx' fd [ip] (.ret (some v))) m3 (PV {} f m m1 r) := by
  obtain ⟨f1, l1, l2, l3⟩ := h
  have hfrm : m3.frames - nf = m1.frames := by
    have : m3.frames = m1.frames + nf := l2.mr.frames
    omega
  have l4 : RX ⟨[(ip, ap)], 0⟩ f1 m1 { m3 with frames := m3.frames - nf } := l2.locFrames (by omega)
  have l5 := l4.killLoc (by simp)
  refine .ok (a := v) (m' := [ip].foldl Mem.kill { m3 with frames := m3.frames - nf }) ?_ ⟨f1, l1, l5, l3⟩
  simp only [leaveFun, popFrame, killAll, modify, modifyGet, MonadStateOf.modifyGet, bind, StateT.bind, Except.bind,
    StateT.modifyGet, pure, Except.pure, StateT.pure, hfr, hret, retCheck_int hkr hmr l1]

/-- A call of a function with one parameter, the address `q` of an object, starts with it in its parameter
(§6.9.1p10). As `upd_enter`. -/
theorem vld_enter (hc : CtxR chk used gs ctx ctx') {lk : IntKind}
    {fd : FunDef} (hpar : fd.params = [("p", ty .ilp32 (.pointer {} (.int lk)))]) {pf : Pointer} {idf : AllocId}
    (hpf : ctx'.funPtrs.lookup fd.name = some pf) (hidf : pf.prov = .alloc idf) (hfn : ctx'.funcs.lookup idf = some fd)
    {f : AllocId → AllocId} {m m' : Mem} (hr : RX {} f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) :
    Does True (enterFun ctx' fd.type (.ptr pf) [.ptr q]) m' fun r m1' => ∃ ip ap, IsLoc 4 ap ∧
      Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes ∧
      r = (fd, [("p", ⟨.alloc ip, ap.base⟩)], [ip]) ∧
      RX ⟨[(ip, ap)], ctx'.platform.frame fd.name⟩ f m m1' := by
  obtain ⟨id', a, e1, e2, e3⟩ := hr.base.funs _ pf hpf
  rw [hidf] at e1; cases e1
  have hlk : lookupFun ctx' pf m' = pushFrame ctx' fd m' >>= fun x => .ok (fd, x.2) := by
    simp only [lookupFun, hidf, hfn, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, e2, e3, beq_self_eq_true, ite_true, StateT.pure]
  generalize hfr : ctx'.platform.frame fd.name = nf at *
  by_cases hroom : ctx'.platform.frameRoom < m'.frames + nf
  · refine .lim (e := .outOfMemory) ?_ trivial trivial
    simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk]
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hfr, hroom, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  have hpush : pushFrame ctx' fd m' = .ok ((), { m' with frames := m'.frames + nf }) := by
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hfr, hroom, set, StateT.set, MonadStateOf.set]
  have hr1 : RX ⟨[], nf⟩ f m { m' with frames := m'.frames + nf } :=
    R.locFrames (xs := []) (fr := 0) hr (by rw [show m'.frames = m.frames from hr.mr.frames])
  have hsp : sizeAlign ctx.dm ctx.tenv (.pointer {} (.int lk)) = some (4, 4) := by rw [hc.dm]; rfl
  have hvp : VR f m.allocs.length (.ptr p) (.ptr q) := ⟨q, rfl, hq⟩
  unfold enterFun
  refine Does.bind (P := fun a m1' => a = pf ∧ m1' = m') (.ok rfl ⟨rfl, rfl⟩) ?_
  rintro _ m' ⟨rfl, rfl⟩
  refine Does.bind (P := fun a m1' => fd = a ∧ m1' = { m' with frames := m'.frames + nf })
    (.ok (a := fd) (by rw [hlk]; simp only [bind, Except.bind, hpush]) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  generalize ({ m' with frames := m'.frames + nf } : Mem) = m2 at *
  refine Does.bind (P := fun r m1' => ∃ ip ap, IsLoc 4 ap ∧
    Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes ∧ r = ([("p", ⟨.alloc ip, ap.base⟩)], [ip]) ∧
    RX ⟨[(ip, ap)], nf⟩ f m m1') ?_ ?_
  · unfold bindParams
    rw [ite_eq_right (by rw [hpar]; simp)]
    have e0 : allocObjects ctx' [] fd.params = allocStep ctx' ([], []) ("p", ty .ilp32 (.pointer {} (.int lk))) := by
      rw [hpar]
      show List.foldlM (allocStep ctx') _ _ = _
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [e0]
    refine (allocStep_loc hc hr1 rfl (by decide) hsp).bind ?_
    rintro _ m3 ⟨ip, ap, k1, -, rfl, k2⟩
    obtain ⟨cp, m4, l1, l2, l3⟩ := storeLoc hc k2 (by simp) (t := .pointer {} (.int lk)) rfl hvp
      trivial hsp k1.live k1.kind k1.ro k1.size k1.al k1.len
    refine .ok (a := ([("p", ⟨.alloc ip, ap.base⟩)], [ip])) (m' := m4) ?_
      ⟨ip, { ap with bytes := cp }, ⟨k1.live, k1.kind, k1.ro, k1.size, k1.al, l2.1⟩, l2, rfl, l3⟩
    rw [hpar]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, List.lookup, show ("p" == "p") = true from rfl, l1]
  · rintro r m3 ⟨ip, ap, k1, k4, rfl, k6⟩
    exact Does.pure ⟨ip, ap, k1, k4, rfl, k6⟩

/-- **A volatile read of a wide integer** as a call (§6.7.3p7). -/
theorem vld_call (hc : CtxR chk used gs ctx ctx') {lk : IntKind} (hk : wide .ilp32 lk = true)
    (hg : Linked ctx' (Gen.vld.fn .ilp32 chk)) (hu : ∀ h ∈ calleesS (Gen.vld.fn .ilp32 chk).body, h ∈ used)
    {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RX {} f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {r : Value} (h : volatileLoad ctx lk p m = .ok (r, m1)) :
    ∃ pf, ctx'.funPtrs.lookup Gen.vld.name = some pf ∧ KT (.int lk) r ∧
      Run True (fun k => callFun ctx' k (Gen.vld.ty .ilp32) (.ptr pf) [.ptr q]) m' (PV {} f m m1 r) := by
  obtain ⟨x, rfl, hx, hload, rfl⟩ := volatileLoad_wide hc.dm hk hr.mr.wf h
  have hS : ty .ilp32 (.int lk) = S := by rw [ty_int, hk]; rfl
  obtain ⟨pf, idf, hpf, hidf, hfn⟩ := hg.ptr
  refine ⟨pf, hpf, rfl, ?_⟩
  generalize hfd : Gen.vld.fn .ilp32 chk = fd at *
  have htyp : Gen.vld.ty .ilp32 = fd.type := by rw [← hfd]; rfl
  have hpar : fd.params = [("p", ty .ilp32 (.pointer {} (.int lk)))] := by rw [← hfd, ty_ptr, hS]; rfl
  have hb : fd.body = .return (some (pairE
      (.vload U (word (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) "lo"))
      (.vload U (word (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) "hi")))) := by
    rw [← hfd, hS]; rfl
  rw [htyp]
  refine Run.succ (d := fun f => act (enterFun ctx' fd.type (.ptr pf) [.ptr q]) >>= fun r =>
    execStmt ctx' r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx' r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_
  refine Run.bind (Run.act (vld_enter hc hpar hpf hidf hfn hr hq)) ?_
  generalize hfr : ctx'.platform.frame fd.name = nf at *
  rintro _ m2 ⟨ip, ap, k1, k4, rfl, k6⟩
  -- a read of one of the words
  have hrd : ∀ (es : List Event) (m2 : Mem) (f1 : AllocId → AllocId), RX ⟨[(ip, ap)], nf⟩ f1 { m with events := es } m2 →
      PtrR f1 m.allocs.length p q → ∀ w, w = "lo" ∨ w = "hi" →
      Ev True ctx' [("p", ⟨.alloc ip, ap.base⟩)]
        (.vload U (word (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) w)) m2 fun v m1' =>
          v = .int .uint (half (rep x) w) ∧ PX ⟨[(ip, ap)], nf⟩ f1 { m with events := es }
            { m with events := Event.vread (halfAt p.addr w) 4 (half (rep x) w) :: es } m1' := by
    intro es m2 f1 h1 hq1 w hw
    obtain ⟨hlt, hwd⟩ := load_words hc h1 hk hq1 (loadVal_events hc.dm hr.mr.wf hload es)
    refine Run.succ (d := fun f => evalLv ctx' _ f (word _ w) >>= fun p => act (volatileRead ctx' U p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (lv_objWord hc h1 (id := ip) (a := ap) (by simp) rfl k1 k4 hlt hw) ?_
    rintro _ m2 ⟨rfl, rfl⟩
    refine .ok (volatileLoad_word hc.tc.dm (hwd w hw)) ⟨rfl, ?_⟩
    have := emit_R h1 (.vread (halfAt p.addr w) 4 (half (rep x) w))
    rw [show halfAt p.addr w = halfAt q.addr w by unfold halfAt; rw [hq.addr]] at this ⊢
    exact this
  have hlx := rep_lt x
  refine Run.andThen (P := Rets (PV ⟨[(ip, ap)], nf⟩ f m { m with events := wordEvents .vread p.addr (rep x) ++ m.events }
    (.int lk x))) ?_ ?_
  · rw [hb] at hu ⊢
    refine exec_ret ?_
    refine (ev_callF2 (L := True) (X := ⟨[(ip, ap)], nf⟩) hc (hu _ (by simp [calleesS, pairE, callF, callees])) rfl
      (hrd m.events m2 f k6 hq "lo" (.inl rfl)) (Q := IR lk x) (fun f1 m1' hr1 hx1 =>
        hrd _ m1' f1 hr1 (hq.at hx1) "hi" (.inr rfl)) ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
    rintro _ _ rfl rfl
    have e1 : half (rep x) "lo" = rep x % 4294967296 := rfl
    have e2 : half (rep x) "hi" = rep x / 4294967296 := rfl
    rw [e1, e2]
    refine ⟨.u (rep x % 4294967296), .u (rep x / 4294967296), pr (rep x), ⟨_, rfl, rfl, ⟨by omega, by omega⟩, rfl⟩,
      ⟨_, _, rfl, by omega⟩, ⟨_, _, rfl, by omega⟩, fun w hw => .ofWide hk hx hw⟩
  · rintro _ m3 ⟨v, rfl, h2⟩
    exact gen_leave1 hfr (by rw [← hfd, hS]; rfl) rfl nofun h2

/-- **A volatile write of a wide integer** as a call (§6.7.3p7, §6.5.16p3). -/
theorem vst_call (hc : CtxR chk used gs ctx ctx') {lk rk : IntKind} (hk : wide .ilp32 lk = true)
    (hkr : wide .ilp32 rk = true) (hg : Linked ctx' (Gen.vst.fn .ilp32 chk))
    {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RX {} f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {y : Int} {w r : Value} (hw : IR rk y w)
    (h : volatileStore ctx lk p (.int rk y) m = .ok (r, m1)) :
    ∃ pf, ctx'.funPtrs.lookup Gen.vst.name = some pf ∧ KT (.int lk) r ∧
      Run True (fun k => callFun ctx' k (Gen.vst.ty .ilp32) (.ptr pf) [.ptr q, w]) m' (PV {} f m m1 r) := by
  obtain ⟨rfl, ⟨i, a0, hpi, ha0, hl0, hb0⟩, ma, hs1, hs2⟩ := volatileStore_split hc.dm hk hr.mr.wf h
  have hS : ty .ilp32 (.int lk) = S := by rw [ty_int, hk]; rfl
  have hSr : ty .ilp32 (.int rk) = S := by rw [ty_int, hkr]; rfl
  have h8 : DataModel.ilp32.sizeOf rk = 8 := width_wide hkr
  obtain ⟨pf, idf, hpf, hidf, hfn⟩ := hg.ptr
  refine ⟨pf, hpf, rfl, ?_⟩
  generalize hfd : Gen.vst.fn .ilp32 chk = fd at *
  have htyp : Gen.vst.ty .ilp32 = fd.type := by rw [← hfd]; rfl
  have hpar : fd.params = [("p", ty .ilp32 (.pointer {} (.int lk))), ("r", ty .ilp32 (.int rk))] := by
    rw [← hfd, ty_ptr, hS, hSr]; rfl
  have hb : fd.body = .seq (.expr (.vstore U (word (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) "lo")
        (.load U (word (.var "r") "lo"))))
      (.seq (.expr (.vstore U (word (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) "hi")
        (.load U (word (.var "r") "hi")))) (.return (some (.load (ty .ilp32 (.int rk)) (.var "r"))))) := by
    rw [← hfd, hS, hSr]; rfl
  rw [htyp]
  refine Run.succ (d := fun f => act (enterFun ctx' fd.type (.ptr pf) [.ptr q, w]) >>= fun r =>
    execStmt ctx' r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx' r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_
  refine Run.bind (Run.act (upd_enter hc hpar hpf hidf hfn hr hq hw)) ?_
  generalize hfr : ctx'.platform.frame fd.name = nf at *
  rw [h8]
  rintro _ m2 ⟨ip, ap, ir, ar, k1, k2, k3, k4, k5, rfl, k6⟩
  have hly := rep_lt y
  -- the words of the operand
  have hcell : CellR (.l (some (rep y % 4294967296)) (some (rep y / 4294967296))) ar.bytes := by
    obtain ⟨cs, rfl, h3⟩ := (hw.wide hkr).1
    have h5 := k5.2 m2
    rw [hSr, decodeVal_S] at h5
    cases h5
    exact h3.cell
  -- the object is in the address space
  have hlt : q.addr + 8 < 4294967296 + 1 := by
    have h1 := (hr.mr.fit0 ha0 hl0).2
    have h2 := hr.mr.lim32
    have h3 := hq.addr
    omega
  -- a write of one of the words
  have hwr : ∀ (ms mt : Mem) (m2 : Mem) (f1 : AllocId → AllocId), RX ⟨[(ir, ar), (ip, ap)], nf⟩ f1 ms m2 →
      PtrR f1 ms.allocs.length p q → ∀ w, w = "lo" ∨ w = "hi" →
      volatileWrite ctx U ⟨p.prov, halfAt p.addr w⟩ (.int .uint (half (rep y) w)) ms =
        .ok (.int .uint (half (rep y) w), mt) →
      Ev True ctx' [("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)]
        (.vstore U (word (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) w) (.load U (word (.var "r") w)))
        m2 fun _ m1' => PX ⟨[(ir, ar), (ip, ap)], nf⟩ f1 ms mt m1' := by
    intro ms mt m2 f1 h1 hq1 w hw hs
    refine Run.succ (d := fun f => evalLv ctx' _ f (word _ w) >>= fun p => evalRv ctx' _ f (.load U (word (.var "r") w)) >>=
      fun v => act (volatileWrite ctx' U p v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (lv_objWord hc h1 (id := ip) (a := ap) (by simp) rfl k1 k4 hlt hw) ?_
    rintro _ m2 ⟨rfl, rfl⟩
    refine Run.andThen (ev_word hc h1 (x := "r") (id := ir) (al := ar) (by simp) rfl k2 hcell hw
      (n := half (rep y) w) (by unfold half; split <;> rfl)) ?_
    rintro _ m2 ⟨⟨rfl, hn⟩, rfl⟩
    have hq2 : PtrR f1 ms.allocs.length ⟨p.prov, halfAt p.addr w⟩ ⟨q.prov, halfAt q.addr w⟩ :=
      ⟨by have := hq.addr; simp only [halfAt]; split <;> omega, by simp only [halfAt, hq.addr],
        fun j hj => hq1.prov j hj⟩
    exact (volatileWrite_rel (L := True) hc (t := U) rfl rfl h1 hq2 (fun he => by rw [show _ = _ from hpi] at he; cases he)
      (VR.int (k := .uint) rfl (by rw [inRange_uint]; have : half (rep y) w < 4294967296 := hn; omega)) (fun k k' z e1 e2 => by cases e1; cases e2; exact ⟨rfl, id⟩)
      hs).2.mono fun _ _ ⟨f2, _, g2, g3⟩ => ⟨f2, g2, g3⟩
  refine Run.andThen (P := Rets (PV ⟨[(ir, ar), (ip, ap)], nf⟩ f m m1 (.int lk (DataModel.ilp32.convert lk y)))) ?_ ?_
  · rw [hb]
    refine exec_expr_seq (hwr m ma m2 f k6 hq "lo" (.inl rfl) hs1) ?_
    rintro _ m3 ⟨f1, g1, g2⟩
    refine exec_expr_seq (hwr ma m1 m3 f1 g1 (hq.at g2) "hi" (.inr rfl) hs2) ?_
    rintro _ m4 ⟨f2, g3, g4⟩
    refine exec_ret ((ev_loc hc g3 (id := ir) (a := ar) (by simp) rfl (t := .int rk) rfl
      (by rw [hc.dm]; simp only [sizeAlign, h8]) k2 k5).mono ?_)
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨f2, .ofWide hk (conv_range lk y) ?_, g3, g2.trans g4⟩
    rw [rep_convert (wide_iff.1 hk)]
    exact (hw.wide hkr).1
  · rintro _ m3 ⟨v, rfl, h2⟩
    exact gen_leave2 hfr (by rw [← hfd, hS]; rfl) k3 rfl nofun h2

end

end safecc.Front.Wide
