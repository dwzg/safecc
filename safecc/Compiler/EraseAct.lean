-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EraseRel
import safecc.Compiler.SelInstrLemmas

/-!
# Pass 7: the primitive actions

Each primitive action of the C semantics, run on a memory related to a raw
memory (`MR`), and the corresponding action of the raw machine
(`safecc.Compiler.Raw`): the raw action succeeds too, with a related result
and related memories (`Sim`). Loads read the same bytes (§6.3.2.1p2),
stores write them (§6.5.16.1p2), allocation asks the same oracle
(§6.2.4p2), and a volatile access goes to a device exactly when the C
semantics sends it there (§6.7.3p7): an object never lies in a device
region.
-/

namespace safecc.Compiler.Erase

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem MemByte Platform
  DataModel Allocation Provenance)
open safecc.C.Interp
open SelSim (bind_ok bind_of pure_ok liftUB_ok asPtr_ok asInt_ok sizeAlignOf_ok lookup_mem
  AddrsOK DMOK leValue_lt byteValues_length)
open Sel (ofInt)
open Cfg (Scope)

/-! ## Raw actions -/

theorem rbind_def {α β : Type} (x : Raw.Act α) (f : α → Raw.Act β) (M : Raw.Mem) :
    (x >>= f) M = (match x M with
      | .ok (a, M1) => f a M1
      | .error e => .error e) := by
  show (do let (a, M1) ← x M; f a M1) = _
  cases x M <;> rfl

theorem rbind_of {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β} {M M1 : Raw.Mem} {a : α}
    (hx : x M = .ok (a, M1)) : (x >>= f) M = f a M1 := by
  rw [rbind_def, hx]

theorem rpure_eq {α : Type} (a : α) (M : Raw.Mem) : (pure a : Raw.Act α) M = .ok (a, M) := rfl

theorem rget_eq (M : Raw.Mem) : (get : Raw.Act Raw.Mem) M = .ok (M, M) := rfl

theorem rmodify_eq (f : Raw.Mem → Raw.Mem) (M : Raw.Mem) :
    (modify f : Raw.Act Unit) M = .ok ((), f M) := rfl

theorem rset_eq (M M' : Raw.Mem) : (set M' : Raw.Act PUnit) M = .ok ((), M') := rfl

theorem get_ok {m m1 m' : Mem} (h : (get : Act Mem) m = .ok (m1, m')) : m1 = m ∧ m' = m := by
  cases h; exact ⟨rfl, rfl⟩

theorem set_ok {m m1 m' : Mem} {u : PUnit} (h : (set m1 : Act PUnit) m = .ok (u, m')) :
    m' = m1 := by
  cases h; rfl

theorem modify_ok {f : Mem → Mem} {m m' : Mem} {u : PUnit}
    (h : (modify f : Act PUnit) m = .ok (u, m')) : m' = f m := by
  cases h; rfl

theorem stuck_ok {α : Type} {msg : String} {m m' : Mem} {a : α}
    (h : (stuck msg : Act α) m = .ok (a, m')) : False := by
  cases h

theorem throw_ok {α : Type} {f : safecc.C.Fault} {m m' : Mem} {a : α}
    (h : (throw f : Act α) m = .ok (a, m')) : False := by
  cases h

/-! ## Simulation of actions -/

variable (X : Nat) (pf : Platform) (fs : List AllocId)

/-- The C action `x` and the raw action `y`: from related memories, when
`x` succeeds, so does `y`, with results related by `r` and memories still
related. -/
def Sim {α β : Type} (r : α → β → Prop) (x : Act α) (y : Raw.Act β) : Prop :=
  ∀ ⦃m : Mem⦄ ⦃M : Raw.Mem⦄ ⦃a : α⦄ ⦃m' : Mem⦄, MR m M → MInv X pf fs m →
    x m = .ok (a, m') → ∃ b M', y M = .ok (b, M') ∧ r a b ∧ MR m' M' ∧ MInv X pf fs m'

variable {X pf fs}

theorem Sim.bind {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop} {x : Act α}
    {y : Raw.Act β} {f : α → Act γ} {g : β → Raw.Act δ} (h : Sim X pf fs r x y)
    (hf : ∀ a b, r a b → Sim X pf fs r' (f a) (g b)) : Sim X pf fs r' (x >>= f) (y >>= g) := by
  intro m M c m' hr hi hx
  obtain ⟨a, m1, h1, h2⟩ := bind_ok hx
  obtain ⟨b, M1, e1, hab, hr1, hi1⟩ := h hr hi h1
  obtain ⟨d, M', e2, hcd, hr2, hi2⟩ := hf a b hab hr1 hi1 h2
  exact ⟨d, M', by rw [rbind_of e1]; exact e2, hcd, hr2, hi2⟩

theorem Sim.pure {α β : Type} {r : α → β → Prop} {a : α} {b : β} (h : r a b) :
    Sim X pf fs r (Pure.pure a) (Pure.pure b) := by
  intro m M c m' hr hi hx
  obtain ⟨rfl, rfl⟩ := pure_ok hx
  exact ⟨b, M, rfl, h, hr, hi⟩

theorem Sim.mono {α β : Type} {r r' : α → β → Prop} {x : Act α} {y : Raw.Act β}
    (h : Sim X pf fs r x y) (hr : ∀ a b, r a b → r' a b) : Sim X pf fs r' x y := by
  intro m M c m' h1 h2 hx
  obtain ⟨b, M', e, hab, h3, h4⟩ := h h1 h2 hx
  exact ⟨b, M', e, hr _ _ hab, h3, h4⟩

theorem Sim.stuck {α β : Type} {r : α → β → Prop} {msg : String} {y : Raw.Act β} :
    Sim X pf fs r (safecc.C.Interp.stuck msg : Act α) y := by
  intro m M c m' _ _ hx
  exact (stuck_ok hx).elim

theorem Sim.throw {α β : Type} {r : α → β → Prop} {f : safecc.C.Fault} {y : Raw.Act β} :
    Sim X pf fs r (throw f : Act α) y := by
  intro m M c m' _ _ hx
  exact (throw_ok hx).elim

/-! ## Bytes -/

theorem byteValues_rel : ∀ {bs : List MemByte} {vs cs : List UInt8},
    Mem.byteValues bs = .ok vs → BRs bs cs → vs = cs
  | [], vs, cs, h, hb => by
    cases h
    cases cs with
    | nil => rfl
    | cons _ _ => exact absurd hb.1 (by simp)
  | .uninit :: _, _, _, h, _ | .indet :: _, _, _, h, _ => by simp [Mem.byteValues] at h
  | .byte b _ :: bs, vs, cs, h, hb => by
    simp only [Mem.byteValues, bind, Except.bind] at h
    split at h
    · cases h
    rename_i vs' h'
    cases h
    cases cs with
    | nil => exact absurd hb.1 (by simp)
    | cons c cs =>
      have h0 := hb.2 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero, BR] at h0
      rw [h0, byteValues_rel h' ⟨by simpa using hb.1, fun i h1 h2 => by
        have := hb.2 (i + 1) (by simpa using h1) (by simpa using h2)
        simpa only [List.getElem_cons_succ] using this⟩]

theorem leBytes_rel (s v : Nat) (pr : Provenance) :
    BRs ((Mem.leBytes s v).map (MemByte.byte · pr)) (Mem.leBytes s v) :=
  ⟨by simp, fun i _ _ => by simp [BR]⟩

theorem BRs.refl_agg {bs : List MemByte} {cs : List UInt8} (h : BRs bs cs) :
    bs.length = cs.length := h.1

/-! ## Sizes -/

theorem sizeAlignOf_sim (ctx : Ctx Sel.Graph) (t : CType) :
    Sim X pf fs Eq (sizeAlignOf ctx t) (Raw.sizeAlignOf ctx t) := by
  intro m M a m' hr hi h
  obtain ⟨hs, rfl⟩ := sizeAlignOf_ok h
  exact ⟨a, M, by simp [Raw.sizeAlignOf, hs, rpure_eq], rfl, hr, hi⟩

theorem decodeInt_rel {dm : DataModel} {k : IntKind} {bs : List MemByte} {cs : List UInt8}
    {x : Int} (h : Mem.decodeInt dm k bs = .ok x) (hb : BRs bs cs) :
    x = if k = .bool then (Mem.leValue cs : Int) else dm.convert k (Mem.leValue cs) := by
  unfold Mem.decodeInt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i vs hv
  rw [← byteValues_rel hv hb]
  split at h
  · rename_i hk
    simp only [hk, ↓reduceIte]
    split at h
    · cases h; rfl
    · cases h
  · rename_i hk
    cases h
    simp [hk]

/-- What a load at an integer type reads is represented by the word of the raw
bytes (§6.2.6.1p4). -/
theorem decodeIntVal_rel {dm : DataModel} {k : IntKind} {bs : List MemByte} {cs : List UInt8}
    {v : Value} (h : decodeIntVal dm k bs = .ok v) (hb : BRs bs cs) :
    VR X (Sel.ofValue X v) (.int (ofInt X (if k = .bool then (Mem.leValue cs : Int)
      else dm.convert k (Mem.leValue cs)))) := by
  rcases Kit.decodeIntVal_ok h with ⟨x, rfl, hx⟩ | ⟨x, t, rfl, hc, hx⟩
  · rw [decodeInt_rel hx hb]; exact .int _
  · have hk : k ≠ .bool := by rintro rfl; cases hc
    unfold Mem.byteTag at hx
    split at hx
    · rename_i v i
      cases hx
      have hl := hb.1
      match cs, hl with
      | [c], _ =>
      have h0 := hb.2 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero, BR] at h0
      subst h0
      simp only [hk, ↓reduceIte, Mem.leValue, Nat.mul_zero, Nat.add_zero]
      exact .byte _ _
    · cases hx; exact .indet _ _
    · cases hx

/-- The byte stored from a value of character type is represented by the low
8 bits of its word (§6.3.1.3). -/
theorem tagByte_rel {dm : DataModel} {k : IntKind} (hc : k.isChar = true)
    {t : safecc.C.ByteTag} {n N : Nat} (h : VR X (.byte n t) (.int N)) :
    BRs [Mem.tagByte (dm.convert k n) t]
      (Mem.leBytes 1 ((dm.convert k (dm.convert k N)) % (2 : Int) ^ (8 * 1)).toNat) := by
  refine ⟨by simp [Mem.leBytes_length], fun i h1 _ => ?_⟩
  obtain rfl : i = 0 := by simpa using h1
  cases h with
  | indet => trivial
  | byte _ i =>
    have hw : 0 < dm.width k := by rw [(SelSim.isChar_width hc).2.1]; decide
    rw [SelSim.convert_convert _ hw]
    simp only [Mem.tagByte, Mem.leBytes, List.getElem_cons_zero, BR]
    have h0 : 0 ≤ dm.convert k n % 256 := Int.emod_nonneg _ (by decide)
    have h1 : dm.convert k n % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
    rw [show ((2 : Int) ^ (8 * 1)) = 256 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem decodePtr_rel {m : Mem} {bs : List MemByte} {cs : List UInt8} {q : Pointer}
    (h : m.decodePtr bs = .ok q) (hb : BRs bs cs) : q.addr = Mem.leValue cs := by
  unfold Mem.decodePtr at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i vs hv
  rw [← byteValues_rel hv hb]
  split at h
  · split at h <;> cases h <;> rfl
  · cases h; rfl

/-- An access the C memory allows is allowed by the raw memory: it lies
inside a live allocation (§6.2.4p2). -/
theorem check_access {m : Mem} {M : Raw.Mem} (hr : MR m M) {p : Pointer} {n al : Nat}
    {r : AllocId × Nat} (h : m.check p n al = .ok r) : M.canAccess p.addr n = true := by
  obtain ⟨id, off⟩ := r
  obtain ⟨a, ha, -, hl, hk, h1, h2, -, -⟩ := Mem.check_some h
  simp only [Raw.Mem.canAccess, Bool.or_eq_true, List.any_eq_true, hr.slots]
  right
  have hf : id ∉ M.funs := fun hm => by
    obtain ⟨b, hb, hk'⟩ := hr.funs id hm
    rw [ha] at hb
    cases hb
    exact hk' hk
  refine ⟨(a.slot, id), ?_, by simp [Allocation.slot, hf, hl, h1, h2]⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simp [safecc.C.Mem.slots, ha]

/-- An access the C memory allows is aligned (§6.3.2.3p7). -/
theorem check_align {m : Mem} {p : Pointer} {n al : Nat} {r : AllocId × Nat}
    (h : m.check p n al = .ok r) : ¬ (al ≠ 0 ∧ p.addr % al ≠ 0) := by
  obtain ⟨id, off⟩ := r
  obtain ⟨a, -, -, -, -, -, -, h1, -⟩ := Mem.check_some h
  exact h1

theorem rsizeAt_eq {B : Type} {ctx : Ctx B} {t : CType} {a s al : Nat}
    (hs : safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, al)) (h : ¬ (al ≠ 0 ∧ a % al ≠ 0))
    (M : Raw.Mem) : Raw.sizeAt ctx t a M = .ok ((s, al), M) := by
  unfold Raw.sizeAt
  rw [hs]
  dsimp only
  rw [if_neg h]
  rfl

theorem raccess_eq {M : Raw.Mem} {a n : Nat} (h : M.canAccess a n = true) :
    Raw.access a n M = .ok ((), M) := by
  unfold Raw.access
  rw [rbind_of (rget_eq M)]
  simp only [h, ↓reduceIte]
  rfl

theorem loadBytes_access {m : Mem} {M : Raw.Mem} (hr : MR m M) {p : Pointer} {n al : Nat}
    {bs : List MemByte} (h : m.loadBytes p n al = .ok bs) : M.canAccess p.addr n = true := by
  unfold Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    exact check_access hr hc

theorem loadBytes_align {m : Mem} {p : Pointer} {n al : Nat} {bs : List MemByte}
    (h : m.loadBytes p n al = .ok bs) : ¬ (al ≠ 0 ∧ p.addr % al ≠ 0) := by
  unfold Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    exact check_align hc

theorem storeBytes_align {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : ¬ (al ≠ 0 ∧ p.addr % al ≠ 0) := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    exact check_align hc

theorem storeBytes_access {m m' : Mem} {M : Raw.Mem} (hr : MR m M) {p : Pointer}
    {bs : List MemByte} {al : Nat} (h : m.storeBytes p bs al = .ok m') :
    M.canAccess p.addr bs.length = true := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    exact check_access hr hc

theorem raw_xlen (ctx : Ctx Sel.Graph) : Raw.xlen ctx = Sel.xlen ctx := rfl

theorem loadVal_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X) (t : CType) (p : Pointer) :
    Sim X pf fs (fun v V => VR X (Sel.ofValue X v) V) (Sel.loadObj ctx t p)
      (Raw.loadVal ctx t p.addr) := by
  intro m M v m' hr hi h
  unfold Sel.loadObj at h
  split at h
  · exact (stuck_ok h).elim
  rename_i hf
  unfold loadVal at h
  obtain ⟨⟨s, al⟩, m1, h1, hc⟩ := bind_ok h
  clear h
  obtain ⟨hs, rfl⟩ := sizeAlignOf_ok h1
  dsimp only at hc
  obtain ⟨m2, m3, h2, hd⟩ := bind_ok hc
  clear hc
  obtain ⟨rfl, rfl⟩ := get_ok h2
  obtain ⟨bs, m4, h3, h⟩ := bind_ok hd
  clear hd
  obtain ⟨hb, rfl⟩ := liftUB_ok h3
  have hbc := loadBytes_rel hr hi.wf hb
  have hlen : bs.length = s := by rw [hbc.1]; simp
  have hacc := loadBytes_access hr hb
  have hal := loadBytes_align hb
  cases t with
  | int k =>
    dsimp only at h
    obtain ⟨hx, rfl⟩ := liftUB_ok h
    refine ⟨.int (ofInt (Raw.xlen ctx) (if k = .bool then (Mem.leValue (M.read p.addr s) : Int)
      else ctx.dm.convert k (Mem.leValue (M.read p.addr s)))), M, ?_, ?_, hr, hi⟩
    · simp only [Raw.loadVal]; rw [rbind_of (rsizeAt_eq hs hal _)]; dsimp only
      rw [rbind_of (raccess_eq hacc)]; rfl
    rw [raw_xlen, hX]
    exact decodeIntVal_rel hx hbc
  | pointer q t' =>
    dsimp only at h
    obtain ⟨x, m5, h4, h5⟩ := bind_ok h
    obtain ⟨hx, rfl⟩ := liftUB_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok h5
    refine ⟨.int (Mem.leValue (M.read p.addr s)), M, ?_, ?_, hr, hi⟩
    · simp only [Raw.loadVal]; rw [rbind_of (rsizeAt_eq hs hal _)]; dsimp only
      rw [rbind_of (raccess_eq hacc)]; rfl
    have hs' : s = ctx.dm.sizeofPointer := by
      simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hs
      exact hs.1.symm
    have hlt := SelSim.decodePtr_addr (X := X) (by rw [hlen, hs', ← hX, Sel.xlen]; omega) hx
    have := VR.ptr x hlt
    rwa [decodePtr_rel hx hbc] at this
  | composite kd tag =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨.agg (M.read p.addr s), M, ?_, .agg hbc, hr, hi⟩
    simp only [Raw.loadVal]; rw [rbind_of (rsizeAt_eq hs hal _)]; dsimp only
    rw [rbind_of (raccess_eq hacc)]; rfl
  | float _ => exact absurd rfl hf
  | _ => exact (stuck_ok h).elim

theorem check_lt {m : Mem} {p : Pointer} {n al : Nat} {r : AllocId × Nat} (hb : m.Bounded)
    (h : m.check p n al = .ok r) : m.floor ≤ p.addr ∧ p.addr + n < m.limit := by
  obtain ⟨id, off⟩ := r
  obtain ⟨a, ha, -, -, -, h1, h2, -⟩ := Mem.check_some h
  have := hb (a.base, a.size) (List.mem_map.2 ⟨a, List.mem_of_getElem? ha, rfl⟩)
  simp only at this
  omega

theorem loadBytes_lt {m : Mem} {p : Pointer} {n al : Nat} {bs : List MemByte} (hb : m.Bounded)
    (h : m.loadBytes p n al = .ok bs) : m.floor ≤ p.addr ∧ p.addr + n < m.limit := by
  unfold Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    exact check_lt hb hc

theorem storeBytes_lt {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hb : m.Bounded) (h : m.storeBytes p bs al = .ok m') :
    m.floor ≤ p.addr ∧ p.addr + bs.length < m.limit := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    exact check_lt hb hc

theorem stuck_bind_ok {α β : Type} {msg : String} {f : α → Act β} {m m' : Mem} {b : β}
    (h : ((stuck msg : Act α) >>= f) m = .ok (b, m')) : False := by
  obtain ⟨_, _, h1, -⟩ := bind_ok h
  exact stuck_ok h1

theorem throw_bind_ok {α β : Type} {e : safecc.C.Fault} {f : α → Act β} {m m' : Mem} {b : β}
    (h : ((throw e : Act α) >>= f) m = .ok (b, m')) : False := by
  obtain ⟨_, _, h1, -⟩ := bind_ok h
  exact throw_ok h1

/-- The end of a store: the bytes `bs` written at `p`. -/
theorem store_tail {p : Pointer} {al : Nat} {bs : List MemByte} {cs : List UInt8}
    (hbc : BRs bs cs) {m m' : Mem} {M : Raw.Mem} {u : PUnit} (hr : MR m M)
    (hi : MInv X pf fs m)
    (h : (do let bs ← (pure bs : Act (List MemByte)); let m ← get
             let x ← liftUB (m.storeBytes p bs al); set x : Act PUnit) m = .ok (u, m')) :
    MR m' (M.write p.addr cs) ∧ MInv X pf fs m' ∧
      (m.floor ≤ p.addr ∧ p.addr + bs.length < m.limit) ∧
      M.canAccess p.addr bs.length = true ∧ ¬ (al ≠ 0 ∧ p.addr % al ≠ 0) := by
  obtain ⟨b1, m1, h1, h2⟩ := bind_ok h
  clear h
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  obtain ⟨m3, m4, h5, h6⟩ := bind_ok h2
  clear h2
  obtain ⟨rfl, rfl⟩ := get_ok h5
  obtain ⟨m5, m6, h7, h8⟩ := bind_ok h6
  clear h6
  obtain ⟨hst, rfl⟩ := liftUB_ok h7
  have := set_ok h8
  subst this
  exact ⟨storeBytes_rel hr hi hbc hst, storeBytes_inv hi hst, storeBytes_lt hi.bounded hst,
    storeBytes_access hr hst, storeBytes_align hst⟩

/-- The end of a store of a value that carries a byte. -/
theorem storeVal_byte (ctx : Ctx Sel.Graph) (t : CType) (p : Pointer) {n N : Nat}
    {tg : safecc.C.ByteTag} (hv : VR X (.byte n tg) (.int N)) {m m' : Mem} {M : Raw.Mem} {u : Unit}
    (hr : MR m M) (hi : MInv X pf fs m)
    (h : storeVal ctx t p (Sel.toValue ctx.dm t (.byte n tg)) m = .ok (u, m')) :
    ∃ b M', Raw.storeVal ctx t p.addr (.int N) M = .ok (b, M') ∧ True ∧ MR m' M' ∧
      MInv X pf fs m' := by
  unfold storeVal at h
  obtain ⟨⟨s, al⟩, m1, h1, h2⟩ := bind_ok h
  clear h
  obtain ⟨hs, rfl⟩ := sizeAlignOf_ok h1
  cases t with
  | int k =>
    simp only [Sel.toValue] at h2
    by_cases hc : k.isChar = true
    · simp only [hc, ↓reduceIte] at h2
      obtain ⟨hr', hi', -, hacc, hal⟩ := store_tail (tagByte_rel hc hv) hr hi h2
      have h1 : s = 1 := by
        simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hs
        rw [← hs.1, (SelSim.isChar_width hc).2.2]
      subst h1
      simp only [List.length_singleton] at hacc
      refine ⟨(), _, ?_, trivial, hr', hi'⟩
      simp only [Raw.storeVal]; rw [rbind_of (rsizeAt_eq hs hal _)]; dsimp only
      rw [rbind_of (rpure_eq _ _), rbind_of (raccess_eq hacc)]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2
      exact (throw_bind_ok h2).elim
  | float kf => cases kf <;> exact (throw_bind_ok h2).elim
  | _ => exact (stuck_bind_ok h2).elim

theorem storeVal_sim (ctx : Ctx Sel.Graph) (t : CType) (p : Pointer) {v : Sel.Val}
    {V : Raw.Val} (hv : VR X v V) :
    Sim X pf fs (fun _ _ => True) (storeVal ctx t p (Sel.toValue ctx.dm t v))
      (Raw.storeVal ctx t p.addr V) := by
  intro m M u m' hr hi h
  have h0 := h
  unfold storeVal at h
  obtain ⟨⟨s, al⟩, m1, h1, h2⟩ := bind_ok h
  clear h
  obtain ⟨hs, rfl⟩ := sizeAlignOf_ok h1
  cases hv with
  | int n =>
    cases t with
    | int k =>
      obtain ⟨hr', hi', -, hacc, hal⟩ := store_tail (leBytes_rel _ _ _) hr hi h2
      simp only [List.length_map, Mem.leBytes_length] at hacc
      refine ⟨(), _, ?_, trivial, hr', hi'⟩
      simp only [Raw.storeVal]; rw [rbind_of (rsizeAt_eq hs hal _)]; dsimp only
      rw [rbind_of (rpure_eq _ _), rbind_of (raccess_eq hacc)]; rfl
    | float kf => cases kf <;> exact (throw_bind_ok h2).elim
    | _ => exact (stuck_bind_ok h2).elim
  | byte n i => exact storeVal_byte ctx t p (.byte n i) hr hi h0
  | indet n N => exact storeVal_byte ctx t p (.indet n N) hr hi h0
  | ptr q hq =>
    cases t with
    | pointer _ _ =>
      obtain ⟨hr', hi', -, hacc, hal⟩ := store_tail (leBytes_rel _ _ _) hr hi h2
      simp only [List.length_map, Mem.leBytes_length] at hacc
      refine ⟨(), _, ?_, trivial, hr', hi'⟩
      simp only [Raw.storeVal]; rw [rbind_of (rsizeAt_eq hs hal _)]; dsimp only
      rw [rbind_of (rpure_eq _ _), rbind_of (raccess_eq hacc)]; rfl
    | float kf => cases kf <;> exact (stuck_bind_ok h2).elim
    | _ => exact (stuck_bind_ok h2).elim
  | @agg bs cs hb =>
    cases t with
    | composite _ _ =>
      by_cases hl : bs.length = s
      · have hl' : cs.length = s := by rw [← hb.1]; exact hl
        simp only [Sel.toValue, hl, ↓reduceIte] at h2
        obtain ⟨hr', hi', -, hacc, hal⟩ := store_tail hb hr hi h2
        rw [hl] at hacc
        refine ⟨(), _, ?_, trivial, hr', hi'⟩
        simp only [Raw.storeVal]
        rw [rbind_of (rsizeAt_eq hs hal _)]
        simp only [hl', ↓reduceIte]
        rw [rbind_of (rpure_eq _ _), rbind_of (raccess_eq hacc)]
        rfl
      · simp only [Sel.toValue, hl, ↓reduceIte] at h2
        exact (stuck_bind_ok h2).elim
    | float kf => cases kf <;> exact (throw_bind_ok h2).elim
    | _ => exact (stuck_bind_ok h2).elim
  | undef =>
    cases t with
    | float kf => cases kf <;> exact (throw_bind_ok h2).elim
    | _ => exact (throw_bind_ok h2).elim

/-! ## Volatile accesses -/

/-- An integer type takes at least one byte, when every width is positive. -/
theorem int_size_pos {dm : safecc.C.DataModel} (hw : ∀ k, 0 < dm.width k) {env : safecc.C.TypeEnv}
    {k : IntKind} {s al : Nat} (hs : safecc.C.sizeAlign dm env (.int k) = some (s, al)) :
    0 < s := by
  rw [safecc.C.sizeAlign_int] at hs
  cases hs
  have := hw k
  cases k <;> first
    | exact Nat.one_pos
    | (refine Nat.pos_of_ne_zero fun h0 => ?_
       have e : 0 < safecc.C.DataModel.charBit * dm.sizeOf _ := this
       rw [h0] at e
       exact absurd e (by decide))

/-- An access between the floor and the limit is not a device access:
devices lie below the floor or above every allocation. -/
theorem not_inDevice {pf : Platform} {m : Mem} (hi : MInv X pf fs m) {a s : Nat}
    (h : m.floor ≤ a ∧ a + s < m.limit) (hs : 0 < s) : inDevice pf a s = false := by
  unfold inDevice
  rw [Bool.and_eq_false_iff, List.any_eq_false]
  left
  intro d hd
  have := hi.devices d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro h1
  omega

theorem emit_ok {e : safecc.C.Event} {m m' : Mem} {u : Unit} (h : emit e m = .ok (u, m')) :
    m' = { m with events := e :: m.events } := by
  cases h; rfl

theorem emit_rel {m : Mem} {M : Raw.Mem} (hr : MR m M) (e : safecc.C.Event) :
    MR { m with events := e :: m.events } { M with events := e :: M.events } :=
  ⟨hr.slots, hr.limit, by simp [hr.events], hr.place, hr.frames, hr.bytes, hr.funs, hr.floor⟩

theorem emit_inv {m : Mem} (hi : MInv X pf fs m) (e : safecc.C.Event) :
    MInv X pf fs { m with events := e :: m.events } :=
  ⟨hi.wf, hi.sep, hi.bounded, hi.limit, hi.devices, hi.funs⟩

theorem emitAccess_ok {ctx : Ctx Sel.Graph} {ev : Nat → Nat → Int → safecc.C.Event} {a s : Nat} {x : Int} {m m' : Mem}
    {u : Unit} (h : emitAccess ctx ev a s x m = .ok (u, m')) :
    m' = { m with events := accessEvents ctx.dm.sizeofPointer ev a s x ++ m.events } := by
  cases h; rfl

theorem events_rel {m : Mem} {M : Raw.Mem} (hr : MR m M) (es : List safecc.C.Event) :
    MR { m with events := es ++ m.events } { M with events := es ++ M.events } :=
  ⟨hr.slots, hr.limit, by simp [hr.events], hr.place, hr.frames, hr.bytes, hr.funs, hr.floor⟩

theorem events_inv {m : Mem} (hi : MInv X pf fs m) (es : List safecc.C.Event) :
    MInv X pf fs { m with events := es ++ m.events } :=
  ⟨hi.wf, hi.sep, hi.bounded, hi.limit, hi.devices, hi.funs⟩

/-- A load of an integer: the value of the raw bytes. -/
theorem loadVal_int_rel (ctx : Ctx Sel.Graph) {k : IntKind} {p : Pointer} {m m' : Mem}
    {M : Raw.Mem} {v : Value} (hr : MR m M) (hi : MInv X pf fs m)
    (h : loadVal ctx (.int k) p m = .ok (v, m')) :
    m' = m ∧ ∃ s al, safecc.C.sizeAlign ctx.dm ctx.tenv (.int k) = some (s, al) ∧
      (m.floor ≤ p.addr ∧ p.addr + s < m.limit) ∧ M.canAccess p.addr s = true ∧
      ¬ (al ≠ 0 ∧ p.addr % al ≠ 0) ∧
      VR X (Sel.ofValue X v) (.int (ofInt X (if k = .bool then (Mem.leValue (M.read p.addr s) : Int)
        else ctx.dm.convert k (Mem.leValue (M.read p.addr s))))) ∧
      ∀ x, v.num? = some x → x = (if k = .bool then (Mem.leValue (M.read p.addr s) : Int)
        else ctx.dm.convert k (Mem.leValue (M.read p.addr s))) := by
  unfold loadVal at h
  obtain ⟨⟨s, al⟩, m1, h1, hc⟩ := bind_ok h
  clear h
  obtain ⟨hs, rfl⟩ := sizeAlignOf_ok h1
  dsimp only at hc
  obtain ⟨m2, m3, h2, hd⟩ := bind_ok hc
  clear hc
  obtain ⟨rfl, rfl⟩ := get_ok h2
  obtain ⟨bs, m4, h3, h⟩ := bind_ok hd
  clear hd
  obtain ⟨hb, rfl⟩ := liftUB_ok h3
  have hbc := loadBytes_rel hr hi.wf hb
  obtain ⟨hx, rfl⟩ := liftUB_ok h
  refine ⟨rfl, s, al, hs, loadBytes_lt hi.bounded hb, loadBytes_access hr hb, loadBytes_align hb,
    decodeIntVal_rel hx hbc, fun x hv => ?_⟩
  rcases Kit.decodeIntVal_ok hx with ⟨y, rfl, hy⟩ | ⟨y, t, rfl, hc, hy⟩
  · cases hv; exact decodeInt_rel hy hbc
  · have hk : k ≠ .bool := by rintro rfl; cases hc
    unfold Mem.byteTag at hy
    split at hy
    · rename_i v i
      cases hy; cases hv
      have hl := hbc.1
      generalize M.read p.addr s = cs at hbc hl
      match cs, hl with
      | [c], _ =>
      have h0 := hbc.2 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero, BR] at h0
      subst h0
      simp only [hk, ↓reduceIte, Mem.leValue, Nat.mul_zero, Nat.add_zero]
    · cases hy; cases hv
    · cases hy

/-- A pointer takes the room of an `unsigned long`. -/
theorem sizeAlign_ptr_ulong {ctx : Ctx Sel.Graph} (hX : Sel.xlen ctx = X)
    (hu : ctx.dm.width .ulong = X) (env : safecc.C.TypeEnv) (q : safecc.C.Quals) (t : CType) :
    safecc.C.sizeAlign ctx.dm env (.pointer q t) = safecc.C.sizeAlign ctx.dm env (.int .ulong) := by
  have e1 : 8 * ctx.dm.sizeofPointer = X := hX
  have e2 : 8 * ctx.dm.sizeofLong = X := hu
  have e : ctx.dm.sizeofPointer = ctx.dm.sizeofLong := by omega
  simp only [safecc.C.sizeAlign, safecc.C.DataModel.sizeOf, e]

/-- An address is a number of the kind `unsigned long`. -/
theorem convert_ulong_addr {dm : safecc.C.DataModel} (hu : dm.width .ulong = X) {a : Nat}
    (ha : a < 2 ^ X) : dm.convert .ulong (a : Int) = a := by
  have h : ((a : Int) % (2 : Int) ^ X) = a :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha)
  simp [safecc.C.DataModel.convert, safecc.C.DataModel.isSigned, hu, h]

theorem ofInt_nat {a : Nat} (ha : a < 2 ^ X) : ofInt X (a : Int) = a := by
  unfold ofInt
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha), Int.toNat_natCast]

theorem volatileLoad_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X)
    (hw : ∀ k, 0 < ctx.dm.width k) (k : IntKind) (p : Pointer) :
    Sim X ctx.platform fs (fun v V => VR X (Sel.ofValue X v) V) (volatileLoad ctx k p)
      (Raw.volatileLoad ctx k p.addr) := by
  intro m M v m' hr hi h
  unfold volatileLoad at h
  obtain ⟨⟨s, al⟩, m1, h1, hc⟩ := bind_ok h
  clear h
  obtain ⟨hs, e1⟩ := sizeAlignOf_ok h1
  subst m1
  dsimp only at hc
  split at hc
  · rename_i hdev
    simp only [isDeviceAccess, Bool.and_eq_true, decide_eq_true_eq] at hdev
    have hin : inDevice ctx.platform p.addr s = true := hdev.2
    split at hc
    · obtain ⟨_, _, h3, _⟩ := bind_ok hc
      exact (throw_ok h3).elim
    rename_i hal
    obtain ⟨m2, m3, h2, hd⟩ := bind_ok hc
    clear hc
    obtain ⟨e2, e3⟩ := get_ok h2
    subst m2 m3
    have hraw : ∀ x : Int, x = (if k = .bool then (deviceBits ctx.platform m.events.reverse p.addr s
        : Int) else ctx.dm.convert k (deviceBits ctx.platform m.events.reverse p.addr s)) →
        Raw.volatileLoad ctx k p.addr M = .ok (.int (ofInt (Raw.xlen ctx) x),
          { M with events := .vread p.addr s x :: M.events }) := by
      intro x hx
      subst hx
      simp only [Raw.volatileLoad]
      rw [rbind_of (rsizeAt_eq hs hal _)]
      simp only [hin, ↓reduceIte, accessEvents_one hdev.1.2]
      rw [rbind_of (rget_eq M)]
      conv => lhs; rw [hr.events]
      rfl
    generalize deviceBits ctx.platform m.events.reverse p.addr s = n at hd hraw
    split at hd
    · rename_i hk
      subst hk
      obtain ⟨x, m4, hx, hd2⟩ := bind_ok hd
      clear hd
      split at hx
      · obtain ⟨rfl, rfl⟩ := pure_ok hx
        obtain ⟨u, m5, h3, he⟩ := bind_ok hd2
        have := emit_ok h3
        subst this
        obtain ⟨rfl, rfl⟩ := pure_ok he
        refine ⟨.int (ofInt (Raw.xlen ctx) n), _, hraw _ (by simp), ?_, emit_rel hr _,
          emit_inv hi _⟩
        simp only [Sel.ofValue, raw_xlen, hX]
        exact .int _
      · exact (throw_ok hx).elim
    · rename_i hk
      obtain ⟨x, m4, hx, hd2⟩ := bind_ok hd
      clear hd
      obtain ⟨rfl, rfl⟩ := pure_ok hx
      obtain ⟨u, m5, h3, he⟩ := bind_ok hd2
      have := emit_ok h3
      subst this
      obtain ⟨rfl, rfl⟩ := pure_ok he
      refine ⟨.int (ofInt (Raw.xlen ctx) (ctx.dm.convert k n)), _, hraw _ (by simp [hk]), ?_,
        emit_rel hr _, emit_inv hi _⟩
      simp only [Sel.ofValue, raw_xlen, hX]
      exact .int _
  · rename_i hdev
    obtain ⟨w, m2, h2, hd⟩ := bind_ok hc
    clear hc
    obtain ⟨rfl, ⟨s', al', hs', hlt, hacc, hal, hvr, hnum⟩⟩ := loadVal_int_rel ctx hr hi h2
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    obtain ⟨x, m3, h3, hd'⟩ := bind_ok hd
    clear hd
    obtain ⟨hk, rfl⟩ := asInt_ok h3
    obtain rfl := hnum x hk
    obtain ⟨u, m4, h4, he⟩ := bind_ok hd'
    clear hd'
    have := emitAccess_ok h4
    subst this
    obtain ⟨rfl, rfl⟩ := pure_ok he
    have hin := not_inDevice hi hlt (int_size_pos hw hs)
    refine ⟨.int (ofInt (Raw.xlen ctx) (if k = .bool then (Mem.leValue (M.read p.addr s) : Int)
        else ctx.dm.convert k (Mem.leValue (M.read p.addr s)))), _, ?_, ?_, events_rel hr _,
      events_inv hi _⟩
    · simp only [Raw.volatileLoad]
      rw [rbind_of (rsizeAt_eq hs hal _)]
      simp only [hin, Bool.false_eq_true, ↓reduceIte]
      rw [rbind_of (raccess_eq hacc)]
      rfl
    · rw [raw_xlen, hX]
      exact hvr

theorem volatileStore_sim (ctx : Ctx Sel.Graph) (hw : ∀ k, 0 < ctx.dm.width k) (k : IntKind)
    (p : Pointer) {v : Sel.Val} {V : Raw.Val} (hv : VR X v V) :
    Sim X ctx.platform fs (fun _ _ => True)
      (volatileStore ctx k p (Sel.toValue ctx.dm (.int k) v))
      (Raw.volatileStore ctx k p.addr V) := by
  intro m M w m' hr hi h
  unfold volatileStore at h
  obtain ⟨⟨s, al⟩, m1, h1, hc⟩ := bind_ok h
  clear h
  obtain ⟨hs, e1⟩ := sizeAlignOf_ok h1
  subst m1
  dsimp only at hc
  obtain ⟨x0, m2, h2, hd⟩ := bind_ok hc
  clear hc
  cases hv with
  | ptr _ _ => simp only [Sel.toValue, asIntFor] at h2; split at h2 <;> cases h2
  | agg _ => simp only [Sel.toValue, asIntFor] at h2; split at h2 <;> cases h2
  | undef => simp only [Sel.toValue, asIntFor] at h2; split at h2 <;> cases h2
  | indet n N => simp only [Sel.toValue, asIntFor] at h2; split at h2 <;> cases h2
  | byte n i =>
  simp only [Sel.toValue, asIntFor] at h2 hd
  by_cases hc : k.isChar = true
  rotate_left
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
  simp only [hc, ↓reduceIte, convTag] at h2 hd
  obtain ⟨rfl, rfl⟩ := pure_ok (show (Pure.pure (ctx.dm.convert k (n : Int)) : Act Int) m = _ from h2)
  split at hd
  · rename_i hdev
    have hin : inDevice ctx.platform p.addr s = true := by
      simp only [isDeviceAccess, Bool.and_eq_true] at hdev
      exact hdev.2
    split at hd
    · obtain ⟨_, _, h3, _⟩ := bind_ok hd
      exact (throw_ok h3).elim
    rename_i hal
    obtain ⟨u', m5, h5, he'⟩ := bind_ok hd
    clear hd
    have := emitAccess_ok h5
    subst this
    obtain ⟨-, rfl⟩ := pure_ok he'
    refine ⟨(), _, ?_, trivial, events_rel hr _, events_inv hi _⟩
    simp only [Raw.volatileStore]
    rw [rbind_of (rsizeAt_eq hs hal _)]
    simp only [hin, ↓reduceIte, rbind_of (rpure_eq _ _)]
    rfl
  · obtain ⟨u, m4, h4, he⟩ := bind_ok hd
    clear hd
    -- the store
    unfold storeVal at h4
    obtain ⟨⟨s2, al2⟩, m5, h5, hst⟩ := bind_ok h4
    clear h4
    obtain ⟨hs2, e5⟩ := sizeAlignOf_ok h5
    subst m5
    rw [hs] at hs2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs2)
    obtain rfl : s = 1 := by
      simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1, (SelSim.isChar_width hc).2.2]
    have hkb : k.isChar = true := by
      cases hk0 : k.isChar with
      | true => rfl
      | false =>
        simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hst
        exact (stuck_bind_ok hst).elim
    simp only [hkb, ↓reduceIte] at hst
    have cc : ∀ y, ctx.dm.convert k (ctx.dm.convert k y) = ctx.dm.convert k y :=
      fun y => SelSim.convert_convert y (hw k)
    have hbc : BRs [Mem.tagByte (ctx.dm.convert k (ctx.dm.convert k (n : Int))) (.prov i)]
        (Mem.leBytes 1 (ctx.dm.convert k (ctx.dm.convert k (n : Int)) % (2 : Int) ^ (8 * 1)).toNat) := by
      have h := tagByte_rel (X := X) (dm := ctx.dm) hc (VR.byte n i)
      rw [cc] at h ⊢
      exact h
    obtain ⟨hr', hi', hlt, hacc, hal⟩ := store_tail hbc hr hi hst
    rw [List.length_singleton] at hlt hacc
    have hin := not_inDevice hi hlt (int_size_pos hw hs)
    obtain ⟨u', m6, h6, he'⟩ := bind_ok he
    have := emitAccess_ok h6
    subst this
    obtain ⟨-, rfl⟩ := pure_ok he'
    refine ⟨(), _, ?_, trivial, events_rel hr' _, events_inv hi' _⟩
    simp only [Raw.volatileStore]
    rw [rbind_of (rsizeAt_eq hs hal _)]
    simp only [hin, Bool.false_eq_true, ↓reduceIte, rbind_of (rpure_eq _ _)]
    rw [rbind_def, raccess_eq hacc]
    rfl
  | int n =>
  simp only [Sel.toValue, asIntFor, asInt, asPromInt, ite_self, convTag] at h2 hd
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  split at hd
  · rename_i hdev
    have hin : inDevice ctx.platform p.addr s = true := by
      simp only [isDeviceAccess, Bool.and_eq_true] at hdev
      exact hdev.2
    split at hd
    · obtain ⟨_, _, h3, _⟩ := bind_ok hd
      exact (throw_ok h3).elim
    rename_i hal
    obtain ⟨u', m5, h5, he'⟩ := bind_ok hd
    clear hd
    have := emitAccess_ok h5
    subst this
    obtain ⟨-, rfl⟩ := pure_ok he'
    refine ⟨(), _, ?_, trivial, events_rel hr _, events_inv hi _⟩
    simp only [Raw.volatileStore]
    rw [rbind_of (rsizeAt_eq hs hal _)]
    simp only [hin, ↓reduceIte, rbind_of (rpure_eq _ _)]
    rfl
  · obtain ⟨u, m4, h4, he⟩ := bind_ok hd
    clear hd
    -- the store
    unfold storeVal at h4
    obtain ⟨⟨s2, al2⟩, m5, h5, hst⟩ := bind_ok h4
    clear h4
    obtain ⟨hs2, e5⟩ := sizeAlignOf_ok h5
    subst m5
    rw [hs] at hs2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs2)
    have cc : ∀ y, ctx.dm.convert k (ctx.dm.convert k y) = ctx.dm.convert k y :=
      fun y => SelSim.convert_convert y (hw k)
    obtain ⟨hr', hi', hlt, hacc, hal⟩ := store_tail (M := M)
      (cs := Mem.leBytes s (ctx.dm.convert k (ctx.dm.convert k n) % (2 : Int) ^ (8 * s)).toNat)
      (by simp only [Mem.encodeInt, cc]; exact leBytes_rel _ _ _) hr hi hst
    rw [Mem.encodeInt, List.length_map, Mem.leBytes_length] at hlt hacc
    have hin := not_inDevice hi hlt (int_size_pos hw hs)
    obtain ⟨u', m6, h6, he'⟩ := bind_ok he
    have := emitAccess_ok h6
    subst this
    obtain ⟨-, rfl⟩ := pure_ok he'
    refine ⟨(), _, ?_, trivial, events_rel hr' _, events_inv hi' _⟩
    simp only [Raw.volatileStore]
    rw [rbind_of (rsizeAt_eq hs hal _)]
    simp only [hin, Bool.false_eq_true, ↓reduceIte, rbind_of (rpure_eq _ _)]
    rw [rbind_def, raccess_eq hacc]
    rfl

/-- A volatile read of a pointer is, on the machine, one of an `unsigned long`: the
number is the address, which the event of the source has too. -/
theorem volatilePtrLoad_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X)
    (hw : ∀ k, 0 < ctx.dm.width k) (hu : ctx.dm.width .ulong = X) (q : safecc.C.Quals) (t : CType)
    (p : Pointer) :
    Sim X ctx.platform fs (fun v V => VR X (Sel.ofValue X v) V)
      (volatilePtrLoad ctx (.pointer q t) p) (Raw.volatileLoad ctx .ulong p.addr) := by
  intro m M v m' hr hi h
  unfold volatilePtrLoad at h
  obtain ⟨⟨s, al⟩, m1, h1, ha1⟩ := bind_ok h
  clear h
  obtain ⟨hs, e1⟩ := sizeAlignOf_ok h1
  subst m1
  dsimp only at ha1
  obtain ⟨w, m2, h2, ha2⟩ := bind_ok ha1
  clear ha1
  have hlx := loadVal_sim (fs := fs) (pf := ctx.platform) ctx hX (.pointer q t) p hr hi h2
  unfold loadVal at h2
  obtain ⟨⟨s', al'⟩, m3, h3, hb1⟩ := bind_ok h2
  clear h2
  obtain ⟨hs', e3⟩ := sizeAlignOf_ok h3
  subst m3
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  dsimp only at hb1
  obtain ⟨m4, m5, h4, hb2⟩ := bind_ok hb1
  clear hb1
  obtain ⟨rfl, rfl⟩ := get_ok h4
  obtain ⟨bs, m6, h5, hb3⟩ := bind_ok hb2
  clear hb2
  obtain ⟨hb, rfl⟩ := liftUB_ok h5
  obtain ⟨r, m7, h6, hb4⟩ := bind_ok hb3
  clear hb3
  obtain ⟨hx, rfl⟩ := liftUB_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok hb4
  have hbc := loadBytes_rel hr hi.wf hb
  have hlen : bs.length = s := by rw [hbc.1]; simp
  have hacc := loadBytes_access hr hb
  have hal := loadBytes_align hb
  obtain ⟨u, m9, h8, ha4⟩ := bind_ok (show (emit (.vread p.addr s (r.addr : Int)) >>=
    fun _ => (pure (.ptr r) : Act Value)) _ = .ok (v, m') from ha2)
  clear ha2
  have := emit_ok h8
  subst this
  obtain ⟨rfl, rfl⟩ := pure_ok ha4
  have hs2 : safecc.C.sizeAlign ctx.dm ctx.tenv (.int .ulong) = some (s, al) := by
    rw [← hs]; exact (sizeAlign_ptr_ulong hX hu _ _ _).symm
  have hs' : s = ctx.dm.sizeofPointer := by
    simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hs
    exact hs.1.symm
  have hlt := SelSim.decodePtr_addr (X := X) (by rw [hlen, hs', ← hX, Sel.xlen]; omega) hx
  have ha := decodePtr_rel hx hbc
  have hin := not_inDevice hi (loadBytes_lt hi.bounded hb) (int_size_pos hw hs2)
  have hc := convert_ulong_addr hu hlt
  refine ⟨.int (ofInt (Raw.xlen ctx) (r.addr : Int)), _, ?_, ?_, emit_rel hr _, emit_inv hi _⟩
  · simp only [Raw.volatileLoad]
    rw [rbind_of (rsizeAt_eq hs2 hal _)]
    simp only [hin, Bool.false_eq_true, ↓reduceIte, accessEvents_one (Nat.le_of_eq hs')]
    rw [rbind_of (raccess_eq hacc)]
    rw [← hc, ha]
    rfl
  · rw [raw_xlen, hX, ofInt_nat hlt]
    exact .ptr _ hlt

/-- A volatile write of a pointer, as `volatilePtrLoad_sim`. -/
theorem volatilePtrStore_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X)
    (hw : ∀ k, 0 < ctx.dm.width k) (hu : ctx.dm.width .ulong = X) (q : safecc.C.Quals) (t : CType)
    (p : Pointer) {v : Sel.Val} {V : Raw.Val} (hv : VR X v V) :
    Sim X ctx.platform fs (fun _ _ => True)
      (volatilePtrStore ctx (.pointer q t) p (Sel.toValue ctx.dm (.pointer q t) v))
      (Raw.volatileStore ctx .ulong p.addr V) := by
  intro m M w m' hr hi h
  unfold volatilePtrStore at h
  obtain ⟨⟨s, al⟩, m1, h1, ha1⟩ := bind_ok h
  clear h
  obtain ⟨hs, e1⟩ := sizeAlignOf_ok h1
  subst m1
  dsimp only at ha1
  cases hv with
  | ptr r' hlt =>
    obtain ⟨u, m3, h3, ha3⟩ := bind_ok (show (storeVal ctx (.pointer q t) p (.ptr r') >>=
      fun _ => emit (.vwrite p.addr s (r'.addr : Int)) >>=
        fun _ => (pure (.ptr r') : Act Value)) _ = .ok (w, m') from ha1)
    clear ha1
    unfold storeVal at h3
    obtain ⟨⟨s', al'⟩, m4, h4, hst⟩ := bind_ok h3
    clear h3
    dsimp only at hst
    obtain ⟨hs', e4⟩ := sizeAlignOf_ok h4
    subst m4
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    have hs2 : safecc.C.sizeAlign ctx.dm ctx.tenv (.int .ulong) = some (s, al) := by
      rw [← hs]; exact (sizeAlign_ptr_ulong hX hu _ _ _).symm
    obtain ⟨hr', hi', hl, hacc, hal⟩ := store_tail (leBytes_rel _ _ _) hr hi hst
    simp only [List.length_map, Mem.leBytes_length] at hl hacc
    have hin := not_inDevice hi hl (int_size_pos hw hs2)
    obtain ⟨u', m5, h5, ha4⟩ := bind_ok ha3
    have := emit_ok h5
    subst this
    obtain ⟨-, rfl⟩ := pure_ok ha4
    have hc := convert_ulong_addr hu hlt
    have hsX : 8 * s = X := by
      simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1, ← hX, Sel.xlen]
    have hm : ((r'.addr : Int) % (2 : Int) ^ (8 * s)).toNat = r'.addr := by
      rw [hsX, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt), Int.toNat_natCast]
    refine ⟨(), _, ?_, trivial, emit_rel hr' _, emit_inv hi' _⟩
    simp only [Raw.volatileStore]
    rw [rbind_of (rsizeAt_eq hs2 hal _)]
    have hs3 : s = ctx.dm.sizeofPointer := by
      simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hs
      exact hs.1.symm
    simp only [hin, Bool.false_eq_true, ↓reduceIte, rbind_of (rpure_eq _ _), accessEvents_one (Nat.le_of_eq hs3)]
    rw [rbind_def, raccess_eq hacc]
    simp only [hc, hm]
    rfl
  | _ => obtain ⟨_, _, h2, -⟩ := bind_ok ha1; cases h2

theorem volatileRead_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X)
    (hw : ∀ k, 0 < ctx.dm.width k) (hu : ctx.dm.width .ulong = X) (t : CType) (p : Pointer) :
    Sim X ctx.platform fs (fun v V => VR X (Sel.ofValue X v) V) (volatileRead ctx t p)
      (Raw.volatileRead ctx t p.addr) := by
  cases t with
  | int k => exact volatileLoad_sim ctx hX hw k p
  | pointer q t => exact volatilePtrLoad_sim ctx hX hw hu q t p
  | _ => exact Sim.stuck

theorem volatileWrite_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X)
    (hw : ∀ k, 0 < ctx.dm.width k) (hu : ctx.dm.width .ulong = X) (t : CType) (p : Pointer)
    {v : Sel.Val} {V : Raw.Val} (hv : VR X v V) :
    Sim X ctx.platform fs (fun _ _ => True)
      (volatileWrite ctx t p (Sel.toValue ctx.dm t v)) (Raw.volatileWrite ctx t p.addr V) := by
  cases t with
  | int k => exact volatileStore_sim ctx hw k p hv
  | pointer q t => exact volatilePtrStore_sim ctx hX hw hu q t p hv
  | _ => exact Sim.stuck

/-! ## Sequences of actions -/

theorem Sim.foldlM {α β γ : Type} {r : α → β → Prop} {f : α → γ → Act α}
    {g : β → γ → Raw.Act β} (hf : ∀ a b c, r a b → Sim X pf fs r (f a c) (g b c)) :
    ∀ (l : List γ) {a : α} {b : β}, r a b → Sim X pf fs r (l.foldlM f a) (l.foldlM g b)
  | [], _, _, h => Sim.pure h
  | c :: l, a, b, h => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact Sim.bind (hf a b c h) fun a' b' h' => Sim.foldlM hf l h'

/-! ## Environments -/

/-- The variables in scope with their addresses. -/
def eraseEnv (env : Env) : Raw.Env := env.map fun e => (e.1, e.2.addr)

def eraseScopes (sc : List Scope) : List Raw.Scope := sc.map fun s => (s.1, eraseEnv s.2)

/-- The scopes' environments have addresses below `2^X`. -/
def ScopesOK (X : Nat) (sc : List Scope) : Prop := ∀ s ∈ sc, AddrsOK X s.2

theorem lookup_erase (env : Env) (x : Ident) :
    (eraseEnv env).lookup x = (env.lookup x).map (·.addr) := by
  induction env with
  | nil => rfl
  | cons e env ih =>
    obtain ⟨y, q⟩ := e
    simp only [eraseEnv, List.map_cons, List.lookup_cons] at ih ⊢
    split <;> simp_all

/-! ## Allocation -/

theorem allocObject_sim (s a : Nat) {init : List MemByte} (hv : ∀ b ∈ init, Vague b) :
    Sim X pf fs (fun r R => R = r ∧ r.2 < 2 ^ X) (allocObject s a init) (Raw.allocObject s a) := by
  intro m M r m' hr hi h
  unfold allocObject at h
  obtain ⟨m1, m2, h1, hc⟩ := bind_ok h
  clear h
  obtain ⟨e1, e2⟩ := get_ok h1
  subst m1 m2
  revert hc
  cases hal : m.alloc .object s a false init with
  | none => intro hc; exact (throw_ok hc).elim
  | some r0 =>
    obtain ⟨m3, id⟩ := r0
    intro hc
    obtain ⟨u, m4, h3, h4⟩ := bind_ok hc
    clear hc
    have := set_ok h3
    subst this
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨M', hM, hr'⟩ := alloc_rel hr hv hal
    have hi' := alloc_inv hi hal
    refine ⟨_, M', ?_, ⟨rfl, ?_⟩, hr', hi'⟩
    · unfold Raw.allocObject
      rw [rbind_of (rget_eq M)]
      simp only [hM]
      rfl
    · exact Nat.lt_of_lt_of_le (SelStart.alloc_addr hi.bounded hal)
        (by rw [(safecc.C.Mem.alloc_extends hal).limit]; exact hi.limit)

theorem allocObjects_sim (ctx : Ctx Sel.Graph) (decls : List (Ident × CType)) {env : Env}
    (he : AddrsOK X env) :
    Sim X pf fs (fun r R => R.1 = eraseEnv r.1 ∧ R.2 = r.2 ∧ AddrsOK X r.1)
      (allocObjects ctx env decls) (Raw.allocObjects ctx (eraseEnv env) decls) := by
  unfold allocObjects Raw.allocObjects
  refine Sim.foldlM ?_ decls ⟨rfl, rfl, he⟩
  intro a b c hab
  obtain ⟨e, ids⟩ := a
  obtain ⟨E, IDS⟩ := b
  obtain ⟨x, t⟩ := c
  obtain ⟨h1, h2, h3⟩ := hab
  simp only at h1 h2 h3
  subst h1 h2
  refine Sim.bind (sizeAlignOf_sim ctx t) fun sa SA hsa => ?_
  subst hsa
  refine Sim.bind (allocObject_sim sa.1 sa.2 (freshBytes_vague t sa.1)) fun r R hr => ?_
  obtain ⟨rfl, hlt⟩ := hr
  refine Sim.pure ⟨rfl, rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact hlt
  · exact h3 q hq

/-! ## Deallocation -/

theorem killAll_sim (ids : List AllocId) :
    Sim X pf fs (fun _ _ => True) (killAll ids) (Raw.killAll ids) := by
  intro m M u m' hr hi h
  have := modify_ok h
  subst this
  obtain ⟨hr', hi'⟩ := killAll_rel ids hr hi
  exact ⟨(), _, rfl, trivial, hr', hi'⟩

theorem popFrame_sim {B : Type} (ctx : Ctx B) (fd : safecc.C.Fun B) :
    Sim X pf fs (fun _ _ => True) (popFrame ctx fd) (Raw.popFrame ctx fd) := by
  intro m M u m' hr hi h
  have := modify_ok h
  subst this
  exact ⟨(), _, rfl, trivial,
    ⟨hr.slots, hr.limit, hr.events, hr.place, by simp [hr.frames], hr.bytes, hr.funs, hr.floor⟩,
    ⟨hi.wf, hi.sep, hi.bounded, hi.limit, hi.devices, hi.funs⟩⟩

theorem closeScopes_sim : ∀ (k : Nat) {env : Env} {sc : List Scope}, AddrsOK X env →
    ScopesOK X sc →
    Sim X pf fs (fun r R => R.1 = eraseEnv r.1 ∧ R.2 = eraseScopes r.2 ∧ AddrsOK X r.1 ∧
        ScopesOK X r.2)
      (Cfg.closeScopes k env sc) (Raw.closeScopes k (eraseEnv env) (eraseScopes sc))
  | 0, _, _, he, hs => Sim.pure ⟨rfl, rfl, he, hs⟩
  | _ + 1, _, [], _, _ => Sim.stuck
  | k + 1, _, (ids, env') :: sc, _, hs => by
    simp only [Cfg.closeScopes, Raw.closeScopes, eraseScopes, List.map_cons]
    refine Sim.bind (killAll_sim ids) fun _ _ _ => ?_
    exact closeScopes_sim k (hs _ List.mem_cons_self) (fun s h => hs s (List.mem_cons_of_mem _ h))

/-! ## Names -/

theorem lookupVar_sim (ctx : Ctx Sel.Graph) {env : Env} (he : AddrsOK X env)
    (hg : AddrsOK X ctx.globals) (x : Ident) :
    Sim X pf fs (fun p a => a = p.addr ∧ p.addr < 2 ^ X) (lookupVar ctx env x)
      (Raw.lookupVar ctx (eraseEnv env) x) := by
  intro m M p m' hr hi h
  obtain ⟨hlt, rfl⟩ := SelSim.lookupVar_addr he hg h
  refine ⟨p.addr, M, ?_, ⟨rfl, hlt⟩, hr, hi⟩
  unfold lookupVar at h
  unfold Raw.lookupVar
  rw [lookup_erase]
  cases hq : (env.lookup x <|> ctx.globals.lookup x) with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    cases h
    cases h1 : env.lookup x with
    | some q' =>
      rw [h1] at hq
      cases hq
      rfl
    | none =>
      rw [h1] at hq
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.map_none] at hq ⊢
      simp only [hq, Option.map_some]
      rfl

theorem funcVal_sim (ctx : Ctx Sel.Graph) (hp : AddrsOK X ctx.funPtrs) (f : Ident) :
    Sim X pf fs (fun v a => VR X (Sel.ofValue X v) (.int a)) (funcVal ctx f)
      (Raw.funcVal ctx f) := by
  intro m M v m' hr hi h
  obtain ⟨q, rfl, hlt, rfl⟩ := SelSim.funcVal_addr hp h
  refine ⟨q.addr, M, ?_, .ptr q hlt, hr, hi⟩
  unfold funcVal at h
  unfold Raw.funcVal
  cases hq : ctx.funPtrs.lookup f with
  | none => rw [hq] at h; cases h
  | some q' =>
    rw [hq] at h
    cases h
    rfl

/-! ## Exposure and indeterminate objects -/

theorem exposeAddr_sim (p : Pointer) :
    Sim X pf fs (fun n (_ : Unit) => n = p.addr) (exposeAddr p) (Pure.pure ()) := by
  intro m M n m' hr hi h
  unfold exposeAddr at h
  obtain ⟨m1, m2, h1, hc⟩ := bind_ok h
  clear h
  obtain ⟨e1, e2⟩ := get_ok h1
  subst m1 m2
  obtain ⟨u, m3, h3, h4⟩ := bind_ok hc
  clear hc
  have := set_ok h3
  subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h4
  have hs : Same m (m.ptrToInt p).1 := by
    unfold Mem.ptrToInt
    split
    · exact same_expose m _
    · exact ⟨rfl, fun j b hb => ⟨b, hb, rfl, rfl, rfl, rfl, rfl⟩⟩
  have he : (m.ptrToInt p).1.events = m.events := Mem.ptrToInt_events m p
  have hl : (m.ptrToInt p).1.limit = m.limit := Mem.ptrToInt_limit m p
  have hpl : (m.ptrToInt p).1.place = m.place := by unfold Mem.ptrToInt; split <;> rfl
  have ha : (m.ptrToInt p).2 = p.addr := by unfold Mem.ptrToInt; split <;> rfl
  have hfr : (m.ptrToInt p).1.frames = m.frames := by unfold Mem.ptrToInt; split <;> rfl
  exact ⟨(), M, rfl, ha, hs.rel hr hl he hpl hfr (by unfold Mem.ptrToInt; split <;> rfl),
    hs.inv hi hl he (by unfold Mem.ptrToInt; split <;> rfl)⟩

theorem uninitVar_sim (ctx : Ctx Sel.Graph) (env : Env) (x : Ident) (t : CType) :
    Sim X pf fs (fun _ _ => True) (uninitVar ctx env x t) (Pure.pure ()) := by
  intro m M u m' hr hi h
  unfold uninitVar at h
  obtain ⟨p, m1, h1, hc⟩ := bind_ok h
  clear h
  have e1 : m1 = m := by
    unfold lookupVar at h1
    cases hq : (env.lookup x <|> ctx.globals.lookup x) with
    | none => rw [hq] at h1; cases h1
    | some q => rw [hq] at h1; cases h1; rfl
  subst m1
  unfold uninitAt at hc
  obtain ⟨⟨s, al⟩, m2, h2, hd⟩ := bind_ok hc
  clear hc
  obtain ⟨-, e2⟩ := sizeAlignOf_ok h2
  subst m2
  obtain ⟨m3, m4, h3, he⟩ := bind_ok hd
  clear hd
  obtain ⟨e3, e4⟩ := get_ok h3
  subst m3 m4
  obtain ⟨m5, m6, h5, hf⟩ := bind_ok he
  clear he
  obtain ⟨hst, e6⟩ := liftUB_ok h5
  subst m6
  have := set_ok hf
  subst this
  exact ⟨(), M, rfl, trivial, storeBytes_uninit hr hi (staleBytes_vague t s) hst, storeBytes_inv hi hst⟩

/-! ## Functions -/

theorem lookup_mem_id {B : Type} {id : AllocId} {g : B} :
    ∀ {l : List (AllocId × B)}, l.lookup id = some g → (id, g) ∈ l
  | [], h => by simp [List.lookup] at h
  | (i, f) :: l, h => by
    simp only [List.lookup_cons] at h
    by_cases e : id = i
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have h1 : (id == i) = false := by simp [e]
      simp only [h1] at h
      exact List.mem_cons_of_mem _ (lookup_mem_id h)

theorem find_lookup {B : Type} {q : AllocId × B → Bool} {id : AllocId} {f : B} :
    ∀ {l : List (AllocId × B)}, (∀ e ∈ l, q e = true ↔ e.1 = id) → l.lookup id = some f →
      l.find? q = some (id, f)
  | [], _, h => by simp [List.lookup] at h
  | (i, g) :: l, hq, h => by
    simp only [List.lookup_cons] at h
    by_cases e : id = i
    · subst e
      have : q (id, g) = true := (hq _ List.mem_cons_self).2 rfl
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [List.find?, this]
    · have h1 : (id == i) = false := by simp [e]
      have h2 : q (i, g) = false := by
        cases hq' : q (i, g)
        · rfl
        · exact absurd ((hq _ List.mem_cons_self).1 hq').symm e
      simp only [h1] at h
      rw [List.find?_cons, h2]
      exact find_lookup (fun e he => hq e (List.mem_cons_of_mem _ he)) h

/-- The function at an address: the allocation of a function is the only
one at its address (`FunsOK`). -/
theorem lookupFun_sim (ctx : Ctx Sel.Graph) (p : Pointer) :
    Sim X pf (ctx.funcs.map (·.1)) Eq (lookupFun ctx p) (Raw.lookupFun ctx p.addr) := by
  intro m M f m' hr hi h
  unfold lookupFun at h
  cases hp : p.prov with
  | empty => rw [hp] at h; exact (throw_ok h).elim
  | alloc id =>
    rw [hp] at h
    obtain ⟨m1, m2, h1, hc⟩ := bind_ok h
    clear h
    obtain ⟨e1, e2⟩ := get_ok h1
    subst m1 m2
    revert hc
    cases hl : ctx.funcs.lookup id with
    | none => intro hc; exact (throw_ok hc).elim
    | some g =>
      cases ha : m.allocs[id]? with
      | none => intro hc; exact (throw_ok hc).elim
      | some a =>
        intro hc
        simp only at hc
        split at hc
        · rename_i hb
          obtain ⟨u, m1, hpf, hc⟩ := bind_ok hc
          obtain ⟨e5, e6⟩ := pure_ok hc
          subst m'
          obtain ⟨hfit, rfl⟩ := Kit.pushFrame_ok hpf
          have hb' : a.base = p.addr := by simpa using hb
          subst e5
          refine ⟨f, Raw.framed ctx f M, ?_, rfl,
            ⟨hr.slots, hr.limit, hr.events, hr.place, by simp [Raw.framed, hr.frames], hr.bytes,
              hr.funs, hr.floor⟩,
            ⟨hi.wf, hi.sep, hi.bounded, hi.limit, hi.devices, hi.funs⟩⟩
          have hf := find_lookup (q := fun (x : AllocId × Sel.FunDef) =>
            (M.slots[x.1]?.map (·.base)) == some p.addr) (f := f) (fun e he => by
              have hmem : e.1 ∈ ctx.funcs.map (·.1) := List.mem_map_of_mem he
              rw [hr.slots]
              simp only [Mem.slots, List.getElem?_map, Option.map_map, beq_iff_eq]
              constructor
              · intro hq
                cases hb2 : m.allocs[e.1]? with
                | none => rw [hb2] at hq; cases hq
                | some b =>
                  rw [hb2] at hq
                  simp only [Option.map_some, Function.comp_def, Allocation.slot,
                    Option.some.injEq] at hq
                  exact hi.funs.2 _ hmem id (List.mem_map_of_mem (lookup_mem_id hl))
                    b a hb2 ha (by rw [hq, hb'])
              · intro e1
                rw [e1, ha]
                simp [Allocation.slot, hb']) hl
          exact Raw.lookupFun_of hf (by
            unfold Raw.FrameFits
            rw [hr.frames]
            exact hfit)
        · exact (throw_ok hc).elim

/-! ## Operations -/

theorem Sim.stuck_bind {α β γ : Type} {r : β → γ → Prop} {msg : String} {f : α → Act β}
    {y : Raw.Act γ} : Sim X pf fs r ((safecc.C.Interp.stuck msg : Act α) >>= f) y := by
  intro m M c m' _ _ hx
  exact (stuck_bind_ok hx).elim

/-- A word is represented by a raw word with the same bits. -/
theorem VR.word {v : Sel.Val} {V : Raw.Val} (h : VR X v V) (hw : v.isWord = true) :
    V.isWord = true ∧ V.bits X = v.bits X := by
  cases h with
  | ptr p hlt => exact ⟨rfl, Nat.mod_eq_of_lt hlt⟩
  | int | byte => exact ⟨rfl, rfl⟩
  | _ => cases hw

/-- The values an operation writes, if any. -/
def OR (X : Nat) : Option Sel.Val → Option Raw.Val → Prop
  | none, none => True
  | some v, some V => VR X v V
  | _, _ => False

theorem aluVal_rel {v : Sel.Val} {V : Raw.Val} (h : VR X v V) (hw : v.isWord = true)
    (o : Sel.AluOp) (b : Nat) :
    VR X (Sel.aluVal X o v b) (.int (o.eval X (V.bits X) b)) := by
  rw [(h.word hw).2]
  cases h with
  | ptr p hlt =>
    cases o with
    | add =>
      exact .ptr _ (Nat.mod_lt _ (Nat.two_pow_pos X))
    | _ => exact .int _
  | _ => cases o <;> exact .int _

theorem cpure_bind_eq {α β : Type} (a : α) (f : α → Act β) :
    ((Pure.pure a : Act α) >>= f) = f a := rfl

theorem asPtr_ptr (q : Pointer) : Sel.asPtr (.ptr q) = Pure.pure q := rfl

theorem pure_bind_eq {α β : Type} (a : α) (f : α → Raw.Act β) :
    ((Pure.pure a : Raw.Act α) >>= f) = f a := rfl

theorem eval_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X) (hw : ∀ k, 0 < ctx.dm.width k)
    (hu : ctx.dm.width .ulong = X)
    (hg : AddrsOK X ctx.globals) (hp : AddrsOK X ctx.funPtrs) {env : Env} (he : AddrsOK X env)
    {r : Sel.Regs} {R : Raw.Regs} (hR : ∀ t, VR X (r t) (R t)) (o : Sel.Op) :
    Sim X ctx.platform fs (OR X) (Sel.Op.eval ctx env r o)
      (Raw.Op.eval ctx (eraseEnv env) R o) := by
  have hX' : Raw.xlen ctx = X := hX
  cases o with
  | li d n =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX, hX']
    exact Sim.pure (VR.int _)
  | mv d a => exact Sim.pure (hR a)
  | alu o d a b =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX, hX']
    split
    · rename_i hw
      simp only [Bool.and_eq_true] at hw
      simp only [((hR a).word hw.1).1, ((hR b).word hw.2).1, Bool.and_self, ↓reduceIte]
      rw [← ((hR b).word hw.2).2]
      exact Sim.pure (aluVal_rel (hR a) hw.1 o _)
    · exact Sim.stuck
  | alui o d a imm =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX, hX']
    split
    · rename_i hw
      simp only [((hR a).word hw).1, ↓reduceIte]
      exact Sim.pure (aluVal_rel (hR a) hw o _)
    · exact Sim.stuck
  | ext d a sg w =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX, hX']
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | byte n i =>
      dsimp only
      split
      · exact Sim.pure (VR.byte _ _)
      · exact Sim.pure (VR.int _)
    | indet n N =>
      dsimp only
      split
      · exact Sim.pure (VR.indet _ _)
      · exact Sim.stuck
    | int n => exact Sim.pure (VR.int _)
    | ptr q hlt =>
      simp only [Sel.Val.isWord, Raw.Val.isWord, ↓reduceIte,
        ((VR.ptr q hlt : VR X _ _).word rfl).2]
      exact Sim.pure (VR.int _)
    | agg _ => exact Sim.stuck
    | undef => exact Sim.stuck
  | la d x =>
    exact Sim.bind (lookupVar_sim ctx he hg x) fun q a h => by
      obtain ⟨rfl, hlt⟩ := h
      exact Sim.pure (VR.ptr q hlt)
  | lfun d f =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX]
    exact Sim.bind (funcVal_sim ctx hp f) fun v a h => Sim.pure h
  | toInt d a bt =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX]
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | byte n i => cases bt <;> first | exact Sim.pure (VR.int _) | exact Sim.pure (VR.byte _ _)
    | indet n N => cases bt <;> first | exact Sim.pure (VR.indet _ _) | exact Sim.stuck
    | int n => exact Sim.pure (VR.int _)
    | ptr q hlt =>
      simp only
      rw [← pure_bind_eq () (fun _ => Pure.pure (some (Raw.Val.int q.addr)))]
      exact Sim.bind (exposeAddr_sim q) fun n _ e => by
        subst e
        rw [Nat.mod_eq_of_lt hlt]
        exact Sim.pure (VR.int _)
    | agg _ => exact Sim.stuck
    | undef => exact Sim.stuck
  | toPtr d a =>
    simp only [Sel.Op.eval, Raw.Op.eval, hX, hX']
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | indet => exact Sim.stuck
    | int n | byte n =>
      intro m M w m' hr hi hx
      obtain ⟨m1, m2, h1, h2⟩ := bind_ok hx
      obtain ⟨e1, e2⟩ := get_ok h1
      subst m1 m2
      obtain ⟨e3, e4⟩ := pure_ok h2
      subst w m'
      refine ⟨_, M, rfl, ?_, hr, hi⟩
      have : (m.intToPtr (n % 2 ^ X)).addr = n % 2 ^ X := by
        unfold Mem.intToPtr; split <;> simp_all [Pointer.null]
      have h := VR.ptr (X := X) (m.intToPtr (n % 2 ^ X))
        (by rw [this]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
      rw [this] at h
      exact h
    | ptr q hlt =>
      simp only
      rw [Nat.mod_eq_of_lt hlt]
      exact Sim.pure (VR.ptr q hlt)
    | agg _ => exact Sim.stuck
    | undef => exact Sim.stuck
  | load d t a off =>
    simp only [Sel.Op.eval, Raw.Op.eval]
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | ptr q hlt =>
      have ea : ofInt (Raw.xlen ctx) ((Raw.Val.int q.addr).bits (Raw.xlen ctx) + off) =
          (Sel.offset ctx q off).addr := by
        simp only [Raw.Val.bits, hX', Nat.mod_eq_of_lt hlt, Sel.offset, hX]
      rw [ea]
      rw [asPtr_ptr, cpure_bind_eq]
      exact Sim.bind (loadVal_sim ctx hX t _) fun v V h => by
        rw [hX]
        exact Sim.pure h
    | _ => exact Sim.stuck_bind
  | store t a off b =>
    simp only [Sel.Op.eval, Raw.Op.eval]
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | ptr q hlt =>
      have ea : ofInt (Raw.xlen ctx) ((Raw.Val.int q.addr).bits (Raw.xlen ctx) + off) =
          (Sel.offset ctx q off).addr := by
        simp only [Raw.Val.bits, hX', Nat.mod_eq_of_lt hlt, Sel.offset, hX]
      rw [ea]
      rw [asPtr_ptr, cpure_bind_eq]
      exact Sim.bind (storeVal_sim ctx t _ (hR b)) fun _ _ _ => Sim.pure trivial
    | _ => exact Sim.stuck_bind
  | vload d k a =>
    simp only [Sel.Op.eval, Raw.Op.eval]
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | ptr q hlt =>
      have ea : (Raw.Val.int q.addr).bits (Raw.xlen ctx) = q.addr := by
        simp only [Raw.Val.bits, hX', Nat.mod_eq_of_lt hlt]
      rw [ea]
      rw [asPtr_ptr, cpure_bind_eq]
      exact Sim.bind (volatileRead_sim ctx hX hw hu k q) fun v V h => by
        rw [hX]
        exact Sim.pure h
    | _ => exact Sim.stuck_bind
  | vstore k a b =>
    simp only [Sel.Op.eval, Raw.Op.eval]
    have h := hR a
    revert h
    generalize r a = va
    generalize R a = Va
    intro h
    cases h with
    | ptr q hlt =>
      have ea : (Raw.Val.int q.addr).bits (Raw.xlen ctx) = q.addr := by
        simp only [Raw.Val.bits, hX', Nat.mod_eq_of_lt hlt]
      rw [ea]
      rw [asPtr_ptr, cpure_bind_eq]
      exact Sim.bind (volatileWrite_sim ctx hX hw hu k q (hR b)) fun _ _ _ => Sim.pure trivial
    | _ => exact Sim.stuck_bind
  | call => exact Sim.stuck

/-! ## Calls and returns -/

theorem Sim.forIn {α β : Type} {q : α → β → Prop} {f : α → PUnit → Act (ForInStep PUnit)}
    {g : β → PUnit → Raw.Act (ForInStep PUnit)}
    (hf : ∀ a b, q a b → Sim X pf fs Eq (f a ()) (g b ())) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), q l1[i] l2[i]) →
      Sim X pf fs (fun _ _ => True) (forIn l1 () f) (forIn l2 () g)
  | [], [], _, _ => Sim.pure trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, hl, hq => by
    rw [List.forIn_cons, List.forIn_cons]
    refine Sim.bind (hf a b (hq 0 (by simp) (by simp))) fun x y e => ?_
    subst e
    cases x with
    | done u => exact Sim.pure trivial
    | yield u =>
      exact Sim.forIn hf l1 l2 (by simpa using hl) fun i h1 h2 =>
        hq (i + 1) (by simpa using h1) (by simpa using h2)

theorem argValues_getElem (dm : DataModel) (ps : List (Ident × CType)) (vs : List Sel.Val)
    (i : Nat) (h : i < (Sel.argValues dm ps vs).length) (hp : i < ps.length) :
    (Sel.argValues dm ps vs)[i] = Sel.toValue dm ps[i].2 (vs[i]'(by
      simpa [Sel.argValues] using h)) := by
  simp only [Sel.argValues, List.getElem_mapIdx, List.getElem?_eq_getElem hp, Option.map_some,
    Option.getD_some]

theorem bindParams_sim (ctx : Ctx Sel.Graph) (fty fdty : CType) (ps : List (Ident × CType))
    {vs : List Sel.Val} {VS : List Raw.Val} (hl : vs.length = VS.length)
    (hv : ∀ i (h1 : i < vs.length) (h2 : i < VS.length), VR X vs[i] VS[i]) :
    Sim X pf fs (fun r R => R.1 = eraseEnv r.1 ∧ R.2 = r.2 ∧ AddrsOK X r.1)
      (bindParams ctx fty fdty ps (Sel.argValues ctx.dm ps vs)) (Raw.bindParams ctx ps VS) := by
  intro m M r m' hr hi h
  unfold bindParams at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h
    exact (throw_ok h1).elim
  rename_i hc
  have hlen : ps.length = (Sel.argValues ctx.dm ps vs).length := by
    simp only [ne_eq, bne_iff_ne, not_or, Decidable.not_not] at hc
    exact (beq_iff_eq.1 (by simpa using hc.2))
  revert m M r m'
  change Sim X pf fs _ (do
      let (env, ids) ← allocObjects ctx [] ps
      for ((x, t), v) in ps.zip (Sel.argValues ctx.dm ps vs) do
        match env.lookup x with
        | some p => storeVal ctx t p v
        | none => stuck "parameter"
      return (env, ids)) _
  unfold Raw.bindParams
  refine Sim.bind (allocObjects_sim ctx ps (env := []) (by simp [AddrsOK])) fun r R hr => ?_
  obtain ⟨env, ids⟩ := r
  obtain ⟨E, IDS⟩ := R
  obtain ⟨h1, h2, h3⟩ := hr
  simp only at h1 h2 h3
  subst h1 h2
  refine Sim.bind (Sim.forIn (q := fun a b => a.1 = b.1 ∧ ∃ v, a.2 = Sel.toValue ctx.dm a.1.2 v ∧
      VR X v b.2) ?_ _ _ ?_ ?_) fun _ _ _ => Sim.pure ⟨rfl, rfl, h3⟩
  · intro a b hab
    obtain ⟨⟨x, t⟩, w⟩ := a
    obtain ⟨⟨y, t'⟩, W⟩ := b
    obtain ⟨e1, v, ew, hvW⟩ := hab
    simp only [Prod.mk.injEq] at e1 ew
    obtain ⟨rfl, rfl⟩ := e1
    subst ew
    simp only [lookup_erase]
    cases env.lookup x with
    | none => exact Sim.stuck_bind
    | some p =>
      simp only [Option.map_some]
      exact Sim.bind (storeVal_sim ctx t p hvW) fun _ _ _ => Sim.pure rfl
  · simp only [List.length_zip, ← hlen]
    have : (Sel.argValues ctx.dm ps vs).length = vs.length := by simp [Sel.argValues]
    omega
  · intro i h1 h2
    have hp : i < ps.length := by simp at h1; omega
    refine ⟨by simp, vs[i]'(by simp [Sel.argValues] at h1; omega), ?_,
      by simpa using hv i _ (by simp at h2; omega)⟩
    simp only [List.getElem_zip]
    rw [argValues_getElem ctx.dm ps vs i (by simp at h1; omega) hp]

/-- Returning a value that carries a byte (§6.8.6.4p3). -/
theorem leaveFun_byte (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X) (fd : Sel.FunDef) {n N : Nat}
    {tg : safecc.C.ByteTag} (hv : VR X (.byte n tg) (.int N)) :
    Sim X pf fs (fun v V => VR X (Sel.ofValue X v) V)
      (do retCheck fd.ret (Sel.toValue ctx.dm fd.ret (.byte n tg))
          Pure.pure (Sel.toValue ctx.dm fd.ret (.byte n tg)))
      (match fd.ret with
        | .int k => Pure.pure (.int (ofInt (Raw.xlen ctx) (ctx.dm.convert k N)))
        | _ => Pure.pure (.int (ofInt (Raw.xlen ctx) N))) := by
  have hX' : Raw.xlen ctx = X := hX
  cases hrt : fd.ret with
  | int k =>
    simp only [Sel.toValue]
    by_cases hc : k.isChar = true
    · simp only [hc, ↓reduceIte, retCheck, and_self, cpure_bind_eq, Sel.ofValue, hX']
      refine Sim.pure ?_
      cases hv with
      | byte => exact .byte _ _
      | indet => exact .indet _ _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, retCheck]
      intro m M v m' _ _ hx
      obtain ⟨_, _, h1, _⟩ := bind_ok hx
      exact (throw_ok h1).elim
  | pointer | composite =>
    simp only [Sel.toValue, retCheck]
    exact Sim.stuck_bind
  | float kf =>
    simp only [Sel.toValue, retCheck]
    intro m M v m' _ _ hx
    obtain ⟨_, _, h1, _⟩ := bind_ok hx
    exact (throw_ok h1).elim
  | _ =>
    simp only [Sel.toValue, retCheck, cpure_bind_eq, Sel.ofValue, hX']
    refine Sim.pure ?_
    cases hv with
    | byte => exact .byte _ _
    | indet => exact .indet _ _

theorem leaveFun_sim (ctx : Ctx Sel.Graph) (hX : Sel.xlen ctx = X) (fd : Sel.FunDef)
    (ids : List AllocId) {r : Sel.Regs} {R : Raw.Regs} (hR : ∀ t, VR X (r t) (R t))
    (t : Option Nat) :
    Sim X pf fs (fun v V => VR X (Sel.ofValue X v) V)
      (leaveFun ctx fd ids (.ret (t.map fun t => Sel.toValue ctx.dm fd.ret (r t))))
      (Raw.leaveFun ctx fd ids (t.map R)) := by
  have hX' : Raw.xlen ctx = X := hX
  unfold leaveFun Raw.leaveFun
  refine Sim.bind (popFrame_sim ctx fd) fun _ _ _ => ?_
  refine Sim.bind (killAll_sim ids) fun _ _ _ => ?_
  cases t with
  | none =>
    simp only [Option.map_none]
    split
    · exact Sim.pure .undef
    · split
      · exact Sim.pure (VR.int 0)
      · exact Sim.pure .undef
  | some tt =>
    simp only [Option.map_some]
    have h := hR tt
    revert h
    generalize r tt = va
    generalize R tt = Va
    intro h
    cases h with
    | int n =>
      cases hrt : fd.ret with
      | int k =>
        simp only [Sel.toValue, retCheck]
        intro m M v m' hr hi hx
        obtain ⟨u, m1, h1, h2⟩ := bind_ok hx
        clear hx
        obtain ⟨e1, e2⟩ := pure_ok h1
        subst m1
        obtain ⟨e3, e4⟩ := pure_ok h2
        subst v m'
        refine ⟨_, M, rfl, ?_, hr, hi⟩
        simp only [Sel.ofValue, hX']
        exact .int _
      | pointer q t' =>
        simp only [Sel.toValue, retCheck]
        exact Sim.stuck_bind
      | composite kd tag =>
        simp only [Sel.toValue, retCheck]
        exact Sim.stuck_bind
      | float kf =>
        simp only [Sel.toValue, retCheck]
        intro m M v m' _ _ hx
        obtain ⟨_, _, h1, _⟩ := bind_ok hx
        exact (throw_ok h1).elim
      | _ =>
        simp only [Sel.toValue, retCheck, cpure_bind_eq]
        simp only [Sel.ofValue, hX']
        exact Sim.pure (VR.int _)
    | ptr q hlt =>
      cases hrt : fd.ret with
      | int k =>
        simp only [Sel.toValue, retCheck]
        exact Sim.stuck_bind
      | composite kd tag =>
        simp only [Sel.toValue, retCheck]
        exact Sim.stuck_bind
      | float kf =>
        cases kf <;> simp only [Sel.toValue, retCheck] <;> exact Sim.stuck_bind
      | _ =>
        simp only [Sel.toValue, retCheck, cpure_bind_eq]
        simp only [Sel.ofValue, hX', SelSim.ofInt_natCast_lt hlt]
        exact Sim.pure (VR.ptr q hlt)
    | agg hb =>
      cases hrt : fd.ret with
      | int k =>
        simp only [Sel.toValue, retCheck]
        exact Sim.stuck_bind
      | pointer q t' =>
        simp only [Sel.toValue, retCheck]
        exact Sim.stuck_bind
      | float kf =>
        simp only [Sel.toValue, retCheck]
        intro m M v m' _ _ hx
        obtain ⟨_, _, h1, _⟩ := bind_ok hx
        exact (throw_ok h1).elim
      | _ =>
        simp only [Sel.toValue, retCheck, cpure_bind_eq, Raw.scalarRet, Bool.false_eq_true,
          ↓reduceIte]
        exact Sim.pure (VR.agg hb)
    | byte n i => exact leaveFun_byte ctx hX fd (.byte n i)
    | indet n N => exact leaveFun_byte ctx hX fd (.indet n N)
    | undef =>
      simp only [Sel.toValue, retCheck]
      intro m M v m' _ _ hx
      obtain ⟨_, _, h1, _⟩ := bind_ok hx
      exact (throw_ok h1).elim

end safecc.Compiler.Erase
