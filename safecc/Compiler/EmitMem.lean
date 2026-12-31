-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitOp

/-!
# Pass 10, emit: memory

What the machine's loads and stores do against the source's (`Raw.loadVal`,
`Raw.storeVal`, `Raw.volatileLoad`, `Raw.volatileStore`):

* a load's extension gives the value the source reads: the bytes'
  value converted to the type (§6.3.1.3), or as they are for `_Bool` and
  pointers;
* a store writes the bytes the source writes: the value converted to the
  type, modulo `2 ^ (8 * size)` (§6.2.6.1p4);
* an access the source may make lies below `top`, so below the return
  addresses and below every device, and reaches the same bytes in both;
* the events a device sees are the same.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot IntKind DataModel CType)
open Rv (Instr Reg State Config trunc asSigned LdOp StOp)
open Sel (ofInt)
open SelSim (ofInt_ofNat ofInt_lt two_pow_dvd)

/-! ## Values of loads and stores -/

theorem extend_ss {X w n : Nat} (hw : 0 < w) (hn : n < 2 ^ w) :
    trunc X (asSigned w n) = ofInt X (Int.bmod n (2 ^ w)) := by
  rw [asSigned_eq_sgn hw hn]; rfl

theorem extend_us {X w n : Nat} (hX : X ≤ w) (hn : n < 2 ^ w) :
    trunc X (asSigned w n) = ofInt X ((n : Int) % (2 : Int) ^ w) := by
  have hn' : (n : Int) < (2 : Int) ^ w := by exact_mod_cast hn
  rw [Int.emod_eq_of_lt (by omega) hn']
  unfold asSigned
  split
  · rfl
  · show (((n : Int) - (2 ^ w : Nat)) % (2 : Int) ^ X).toNat = ((n : Int) % (2 : Int) ^ X).toNat
    rw [Int.sub_emod, show (((2 ^ w : Nat) : Int)) = (2 : Int) ^ w by simp,
      Int.emod_eq_zero_of_dvd (two_pow_dvd hX), Int.sub_zero, Int.emod_emod]

/-- The width of a kind other than `_Bool` is its size in bits. -/
theorem width_eq {dm : DataModel} {k : IntKind} (hk : k ≠ .bool) : dm.width k = 8 * dm.sizeOf k := by
  cases k <;> first | exact absurd rfl hk | rfl

/-- What a load of an integer kind other than `_Bool` puts in a register,
given what the check of its kind and load says. -/
theorem extend_int {X : Nat} {dm : DataModel} {k : IntKind} {o : LdOp} (hk : k ≠ .bool)
    (hs : dm.sizeOf k = o.bytes) (hpos : 0 < o.bytes)
    (hc : (o.signed = true ∧ (dm.isSigned k = true ∨ X ≤ 8 * o.bytes)) ∨
      (o.signed = false ∧ dm.isSigned k = false ∧ 8 * o.bytes ≤ X))
    {n : Nat} (hn : n < 2 ^ (8 * o.bytes)) :
    o.extend X n = ofInt X (if k = .bool then n else dm.convert k n) := by
  simp only [hk, ↓reduceIte, DataModel.convert]
  rw [width_eq hk, hs]
  unfold LdOp.extend
  rcases hc with ⟨ho, hc⟩ | ⟨ho, hsk, hX⟩
  · simp only [ho, ↓reduceIte]
    rcases hc with hsk | hX
    · simp only [hsk, ↓reduceIte]; exact extend_ss (by omega) hn
    · split
      · exact extend_ss (by omega) hn
      · exact extend_us hX hn
  · simp only [ho, hsk, Bool.false_eq_true, ↓reduceIte]
    have hn' : (n : Int) < (2 : Int) ^ (8 * o.bytes) := by exact_mod_cast hn
    rw [Int.emod_eq_of_lt (by omega) hn']
    exact (ofInt_ofNat (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hX))).symm

/-- A load of an integer: its width is the kind's size, and it puts in the
register the value the source reads. -/
theorem ld_int {t : safecc.Target} (ht : t ∈ safecc.Target.all) {k : IntKind} {o : LdOp}
    (h : Emit.ldOp t.xlen t.dataModel (.int k) = some o) :
    o.bytes = t.dataModel.sizeOf k ∧ ∀ n, n < 2 ^ (8 * o.bytes) →
      o.extend t.xlen n = ofInt t.xlen (if k = .bool then n else t.dataModel.convert k n) := by
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> cases k <;> simp [Emit.ldOp, safecc.Target.rv64, safecc.Target.rv32, DataModel.lp64,
      DataModel.ilp32, DataModel.sizeOf, DataModel.isSigned] at h <;> subst h <;>
    refine ⟨rfl, fun n hn => ?_⟩ <;>
    first
    | exact extend_int (by decide) (by decide) (by decide) (by decide) hn
    | (simp only [↓reduceIte, LdOp.extend]
       exact (ofInt_ofNat (Nat.lt_of_lt_of_le hn (by decide))).symm)

/-- A load of a pointer reads a whole word. -/
theorem ld_ptr {t : safecc.Target} (ht : t ∈ safecc.Target.all) {q : safecc.C.Quals}
    {t' : CType} {o : LdOp} (h : Emit.ldOp t.xlen t.dataModel (.pointer q t') = some o) :
    o.bytes = t.dataModel.sizeofPointer ∧ 8 * o.bytes = t.xlen ∧
      ∀ n, n < 2 ^ (8 * o.bytes) → o.extend t.xlen n = n := by
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> simp [Emit.ldOp, safecc.Target.rv64, safecc.Target.rv32] at h <;>
    subst h <;> refine ⟨rfl, rfl, fun n hn => ?_⟩ <;>
    exact trunc_asSigned hn

/-- A store of an integer writes the kind's size. -/
theorem st_int {X : Nat} {dm : DataModel} {k : IntKind} {o : StOp}
    (h : Emit.stOp X dm (.int k) = some o) : o.bytes = dm.sizeOf k := by
  simp only [Emit.stOp] at h
  split at h <;> first | (cases h; rename_i e; rw [e]; rfl) | cases h

/-- A store of a pointer writes a whole word. -/
theorem st_ptr {t : safecc.Target} (ht : t ∈ safecc.Target.all) {q : safecc.C.Quals}
    {t' : CType} {o : StOp} (h : Emit.stOp t.xlen t.dataModel (.pointer q t') = some o) :
    o.bytes = t.dataModel.sizeofPointer ∧ 8 * o.bytes = t.xlen := by
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> simp [Emit.stOp, safecc.Target.rv64, safecc.Target.rv32] at h <;>
    subst h <;> exact ⟨rfl, rfl⟩

/-- The bytes of a converted value are the value's (§6.2.6.2). -/
theorem convert_mod {dm : DataModel} {k : IntKind} (hk : k ≠ .bool) (n : Int) : dm.convert k n % (2 : Int) ^ (8 * dm.sizeOf k) = n % (2 : Int) ^ (8 * dm.sizeOf k) := by
  unfold DataModel.convert
  simp only [hk, ↓reduceIte]
  rw [width_eq hk]
  split
  · have := @Int.bmod_emod n (2 ^ (8 * dm.sizeOf k))
    push_cast at this
    exact this
  · exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

theorem convert_convert_mod {dm : DataModel} {k : IntKind} (hk : k ≠ .bool) (n : Int) :
    dm.convert k (dm.convert k n) % (2 : Int) ^ (8 * dm.sizeOf k) =
      n % (2 : Int) ^ (8 * dm.sizeOf k) := by
  rw [convert_mod hk, convert_mod hk]

/-- A `_Bool` holds 0 or 1 (§6.3.1.2). -/
theorem convert_bool (dm : DataModel) (n : Int) :
    dm.convert .bool (dm.convert .bool n) = if n = 0 then 0 else 1 := by
  unfold DataModel.convert
  by_cases h : n = 0 <;> simp [h]

theorem sizeOf_pos {dm : DataModel} {X : Nat} (hd : SelSim.DMOK dm X) (k : IntKind) : 0 < dm.sizeOf k := by
  have := hd.widths k
  cases k <;> first | exact Nat.one_pos | (rw [width_eq (by decide)] at this; omega)

/-! ## Addresses -/

section Exec

variable (cfg : Config)

theorem through_simple (X : Nat) (rt rs : Reg) (off : Int) (k : Reg → Int → Instr)
    (hk : ∀ r i, simple (k r i) = true) : ∀ i ∈ Emit.through X rt rs off k, simple i = true := by
  unfold Emit.through
  dsimp only
  split
  · simp [hk]
  split
  · intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · rfl
    · exact hk _ _
  · intro i hi
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with hi | rfl | rfl
    · exact li_simple X _ _ i hi
    · rfl
    · exact hk _ _

/-- `through` is some instructions that neither load nor store and put a
value in the scratch register, and then its instruction, on the address
`rs + off`, held in a register and an offset. -/
theorem through_split {rt rs : Reg} (hrt : rt ≠ 0) (hrs : rs ≠ rt) (off : Int)
    (k : Reg → Int → Instr) (s : State) :
    ∃ pre x r i, Emit.through cfg.xlen rt rs off k = pre ++ [k r i] ∧
      (∀ j ∈ pre, isMem j = false) ∧ pre.foldl (sexec cfg) s = s.set rt x ∧
      trunc cfg.xlen ((s.set rt x).get r + i) = trunc cfg.xlen (s.get rs + off) := by
  unfold Emit.through
  dsimp only
  split
  · exact ⟨[], s.get rt, rs, off, rfl, by simp, (set_get_self s hrt).symm, by rw [set_get_self s hrt]⟩
  split
  · refine ⟨[.lui rt ((off - Int.bmod off 4096) / 4096), .op .add rt rt rs],
      trunc cfg.xlen ((trunc cfg.xlen ((off - Int.bmod off 4096) / 4096 * 4096) : Nat) + s.get rs),
      rt, Int.bmod off 4096, rfl, ?_, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
    · simp only [List.foldl_cons, List.foldl_nil, sexec]
      rw [St.get_set_same hrt, St.get_set_ne hrs, St.set_set_same]
      rfl
    · rw [St.get_set_same hrt, trunc_add_trunc, Int.add_assoc, trunc_add_trunc,
        show (off - Int.bmod off 4096) / 4096 * 4096 + ((s.get rs : Int) + Int.bmod off 4096) =
          s.get rs + ((off - Int.bmod off 4096) / 4096 * 4096 + Int.bmod off 4096) by omega, lo_hi]
  · refine ⟨Emit.li cfg.xlen rt (ofInt cfg.xlen off) ++ [.op .add rt rt rs],
      trunc cfg.xlen ((ofInt cfg.xlen off : Nat) + s.get rs), rt, 0, by simp, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact li_noMem _ _ _ j hj
      · rw [List.mem_singleton.1 hj]; rfl
    · rw [List.foldl_append, li_spec cfg hrt, List.foldl_cons, List.foldl_nil]
      simp only [sexec]
      rw [St.get_set_same hrt, St.get_set_ne hrs, Nat.mod_eq_of_lt (ofInt_lt _ _),
        St.set_set_same]
      rfl
    · rw [St.get_set_same hrt, Int.add_zero, trunc_nat (trunc_lt _ _),
        show ((ofInt cfg.xlen off : Nat) : Int) = (trunc cfg.xlen off : Nat) from rfl,
        trunc_add_trunc, Int.add_comm]

/-- `through` runs its instruction on the address `rs + off`; the scratch
register may change. -/
theorem through_spec {rt rs : Reg} (hrt : rt ≠ 0) (hrs : rs ≠ rt) (off : Int)
    (k : Reg → Int → Instr) (s : State) :
    ∃ x r i, (Emit.through cfg.xlen rt rs off k).foldl (sexec cfg) s =
        sexec cfg (s.set rt x) (k r i) ∧
      trunc cfg.xlen ((s.set rt x).get r + i) = trunc cfg.xlen (s.get rs + off) := by
  obtain ⟨pre, x, r, i, e, -, h1, h2⟩ := through_split cfg hrt hrs off k s
  exact ⟨x, r, i, by rw [e, List.foldl_append, h1]; rfl, h2⟩

/-- `through` reaches memory only through its last instruction, at the
address `rs + off`: the instructions before it neither load nor store. -/
theorem through_clean {rt rs : Reg} (hrt : rt ≠ 0) (hrs : rs ≠ rt) (off : Int)
    (k : Reg → Int → Instr) (s : State)
    (hk : ∀ x r i, trunc cfg.xlen ((s.set rt x).get r + i) = trunc cfg.xlen (s.get rs + off) →
      noFault cfg (s.set rt x) (k r i)) :
    Clean cfg s (Emit.through cfg.xlen rt rs off k) := by
  obtain ⟨pre, x, r, i, e, hn, h1, h2⟩ := through_split cfg hrt hrs off k s
  rw [e]
  refine (clean_append cfg).2 ⟨clean_noMem cfg _ hn, ?_⟩
  rw [h1]
  exact (clean_cons cfg).2 ⟨hk _ _ _ h2, clean_nil cfg _⟩

theorem withOff_simple (X : Nat) (rs : Reg) (off : Int) (k : Reg → Int → Instr)
    (hk : ∀ r i, simple (k r i) = true) : ∀ i ∈ Emit.withOff X rs off k, simple i = true :=
  through_simple X _ rs off k hk

/-- `withOff` runs its instruction on the address `rs + off`, held in a
register and an offset; `t4` may change. -/
theorem withOff_spec {rs : Reg} (hrs : rs ≠ Emit.t4) (off : Int) (k : Reg → Int → Instr)
    (s : State) :
    ∃ x r i, (Emit.withOff cfg.xlen rs off k).foldl (sexec cfg) s =
        sexec cfg (s.set Emit.t4 x) (k r i) ∧
      trunc cfg.xlen ((s.set Emit.t4 x).get r + i) = trunc cfg.xlen (s.get rs + off) :=
  through_spec cfg t4_ne_zero hrs off k s

/-- `withOff` reaches memory only through its last instruction, at the
address `rs + off`: the instructions before it neither load nor store. -/
theorem withOff_clean {rs : Reg} (hrs : rs ≠ Emit.t4) (off : Int) (k : Reg → Int → Instr)
    (s : State)
    (hk : ∀ x r i, trunc cfg.xlen ((s.set Emit.t4 x).get r + i) = trunc cfg.xlen (s.get rs + off) →
      noFault cfg (s.set Emit.t4 x) (k r i)) :
    Clean cfg s (Emit.withOff cfg.xlen rs off k) :=
  through_clean cfg t4_ne_zero hrs off k s hk

end Exec

/-! ## The source's accesses -/

section Raw

open StackProof (rbind_ok rpure_ok)

variable {β : Type} {ctx : Ctx β}

theorem access_inv {a n : Nat} {M M1 : Raw.Mem} {u : Unit} (h : Raw.access a n M = .ok (u, M1)) :
    M.canAccess a n = true ∧ M1 = M := by
  unfold Raw.access at h
  obtain ⟨M2, M3, h1, h2⟩ := rbind_ok h
  cases h1
  revert h2
  cases hc : M.canAccess a n with
  | false => intro h2; cases h2
  | true => intro h2; exact ⟨rfl, (rpure_ok h2).2⟩

theorem sizeAlignOf_inv {t : CType} {p : Nat × Nat} {M M1 : Raw.Mem}
    (h : Raw.sizeAlignOf ctx t M = .ok (p, M1)) :
    safecc.C.sizeAlign ctx.dm ctx.tenv t = some p ∧ M1 = M := by
  unfold Raw.sizeAlignOf at h
  revert h
  cases safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | some q => intro h; obtain ⟨rfl, rfl⟩ := rpure_ok h; exact ⟨rfl, rfl⟩
  | none => intro h; cases h

theorem sizeAt_inv {t : CType} {a : Nat} {p : Nat × Nat} {M M1 : Raw.Mem}
    (h : Raw.sizeAt ctx t a M = .ok (p, M1)) :
    safecc.C.sizeAlign ctx.dm ctx.tenv t = some p ∧ ¬ (p.2 ≠ 0 ∧ a % p.2 ≠ 0) ∧ M1 = M :=
  AggProof.sizeAt_ok h

/-- A load of an integer (§6.3.1.2p2): the bytes there, converted. -/
theorem loadVal_int {k : IntKind} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    (h : Raw.loadVal ctx (.int k) a M = .ok (v, M1)) :
    M.canAccess a (ctx.dm.sizeOf k) = true ∧
      ¬ (ctx.dm.sizeOf k ≠ 0 ∧ a % ctx.dm.sizeOf k ≠ 0) ∧ M1 = M ∧
      v = .int (ofInt (Raw.xlen ctx) (if k = .bool then
        (safecc.C.Mem.leValue (M.read a (ctx.dm.sizeOf k)) : Int)
        else ctx.dm.convert k (safecc.C.Mem.leValue (M.read a (ctx.dm.sizeOf k))))) := by
  unfold Raw.loadVal at h
  obtain ⟨p, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨hp, hal, rfl⟩ := sizeAt_inv h1
  simp only [safecc.C.sizeAlign, Option.some.injEq] at hp
  subst hp
  obtain ⟨u, M3, h3, h4⟩ := rbind_ok h2
  obtain ⟨hc, rfl⟩ := access_inv h3
  obtain ⟨m, M4, h5, h6⟩ := rbind_ok h4
  cases h5
  obtain ⟨rfl, rfl⟩ := rpure_ok h6
  exact ⟨hc, hal, rfl, rfl⟩

/-- A load of a pointer: the address the bytes there hold. -/
theorem loadVal_ptr {q : safecc.C.Quals} {t' : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    (h : Raw.loadVal ctx (.pointer q t') a M = .ok (v, M1)) :
    M.canAccess a ctx.dm.sizeofPointer = true ∧
      ¬ (ctx.dm.sizeofPointer ≠ 0 ∧ a % ctx.dm.sizeofPointer ≠ 0) ∧ M1 = M ∧
      v = .int (safecc.C.Mem.leValue (M.read a ctx.dm.sizeofPointer)) := by
  unfold Raw.loadVal at h
  obtain ⟨p, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨hp, hal, rfl⟩ := sizeAt_inv h1
  simp only [safecc.C.sizeAlign, Option.some.injEq] at hp
  subst hp
  obtain ⟨u, M3, h3, h4⟩ := rbind_ok h2
  obtain ⟨hc, rfl⟩ := access_inv h3
  obtain ⟨m, M4, h5, h6⟩ := rbind_ok h4
  cases h5
  obtain ⟨rfl, rfl⟩ := rpure_ok h6
  exact ⟨hc, hal, rfl, rfl⟩

/-- A store of an integer (§6.5.16.1p2): the bytes of the value converted. -/
theorem storeVal_int {k : IntKind} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem} {u : Unit}
    (h : Raw.storeVal ctx (.int k) a v M = .ok (u, M1)) :
    ∃ n, v = .int n ∧ M.canAccess a (ctx.dm.sizeOf k) = true ∧
      ¬ (ctx.dm.sizeOf k ≠ 0 ∧ a % ctx.dm.sizeOf k ≠ 0) ∧
      M1 = M.write a (safecc.C.Mem.leBytes (ctx.dm.sizeOf k)
        ((ctx.dm.convert k (ctx.dm.convert k n)) % (2 : Int) ^ (8 * ctx.dm.sizeOf k)).toNat) := by
  unfold Raw.storeVal at h
  obtain ⟨p, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨hp, hal, rfl⟩ := sizeAt_inv h1
  simp only [safecc.C.sizeAlign, Option.some.injEq] at hp
  subst hp
  cases v with
  | int n =>
    obtain ⟨bs, M3, h3, h4⟩ := rbind_ok h2
    obtain ⟨rfl, rfl⟩ := rpure_ok h3
    obtain ⟨w, M5, h5, h6⟩ := rbind_ok h4
    obtain ⟨hc, rfl⟩ := access_inv h5
    cases h6
    exact ⟨n, rfl, hc, hal, rfl⟩
  | agg => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
  | undef => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3

/-- A store of a pointer: the bytes of the address. -/
theorem storeVal_ptr {q : safecc.C.Quals} {t' : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    {u : Unit} (h : Raw.storeVal ctx (.pointer q t') a v M = .ok (u, M1)) :
    ∃ n, v = .int n ∧ M.canAccess a ctx.dm.sizeofPointer = true ∧
      ¬ (ctx.dm.sizeofPointer ≠ 0 ∧ a % ctx.dm.sizeofPointer ≠ 0) ∧
      M1 = M.write a (safecc.C.Mem.leBytes ctx.dm.sizeofPointer n) := by
  unfold Raw.storeVal at h
  obtain ⟨p, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨hp, hal, rfl⟩ := sizeAt_inv h1
  simp only [safecc.C.sizeAlign, Option.some.injEq] at hp
  subst hp
  cases v with
  | int n =>
    obtain ⟨bs, M3, h3, h4⟩ := rbind_ok h2
    obtain ⟨rfl, rfl⟩ := rpure_ok h3
    obtain ⟨w, M5, h5, h6⟩ := rbind_ok h4
    obtain ⟨hc, rfl⟩ := access_inv h5
    cases h6
    exact ⟨n, rfl, hc, hal, rfl⟩
  | agg => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
  | undef => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3

/-- A volatile read (§6.7.3p7): from the device whose region holds it, or
from the object; either way recorded. -/
theorem volatileLoad_inv {k : IntKind} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    (hle : ctx.dm.sizeOf k ≤ ctx.dm.sizeofPointer) (h : Raw.volatileLoad ctx k a M = .ok (v, M1)) :
    ∃ n : Nat, (if safecc.C.Interp.inDevice ctx.platform a (ctx.dm.sizeOf k) then
        n = safecc.C.Interp.deviceBits ctx.platform M.events.reverse a (ctx.dm.sizeOf k)
      else M.canAccess a (ctx.dm.sizeOf k) = true ∧
        n = safecc.C.Mem.leValue (M.read a (ctx.dm.sizeOf k))) ∧
      ¬ (ctx.dm.sizeOf k ≠ 0 ∧ a % ctx.dm.sizeOf k ≠ 0) ∧
      M1 = { M with events := (safecc.C.Event.vread a (ctx.dm.sizeOf k)
        (if k = .bool then (n : Int) else ctx.dm.convert k n)) :: M.events } ∧
      v = .int (ofInt (Raw.xlen ctx) (if k = .bool then (n : Int) else ctx.dm.convert k n)) := by
  unfold Raw.volatileLoad at h
  obtain ⟨p, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨hp, hal, rfl⟩ := sizeAt_inv h1
  simp only [safecc.C.sizeAlign, Option.some.injEq] at hp
  subst hp
  simp only [safecc.C.Interp.accessEvents_one hle] at h2
  split at h2
  · next hd =>
    obtain ⟨m, M3, h3, h4⟩ := rbind_ok h2
    cases h3
    obtain ⟨x, M4, h5, h6⟩ := rbind_ok h4
    obtain ⟨rfl, rfl⟩ := rpure_ok h5
    obtain ⟨w, M5, h7, h8⟩ := rbind_ok h6
    cases h7
    obtain ⟨rfl, rfl⟩ := rpure_ok h8
    exact ⟨_, by simp [hd], hal, rfl, rfl⟩
  · next hd =>
    obtain ⟨u, M3, h3, h4⟩ := rbind_ok h2
    obtain ⟨hc, rfl⟩ := access_inv h3
    obtain ⟨m, M4, h5, h6⟩ := rbind_ok h4
    cases h5
    obtain ⟨x, M5, h7, h8⟩ := rbind_ok h6
    obtain ⟨rfl, rfl⟩ := rpure_ok h7
    obtain ⟨w, M6, h9, h10⟩ := rbind_ok h8
    cases h9
    obtain ⟨rfl, rfl⟩ := rpure_ok h10
    exact ⟨_, by simp [hd, hc], hal, rfl, rfl⟩

/-- A volatile write (§6.7.3p7): to the device whose region holds it, or to
the object; either way recorded. -/
theorem volatileStore_inv {k : IntKind} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem} {u : Unit}
    (hle : ctx.dm.sizeOf k ≤ ctx.dm.sizeofPointer) (h : Raw.volatileStore ctx k a v M = .ok (u, M1)) :
    ∃ n, v = .int n ∧ ¬ (ctx.dm.sizeOf k ≠ 0 ∧ a % ctx.dm.sizeOf k ≠ 0) ∧
      (if safecc.C.Interp.inDevice ctx.platform a (ctx.dm.sizeOf k) then
        M1 = { M with events := .vwrite a (ctx.dm.sizeOf k) (ctx.dm.convert k (ctx.dm.convert k n)) ::
          M.events }
      else M.canAccess a (ctx.dm.sizeOf k) = true ∧
        M1 = { (M.write a (safecc.C.Mem.leBytes (ctx.dm.sizeOf k)
          ((ctx.dm.convert k (ctx.dm.convert k n)) % (2 : Int) ^ (8 * ctx.dm.sizeOf k)).toNat)) with
          events := .vwrite a (ctx.dm.sizeOf k) (ctx.dm.convert k (ctx.dm.convert k n)) ::
            M.events }) := by
  unfold Raw.volatileStore at h
  obtain ⟨p, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨hp, hal, rfl⟩ := sizeAt_inv h1
  simp only [safecc.C.sizeAlign, Option.some.injEq] at hp
  subst hp
  simp only [safecc.C.Interp.accessEvents_one hle] at h2
  cases v with
  | int n =>
    obtain ⟨x, M3, h3, h4⟩ := rbind_ok h2
    obtain ⟨rfl, rfl⟩ := rpure_ok h3
    refine ⟨n, rfl, hal, ?_⟩
    split at h4
    · next hd => cases h4; simp [hd]
    · next hd =>
      obtain ⟨w', M6, h7, h8⟩ := rbind_ok h4
      obtain ⟨hc, rfl⟩ := access_inv h7
      obtain ⟨w'', M7, h9, h10⟩ := rbind_ok h8
      cases h9
      cases h10
      simp [hd, hc, Raw.Mem.write]
  | agg => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
  | undef => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3

end Raw

/-! ## Regions -/

section Regions

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Emit.Linked} {V : Checks}

/-- Where start-up puts things: the buffers' first `B` bytes above the
objects, the frames above the buffers, the return addresses above the
frames, the code above the return addresses, every device above the
return addresses or below the lowest address of an object, and the
frames and return addresses below `2 ^ XLEN`. The machine has memory
from the end of the first page, or from the platform's floor if that is
higher, to the end of the return addresses: no address there is vacant
(`V`). `main` returns to a multiple of 4 below that memory, and so below
all the code. Where the machine checks alignment, the buffers, the frames
and the return addresses start at multiples of 16. -/
structure Lay (t : safecc.Target) (ctx : Ctx Stk.Graph) (c : Emit.Linked) (V : Checks)
    (B FB top : Nat) : Prop where
  buf : top + B ≤ FB
  fit : FB + 2 * room ctx < 2 ^ t.xlen
  dev : ∀ d ∈ ctx.platform.devices,
    FB + 2 * room ctx ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 ctx.platform.floor
  tb : FB + 2 * room ctx ≤ c.CB
  code : ∀ y, y < FB + 2 * room ctx → c.rom y = false
  ram : ∀ a, max 4096 ctx.platform.floor ≤ a → a < FB + 2 * room ctx → V.vacant a = false
  halt : c.halt % 4 = 0 ∧ c.halt < max 4096 ctx.platform.floor
  al : V.aligned = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ room ctx % 16 = 0

/-- An address that is a multiple of the width, where the machine checks
that, is not misaligned. -/
theorem misaligned_ok {a n : Nat} (h : V.aligned = true → a % n = 0) :
    Rv.misaligned (cfgOf t ctx c V) a n = false := by
  show (V.aligned && a % n != 0) = false
  cases hv : V.aligned with
  | false => rfl
  | true => simp [h hv]

/-- What the raw machine's check says of an access of `n` bytes. -/
theorem mod_of {a n : Nat} (hn : 0 < n) (h : ¬ (n ≠ 0 ∧ a % n ≠ 0)) : a % n = 0 := by
  rcases Nat.eq_zero_or_pos (a % n) with h1 | h1
  · exact h1
  · exact absurd ⟨by omega, by omega⟩ h

/-- A store of `n` bytes from `a`, below the end of the return addresses,
does not reach the code. -/
theorem romStore_low {B FB top : Nat} (L : Lay t ctx c V B FB top) {a n : Nat}
    (h : ∀ k < n, a + k < FB + 2 * room ctx) :
    Rv.romStore (cfgOf t ctx c V) a n = false := by
  have : Rv.inRom (cfgOf t ctx c V) a n = false := by
    simp only [Rv.inRom, List.any_eq_false, List.mem_range, Bool.not_eq_true]
    intro k hk
    exact L.code _ (h k hk)
  simp [Rv.romStore, this]

/-- An access of `n` bytes from `a`, each from the lowest address of an
object to the end of the return addresses, does not reach vacant memory. -/
theorem vacant_clear {B FB top : Nat} (L : Lay t ctx c V B FB top) {a n : Nat}
    (h : ∀ k < n, max 4096 ctx.platform.floor ≤ a + k ∧ a + k < FB + 2 * room ctx) :
    Rv.vacantAccess (cfgOf t ctx c V) a n = false := by
  have : Rv.inVacant (cfgOf t ctx c V) a n = false := by
    simp only [Rv.inVacant, List.any_eq_false, List.mem_range, Bool.not_eq_true]
    intro k hk
    exact L.ram _ (h k hk).1 (h k hk).2
  simp [Rv.vacantAccess, this]

/-- A load of `n` bytes from `a`, each from the lowest address of an object
to the end of the return addresses, at a multiple of `n`,
does not fault. -/
theorem load_ok {B FB top : Nat} (L : Lay t ctx c V B FB top) {a n : Nat}
    (h : ∀ k < n, max 4096 ctx.platform.floor ≤ a + k ∧ a + k < FB + 2 * room ctx)
    (hal : V.aligned = true → a % n = 0) : accessOk (cfgOf t ctx c V) false a n :=
  ⟨vacant_clear L h, (fun e => by cases e), misaligned_ok hal⟩

/-- A store of `n` bytes from `a`, each from the lowest address of an
object to the end of the return addresses, at a multiple of `n`,
does not fault. -/
theorem store_ok {B FB top : Nat} (L : Lay t ctx c V B FB top) {a n : Nat}
    (h : ∀ k < n, max 4096 ctx.platform.floor ≤ a + k ∧ a + k < FB + 2 * room ctx)
    (hal : V.aligned = true → a % n = 0) : accessOk (cfgOf t ctx c V) true a n :=
  ⟨vacant_clear L h, fun _ => romStore_low L (fun k hk => (h k hk).2), misaligned_ok hal⟩

/-- What the source may access lies above the first page and at or above
the platform's floor. -/
theorem MI.access_low {top : Nat} {S0 : List Slot} {M : Raw.Mem} (h : MI ctx top S0 M) {a n : Nat}
    (hc : M.canAccess a n = true) : max 4096 ctx.platform.floor ≤ a := by
  rcases Raw.Mem.canAccess_slot hc with ⟨-, h2, -⟩ | ⟨s, hs, -, h3, -⟩
  · exact Nat.le_trans h.autoLow h2
  · rw [h.slots] at hs
    exact Nat.le_trans (h.low s hs) h3

/-- What the source may access lies below `top`. -/
theorem MI.access {top : Nat} {S0 : List Slot} {M : Raw.Mem} (h : MI ctx top S0 M) {a n : Nat}
    (hc : M.canAccess a n = true) : a + n ≤ top := by
  rcases (Raw.Mem.canAccess_iff M a n).1 hc with ⟨-, -, h3⟩ | ⟨i, s, hs, hf, -, -, h4⟩
  · exact Nat.le_trans h3 h.auto
  · rw [h.slots] at hs
    exact Nat.le_trans h4 (h.below i s hs hf)

/-- An access below `top`, at or above the lowest address of an object,
reaches no device. -/
theorem Lay.not_dev {B FB top : Nat} (L : Lay t ctx c V B FB top) {a n : Nat} (ha : a + n ≤ top)
    (hn : 0 < n) (hlo : max 4096 ctx.platform.floor ≤ a) :
    safecc.C.Interp.inDevice ctx.platform a n = false := by
  unfold safecc.C.Interp.inDevice
  rw [Bool.and_eq_false_iff, List.any_eq_false]
  left
  intro d hd
  have := L.dev d hd
  have := L.buf
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le]
  intro h1
  omega

/-- `main`'s return address is a word. -/
theorem Lay.halt_lt {B FB top : Nat} (L : Lay t ctx c V B FB top) {S0 : List Slot} {M : Raw.Mem}
    (hmi : MI ctx top S0 M) : c.halt < 2 ^ t.xlen := by
  have := L.halt.2
  have := hmi.floor
  have := L.buf
  have := L.fit
  omega

end Regions

/-! ## Device events -/

section Events

open safecc.C (Event Platform)
open safecc.C.Interp (inDevice deviceEvents deviceBits)

variable {pf : Platform}

theorem dev_read_out {a n : Nat} {x : Int} {evs : List Event} (h : inDevice pf a n = false) :
    deviceEvents pf (.vread a n x :: evs) = deviceEvents pf evs := by
  simp [deviceEvents, h]

theorem dev_write_out {a n : Nat} {x : Int} {evs : List Event} (h : inDevice pf a n = false) :
    deviceEvents pf (.vwrite a n x :: evs) = deviceEvents pf evs := by
  simp [deviceEvents, h]

theorem dev_read_in {a n : Nat} {x : Int} {evs : List Event} (h : inDevice pf a n = true) :
    deviceEvents pf (.vread a n x :: evs) =
      .vread a n (x % (2 : Int) ^ (8 * n)) :: deviceEvents pf evs := by
  simp [deviceEvents, h]

theorem dev_write_in {a n : Nat} {x : Int} {evs : List Event} (h : inDevice pf a n = true) :
    deviceEvents pf (.vwrite a n x :: evs) =
      .vwrite a n (x % (2 : Int) ^ (8 * n)) :: deviceEvents pf evs := by
  simp [deviceEvents, h]

theorem dev_idem : ∀ evs : List Event, deviceEvents pf (deviceEvents pf evs) = deviceEvents pf evs
  | [] => rfl
  | e :: evs => by
    cases e with
    | vread a n x =>
      cases h : inDevice pf a n
      · rw [dev_read_out h]; exact dev_idem evs
      · rw [dev_read_in h, dev_read_in h, Int.emod_emod, dev_idem evs]
    | vwrite a n x =>
      cases h : inDevice pf a n
      · rw [dev_write_out h]; exact dev_idem evs
      · rw [dev_write_in h, dev_write_in h, Int.emod_emod, dev_idem evs]

/-- A device read depends only on what the devices saw. -/
theorem deviceBits_dev (evs : List Event) (a n : Nat) :
    deviceBits pf (deviceEvents pf evs).reverse a n = deviceBits pf evs.reverse a n := by
  have e : deviceEvents pf (deviceEvents pf evs).reverse = deviceEvents pf evs.reverse := by
    unfold deviceEvents
    rw [List.filterMap_reverse, List.filterMap_reverse]
    exact congrArg List.reverse (dev_idem evs)
  unfold deviceBits
  rw [e]

end Events

/-! ## A step through a node -/

section Step

open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open Sel (Op)

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

/-- An operation that is neither the prologue nor a release: the machine
runs the node's straight-line instructions `l`, then jumps to the
successor, where the relation holds if the state `l` leaves is related to
the source's and leaves the return addresses alone. -/
theorem sim_gen (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {o : Op}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op o nx))
    (hpro : ∀ k, o ≠ .alui .add Stk.tp Stk.tp k) (hrl : ∀ S, Emit.isRelease S (.op o nx) = false)
    {l : List Instr}
    (he : trI t ctx c a.fd a.pc (.op o nx) = sq t ctx c a.fd a.pc l nx)
    (hl : ∀ x ∈ l, simple x = true) (hcl : Clean (cfgOf t ctx c V) s l) {R' sl : Raw.Regs}
    {M' : Raw.Mem} (hmi : MI ctx top S0 M') (hmr : MR ctx FB M' (l.foldl (sexec (cfgOf t ctx c V)) s))
    (hev : (l.foldl (sexec (cfgOf t ctx c V)) s).events =
      safecc.C.Interp.deviceEvents ctx.platform M'.events)
    (hrg : RG t ctx top R' (l.foldl (sexec (cfgOf t ctx c V)) s)) (htp : R' Stk.tp = R Stk.tp)
    (hfr : M'.frames = M.frames)
    (hmem : ∀ y, FB + room ctx ≤ y → (l.foldl (sexec (cfgOf t ctx c V)) s).mem y = s.mem y) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (.run { a with pc := nx, slots := sl } R' stk, M') s := by
  obtain ⟨-, -, -, hss⟩ := hrel
  cases hss with
  | run hk hg hp hpc hfr0 hrg0 hspc hcl' hop =>
  obtain ⟨hcl0, hsu⟩ := open_of hg hc (fun k s' e => by injection e with e1; exact hpro k e1) rfl hrl
  obtain ⟨hnx, hclx⟩ := hsu nx (by simp [Emit.succs])
  obtain ⟨htp0, hra⟩ := hop hcl0
  obtain ⟨k, x, hrun, hk0⟩ := run_node (V := V) H.valid hp hc he hnx hl hcl hspc
  refine Follows.of_run hrun (fun e => measure_fall (hk0 e)) (Rel.set_t4 ?_ x)
  exact rel_next hk hg hp hfr0 htp0 hra hnx hclx hmi hmr hev (hrg.with_pc _) htp hfr rfl
    fun y h1 _ => hmem y h1

end Step

/-! ## Loads -/

section Load

open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open Sel (Op)
open StackProof (rbind_ok rpure_ok)

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

theorem instrOk_ld {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {d u : Nat}
    {ty : CType} {off : Int} {nx : Nat}
    (h : Emit.instrOk X dm B S en (.op (.load d ty u off) nx) = true) :
    (Emit.ldOp X dm ty).isSome = true := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

theorem read_set (s : State) (r : Reg) (v a n : Nat) : (s.set r v).read a n = s.read a n := by
  unfold State.read; rw [St.set_mem]

theorem leValue_read_lt (M : Raw.Mem) (a n : Nat) :
    safecc.C.Mem.leValue (M.read a n) < 2 ^ (8 * n) := by
  have := FrameProof.leValue_lt (M.read a n)
  simp only [Raw.Mem.read, List.length_map, List.length_range] at this
  rwa [Nat.pow_mul]

/-- A load from an object (§6.3.1.2p2): the machine reads the same bytes
and puts in the destination the value the source reads. -/
theorem sim_load (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {d u : Nat} {ty : CType} {off : Int}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op (.load d ty u off) nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc trivial h
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  have hX := H.xlen
  obtain ⟨hu32, huo⟩ := instrOk_uses hok (u := u) (by simp [Allocate.Op.uses])
  have hdt : d ≠ Stk.tp := instrOk_dest_tp hok rfl fun _ _ e => by cases e
  obtain ⟨hd32, hdo, hdg⟩ := instrOk_dest hok rfl hdt
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (instrOk_ld hok)
  simp only [Raw.Op.eval, view_low hu32] at hv
  split at hv
  case isFalse => cases hv
  obtain ⟨w, M1, h1, h2⟩ := rbind_ok hv
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  simp only [Sel.Op.dest, setDest_low hd32]
  -- the address
  generalize hA : ofInt (Raw.xlen ctx) ((R u).bits (Raw.xlen ctx) + off) = A at h1
  -- what the source reads
  have key : ∃ m, w = .int m ∧ M' = M ∧ M.canAccess A o.bytes = true ∧ 0 < o.bytes ∧
      A % o.bytes = 0 ∧ o.extend t.xlen (safecc.C.Mem.leValue (M.read A o.bytes)) = m ∧ m < 2 ^ t.xlen := by
    have hd := SelSim.dmok_all t ht
    cases ty with
    | int k =>
      obtain ⟨hca, hal, rfl, rfl⟩ := loadVal_int h1
      obtain ⟨hb, hext⟩ := ld_int ht ho
      rw [H.dm, ← hb] at hca hal
      have hpos : 0 < o.bytes := hb ▸ sizeOf_pos hd k
      refine ⟨_, rfl, rfl, hca, hpos, mod_of hpos hal, ?_, hX ▸ ofInt_lt _ _⟩
      rw [hext _ (leValue_read_lt _ _ _), hX, H.dm, hb]
    | pointer q t' =>
      obtain ⟨hca, hal, rfl, rfl⟩ := loadVal_ptr h1
      obtain ⟨hb, h8, hext⟩ := ld_ptr ht ho
      rw [H.dm, ← hb] at hca hal
      have hpos : 0 < o.bytes := by have := H.x32; omega
      refine ⟨_, rfl, rfl, hca, hpos, mod_of hpos hal, ?_, ?_⟩
      · rw [hext _ (leValue_read_lt _ _ _), H.dm, hb]
      · rw [H.dm, ← hb, ← h8]; exact leValue_read_lt _ _ _
    | _ => simp [Emit.ldOp] at ho
  obtain ⟨m, rfl, rfl, hca, hpos, hal, hval, hm⟩ := key
  have hbelow := hmi.access hca
  have hnd := L.not_dev hbelow hpos (hmi.access_low hca)
  -- the machine
  have he := trInstr_op (X := t.xlen) (E := Emit.envOf t ctx c) (W := wb t) (ret := a.fd.ret)
    (fr := far t ctx c a.fd) (ft := Emit.fallsTo (Emit.orderOf a.fd.body) a.pc)
    (o := .load d ty u off) (nx := nx) trivial (fun _ _ _ e => by cases e)
  rw [show Emit.trOp t.xlen (Emit.envOf t ctx c) (.load d ty u off) =
    Emit.withOff t.xlen (reg u) off (fun r i => .load o (reg d) r i) by
      simp only [Emit.trOp]; rw [show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho]] at he
  obtain ⟨x, r, i, hfold, haddr⟩ := withOff_spec (cfgOf t ctx c V) (reg_ne_t4 hu32 huo) off
    (fun r i => .load o (reg d) r i) s
  have hA' : trunc t.xlen ((s.set Emit.t4 x).get r + i) = A := by
    rw [show (cfgOf t ctx c V).xlen = t.xlen from rfl] at haddr
    rw [haddr, hrg.regs u hu32 huo, ← hA, hX]; rfl
  have hs1 : (Emit.withOff t.xlen (reg u) off fun r i => .load o (reg d) r i).foldl
      (sexec (cfgOf t ctx c V)) s = (s.set Emit.t4 x).set (reg d) m := by
    rw [show t.xlen = (cfgOf t ctx c V).xlen from rfl, hfold]
    simp only [sexec]
    rw [show (cfgOf t ctx c V).xlen = t.xlen from rfl, hA']
    unfold Rv.loadBytes
    rw [show (cfgOf t ctx c V).platform = ctx.platform from rfl, hnd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [read_set, hmr.read (by have := L.buf; omega), hval]
  have hrg' := (hrg.set_t4 x).set hd32 hdo hdg (v := .int m) (fun n e => by cases e; exact hm)
    (fun e => absurd e (instrOk_dest_sp hok rfl))
  rw [bits_int hm] at hrg'
  have hlow := hmi.access_low hca
  have hcl : Clean (cfgOf t ctx c V) s
      (Emit.withOff t.xlen (reg u) off fun r i => .load o (reg d) r i) := by
    refine withOff_clean (cfgOf t ctx c V) (reg_ne_t4 hu32 huo) off _ _ fun x' r' i' h => ?_
    show accessOk (cfgOf t ctx c V) false
      (trunc (cfgOf t ctx c V).xlen ((s.set Emit.t4 x').get r' + i')) o.bytes
    have e : trunc (cfgOf t ctx c V).xlen (s.get (reg u) + off) = A := by
      rw [hrg.regs u hu32 huo, ← hA, hX]; rfl
    rw [h, e]
    exact load_ok L (fun k hk => ⟨by omega, by have := L.buf; omega⟩) fun _ => hal
  refine sim_gen H hrel hc (fun k e => by cases e) (fun S => rfl) he
    (withOff_simple _ _ _ _ fun _ _ => rfl) hcl ?_ ?_ ?_ ?_ ?_ rfl ?_ <;>
    (try rw [hs1])
  · exact hmi
  · exact (hmr.set _ _).set _ _
  · rw [St.set_events, St.set_events]; exact hev
  · exact hrg'
  · simp only [Raw.Regs.set, show Stk.tp ≠ d from fun e => hdt e.symm, ↓reduceIte]
  · intro y _; rw [St.set_mem, St.set_mem]

end Load

/-! ## Stores -/

section Store

open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open Sel (Op)
open StackProof (rbind_ok rpure_ok)

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

theorem instrOk_st {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {u b : Nat}
    {ty : CType} {off : Int} {nx : Nat}
    (h : Emit.instrOk X dm B S en (.op (.store ty u off b) nx) = true) :
    (Emit.stOp X dm ty).isSome = true := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

theorem storeBytes_low (cfg : Config) (s : State) {a n : Nat} (v : Nat)
    (h : safecc.C.Interp.inDevice cfg.platform a n = false) :
    Rv.storeBytes cfg s a n v = s.write a (safecc.C.Mem.leBytes n (v % 2 ^ (8 * n))) := by
  unfold Rv.storeBytes; simp [h]

theorem write_mem_out (s : State) {a y : Nat} (bs : List UInt8) (h : a + bs.length ≤ y) :
    (s.write a bs).mem y = s.mem y := by
  simp only [State.write]
  split
  · omega
  · rfl

theorem RG.write {R : Raw.Regs} {s : State} (h : RG t ctx top R s) (a : Nat) (bs : List UInt8) :
    RG t ctx top R (s.write a bs) := ⟨fun l hl ho => h.regs l hl ho, h.bnd, h.gp, h.sp⟩

theorem MI.write {M : Raw.Mem} (h : MI ctx top S0 M) (a : Nat) (bs : List UInt8) :
    MI ctx top S0 (M.write a bs) := ⟨h.slots, h.below, h.auto, h.frames, h.low, h.autoLow, h.floor, h.fl⟩

theorem leBytes_mod : ∀ (n v : Nat),
    safecc.C.Mem.leBytes n (v % 2 ^ (8 * n)) = safecc.C.Mem.leBytes n v
  | 0, _ => rfl
  | n + 1, v => by
    have e : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
    simp only [safecc.C.Mem.leBytes]
    rw [e, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 _), Nat.mod_mul_right_div_self,
      leBytes_mod n (v / 256)]


/-- A store to an object (§6.5.16.1p2): the machine writes the bytes the
source writes, below `top`. -/
theorem sim_store (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {u b : Nat} {ty : CType} {off : Int}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op (.store ty u off b) nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc trivial h
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  have hX := H.xlen
  obtain ⟨hu32, huo⟩ := instrOk_uses hok (u := u) (by simp [Allocate.Op.uses])
  obtain ⟨hb32, hbo⟩ := instrOk_uses hok (u := b) (by simp [Allocate.Op.uses])
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (instrOk_st hok)
  simp only [Raw.Op.eval, view_low hu32, view_low hb32] at hv
  split at hv
  case isFalse => cases hv
  obtain ⟨w, M1, h1, h2⟩ := rbind_ok hv
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  simp only [Sel.Op.dest, Raw.setDest]
  generalize hA : ofInt (Raw.xlen ctx) ((R u).bits (Raw.xlen ctx) + off) = A at h1
  have hd := SelSim.dmok_all t ht
  -- what the node's code does before the store, and the bytes stored
  have key : ∃ (pre : List Instr) (src : Reg) (y val : Nat),
      Emit.trOp t.xlen (Emit.envOf t ctx c) (.store ty u off b) =
        pre ++ Emit.withOff t.xlen (reg u) off (fun r i => .store o r src i) ∧
      (∀ i ∈ pre, simple i = true) ∧ (∀ i ∈ pre, isMem i = false) ∧
      pre.foldl (sexec (cfgOf t ctx c V)) s = s.set Emit.ra y ∧
      src ≠ Emit.t4 ∧ (s.set Emit.ra y).get src = val ∧
      M' = M.write A (safecc.C.Mem.leBytes o.bytes (val % 2 ^ (8 * o.bytes))) ∧
      M.canAccess A o.bytes = true ∧ 0 < o.bytes ∧ A % o.bytes = 0 := by
    cases ty with
    | int k =>
      obtain ⟨n, hn, hca, hal, rfl⟩ := storeVal_int h1
      have hb := st_int ho
      rw [H.dm] at hca hal ⊢
      have hal' : A % o.bytes = 0 := by rw [hb]; exact mod_of (sizeOf_pos hd k) hal
      have hnb : n < 2 ^ t.xlen := hrg.bnd b n hn
      have hget : s.get (reg b) = n := hrg.word hb32 hbo hn
      by_cases hk : k = .bool
      · subst hk
        refine ⟨[.op .sltu Emit.ra Emit.zero (reg b)], Emit.ra, if 0 < n then 1 else 0,
          if 0 < n then 1 else 0, ?_, by simp [simple], by simp [isMem], ?_, by decide,
          St.get_set_same ra_ne_zero, ?_, by rw [hb]; exact hca, by rw [hb]; exact Nat.one_pos, hal'⟩
        · simp only [Emit.trOp, show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho, ↓reduceIte]
          rfl
        · simp only [List.foldl_cons, List.foldl_nil, sexec, Rv.ROp.eval]
          rw [show s.get Emit.zero = 0 from rfl, hget]
        · rw [hb, convert_bool]
          by_cases h0 : n = 0
          · subst h0; rfl
          · simp only [show (n : Int) ≠ 0 by omega, show 0 < n by omega, ↓reduceIte]; rfl
      · refine ⟨[], reg b, s.get Emit.ra, n, ?_, by simp, by simp, ?_, reg_ne_t4 hb32 hbo, ?_, ?_,
          by rw [hb]; exact hca, by rw [hb]; exact sizeOf_pos hd k, hal'⟩
        · simp only [Emit.trOp, show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho]
          simp [hk]
        · simp only [List.foldl_nil]; rw [set_get_self s ra_ne_zero]
        · rw [set_get_self s ra_ne_zero]; exact hget
        · rw [hb]
          congr 2
          have e := convert_convert_mod (dm := t.dataModel) hk n
          rw [e]
          exact (Int.toNat_natCast _).symm.trans (by push_cast; rfl)
    | pointer q t' =>
      obtain ⟨n, hn, hca, hal, rfl⟩ := storeVal_ptr h1
      obtain ⟨hb, h8⟩ := st_ptr ht ho
      rw [H.dm] at hca hal ⊢
      have hpos : 0 < o.bytes := by have := H.x32; omega
      have hget : s.get (reg b) = n := hrg.word hb32 hbo hn
      refine ⟨[], reg b, s.get Emit.ra, n, ?_, by simp, by simp, ?_, reg_ne_t4 hb32 hbo, ?_, ?_,
        by rw [hb]; exact hca, hpos, mod_of hpos (hb ▸ hal)⟩
      · simp only [Emit.trOp, show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho]
        simp
      · simp only [List.foldl_nil]; rw [set_get_self s ra_ne_zero]
      · rw [set_get_self s ra_ne_zero]; exact hget
      · rw [leBytes_mod, hb]
    | _ => simp [Emit.stOp] at ho
  obtain ⟨pre, src, y, val, htr, hpre, hpreS, hfold0, hsrc, hval, rfl, hca, hpos, hal⟩ := key
  have hbelow := hmi.access hca
  have hnd := L.not_dev hbelow hpos (hmi.access_low hca)
  have he := trInstr_op (X := t.xlen) (E := Emit.envOf t ctx c) (W := wb t) (ret := a.fd.ret)
    (fr := far t ctx c a.fd) (ft := Emit.fallsTo (Emit.orderOf a.fd.body) a.pc)
    (o := .store ty u off b) (nx := nx) trivial (fun _ _ _ e => by cases e)
  rw [htr] at he
  obtain ⟨x, r, i, hfold, haddr⟩ := withOff_spec (cfgOf t ctx c V) (reg_ne_t4 hu32 huo) off
    (fun r i => .store o r src i) (s.set Emit.ra y)
  have hA' : trunc t.xlen (((s.set Emit.ra y).set Emit.t4 x).get r + i) = A := by
    rw [show (cfgOf t ctx c V).xlen = t.xlen from rfl] at haddr
    rw [haddr, St.get_set_ne (reg_ne_ra hu32 huo), hrg.regs u hu32 huo, ← hA, hX]; rfl
  have hs1 : (pre ++ Emit.withOff t.xlen (reg u) off fun r i => .store o r src i).foldl
      (sexec (cfgOf t ctx c V)) s = ((s.set Emit.ra y).set Emit.t4 x).write A
        (safecc.C.Mem.leBytes o.bytes (val % 2 ^ (8 * o.bytes))) := by
    rw [List.foldl_append, hfold0, show t.xlen = (cfgOf t ctx c V).xlen from rfl, hfold]
    simp only [sexec]
    rw [show (cfgOf t ctx c V).xlen = t.xlen from rfl, hA',
      storeBytes_low (cfgOf t ctx c V) _ _ hnd, St.get_set_ne hsrc, hval]
  have hl : ∀ x ∈ pre ++ Emit.withOff t.xlen (reg u) off (fun r i => .store o r src i),
      simple x = true := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hpre x hx
    · exact withOff_simple _ _ _ _ (fun _ _ => rfl) x hx
  have hcl : Clean (cfgOf t ctx c V) s
      (pre ++ Emit.withOff t.xlen (reg u) off fun r i => .store o r src i) := by
    refine (clean_append _).2 ⟨clean_noMem _ _ hpreS, ?_⟩
    rw [hfold0]
    refine withOff_clean (cfgOf t ctx c V) (reg_ne_t4 hu32 huo) off _ _ fun x r i h => ?_
    show accessOk (cfgOf t ctx c V) true
      (trunc (cfgOf t ctx c V).xlen (((s.set Emit.ra y).set Emit.t4 x).get r + i)) o.bytes
    have e : trunc (cfgOf t ctx c V).xlen ((s.set Emit.ra y).get (reg u) + off) = A := by
      rw [St.get_set_ne (reg_ne_ra hu32 huo), hrg.regs u hu32 huo, ← hA, hX]; rfl
    rw [h, e]
    have hlow := hmi.access_low hca
    exact store_ok L (fun k hk => ⟨by omega, by have := L.buf; omega⟩) fun _ => hal
  refine sim_gen H hrel hc (fun k e => by cases e) (fun S => rfl) he hl hcl ?_ ?_ ?_ ?_ rfl rfl
    ?_ <;> (try rw [hs1])
  · exact hmi.write _ _
  · exact ((hmr.set _ _).set _ _).write _ _
  · show ((s.set Emit.ra y).set Emit.t4 x).events = _
    rw [St.set_events, St.set_events]; exact hev
  · exact ((hrg.set_ra y).set_t4 x).write _ _
  · intro y' hy'
    have := L.buf
    rw [write_mem_out _ _ (by rw [safecc.C.Mem.leBytes_length]; omega), St.set_mem, St.set_mem]

end Store

/-! ## Volatile accesses -/

section Volatile

open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open Sel (Op)
open StackProof (rbind_ok rpure_ok)
open safecc.C.Interp (inDevice deviceEvents deviceBits)

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

theorem RG.of_regs {R : Raw.Regs} {s s' : State} (h : RG t ctx top R s) (e : s'.regs = s.regs) :
    RG t ctx top R s' :=
  ⟨fun l hl ho => by
    have := h.regs l hl ho
    unfold State.get at this ⊢
    rw [e]; exact this, h.bnd, h.gp, h.sp⟩

theorem instrOk_vld {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {d u : Nat}
    {ty : CType} {nx : Nat}
    (h : Emit.instrOk X dm B S en (.op (.vload d ty u) nx) = true) :
    (Emit.vldOp X dm ty).isSome = true := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

theorem deviceBits_lt (pf : safecc.C.Platform) (evs : List safecc.C.Event) (a n : Nat) :
    deviceBits pf evs a n < 2 ^ (8 * n) := by
  unfold deviceBits
  have hp : (0 : Int) < (2 : Int) ^ (8 * n) := Int.pow_pos (by decide)
  have h1 := Int.emod_nonneg (pf.input (deviceEvents pf evs) a n) (by omega : (2 : Int) ^ (8 * n) ≠ 0)
  have h2 := Int.emod_lt_of_pos (pf.input (deviceEvents pf evs) a n) hp
  have e : ((2 ^ (8 * n) : Nat) : Int) = (2 : Int) ^ (8 * n) := by simp
  omega

/-- The value a device or an object delivers, as the event records it. -/
theorem vread_val {dm : DataModel} {k : IntKind} {n : Nat} (hn : n < 2 ^ (8 * dm.sizeOf k)) :
    ((n : Int)) = (if k = .bool then (n : Int) else dm.convert k n) % (2 : Int) ^ (8 * dm.sizeOf k) := by
  have hn' : (n : Int) < (2 : Int) ^ (8 * dm.sizeOf k) := by exact_mod_cast hn
  split
  · rw [Int.emod_eq_of_lt (by omega) hn']
  · next hk => rw [convert_mod hk, Int.emod_eq_of_lt (by omega) hn']

/-- A volatile load (§6.7.3p7): from a device, the machine sees the
same input and records the same event; from an object, the same bytes. -/
theorem sim_vload (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {d u : Nat} {ty : CType}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op (.vload d ty u) nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc trivial h
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  have hX := H.xlen
  obtain ⟨hu32, huo⟩ := instrOk_uses hok (u := u) (by simp [Allocate.Op.uses])
  have hdt : d ≠ Stk.tp := instrOk_dest_tp hok rfl fun _ _ e => by cases e
  obtain ⟨hd32, hdo, hdg⟩ := instrOk_dest hok rfl hdt
  obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.1 (instrOk_vld hok)
  -- a pointer is read as the number of its address
  obtain ⟨k, hk0, hle, ho⟩ : ∃ k, Raw.volKind ty = some k ∧ t.dataModel.sizeOf k ≤ t.dataModel.sizeofPointer ∧
      Emit.ldOp t.xlen t.dataModel (.int k) = some o := by
    obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.1 ho'
    split at h2
    · rename_i hle; exact ⟨k, h1, hle, h2⟩
    · cases h2
  simp only [Raw.Op.eval, view_low hu32] at hv
  split at hv
  case isFalse => cases hv
  obtain ⟨w, M1, h1, h2⟩ := rbind_ok hv
  rw [show Raw.volatileRead ctx ty = Raw.volatileLoad ctx k by
    funext a; simp only [Raw.volatileRead, hk0]] at h1
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  simp only [Sel.Op.dest, setDest_low hd32]
  rw [hX] at h1
  generalize hA : (R u).bits t.xlen = A at h1
  have hAs : s.get (reg u) = A := by rw [hrg.regs u hu32 huo, hA]
  obtain ⟨hb, hext⟩ := ld_int ht ho
  have hd := SelSim.dmok_all t ht
  have hpos : 0 < o.bytes := hb ▸ sizeOf_pos hd k
  obtain ⟨n, hsrc, hal, rfl, rfl⟩ := volatileLoad_inv (by rw [H.dm]; exact hle) h1
  rw [H.dm, ← hb] at hsrc hal
  have hal := mod_of hpos hal
  have he := trInstr_op (X := t.xlen) (E := Emit.envOf t ctx c) (W := wb t) (ret := a.fd.ret)
    (fr := far t ctx c a.fd) (ft := Emit.fallsTo (Emit.orderOf a.fd.body) a.pc)
    (o := .vload d ty u) (nx := nx) trivial (fun _ _ _ e => by cases e)
  rw [show Emit.trOp t.xlen (Emit.envOf t ctx c) (.vload d ty u) = [.load o (reg d) (reg u) 0] by
      simp only [Emit.trOp]; rw [show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho']] at he
  have haddr : trunc (cfgOf t ctx c V).xlen ((s.get (reg u) : Int) + 0) = A := by
    rw [hAs, Int.add_zero]; exact trunc_nat (by rw [← hA]; exact bits_lt _ _)
  -- the load is from a device or from an object
  have hcl : Clean (cfgOf t ctx c V) s [Instr.load o (reg d) (reg u) 0] := by
    refine (clean_cons _).2 ⟨?_, clean_nil _ _⟩
    show accessOk (cfgOf t ctx c V) false
      (trunc (cfgOf t ctx c V).xlen ((s.get (reg u) : Int) + 0)) o.bytes
    rw [haddr]
    cases hdv : inDevice ctx.platform A o.bytes
    · simp only [hdv, Bool.false_eq_true, ↓reduceIte] at hsrc
      obtain ⟨hca, -⟩ := hsrc
      have hbelow := hmi.access hca
      have hlow := hmi.access_low hca
      exact load_ok L (fun k hk => ⟨by omega, by have := L.buf; omega⟩) fun _ => hal
    · exact ⟨by simp [Rv.vacantAccess, show (cfgOf t ctx c V).platform = ctx.platform from rfl, hdv],
        (fun e => by cases e), misaligned_ok fun _ => hal⟩
  -- the state the load leaves, but for its destination
  have key : ∃ s2 : State, [Instr.load o (reg d) (reg u) 0].foldl (sexec (cfgOf t ctx c V)) s =
      s2.set (reg d) (o.extend t.xlen n) ∧ s2.mem = s.mem ∧ s2.regs = s.regs ∧
      s2.events = deviceEvents ctx.platform
        (.vread A (ctx.dm.sizeOf k) (if k = .bool then (n : Int) else ctx.dm.convert k n) ::
          M.events) ∧ n < 2 ^ (8 * o.bytes) := by
    simp only [List.foldl_cons, List.foldl_nil, sexec]
    rw [haddr]
    unfold Rv.loadBytes
    rw [show (cfgOf t ctx c V).platform = ctx.platform from rfl, H.dm, ← hb]
    have hdb : deviceBits ctx.platform s.events.reverse A o.bytes =
        deviceBits ctx.platform M.events.reverse A o.bytes := by rw [hev, deviceBits_dev]
    split
    · next hdv =>
      simp only [hdv, ↓reduceIte] at hsrc
      subst hsrc
      dsimp only
      rw [hdb]
      have hvv := vread_val (dm := t.dataModel) (k := k)
        (n := deviceBits ctx.platform M.events.reverse A o.bytes)
        (by rw [← hb]; exact deviceBits_lt _ _ _ _)
      rw [← hb] at hvv
      refine ⟨_, rfl, rfl, rfl, ?_, deviceBits_lt _ _ _ _⟩
      rw [dev_read_in hdv, ← hvv, hev]
    · next hdv =>
      simp only [hdv, Bool.false_eq_true, ↓reduceIte] at hsrc
      obtain ⟨hca, rfl⟩ := hsrc
      have hbelow := hmi.access hca
      refine ⟨s, ?_, rfl, rfl, ?_, leValue_read_lt _ _ _⟩
      · rw [hmr.read (by have := L.buf; omega)]; rfl
      · rw [dev_read_out (by simpa using hdv), hev]
  obtain ⟨s2, hs1, hm2, hr2, he2, hn⟩ := key
  have hval := hext n hn
  have hlt : ofInt t.xlen (if k = .bool then (n : Int) else t.dataModel.convert k n) < 2 ^ t.xlen :=
    ofInt_lt _ _
  have hrg' := (hrg.of_regs hr2).set hd32 hdo hdg
    (v := .int (ofInt t.xlen (if k = .bool then (n : Int) else t.dataModel.convert k n)))
    (fun m e => by cases e; exact hlt) (fun e => absurd e (instrOk_dest_sp hok rfl))
  rw [bits_int hlt] at hrg'
  rw [hX, H.dm]
  refine sim_gen H hrel hc (fun k e => by cases e) (fun S => rfl) he (by simp [simple])
    hcl ?_ ?_ ?_ ?_ ?_ rfl ?_ <;> (try rw [hs1])
  · exact ⟨hmi.slots, hmi.below, hmi.auto, hmi.frames, hmi.low, hmi.autoLow, hmi.floor, hmi.fl⟩
  · intro y hy; rw [St.set_mem, hm2]; exact hmr y hy
  · rw [St.set_events, he2, H.dm]
  · rw [hval]; exact hrg'
  · simp only [Raw.Regs.set, show Stk.tp ≠ d from fun e => hdt e.symm, ↓reduceIte]
  · intro y _; rw [St.set_mem, hm2]

theorem instrOk_vst {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {u b : Nat}
    {ty : CType} {nx : Nat}
    (h : Emit.instrOk X dm B S en (.op (.vstore ty u b) nx) = true) :
    (Emit.vstOp X dm ty).isSome = true := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

/-- A volatile store (§6.7.3p7): to a device, the machine records the same
event; to an object, it writes the same bytes. -/
theorem sim_vstore (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {u b : Nat} {ty : CType}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op (.vstore ty u b) nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc trivial h
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  have hX := H.xlen
  obtain ⟨hu32, huo⟩ := instrOk_uses hok (u := u) (by simp [Allocate.Op.uses])
  obtain ⟨hb32, hbo⟩ := instrOk_uses hok (u := b) (by simp [Allocate.Op.uses])
  obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.1 (instrOk_vst hok)
  -- a pointer is written as the number of its address
  obtain ⟨k, hk0, hle, ho⟩ : ∃ k, Raw.volKind ty = some k ∧ t.dataModel.sizeOf k ≤ t.dataModel.sizeofPointer ∧
      Emit.stOp t.xlen t.dataModel (.int k) = some o := by
    obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.1 ho'
    split at h2
    · rename_i hle; exact ⟨k, h1, hle, h2⟩
    · cases h2
  have hbt : (ty = .int .bool) ↔ (k = .bool) := by
    cases ty <;> simp only [Raw.volKind] at hk0 <;> cases hk0 <;> simp
  simp only [Raw.Op.eval, view_low hu32, view_low hb32] at hv
  split at hv
  case isFalse => cases hv
  obtain ⟨w, M1, h1, h2⟩ := rbind_ok hv
  rw [show Raw.volatileWrite ctx ty = Raw.volatileStore ctx k by
    funext a v; simp only [Raw.volatileWrite, hk0]] at h1
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  simp only [Sel.Op.dest, Raw.setDest]
  rw [hX] at h1
  generalize hA : (R u).bits t.xlen = A at h1
  have hd := SelSim.dmok_all t ht
  have hb := st_int ho
  have hpos : 0 < o.bytes := hb ▸ sizeOf_pos hd k
  obtain ⟨n, hn, hal, hsrc⟩ := volatileStore_inv (by rw [H.dm]; exact hle) h1
  rw [H.dm, ← hb] at hsrc hal
  have hal := mod_of hpos hal
  have hnb : n < 2 ^ t.xlen := hrg.bnd b n hn
  have hget : s.get (reg b) = n := hrg.word hb32 hbo hn
  -- the conversion, and the register the machine stores
  have key : ∃ (pre : List Instr) (src : Reg) (y val : Nat),
      Emit.trOp t.xlen (Emit.envOf t ctx c) (.vstore ty u b) = pre ++ [.store o (reg u) src 0] ∧
      (∀ i ∈ pre, simple i = true) ∧ (∀ i ∈ pre, isMem i = false) ∧
      pre.foldl (sexec (cfgOf t ctx c V)) s = s.set Emit.t4 y ∧ (s.set Emit.t4 y).get src = val ∧
      t.dataModel.convert k (t.dataModel.convert k n) % (2 : Int) ^ (8 * o.bytes) =
        ((val % 2 ^ (8 * o.bytes) : Nat) : Int) := by
    by_cases hk : k = .bool
    · subst hk
      obtain rfl := hbt.2 rfl
      refine ⟨[.op .sltu Emit.t4 Emit.zero (reg b)], Emit.t4, if 0 < n then 1 else 0,
        if 0 < n then 1 else 0, ?_, by simp [simple], by simp [isMem], ?_,
        St.get_set_same t4_ne_zero, ?_⟩
      · simp only [Emit.trOp, show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho', ↓reduceIte]
        rfl
      · simp only [List.foldl_cons, List.foldl_nil, sexec, Rv.ROp.eval]
        rw [show s.get Emit.zero = 0 from rfl, hget]
      · rw [convert_bool, hb]
        by_cases h0 : n = 0
        · subst h0; rfl
        · simp only [show (n : Int) ≠ 0 by omega, show 0 < n by omega, ↓reduceIte]; rfl
    · refine ⟨[], reg b, s.get Emit.t4, n, ?_, by simp, by simp, ?_, ?_, ?_⟩
      · simp only [Emit.trOp, show (Emit.envOf t ctx c).dm = t.dataModel from rfl, ho']
        simp [show ty ≠ .int .bool from fun h => hk (hbt.1 h)]
      · simp only [List.foldl_nil]; rw [set_get_self s t4_ne_zero]
      · rw [set_get_self s t4_ne_zero]; exact hget
      · rw [hb, convert_convert_mod hk]; push_cast; rfl
  obtain ⟨pre, src, y, val, htr, hpre, hpreS, hfold0, hval, hcv⟩ := key
  have he := trInstr_op (X := t.xlen) (E := Emit.envOf t ctx c) (W := wb t) (ret := a.fd.ret)
    (fr := far t ctx c a.fd) (ft := Emit.fallsTo (Emit.orderOf a.fd.body) a.pc)
    (o := .vstore ty u b) (nx := nx) trivial (fun _ _ _ e => by cases e)
  rw [htr] at he
  have haddr : trunc (cfgOf t ctx c V).xlen (((s.set Emit.t4 y).get (reg u) : Int) + 0) = A := by
    rw [St.get_set_ne (reg_ne_t4 hu32 huo), hrg.regs u hu32 huo, hA, Int.add_zero]
    exact trunc_nat (by rw [← hA]; exact bits_lt _ _)
  have hfold : (pre ++ [Instr.store o (reg u) src 0]).foldl (sexec (cfgOf t ctx c V)) s =
      Rv.storeBytes (cfgOf t ctx c V) (s.set Emit.t4 y) A o.bytes val := by
    rw [List.foldl_append, hfold0]
    simp only [List.foldl_cons, List.foldl_nil, sexec]
    rw [haddr, hval]
  have hl : ∀ x ∈ pre ++ [Instr.store o (reg u) src 0], simple x = true := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hpre x hx
    · simp at hx; subst hx; rfl
  -- the state the store leaves
  have key2 : ∃ s2 : State, Rv.storeBytes (cfgOf t ctx c V) (s.set Emit.t4 y) A o.bytes val = s2 ∧
      MI ctx top S0 M' ∧ MR ctx FB M' s2 ∧ s2.events = deviceEvents ctx.platform M'.events ∧
      s2.regs = (s.set Emit.t4 y).regs ∧ M'.frames = M.frames ∧
      ∀ y', FB + room ctx ≤ y' → s2.mem y' = s.mem y' := by
    unfold Rv.storeBytes
    rw [show (cfgOf t ctx c V).platform = ctx.platform from rfl]
    split
    · next hdv =>
      simp only [hdv, ↓reduceIte] at hsrc
      subst hsrc
      refine ⟨_, rfl, ⟨hmi.slots, hmi.below, hmi.auto, hmi.frames, hmi.low, hmi.autoLow, hmi.floor, hmi.fl⟩,
        fun y' hy' => by rw [St.set_mem]; exact hmr y' hy', ?_, rfl, rfl,
        fun y' _ => by rw [St.set_mem]⟩
      show _ :: (s.set Emit.t4 y).events = _
      rw [dev_write_in hdv, St.set_events, hev, hcv]
    · next hdv =>
      simp only [hdv, Bool.false_eq_true, ↓reduceIte] at hsrc
      obtain ⟨hca, rfl⟩ := hsrc
      have hbelow := hmi.access hca
      have hbs : (t.dataModel.convert k (t.dataModel.convert k n) %
          (2 : Int) ^ (8 * o.bytes)).toNat = val % 2 ^ (8 * o.bytes) := by
        rw [hcv]; rfl
      rw [hbs]
      refine ⟨_, rfl, ⟨hmi.slots, hmi.below, hmi.auto, hmi.frames, hmi.low, hmi.autoLow, hmi.floor, hmi.fl⟩,
        (hmr.set _ _).write _ _, ?_, rfl, rfl, ?_⟩
      · show (s.set Emit.t4 y).events = _
        rw [St.set_events, hev, dev_write_out (by simpa using hdv)]
      · intro y' hy'
        have := L.buf
        rw [write_mem_out _ _ (by rw [safecc.C.Mem.leBytes_length]; omega), St.set_mem]
  have hcl : Clean (cfgOf t ctx c V) s (pre ++ [Instr.store o (reg u) src 0]) := by
    refine (clean_append _).2 ⟨clean_noMem _ _ hpreS, ?_⟩
    rw [hfold0]
    refine (clean_cons _).2 ⟨?_, clean_nil _ _⟩
    show accessOk (cfgOf t ctx c V) true
      (trunc (cfgOf t ctx c V).xlen (((s.set Emit.t4 y).get (reg u) : Int) + 0)) o.bytes
    rw [haddr]
    cases hdv : inDevice ctx.platform A o.bytes
    · simp only [hdv, Bool.false_eq_true, ↓reduceIte] at hsrc
      obtain ⟨hca, -⟩ := hsrc
      have hbelow := hmi.access hca
      have hlow := hmi.access_low hca
      exact store_ok L (fun k hk => ⟨by omega, by have := L.buf; omega⟩) fun _ => hal
    · exact ⟨by simp [Rv.vacantAccess, show (cfgOf t ctx c V).platform = ctx.platform from rfl, hdv],
        fun _ => by simp [Rv.romStore, show (cfgOf t ctx c V).platform = ctx.platform from rfl, hdv],
        misaligned_ok fun _ => hal⟩
  obtain ⟨s2, hs2, hmi', hmr', hev', hr2, hfr', hmem'⟩ := key2
  rw [hs2] at hfold
  refine sim_gen H hrel hc (fun k e => by cases e) (fun S => rfl) he hl hcl ?_ ?_ ?_ ?_ rfl hfr'
    ?_ <;> (try rw [hfold])
  · exact hmi'
  · exact hmr'
  · exact hev'
  · exact (hrg.set_t4 y).of_regs hr2
  · exact hmem'

end Volatile

/-! ## Every operation -/

section Op

open Emit (Linked)
open Stk (Activation)
open Sel (Op)

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

/-- An operation other than a call and a change of `tp`: the relation
holds after the machine runs its node. -/
theorem sim_op (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {o : Op} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.op o nx)) (hnc : FrameProof.NotCall o)
    (htp : ∀ d a k, o = .alui .add d a k → d ≠ Stk.tp)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  cases o with
  | load => exact sim_load H ht L hrel hc h
  | store => exact sim_store H ht L hrel hc h
  | vload => exact sim_vload H ht L hrel hc h
  | vstore => exact sim_vstore H ht L hrel hc h
  | _ =>
    exact sim_regop H hrel hc (fun _ _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e)
      (fun _ _ _ e => by cases e) (fun _ _ _ e => by cases e) hnc htp h

end Op

end safecc.Compiler.EmitProof
