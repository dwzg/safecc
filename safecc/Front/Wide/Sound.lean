-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Rep

/-!
# The verification conditions are sound

What `safecc.Front.Wide.Vc` says of an expression, a statement and a
function, the interpreter of the core language does (`ev_sound`,
`wp_sound`, `FnOk.calls`), up to the limits (`Run`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {ctx : Ctx Stmt}

/-! ## Objects -/

/-- The pointer an lvalue of the functions designates. -/
def lvPtr (env : Env) : Expr → Pointer
  | .var x => (env.lookup x).getD .null
  | .member (.var x) _ _ m =>
    let p := (env.lookup x).getD .null
    { p with addr := p.addr + if m = "lo" then 0 else 4 }
  | _ => .null

/-- The lvalue names an object of the functions. -/
def lvOk (σ : Store) : Expr → Prop
  | .var x => ∃ c, σ.lookup x = some c
  | .member (.var x) .struct tg m => tg = tag ∧ (m = "lo" ∨ m = "hi") ∧ ∃ a b, σ.lookup x = some (.l a b)
  | _ => False

theorem lvOk_read {σ : Store} {t : CType} {e : Expr} (h : (readV σ t e).1) : lvOk σ e := by
  unfold readV at h
  split at h
  · split at h <;> first | exact h.elim | exact ⟨_, by assumption⟩
  · split at h
    · split at h
      · exact ⟨h.2.1, .inl (by assumption), _, _, by assumption⟩
      · exact ⟨h.2.1, .inr h.2.2.1, _, _, by assumption⟩
    · exact h.elim
  · exact h.elim

theorem lvOk_write {σ : Store} {t : CType} {e : Expr} {v : HV} (h : (writeV σ t e v).1) : lvOk σ e := by
  unfold writeV at h
  split at h
  · obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 h.1
    exact ⟨c, hc⟩
  · split at h
    · split at h
      · exact ⟨h.2, .inl (by assumption), _, _, by assumption⟩
      · exact ⟨h.2.1, .inr h.2.2, _, _, by assumption⟩
    · exact h.elim
  · exact h.elim

section
variable (hT : TC ctx) {m0 : Mem} {fr : Nat} {env : Env} {σ : Store}
include hT

theorem lv_sound {m : Mem} (hm : Rep ctx m0 fr env σ m) {e : Expr} (h : lvOk σ e) :
    Run True (fun f => evalLv ctx env f e) m fun p m' => p = lvPtr env e ∧ m' = m := by
  have hvar : ∀ {x c}, σ.lookup x = some c → Run True (fun f => evalLv ctx env f (.var x)) m fun p m' =>
      p = (env.lookup x).getD .null ∧ m' = m := fun {x c} hx => by
    obtain ⟨p, hp, -⟩ := hm.cells.lookup hx
    refine Run.succ (d := fun _ => act (lookupVar ctx env x)) (fun f => by rw [evalLv]) ?_
    exact Run.act (.ok (by simp only [lookupVar, hp]; rfl) ⟨by rw [hp]; rfl, rfl⟩)
  unfold lvOk at h
  split at h
  · obtain ⟨c, hc⟩ := h
    exact hvar hc
  · rename_i x tg mem
    obtain ⟨rfl, hmem, a, b, hx⟩ := h
    obtain ⟨p, hp, id, al, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
    refine Run.succ (d := fun f => evalLv ctx env f (.var x) >>= fun p => act (memberPtr ctx p .struct tag mem))
      (fun f => by rw [evalLv]) ?_
    refine Run.andThen (hvar hx) ?_
    rintro _ _ ⟨rfl, rfl⟩
    have hsz : ctx.dm.sizeofPointer = 4 := by rw [hT.dm]; rfl
    have h7' : al.size = 8 := h7
    refine .ok (a := lvPtr env (.member (.var x) .struct tag mem)) ?_ ⟨rfl, rfl⟩
    simp only [lvPtr, hp, Option.getD_some, h1]
    rcases hmem with rfl | rfl
    · simp only [memberPtr, hT.lo, hsz, ite_true]
      rw [Nat.mod_eq_of_lt (by show al.base + 0 < 4294967296; omega)]; rfl
    · simp only [memberPtr, hT.hi, hsz, String.reduceEq, ite_false]
      rw [Nat.mod_eq_of_lt (by show al.base + 4 < 4294967296; omega)]; rfl
  · exact h.elim

omit hT in
theorem LL.words {a b : Option Nat} {bs : List MemByte} (h : CellR (.l a b) bs) :
    OW a ((bs.drop 0).take 4) ∧ OW b ((bs.drop 4).take 4) ∧ bs.length = 8 := by
  obtain ⟨x, y, rfl, h1, h2⟩ := h
  have := h1.1; have := h2.1
  refine ⟨?_, ?_, by simp [*]⟩
  · rw [List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact h1
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      List.take_of_length_le (by omega)]
    exact h2

/-- A read gives the value `readV`. -/
theorem read_sound {m : Mem} (hm : Rep ctx m0 fr env σ m) {t : CType} {e : Expr} (h : (readV σ t e).1) :
    ∃ v, loadVal ctx t (lvPtr env e) m = .ok (v, m) ∧ HR (readV σ t e).2 v := by
  have hsU : sizeAlign ctx.dm ctx.tenv U = some (4, 4) := hT.cell_size (.u none)
  have hsI : sizeAlign ctx.dm ctx.tenv I = some (4, 4) := hT.cell_size (.i none)
  unfold readV at h ⊢
  split at h
  · rename_i x
    split at h
    · rename_i n hx
      cases h
      obtain ⟨p, hp, id, a, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
      have hl := load_in (o := 0) (n := 4) (al := 4) h3 h4 h5 (by rw [h7]; simp [Cell.size]) (by simpa [Cell.size] using h8)
      simp only [Nat.add_zero, List.drop_zero, List.take_of_length_le (show a.bytes.length ≤ 4 from Nat.le_of_eq h10.length)] at hl
      simp only [lvPtr, hp, Option.getD_some]
      exact ⟨_, (loadVal_bytes hsU hl).trans (decodeVal_uint hT.dm (h10.2 n rfl) m), rfl, (h10.2 n rfl).lt⟩
    · rename_i z hx
      cases h
      obtain ⟨p, hp, id, a, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
      have hl := load_in (o := 0) (n := 4) (al := 4) h3 h4 h5 (by rw [h7]; simp [Cell.size]) (by simpa [Cell.size] using h8)
      simp only [Nat.add_zero, List.drop_zero, List.take_of_length_le (show a.bytes.length ≤ 4 from Nat.le_of_eq h10.length)] at hl
      simp only [lvPtr, hp, Option.getD_some]
      obtain ⟨k1, k2⟩ := h10.2 z rfl
      exact ⟨_, (loadVal_bytes hsI hl).trans (decodeVal_int hT.dm k1 k2 m), rfl, k1⟩
    · rename_i u w hx
      cases h
      obtain ⟨p, hp, id, a, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
      have hl := load_in (o := 0) (n := 8) (al := 8) h3 h4 h5 (by rw [h7]; simp [Cell.size]) (by simpa [Cell.size] using h8)
      simp only [Nat.add_zero, List.drop_zero, List.take_of_length_le (show a.bytes.length ≤ 8 from Nat.le_of_eq h10.length)] at hl
      simp only [lvPtr, hp, Option.getD_some]
      obtain ⟨x, y, e, k1, k2⟩ := h10
      exact ⟨_, (loadVal_bytes hT.size hl).trans (decodeVal_S _ m), _, rfl, x, y, e, k1.2 _ rfl, k2.2 _ rfl⟩
    · exact h.elim
  · rename_i x tg mem
    split at h
    · rename_i u w hx
      obtain ⟨p, hp, id, a, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
      have h7 : a.size = 8 := h7
      have h8 : a.base % 8 = 0 := h8
      obtain ⟨w1, w2, -⟩ := LL.words h10
      simp only [lvPtr, hp, Option.getD_some]
      split at h
      · rename_i hlo
        obtain ⟨rfl, -, hs⟩ := h
        obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 hs
        have hl := load_in (o := 0) (n := 4) (al := 4) h3 h4 h5 (by omega) (by omega)
        simp only [hlo, ite_true]
        exact ⟨_, (loadVal_bytes hsU hl).trans (decodeVal_uint hT.dm (w1.2 n rfl) m), rfl, (w1.2 n rfl).lt⟩
      · rename_i hlo
        obtain ⟨rfl, -, -, hs⟩ := h
        obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 hs
        have hl := load_in (o := 4) (n := 4) (al := 4) h3 h4 h5 (by omega) (by omega)
        simp only [hlo, ite_false]
        exact ⟨_, (loadVal_bytes hsU hl).trans (decodeVal_uint hT.dm (w2.2 n rfl) m), rfl, (w2.2 n rfl).lt⟩
    · exact h.elim
  · exact h.elim

omit hT in
theorem writeAt_all {l bs : List MemByte} (h : l.length = bs.length) : Mem.writeAt l 0 bs = bs := by
  simp [Mem.writeAt, ← h]

/-- A store gives the objects `writeV`. -/
theorem write_sound {m : Mem} (hm : Rep ctx m0 fr env σ m) {t : CType} {l : Expr} {h : HV} {v : Value}
    (hw : (writeV σ t l h).1) (hv : HA h v) :
    ∃ m', storeVal ctx t (lvPtr env l) v m = .ok ((), m') ∧ Rep ctx m0 fr env (writeV σ t l h).2 m' := by
  have hsU : sizeAlign ctx.dm ctx.tenv U = some (4, 4) := hT.cell_size (.u none)
  obtain ⟨bs, he, hr⟩ := hv.encode hT m
  unfold writeV at hw ⊢
  split at hw
  · rename_i x
    obtain ⟨hty, rfl⟩ := hw
    obtain ⟨c, hx, hct⟩ := Option.map_eq_some_iff.1 hty
    have hsz : c.size = h.cell.size := by
      cases c <;> cases h <;> first | rfl | (simp [Cell.ty, HV.ty, U, I, S] at hct)
    obtain ⟨p, hp, id, a, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
    have hs := store_in (o := 0) (al := c.size) (bs := bs) h3 h4 h5 h6
      (by rw [h7, hr.length, hsz]; omega) (by simpa using h8)
    rw [writeAt_all (by rw [h10.length, hr.length, hsz])] at hs
    simp only [Nat.add_zero] at hs
    refine ⟨_, ?_, hm.store (bs := bs) hx hp rfl h2 h3 ?_⟩
    · simp only [lvPtr, hp, Option.getD_some]
      refine storeVal_bytes (al := c.size) ?_ he hs
      have := hT.cell_size c
      rw [hct] at this
      rw [this, hsz]
    · refine ⟨id, { a with bytes := bs }, rfl, h2, ?_, h4, h5, h6, h7.trans hsz, hsz ▸ h8, h9, hr⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h3).1
  · rename_i x tg mem n
    have hr : OW (some n) bs := hr
    split at hw
    · rename_i u w hx
      obtain ⟨p, hp, id, a, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm.cells.lookup hx
      have h7 : a.size = 8 := h7
      have h8 : a.base % 8 = 0 := h8
      have h1b := hr.1
      obtain ⟨y, z, hyz, k1, k2⟩ := h10
      have l1 := k1.1; have l2 := k2.1
      have hself : ∀ bs', (m.allocs.set id { a with bytes := bs' })[id]? = some { a with bytes := bs' } :=
        fun bs' => List.getElem?_set_self (List.getElem?_eq_some_iff.1 h3).1
      split at hw
      · rename_i hlo
        obtain ⟨rfl, -⟩ := hw
        have hs := store_in (o := 0) (al := 4) (bs := bs) h3 h4 h5 h6 (by omega) (by omega)
        rw [ite_eq_left hlo]
        refine ⟨_, ?_, hm.store (bs := Mem.writeAt a.bytes 0 bs) hx hp rfl h2 h3 ?_⟩
        · simp only [lvPtr, hp, Option.getD_some, hlo, ite_true]
          exact storeVal_bytes hsU he hs
        · refine ⟨id, { a with bytes := Mem.writeAt a.bytes 0 bs }, rfl, h2, hself _, h4, h5, h6, h7, h8, h9, bs, z, ?_, hr, k2⟩
          simp only [Mem.writeAt, hyz, h1b, List.take_zero, List.nil_append, Nat.zero_add]
          rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      · rename_i hlo
        obtain ⟨rfl, -, -⟩ := hw
        have hs := store_in (o := 4) (al := 4) (bs := bs) h3 h4 h5 h6 (by omega) (by omega)
        rw [ite_eq_right hlo]
        refine ⟨_, ?_, hm.store (bs := Mem.writeAt a.bytes 4 bs) hx hp rfl h2 h3 ?_⟩
        · simp only [lvPtr, hp, Option.getD_some, hlo, ite_false]
          exact storeVal_bytes hsU he hs
        · refine ⟨id, { a with bytes := Mem.writeAt a.bytes 4 bs }, rfl, h2, hself _, h4, h5, h6, h7, h8, h9, y, bs, ?_, k1, hr⟩
          simp only [Mem.writeAt, hyz, h1b]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
            List.drop_of_length_le (by simp [l1, l2]), List.append_nil]
    · exact hw.elim
  · exact hw.elim

omit hT in
theorem lookup_set {σ : Store} {x : Ident} {c d : Cell} (h : σ.lookup x = some c) :
    (Store.set σ x d).lookup x = some d := by
  induction σ with
  | nil => simp at h
  | cons e σ ih =>
    obtain ⟨y, e⟩ := e
    by_cases hx : x = y
    · subst hx; simp [Store.set]
    · have : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, this] at h
      simp only [Store.set, this, Bool.false_eq_true, ite_false, List.lookup_cons]
      exact ih h

omit hT in
/-- What is stored is read. -/
theorem write_read {σ : Store} {t : CType} {l : Expr} {h : HV} (hw : (writeV σ t l h).1) :
    (readV (writeV σ t l h).2 t l).1 ∧ (readV (writeV σ t l h).2 t l).2 = h := by
  unfold writeV at hw ⊢
  split at hw
  · rename_i x
    obtain ⟨hty, rfl⟩ := hw
    obtain ⟨c, hx, -⟩ := Option.map_eq_some_iff.1 hty
    simp only [readV, lookup_set hx]
    cases h <;> exact ⟨rfl, rfl⟩
  · rename_i x tg mem n
    split at hw
    · rename_i u w hx
      split at hw
      · rename_i hlo
        obtain ⟨rfl, rfl⟩ := hw
        simp [readV, lookup_set hx, hlo]
      · rename_i hlo
        obtain ⟨rfl, rfl, rfl⟩ := hw
        simp [readV, lookup_set hx]
    · exact hw.elim
  · exact hw.elim

end

/-! ## Operators -/

/-- A number has the kind of its type. -/
def HV.int : HV → Int
  | .u n => n
  | .i z => z
  | _ => 0

theorem truth_sound {h : HV} {v : Value} (hr : HR h v) (hn : h.num) (m : Mem) :
    truth v m = .ok (decide h.truth, m) := by
  cases h with
  | l => exact hn.elim
  | u n =>
    obtain ⟨rfl, -⟩ := hr
    simp [truth, HV.truth, pure, StateT.pure, Except.pure, bne, BEq.beq]
  | i z =>
    obtain ⟨rfl, -⟩ := hr
    simp [truth, HV.truth, pure, StateT.pure, Except.pure, bne, BEq.beq]

theorem ofProp_HR (p : Prop) [Decidable p] : HR (ofProp p) (intVal (decide p)) := by
  refine ⟨?_, ?_⟩
  · unfold intVal; by_cases h : p <;> simp [h]
  · show inI32 (if p then 1 else 0)
    unfold inI32; split <;> omega

theorem bin_left {op : DataModel.ArithOp} {k : IntKind} {a b : HV} {v : Value} (hr : HR a v)
    (h : (HV.bin op k a b).1) (m : Mem) : asIntOf k v m = .ok (a.int, m) := by
  unfold HV.bin at h
  split at h
  · split at h <;> (obtain ⟨rfl, -⟩ := h; rw [hr.1]; rfl)
  · obtain ⟨rfl, -⟩ := h; rw [hr.1]; rfl
  · obtain ⟨rfl, -⟩ := h; rw [hr.1]; rfl
  · exact h.elim

theorem cmp_left {op : DataModel.CmpOp} {k : IntKind} {a b : HV} {v : Value} (hr : HR a v)
    (h : (HV.cmp op k a b).1) (m : Mem) : asIntOf k v m = .ok (a.int, m) := by
  unfold HV.cmp at h
  split at h
  · cases h; rw [hr.1]; rfl
  · cases h; rw [hr.1]; rfl
  · exact h.elim

theorem width_uint : DataModel.ilp32.width .uint = 32 := rfl
theorem width_int : DataModel.ilp32.width .int = 32 := rfl

theorem inRange_int (z : Int) : DataModel.ilp32.inRange .int z ↔ inI32 z := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned, width_int, inI32,
    ite_true]
  omega

theorem inRange_uint (z : Int) : DataModel.ilp32.inRange .uint z ↔ 0 ≤ z ∧ z < 4294967296 := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned, width_uint,
    Bool.false_eq_true, ite_false]
  omega

theorem opU_sound {op : DataModel.ArithOp} {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : (opU op a b).1) : DataModel.ilp32.arith op .uint a b = .ok ((opU op a b).2 : Int) ∧
      (opU op a b).2 < 4294967296 := by
  have hwr : ∀ x : Int, DataModel.ilp32.wrapOrOverflow .uint x = .ok (x % 4294967296) := fun x => by
    unfold DataModel.wrapOrOverflow
    simp only [DataModel.isSigned, Bool.false_eq_true, ite_false, convU]
  have hbit : ∀ x y : Nat, x < 4294967296 → DataModel.ilp32.toBits .uint x = BitVec.ofNat 32 x :=
    fun x _ _ => BitVec.ofInt_natCast ..
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  cases op <;> simp only [opU] at h ⊢ <;> try exact h.elim
  · exact ⟨by simp only [DataModel.arith, hwr]; congr 1, by omega⟩
  · refine ⟨?_, by omega⟩
    simp only [DataModel.arith, hwr]; congr 1; omega
  · exact ⟨by simp only [DataModel.arith, hwr]; congr 1, Nat.mod_lt _ (by decide)⟩
  · have hle := Nat.div_le_self a b
    refine ⟨?_, by omega⟩
    have hr : DataModel.ilp32.inRange .uint ((a : Int).tdiv b) := (inRange_uint _).2 (by
      rw [← Int.ofNat_tdiv]; exact ⟨Int.natCast_nonneg _, by
        have h' : a / b < 4294967296 := by omega
        have := Int.ofNat_lt.2 h'
        simpa using this⟩)
    simp only [DataModel.arith, hr, decide_true, ite_true]
    rw [ite_eq_right (by omega), Int.ofNat_tdiv]
  · have hle := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    refine ⟨?_, by omega⟩
    have hle := Nat.div_le_self a b
    have hr : DataModel.ilp32.inRange .uint ((a : Int).tdiv b) := (inRange_uint _).2 (by
      rw [← Int.ofNat_tdiv]; exact ⟨Int.natCast_nonneg _, by
        have h' : a / b < 4294967296 := by omega
        have := Int.ofNat_lt.2 h'
        simpa using this⟩)
    simp only [DataModel.arith, hr, decide_true, ite_true]
    rw [ite_eq_right (by omega), Int.ofNat_tmod]
  · refine ⟨?_, by have := Nat.and_le_left (n := a) (m := b); omega⟩
    simp only [DataModel.arith, hbit a 0 ha, hbit b 0 hb, DataModel.ofBits, DataModel.isSigned, Bool.false_eq_true,
      ite_false]
    show Except.ok (((BitVec.ofNat 32 a &&& BitVec.ofNat 32 b).toNat : Nat) : Int) = _
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, e32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · refine ⟨?_, by have := Nat.or_lt_two_pow (x := a) (y := b) (n := 32) (by omega) (by omega); omega⟩
    simp only [DataModel.arith, hbit a 0 ha, hbit b 0 hb, DataModel.ofBits, DataModel.isSigned, Bool.false_eq_true,
      ite_false]
    show Except.ok (((BitVec.ofNat 32 a ||| BitVec.ofNat 32 b).toNat : Nat) : Int) = _
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat, e32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · refine ⟨?_, by have := Nat.xor_lt_two_pow (x := a) (y := b) (n := 32) (by omega) (by omega); omega⟩
    simp only [DataModel.arith, hbit a 0 ha, hbit b 0 hb, DataModel.ofBits, DataModel.isSigned, Bool.false_eq_true,
      ite_false]
    show Except.ok (((BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b).toNat : Nat) : Int) = _
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, e32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem shU_sound {op : DataModel.ArithOp} {a s : Nat} (ha : a < 4294967296) (h : (shU op a s).1) :
    DataModel.ilp32.arith op .uint a s = .ok ((shU op a s).2 : Int) ∧ (shU op a s).2 < 4294967296 ∧
      op.isShift = true := by
  have hs : s < 32 → ¬ ((s : Int) < 0 ∨ ((DataModel.ilp32.width .uint : Nat) : Int) ≤ s) := fun h => by
    rw [width_uint]; omega
  cases op <;> simp only [shU] at h ⊢ <;> try exact h.elim
  all_goals replace hs := hs h
  · refine ⟨?_, Nat.mod_lt _ (by decide), rfl⟩
    simp only [DataModel.arith, hs, DataModel.isSigned, Bool.false_eq_true, ite_false, convU]
    congr 1
  · refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha, rfl⟩
    simp only [DataModel.arith, hs, ite_false]
    congr 1

theorem bin_sound (hd : ctx.dm = .ilp32) {op : DataModel.ArithOp} {k : IntKind} {a b : HV} {v w : Value}
    (ha : HR a v) (hb : HR b w) (h : (HV.bin op k a b).1) (m : Mem) :
    ∃ r, binopVal ctx op k a.int w m = .ok (r, m) ∧ HR (HV.bin op k a b).2 r := by
  unfold HV.bin at h ⊢
  split at h
  · rename_i x y
    split at h
    · rename_i hs
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2, -⟩ := shU_sound ha.2 h
      simp only [hs, ite_true]
      refine ⟨_, ?_, rfl, h2⟩
      rw [hb.1]
      simp only [binopVal, hs, ite_true, asPromInt, hd, HV.int, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure, h1, liftUB]
    · rename_i hs
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := opU_sound ha.2 hb.2 h
      simp only [hs, Bool.false_eq_true, ite_false]
      refine ⟨_, ?_, rfl, h2⟩
      rw [hb.1]
      simp only [binopVal, hs, Bool.false_eq_true, ite_false, asIntOf, ite_true, hd, HV.int, bind, StateT.bind,
        Except.bind, pure, StateT.pure, Except.pure, h1, liftUB]
  · rename_i x s
    obtain ⟨rfl, h0, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := shU_sound ha.2 h
    refine ⟨_, ?_, rfl, h2⟩
    rw [Int.toNat_of_nonneg h0] at h1
    rw [hb.1]
    simp only [binopVal, h3, ite_true, asPromInt, hd, HV.int, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, h1, liftUB]
  · rename_i x y
    obtain ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, rfl⟩⟩ := h
    · refine ⟨.int .int (x - y), ?_, rfl, h⟩
      rw [hb.1]
      simp [binopVal, DataModel.ArithOp.isShift, asIntOf, hd, HV.int, bind, StateT.bind, Except.bind, pure,
        StateT.pure, Except.pure, DataModel.arith, DataModel.wrapOrOverflow, DataModel.isSigned,
        (inRange_int _).2 h, liftUB]
    · refine ⟨.int .int x, ?_, rfl, ha.2⟩
      rw [hb.1]
      simp [binopVal, DataModel.ArithOp.isShift, asIntOf, hd, HV.int, bind, StateT.bind, Except.bind, pure,
        StateT.pure, Except.pure, DataModel.arith, (inRange_int _).2 ha.2, liftUB]
  · exact h.elim

theorem cmp_sound {op : DataModel.CmpOp} {k : IntKind} {a b : HV} {v w : Value} (ha : HR a v) (hb : HR b w)
    (h : (HV.cmp op k a b).1) (m : Mem) :
    ∃ r, cmpVal op k a.int w m = .ok (r, m) ∧ HR (HV.cmp op k a b).2 r := by
  have key : ∀ (p : Prop) [Decidable p] (x y : Int), DataModel.cmpBool op x y = decide p →
      HR (ofProp p) (.int .int (DataModel.cmp op x y)) := fun p _ x y h => by
    have := ofProp_HR p
    simpa [DataModel.cmp, h, intVal] using this
  unfold HV.cmp at h ⊢
  split at h
  · rename_i x y
    cases h
    refine ⟨.int .int (DataModel.cmp op x y), by rw [hb.1]; rfl, ?_⟩
    cases op <;> exact key _ _ _ (decide_eq_decide.2 (by omega))
  · rename_i x y
    cases h
    refine ⟨.int .int (DataModel.cmp op x y), by rw [hb.1]; rfl, ?_⟩
    cases op <;> exact key _ _ _ rfl
  · exact h.elim

theorem cast_sound (hd : ctx.dm = .ilp32) {t : CType} {a : HV} {v : Value} (ha : HR a v) (h : (HV.cast t a).1)
    (m : Mem) : ∃ r, castVal ctx t v m = .ok (r, m) ∧ HR (HV.cast t a).2 r := by
  unfold HV.cast at h ⊢
  split at h
  · cases h
    rw [ha.1]
    refine ⟨_, rfl, ?_, by omega⟩
    rw [hd, convU]; congr 1; omega
  · cases h
    have := ha.2
    rw [ha.1]
    refine ⟨_, rfl, ?_, ha.2⟩
    rw [hd, convU]; congr 1; omega
  · exact h.elim

theorem un_sound (hd : ctx.dm = .ilp32) {op : UnOp} {k : IntKind} {a : HV} {v : Value} (ha : HR a v)
    (h : (HV.un op k a).1) (m : Mem) : ∃ r, unopVal ctx op k v m = .ok (r, m) ∧ HR (HV.un op k a).2 r := by
  unfold HV.un at h ⊢
  split at h
  · rename_i n
    obtain ⟨rfl, rfl⟩ := h
    have hn := ha.2
    rw [ha.1]
    refine ⟨.int .uint (ctx.dm.bnot .uint n), rfl, ?_, by omega⟩
    congr 1
    rw [hd]
    simp only [DataModel.bnot, DataModel.ofBits, DataModel.isSigned, Bool.false_eq_true, ite_false]
    show (((~~~(BitVec.ofInt 32 (n : Int))).toNat : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_not, BitVec.toNat_ofNat, show (2 : Nat) ^ 32 = 4294967296 by decide,
      Nat.mod_eq_of_lt hn]
  · exact h.elim

/-! ## Expressions -/

/-- The values of the arguments of a call. -/
def HAs : List HV → List Value → Prop
  | [], [] => True
  | h :: hs, v :: vs => HA h v ∧ HAs hs vs
  | _, _ => False

/-- The function `g` of the program does what `s` says: a call, with
enough fuel, gives the value and leaves dead objects, or stops at a
limit. -/
def Calls (ctx : Ctx Stmt) (g : Ident) (s : HFn) : Prop :=
  ∃ p, ctx.funPtrs.lookup g = some p ∧ ∀ hs vs, s.pre hs → HAs hs vs → ∀ m, Fp.Base ctx m →
    Run True (fun f => callFun ctx f s.ty (.ptr p) vs) m fun r m' => HR (s.val hs) r ∧ Dead m m'

section
variable (hT : TC ctx) {F : Fns} (hF : ∀ g s, F g = some s → Calls ctx g s)
variable {m0 : Mem} (hb : Fp.Base ctx m0) {fr : Nat}

theorem Rep.toBase (hb : Fp.Base ctx m0) {env : Env} {σ : Store} {m : Mem} (h : Rep ctx m0 fr env σ m) :
    Fp.Base ctx m where
  limit := h.limit ▸ hb.limit
  funs c p hp := by
    obtain ⟨id, a, h1, h2, h3⟩ := hb.funs c p hp
    exact ⟨id, a, h1, (h.old id (List.getElem?_eq_some_iff.1 h2).1).trans h2, h3⟩

include hT hF hb

mutual
/-- An expression has the value `ev`, if `ok` holds. -/
theorem ev_sound : ∀ (e : Expr) {env : Env} {σ : Store} {m : Mem}, Rep ctx m0 fr env σ m → ok F σ e →
    Run True (fun f => evalRv ctx env f e) m fun r m' => HR (ev F σ e) r ∧ Rep ctx m0 fr env σ m'
  | .intConst k v, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun _ => act (constVal ctx k v)) (fun f => by rw [evalRv]) (Run.act ?_)
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine .ok (a := .int .uint v) (by simp only [constVal, hT.dm, (inRange_uint v).2 h]; rfl) ⟨⟨?_, ?_⟩, hm⟩
      · congr 1; omega
      · omega
    · exact .ok (a := .int .int v) (by simp only [constVal, hT.dm, (inRange_int v).2 h]; rfl) ⟨⟨rfl, h⟩, hm⟩
  | .load t e, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalLv ctx env f e >>= fun p => act (loadVal ctx t p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (lv_sound hT hm (lvOk_read h)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨v, h1, h2⟩ := read_sound hT hm h
    exact .ok h1 ⟨by simpa only [ev] using h2, hm⟩
  | .unop op k a, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v => act (unopVal ctx op k v))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ev_sound a hm h.1) ?_
    rintro v m1 ⟨hr, hm1⟩
    obtain ⟨r, h1, h2⟩ := un_sound hT.dm hr h.2 m1
    exact .ok h1 ⟨by simpa only [ev] using h2, hm1⟩
  | .lnot a, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v => act (lnotVal v))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ev_sound a hm h.1) ?_
    rintro v m1 ⟨hr, hm1⟩
    refine .ok (a := intVal (decide (¬ (ev F σ a).truth))) ?_ ⟨by simp only [ev]; exact ofProp_HR _, hm1⟩
    simp only [lnotVal, bind, StateT.bind, Except.bind, truth_sound hr h.2 m1, pure, StateT.pure, Except.pure]
    by_cases ht : (ev F σ a).truth <;> simp [ht]
  | .binop op k a b, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (asIntOf k v1) >>= fun x =>
      evalRv ctx env f b >>= fun v2 => act (binopVal ctx op k x v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro v m1 ⟨ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = (ev F σ a).int ∧ m' = m1)
      (.ok (bin_left ha h.2.2 m1) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.andThen (ev_sound b hm1 h.2.1) ?_
    rintro w m2 ⟨hb', hm2⟩
    obtain ⟨r, h1, h2⟩ := bin_sound hT.dm ha hb' h.2.2 m2
    exact .ok h1 ⟨by simpa only [ev] using h2, hm2⟩
  | .cmp op k a b, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (asIntOf k v1) >>= fun x =>
      evalRv ctx env f b >>= fun v2 => act (cmpVal op k x v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro v m1 ⟨ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = (ev F σ a).int ∧ m' = m1)
      (.ok (cmp_left ha h.2.2 m1) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.andThen (ev_sound b hm1 h.2.1) ?_
    rintro w m2 ⟨hb', hm2⟩
    obtain ⟨r, h1, h2⟩ := cmp_sound ha hb' h.2.2 m2
    exact .ok h1 ⟨by simpa only [ev] using h2, hm2⟩
  | .cast s t a, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v => act (castVal ctx t v))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ev_sound a hm h.1) ?_
    rintro v m1 ⟨hr, hm1⟩
    obtain ⟨r, h1, h2⟩ := cast_sound hT.dm hr h.2 m1
    exact .ok h1 ⟨by simpa only [ev] using h2, hm1⟩
  | .logAnd a b, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (truth v1) >>= fun c =>
      if c then evalRv ctx env f b >>= fun v2 => act (truthVal v2) else pure (intVal false))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro v m1 ⟨ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F σ a).truth ∧ m' = m1)
      (.ok (truth_sound ha h.2.1 m1) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [ev]
    by_cases ht : (ev F σ a).truth
    · simp only [ht, decide_true, ite_true, true_and]
      refine Run.andThen (ev_sound b hm1 (h.2.2 ht).1) ?_
      rintro w m2 ⟨hb', hm2⟩
      refine .ok (a := intVal (decide (ev F σ b).truth)) ?_ ⟨ofProp_HR _, hm2⟩
      simp only [truthVal, bind, StateT.bind, Except.bind, truth_sound hb' (h.2.2 ht).2 m2, pure,
        StateT.pure, Except.pure]
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false, false_and]
      exact Run.pure ⟨ofProp_HR False, hm1⟩
  | .logOr a b, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f a >>= fun v1 => act (truth v1) >>= fun c =>
      if c then pure (intVal true) else evalRv ctx env f b >>= fun v2 => act (truthVal v2))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound a hm h.1) ?_
    rintro v m1 ⟨ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F σ a).truth ∧ m' = m1)
      (.ok (truth_sound ha h.2.1 m1) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [ev]
    by_cases ht : (ev F σ a).truth
    · simp only [ht, decide_true, ite_true, true_or]
      exact Run.pure ⟨ofProp_HR True, hm1⟩
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false, false_or]
      refine Run.andThen (ev_sound b hm1 (h.2.2 ht).1) ?_
      rintro w m2 ⟨hb', hm2⟩
      refine .ok (a := intVal (decide (ev F σ b).truth)) ?_ ⟨ofProp_HR _, hm2⟩
      simp only [truthVal, bind, StateT.bind, Except.bind, truth_sound hb' (h.2.2 ht).2 m2, pure,
        StateT.pure, Except.pure]
  | .cond c a b, env, σ, m, hm, h => by
    simp only [ok] at h
    refine Run.succ (d := fun f => evalRv ctx env f c >>= fun v => act (truth v) >>= fun t =>
      evalRv ctx env f (if t then a else b)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ev_sound c hm h.1) ?_
    rintro v m1 ⟨ha, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F σ c).truth ∧ m' = m1)
      (.ok (truth_sound ha h.2.1 m1) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [ev, sel_eq]
    by_cases ht : (ev F σ c).truth
    · simp only [ht, decide_true, ite_true]
      exact ev_sound a hm1 (h.2.2.1 ht)
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      exact ev_sound b hm1 (h.2.2.2 ht)
  | .call t f args, env, σ, m, hm, h => by
    cases f with
    | funcAddr g =>
      simp only [ok] at h
      cases hs : F g with
      | none => rw [hs] at h; exact h.elim
      | some s =>
        rw [hs] at h
        obtain ⟨rfl, h1, h2⟩ := h
        obtain ⟨p, hp, hc⟩ := hF g s hs
        refine Run.succ (d := fun f => evalRv ctx env f (.funcAddr g) >>= fun fv =>
          evalArgs ctx env f args >>= fun vs => callFun ctx f s.ty fv vs) (fun f => by rw [evalRv]) ?_
        refine Run.bind (P := fun v m' => v = .ptr p ∧ m' = m) ?_ ?_
        · exact Run.succ (d := fun _ => act (funcVal ctx g)) (fun f => by rw [evalRv])
            (Run.act (.ok (by simp only [funcVal, hp]; rfl) ⟨rfl, rfl⟩))
        rintro _ _ ⟨rfl, rfl⟩
        refine Run.bind (evs_sound args hm h1) ?_
        rintro vs m1 ⟨hg, hm1⟩
        refine (hc _ vs h2 hg m1 (hm1.toBase hb)).mono ?_
        rintro r m2 ⟨k1, k2⟩
        exact ⟨by simpa only [ev, hs] using k1, hm1.dead k2⟩
    | _ => simp only [ok] at h
  | .nullPtr _, _, _, _, _, h | .var _, _, _, _, _, h | .deref _, _, _, _, _, h | .member .., _, _, _, _, h
  | .decay _, _, _, _, _, h | .funcAddr _, _, _, _, _, h | .addrOf _, _, _, _, _, h | .ptrCmp .., _, _, _, _, h
  | .ptrAdd .., _, _, _, _, h | .ptrDiff .., _, _, _, _, h | .assign .., _, _, _, _, h
  | .assignOp .., _, _, _, _, h
  | .ptrAssignAdd .., _, _, _, _, h | .vload .., _, _, _, _, h | .vstore .., _, _, _, _, h
  | .comma .., _, _, _, _, h => by simp only [ok] at h
theorem evs_sound : ∀ (es : List Expr) {env : Env} {σ : Store} {m : Mem}, Rep ctx m0 fr env σ m →
    oks F σ es → Run True (fun f => evalArgs ctx env f es) m fun rs m' =>
      HAs (evs F σ es) rs ∧ Rep ctx m0 fr env σ m'
  | [], env, σ, m, hm, _ =>
    Run.succ (d := fun _ => pure []) (fun f => by rw [evalArgs]) (Run.pure ⟨by simp [evs, HAs], hm⟩)
  | e :: es, env, σ, m, hm, h => by
    simp only [oks] at h
    refine Run.succ (d := fun f => evalRv ctx env f e >>= fun v => evalArgs ctx env f es >>= fun vs =>
      pure (v :: vs)) (fun f => by rw [evalArgs]) ?_
    refine Run.bind (ev_sound e hm h.1) ?_
    rintro v m1 ⟨hg, hm1⟩
    refine Run.bind (evs_sound es hm1 h.2) ?_
    rintro vs m2 ⟨hg', hm2⟩
    exact Run.pure ⟨by simp only [evs, HAs]; exact ⟨hg.toHA, hg'⟩, hm2⟩
end

/-! ## Statements -/

/-- What an assignment does. -/
theorem wpX_sound : ∀ (e : Expr) {env : Env} {σ : Store} {m : Mem} {Q : Store → Prop},
    Rep ctx m0 fr env σ m → wpX F σ Q e →
    Run True (fun f => evalRv ctx env f e) m fun _ m' => ∃ σ', Rep ctx m0 fr env σ' m' ∧ Q σ'
  | .assign t l r, env, σ, m, Q, hm, h => by
    simp only [wpX] at h
    obtain ⟨h1, h2, hQ⟩ := h
    refine Run.succ (d := fun f => evalLv ctx env f l >>= fun p => evalRv ctx env f r >>= fun v =>
      act (assignVal ctx t p v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (lv_sound hT hm (lvOk_write h2)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.andThen (ev_sound hT hF hb r hm h1) ?_
    rintro v m1 ⟨hv, hm1⟩
    obtain ⟨m2, e1, e2⟩ := write_sound hT hm1 h2 hv.toHA
    obtain ⟨k1, k2⟩ := write_read h2
    obtain ⟨w, e3, -⟩ := read_sound hT e2 k1
    exact .ok (a := w) (by simp only [assignVal, bind, StateT.bind, Except.bind, e1, e3]) ⟨_, e2, hQ⟩
  | .assignOp lk op ck post l r, env, σ, m, Q, hm, h => by
    simp only [wpX] at h
    obtain ⟨rfl, h1, h2, h3, h4, hQ⟩ := h
    refine Run.succ (d := fun f => evalLv ctx env f l >>= fun p => evalRv ctx env f r >>= fun v =>
      act (loadVal ctx (.int lk) p) >>= fun o => act (assignOpVal ctx lk op lk post p o v))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (lv_sound hT hm (lvOk_write h4)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.bind (ev_sound hT hF hb r hm h1) ?_
    rintro v m1 ⟨hv, hm1⟩
    obtain ⟨w, e1, e2⟩ := read_sound hT hm1 h2
    generalize hold : (readV σ (.int lk) l).2 = old at *
    have hw : ∃ x, w = .int lk x ∧ x = old.int ∧ ctx.dm.convert lk x = x := by
      have hk := bin_left e2 h3 m1
      cases old with
      | l => unfold HV.bin at h3; exact h3.elim
      | u n =>
        obtain ⟨rfl, hn⟩ := e2
        have : lk = .uint := by unfold HV.bin at h3; split at h3 <;> first | exact h3.elim | (split at h3 <;> exact h3.1) | exact h3.1 | simp_all
        subst this
        exact ⟨n, rfl, rfl, by rw [hT.dm, convU]; omega⟩
      | i z =>
        obtain ⟨rfl, hn⟩ := e2
        have : lk = .int := by unfold HV.bin at h3; split at h3 <;> first | exact h3.elim | exact h3.1 | simp_all
        subst this
        exact ⟨z, rfl, rfl, by rw [hT.dm, convI, bmod_id hn]⟩
    obtain ⟨x, rfl, rfl, hx⟩ := hw
    refine Run.andThen (P := fun o m' => o = .int lk old.int ∧ m' = m1) (Run.act (.ok (m' := m1)
      e1 ⟨rfl, rfl⟩)) ?_
    rintro _ m1 ⟨rfl, rfl⟩
    obtain ⟨r', b1, b2⟩ := bin_sound hT.dm e2 hv h3 m1
    generalize hnew : (HV.bin op lk old (ev F σ r)).2 = new at *
    obtain ⟨m2, e4, e5⟩ := write_sound hT hm1 h4 b2.toHA
    -- the value that `assignOpVal` stores is the one of the operator
    have hc : ∃ y, r' = .int lk y ∧ ctx.dm.arith op lk old.int (match v with | .int _ b => b | _ => 0) = .ok y ∧
        ((op.isShift = true ∧ asPromInt v m1 = .ok ((match v with | .int _ b => b | _ => 0), m1)) ∨
         (op.isShift = false ∧ asIntOf lk v m1 = .ok ((match v with | .int _ b => b | _ => 0), m1))) := by
      cases hs : op.isShift <;> cases v <;>
        simp only [binopVal, hs, asPromInt, asIntOf, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
          ite_true, Bool.false_eq_true, ite_false, throw, throwThe, MonadExceptOf.throw, stuck] at b1 ⊢
      all_goals first
        | (cases b1; done)
        | skip
      · rename_i k' b
        by_cases hk' : k' = lk
        · subst hk'
          simp only [ite_true, StateT.pure, pure, Except.pure] at b1
          cases ha : ctx.dm.arith op k' old.int b with
          | error e => rw [ha] at b1; cases b1
          | ok y =>
            rw [ha] at b1
            cases b1
            exact ⟨y, rfl, rfl, by simp [pure, StateT.pure, Except.pure]⟩
        · rw [ite_eq_right hk'] at b1; cases b1
      · rename_i k' b
        cases ha : ctx.dm.arith op lk old.int b with
        | error e => rw [ha] at b1; cases b1
        | ok y =>
          rw [ha] at b1
          cases b1
          exact ⟨y, rfl, rfl, by simp []⟩
    obtain ⟨y, rfl, ha, hv'⟩ := hc
    have hy : ctx.dm.convert lk y = y := by
      cases new with
      | l => obtain ⟨_, h, -⟩ := b2; cases h
      | u n => obtain ⟨h, hn⟩ := b2; cases h; rw [hT.dm, convU]; omega
      | i z => obtain ⟨h, hn⟩ := b2; cases h; rw [hT.dm, convI, bmod_id hn]
    refine .ok (a := .int lk (if post then old.int else y)) (m' := m2) ?_ ⟨_, e5, hQ⟩
    rw [show (.int lk (if post then old.int else y) : Value) =
      if post then .int lk old.int else .int lk y from by cases post <;> rfl]
    simp only [assignOpVal, opLeft, opLeft?, bind, StateT.bind, Except.bind]
    rcases hv' with ⟨hs, hv'⟩ | ⟨hs, hv'⟩ <;>
      simp only [hs, ite_true, Bool.false_eq_true, ite_false, hv', hx, ha, liftUB, pure, StateT.pure, Except.pure,
        hy, e4]
  | .nullPtr _, _, _, _, _, _, h | .var _, _, _, _, _, _, h | .deref _, _, _, _, _, _, h
  | .member .., _, _, _, _, _, h | .intConst .., _, _, _, _, _, h | .load .., _, _, _, _, _, h
  | .unop .., _, _, _, _, _, h | .lnot .., _, _, _, _, _, h | .binop .., _, _, _, _, _, h
  | .cmp .., _, _, _, _, _, h | .cast .., _, _, _, _, _, h | .logAnd .., _, _, _, _, _, h
  | .logOr .., _, _, _, _, _, h | .cond .., _, _, _, _, _, h | .call .., _, _, _, _, _, h
  | .decay _, _, _, _, _, _, h | .funcAddr _, _, _, _, _, _, h | .addrOf _, _, _, _, _, _, h
  | .ptrCmp .., _, _, _, _, _, h | .ptrAdd .., _, _, _, _, _, h | .ptrDiff .., _, _, _, _, _, h
  | .ptrAssignAdd .., _, _, _, _, _, h | .vload .., _, _, _, _, _, h | .vstore .., _, _, _, _, _, h
  | .comma .., _, _, _, _, _, h => by simp only [wpX] at h

omit hT hF hb

/-- How the interpreter says that a statement ended. -/
def EndR : End → Outcome → Prop
  | .norm, o => o = .normal
  | .ret h, o => ∃ v, o = .ret (some v) ∧ HR h v

/-- What a statement leaves that `Q` describes. -/
def PostS (ctx : Ctx Stmt) (m0 : Mem) (fr : Nat) (env : Env) (Q : End → Store → Prop) (o : Outcome) (m : Mem) :
    Prop := ∃ e σ, EndR e o ∧ Rep ctx m0 fr env σ m ∧ Q e σ

/-- A statement is not a jump. -/
theorem run_stmt {env : Env} {s : Stmt} {d : Nat → M Outcome} {m : Mem} {Q : End → Store → Prop}
    (h : ∀ f, execStmt ctx env (f + 1) s none = d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env f s (some (.named l)) else pure o
      | o => pure o) (hd : Run True d m (PostS ctx m0 fr env Q)) :
    Run True (fun f => execStmt ctx env f s none) m (PostS ctx m0 fr env Q) := by
  refine Run.succ (d := fun f => d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env f s (some (.named l)) else pure o
      | o => pure o) h ?_
  refine Run.bind hd ?_
  rintro r m' ⟨e, σ, h1, h2⟩
  cases e with
  | norm => obtain rfl := h1; exact Run.pure ⟨.norm, σ, rfl, h2⟩
  | ret v => obtain ⟨v', rfl, h1⟩ := h1; exact Run.pure ⟨.ret v, σ, ⟨v', rfl, h1⟩, h2⟩

theorem new_ok {t : CType} (h : okTy t = true) : (Cell.new t).ty = t ∧
    ∀ bs, bs.length = (Cell.new t).size → CellR (Cell.new t) bs := by
  simp only [okTy, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact ⟨rfl, fun bs hl => ⟨hl, nofun⟩⟩
  · exact ⟨rfl, fun bs hl => ⟨hl, nofun⟩⟩
  · refine ⟨rfl, fun bs hl => ?_⟩
    have hl : bs.length = 8 := hl
    exact ⟨bs.take 4, bs.drop 4, (List.take_append_drop ..).symm, ⟨by simp; omega, nofun⟩, ⟨by simp; omega, nofun⟩⟩

/-- A step of the allocation of the objects of a block. -/
def allocStep (ctx : Ctx Stmt) : Env × List AllocId → Ident × CType → Act (Env × List AllocId) :=
  fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    let (id, base) ← allocObject s a (freshBytes t s)
    return ((x, ⟨.alloc id, base⟩) :: env, id :: ids)

/-- The objects of a block are allocated, or there is no room
(§6.2.4p6). -/
theorem allocs_sound (hT : TC ctx) : ∀ (ds : List (Ident × CType)) (env : Env) (ids : List AllocId) (σ : Store)
    (m : Mem), Rep ctx m0 fr env σ m → (∀ d ∈ ds, okTy d.2 = true) →
    ds.foldlM (allocStep ctx) (env, ids) m = .error .outOfMemory ∨
    ∃ es ids' m', ds.foldlM (allocStep ctx) (env, ids) m = .ok ((es ++ env, ids' ++ ids), m') ∧
      Rep ctx m0 fr (es ++ env) (ds.foldl (fun σ d => (d.1, Cell.new d.2) :: σ) σ) m' ∧
      es.length = ds.length ∧ ids'.map Provenance.alloc = es.map (·.2.prov)
  | [], env, ids, σ, m, hm, _ => .inr ⟨[], [], m, rfl, hm, rfl, rfl⟩
  | (x, t) :: ds, env, ids, σ, m, hm, ht => by
    obtain ⟨hty, hc⟩ := new_ok (ht (x, t) List.mem_cons_self)
    have hs := hT.cell_size (Cell.new t)
    rw [hty] at hs
    simp only [List.foldlM_cons, allocStep, bind, StateT.bind, Except.bind, sizeAlignOf, hs, pure,
      StateT.pure, Except.pure]
    rcases hm.alloc hc x (freshBytes t (Cell.new t).size) with h | ⟨id, b, m1, h, hm1⟩
    · left; rw [h]
    · rw [h]
      simp only
      rcases allocs_sound hT ds _ (id :: ids) _ m1 hm1 (fun d hd => ht d (List.mem_cons_of_mem _ hd))
        with h' | ⟨es, ids', m', g1, g2, g3, g4⟩
      · left; exact h'
      · right
        refine ⟨es ++ [(x, ⟨.alloc id, b⟩)], ids' ++ [id], m', ?_, ?_, by simp [g3], by simp [g4]⟩
        · simp only [List.append_assoc, List.singleton_append]; exact g1
        · simpa using g2

/-- The lifetimes of the objects of a block end (§6.2.4p2). -/
theorem kills_sound : ∀ (es : Env) (ids : List AllocId) (env : Env) (σ : Store) (m : Mem),
    Rep ctx m0 fr (es ++ env) σ m → ids.map Provenance.alloc = es.map (·.2.prov) →
    Rep ctx m0 fr env (σ.drop es.length) (ids.foldl Mem.kill m)
  | [], ids, env, σ, m, hm, hi => by
    have : ids = [] := by simpa using hi
    subst this
    simpa using hm
  | (x, p) :: es, [], env, σ, m, hm, hi => by simp at hi
  | (x, p) :: es, id :: ids, env, [], m, hm, hi => hm.cells.elim
  | (x, p) :: es, id :: ids, env, (y, c) :: σ, m, hm, hi => by
    simp only [List.map_cons, List.cons.injEq] at hi
    have := kills_sound es ids env σ _ (Rep.kill hm hi.1.symm) hi.2
    simpa using this

include hT hF hb

/-- A statement does what `wp` says. -/
theorem wp_sound : ∀ (s : Stmt) {env : Env} {σ : Store} {Q : End → Store → Prop} {m : Mem},
    Rep ctx m0 fr env σ m → wp F s σ Q → Run True (fun f => execStmt ctx env f s none) m (PostS ctx m0 fr env Q)
  | .skip, env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun _ => pure .normal) (fun f => by rw [execStmt.eq_def]; rfl) ?_
    exact Run.pure ⟨.norm, σ, rfl, hm, h⟩
  | .expr e, env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun f => evalRv ctx env f e >>= fun _ => pure .normal)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    refine Run.bind (wpX_sound hT hF hb e hm h) ?_
    rintro _ m1 ⟨σ', hm1, hQ⟩
    exact Run.pure ⟨.norm, σ', rfl, hm1, hQ⟩
  | .seq a b, env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun f => execStmt ctx env f a none >>= fun o =>
      match o with
      | .normal => execStmt ctx env f b none
      | o => pure o) (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    refine Run.bind (wp_sound a hm h) ?_
    rintro o m1 ⟨e, σ', h1, hm1, hQ⟩
    cases e with
    | norm => obtain rfl := h1; exact wp_sound b hm1 hQ
    | ret v => obtain ⟨v', rfl, h1⟩ := h1; exact Run.pure ⟨.ret v, σ', ⟨v', rfl, h1⟩, hm1, hQ⟩
  | .ite c a b, env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun f => evalRv ctx env f c >>= fun v => act (truth v) >>= fun t =>
      execStmt ctx env f (if t then a else b) none) (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    obtain ⟨hc, hn, h1, h2⟩ := h
    refine Run.bind (ev_sound hT hF hb c hm hc) ?_
    rintro v m1 ⟨hv, hm1⟩
    refine Run.bind (Run.act (P := fun x m' => x = decide (ev F σ c).truth ∧ m' = m1)
      (.ok (truth_sound hv hn m1) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    by_cases ht : (ev F σ c).truth
    · simp only [ht, decide_true, ite_true]
      exact wp_sound a hm1 (h1 ht)
    · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
      exact wp_sound b hm1 (h2 ht)
  | .return (some e), env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun f => evalRv ctx env f e >>= fun v => pure (.ret (some v)))
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    refine Run.bind (ev_sound hT hF hb e hm h.1) ?_
    rintro v m1 ⟨hv, hm1⟩
    exact Run.pure ⟨.ret _, σ, ⟨v, rfl, hv⟩, hm1, h.2⟩
  | .block ds b, env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun f => act (allocObjects ctx env ds) >>= fun r =>
      execStmt ctx r.1 f b none >>= fun o => act (killAll r.2) >>= fun _ => pure o)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    obtain ⟨hds, h⟩ := h
    have e0 : allocObjects ctx env ds = ds.foldlM (allocStep ctx) (env, []) := rfl
    rcases allocs_sound hT ds env [] σ m hm (fun d hd => List.all_eq_true.1 hds d hd)
      with h' | ⟨es, ids, m1, g1, g2, g3, g4⟩
    · refine Run.bind (P := fun _ _ => False) (Run.act (.lim (e := .outOfMemory) (by rw [e0]; exact h') trivial trivial)) ?_
      intro _ _ hf; exact hf.elim
    refine Run.bind (Run.act (P := fun r m' => r = (es ++ env, ids) ∧ m' = m1)
      (.ok (by rw [e0, g1, List.append_nil]) ⟨rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Run.bind (wp_sound b g2 h) ?_
    rintro o m2 ⟨e, σ', h1, hm2, hQ⟩
    have hk := kills_sound es ids env σ' m2 hm2 g4
    refine Run.bind (Run.act (P := fun _ m' => m' = ids.foldl Mem.kill m2)
      (.ok (x := killAll ids) (a := ()) rfl rfl)) ?_
    rintro _ _ rfl
    exact Run.pure ⟨e, _, h1, hk, by rw [g3]; exact hQ⟩
  | .uninit x t, env, σ, Q, m, hm, h => by
    refine run_stmt (d := fun _ => act (uninitVar ctx env x t) >>= fun _ => pure .normal)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
    simp only [wp] at h
    obtain ⟨h1, hQ⟩ := h
    obtain ⟨c, hx, hct⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨p, hp, id, a, rfl, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hm.cells.lookup hx
    have hnew : (Cell.new t).ty = t ∧ (Cell.new t).size = c.size ∧
        ∀ bs, bs.length = (Cell.new t).size → CellR (Cell.new t) bs := by
      have hok : okTy t = true := by rw [← hct]; cases c <;> rfl
      obtain ⟨h1, h2⟩ := new_ok hok
      refine ⟨h1, ?_, h2⟩
      rw [← hct]; cases c <;> rfl
    have hs := hT.cell_size c
    rw [hct] at hs
    have hstl : (staleBytes t c.size).length = c.size := by simp [staleBytes]
    have hst := store_in (o := 0) (al := c.size) (bs := staleBytes t c.size) k3 k4 k5 k6
      (by rw [k7, hstl]; omega) (by simpa using k8)
    rw [writeAt_all (by rw [k10.length, hstl])] at hst
    simp only [Nat.add_zero] at hst
    refine Run.bind (Run.act (P := fun _ m' => Rep ctx m0 fr env (σ.set x (Cell.new t)) m')
      (.ok (a := ()) ?_ (hm.store (bs := staleBytes t c.size) hx hp rfl k2 k3 ?_))) ?_
    · simp only [uninitVar, uninitAt, lookupVar, hp, sizeAlignOf, hs, bind, StateT.bind, Except.bind,
        pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, set,
        StateT.set, MonadStateOf.set, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hst]
    · refine ⟨id, { a with bytes := staleBytes t c.size }, rfl, k2,
        List.getElem?_set_self (List.getElem?_eq_some_iff.1 k3).1, k4, k5, k6, k7.trans hnew.2.1.symm,
        hnew.2.1 ▸ k8, k9, hnew.2.2 _ (by rw [hstl, hnew.2.1])⟩
    · intro _ m1 hm1
      exact Run.pure ⟨.norm, _, rfl, hm1, hQ⟩
  | .for (some c) (some st) b, env, σ, Q, m, hm, h => by
    simp only [wp] at h
    obtain ⟨I, n, hI, hstep⟩ := h
    have step : ∀ n (σ : Store) (m : Mem), Rep ctx m0 fr env σ m → I n σ →
        (∀ k (σ : Store) (m : Mem), n = k + 1 → Rep ctx m0 fr env σ m → I k σ →
          Run True (fun f => execStmt ctx env f (.for (some c) (some st) b) none) m (PostS ctx m0 fr env Q)) →
        Run True (fun f => execStmt ctx env f (.for (some c) (some st) b) none) m (PostS ctx m0 fr env Q) := by
      intro n σ m hm hI ih
      refine run_stmt (d := fun f => evalRv ctx env f c >>= fun v => act (truth v) >>= fun t =>
        if t then execStmt ctx env f b none >>= fun o =>
          match o with
          | .normal | .cont => evalRv ctx env f st >>= fun _ =>
              execStmt ctx env f (.for (some c) (some st) b) none
          | .brk => pure .normal
          | o => pure o
        else pure .normal) (fun f => by rw [execStmt.eq_def]; rfl) ?_
      obtain ⟨hc, hn, h1, h2⟩ := hstep _ σ hI
      refine Run.bind (ev_sound hT hF hb c hm hc) ?_
      rintro v m1 ⟨hv, hm1⟩
      refine Run.bind (Run.act (P := fun x m' => x = decide (ev F σ c).truth ∧ m' = m1)
        (.ok (truth_sound hv hn m1) ⟨rfl, rfl⟩)) ?_
      rintro _ _ ⟨rfl, rfl⟩
      by_cases ht : (ev F σ c).truth
      · simp only [ht, decide_true, ite_true]
        obtain ⟨k, hk, hb'⟩ := h1 ht
        refine Run.bind (wp_sound b hm1 hb') ?_
        rintro _ m2 ⟨o, σ', h1, hm2, rfl, hQ⟩
        obtain rfl := h1
        refine Run.bind (wpX_sound hT hF hb st hm2 hQ) ?_
        rintro _ m3 ⟨σ'', hm3, hQ'⟩
        exact ih k σ'' m3 hk hm3 hQ'
      · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
        exact Run.pure ⟨.norm, σ, rfl, hm1, h2 ht⟩
    induction n generalizing σ m with
    | zero => exact step 0 σ m hm hI (fun k _ _ hk => by omega)
    | succ n ih =>
      refine step (n + 1) σ m hm hI (fun k σ m hk hm hI => ?_)
      obtain rfl : n = k := by omega
      exact ih _ _ hm hI
  | .while .., _, _, _, _, _, h | .doWhile .., _, _, _, _, _, h | .break, _, _, _, _, _, h
  | .continue, _, _, _, _, _, h | .return none, _, _, _, _, _, h | .labeled .., _, _, _, _, _, h
  | .switch .., _, _, _, _, _, h | .goto _, _, _, _, _, _, h | .for none _ _, _, _, _, _, _, h
  | .for (some _) none _, _, _, _, _, _, h => by simp only [wp] at h

/-! ## Calls -/

omit hT hF hb in
theorem lookup_none {β : Type} {x : Ident} : ∀ {l : List (Ident × β)}, x ∉ l.map (·.1) → l.lookup x = none
  | [], _ => rfl
  | (y, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (x == y) = false := by simpa using h.1
    simp only [List.lookup_cons, this]
    exact lookup_none h.2

/-- The parameters before the arguments are stored, and after. -/
def news (ds : List (Ident × CType)) (σ : Store) : Store := ds.foldl (fun σ d => (d.1, Cell.new d.2) :: σ) σ

omit hT hF hb in
theorem news_append : ∀ (ds : List (Ident × CType)) (σ : Store), news ds σ = news ds [] ++ σ
  | [], σ => rfl
  | d :: ds, σ => by
    show news ds (_ :: σ) = news ds [_] ++ σ
    rw [news_append ds, news_append ds [_]]; simp

omit hT hF hb in
theorem set_append {x : Ident} {c d : Cell} : ∀ {σ : Store} {τ : Store}, x ∉ σ.map (·.1) →
    Store.set (σ ++ (x, d) :: τ) x c = σ ++ (x, c) :: τ
  | [], τ, _ => by simp [Store.set]
  | (y, e) :: σ, τ, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (x == y) = false := by simpa using h.1
    simp only [List.cons_append, Store.set, this, Bool.false_eq_true, ite_false, set_append h.2]

omit hT hF hb in
theorem lookup_append {x : Ident} {d : Cell} : ∀ {σ : Store} {τ : Store}, x ∉ σ.map (·.1) →
    (σ ++ (x, d) :: τ).lookup x = some d
  | [], τ, _ => by simp
  | (y, e) :: σ, τ, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (x == y) = false := by simpa using h.1
    simp only [List.cons_append, List.lookup_cons, this]
    exact lookup_append h.2

omit hT hF hb in
theorem news_names : ∀ (ds : List (Ident × CType)), ∀ x, x ∈ (news ds []).map (·.1) → x ∈ ds.map (·.1)
  | [], x, h => h
  | d :: ds, x, h => by
    have : news (d :: ds) [] = news ds [] ++ [(d.1, Cell.new d.2)] := by
      show news ds [_] = _
      rw [news_append ds]
    rw [this] at h
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact List.mem_cons_of_mem _ (news_names ds x h)
    · exact List.mem_cons_self

omit hF hb in
/-- The parameters get the values of the arguments (§6.9.1p10). -/
theorem args_sound {env : Env} : ∀ (ds : List (Ident × CType)) (hs : List HV) (vs : List Value) (σ : Store)
    (m : Mem), Rep ctx m0 fr env (news ds [] ++ σ) m → HAs hs vs → hs.map HV.ty = ds.map (·.2) →
    (∀ d ∈ ds, okTy d.2 = true) → (ds.map (·.1)).Nodup →
    ∃ m', forIn (ds.zip vs) PUnit.unit (fun x _ =>
      match x with
      | ((x, t), v) =>
        match env.lookup x with
        | some p => do
          storeVal ctx t p v
          pure (ForInStep.yield PUnit.unit)
        | none => do
          stuck "parameter"
          pure (ForInStep.yield PUnit.unit) : _ → _ → Act _) m = .ok (PUnit.unit, m') ∧
      Rep ctx m0 fr env (params ds hs σ) m'
  | [], [], [], σ, m, hm, _, _, _, _ => ⟨m, rfl, by simpa [params, news] using hm⟩
  | (x, t) :: ds, h :: hs, v :: vs, σ, m, hm, ha, hty, hok, hn => by
    simp only [List.map_cons, List.cons.injEq] at hty
    simp only [List.map_cons, List.nodup_cons] at hn
    have hx : x ∉ (news ds []).map (·.1) := fun h => hn.1 (news_names ds x h)
    have e : news ((x, t) :: ds) [] ++ σ = news ds [] ++ (x, Cell.new t) :: σ := by
      show news ds [_] ++ σ = _
      rw [news_append ds]; simp
    rw [e] at hm
    have hl : (news ds [] ++ (x, Cell.new t) :: σ).lookup x = some (Cell.new t) := lookup_append hx
    obtain ⟨p, hp, -⟩ := hm.cells.lookup hl
    have hw : (writeV (news ds [] ++ (x, Cell.new t) :: σ) t (.var x) h).1 := by
      simp only [writeV, hl]
      exact ⟨by simp [(new_ok (hok _ List.mem_cons_self)).1], hty.1⟩
    obtain ⟨m1, e1, e2⟩ := write_sound hT hm hw ha.1
    have e2 : Rep ctx m0 fr env ((news ds [] ++ (x, Cell.new t) :: σ).set x h.cell) m1 := e2
    rw [set_append hx] at e2
    obtain ⟨m', g1, g2⟩ := args_sound ds hs vs _ m1 e2 ha.2 hty.2
      (fun d hd => hok d (List.mem_cons_of_mem _ hd)) hn.2
    refine ⟨m', ?_, g2⟩
    simp only [lvPtr, hp, Option.getD_some] at e1
    simp only [List.zip_cons_cons, List.forIn_cons]
    simp only [bind, StateT.bind, Except.bind, pure] at g1 ⊢
    simp only [hp, StateT.bind, e1, StateT.pure]
    exact g1
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _ => h.elim

omit hT hF hb in
theorem HAs_length : ∀ {hs : List HV} {vs : List Value}, HAs hs vs → hs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [HAs_length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

end

/-- A function that is in the program (§6.5.2.2p1). -/
structure Linked (ctx : Ctx Stmt) (fd : FunDef) : Prop where
  ptr : ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧ ctx.funcs.lookup id = some fd

/-- The start of a call: the parameters have the arguments, or there is no room (§6.5.2.2p7). -/
theorem enter_sound (hT : TC ctx) {fd : FunDef} {p : Pointer} {id : AllocId} (hp : ctx.funPtrs.lookup fd.name = some p)
    (hid : p.prov = .alloc id) (hf : ctx.funcs.lookup id = some fd) (hnd : (fd.params.map (·.1)).Nodup)
    {hs : List HV} (hat : hs.map HV.ty = fd.params.map (·.2)) (hpt : ∀ d ∈ fd.params, okTy d.2 = true)
    {vs : List Value} (hvs : HAs hs vs) {m : Mem} (hb : Fp.Base ctx m) :
    enterFun ctx fd.type (.ptr p) vs m = .error .outOfMemory ∨
    ∃ es ids m3, enterFun ctx fd.type (.ptr p) vs m = .ok ((fd, es, ids), m3) ∧
      Rep ctx m (m.frames + ctx.platform.frame fd.name) es (params fd.params hs []) m3 ∧
      ids.map Provenance.alloc = es.map (·.2.prov) := by
  have hlim : m.limit ≤ 4294967296 := by have := hb.limit; rw [hT.dm] at this; exact this
  have hal : vs.length = fd.params.length := by
    rw [← HAs_length hvs]; simpa using congrArg List.length hat
  -- the function is found, and its frame is taken
  obtain ⟨id', a, e1, e2, e3⟩ := hb.funs fd.name p hp
  rw [hid] at e1; cases e1
  have hlk : lookupFun ctx p m = pushFrame ctx fd m >>= fun x => .ok (fd, x.2) := by
    simp only [lookupFun, hid, hf, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, e2, e3, beq_self_eq_true, ite_true, StateT.pure]
  by_cases hroom : ctx.platform.frameRoom < m.frames + ctx.platform.frame fd.name
  · refine .inl ?_
    simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk]
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hroom, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  have hpush : pushFrame ctx fd m = .ok ((), { m with frames := m.frames + ctx.platform.frame fd.name }) := by
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hroom, set, StateT.set, MonadStateOf.set]
  -- the parameters are allocated and get the arguments
  have hm1 := (Rep.start (ctx := ctx) hlim).setFrames (m.frames + ctx.platform.frame fd.name)
  generalize ({ m with frames := m.frames + ctx.platform.frame fd.name } : Mem) = m1 at *
  have htys' : (!callable fd.type fd.type ∨ fd.params.length != vs.length) ↔ False := by simp [hal]
  rcases allocs_sound hT fd.params [] [] [] m1 hm1 hpt with h' | ⟨es, ids, m2, g1, g2, g3, g4⟩
  · refine .inl ?_
    have h'' : allocObjects ctx [] fd.params m1 = .error .outOfMemory := h'
    simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk,
      hpush, bindParams, htys', ite_false, h'']
  simp only [List.append_nil] at g1 g2
  have g1' : allocObjects ctx [] fd.params m1 = .ok ((es, ids), m2) := g1
  have g2' : Rep ctx m (m.frames + ctx.platform.frame fd.name) es (news fd.params [] ++ []) m2 := by
    rw [List.append_nil]; exact g2
  obtain ⟨m3, k1, k2⟩ := args_sound hT fd.params hs vs [] m2 g2' hvs hat hpt hnd
  refine .inr ⟨es, ids, m3, ?_, k2, g4⟩
  simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk,
    hpush, bindParams, htys', ite_false, g1']
  simp only [bind, pure] at k1
  erw [k1]

/-- **A function that is `FnOk` does what its specification says when it is
called.** -/
theorem FnOk.calls (hT : TC ctx) {F : Fns} (hF : ∀ g s, F g = some s → Calls ctx g s) {fd : FunDef} {s : HFn}
    (hl : Linked ctx fd) (h : FnOk F fd s) : Calls ctx fd.name s := by
  obtain ⟨p, id, hp, hid, hf⟩ := hl.ptr
  obtain ⟨hty, hnd, hvoid, hok⟩ := h
  refine ⟨p, hp, fun hs vs hpre hvs m hb => ?_⟩
  obtain ⟨hat, hpt, hrt, hw⟩ := hok hs hpre
  rw [hty]
  refine Run.succ (d := fun f => act (enterFun ctx fd.type (.ptr p) vs) >>= fun r =>
    execStmt ctx r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_
  rcases enter_sound hT hp hid hf hnd hat hpt hvs hb with h' | ⟨es, ids, m3, h', k2, g4⟩
  · exact Run.bind (P := fun _ _ => False) (Run.act (.lim h' trivial trivial)) (fun _ _ h => h.elim)
  refine Run.bind (Run.act (P := fun r m' => r = (fd, es, ids) ∧ m' = m3) (.ok h' ⟨rfl, rfl⟩)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  -- the body
  refine Run.andThen (wp_sound hT hF hb fd.body k2 hw) ?_
  rintro _ m4 ⟨o, σ, h1, hm4, rfl⟩
  obtain ⟨v, rfl, hv⟩ := h1
  have hm4' : Rep ctx m m.frames (es ++ []) σ { m4 with frames := m.frames } := by
    rw [List.append_nil]; exact hm4.setFrames _
  have hk := kills_sound es ids [] σ _ hm4' g4
  have hfr : m4.frames - ctx.platform.frame fd.name = m.frames := by rw [hm4.frames]; omega
  have hchk : retCheck fd.ret v = pure () := by
    rw [← hrt]
    generalize s.val hs = r at hv
    cases r with
    | u n => rw [hv.1]; rfl
    | i n => rw [hv.1]; rfl
    | l a b => obtain ⟨bs, rfl, -⟩ := hv; rfl
  refine .ok (a := v) (m' := ids.foldl Mem.kill { m4 with frames := m.frames }) ?_ ⟨hv, ?_⟩
  · simp only [leaveFun, popFrame, killAll, modify, modifyGet, MonadStateOf.modifyGet, bind,
      StateT.bind, Except.bind, StateT.modifyGet, pure, Except.pure, StateT.pure, hfr, hchk]
  · refine Rep.done (ctx := ctx) ?_
    have : σ.drop es.length = [] := by
      have := hk.cells
      cases h : σ.drop es.length with
      | nil => rfl
      | cons c τ => rw [h] at this; exact this.elim
    rw [this] at hk; exact hk

end safecc.Front.Wide
