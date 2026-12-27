-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelArith

/-!
# Pass 4: lemmas for the per-instruction simulation

Facts used by the instruction cases of pass 4 (`SelInstrCases`): how the
actions of the C semantics (§6.5, §6.3, §6.7.3p6 for volatile accesses)
behave on the values that `VM` relates to registers, what each operation of
the selection language does (`exec_*`), the word arithmetic of the
operation chains `Select.selInstr` emits (`exec_wrap`, `exec_arith`,
`exec_compare`), and that those chains contain no call.
-/

namespace safecc.Compiler.SelSim

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel)
open safecc.C.Interp
open Flat (Temp Temps)
open Sel (Val Regs Op ofInt)
open Kit (decodeIntVal_ok decodeIntVal_encodeInt castVal_int_byte)

/-! ## Actions -/

theorem bind_def {α β : Type} (x : Act α) (f : α → Act β) (m : Mem) :
    (x >>= f) m = (match x m with
      | .ok (a, m1) => f a m1
      | .error e => .error e) := by
  show (do let (a, m1) ← x m; f a m1) = _
  cases x m <;> rfl

theorem bind_ok {α β : Type} {x : Act α} {f : α → Act β} {m m' : Mem} {b : β}
    (h : (x >>= f) m = .ok (b, m')) : ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m') := by
  rw [bind_def] at h
  revert h
  cases hx : x m with
  | error e => intro h; cases h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem bind_of {α β : Type} {x : Act α} {f : α → Act β} {m m1 : Mem} {a : α}
    (hx : x m = .ok (a, m1)) : (x >>= f) m = f a m1 := by
  rw [bind_def, hx]

theorem pure_ok {α : Type} {a b : α} {m m' : Mem} (h : (pure a : Act α) m = .ok (b, m')) :
    b = a ∧ m' = m := by
  cases h; exact ⟨rfl, rfl⟩

theorem pure_eq {α : Type} (a : α) (m : Mem) : (pure a : Act α) m = .ok (a, m) := rfl

theorem throw_ok {α : Type} {f : safecc.C.Fault} {m m' : Mem} {b : α}
    (h : (throw f : Act α) m = .ok (b, m')) : False := by cases h

theorem liftUB_ok {α : Type} {x : Except safecc.C.UB α} {m m' : Mem} {a : α}
    (h : liftUB x m = .ok (a, m')) : x = .ok a ∧ m' = m := by
  unfold liftUB at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem liftUB_of {α : Type} {x : Except safecc.C.UB α} {a : α} (hx : x = .ok a) (m : Mem) :
    liftUB x m = .ok (a, m) := by
  subst hx; rfl

theorem asPtr_ok {v : Value} {m m' : Mem} {p : Pointer} (h : asPtr v m = .ok (p, m')) :
    v = .ptr p ∧ m' = m := by
  unfold asPtr at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  all_goals cases h

theorem asInt_ok {v : Value} {m m' : Mem} {x : Int} (h : asInt v m = .ok (x, m')) :
    v.num? = some x ∧ m' = m :=
  let ⟨h1, h2⟩ := Kit.asInt_ok h
  ⟨h1, h2.symm⟩

theorem asPromInt_ok {v : Value} {m m' : Mem} {x : Int} (h : asPromInt v m = .ok (x, m')) :
    (∃ k, v = .int k x) ∧ m' = m := Kit.asPromInt_ok h

theorem asIntOf_ok {k : IntKind} {v : Value} {m m' : Mem} {x : Int}
    (h : asIntOf k v m = .ok (x, m')) : v = .int k x ∧ m' = m := by
  unfold asIntOf at h
  split at h
  · split at h
    · cases h; subst_vars; exact ⟨rfl, rfl⟩
    · cases h
  all_goals cases h

theorem sizeAlignOf_ok {B : Type} {ctx : Ctx B} {t : CType} {m m' : Mem} {p : Nat × Nat}
    (h : sizeAlignOf ctx t m = .ok (p, m')) :
    safecc.C.sizeAlign ctx.dm ctx.tenv t = some p ∧ m' = m := by
  unfold sizeAlignOf at h
  cases hs : safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | none => rw [hs] at h; cases h
  | some q => rw [hs] at h; cases h; exact ⟨rfl, rfl⟩

theorem get_eq (m : Mem) : (get : Act Mem) m = .ok (m, m) := rfl

/-! ## Facts about the C actions -/

theorem lookup_mem {β : Type} {l : List (Ident × β)} {a : Ident} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e es ih =>
    obtain ⟨k, c⟩ := e
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      cases h
      have : a = k := by simpa using hk
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookupVar_addr {B : Type} {ctx : Ctx B} {X : Nat} {env : Env} {x : Ident} {m m1 : Mem}
    {p : Pointer} (henv : AddrsOK X env) (hgl : AddrsOK X ctx.globals)
    (h : lookupVar ctx env x m = .ok (p, m1)) : p.addr < 2 ^ X ∧ m1 = m := by
  unfold lookupVar at h
  cases hq : (env.lookup x <|> ctx.globals.lookup x) with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    cases h
    refine ⟨?_, rfl⟩
    cases h1 : env.lookup x with
    | some q' =>
      rw [h1] at hq; cases hq; exact henv _ (lookup_mem h1)
    | none =>
      rw [h1] at hq
      exact hgl _ (lookup_mem (by simpa using hq))

theorem funcVal_addr {B : Type} {ctx : Ctx B} {X : Nat} {f : Ident} {m m1 : Mem} {v : Value}
    (hfp : AddrsOK X ctx.funPtrs) (h : funcVal ctx f m = .ok (v, m1)) :
    ∃ p, v = .ptr p ∧ p.addr < 2 ^ X ∧ m1 = m := by
  unfold funcVal at h
  cases hq : ctx.funPtrs.lookup f with
  | none => rw [hq] at h; cases h
  | some q => rw [hq] at h; cases h; exact ⟨q, rfl, hfp _ (lookup_mem hq), rfl⟩

theorem leValue_lt : ∀ vs : List UInt8, Mem.leValue vs < 256 ^ vs.length
  | [] => by simp [Mem.leValue]
  | b :: bs => by
    have := leValue_lt bs
    have hb := b.toNat_lt
    simp only [Mem.leValue, List.length_cons, Nat.pow_succ]
    have : 256 * Mem.leValue bs + 256 ≤ 256 ^ bs.length * 256 := by
      rw [Nat.mul_comm (256 ^ bs.length)]; omega
    omega

theorem byteValues_length : ∀ {bs : List safecc.C.MemByte} {vs : List UInt8},
    Mem.byteValues bs = .ok vs → vs.length = bs.length
  | [], vs, h => by simp [Mem.byteValues] at h; cases h; rfl
  | .uninit :: _, _, h => by simp [Mem.byteValues] at h
  | .byte b _ :: bs, vs, h => by
    simp only [Mem.byteValues, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i vs' h'
      cases h
      simp [byteValues_length h']

theorem loadBytes_length {m : Mem} {p : Pointer} {n al : Nat} {bs : List safecc.C.MemByte}
    (h : m.loadBytes p n al = .ok bs) : bs.length ≤ n := by
  unfold Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; simp; omega

theorem intToPtr_addr (m : Mem) (n : Nat) : (m.intToPtr n).addr ≤ n := by
  unfold Mem.intToPtr; split <;> simp [Pointer.null]

theorem decodePtr_addr {m : Mem} {bs : List safecc.C.MemByte} {q : Pointer} {X : Nat}
    (hl : bs.length ≤ X / 8) (h : m.decodePtr bs = .ok q) : q.addr < 2 ^ X := by
  unfold Mem.decodePtr at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i vs hv
    have hlen := byteValues_length hv
    have hlt := leValue_lt vs
    have h256 : 256 ^ vs.length ≤ 2 ^ X := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlv : Mem.leValue vs < 2 ^ X := by omega
    split at h
    · split at h <;> cases h <;> exact hlv
    · cases h; exact hlv

theorem decodeInt_inRange {dm : DataModel} {k : IntKind} {bs : List safecc.C.MemByte} {x : Int}
    (hw : 0 < dm.width k) (h : Mem.decodeInt dm k bs = .ok x) : dm.inRange k x := by
  unfold Mem.decodeInt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i hb
      subst hb
      split at h
      · cases h
        unfold DataModel.inRange DataModel.minValue DataModel.maxValue
        simp [DataModel.isSigned, DataModel.width]; omega
      · cases h
    · cases h; exact dm.convert_inRange k _ hw

theorem liftUB_bind_ok {α β : Type} {x : Except safecc.C.UB α} {f : α → Act β} {m m' : Mem} {b : β}
    (h : (liftUB x >>= f) m = .ok (b, m')) : ∃ a, x = .ok a ∧ f a m = .ok (b, m') := by
  obtain ⟨a, m1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := liftUB_ok h1
  exact ⟨a, rfl, h2⟩

theorem inRange_zero' (dm : DataModel) (k : IntKind) : dm.inRange k 0 := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  have h1 : (0 : Int) < (2 : Int) ^ (dm.width k - 1) := Int.pow_pos (by decide)
  have h2 : (0 : Int) < (2 : Int) ^ dm.width k := Int.pow_pos (by decide)
  split <;> omega

theorem byteTag_zero {dm : DataModel} {k : IntKind} {bs : List safecc.C.MemByte} {x : Int}
    (h : Mem.byteTag dm k bs = some (x, .indet)) : x = 0 := by
  unfold Mem.byteTag at h
  split at h <;> cases h
  rfl

theorem isChar_width {dm : DataModel} {k : IntKind} (hc : k.isChar = true) :
    k ≠ .bool ∧ dm.width k = 8 ∧ dm.sizeOf k = 1 := by
  cases k <;> first | exact ⟨nofun, rfl, rfl⟩ | cases hc

/-- The byte of a value is that of its number converted to a character type
(§6.3.1.3). -/
theorem tagByte_convert {dm : DataModel} {k : IntKind} (hc : k.isChar = true) (x : Int)
    (t : safecc.C.ByteTag) : Mem.tagByte (dm.convert k x) t = Mem.tagByte x t := by
  obtain ⟨hb, hw, -⟩ := isChar_width (dm := dm) hc
  have h : dm.convert k x % 256 = x % 256 := cong_convert x hb hw
  cases t with
  | indet => rfl
  | prov i => simp only [Mem.tagByte, h]

/-- Reading a byte back gives what it was stored from, as a value of the
character type that reads it (§6.2.6.1p4). -/
theorem byteTag_tagByte {dm : DataModel} {k : IntKind} (hc : k.isChar = true) {x : Int}
    {t : safecc.C.ByteTag} (hx : t = .indet → x = 0) :
    Mem.byteTag dm k [Mem.tagByte x t] = some (dm.convert k x, t) := by
  obtain ⟨hb, hw, -⟩ := isChar_width (dm := dm) hc
  cases t with
  | indet =>
    rw [hx rfl, dm.convert_of_inRange k 0 (by omega) (inRange_zero' dm k)]; rfl
  | prov i =>
    have h0 : 0 ≤ x % 256 := Int.emod_nonneg _ (by decide)
    have h1 : x % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
    have e : ((UInt8.ofNat (x % 256).toNat).toNat : Int) = x % 256 := by
      rw [UInt8.toNat_ofNat_of_lt' (by show (x % 256).toNat < 256; omega)]; omega
    have hc' : Cong 8 (x % 256) x := Int.emod_emod_of_dvd x (Int.dvd_refl _)
    have hcv : dm.convert k (x % 256) = dm.convert k x :=
      convert_cong (X := 8) hb (Nat.le_of_eq hw) hc'
    simp only [Mem.tagByte, Mem.byteTag, e, hcv]

theorem byteTag_inRange {dm : DataModel} {k : IntKind} (hw : 0 < dm.width k)
    {bs : List safecc.C.MemByte} {x : Int} {t : safecc.C.ByteTag}
    (h : Mem.byteTag dm k bs = some (x, t)) : dm.inRange k x := by
  unfold Mem.byteTag at h
  split at h
  · cases h; exact dm.convert_inRange k _ hw
  · cases h; exact inRange_zero' dm k
  · cases h

/-- An integer read from bytes is represented by its register value. -/
theorem decodeIntVal_vm {dm : DataModel} {X : Nat} (hdm : DMOK dm X) {k : IntKind} (hw : dm.width k ≤ X)
    {bs : List safecc.C.MemByte} {v : Value} (h : decodeIntVal dm k bs = .ok v) :
    VM dm X v (Sel.ofValue X v) := by
  rcases decodeIntVal_ok h with ⟨x, rfl, hx⟩ | ⟨x, t, rfl, hc, hx⟩
  · exact .int (decodeInt_inRange (hdm.widths _) hx) hw
  · exact .byte hc (byteTag_inRange (hdm.widths _) hx) hw (by rintro rfl; exact byteTag_zero hx)

theorem loadVal_int {B : Type} {ctx : Ctx B} {k : IntKind} {p : Pointer} {m m1 : Mem}
    {v : Value} (h : loadVal ctx (.int k) p m = .ok (v, m1)) :
    (∃ x, v = .int k x) ∨ ∃ x t, v = .byte k x t := by
  unfold loadVal at h
  obtain ⟨sa, m2, hsa, h⟩ := bind_ok h
  obtain ⟨hsz, rfl⟩ := sizeAlignOf_ok hsa
  obtain ⟨sz, al⟩ := sa
  dsimp only at h
  obtain ⟨_, m3, hg, h⟩ := bind_ok h
  cases hg
  obtain ⟨bs, hbs, h⟩ := liftUB_bind_ok h
  obtain ⟨h, -⟩ := liftUB_ok h
  rcases decodeIntVal_ok h with ⟨x, rfl, -⟩ | ⟨x, t, rfl, -, -⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨x, t, rfl⟩

/-- A value `loadVal` reads is represented by its register value. -/
theorem loadVal_vm {B : Type} {ctx : Ctx B} {X : Nat} {t : CType} {p : Pointer} {m m1 : Mem}
    {v : Value} (hdm : DMOK ctx.dm X) (hfit : Select.fitsTy X ctx.dm t = true)
    (h : loadVal ctx t p m = .ok (v, m1)) : VM ctx.dm X v (Sel.ofValue X v) ∧ m1 = m := by
  unfold loadVal at h
  obtain ⟨sa, m2, hsa, h⟩ := bind_ok h
  obtain ⟨hsz, rfl⟩ := sizeAlignOf_ok hsa
  obtain ⟨sz, al⟩ := sa
  dsimp only at h
  obtain ⟨_, m3, hg, h⟩ := bind_ok h
  cases hg
  obtain ⟨bs, hbs, h⟩ := liftUB_bind_ok h
  split at h
  · obtain ⟨h, hm⟩ := liftUB_ok h
    exact ⟨decodeIntVal_vm hdm (by simpa [Select.fitsTy, Select.fits] using hfit) h, hm⟩
  · obtain ⟨q, hq, h⟩ := liftUB_bind_ok h
    cases h
    refine ⟨.ptr ?_, rfl⟩
    simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hsz
    obtain ⟨rfl, rfl⟩ := hsz
    have := loadBytes_length hbs
    exact decodePtr_addr (by have := hdm.ptr; omega) hq
  · cases h; exact ⟨.agg _, rfl⟩
  · simp [Select.fitsTy] at hfit
  · simp [Select.fitsTy] at hfit
  · simp [Select.fitsTy] at hfit
  · cases h

/-! ## Matching values -/

theorem VM.int_inv {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} {w : Val}
    (h : VM dm X (.int k x) w) : w = .int (ofInt X x) ∧ dm.inRange k x ∧ dm.width k ≤ X := by
  cases h; exact ⟨rfl, by assumption, by assumption⟩

theorem VM.byte_inv {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} {t : safecc.C.ByteTag} {w : Val}
    (h : VM dm X (.byte k x t) w) :
    w = .byte (ofInt X x) t ∧ k.isChar = true ∧ dm.inRange k x ∧ dm.width k ≤ X ∧
      (t = .indet → x = 0) := by
  cases h; exact ⟨rfl, by assumption, by assumption, by assumption, by assumption⟩

/-- A value that has a number is a word with that number. -/
theorem VM.num {dm : DataModel} {X : Nat} {v : Value} {x : Int} {w : Val} (h : VM dm X v w)
    (hx : v.num? = some x) : w.isWord = true ∧ w.bits X = ofInt X x ∧
      ∃ k, dm.inRange k x ∧ dm.width k ≤ X := by
  have hm : ∀ z : Int, ofInt X z % 2 ^ X = ofInt X z := fun z => by
    unfold ofInt
    have h1 : (0 : Int) < (2 : Int) ^ X := Int.pow_pos (by decide)
    have h2 := Int.emod_lt_of_pos z h1
    have h3 := Int.emod_nonneg z (Int.ne_of_gt h1)
    refine Nat.mod_eq_of_lt ?_
    have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
    omega
  cases h with
  | @int k x' hr hw => cases hx; exact ⟨rfl, hm _, k, hr, hw⟩
  | @byte k x' t hc hr hw _ =>
    cases t with
    | prov i => cases hx; exact ⟨rfl, hm _, k, hr, hw⟩
    | indet => cases hx
  | _ => cases hx

theorem VM.ptr_inv {dm : DataModel} {X : Nat} {p : Pointer} {w : Val}
    (h : VM dm X (.ptr p) w) : w = .ptr p ∧ p.addr < 2 ^ X := by
  cases h; exact ⟨rfl, by assumption⟩

theorem VM.int' {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} {n : Nat}
    (hr : dm.inRange k x) (hw : dm.width k ≤ X) (hn : n = ofInt X x) :
    VM dm X (.int k x) (.int n) := by
  subst hn; exact .int hr hw

/-- The registers after an instruction match if the destination does and
every other register but the scratch one is unchanged. -/
theorem RM.result {dm : DataModel} {X : Nat} {tmp : Temps} {r r' : Regs} {d s : Temp} {v : Value}
    (hrm : RM dm X tmp r) (hsv : tmp s = .void) (hd : VM dm X v (r' d))
    (ho : ∀ t, t ≠ d → t ≠ s → r' t = r t) : RM dm X (tmp.set d v) r' := by
  intro t
  simp only [Temps.set]
  split
  · subst t; exact hd
  · rename_i htd
    by_cases hts : t = s
    · subst t; rw [hsv]; exact .void _
    · rw [ho t htd hts]; exact hrm t

/-! ## Operations of the selection language -/

theorem set_same (r : Regs) (d : Temp) (w : Val) : r.set d w d = w := by
  simp [Sel.Regs.set]

theorem set_ne (r : Regs) {d t : Temp} (w : Val) (h : t ≠ d) : r.set d w t = r t := by
  simp [Sel.Regs.set, h]

theorem set_set (r : Regs) (d : Temp) (w w' : Val) : (r.set d w).set d w' = r.set d w' := by
  funext t; simp only [Sel.Regs.set]; split <;> rfl

theorem set_self {r : Regs} {d : Temp} {w : Val} (h : r d = w) : r.set d w = r := by
  funext t; simp only [Sel.Regs.set]; split
  · subst t; exact h.symm
  · rfl

theorem aluVal_int (X : Nat) (o : Sel.AluOp) (n b : Nat) :
    Sel.aluVal X o (.int n) b = .int (o.eval X (n % 2 ^ X) b) := by
  cases o <;> rfl

theorem aluVal_ptr_add (X : Nat) (p : Pointer) (b : Nat) :
    Sel.aluVal X .add (.ptr p) b = .ptr { p with addr := (p.addr + b) % 2 ^ X } := rfl

theorem aluVal_ptr {X : Nat} {o : Sel.AluOp} (h : o ≠ .add) (p : Pointer) (b : Nat) :
    Sel.aluVal X o (.ptr p) b = .int (o.eval X p.addr b) := by
  cases o <;> first | rfl | exact absurd rfl h

theorem aluVal_ne_add {X : Nat} {o : Sel.AluOp} (h : o ≠ .add) (w : Val) (b : Nat) :
    Sel.aluVal X o w b = .int (o.eval X (w.bits X) b) := by
  cases o <;> cases w <;> first | rfl | exact absurd rfl h

theorem bits_int (X n : Nat) : (Val.int n).bits X = n % 2 ^ X := rfl

theorem isWord_int (n : Nat) : (Val.int n).isWord = true := rfl

theorem isWord_ptr (p : Pointer) : (Val.ptr p).isWord = true := rfl

theorem VM.isWord_int {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} {w : Val}
    (h : VM dm X (.int k x) w) : w.isWord = true := by cases h; rfl

theorem VM.isWord_ptr {dm : DataModel} {X : Nat} {p : Pointer} {w : Val}
    (h : VM dm X (.ptr p) w) : w.isWord = true := by cases h; rfl

theorem bits_ptr (X : Nat) (p : Pointer) : (Val.ptr p).bits X = p.addr := rfl

section Ops

variable {c : Ctx Sel.Graph} {env : Env}

theorem execOps_nil (r : Regs) (m : Mem) : execOps c env [] r m = .ok (r, m) := rfl

theorem execOps_cons_of {o : Op} {os : List Op} {r : Regs} {m m1 : Mem} {w : Option Val}
    (h : o.eval c env r m = .ok (w, m1)) :
    execOps c env (o :: os) r m = execOps c env os (Sel.setDest r o.dest w) m1 := by
  simp only [execOps]; exact bind_of h

theorem exec_li (d : Temp) (n : Nat) (os : List Op) (r : Regs) (m : Mem) :
    execOps c env (.li d n :: os) r m =
      execOps c env os (r.set d (.int (n % 2 ^ Sel.xlen c))) m := rfl

theorem exec_mv (d a : Temp) (os : List Op) (r : Regs) (m : Mem) :
    execOps c env (.mv d a :: os) r m = execOps c env os (r.set d (r a)) m :=
  rfl

theorem exec_alu (o : Sel.AluOp) (d a b : Temp) (os : List Op) (r : Regs) (m : Mem)
    (ha : (r a).isWord = true) (hb : (r b).isWord = true) :
    execOps c env (.alu o d a b :: os) r m =
      execOps c env os (r.set d (Sel.aluVal (Sel.xlen c) o (r a) ((r b).bits (Sel.xlen c)))) m := by
  simp only [execOps, Sel.Op.eval, ha, hb, Bool.and_self, ↓reduceIte]; rfl

theorem exec_alui (o : Sel.AluOp) (d a : Temp) (imm : Int) (os : List Op) (r : Regs) (m : Mem)
    (ha : (r a).isWord = true) :
    execOps c env (.alui o d a imm :: os) r m =
      execOps c env os (r.set d (Sel.aluVal (Sel.xlen c) o (r a) (ofInt (Sel.xlen c) imm))) m := by
  simp only [execOps, Sel.Op.eval, ha, ↓reduceIte]; rfl

theorem exec_ext (d a : Temp) (sg : Bool) (w : Nat) (os : List Op) (r : Regs) (m : Mem)
    (ha : (r a).isWord = true) (hb : ∀ n t, r a ≠ .byte n t) :
    execOps c env (.ext d a sg w :: os) r m =
      execOps c env os (r.set d (.int (if sg then ofInt (Sel.xlen c)
        (Int.bmod ((r a).bits (Sel.xlen c)) (2 ^ w)) else (r a).bits (Sel.xlen c) % 2 ^ w))) m := by
  cases h : r a with
  | byte n t => exact absurd h (hb n t)
  | _ =>
    rw [h] at ha
    simp only [execOps, Sel.Op.eval, h, ha, ↓reduceIte]; rfl

/-- The low 8 bits of a value that carries a byte, extended: it still carries
it (§6.2.6.1p4). -/
theorem exec_ext_byte (d a : Temp) (sg : Bool) (os : List Op) (r : Regs) (m : Mem) {n : Nat}
    {t : safecc.C.ByteTag} (h : r a = .byte n t) :
    execOps c env (.ext d a sg 8 :: os) r m =
      execOps c env os (r.set d (.byte (if sg then ofInt (Sel.xlen c)
        (Int.bmod (n % 2 ^ Sel.xlen c : Nat) (2 ^ 8)) else n % 2 ^ Sel.xlen c % 2 ^ 8) t)) m := by
  simp only [execOps, Sel.Op.eval, h, ↓reduceIte]; rfl

/-- Any other number of bits: the number. -/
theorem exec_ext_num (d a : Temp) (sg : Bool) {w : Nat} (hw : w ≠ 8) (os : List Op) (r : Regs)
    (m : Mem) {n : Nat} {i : AllocId} (h : r a = .byte n (.prov i)) :
    execOps c env (.ext d a sg w :: os) r m =
      execOps c env os (r.set d (.int (if sg then ofInt (Sel.xlen c)
        (Int.bmod (n % 2 ^ Sel.xlen c : Nat) (2 ^ w)) else n % 2 ^ Sel.xlen c % 2 ^ w))) m := by
  simp only [execOps, Sel.Op.eval, h, hw, ↓reduceIte, Val.isWord]; rfl

theorem exec_la {d : Temp} {x : Ident} {os : List Op} {r : Regs} {m m1 : Mem} {p : Pointer}
    (h : lookupVar c env x m = .ok (p, m1)) :
    execOps c env (.la d x :: os) r m = execOps c env os (r.set d (.ptr p)) m1 := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval]
  rw [bind_of h]; rfl

theorem exec_lfun {d : Temp} {f : Ident} {os : List Op} {r : Regs} {m m1 : Mem} {v : Value}
    (h : funcVal c f m = .ok (v, m1)) :
    execOps c env (.lfun d f :: os) r m =
      execOps c env os (r.set d (Sel.ofValue (Sel.xlen c) v)) m1 := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval]
  rw [bind_of h]; rfl

theorem exec_toInt_byte {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat}
    {t : safecc.C.ByteTag} (h : r a = .byte n t) :
    execOps c env (.toInt d a true :: os) r m = execOps c env os (r.set d (.byte n t)) m := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]; rfl

theorem exec_toInt_num {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat}
    {i : AllocId} (h : r a = .byte n (.prov i)) :
    execOps c env (.toInt d a false :: os) r m = execOps c env os (r.set d (.int n)) m := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]; rfl

theorem exec_toInt_int {d a : Temp} {bt : Bool} {os : List Op} {r : Regs} {m : Mem} {n : Nat}
    (h : r a = .int n) :
    execOps c env (.toInt d a bt :: os) r m = execOps c env os (r.set d (.int n)) m := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]; rfl

theorem exec_toInt_ptr {d a : Temp} {bt : Bool} {os : List Op} {r : Regs} {m m1 : Mem} {p : Pointer} {n : Nat}
    (h : r a = .ptr p) (he : exposeAddr p m = .ok (n, m1)) :
    execOps c env (.toInt d a bt :: os) r m =
      execOps c env os (r.set d (.int (n % 2 ^ Sel.xlen c))) m1 := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]
  rw [bind_of he]; rfl

theorem exec_toPtr_int {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat}
    (h : r a = .int n) :
    execOps c env (.toPtr d a :: os) r m =
      execOps c env os (r.set d (.ptr (m.intToPtr (n % 2 ^ Sel.xlen c)))) m := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]; rfl

theorem exec_toPtr_num {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat} {i : AllocId}
    (h : r a = .byte n (.prov i)) :
    execOps c env (.toPtr d a :: os) r m =
      execOps c env os (r.set d (.ptr (m.intToPtr (n % 2 ^ Sel.xlen c)))) m := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]; rfl

theorem exec_toPtr_ptr {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {p : Pointer}
    (h : r a = .ptr p) :
    execOps c env (.toPtr d a :: os) r m = execOps c env os (r.set d (.ptr p)) m := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h]; rfl

theorem fitsTy_isFloat {X : Nat} {dm : DataModel} {t : CType} (h : Select.fitsTy X dm t = true) :
    t.isFloat = false := by
  cases t <;> first | rfl | simp [Select.fitsTy] at h

theorem exec_load {d a : Temp} {t : CType} {off : Int} {os : List Op} {r : Regs} {m m1 : Mem}
    {p : Pointer} {v : Value} (hf : t.isFloat = false) (h : r a = .ptr p)
    (hl : loadVal c t (Sel.offset c p off) m = .ok (v, m1)) :
    execOps c env (.load d t a off :: os) r m =
      execOps c env os (r.set d (Sel.ofValue (Sel.xlen c) v)) m1 := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h, Sel.asPtr]
  rw [bind_of (pure_eq p m), show Sel.loadObj c t = loadVal c t by
    funext p; simp [Sel.loadObj, hf], bind_of hl]; rfl

theorem exec_store {a b : Temp} {t : CType} {off : Int} {os : List Op} {r : Regs} {m m1 : Mem}
    {p : Pointer} (h : r a = .ptr p)
    (hs : storeVal c t (Sel.offset c p off) (Sel.toValue c.dm t (r b)) m = .ok ((), m1)) :
    execOps c env (.store t a off b :: os) r m = execOps c env os r m1 := by
  refine execOps_cons_of (w := none) ?_
  simp only [Op.eval, h, Sel.asPtr]
  rw [bind_of (pure_eq p m), bind_of hs]; rfl

theorem exec_vload {d a : Temp} {k : CType} {os : List Op} {r : Regs} {m m1 : Mem}
    {p : Pointer} {v : Value} (h : r a = .ptr p) (hl : volatileRead c k p m = .ok (v, m1)) :
    execOps c env (.vload d k a :: os) r m =
      execOps c env os (r.set d (Sel.ofValue (Sel.xlen c) v)) m1 := by
  refine execOps_cons_of (w := some _) ?_
  simp only [Op.eval, h, Sel.asPtr]
  rw [bind_of (pure_eq p m), bind_of hl]; rfl

theorem exec_vstore {a b : Temp} {k : CType} {os : List Op} {r : Regs} {m m1 : Mem}
    {p : Pointer} {v : Value} (h : r a = .ptr p)
    (hs : volatileWrite c k p (Sel.toValue c.dm k (r b)) m = .ok (v, m1)) :
    execOps c env (.vstore k a b :: os) r m = execOps c env os r m1 := by
  refine execOps_cons_of (w := none) ?_
  simp only [Op.eval, h, Sel.asPtr]
  rw [bind_of (pure_eq p m), bind_of hs]; rfl

theorem offset_zero {p : Pointer} (h : p.addr < 2 ^ Sel.xlen c) : Sel.offset c p 0 = p := by
  unfold Sel.offset
  rw [Int.add_zero, ofInt_ofNat h]

/-- Extending the low bits is the conversion to the kind (§6.3.1.3). -/
theorem ext_convert {X : Nat} {dm : DataModel} {k : IntKind} {n : Nat} (hb : k ≠ .bool)
    (hn : n < 2 ^ X) :
    (if dm.isSigned k then ofInt X (Int.bmod n (2 ^ dm.width k)) else n % 2 ^ dm.width k) =
      ofInt X (dm.convert k n) := by
  unfold DataModel.convert
  simp only [hb, ↓reduceIte]
  split
  · rfl
  · rw [show ((n : Int) % (2 : Int) ^ dm.width k) = ((n % 2 ^ dm.width k : Nat) : Int) by
        rw [Int.natCast_emod, Int.natCast_pow]; rfl]
    exact (ofInt_ofNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)).symm

/-- Converting the word in `a` to kind `k` (`Select.wrap`). -/
theorem exec_wrap {X : Nat} (hx : Sel.xlen c = X) (hX : 8 ≤ X) {dm : DataModel} {k : IntKind}
    {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat}
    (hk : dm.width k ≤ X) (hra : r a = .int n) (hn : n < 2 ^ X) :
    execOps c env (Select.wrap X dm k d a ++ os) r m =
      execOps c env os (r.set d (.int (ofInt X (dm.convert k n)))) m := by
  have hnm : n % 2 ^ X = n := Nat.mod_eq_of_lt hn
  unfold Select.wrap
  split
  · rename_i hb
    subst hb
    simp only [List.cons_append, List.nil_append, exec_alui, hx, hra, set_same, set_set,
      aluVal_int, Sel.AluOp.eval, ofInt_one (by omega : 1 ≤ X), hnm, isWord_int]
    congr 3
    unfold DataModel.convert
    by_cases h0 : n = 0
    · subst h0
      have h1 : 1 % 2 ^ X = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [h1]; rfl
    · have : ¬ ((n : Int) = 0) := by omega
      simp only [↓reduceIte, this]
      have h1 : ¬ n < 1 := by omega
      simp only [h1, ↓reduceIte, Nat.zero_mod, ofInt_one (by omega : 1 ≤ X)]
      rfl
  · rename_i hb
    split
    · rename_i hwX
      have hw : dm.width k = X := by omega
      have he : ofInt X (dm.convert k n) = n := by
        rw [ofInt_eq_of_cong (cong_convert _ hb hw)]; exact ofInt_ofNat hn
      rw [he]
      split
      · rename_i hda; subst hda; rw [set_self hra]; rfl
      · rw [List.cons_append, exec_mv, hra]; rfl
    · rw [List.cons_append, exec_ext _ _ _ _ _ _ _ (by rw [hra]; rfl)
        (by rw [hra]; intros; nofun), hra, bits_int, hx, hnm]
      congr 3
      exact ext_convert hb hn

/-- The same for a value that carries a byte, to a character type: it still
carries it (§6.2.6.1p4). -/
theorem exec_wrap_byte {X : Nat} (hx : Sel.xlen c = X) {dm : DataModel} {k : IntKind}
    {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat} {t : safecc.C.ByteTag}
    (hc : k.isChar = true) (hk : dm.width k ≤ X) (hra : r a = .byte n t) (hn : n < 2 ^ X) :
    execOps c env (Select.wrap X dm k d a ++ os) r m =
      execOps c env os (r.set d (.byte (ofInt X (dm.convert k n)) t)) m := by
  have hnm : n % 2 ^ X = n := Nat.mod_eq_of_lt hn
  have hb : k ≠ .bool := by rintro rfl; cases hc
  have h8 : dm.width k = 8 := by cases k <;> first | rfl | cases hc
  unfold Select.wrap
  simp only [hb, ↓reduceIte]
  split
  · rename_i hwX
    have he : ofInt X (dm.convert k n) = n := by
      rw [ofInt_eq_of_cong (cong_convert _ hb (by omega))]; exact ofInt_ofNat hn
    rw [he]
    split
    · rename_i hda; subst hda; rw [set_self hra]; rfl
    · rw [List.cons_append, exec_mv, hra]; rfl
  · rw [List.cons_append, h8, exec_ext_byte _ _ _ _ _ _ hra, hx, hnm]
    congr 3
    rw [← ext_convert hb hn, h8]

/-- The same for one with a number, to any kind: the word is that of the
number. -/
theorem exec_wrap_num {X : Nat} (hx : Sel.xlen c = X) (hX : 8 ≤ X) {dm : DataModel} {k : IntKind}
    {d a : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat} {i : AllocId}
    (hk : dm.width k ≤ X) (hra : r a = .byte n (.prov i)) (hn : n < 2 ^ X) :
    ∃ w, execOps c env (Select.wrap X dm k d a ++ os) r m = execOps c env os (r.set d w) m ∧
      (w = .int (ofInt X (dm.convert k n)) ∨ w = .byte (ofInt X (dm.convert k n)) (.prov i)) := by
  have hnm : n % 2 ^ X = n := Nat.mod_eq_of_lt hn
  by_cases hc : k.isChar = true
  · exact ⟨_, exec_wrap_byte hx hc hk hra hn, .inr rfl⟩
  · by_cases hb : k = .bool
    · subst hb
      refine ⟨_, ?_, .inl rfl⟩
      have hal : ∀ b, Sel.aluVal X .sltu (.byte n (.prov i)) b = .int (Sel.AluOp.sltu.eval X (n % 2 ^ X) b) :=
        fun _ => rfl
      have hw1 : (Val.byte n (.prov i)).isWord = true := rfl
      simp only [Select.wrap, ↓reduceIte, List.cons_append, List.nil_append, exec_alui, hx, hra,
        set_same, set_set, hal, hw1, aluVal_int, Sel.AluOp.eval, ofInt_one (by omega : 1 ≤ X), hnm,
        isWord_int]
      congr 3
      unfold DataModel.convert
      by_cases h0 : n = 0
      · subst h0
        have h1 : 1 % 2 ^ X = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [h1]; rfl
      · have : ¬ ((n : Int) = 0) := by omega
        simp only [↓reduceIte, this]
        have h1 : ¬ n < 1 := by omega
        simp only [h1, ↓reduceIte, Nat.zero_mod, ofInt_one (by omega : 1 ≤ X)]
        rfl
    · unfold Select.wrap
      simp only [hb, ↓reduceIte]
      split
      · rename_i hwX
        have he : ofInt X (dm.convert k n) = n := by
          rw [ofInt_eq_of_cong (cong_convert _ hb (by omega))]; exact ofInt_ofNat hn
        rw [he]
        refine ⟨_, ?_, .inr rfl⟩
        split
        · rename_i hda; subst hda; rw [set_self hra]; rfl
        · rw [List.cons_append, exec_mv, hra]; rfl
      · rename_i hwX
        by_cases h8 : dm.width k = 8
        · refine ⟨_, ?_, .inr rfl⟩
          rw [List.cons_append, h8, exec_ext_byte _ _ _ _ _ _ hra, hx, hnm]
          congr 3
          rw [← ext_convert hb hn, h8]
        · refine ⟨_, ?_, .inl rfl⟩
          rw [List.cons_append, exec_ext_num _ _ _ h8 _ _ _ hra, hx, hnm]
          congr 3
          exact ext_convert hb hn

/-- An operation whose operand is its destination takes the number of a value
that carries a byte. -/
theorem exec_alu_num {o : Sel.AluOp} {s b : Temp} {os : List Op} {r : Regs} {m : Mem} {n : Nat}
    {i : AllocId} (hb : b ≠ s) (hw : (r b).isWord = true) :
    execOps c env (.alu o s s b :: os) (r.set s (.byte n (.prov i))) m =
      execOps c env (.alu o s s b :: os) (r.set s (.int n)) m := by
  rw [exec_alu _ _ _ _ _ _ _ (by rw [set_same]; rfl) (by rw [set_ne _ _ hb]; exact hw),
    exec_alu _ _ _ _ _ _ _ (by rw [set_same]; rfl) (by rw [set_ne _ _ hb]; exact hw)]
  simp only [set_same, set_ne _ _ hb, set_set]
  cases o <;> rfl

/-- An arithmetic operator: its operation, wrapped if needed. -/
theorem exec_arith {X : Nat} (hx : Sel.xlen c = X) {dm : DataModel} (hd : DMOK dm X)
    {op : DataModel.ArithOp} {k ky : IntKind} {x y z : Int} {d a b : Temp} {os : List Op}
    {r : Regs} {m : Mem} (hxr : dm.inRange k x) (hw : dm.width k ≤ X)
    (hyr : dm.inRange ky y) (hwy : dm.width ky ≤ X) (hky : op.isShift = false → ky = k)
    (hra : r a = .int (ofInt X x)) (hrb : r b = .int (ofInt X y))
    (h : dm.arith op k x y = .ok z) :
    execOps c env (.alu (Select.aluOf dm op k) d a b ::
        ((if Select.needsWrap op then Select.wrap X dm k d d else []) ++ os)) r m =
      execOps c env os (r.set d (.int (ofInt X z))) m := by
  obtain ⟨hlt, hz⟩ := arith_word hd hxr hw hyr hwy hky h
  rw [exec_alu _ _ _ _ _ _ _ (by rw [hra]; rfl) (by rw [hrb]; rfl), hra, hrb, aluVal_int, bits_int,
    hx, ofInt_mod, ofInt_mod]
  split
  · rename_i hn
    rw [exec_wrap hx hd.pos hw (set_same _ _ _) hlt, set_set, hz]
    simp only [hn, ↓reduceIte]
  · rename_i hn
    rw [List.nil_append, hz]
    simp only [hn, Bool.false_eq_true, ↓reduceIte]

/-- A comparison (`Select.compare`) of words that compare as the integers
`xa` and `xb` do. -/
theorem exec_compare {X : Nat} (hx : Sel.xlen c = X) (hX : 8 ≤ X) {op : DataModel.CmpOp}
    {signed : Bool} {d a b : Temp} {os : List Op} {r : Regs} {m : Mem} {A B : Nat} {xa xb : Int}
    (hwa : (r a).isWord = true) (hwb : (r b).isWord = true)
    (ha : (r a).bits X = A) (hb : (r b).bits X = B) (hA : A < 2 ^ X) (hB : B < 2 ^ X)
    (hlt : (if signed then Sel.AluOp.slt else Sel.AluOp.sltu).eval X A B = if xa < xb then 1 else 0)
    (hlt' : (if signed then Sel.AluOp.slt else Sel.AluOp.sltu).eval X B A = if xb < xa then 1 else 0)
    (heq : A = B ↔ xa = xb) :
    execOps c env (Select.compare op signed d a b ++ os) r m =
      execOps c env os (r.set d (.int (if DataModel.cmpBool op xa xb then 1 else 0))) m := by
  have h1 : 1 < 2 ^ X := Nat.one_lt_two_pow (by omega)
  have hm1 : 1 % 2 ^ X = 1 := Nat.mod_eq_of_lt h1
  have hne : ∀ o : Sel.AluOp, o = .slt ∨ o = .sltu ∨ o = .xor → o ≠ .add := by
    rintro o (rfl | rfl | rfl) <;> decide
  have hlt_ne : (if signed then Sel.AluOp.slt else Sel.AluOp.sltu) ≠ .add := by
    split <;> decide
  have hxor : ∀ n : Nat, n < 2 → (n % 2 ^ X) ^^^ 1 = if n = 0 then 1 else 0 := by
    intro n hn
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl
  have hif : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : Nat) < 2 := by
    intro p _; split <;> omega
  have hx1 : ofInt X 1 = 1 := ofInt_one (by omega)
  cases op <;>
    simp only [Select.compare, List.cons_append, List.nil_append, exec_alu, exec_alui, hx,
      aluVal_ne_add hlt_ne, aluVal_ne_add (show Sel.AluOp.xor ≠ .add by decide),
      aluVal_ne_add (show Sel.AluOp.sltu ≠ .add by decide), set_same, set_set, ha, hb, hlt, hlt',
      bits_int, hx1, DataModel.cmpBool, hwa, hwb, isWord_int] <;> congr 3
  · simp only [decide_eq_true_eq]
  · rw [Sel.AluOp.eval, hxor _ (hif _)]
    by_cases h : xb < xa
    · have : ¬ xa ≤ xb := by omega
      simp [h, this]
    · have : xa ≤ xb := by omega
      simp [h, this]
  · simp only [decide_eq_true_eq, gt_iff_lt]
  · rw [Sel.AluOp.eval, hxor _ (hif _)]
    by_cases h : xa < xb
    · have : ¬ xa ≥ xb := by omega
      simp [h, this]
    · have : xa ≥ xb := by omega
      simp [h, this]
  all_goals
    have hl : A ^^^ B < 2 ^ X := Nat.xor_lt_two_pow hA hB
    simp only [Sel.AluOp.eval, Nat.mod_eq_of_lt hl]
    by_cases h : xa = xb
    · have : A = B := heq.2 h
      subst this
      first | (simp [h, Nat.xor_self]; done) | simp [h, Nat.xor_self, hm1]
    · have : A ^^^ B ≠ 0 := fun h0 => h (heq.1 (nat_xor_eq_zero.1 h0))
      have : ¬ A ^^^ B < 1 := by omega
      first | (simp [h, this]; done) | simp [h, this, hm1]

end Ops

theorem ptrEq_ok {m : Mem} {p q : Pointer} {b : Bool} (h : m.ptrEq p q = .ok b) :
    b = (p.addr == q.addr) := by
  unfold Mem.ptrEq at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem int01 {dm : DataModel} {X : Nat} (hdm : DMOK dm X) :
    dm.inRange .int 0 ∧ dm.inRange .int 1 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := hdm.conforms.1
  unfold DataModel.inRange; omega

theorem vm_intVal {dm : DataModel} {X : Nat} (hdm : DMOK dm X) (b : Bool) :
    VM dm X (intVal b) (.int (if b then 1 else 0)) := by
  have := int01 hdm
  cases b
  · exact VM.int' this.1 hdm.int rfl
  · exact VM.int' this.2 hdm.int (ofInt_one (by have := hdm.pos; omega)).symm

/-- The truth of a scalar (§6.5.13) is that of its word. -/
theorem truth_ok {dm : DataModel} {X : Nat} {v : Value} {w : Val} {m m1 : Mem} {b : Bool}
    (hdm : DMOK dm X) (hv : VM dm X v w) (h : truth v m = .ok (b, m1)) :
    m1 = m ∧ (b = true ↔ w.bits X ≠ 0) ∧ w.isWord = true := by
  unfold truth at h
  cases hv with
  | @byte k x t hc hr hw _ =>
    cases t with
    | indet => obtain ⟨_, _, h1, -⟩ := bind_ok h; exact (throw_ok h1).elim
    | prov i =>
      obtain ⟨rfl, rfl⟩ := pure_ok (show (pure (x != 0) : Act Bool) m = _ from h)
      refine ⟨rfl, ?_, rfl⟩
      rw [show (Val.byte (ofInt X x) (.prov i)).bits X = ofInt X x % 2 ^ X from rfl, ofInt_mod]
      have := ofInt_eq_zero hdm hr hw
      simp only [bne_iff_ne, ne_eq]
      exact not_congr this.symm
  | int hr hw =>
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, ?_, rfl⟩
    rw [bits_int, ofInt_mod]
    have := ofInt_eq_zero hdm hr hw
    simp only [bne_iff_ne, ne_eq]
    exact not_congr this.symm
  | ptr hp =>
    obtain ⟨_, m2, hg, h2⟩ := bind_ok h
    cases hg
    obtain ⟨b', m3, h1, h3⟩ := bind_ok h2
    obtain ⟨he, hm⟩ := liftUB_ok h1
    subst m3
    obtain ⟨rfl, rfl⟩ := pure_ok h3
    refine ⟨rfl, ?_, rfl⟩
    rw [ptrEq_ok he, bits_ptr]
    simp [Pointer.null]
  | _ => cases h

theorem volatileLoad_ok {B : Type} {ctx : Ctx B} {X : Nat} {k : IntKind} {p : Pointer}
    {m m1 : Mem} {v : Value} (hdm : DMOK ctx.dm X) (hw : ctx.dm.width k ≤ X)
    (h : volatileLoad ctx k p m = .ok (v, m1)) : VM ctx.dm X v (Sel.ofValue X v) := by
  unfold volatileLoad at h
  obtain ⟨sa, m2, hsa, h⟩ := bind_ok h
  obtain ⟨hsz, rfl⟩ := sizeAlignOf_ok hsa
  obtain ⟨sz, al⟩ := sa
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, h1, _⟩ := bind_ok h
      cases h1
    · obtain ⟨m0, _, hg, h1⟩ := bind_ok h
      cases hg
      split at h1
      · rename_i hk
        subst hk
        obtain ⟨x, _, hx, h2⟩ := bind_ok h1
        obtain ⟨_, _, _, h3⟩ := bind_ok h2
        obtain ⟨rfl, rfl⟩ := pure_ok h3
        split at hx
        · rename_i hn
          obtain ⟨rfl, -⟩ := pure_ok hx
          refine .int ?_ hw
          have hw1 : ctx.dm.width .bool = 1 := rfl
          simp only [safecc.C.DataModel.inRange, safecc.C.DataModel.minValue,
            safecc.C.DataModel.maxValue, safecc.C.DataModel.isSigned, hw1, Bool.false_eq_true,
            ↓reduceIte]
          omega
        · cases hx
      · obtain ⟨x, _, hx, h2⟩ := bind_ok h1
        obtain ⟨_, _, _, h3⟩ := bind_ok h2
        obtain ⟨rfl, rfl⟩ := pure_ok h3
        obtain ⟨rfl, -⟩ := pure_ok hx
        exact .int (ctx.dm.convert_inRange k _ (hdm.widths k)) hw
  · obtain ⟨w, m3, hl, h1⟩ := bind_ok h
    obtain ⟨x, m4, hai, h2⟩ := bind_ok h1
    obtain ⟨_, _, _, h3⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h3
    exact (loadVal_vm hdm (t := .int k) (by simpa [Select.fitsTy, Select.fits] using hw) hl).1

theorem volatilePtrLoad_ok {B : Type} {ctx : Ctx B} {X : Nat} {q : safecc.C.Quals} {t : CType} {p : Pointer}
    {m m1 : Mem} {v : Value} (hdm : DMOK ctx.dm X)
    (h : volatilePtrLoad ctx (.pointer q t) p m = .ok (v, m1)) :
    VM ctx.dm X v (Sel.ofValue X v) := by
  unfold volatilePtrLoad at h
  obtain ⟨⟨s, al⟩, m2, h1, h⟩ := bind_ok h
  obtain ⟨w, m3, h2, h⟩ := bind_ok h
  have hw := (loadVal_vm hdm rfl h2).1
  cases w with
  | ptr r =>
    obtain ⟨r', m4, h3, h⟩ := bind_ok h
    cases h3
    obtain ⟨_, m5, _, h⟩ := bind_ok h
    cases h
    exact hw
  | _ => obtain ⟨_, _, h3, -⟩ := bind_ok h; cases h3

theorem volatilePtrStore_ok {B : Type} {ctx : Ctx B} {t : CType} {p : Pointer} {v w : Value}
    {m m1 : Mem} (h : volatilePtrStore ctx t p v m = .ok (w, m1)) : ∃ q, v = .ptr q ∧ w = v := by
  unfold volatilePtrStore at h
  obtain ⟨⟨s, al⟩, m2, h1, h⟩ := bind_ok h
  cases v with
  | ptr r =>
    obtain ⟨r', m4, h3, h⟩ := bind_ok h
    cases h3
    obtain ⟨_, m5, _, h⟩ := bind_ok h
    obtain ⟨_, m6, _, h⟩ := bind_ok h
    cases h
    exact ⟨_, rfl, rfl⟩
  | _ => obtain ⟨_, _, h3, -⟩ := bind_ok h; cases h3

theorem volatileStore_congr {B : Type} {ctx : Ctx B} {k k1 k2 : IntKind} {p : Pointer}
    {y1 y2 : Int} (h : ctx.dm.convert k y1 = ctx.dm.convert k y2) :
    volatileStore ctx k p (.int k1 y1) = volatileStore ctx k p (.int k2 y2) := by
  simp only [volatileStore, asIntFor, asInt, asPromInt, ite_self, pure_bind, h, convTag]

theorem volatileStore_congr' {B : Type} {ctx : Ctx B} {k k1 k2 : IntKind} {p : Pointer}
    {y1 y2 : Int} {i : AllocId} (hc : k.isChar = true)
    (h : ctx.dm.convert k y1 = ctx.dm.convert k y2) :
    volatileStore ctx k p (.byte k1 y1 (.prov i)) = volatileStore ctx k p (.byte k2 y2 (.prov i)) := by
  simp only [volatileStore, asIntFor, hc, ↓reduceIte, asInt, tagInt, pure_bind, h, convTag]

theorem volatileStore_ok {B : Type} {ctx : Ctx B} {k : IntKind} {p : Pointer} {v w : Value}
    {m m1 : Mem} (h : volatileStore ctx k p v m = .ok (w, m1)) :
    (∃ k' y, v = .int k' y ∧ w = .int k (ctx.dm.convert k y)) ∨
      ∃ k' y i, v = .byte k' y (.prov i) ∧ k.isChar = true ∧
        w = .byte k (ctx.dm.convert k y) (.prov i) := by
  unfold volatileStore at h
  obtain ⟨sa, m2, hsa, h1⟩ := bind_ok h
  obtain ⟨hsz, hm⟩ := sizeAlignOf_ok hsa
  subst hm
  obtain ⟨sz, al⟩ := sa
  dsimp only at h1
  obtain ⟨y, m3, hai, h2⟩ := bind_ok h1
  have hw : w = convTag k (ctx.dm.convert k y) v := by
    split at h2
    · split at h2
      · obtain ⟨_, _, h3, _⟩ := bind_ok h2; exact (throw_ok h3).elim
      · obtain ⟨_, _, _, h3⟩ := bind_ok h2; exact (pure_ok h3).1
    · obtain ⟨_, _, _, h3⟩ := bind_ok h2
      obtain ⟨_, _, _, h4⟩ := bind_ok h3
      exact (pure_ok h4).1
  subst hw
  unfold asIntFor at hai
  split at hai
  · rename_i hc
    obtain ⟨hv, -⟩ := asInt_ok hai
    cases v with
    | int k' x => cases hv; exact .inl ⟨k', _, rfl, rfl⟩
    | byte k' x t =>
      cases t with
      | prov i => cases hv; exact .inr ⟨k', _, i, rfl, hc, rfl⟩
      | indet => cases hv
    | _ => cases hv
  · obtain ⟨⟨k', rfl⟩, -⟩ := asPromInt_ok hai
    exact .inl ⟨k', y, rfl, rfl⟩

theorem bind_congr_ok {α β : Type} {x x' : Act α} {f : α → Act β} {m m' : Mem} {b : β}
    (hx : ∀ a m1, x m = .ok (a, m1) → x' m = .ok (a, m1)) (h : (x >>= f) m = .ok (b, m')) :
    (x' >>= f) m = .ok (b, m') := by
  obtain ⟨a, m1, h1, h2⟩ := bind_ok h
  rw [bind_of (hx a m1 h1)]; exact h2

/-- Encoding a value or the C value of its register gives the same bytes. -/
theorem encodeVal_vm {B : Type} {ctx : Ctx B} {X : Nat} {t : CType} {sz : Nat} {v : Value}
    {w : Val} {m m1 : Mem} {bs : List safecc.C.MemByte} (hdm : DMOK ctx.dm X)
    (hfit : Select.fitsTy X ctx.dm t = true) (hv : VM ctx.dm X v w)
    (h : encodeVal ctx t sz v m = .ok (bs, m1)) :
    encodeVal ctx t sz (Sel.toValue ctx.dm t w) m = .ok (bs, m1) := by
  cases hv with
  | int hr hw =>
    cases t with
    | int k =>
      have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hfit
      simp only [Sel.toValue, encodeVal] at h ⊢
      rw [convert_convert _ (hdm.widths k), convert_ofInt_of hdm hr hw hwk]
      exact h
    | float _ => simp [Select.fitsTy] at hfit
    | _ => unfold encodeVal at h; cases h
  | @byte k' x tg hc hr hw _ =>
    cases t with
    | int k =>
      have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hfit
      simp only [encodeVal] at h
      split at h
      · rename_i hk
        have hk' : k.isChar = true := hk
        simp only [Sel.toValue, hk', encodeVal, ↓reduceIte]
        rw [convert_ofInt_of hdm hr hw hwk, tagByte_convert hk']
        exact h
      · cases h
    | float _ => simp [Select.fitsTy] at hfit
    | _ => unfold encodeVal at h; cases h
  | ptr _ => exact h
  | agg _ =>
    cases t with
    | float _ => simp [Select.fitsTy] at hfit
    | _ => exact h
  | void _ =>
    cases t with
    | float _ => simp [Select.fitsTy] at hfit
    | _ => unfold encodeVal at h; cases h
  | missing => exact h

theorem storeVal_int_congr {B : Type} {ctx : Ctx B} {k k1 k2 : IntKind} {p : Pointer}
    {y1 y2 : Int} (h : ctx.dm.convert k y1 = ctx.dm.convert k y2) :
    storeVal ctx (.int k) p (.int k1 y1) = storeVal ctx (.int k) p (.int k2 y2) := by
  simp only [storeVal, h]

theorem stuck_bind_ok {α β : Type} {msg : String} {f : α → Act β} {m m' : Mem} {b : β}
    (h : (stuck msg >>= f) m = .ok (b, m')) : False := by
  obtain ⟨_, _, h1, _⟩ := bind_ok h
  exact throw_ok h1

/-- Storing a value or the C value of its register does the same. -/
theorem storeVal_vm {B : Type} {ctx : Ctx B} {X : Nat} {t : CType} {p : Pointer} {v : Value}
    {w : Val} {m m1 : Mem} {u : Unit} (hdm : DMOK ctx.dm X)
    (hfit : Select.fitsTy X ctx.dm t = true) (hv : VM ctx.dm X v w)
    (h : storeVal ctx t p v m = .ok (u, m1)) :
    storeVal ctx t p (Sel.toValue ctx.dm t w) m = .ok (u, m1) := by
  cases hv with
  | @int k' x hr hw =>
    cases t with
    | int k =>
      have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hfit
      simp only [Sel.toValue]
      rw [storeVal_int_congr (k2 := k') (y2 := x)
        (by rw [convert_convert _ (hdm.widths k), convert_ofInt_of hdm hr hw hwk])]
      exact h
    | float _ => simp [Select.fitsTy] at hfit
    | _ =>
      unfold storeVal at h
      obtain ⟨sa, m2, _, h1⟩ := bind_ok h
      obtain ⟨sz, al⟩ := sa
      exact (stuck_bind_ok h1).elim
  | @byte k' x tg hc hr hw _ =>
    unfold storeVal at h
    obtain ⟨sa, m2, h0, h1⟩ := bind_ok h
    obtain ⟨sz, al⟩ := sa
    cases t with
    | int k =>
      have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hfit
      dsimp only at h1
      split at h1
      · rename_i hk
        have hk' : k.isChar = true := hk
        unfold storeVal
        rw [bind_of h0]
        simp only [Sel.toValue, hk', ↓reduceIte]
        rw [convert_ofInt_of hdm hr hw hwk, tagByte_convert hk']
        exact h1
      · exact (stuck_bind_ok h1).elim
    | float _ => simp [Select.fitsTy] at hfit
    | _ => exact (stuck_bind_ok h1).elim
  | ptr _ => exact h
  | agg _ =>
    cases t with
    | float _ => simp [Select.fitsTy] at hfit
    | _ => exact h
  | void _ =>
    unfold storeVal at h
    obtain ⟨sa, m2, _, h1⟩ := bind_ok h
    obtain ⟨sz, al⟩ := sa
    cases t with
    | float _ => simp [Select.fitsTy] at hfit
    | _ => exact (stuck_bind_ok h1).elim
  | missing => exact h

theorem decodeInt_encode_convert {dm : DataModel} {k : IntKind} (x : Int) (hw : 0 < dm.width k) :
    Mem.decodeInt dm k (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)) = .ok (dm.convert k x) := by
  by_cases hb : k = .bool
  · subst hb
    have hc : dm.convert .bool x = 0 ∨ dm.convert .bool x = 1 := by
      unfold DataModel.convert; simp only [↓reduceIte]; split <;> simp
    unfold Mem.decodeInt Mem.encodeInt
    rw [Mem.byteValues_map]
    simp only [bind, Except.bind, ↓reduceIte, pure, Except.pure, Mem.leValue_leBytes]
    rcases hc with h0 | h0 <;> rw [h0] <;> simp [DataModel.sizeOf]
  · exact Mem.decodeInt_encodeInt dm k _ hb hw (dm.convert_inRange k x hw)

theorem decodePtr_encodePtr (m : Mem) {s : Nat} {q : Pointer} (hs : 0 < s) (h : q.addr < 256 ^ s) :
    m.decodePtr (Mem.encodePtr s q) = .ok q := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  unfold Mem.decodePtr Mem.encodePtr
  rw [Mem.byteValues_map]
  have hl : Mem.leValue (Mem.leBytes (s' + 1) q.addr) = q.addr := by
    rw [Mem.leValue_leBytes, Nat.mod_eq_of_lt h]
  simp only [bind, Except.bind, hl, pure, Except.pure]
  rw [show Mem.leBytes (s' + 1) q.addr = UInt8.ofNat (q.addr % 256) :: Mem.leBytes s' (q.addr / 256)
    from rfl]
  simp

/-- What `regVal` gives (§6.5.16.1p2): the conversion of an integer to the
object's kind, or the value itself. -/
theorem regVal_ok {B : Type} {ctx : Ctx B} {X : Nat} {t : CType} {v v' : Value} {w : Val}
    {m m1 : Mem} (hdm : DMOK ctx.dm X) (hfit : Select.fitsTy X ctx.dm t = true) (hv : VM ctx.dm X v w)
    (h : regVal ctx t v m = .ok (v', m1)) :
    m1 = m ∧ (∀ k, t = .int k → (∃ k' x, v = .int k' x ∧ v' = .int k (ctx.dm.convert k x)) ∨
        ∃ k' x tg, v = .byte k' x tg ∧ v' = .byte k (ctx.dm.convert k x) tg ∧ k.isChar = true) ∧
      ((∀ k, t ≠ .int k) → v' = v) := by
  unfold regVal at h
  obtain ⟨sa, m2, hsa, h1⟩ := bind_ok h
  obtain ⟨hsz, hm⟩ := sizeAlignOf_ok hsa
  subst hm
  obtain ⟨sz, al⟩ := sa
  dsimp only at h1
  obtain ⟨bs, m3, he, h2⟩ := bind_ok h1
  cases t with
  | int k =>
    simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hsz
    obtain ⟨rfl, rfl⟩ := hsz
    cases v with
    | int k' x =>
      simp only [encodeVal] at he
      obtain ⟨rfl, rfl⟩ := pure_ok he
      unfold decodeVal at h2
      obtain ⟨_, _, hg, h3⟩ := bind_ok h2
      cases hg
      obtain ⟨hy, rfl⟩ := liftUB_ok h3
      rw [decodeIntVal_encodeInt, decodeInt_encode_convert x (hdm.widths k)] at hy
      cases hy
      exact ⟨rfl, fun k1 hk => .inl ⟨k', x, rfl, by cases hk; rfl⟩, fun hk => absurd rfl (hk k)⟩
    | byte k' x tg =>
      obtain ⟨-, -, -, -, hz⟩ := VM.byte_inv hv
      simp only [encodeVal] at he
      split at he
      · rename_i hk
        have hk' : k.isChar = true := hk
        obtain ⟨rfl, rfl⟩ := pure_ok he
        unfold decodeVal at h2
        obtain ⟨_, _, hg, h3⟩ := bind_ok h2
        cases hg
        obtain ⟨hy, rfl⟩ := liftUB_ok h3
        unfold decodeIntVal at hy
        rw [ite_eq_left hk, byteTag_tagByte hk' hz] at hy
        cases hy
        exact ⟨rfl, fun k1 hk1 => .inr ⟨k', x, tg, rfl, by cases hk1; exact ⟨rfl, hk'⟩⟩,
          fun hk => absurd rfl (hk k)⟩
      · cases he
    | _ => simp only [encodeVal] at he <;> first | exact (throw_ok he).elim | cases he
  | pointer qs pt =>
    simp only [safecc.C.sizeAlign, Option.some.injEq, Prod.mk.injEq] at hsz
    obtain ⟨rfl, rfl⟩ := hsz
    cases hv with
    | @ptr q hq =>
      simp only [encodeVal] at he
      obtain ⟨rfl, rfl⟩ := pure_ok he
      unfold decodeVal at h2
      obtain ⟨_, _, hg, h3⟩ := bind_ok h2
      cases hg
      obtain ⟨y, hy, h4⟩ := liftUB_bind_ok h3
      have hX := hdm.ptr
      have hpos := hdm.pos
      rw [decodePtr_encodePtr _ (by omega) (by
        rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, hX]; exact hq)] at hy
      cases hy
      obtain ⟨rfl, rfl⟩ := pure_ok h4
      exact ⟨rfl, fun k hk => (by cases hk), fun _ => rfl⟩
    | _ => simp only [encodeVal] at he <;> first | exact (throw_ok he).elim | cases he
  | composite kd tag =>
    cases v with
    | agg bs' =>
      simp only [encodeVal] at he
      split at he
      · obtain ⟨rfl, rfl⟩ := pure_ok he
        unfold decodeVal at h2
        obtain ⟨_, _, hg, h3⟩ := bind_ok h2
        cases hg
        obtain ⟨rfl, rfl⟩ := pure_ok h3
        exact ⟨rfl, fun k hk => (by cases hk), fun _ => rfl⟩
      · exact (throw_ok he).elim
    | _ => simp only [encodeVal] at he <;> first | exact (throw_ok he).elim | cases he
  | float _ => simp [Select.fitsTy] at hfit
  | _ => cases v <;> simp only [encodeVal] at he <;> first | exact (throw_ok he).elim | cases he

theorem exec_arith0 {c : Ctx Sel.Graph} {env : Env} {X : Nat} (hx : Sel.xlen c = X)
    {dm : DataModel} (hd : DMOK dm X)
    {op : DataModel.ArithOp} {k ky : IntKind} {x y z : Int} {d a b : Temp}
    {r : Regs} {m : Mem} (hxr : dm.inRange k x) (hw : dm.width k ≤ X)
    (hyr : dm.inRange ky y) (hwy : dm.width ky ≤ X) (hky : op.isShift = false → ky = k)
    (hra : r a = .int (ofInt X x)) (hrb : r b = .int (ofInt X y))
    (h : dm.arith op k x y = .ok z) :
    execOps c env (.alu (Select.aluOf dm op k) d a b ::
        (if Select.needsWrap op then Select.wrap X dm k d d else [])) r m =
      .ok (r.set d (.int (ofInt X z)), m) := by
  have := exec_arith (os := []) (r := r) (m := m) (d := d) (env := env) hx hd hxr hw hyr hwy
    hky hra hrb h
  rw [List.append_nil] at this
  exact this

theorem ptrRel_ok {m : Mem} {p q : Pointer} {ab : Nat × Nat} (h : m.ptrRel p q = .ok ab) :
    ab = (p.addr, q.addr) := by
  unfold Mem.ptrRel at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem beq_nat_int (a b : Nat) : (a == b) = decide ((a : Int) = b) := by
  by_cases e : a = b
  · subst e; simp
  · have : (a : Int) ≠ b := fun h => e (Int.ofNat_inj.mp h)
    simp [e, this]

theorem ptrCmpVal_ok {op : DataModel.CmpOp} {p : Pointer} {v w : Value} {m m' : Mem}
    (h : ptrCmpVal op p v m = .ok (w, m')) :
    ∃ q, v = .ptr q ∧ m' = m ∧ w = intVal (DataModel.cmpBool op p.addr q.addr) := by
  unfold ptrCmpVal at h
  obtain ⟨q, m1, hq, h1⟩ := bind_ok h
  obtain ⟨hv, hm⟩ := asPtr_ok hq
  subst hm
  obtain ⟨_, m2, hg, h2⟩ := bind_ok h1
  cases hg
  refine ⟨q, hv, ?_⟩
  cases op with
  | eq =>
    obtain ⟨b, m3, hb, h3⟩ := bind_ok h2
    obtain ⟨he, hm⟩ := liftUB_ok hb
    subst hm
    obtain ⟨rfl, rfl⟩ := pure_ok h3
    rw [ptrEq_ok he]
    refine ⟨rfl, ?_⟩
    simp only [DataModel.cmpBool, beq_nat_int]
  | ne =>
    obtain ⟨b, m3, hb, h3⟩ := bind_ok h2
    obtain ⟨he, hm⟩ := liftUB_ok hb
    subst hm
    obtain ⟨rfl, rfl⟩ := pure_ok h3
    rw [ptrEq_ok he]
    refine ⟨rfl, ?_⟩
    simp only [DataModel.cmpBool, beq_nat_int, decide_not]
  | _ =>
    obtain ⟨ab, m3, hab, h3⟩ := bind_ok h2
    obtain ⟨he, hm⟩ := liftUB_ok hab
    subst hm
    rw [Mem.order_ok he] at h3
    obtain ⟨rfl, rfl⟩ := pure_ok h3
    exact ⟨rfl, rfl⟩

theorem exposeAddr_ok {p : Pointer} {m m1 : Mem} {n : Nat} (h : exposeAddr p m = .ok (n, m1)) :
    n = p.addr := by
  unfold exposeAddr at h
  obtain ⟨_, m2, hg, h2⟩ := bind_ok h
  cases hg
  simp only [Mem.ptrToInt] at h2
  split at h2 <;>
  · obtain ⟨_, _, _, h3⟩ := bind_ok h2
    exact (pure_ok h3).1

theorem stuck_ok {α : Type} {msg : String} {m m' : Mem} {b : α}
    (h : (stuck msg : Act α) m = .ok (b, m')) : False := by cases h

theorem exec_truthOps {c : Ctx Sel.Graph} {env : Env} {X : Nat} (hx : Sel.xlen c = X)
    (hX : 1 ≤ X) (d a : Temp) (r : Regs) (m : Mem) (ha : (r a).isWord = true) :
    execOps c env [.alui .sltu d a 1, .alui .xor d d 1] r m =
      .ok (r.set d (.int (if (r a).bits X = 0 then 0 else 1)), m) := by
  have h1X : 1 < 2 ^ X := Nat.one_lt_two_pow (by omega)
  simp only [exec_alui, hx, set_same, set_set, ha, isWord_int,
    aluVal_ne_add (show Sel.AluOp.sltu ≠ .add by decide), aluVal_int, ofInt_one hX,
    Sel.AluOp.eval]
  by_cases h0 : (r a).bits X = 0
  · simp only [h0, Nat.lt_one_iff, ↓reduceIte, Nat.mod_eq_of_lt h1X]; rfl
  · simp only [h0, Nat.lt_one_iff, ↓reduceIte, Nat.zero_mod]; rfl

theorem bool01 {dm : DataModel} (b : Bool) : dm.inRange .bool (if b then 1 else 0) := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  have hs : dm.isSigned .bool = false := rfl
  have hw : dm.width .bool = 1 := rfl
  simp only [hs, hw, Bool.false_eq_true, ↓reduceIte]
  cases b <;> decide

theorem vm_bool {dm : DataModel} {X : Nat} (hX : 1 ≤ X) (b : Bool) :
    VM dm X (.int .bool (if b then 1 else 0)) (.int (if b then 1 else 0)) := by
  refine VM.int' (bool01 b) (by show 1 ≤ X; exact hX) ?_
  cases b
  · exact (ofInt_zero X).symm
  · exact (ofInt_one hX).symm

theorem castVal_int_int {B : Type} {ctx : Ctx B} {k k' : IntKind} {x : Int} (hk : k ≠ .bool) :
    castVal ctx (.int k) (.int k' x) = pure (.int k (ctx.dm.convert k x)) := by
  cases k <;> first | exact absurd rfl hk | rfl

theorem castVal_int_ptr {B : Type} {ctx : Ctx B} {k : IntKind} {p : Pointer} (hk : k ≠ .bool) :
    castVal ctx (.int k) (.ptr p) = (exposeAddr p >>= fun a =>
      if decide (ctx.dm.inRange k a) then pure (.int k a) else throw (.ub .ptrToIntRange)) := by
  cases k <;> first | exact absurd rfl hk | rfl

theorem selInstr_cast_int {X : Nat} {dm : DataModel} {tenv : safecc.C.TypeEnv} {s d a : Temp}
    {k : IntKind} (hk : k ≠ .bool) :
    Select.selInstr X dm tenv s (.cast d (.int k) a) = .toInt d a k.isChar :: Select.wrap X dm k d d := by
  cases k <;> first | exact absurd rfl hk | rfl

theorem objectOf_lt {m : Mem} {p : Pointer} {i : AllocId} {a : safecc.C.Allocation}
    (hb : m.Bounded) (h : m.objectOf p = .ok (i, a)) : a.base + a.size < m.limit := by
  unfold Mem.objectOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i a' ha
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact (hb (a.base, a.size) (List.mem_map.2 ⟨a, List.mem_of_getElem? ha, rfl⟩)).2

theorem ptrAdd_ok {m : Mem} {p q : Pointer} {n : Int} {sz : Nat} (hb : m.Bounded)
    (h : m.ptrAdd p n sz = .ok q) :
    q = { p with addr := ((p.addr : Int) + n * sz).toNat } ∧ 0 ≤ (p.addr : Int) + n * sz ∧
      (p.addr : Int) + n * sz < m.limit := by
  unfold Mem.ptrAdd at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ia hia
    obtain ⟨i, a⟩ := ia
    have hlt := objectOf_lt hb hia
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h2
        cases h
        exact ⟨rfl, by omega, by omega⟩

theorem ptrDiff_ok {m : Mem} {p q : Pointer} {sz : Nat} {d : Int}
    (h : m.ptrDiff p q sz = .ok d) :
    sz ≠ 0 ∧ ((p.addr : Int) - q.addr) % sz = 0 ∧ d = ((p.addr : Int) - q.addr) / sz := by
  unfold Mem.ptrDiff at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | cases h | skip
  rename_i h1 h2 h3
  exact ⟨h2, Classical.not_not.mp h3, rfl⟩

/-- The address of `p + n` (§6.5.6p8, `Mem.move`) modulo `2 ^ X`: inside an object the sum is an address, so that the
modulo does nothing. -/
theorem move_ok {X : Nat} {m : Mem} {p q : Pointer} {n : Int} {sz : Nat} (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (h : m.move X p n sz = .ok q) : q = { p with addr := (((p.addr : Int) + n * sz) % (2 : Int) ^ X).toNat } := by
  have key : 0 ≤ (p.addr : Int) + n * sz ∧ (p.addr : Int) + n * sz < (2 : Int) ^ X := by
    rcases Mem.move_ok h with ⟨hr, -⟩ | h
    · have := Mem.regionStep_ok hr; omega
    · obtain ⟨-, h0, hlt⟩ := ptrAdd_ok hb h
      have := Int.ofNat_le.mpr hl
      have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
      omega
  obtain ⟨h1, h2⟩ := Mem.move_addr h
  rw [Int.emod_eq_of_lt key.1 key.2]
  obtain ⟨qp, qa⟩ := q
  simp only at h1 h2
  subst h1
  congr 1; omega

/-- The address of `p + n` computed in `X`-bit words. -/
theorem move_addr {X : Nat} {p : Pointer} {n : Int} {sz : Nat} :
    (p.addr + ofInt X n * ofInt X (sz : Int) % 2 ^ X) % 2 ^ X = (((p.addr : Int) + n * sz) % (2 : Int) ^ X).toNat := by
  have c1 : Cong X ((ofInt X n * ofInt X (sz : Int) % 2 ^ X : Nat) : Int) (n * sz) :=
    (cong_natMod X _).trans (by
      rw [Int.natCast_mul]; exact (cong_ofInt X n).mul (cong_ofInt X sz))
  have c2 : Cong X (((p.addr + ofInt X n * ofInt X (sz : Int) % 2 ^ X) % 2 ^ X : Nat) : Int)
      ((p.addr : Int) + n * sz) :=
    (cong_natMod X _).trans (by rw [Int.natCast_add]; exact (Cong.refl X _).add c1)
  rw [word_eq_ofInt (Nat.mod_lt _ (Nat.two_pow_pos X)) c2]
  rfl

theorem move_lt {X : Nat} (a : Int) : (a % (2 : Int) ^ X).toNat < 2 ^ X := by
  have h1 := Int.emod_nonneg a (show (2 : Int) ^ X ≠ 0 from Int.pow_ne_zero (by decide))
  have h2 := Int.emod_lt_of_pos a (show (0 : Int) < 2 ^ X from Int.pow_pos (by decide))
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  omega

/-- The address of `p + n` (§6.5.6p8) computed in `X`-bit words. -/
theorem ptrAdd_addr {X : Nat} {p : Pointer} {n : Int} {sz : Nat}
    (h0 : 0 ≤ (p.addr : Int) + n * sz) (hr : (p.addr : Int) + n * sz < (2 : Int) ^ X) :
    (p.addr + ofInt X n * ofInt X (sz : Int) % 2 ^ X) % 2 ^ X =
      ((p.addr : Int) + n * sz).toNat := by
  have c1 : Cong X ((ofInt X n * ofInt X (sz : Int) % 2 ^ X : Nat) : Int) (n * sz) :=
    (cong_natMod X _).trans (by
      rw [Int.natCast_mul]; exact (cong_ofInt X n).mul (cong_ofInt X sz))
  have c2 : Cong X (((p.addr + ofInt X n * ofInt X (sz : Int) % 2 ^ X) % 2 ^ X : Nat) : Int)
      ((p.addr : Int) + n * sz) :=
    (cong_natMod X _).trans (by rw [Int.natCast_add]; exact (Cong.refl X _).add c1)
  rw [word_eq_ofInt (Nat.mod_lt _ (Nat.two_pow_pos X)) c2]
  unfold ofInt
  rw [Int.emod_eq_of_lt h0 hr]

theorem shiftOperand_ok {op : DataModel.ArithOp} {k : IntKind} {v : Value} {y : Int}
    {m m' : Mem} (h : (if op.isShift then asPromInt v else asIntOf k v) m = .ok (y, m')) :
    ∃ ky, v = .int ky y ∧ (op.isShift = false → ky = k) ∧ m' = m := by
  cases hsh : op.isShift
  · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e, hm⟩ := asIntOf_ok h
    exact ⟨k, e, fun _ => rfl, hm⟩
  · simp only [hsh, ↓reduceIte] at h
    obtain ⟨⟨ky, e⟩, hm⟩ := asPromInt_ok h
    exact ⟨ky, e, fun h => (by cases h), hm⟩

/-! ## No calls -/

theorem wrap_all (X : Nat) (dm : DataModel) (k : IntKind) (d a : Temp) :
    (Select.wrap X dm k d a).all (fun o => !Op.isCall o) = true := by
  unfold Select.wrap
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem compare_all (op : DataModel.CmpOp) (sg : Bool) (d a b : Temp) :
    (Select.compare op sg d a b).all (fun o => !Op.isCall o) = true := by
  unfold Select.compare
  cases op <;> rfl

theorem selInstr_all {X : Nat} {dm : DataModel} {tenv : safecc.C.TypeEnv} {s : Temp}
    {ins : Flat.Instr} (hnc : ∀ d fty f args, ins ≠ .call d fty f args) :
    (Select.selInstr X dm tenv s ins).all (fun o => !Op.isCall o) = true := by
  cases ins with
  | call d fty f args => exact absurd rfl (hnc d fty f args)
  | unop d op k a =>
    cases op
    · simp only [Select.selInstr, List.all_append, wrap_all, Bool.and_true]; rfl
    · simp only [Select.selInstr]; split
      · rfl
      · simp only [List.all_cons, wrap_all, Bool.and_true]; rfl
  | cast d dst a =>
    simp only [Select.selInstr]
    split
    · rfl
    · simp only [List.all_cons, wrap_all, Bool.and_true]; rfl
    · rfl
    · rfl
  | binop d op k a b =>
    simp only [Select.selInstr, List.all_cons]
    split
    · simp only [wrap_all]; rfl
    · rfl
  | cmp => exact compare_all _ _ _ _ _
  | ptrCmp => exact compare_all _ _ _ _ _
  | assignOp d lk op ck post a old b =>
    simp only [Select.selInstr, List.all_append, List.all_cons, wrap_all, Bool.and_true,
      Bool.true_and]
    split
    · simp only [wrap_all]; rfl
    · rfl
  | vstore d t a b =>
    simp only [Select.selInstr]
    split
    · simp only [List.all_cons, wrap_all, Bool.and_true]; rfl
    · rfl
  | norm d t a =>
    simp only [Select.selInstr]
    split
    · exact wrap_all _ _ _ _ _
    · rfl
  | arithOk d op k a b =>
    simp only [Select.selInstr, Select.arithOk]
    cases op <;> (repeat' split) <;> rfl
  | _ => rfl

theorem selInstr_noCall {X : Nat} {dm : DataModel} {tenv : safecc.C.TypeEnv} {s : Temp}
    {ins : Flat.Instr} (hnc : ∀ d fty f args, ins ≠ .call d fty f args) :
    ∀ o ∈ Select.selInstr X dm tenv s ins, Op.isCall o = false := by
  intro o ho
  have := List.all_eq_true.mp (selInstr_all hnc) o ho
  simpa using this

end safecc.Compiler.SelSim
