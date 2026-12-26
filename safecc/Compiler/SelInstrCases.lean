-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelCheck

/-!
# Pass 4: the instruction cases

One lemma per kind of flat instruction (`sel_const`, …, `sel_arithOk`):
if the instruction evaluates to `v` in the C semantics (§6.5 for the
operators, §6.3 for conversions, §6.5.16 for assignments), the operations
`Select.selInstr` emits for it run to the same memory and leave registers
that match the temporaries with `v` in the destination (`SelOk`).
-/

namespace safecc.Compiler.SelSim

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel)
open safecc.C.Interp
open Flat (Temp Temps)
open Sel (Val Regs Op ofInt)
open Kit (castVal_int_byte)

section Cases

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

/-- The conclusion of `sel_instr`, for the operations `ops` of an
instruction with destination `d` and value `v`. -/
def SelOk (ctx : Ctx Cfg.Graph) (g : Cfg.Graph → Sel.Graph) (X : Nat) (env : Env) (tmp : Temps)
    (regs : Regs) (m m' : Mem) (ops : List Op) (d : Temp) (v : Value) : Prop :=
  ∃ r', execOps (Kit.mapCtx g ctx) env ops regs m = .ok (r', m') ∧ RM ctx.dm X (tmp.set d v) r'

theorem sel_const {d : Temp} {k : IntKind} {x : Int} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fits X ctx.dm k = true)
    (h : (Flat.Instr.const d k x).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.const d k x)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval, constVal] at h
  split at h
  · rename_i hr
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨_, ?_, RM.set hrm (VM.int (of_decide_eq_true hr) (by simpa [Select.fits] using hok))⟩
    simp only [Select.selInstr, exec_li, hx, ofInt_mod]; rfl
  · cases h

theorem sel_bool {d : Temp} {b : Bool} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.bool d b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.bool d b)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨_, ?_, RM.set hrm (vm_intVal hdm b)⟩
  have h1 : 1 % 2 ^ X = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by have := hdm.pos; omega))
  simp only [Select.selInstr, exec_li, hx]
  cases b <;> simp [h1] <;> rfl

theorem sel_null {d : Temp} {s : Temp} (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.null d).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.null d)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨_, ?_, RM.set hrm (VM.ptr (p := Pointer.null) (Nat.two_pow_pos X))⟩
  simp only [Select.selInstr, exec_li]
  rw [exec_toPtr_int (set_same _ _ _), set_set]
  simp [Mem.intToPtr]; rfl

theorem sel_addrOf {d : Temp} {x : Ident} {s : Temp} (hrm : RM ctx.dm X tmp regs)
    (henv : AddrsOK X env) (hgl : AddrsOK X ctx.globals)
    (h : (Flat.Instr.addrOf d x).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.addrOf d x)) d v := by
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨ha, hm⟩ := lookupVar_addr henv hgl hp
  subst m1
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  refine ⟨_, ?_, RM.set hrm (VM.ptr ha)⟩
  simp only [Select.selInstr]
  rw [exec_la (c := Kit.mapCtx g ctx) hp]; rfl

theorem sel_funcAddr {d : Temp} {f : Ident} {s : Temp}
    (hrm : RM ctx.dm X tmp regs) (hfp : AddrsOK X ctx.funPtrs)
    (h : (Flat.Instr.funcAddr d f).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.funcAddr d f)) d v := by
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, rfl, ha, rfl⟩ := funcVal_addr hfp h
  refine ⟨_, ?_, RM.set hrm (VM.ptr ha)⟩
  simp only [Select.selInstr]
  rw [exec_lfun (c := Kit.mapCtx g ctx) h]; rfl

theorem sel_member {d a : Temp} {kd : safecc.C.CompositeKind} {tag f : String} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.member d a kd tag f).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.member d a kd tag f))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst m1
  obtain ⟨q, m2, hq, h2⟩ := bind_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  have hra := (VM.ptr_inv (hta ▸ hrm a)).1
  unfold memberPtr at hq
  cases ho : safecc.C.memberOffset? ctx.tenv kd tag f with
  | none => rw [ho] at hq; cases hq
  | some oc =>
    rw [ho] at hq
    obtain ⟨rfl, rfl⟩ := pure_ok hq
    rw [hdm.ptr]
    refine ⟨_, ?_, RM.set hrm (VM.ptr (Nat.mod_lt _ (Nat.two_pow_pos X)))⟩
    simp only [Select.selInstr, exec_alui, hx, hra, aluVal_ptr_add, ho, Option.map_some,
      Option.getD_some, isWord_ptr, isWord_ptr]
    rw [ofInt_ofNat' X oc.1, Nat.add_mod_mod]
    rfl

theorem sel_copy {d a : Temp} {s : Temp} (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.copy d a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.copy d a)) d v := by
  simp only [Flat.Instr.eval] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨_, by simp only [Select.selInstr, exec_mv]; rfl, RM.set hrm (hrm a)⟩

theorem sel_load {d a : Temp} {t : CType} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fitsTy X ctx.dm t = true)
    (h : (Flat.Instr.load d t a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.load d t a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst m1
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  have hl : loadVal (Kit.mapCtx g ctx) t (Sel.offset (Kit.mapCtx g ctx) p 0) m = .ok (v, m') := by
    rw [offset_zero (by rw [hx]; exact hpa)]; exact h1
  refine ⟨_, ?_, RM.set hrm (loadVal_vm hdm hok h1).1⟩
  simp only [Select.selInstr]
  rw [exec_load (fitsTy_isFloat hok) hra hl, hx]; rfl

theorem sel_loadInt {d a : Temp} {k : IntKind} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fits X ctx.dm k = true)
    (h : (Flat.Instr.loadInt d k a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.loadInt d k a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  have hlv := h1
  obtain ⟨hvm, hmm⟩ := loadVal_vm hdm (t := .int k) (by simpa [Select.fitsTy] using hok) hlv
  subst hmm
  rw [← offset_zero (c := Kit.mapCtx g ctx) (p := p) (by rw [hx]; exact hpa)] at hlv
  refine ⟨_, ?_, RM.set hrm hvm⟩
  simp only [Select.selInstr]
  rw [exec_load rfl hra hlv, hx]; rfl

theorem sel_loadPtr {d a : Temp} {elem : CType} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.loadPtr d elem a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.loadPtr d elem a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  obtain ⟨q, m2, hli, h2⟩ := bind_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  unfold safecc.C.Interp.loadPtr at hli
  obtain ⟨w, m3, hlv, hai⟩ := bind_ok hli
  obtain ⟨rfl, hm⟩ := asPtr_ok hai
  subst hm
  obtain ⟨hvm, hmm⟩ := loadVal_vm hdm (t := .pointer {} elem) rfl hlv
  subst hmm
  rw [← offset_zero (c := Kit.mapCtx g ctx) (p := p) (by rw [hx]; exact hpa)] at hlv
  refine ⟨_, ?_, RM.set hrm hvm⟩
  simp only [Select.selInstr]
  rw [exec_load rfl hra hlv, hx]; rfl

end Cases

section Cases2

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

theorem volatileRead_ok {t : CType} {p : Pointer} (hdm : DMOK ctx.dm X)
    (hok : Select.fitsTy X ctx.dm t = true) (h : volatileRead ctx t p m = .ok (v, m')) :
    VM ctx.dm X v (Sel.ofValue X v) := by
  cases t with
  | int k => exact volatileLoad_ok hdm (by simpa [Select.fitsTy, Select.fits] using hok) h
  | pointer q t => exact volatilePtrLoad_ok hdm h
  | _ => cases h

theorem sel_vload {d a : Temp} {k : CType} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fitsTy X ctx.dm k = true)
    (h : (Flat.Instr.vload d k a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.vload d k a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  refine ⟨_, ?_, RM.set hrm (volatileRead_ok hdm hok h1)⟩
  simp only [Select.selInstr]
  rw [exec_vload hra h1, hx]; rfl

theorem sel_vstore {d a b : Temp} {t : CType} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fitsTy X ctx.dm t = true)
    (h : (Flat.Instr.vstore d t a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.vstore d t a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  cases t with
  | pointer q t =>
    obtain ⟨r, hvb, rfl⟩ := volatilePtrStore_ok h1
    obtain ⟨hrb, hrl⟩ := VM.ptr_inv (hvb ▸ hrm b)
    have hs : volatileWrite (Kit.mapCtx g ctx) (.pointer q t) p
        (Sel.toValue (Kit.mapCtx g ctx).dm (.pointer q t) (regs b)) m1 = .ok (tmp b, m') := by
      rw [hrb, hvb]
      rw [hvb] at h1
      exact h1
    refine ⟨_, ?_, RM.set hrm (hrm b)⟩
    simp only [Select.selInstr]
    rw [exec_vstore hra hs]; rfl
  | int k =>
  have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hok
  rcases volatileStore_ok h1 with ⟨k', y, hvb, hv⟩ | ⟨k', y, i, hvb, hc, hv⟩
  · subst hv
    obtain ⟨hrb, hy, hwy⟩ := VM.int_inv (hvb ▸ hrm b)
    have hs : volatileWrite (Kit.mapCtx g ctx) (.int k) p
        (Sel.toValue (Kit.mapCtx g ctx).dm (.int k) (regs b)) m1 =
        .ok (.int k (ctx.dm.convert k y), m') := by
      rw [hrb]
      simp only [Sel.toValue]
      have e : ctx.dm.convert k (ctx.dm.convert k (ofInt X y : Int)) = ctx.dm.convert k y := by
        rw [convert_convert _ (hdm.widths k), convert_ofInt_of hdm hy hwy hwk]
      change volatileStore ctx k p (.int k (ctx.dm.convert k (ofInt X y : Int))) m1 = _
      rw [volatileStore_congr (k2 := k') (y2 := y) e, ← hvb]
      exact h1
    refine ⟨_, ?_, RM.set hrm (VM.int (ctx.dm.convert_inRange k y (hdm.widths k)) hwk)⟩
    simp only [Select.selInstr]
    rw [exec_vstore hra hs, ← List.append_nil (Select.wrap X ctx.dm k d b),
      exec_wrap hx hdm.pos hwk hrb (ofInt_lt X y), convert_ofInt_of hdm hy hwy hwk]
    rfl
  · subst hv
    obtain ⟨hrb, -, hy, hwy, -⟩ := VM.byte_inv (hvb ▸ hrm b)
    have e0 : ctx.dm.convert k (ofInt X y : Int) = ctx.dm.convert k y :=
      convert_ofInt_of hdm hy hwy hwk
    have hs : volatileWrite (Kit.mapCtx g ctx) (.int k) p
        (Sel.toValue (Kit.mapCtx g ctx).dm (.int k) (regs b)) m1 =
        .ok (.byte k (ctx.dm.convert k y) (.prov i), m') := by
      rw [hrb]
      simp only [Sel.toValue, hc, ↓reduceIte]
      change volatileStore ctx k p (.byte k (ctx.dm.convert k (ofInt X y : Int)) (.prov i)) m1 = _
      rw [volatileStore_congr' (k2 := k') (y2 := y) hc
        (by rw [convert_convert _ (hdm.widths k), e0]), ← hvb]
      exact h1
    refine ⟨_, ?_, RM.set hrm (VM.byte hc (ctx.dm.convert_inRange k y (hdm.widths k)) hwk nofun)⟩
    simp only [Select.selInstr]
    rw [exec_vstore hra hs, ← List.append_nil (Select.wrap X ctx.dm k d b),
      exec_wrap_byte hx hc hwk hrb (ofInt_lt X y), e0]
    rfl
  | _ => cases h1

theorem sel_store {d a b : Temp} {t : CType} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fitsTy X ctx.dm t = true)
    (h : (Flat.Instr.store d t a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.store d t a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  unfold assignVal at h1
  obtain ⟨u, m2, hst, h2⟩ := bind_ok h1
  cases u
  have hst' := storeVal_vm hdm hok (hrm b) hst
  rw [← offset_zero (c := Kit.mapCtx g ctx) (p := p) (by rw [hx]; exact hpa)] at hst'
  obtain ⟨hvm, hmm⟩ := loadVal_vm hdm hok h2
  subst hmm
  rw [← offset_zero (c := Kit.mapCtx g ctx) (p := p) (by rw [hx]; exact hpa)] at h2
  refine ⟨_, ?_, RM.set hrm hvm⟩
  simp only [Select.selInstr]
  rw [exec_store hra hst', exec_load (fitsTy_isFloat hok) hra h2, hx]; rfl

theorem sel_norm {d a : Temp} {t : CType} {s : Temp} (hdm : DMOK ctx.dm X)
    (hrm : RM ctx.dm X tmp regs) (hok : Select.fitsTy X ctx.dm t = true)
    (h : (Flat.Instr.norm d t a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.norm d t a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨hm, hint, hoth⟩ := regVal_ok hdm hok (hrm a) h
  subst hm
  cases t with
  | int k =>
    have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hok
    rcases hint k rfl with ⟨k', x, hta, rfl⟩ | ⟨k', x, tg, hta, rfl, hc⟩
    rotate_left
    · obtain ⟨hra, -, hr, hw, hz⟩ := VM.byte_inv (hta ▸ hrm a)
      refine ⟨_, ?_, RM.set hrm (VM.byte hc (ctx.dm.convert_inRange k x (hdm.widths k)) hwk
        fun h => by rw [hz h]; exact ctx.dm.convert_of_inRange k 0 (hdm.widths k) (inRange_zero' _ _))⟩
      simp only [Select.selInstr]
      rw [← List.append_nil (Select.wrap X ctx.dm k d a),
        exec_wrap_byte hx hc hwk hra (ofInt_lt X x), convert_ofInt_of hdm hr hw hwk]
      rfl
    obtain ⟨hra, hr, hw⟩ := VM.int_inv (hta ▸ hrm a)
    refine ⟨_, ?_, RM.set hrm (VM.int (ctx.dm.convert_inRange k x (hdm.widths k)) hwk)⟩
    simp only [Select.selInstr]
    rw [← List.append_nil (Select.wrap X ctx.dm k d a),
      exec_wrap hx hdm.pos hwk hra (ofInt_lt X x), convert_ofInt_of hdm hr hw hwk]
    rfl
  | _ =>
    have := hoth (fun k hk => by cases hk)
    subst this
    exact ⟨_, by simp only [Select.selInstr, exec_mv]; rfl, RM.set hrm (hrm a)⟩

theorem sel_lnot {d a : Temp} {s : Temp} (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.lnot d a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.lnot d a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval, lnotVal] at h
  obtain ⟨b, m1, ht, h1⟩ := bind_ok h
  obtain ⟨hm, hb, hwa⟩ := truth_ok hdm (hrm a) ht
  subst hm
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  refine ⟨_, ?_, RM.set hrm (vm_intVal hdm (!b))⟩
  have e : (if (regs a).bits X < 1 then 1 else 0) = (if (!b) = true then 1 else 0) := by
    cases b <;> simp at hb ⊢ <;> omega
  simp only [Select.selInstr, exec_alui, hx, aluVal_ne_add (show Sel.AluOp.sltu ≠ .add by decide),
    ofInt_one (show 1 ≤ X by have := hdm.pos; omega), Sel.AluOp.eval, e, hwa]
  rfl

theorem sel_truth {d a : Temp} {s : Temp} (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.truth d a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.truth d a)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have h1X : 1 < 2 ^ X := Nat.one_lt_two_pow (by have := hdm.pos; omega)
  simp only [Flat.Instr.eval, truthVal] at h
  obtain ⟨b, m1, ht, h1⟩ := bind_ok h
  obtain ⟨hm, hb, hwa⟩ := truth_ok hdm (hrm a) ht
  subst hm
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  refine ⟨_, ?_, RM.set hrm (vm_intVal hdm b)⟩
  have e : ((if (regs a).bits X < 1 then 1 else 0) % 2 ^ X ^^^ 1) = (if b = true then 1 else 0) := by
    cases b <;> simp at hb ⊢
    · simp only [hb, ↓reduceIte, Nat.mod_eq_of_lt h1X]; rfl
    · simp only [hb, ↓reduceIte, Nat.zero_mod]; rfl
  simp only [Select.selInstr, exec_alui, hx, set_same, set_set, hwa, isWord_int,
    aluVal_ne_add (show Sel.AluOp.sltu ≠ .add by decide), aluVal_int,
    ofInt_one (show 1 ≤ X by have := hdm.pos; omega), Sel.AluOp.eval, e]
  rfl

end Cases2

section Cases3

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

theorem sel_binop {d a b : Temp} {op : DataModel.ArithOp} {k : IntKind} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hok : Select.fits X ctx.dm k = true)
    (h : (Flat.Instr.binop d op k a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.binop d op k a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hwk : ctx.dm.width k ≤ X := by simpa [Select.fits] using hok
  simp only [Flat.Instr.eval] at h
  obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asIntOf_ok hx1
  subst hm
  obtain ⟨hra, hxr, -⟩ := VM.int_inv (hta ▸ hrm a)
  unfold binopVal at h1
  obtain ⟨y, m2, hy1, h2⟩ := bind_ok h1
  obtain ⟨ky, htb, hky, hm⟩ : ∃ ky, tmp b = .int ky y ∧ (op.isShift = false → ky = k) ∧
      m2 = m1 := by
    cases hsh : op.isShift
    · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hy1
      obtain ⟨e, hm⟩ := asIntOf_ok hy1
      exact ⟨k, e, fun _ => rfl, hm⟩
    · simp only [hsh, ↓reduceIte] at hy1
      obtain ⟨⟨ky, e⟩, hm⟩ := asPromInt_ok hy1
      exact ⟨ky, e, fun h => (by cases h), hm⟩
  subst hm
  obtain ⟨hrb, hyr, hwy⟩ := VM.int_inv (htb ▸ hrm b)
  obtain ⟨z, m3, hz1, h3⟩ := bind_ok h2
  obtain ⟨hz, hm⟩ := liftUB_ok hz1
  subst hm
  obtain ⟨rfl, rfl⟩ := pure_ok h3
  refine ⟨_, ?_, RM.set hrm
    (VM.int (arith_inRange' (hdm.widths k) hxr hyr hky hz) hwk)⟩
  simp only [Select.selInstr]
  exact exec_arith0 hx hdm hxr hwk hyr hwy hky hra hrb hz

theorem sel_cmp {d a b : Temp} {op : DataModel.CmpOp} {k : IntKind} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hok : Select.fits X ctx.dm k = true)
    (h : (Flat.Instr.cmp d op k a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.cmp d op k a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hwk : ctx.dm.width k ≤ X := by simpa [Select.fits] using hok
  simp only [Flat.Instr.eval] at h
  obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asIntOf_ok hx1
  subst hm
  obtain ⟨hra, hxr, -⟩ := VM.int_inv (hta ▸ hrm a)
  unfold cmpVal at h1
  obtain ⟨y, m2, hy1, h2⟩ := bind_ok h1
  obtain ⟨htb, hm⟩ := asIntOf_ok hy1
  subst hm
  obtain ⟨hrb, hyr, -⟩ := VM.int_inv (htb ▸ hrm b)
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  refine ⟨_, ?_, RM.set hrm (vm_intVal hdm (DataModel.cmpBool op x y))⟩
  simp only [Select.selInstr]
  rw [← List.append_nil (Select.compare op _ d a b),
    exec_compare hx hdm.pos (A := ofInt X x) (B := ofInt X y) (xa := x) (xb := y)
      (by rw [hra]; rfl) (by rw [hrb]; rfl) (by rw [hra, bits_int, ofInt_mod]) (by rw [hrb, bits_int, ofInt_mod])
      (ofInt_lt X x) (ofInt_lt X y) (lt_word hdm hxr hyr hwk) (lt_word hdm hyr hxr hwk)
      ⟨ofInt_inj hdm hxr hyr hwk, fun e => e ▸ rfl⟩]
  rfl

theorem sel_ptrCmp {d a b : Temp} {op : DataModel.CmpOp} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.ptrCmp d op a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.ptrCmp d op a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp1
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  obtain ⟨q, htb, hm, rfl⟩ := ptrCmpVal_ok h1
  subst hm
  obtain ⟨hrb, hqa⟩ := VM.ptr_inv (htb ▸ hrm b)
  refine ⟨_, ?_, RM.set hrm (vm_intVal hdm _)⟩
  simp only [Select.selInstr]
  rw [← List.append_nil (Select.compare op _ d a b),
    exec_compare hx hdm.pos (A := p.addr) (B := q.addr) (xa := p.addr) (xb := q.addr)
      (by rw [hra]; rfl) (by rw [hrb]; rfl) (by rw [hra, bits_ptr]) (by rw [hrb, bits_ptr]) hpa hqa
      (by simp only [Bool.false_eq_true, ↓reduceIte, Sel.AluOp.eval, Int.ofNat_lt])
      (by simp only [Bool.false_eq_true, ↓reduceIte, Sel.AluOp.eval, Int.ofNat_lt])
      Int.ofNat_inj.symm]
  rfl

end Cases3

section Cases4

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

theorem sel_neg {d a : Temp} {k : IntKind} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hok : Select.fits X ctx.dm k = true)
    (h : (Flat.Instr.unop d .neg k a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.unop d .neg k a))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hwk : ctx.dm.width k ≤ X := by simpa [Select.fits] using hok
  have hX := hdm.pos
  simp only [Flat.Instr.eval, unopVal] at h
  obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asIntOf_ok hx1
  subst hm
  obtain ⟨hra, hxr, hwx⟩ := VM.int_inv (hta ▸ hrm a)
  obtain ⟨z, m2, hz1, h2⟩ := bind_ok h1
  obtain ⟨hz, hm⟩ := liftUB_ok hz1
  subst hm
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  have hzr := ctx.dm.neg_inRange k x z (hdm.widths k) hz
  have hzc : z = ctx.dm.convert k (-x) := wrapOrOverflow_convert (hdm.widths k) hz
  unfold SelOk
  simp only [Select.selInstr, List.cons_append, List.nil_append, exec_alui, hx, set_same,
    hra, aluVal_int, ofInt_mod, ofInt_neg_one, ofInt_one (show 1 ≤ X by omega), Sel.AluOp.eval,
    xor_ones (ofInt_lt X x), isWord_int]
  rw [set_set, ← List.append_nil (Select.wrap X ctx.dm k d d),
    exec_wrap hx hX hwk (set_same _ _ _) (Nat.mod_lt _ (Nat.two_pow_pos X)), set_set]
  have hn := ofInt_lt X x
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  have hM : (((2 ^ X - 1 - ofInt X x) % 2 ^ X + 1 : Nat) : Int) =
      (2 : Int) ^ X + -(ofInt X x : Int) := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hc : Cong X ((((2 ^ X - 1 - ofInt X x) % 2 ^ X + 1) % 2 ^ X : Nat) : Int) (-x) :=
    ((cong_natMod X _).trans (hM ▸ Cong.pow_add X _)).trans (cong_ofInt X x).neg
  have hb := range_bounds hdm hxr hwx
  have h2 : (2 : Int) ^ X = 2 * 2 ^ (X - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hp : (0 : Int) < 2 ^ (X - 1) := Int.pow_pos (by decide)
  have hW : (((((2 ^ X - 1 - ofInt X x) % 2 ^ X + 1) % 2 ^ X : Nat) : Int)) < (2 : Int) ^ X := by
    rw [← e]; exact Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.two_pow_pos X))
  have hconv := convert_cong_any (dm := ctx.dm) hwk hc (fun _ => ⟨⟨by omega, hW⟩, by omega⟩)
  exact ⟨_, rfl, RM.set hrm (VM.int' hzr hwk (by rw [hconv, hzc]))⟩

theorem sel_bnot {d a : Temp} {k : IntKind} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hok : Select.fits X ctx.dm k = true)
    (h : (Flat.Instr.unop d .bnot k a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.unop d .bnot k a))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hwk : ctx.dm.width k ≤ X := by simpa [Select.fits] using hok
  have hX := hdm.pos
  simp only [Flat.Instr.eval, unopVal] at h
  obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asIntOf_ok hx1
  subst hm
  obtain ⟨hra, hxr, hwx⟩ := VM.int_inv (hta ▸ hrm a)
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  have hzr := ctx.dm.bnot_inRange k x (hdm.widths k)
  have hn := ofInt_lt X x
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  unfold SelOk
  by_cases hk : k = .bool
  · subst hk
    simp only [Select.selInstr, ↓reduceIte, exec_alui, hx, set_same, set_set,
      hra, aluVal_int, ofInt_mod, ofInt_neg_one, ofInt_one (show 1 ≤ X by omega), Sel.AluOp.eval,
      xor_ones (ofInt_lt X x), Nat.and_one_is_mod, isWord_int]
    have h2 : (2 : Int) ∣ (2 : Int) ^ X := by simpa using two_pow_dvd (show 1 ≤ X by omega)
    have hn2 : (ofInt X x : Int) % 2 = x % 2 := by
      rw [ofInt_cast, Int.emod_emod_of_dvd x h2]
    have hP : 2 ^ X % 2 = 0 := by
      have : 2 ^ X = 2 * 2 ^ (X - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      omega
    have hv : ((((2 ^ X - 1 - ofInt X x) % 2 ^ X) % 2 : Nat) : Int) = ctx.dm.bnot .bool x := by
      rw [bnot_bool, Nat.mod_eq_of_lt (show 2 ^ X - 1 - ofInt X x < 2 ^ X by omega)]; omega
    have hb : 0 ≤ ctx.dm.bnot .bool x ∧ ctx.dm.bnot .bool x < (2 : Int) ^ X := by
      rw [bnot_bool]; have := int_pow_ge X hX; omega
    refine ⟨_, rfl, RM.set hrm (VM.int' hzr hwk ?_)⟩
    apply Int.ofNat_inj.mp
    rw [hv, ofInt_of_nonneg hb.1 hb.2]
  · simp only [Select.selInstr, hk, ↓reduceIte, exec_alui, hx,
      hra, aluVal_int, ofInt_mod, ofInt_neg_one, Sel.AluOp.eval, xor_ones (ofInt_lt X x), isWord_int]
    rw [← List.append_nil (Select.wrap X ctx.dm k d d),
      exec_wrap hx hX hwk (set_same _ _ _) (by omega), set_set]
    have hM : ((2 ^ X - 1 - ofInt X x : Nat) : Int) = (2 : Int) ^ X + (-1 - (ofInt X x : Int)) := by
      omega
    have hc : Cong X ((2 ^ X - 1 - ofInt X x : Nat) : Int) (-1 - x) :=
      (hM ▸ Cong.pow_add X _).trans ((Cong.refl X (-1)).sub (cong_ofInt X x))
    refine ⟨_, rfl, RM.set hrm (VM.int' hzr hwk ?_)⟩
    rw [bnot_eq x hk, convert_cong hk hwk hc]

end Cases4

section Cases5

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

theorem sel_cast {d a : Temp} {dst : CType} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hok : Select.fitsTy X ctx.dm dst = true)
    (h : (Flat.Instr.cast d dst a).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.cast d dst a))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hX := hdm.pos
  simp only [Flat.Instr.eval] at h
  unfold SelOk
  have hra := hrm a
  generalize tmp a = va at h hra
  cases dst with
  | void =>
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨_, by simp only [Select.selInstr, exec_li]; rfl, RM.set hrm (.void _)⟩
  | int k =>
    have hwk : ctx.dm.width k ≤ X := by simpa [Select.fitsTy, Select.fits] using hok
    by_cases hk : k = .bool
    · subst hk
      have hsel : Select.selInstr X ctx.dm ctx.tenv s (.cast d (.int .bool) a) =
          [.alui .sltu d a 1, .alui .xor d d 1] := rfl
      rw [hsel]
      cases va with
      | int k' x =>
        rw [exec_truthOps hx (by omega) _ _ _ _ (VM.isWord_int hra)]
        obtain ⟨rfl, rfl⟩ := pure_ok h
        obtain ⟨hw, hr, hwx⟩ := VM.int_inv hra
        rw [hw, bits_int, ofInt_mod]
        have hz := ofInt_eq_zero hdm hr hwx
        have e : ctx.dm.convert .bool x = if (x != 0) then 1 else 0 := by
          unfold DataModel.convert; by_cases h0 : x = 0 <;> simp [h0]
        have e' : (if ofInt X x = 0 then 0 else 1) = if (x != 0) then 1 else 0 := by
          by_cases h0 : x = 0
          · simp [h0, ofInt_zero]
          · simp [h0, hz]
        rw [e, e']
        exact ⟨_, rfl, RM.set hrm (vm_bool (by omega) _)⟩
      | ptr p =>
        rw [exec_truthOps hx (by omega) _ _ _ _ (VM.isWord_ptr hra)]
        simp only [castVal] at h
        obtain ⟨b, m1, hb, h1⟩ := bind_ok h
        obtain ⟨hm, hbt, -⟩ := truth_ok hdm hra hb
        subst hm
        obtain ⟨rfl, rfl⟩ := pure_ok h1
        rw [(VM.ptr_inv hra).1] at hbt ⊢
        have e : (if (Val.ptr p).bits X = 0 then 0 else 1) = if b then 1 else 0 := by
          by_cases h0 : (Val.ptr p).bits X = 0
          · have hb : b = false := by
              cases b
              · rfl
              · exact absurd h0 (hbt.1 rfl)
            simp only [h0, hb, ↓reduceIte, Bool.false_eq_true]
          · have hb : b = true := hbt.2 h0
            simp only [h0, hb, ↓reduceIte]
        rw [e]
        exact ⟨_, rfl, RM.set hrm (vm_bool (by omega) _)⟩
      | byte k' x t =>
        rw [castVal_int_byte] at h
        simp only [IntKind.isChar, Bool.false_eq_true, ↓reduceIte] at h
        cases t with
        | indet => obtain ⟨_, _, h1, -⟩ := bind_ok h; exact (throw_ok h1).elim
        | prov i =>
        obtain ⟨rfl, rfl⟩ := pure_ok (show (pure (Value.int .bool (ctx.dm.convert .bool x)) : Act Value) m = _ from h)
        obtain ⟨hw, -, hr, hwx, -⟩ := VM.byte_inv hra
        rw [exec_truthOps hx (by omega) _ _ _ _ (by rw [hw]; rfl), hw,
          show (Val.byte (ofInt X x) (.prov i)).bits X = ofInt X x % 2 ^ X from rfl, ofInt_mod]
        have hz := ofInt_eq_zero hdm hr hwx
        have e : ctx.dm.convert .bool x = if (x != 0) then 1 else 0 := by
          unfold DataModel.convert; by_cases h0 : x = 0 <;> simp [h0]
        have e' : (if ofInt X x = 0 then 0 else 1) = if (x != 0) then 1 else 0 := by
          by_cases h0 : x = 0
          · simp [h0, ofInt_zero]
          · simp [h0, hz]
        rw [e, e']
        exact ⟨_, rfl, RM.set hrm (vm_bool (by omega) _)⟩
      | missing => exact (throw_ok h).elim
      | _ => simp only [castVal] at h; exact (stuck_ok h).elim
    · rw [selInstr_cast_int hk]
      cases va with
      | int k' x =>
        rw [castVal_int_int hk] at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        obtain ⟨hw, hr, hwx⟩ := VM.int_inv hra
        rw [exec_toInt_int hw, ← List.append_nil (Select.wrap X ctx.dm k d d),
          exec_wrap hx hX hwk (set_same _ _ _) (ofInt_lt X x), set_set,
          convert_ofInt_of hdm hr hwx hwk]
        exact ⟨_, rfl, RM.set hrm (VM.int (ctx.dm.convert_inRange k x (hdm.widths k)) hwk)⟩
      | ptr p =>
        rw [castVal_int_ptr hk] at h
        obtain ⟨n, m1, hn, h1⟩ := bind_ok h
        have hnp := exposeAddr_ok hn
        subst hnp
        obtain ⟨hw, hpa⟩ := VM.ptr_inv hra
        split at h1
        · rename_i hin
          obtain ⟨rfl, rfl⟩ := pure_ok h1
          have hin' := of_decide_eq_true hin
          rw [exec_toInt_ptr hw hn, hx, ← List.append_nil (Select.wrap X ctx.dm k d d),
            exec_wrap hx hX hwk (set_same _ _ _) (Nat.mod_lt _ (Nat.two_pow_pos X)), set_set,
            Nat.mod_eq_of_lt hpa, ctx.dm.convert_of_inRange k _ (hdm.widths k) hin']
          exact ⟨_, rfl, RM.set hrm (VM.int hin' hwk)⟩
        · exact (throw_ok h1).elim
      | byte k' x t =>
        rw [castVal_int_byte] at h
        obtain ⟨hw, -, hr, hwx, hz⟩ := VM.byte_inv hra
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := pure_ok h
          rw [hc, exec_toInt_byte hw, ← List.append_nil (Select.wrap X ctx.dm k d d),
            exec_wrap_byte hx hc hwk (set_same _ _ _) (ofInt_lt X x), set_set,
            convert_ofInt_of hdm hr hwx hwk]
          exact ⟨_, rfl, RM.set hrm (VM.byte hc (ctx.dm.convert_inRange k x (hdm.widths k)) hwk
            fun h => by rw [hz h]; exact ctx.dm.convert_of_inRange k 0 (hdm.widths k) (inRange_zero' _ _))⟩
        · rename_i hc
          cases t with
          | indet => obtain ⟨_, _, h1, -⟩ := bind_ok h; exact (throw_ok h1).elim
          | prov i =>
          obtain ⟨rfl, rfl⟩ := pure_ok (show (pure (Value.int k (ctx.dm.convert k x)) : Act Value) m = _ from h)
          rw [Bool.eq_false_iff.2 hc, exec_toInt_num hw, ← List.append_nil (Select.wrap X ctx.dm k d d),
            exec_wrap hx hX hwk (set_same _ _ _) (ofInt_lt X x), set_set,
            convert_ofInt_of hdm hr hwx hwk]
          exact ⟨_, rfl, RM.set hrm (VM.int (ctx.dm.convert_inRange k x (hdm.widths k)) hwk)⟩
      | _ => cases k <;> first | exact absurd rfl hk | cases h
  | pointer q t =>
    have hsel : Select.selInstr X ctx.dm ctx.tenv s (.cast d (.pointer q t) a) =
        [.toPtr d a] := rfl
    rw [hsel]
    cases va with
    | int k' x =>
      simp only [castVal] at h
      obtain ⟨_, m1, hg, h1⟩ := bind_ok h
      cases hg
      obtain ⟨rfl, rfl⟩ := pure_ok h1
      obtain ⟨hw, -, -⟩ := VM.int_inv hra
      rw [exec_toPtr_int hw, hx, ofInt_mod, convert_ulong_toNat hdm]
      exact ⟨_, rfl, RM.set hrm (VM.ptr (Nat.lt_of_le_of_lt (intToPtr_addr _ _) (ofInt_lt X x)))⟩
    | ptr p =>
      have hpv : v = .ptr p ∧ m' = m := by
        simp only [castVal] at h
        cases hsa : safecc.C.sizeAlign ctx.dm ctx.tenv t with
        | none =>
          rw [hsa] at h
          exact pure_ok h
        | some sa =>
          rw [hsa] at h
          obtain ⟨sz, al⟩ := sa
          dsimp only at h
          split at h
          · exact (throw_ok h).elim
          · exact pure_ok h
      obtain ⟨rfl, rfl⟩ := hpv
      have hw := (VM.ptr_inv hra).1
      rw [exec_toPtr_ptr hw]
      exact ⟨_, rfl, RM.set hrm (hw ▸ hra)⟩
    | byte k' x t =>
      simp only [castVal] at h
      cases t with
      | indet => obtain ⟨_, _, h1, -⟩ := bind_ok h; exact (throw_ok h1).elim
      | prov i =>
      obtain ⟨_, _, h0, h⟩ := bind_ok h
      cases h0
      obtain ⟨_, m1, hg, h1⟩ := bind_ok h
      cases hg
      obtain ⟨rfl, rfl⟩ := pure_ok h1
      obtain ⟨hw, -⟩ := VM.byte_inv hra
      rw [exec_toPtr_num hw, hx, ofInt_mod, convert_ulong_toNat hdm]
      exact ⟨_, rfl, RM.set hrm (VM.ptr (Nat.lt_of_le_of_lt (intToPtr_addr _ _) (ofInt_lt X x)))⟩
    | missing => exact (throw_ok h).elim
    | _ => simp only [castVal] at h; exact (stuck_ok h).elim
  | _ => cases va <;> cases h

end Cases5

section Cases6

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

theorem sel_ptrAdd {d a b : Temp} {elem : CType} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hsv : tmp s = .void)
    (hda : a ≠ s) (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (h : (Flat.Instr.ptrAdd d elem a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.ptrAdd d elem a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp1
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  unfold ptrAddVal at h1
  obtain ⟨n, m2, hn1, h2⟩ := bind_ok h1
  obtain ⟨htb, hm⟩ := asInt_ok hn1
  subst hm
  obtain ⟨hwb, hrb, -⟩ := VM.num (hrm b) htb
  obtain ⟨sa, m3, hsa1, h3⟩ := bind_ok h2
  obtain ⟨hsa, hm⟩ := sizeAlignOf_ok hsa1
  subst hm
  obtain ⟨sz, al⟩ := sa
  dsimp only at h3
  obtain ⟨_, m4, hg, h4⟩ := bind_ok h3
  cases hg
  obtain ⟨q, m5, hq1, h5⟩ := bind_ok h4
  obtain ⟨hq, hm⟩ := liftUB_ok hq1
  subst hm
  obtain ⟨rfl, rfl⟩ := pure_ok h5
  obtain ⟨rfl, h0, hlt⟩ := ptrAdd_ok hb hq
  have hsz : Select.sizeOf ctx.dm ctx.tenv elem = sz := by
    unfold Select.sizeOf; rw [hsa]; rfl
  unfold SelOk
  simp only [Select.selInstr, hsz, exec_alui, exec_alu, hx, set_same, set_ne _ _ hda, hwb, hra,
    aluVal_ne_add (show Sel.AluOp.mul ≠ .add by decide), hrb, aluVal_ptr_add, bits_int, Sel.AluOp.eval, Nat.mod_mod, isWord_int, isWord_ptr]
  have hr : (p.addr : Int) + n * sz < (2 : Int) ^ X := by
    have := Int.ofNat_le.mpr hl
    have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
    omega
  rw [ptrAdd_addr h0 hr]
  exact ⟨_, rfl, RM.set (RM.set_void hrm hsv _) (VM.ptr (by
    have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
    dsimp only
    omega))⟩

theorem sel_ptrDiff {d a b : Temp} {elem : CType} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs)
    (h : (Flat.Instr.ptrDiff d elem a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s (.ptrDiff d elem a b))
      d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hwl : ctx.dm.width .long ≤ X := Nat.le_of_eq hdm.long
  have hsl : ctx.dm.isSigned .long = true := rfl
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp1
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  unfold ptrDiffVal at h1
  obtain ⟨q, m2, hq1, h2⟩ := bind_ok h1
  obtain ⟨htb, hm⟩ := asPtr_ok hq1
  subst hm
  obtain ⟨hrb, hqa⟩ := VM.ptr_inv (htb ▸ hrm b)
  obtain ⟨sa, m3, hsa1, h3⟩ := bind_ok h2
  obtain ⟨hsa, hm⟩ := sizeAlignOf_ok hsa1
  subst hm
  obtain ⟨sz, al⟩ := sa
  dsimp only at h3
  cases hcb : (!decide (ctx.dm.inRange .long ((p.addr : Int) - q.addr)) ||
      !decide (ctx.dm.inRange .long (sz : Int)))
  · rw [hcb] at h3
    simp only [Bool.false_eq_true, ↓reduceIte] at h3
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hcb
    obtain ⟨hxr, hszr⟩ := hcb
    have h4 := h3
    obtain ⟨_, m5, hg, h5⟩ := bind_ok h4
    cases hg
    obtain ⟨z, m6, hz1, h6⟩ := bind_ok h5
    obtain ⟨hz, hm⟩ := liftUB_ok hz1
    subst hm
    obtain ⟨hsz0, hdv, rfl⟩ := ptrDiff_ok hz
    split at h6
    · rename_i hzr
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      have hsz : Select.sizeOf ctx.dm ctx.tenv elem = sz := by
        unfold Select.sizeOf; rw [hsa]; rfl
      have hsz' : ofInt X (sz : Int) ≠ 0 := fun e =>
        hsz0 (Int.ofNat_inj.mp ((ofInt_eq_zero hdm hszr hwl).mp e))
      unfold SelOk
      simp only [Select.selInstr, hsz, exec_alui, exec_alu, hx, set_same, hrb, hra,
        aluVal_ne_add (show Sel.AluOp.sub ≠ .add by decide), aluVal_int, bits_ptr, ofInt_mod,
        Sel.AluOp.eval, hsz', ↓reduceIte, sgn_ofInt hdm hsl hxr hwl, sgn_ofInt hdm hsl hszr hwl,
        Int.tdiv_eq_ediv_of_dvd (Int.dvd_of_emod_eq_zero hdv), set_set, isWord_int, isWord_ptr]
      exact ⟨_, rfl, RM.set hrm (VM.int (of_decide_eq_true hzr) hwl)⟩
    · exact (throw_ok h6).elim
  · rw [hcb] at h3
    simp only [↓reduceIte] at h3
    obtain ⟨_, _, hth, _⟩ := bind_ok h3
    exact (throw_ok hth).elim

end Cases6

section Cases7

variable {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat} {env : Env} {tmp : Temps}
  {regs : Regs} {m m' : Mem} {v : Value}

theorem sel_assignOp {d a old b : Temp} {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {s : Temp} (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hsv : tmp s = .void)
    (hsa : a ≠ s) (hso : old ≠ s) (hsb : b ≠ s)
    (hwl : ctx.dm.width lk ≤ X) (hwc : ctx.dm.width ck ≤ X)
    (h : (Flat.Instr.assignOp d lk op ck post a old b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m'
      (Select.selInstr X ctx.dm ctx.tenv s (.assignOp d lk op ck post a old b)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hX := hdm.pos
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp1
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  unfold assignOpVal at h1
  obtain ⟨o', m2, ho1, h2⟩ := bind_ok h1
  obtain ⟨hto', hm⟩ := Kit.opLeft_ok ho1
  subst hm
  obtain ⟨o, hto, rfl⟩ : ∃ o, (tmp old).num? = some o ∧ o' = ctx.dm.convert ck o := by
    cases hv : tmp old with
    | int k0 y0 => rw [hv] at hto'; cases hto'; exact ⟨_, rfl, rfl⟩
    | byte k0 y0 tg =>
      rw [hv] at hto'
      cases tg with
      | indet => cases hto'
      | prov i =>
        simp only [opLeft?] at hto'
        split at hto'
        · cases hto'
        · cases hto'; exact ⟨_, rfl, rfl⟩
    | _ => rw [hv] at hto'; cases hto'
  have hvo := hrm old
  obtain ⟨y, m3, hy1, h3⟩ := bind_ok h2
  obtain ⟨ky, htb, hky, hm⟩ := shiftOperand_ok hy1
  subst hm
  obtain ⟨hrb, hyr, hwy⟩ := VM.int_inv (htb ▸ hrm b)
  obtain ⟨res, m4, hr1, h4⟩ := bind_ok h3
  obtain ⟨hres, hm⟩ := liftUB_ok hr1
  subst hm
  dsimp only at h4
  obtain ⟨u, m5, hst, h5⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := pure_ok h5
  cases u
  have hcr := ctx.dm.convert_inRange ck o (hdm.widths ck)
  have hresr := arith_inRange' (hdm.widths ck) hcr hyr hky hres
  have hnr := ctx.dm.convert_inRange lk res (hdm.widths lk)
  have hst' := storeVal_vm hdm (show Select.fitsTy X ctx.dm (.int lk) = true by
    simpa [Select.fitsTy, Select.fits] using hwl) (VM.int hnr hwl) hst
  unfold SelOk
  simp only [Select.selInstr]
  -- the operator takes the number of the left operand
  have hstep : ∀ os M, execOps (Kit.mapCtx g ctx) env (Select.wrap X ctx.dm ck s old ++
      .alu (Select.aluOf ctx.dm op ck) s s b :: os) regs M =
      execOps (Kit.mapCtx g ctx) env (.alu (Select.aluOf ctx.dm op ck) s s b :: os)
        (regs.set s (.int (ofInt X (ctx.dm.convert ck o)))) M := by
    intro os M
    have hwb : (regs b).isWord = true := by rw [hrb]; rfl
    cases hv : tmp old with
    | int k0 y0 =>
      rw [hv] at hto hvo; cases hto
      obtain ⟨hro, hor, hw0⟩ := VM.int_inv hvo
      rw [exec_wrap hx hX hwc hro (ofInt_lt X o), convert_ofInt_of hdm hor hw0 hwc]
    | byte k0 y0 tg =>
      rw [hv] at hto hvo
      cases tg with
      | indet => cases hto
      | prov i =>
      cases hto
      obtain ⟨hro, -, hor, hw0, -⟩ := VM.byte_inv hvo
      obtain ⟨w, hw, hww⟩ := exec_wrap_num (c := Kit.mapCtx g ctx) (env := env) (m := M) (d := s)
        (os := .alu (Select.aluOf ctx.dm op ck) s s b :: os) hx hX hwc hro (ofInt_lt X o)
      rw [convert_ofInt_of hdm hor hw0 hwc] at hww
      rw [hw]
      rcases hww with rfl | rfl
      · rfl
      · exact exec_alu_num hsb hwb
    | _ => rw [hv] at hto; cases hto
  rw [hstep, List.append_assoc,
    exec_arith hx hdm hcr hwc hyr hwy hky (set_same _ _ _)
      (by rw [set_ne _ _ hsb]; exact hrb) hres,
    set_set, exec_wrap hx hX hwl (set_same _ _ _) (ofInt_lt X res), set_set,
    convert_ofInt_of hdm hresr hwc hwl]
  rw [← set_same regs s (Val.int (ofInt X (ctx.dm.convert lk res))),
    ← offset_zero (c := Kit.mapCtx g ctx) (p := p) (by rw [hx]; exact hpa)] at hst'
  rw [exec_store (by rw [set_ne _ _ hsa]; exact hra) hst', exec_mv]
  refine ⟨_, rfl, RM.set (RM.set_void hrm hsv _) ?_⟩
  cases post
  · simp only [Bool.false_eq_true, ↓reduceIte, set_same]
    exact VM.int hnr hwl
  · simp only [↓reduceIte, set_ne _ _ hso]
    exact hvo

theorem sel_ptrAssignAdd {d a old b : Temp} {elem : CType} {post : Bool} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hsv : tmp s = .void)
    (hsa : a ≠ s) (hso : old ≠ s) (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (h : (Flat.Instr.ptrAssignAdd d elem post a old b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m'
      (Select.selInstr X ctx.dm ctx.tenv s (.ptrAssignAdd d elem post a old b)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  simp only [Flat.Instr.eval] at h
  obtain ⟨p, m1, hp1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asPtr_ok hp1
  subst hm
  obtain ⟨hra, hpa⟩ := VM.ptr_inv (hta ▸ hrm a)
  obtain ⟨po, m2, ho1, h2⟩ := bind_ok h1
  obtain ⟨hto, hm⟩ := asPtr_ok ho1
  subst hm
  obtain ⟨hro, hpo⟩ := VM.ptr_inv (hto ▸ hrm old)
  unfold ptrAssignAddVal at h2
  obtain ⟨n, m3, hn1, h3⟩ := bind_ok h2
  obtain ⟨htb, hm⟩ := asInt_ok hn1
  subst hm
  obtain ⟨hwb, hrb, -⟩ := VM.num (hrm b) htb
  obtain ⟨sa, m4, hsa1, h4⟩ := bind_ok h3
  obtain ⟨hsa', hm⟩ := sizeAlignOf_ok hsa1
  subst hm
  obtain ⟨sz, al⟩ := sa
  dsimp only at h4
  obtain ⟨_, m5, hg, h5⟩ := bind_ok h4
  cases hg
  obtain ⟨q, m6, hq1, h6⟩ := bind_ok h5
  obtain ⟨hq, hm⟩ := liftUB_ok hq1
  subst hm
  obtain ⟨u, m7, hst, h7⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok h7
  cases u
  obtain ⟨rfl, h0, hlt⟩ := ptrAdd_ok hb hq
  have hsz : Select.sizeOf ctx.dm ctx.tenv elem = sz := by
    unfold Select.sizeOf; rw [hsa']; rfl
  have hr : (po.addr : Int) + n * sz < (2 : Int) ^ X := by
    have := Int.ofNat_le.mpr hl
    have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
    omega
  have hqa : ((po.addr : Int) + n * sz).toNat < 2 ^ X := by
    have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
    omega
  have hst' := storeVal_vm hdm (show Select.fitsTy X ctx.dm (.pointer {} elem) = true from rfl)
    (VM.ptr hqa) hst
  unfold SelOk
  simp only [Select.selInstr, hsz, exec_alui, exec_alu, hx, set_same, set_ne _ _ hso, hwb, hro,
    aluVal_ne_add (show Sel.AluOp.mul ≠ .add by decide), hrb, aluVal_ptr_add, bits_int, Sel.AluOp.eval, Nat.mod_mod, set_set,
    ptrAdd_addr h0 hr, isWord_int, isWord_ptr]
  rw [← set_same regs s (Val.ptr { po with addr := ((po.addr : Int) + n * sz).toNat }),
    ← offset_zero (c := Kit.mapCtx g ctx) (p := p) (by rw [hx]; exact hpa)] at hst'
  rw [exec_store (by rw [set_ne _ _ hsa]; exact hra) hst', exec_mv]
  refine ⟨_, rfl, RM.set (RM.set_void hrm hsv _) ?_⟩
  cases post
  · simp only [Bool.false_eq_true, ↓reduceIte, set_same]
    exact VM.ptr hqa
  · simp only [↓reduceIte, set_ne _ _ hso, hro]
    exact VM.ptr hpo

/-! ## The test of an arithmetic operator -/

section Run

variable {d a b s : Temp} {k ky : IntKind} {x y : Int}
  (hdm : DMOK ctx.dm X) (hx : Sel.xlen (Kit.mapCtx g ctx) = X)
  (hra : regs a = .int (ofInt X x)) (hrb : regs b = .int (ofInt X y))
  (hxr : ctx.dm.inRange k x) (hwk : ctx.dm.width k ≤ X)
  (had : a ≠ d) (hbd : b ≠ d) (has : a ≠ s) (hbs : b ≠ s) (hds : d ≠ s)
  (has1 : a ≠ s + 1) (hbs1 : b ≠ s + 1) (hds1 : d ≠ s + 1)

/-- What running the operations of a test has to show: they end with the
truth value of "the operator is defined" in `d` and change `d` and the two
scratch registers only. -/
def RunOk (ctx : Ctx Cfg.Graph) (g : Cfg.Graph → Sel.Graph) (X : Nat) (env : Env) (regs : Regs)
    (s d : Temp) (op : DataModel.ArithOp) (k : IntKind) (a b : Temp) (x y : Int) : Prop :=
  ∀ mm, ∃ r', execOps (Kit.mapCtx g ctx) env (Select.arithOk X ctx.dm s d op k a b) regs mm
      = .ok (r', mm) ∧
    r' d = .int (if (ctx.dm.arith op k x y).isOk then 1 else 0) ∧
    ∀ t, t ≠ d → t ≠ s → t ≠ s + 1 → r' t = regs t

include hdm hx hra hrb hxr hwk had hbd has hbs hds in
/-- The operations for the test of a shift (§6.5.7p3, §6.5.7p4). -/
theorem run_shift {op : DataModel.ArithOp} (hop : op = .shl ∨ op = .shr)
    (hyr : ctx.dm.inRange ky y) (hwy : ctx.dm.width ky ≤ X) :
    RunOk ctx g X env regs s d op k a b x y := by
  intro mm
  rcases hop with rfl | rfl <;> cases hs : ctx.dm.isSigned k <;>
    simp only [Select.arithOk, hs, ↓reduceIte, Bool.false_eq_true, exec_li, exec_alu_int hx,
      exec_alui_int hx, set_same, set_ne, ne_eq, not_false_eq_true, hra, hrb,
      Val.isInt, Val.word, execOps_nil, had, hbd, has, hbs, hds, hx] <;>
    refine ⟨_, rfl, ?_, fun t h1 h2 h3 => by
      simp only [set_ne _ _ h1, set_ne _ _ h2]⟩ <;>
    simp only [set_same] <;>
    first
    | exact congrArg _ (ok_shr hdm hwk hyr hwy)
    | exact congrArg _ (ok_shl_unsigned hdm hwk hyr hwy hs)
    | exact congrArg _ (ok_shl_signed hdm hs hxr hwk hyr hwy)

include hdm hx hra hrb hxr hwk had hbd hbs hds in
/-- The operations for the test of a division or remainder (§6.5.5p5,
§6.5.5p6). -/
theorem run_div {op : DataModel.ArithOp} (hop : op = .div ∨ op = .rem)
    (hyr : ctx.dm.inRange k y) :
    RunOk ctx g X env regs s d op k a b x y := by
  intro mm
  rcases hop with rfl | rfl <;> cases hs : ctx.dm.isSigned k <;>
    simp only [Select.arithOk, hs, ↓reduceIte, Bool.false_eq_true, exec_li, exec_alu_int hx,
      exec_alui_int hx, set_same, set_ne, ne_eq, not_false_eq_true, hra, hrb,
      Val.isInt, Val.word, execOps_nil, had, hbd, hbs, hds, hx] <;>
    refine ⟨_, rfl, ?_, fun t h1 h2 h3 => by
      simp only [set_ne _ _ h1, set_ne _ _ h2]⟩ <;>
    simp only [set_same] <;>
    first
    | exact congrArg _ (ok_div_unsigned hdm (Or.inl rfl) hs hxr hyr hwk)
    | exact congrArg _ (ok_div_unsigned hdm (Or.inr rfl) hs hxr hyr hwk)
    | exact congrArg _ (ok_div_signed hdm (Or.inl rfl) hs hxr hyr hwk)
    | exact congrArg _ (ok_div_signed hdm (Or.inr rfl) hs hxr hyr hwk)

/-- The operations for an operator that is always defined. -/
theorem run_const {op : DataModel.ArithOp} (h8 : 8 ≤ X) (hx : Sel.xlen (Kit.mapCtx g ctx) = X)
    (hops : Select.arithOk X ctx.dm s d op k a b = [.li d 1])
    (hok : (ctx.dm.arith op k x y).isOk = true) :
    RunOk ctx g X env regs s d op k a b x y := by
  intro mm
  have h1X : 1 % 2 ^ X = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  rw [hops, exec_li, execOps_nil, hx, h1X]
  refine ⟨_, rfl, ?_, fun t h1 _ _ => set_ne _ _ h1⟩
  rw [set_same, hok]; rfl

include hdm hx hra hrb hxr hds in
/-- The operations for the test of signed `+`, `-`, `*` of a kind of at most
half a register (§6.5p5). -/
theorem run_narrow {op : DataModel.ArithOp} (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (hyr : ctx.dm.inRange k y) (hs : ctx.dm.isSigned k = true) (hn : 2 * ctx.dm.width k ≤ X) :
    RunOk ctx g X env regs s d op k a b x y := by
  intro mm
  rcases hop with rfl | rfl | rfl <;>
    simp only [Select.arithOk, hs, hn, ↓reduceIte, exec_alu_int hx,
      exec_alui_int hx, exec_ext_int hx, set_same, set_ne, ne_eq, not_false_eq_true, hra, hrb,
      Val.isInt, Val.word, execOps_nil, hds] <;>
    refine ⟨_, rfl, ?_, fun t h1 h2 h3 => by
      simp only [set_ne _ _ h1, set_ne _ _ h2]⟩ <;>
    simp only [set_same] <;>
    first
    | exact congrArg _ (ok_narrow hdm (Or.inl rfl) hs hxr hyr hn)
    | exact congrArg _ (ok_narrow hdm (Or.inr (Or.inl rfl)) hs hxr hyr hn)
    | exact congrArg _ (ok_narrow hdm (Or.inr (Or.inr rfl)) hs hxr hyr hn)

include hdm hx hra hrb hxr had hbd has hbs hds has1 hbs1 hds1 in
/-- The operations for the test of signed `+`, `-`, `*` of a kind as wide as
a register (§6.5p5). -/
theorem run_full {op : DataModel.ArithOp} (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (hyr : ctx.dm.inRange k y) (hs : ctx.dm.isSigned k = true) (hn : ¬ 2 * ctx.dm.width k ≤ X)
    (hw : ctx.dm.width k = X) :
    RunOk ctx g X env regs s d op k a b x y := by
  intro mm
  have hss1 : s ≠ s + 1 := Nat.ne_of_lt (Nat.lt_succ_self s)
  rcases hop with rfl | rfl | rfl <;>
    simp only [Select.arithOk, hs, hn, ↓reduceIte, exec_li, exec_alu_int hx,
      exec_alui_int hx, set_same, set_ne, ne_eq, not_false_eq_true, hra, hrb,
      Val.isInt, Val.word, execOps_nil, had, hbd, has, hbs, hds, has1, hbs1, hds1,
      hss1, hx] <;>
    refine ⟨_, rfl, ?_, fun t h1 h2 h3 => by
      simp only [set_ne _ _ h1, set_ne _ _ h2, set_ne _ _ h3]⟩ <;>
    simp only [set_same] <;>
    first
    | exact congrArg _ (ok_add_full hdm hs hxr hyr hw)
    | exact congrArg _ (ok_sub_full hdm hs hxr hyr hw)
    | exact congrArg _ (ok_mul_full hdm hs hxr hyr hw)

end Run

/-- The test of an arithmetic operator: the selected operations leave 1 in
the destination exactly when `DataModel.arith` is defined on the operands. -/
theorem sel_arithOk {d a b : Temp} {op : DataModel.ArithOp} {k : IntKind} {s : Temp}
    (hdm : DMOK ctx.dm X) (hrm : RM ctx.dm X tmp regs) (hsv : tmp s = .void)
    (hsv1 : tmp (s + 1) = .void) (has : a ≠ s) (hbs : b ≠ s) (hds : d ≠ s)
    (has1 : a ≠ s + 1) (hbs1 : b ≠ s + 1) (hds1 : d ≠ s + 1)
    (hok : Select.instrOk X ctx.dm (.arithOk d op k a b) = true)
    (h : (Flat.Instr.arithOk d op k a b).eval ctx env tmp m = .ok (v, m')) :
    SelOk ctx g X env tmp regs m m'
      (Select.selInstr X ctx.dm ctx.tenv s (.arithOk d op k a b)) d v := by
  have hx : Sel.xlen (Kit.mapCtx g ctx) = X := hdm.ptr
  have hX := hdm.pos
  simp only [Select.instrOk, Bool.and_eq_true, Select.fits, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hwk, hda⟩, hdb⟩, hwide⟩ := hok
  simp only [Flat.Instr.eval] at h
  obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
  obtain ⟨hta, hm⟩ := asIntOf_ok hx1
  subst hm
  obtain ⟨hra, hxr, -⟩ := VM.int_inv (hta ▸ hrm a)
  unfold Flat.arithOkVal at h1
  obtain ⟨y, m2, hy1, h2⟩ := bind_ok h1
  obtain ⟨ky, htb, hky, hm⟩ := shiftOperand_ok hy1
  subst hm
  obtain ⟨hrb, hyr, hwy⟩ := VM.int_inv (htb ▸ hrm b)
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  have had : a ≠ d := fun e => hda e.symm
  have hbd : b ≠ d := fun e => hdb e.symm
  have hyk : op.isShift = false → ctx.dm.inRange k y := fun e => hky e ▸ hyr
  suffices key : RunOk ctx g X env regs s d op k a b x y by
    obtain ⟨r', he, hd, ho⟩ := key _
    refine ⟨r', he, ?_⟩
    intro t
    simp only [Temps.set]
    split
    · next e => subst e; rw [hd]; exact vm_intVal hdm _
    · next e =>
      by_cases e1 : t = s
      · subst e1; rw [hsv]; exact .void _
      · by_cases e2 : t = s + 1
        · subst e2; rw [hsv1]; exact .void _
        · rw [ho t e e1 e2]; exact hrm t
  have hasm : ∀ {op : DataModel.ArithOp}, op = .add ∨ op = .sub ∨ op = .mul →
      ctx.dm.inRange k y → RunOk ctx g X env regs s d op k a b x y := by
    intro op hop hyr
    cases hs : ctx.dm.isSigned k
    · refine run_const hX hx ?_ ?_
      · rcases hop with rfl | rfl | rfl <;> simp only [Select.arithOk, hs, Bool.false_eq_true, ↓reduceIte]
      · rcases hop with rfl | rfl | rfl <;>
          simp [DataModel.arith, DataModel.wrapOrOverflow, hs, Except.isOk, Except.toBool]
    · by_cases hn : 2 * ctx.dm.width k ≤ X
      · exact run_narrow hdm hx hra hrb hxr hds hop hyr hs hn
      · exact run_full hdm hx hra hrb hxr had hbd has hbs hds has1 hbs1 hds1 hop hyr hs hn
          (hwide.resolve_left hn)
  cases op with
  | add => exact hasm (Or.inl rfl) (hyk rfl)
  | sub => exact hasm (Or.inr (Or.inl rfl)) (hyk rfl)
  | mul => exact hasm (Or.inr (Or.inr rfl)) (hyk rfl)
  | div => exact run_div hdm hx hra hrb hxr hwk had hbd hbs hds (Or.inl rfl) (hyk rfl)
  | rem => exact run_div hdm hx hra hrb hxr hwk had hbd hbs hds (Or.inr rfl) (hyk rfl)
  | shl => exact run_shift hdm hx hra hrb hxr hwk had hbd has hbs hds (Or.inl rfl) hyr hwy
  | shr => exact run_shift hdm hx hra hrb hxr hwk had hbd has hbs hds (Or.inr rfl) hyr hwy
  | band | bor | bxor =>
    exact run_const hX hx rfl (by simp [DataModel.arith, Except.isOk, Except.toBool])

end Cases7

end safecc.Compiler.SelSim
