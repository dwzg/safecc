-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelInstrCases

/-!
# Pass 4: the per-instruction simulation lemma

`sel_instr`: the operations that instruction selection emits for a flat
instruction other than a call (`Select.selInstr`) do what the instruction
does in the C semantics (§6.5, §6.3, §6.5.16, §6.7.3p6). They reach the
same memory and leave registers that match the temporaries with the
instruction's value in its destination, and they contain no call. The cases
are in `SelInstrCases`.
-/

namespace safecc.Compiler.SelSim

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel)
open safecc.C.Interp
open Flat (Temp Temps)
open Sel (Val Regs Op ofInt)

theorem sel_instr {ctx : Ctx Cfg.Graph} {g : Cfg.Graph → Sel.Graph} {X : Nat}
    {env : Env} {tmp : Temps} {regs : Regs} {m m' : Mem} {v : Value} {ins : Flat.Instr}
    {s : Temp}
    (hdm : DMOK ctx.dm X)
    (hnc : ∀ d fty f args, ins ≠ .call d fty f args)
    (hok : Select.instrOk X ctx.dm ins = true)
    (hs : ∀ t ∈ Select.instrTemps ins, t < s)
    (hsv : tmp s = .void) (hsv1 : tmp (s + 1) = .void)
    (hrm : RM ctx.dm X tmp regs)
    (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (henv : AddrsOK X env) (hgl : AddrsOK X ctx.globals) (hfp : AddrsOK X ctx.funPtrs)
    (h : ins.eval ctx env tmp m = .ok (v, m')) :
    ∃ r', execOps (Kit.mapCtx g ctx) env (Select.selInstr X ctx.dm ctx.tenv s ins) regs m
        = .ok (r', m') ∧
      RM ctx.dm X (tmp.set ins.dest v) r' ∧
      ∀ o ∈ Select.selInstr X ctx.dm ctx.tenv s ins, Op.isCall o = false := by
  suffices hsel : SelOk ctx g X env tmp regs m m' (Select.selInstr X ctx.dm ctx.tenv s ins)
      ins.dest v by
    obtain ⟨r', h1, h2⟩ := hsel
    exact ⟨r', h1, h2, selInstr_noCall hnc⟩
  have hne : ∀ t ∈ Select.instrTemps ins, t ≠ s := fun t ht => Nat.ne_of_lt (hs t ht)
  cases ins with
  | const d k x => exact sel_const hdm hrm hok h
  | bool d b => exact sel_bool hdm hrm h
  | null d => exact sel_null hdm hrm h
  | addrOf d x => exact sel_addrOf hrm henv hgl h
  | funcAddr d f => exact sel_funcAddr hrm hfp h
  | member d a kd tag f => exact sel_member hdm hrm h
  | load d t a => exact sel_load hdm hrm hok h
  | unop d op k a =>
    cases op
    · exact sel_neg hdm hrm hok h
    · exact sel_bnot hdm hrm hok h
  | lnot d a => exact sel_lnot hdm hrm h
  | truth d a => exact sel_truth hdm hrm h
  | cast d dst a => exact sel_cast hdm hrm hok h
  | binop d op k a b => exact sel_binop hdm hrm hok h
  | cmp d op k a b => exact sel_cmp hdm hrm hok h
  | ptrCmp d op a b => exact sel_ptrCmp hdm hrm h
  | ptrAdd d elem a b =>
    exact sel_ptrAdd hdm hrm hsv (hne a (by simp [Select.instrTemps])) hb hl h
  | ptrDiff d elem a b => exact sel_ptrDiff hdm hrm h
  | store d t a b => exact sel_store hdm hrm hok h
  | loadInt d k a => exact sel_loadInt hdm hrm hok h
  | loadPtr d elem a => exact sel_loadPtr hdm hrm h
  | assignOp d lk op ck post a old b =>
    simp only [Select.instrOk, Bool.and_eq_true, Select.fits, decide_eq_true_eq] at hok
    exact sel_assignOp hdm hrm hsv (hne a (by simp [Select.instrTemps]))
      (hne old (by simp [Select.instrTemps])) (hne b (by simp [Select.instrTemps]))
      hok.1 hok.2 h
  | ptrAssignAdd d elem post a old b =>
    exact sel_ptrAssignAdd hdm hrm hsv (hne a (by simp [Select.instrTemps]))
      (hne old (by simp [Select.instrTemps])) hb hl h
  | vload d k a => exact sel_vload hdm hrm hok h
  | vstore d k a b => exact sel_vstore hdm hrm hok h
  | copy d a => exact sel_copy hrm h
  | norm d t a => exact sel_norm hdm hrm hok h
  | arithOk d op k a b =>
    have hlt : ∀ t ∈ Select.instrTemps (.arithOk d op k a b), t ≠ s + 1 :=
      fun t ht => Nat.ne_of_lt (Nat.lt_succ_of_lt (hs t ht))
    exact sel_arithOk hdm hrm hsv hsv1 (hne a (by simp [Select.instrTemps]))
      (hne b (by simp [Select.instrTemps])) (hne d (by simp [Select.instrTemps]))
      (hlt a (by simp [Select.instrTemps])) (hlt b (by simp [Select.instrTemps]))
      (hlt d (by simp [Select.instrTemps])) hok h
  | call d fty f args => exact absurd rfl (hnc d fty f args)

end safecc.Compiler.SelSim
