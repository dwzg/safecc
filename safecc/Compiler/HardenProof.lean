-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Harden
import safecc.Compiler.SelCorrect

/-!
# Pass 3b is correct

The plain semantics of the graph program with run-time checks simulates the
checked semantics of the program without them (`Cfg.checked`,
`safecc.Compiler.Checked`): where an arithmetic operator is undefined
(§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), the tests before it send
the program to its trap nodes, which end it with `trapStatus`; elsewhere
the tests pass and the instruction runs as before.

The states match when the hardened activation has the same variables and
its temporaries agree with the source's below the function's scratch
temporaries, which only the tests write.
-/

namespace safecc.Compiler.HardenProof

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel Fault Fun
  mainType)
open safecc.C.Interp
open Flat (Temp Temps)
open Kit (mapCtx mapFun bind_ok bind_ok_of)
open SelSim (pure_ok asIntOf_ok liftUB_ok shiftOperand_ok stuck_ok)
open SelCorrect (lt_scratch cfg_step_op)

/-! ## Where the translation puts instructions -/

section Layout

variable (dm : DataModel)

theorem build_length (c n : Nat) :
    ∀ (is : List Cfg.Instr) (off : Nat), (Harden.build dm c n is off).1.length = is.length
  | [], _ => rfl
  | _ :: is, off => by simp [Harden.build, build_length c n is]

theorem build_spec (c n : Nat) :
    ∀ (is : List Cfg.Instr) (off i : Nat) (ins : Cfg.Instr), is[i]? = some ins →
      ∃ q, (Harden.build dm c n is off).1[i]? =
          some (Harden.hardenNode dm c (n + off + q) ins).1 ∧
        ∀ j (h : j < (Harden.hardenNode dm c (n + off + q) ins).2.length),
          (Harden.build dm c n is off).2[q + j]? =
            some ((Harden.hardenNode dm c (n + off + q) ins).2[j])
  | [], _, _, _, h => by simp at h
  | i0 :: is, off, 0, ins, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨0, by simp [Harden.build], fun j hj => ?_⟩
    simp only [Harden.build, Nat.add_zero, Nat.zero_add] at hj ⊢
    rw [List.getElem?_append_left hj]
    simp [List.getElem?_eq_getElem hj]
  | i0 :: is, off, i + 1, ins, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨q, h1, h2⟩ :=
      build_spec c n is (off + (Harden.hardenNode dm c (n + off) i0).2.length) i ins h
    let L := (Harden.hardenNode dm c (n + off) i0).2.length
    refine ⟨L + q, ?_, fun j hj => ?_⟩
    · simp only [Harden.build, List.getElem?_cons_succ]
      rw [h1]; congr 3; omega
    · have e : n + (off + L) + q = n + off + (L + q) := by omega
      have := h2 j (by rw [e]; exact hj)
      simp only [Harden.build]
      rw [List.getElem?_append_right (by omega), show L + q + j - L = q + j by omega]
      rw [this]
      congr 2 <;> rw [e]

/-- The instructions of graph node `i`: its first one at `i`, the others
from some node `next` on. -/
theorem trBody_node (g : Cfg.Graph) {i : Nat} {ins : Cfg.Instr} (h : g.code[i]? = some ins) :
    ∃ next, (Harden.trBody dm g).code[i]? =
        some (Harden.hardenNode dm (Select.scratch g) next ins).1 ∧
      ∀ j (hj : j < (Harden.hardenNode dm (Select.scratch g) next ins).2.length),
        (Harden.trBody dm g).code[next + j]? =
          some ((Harden.hardenNode dm (Select.scratch g) next ins).2[j]) := by
  have hl : g.code.toList[i]? = some ins := by simpa using h
  obtain ⟨q, h1, h2⟩ := build_spec dm (Select.scratch g) g.code.size g.code.toList 0 i ins hl
  have hlen := build_length dm (Select.scratch g) g.code.size g.code.toList 0
  have hs : g.code.toList.length = g.code.size := by simp
  have hi : i < g.code.size := by
    have := (List.getElem?_eq_some_iff.1 hl).1; simpa using this
  refine ⟨g.code.size + 0 + q, ?_, fun j hj => ?_⟩
  · simp only [Harden.trBody, List.getElem?_toArray]
    rw [List.getElem?_append_left (by rw [hlen]; simpa using hi), h1]
  · simp only [Harden.trBody, List.getElem?_toArray]
    rw [List.getElem?_append_right (by rw [hlen, hs]; omega), hlen, hs,
      show g.code.size + 0 + q + j - g.code.size = q + j by omega]
    exact h2 j hj

end Layout

/-! ## The operands of an instruction that is evaluated or traps -/

section Operands

variable {B : Type} {ctx : Ctx B}

/-- The operands of unary minus, when it is evaluated (`b`) or traps. -/
theorem neg_operand {env : Env} {tmp : Temps} {d a : Temp} {k : IntKind} {b : Bool} {m : Mem}
    (hb : (b = true ∧ ∃ v m', (Flat.Instr.unop d .neg k a).eval ctx env tmp m = .ok (v, m')) ∨
      (b = false ∧ (Flat.Instr.unop d .neg k a).traps ctx.dm tmp = true)) :
    ∃ x, tmp a = .int k x ∧ (ctx.dm.neg k x).isOk = b := by
  rcases hb with ⟨rfl, v, m', h⟩ | ⟨rfl, h⟩
  · simp only [Flat.Instr.eval, unopVal] at h
    obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
    obtain ⟨hta, -⟩ := asIntOf_ok hx1
    obtain ⟨z, m2, hz1, -⟩ := bind_ok h1
    obtain ⟨hz, -⟩ := liftUB_ok hz1
    exact ⟨x, hta, by rw [hz]; rfl⟩
  · simp only [Flat.Instr.traps] at h
    split at h
    · next k' x e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨x, e, h⟩
    · cases h

/-- The operands of a binary operator, when it is evaluated (`b`) or
traps. -/
theorem binop_operands {env : Env} {tmp : Temps} {d a c : Temp} {op : DataModel.ArithOp}
    {k : IntKind} {b : Bool} {m : Mem}
    (hb : (b = true ∧ ∃ v m', (Flat.Instr.binop d op k a c).eval ctx env tmp m = .ok (v, m')) ∨
      (b = false ∧ (Flat.Instr.binop d op k a c).traps ctx.dm tmp = true)) :
    ∃ x ky y, tmp a = .int k x ∧ tmp c = .int ky y ∧ (op.isShift = false → ky = k) ∧
      (ctx.dm.arith op k x y).isOk = b := by
  rcases hb with ⟨rfl, v, m', h⟩ | ⟨rfl, h⟩
  · simp only [Flat.Instr.eval] at h
    obtain ⟨x, m1, hx1, h1⟩ := bind_ok h
    obtain ⟨hta, -⟩ := asIntOf_ok hx1
    unfold binopVal at h1
    obtain ⟨y, m2, hy1, h2⟩ := bind_ok h1
    obtain ⟨ky, htb, hky, -⟩ := shiftOperand_ok hy1
    obtain ⟨z, m3, hz1, -⟩ := bind_ok h2
    obtain ⟨hz, -⟩ := liftUB_ok hz1
    exact ⟨x, ky, y, hta, htb, hky, by rw [hz]; rfl⟩
  · simp only [Flat.Instr.traps] at h
    split at h
    · next ka x kb y ea eb =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h
      obtain ⟨⟨rfl, hk⟩, h⟩ := h
      refine ⟨x, kb, y, ea, eb, fun e => ?_, h⟩
      rcases hk with hk | hk
      · rw [e] at hk; cases hk
      · exact hk
    · cases h

/-- The operands of the operator of a compound assignment, when it is
evaluated (`b`) or traps. -/
theorem assignOp_operands {env : Env} {tmp : Temps} {d a old c : Temp} {op : DataModel.ArithOp}
    {lk ck : IntKind} {post : Bool} {b : Bool} {m : Mem}
    (hb : (b = true ∧ ∃ v m',
        (Flat.Instr.assignOp d lk op ck post a old c).eval ctx env tmp m = .ok (v, m')) ∨
      (b = false ∧ (Flat.Instr.assignOp d lk op ck post a old c).traps ctx.dm tmp = true)) :
    ∃ o ky y, tmp old = .int lk o ∧ tmp c = .int ky y ∧ (op.isShift = false → ky = ck) ∧
      (ctx.dm.arith op ck (ctx.dm.convert ck o) y).isOk = b := by
  rcases hb with ⟨rfl, v, m', h⟩ | ⟨rfl, h⟩
  · simp only [Flat.Instr.eval] at h
    obtain ⟨p, m1, -, h1⟩ := bind_ok h
    obtain ⟨o, m2, ho1, h2⟩ := bind_ok h1
    obtain ⟨hto, -⟩ := asIntOf_ok ho1
    unfold assignOpVal at h2
    obtain ⟨y, m3, hy1, h3⟩ := bind_ok h2
    obtain ⟨ky, htb, hky, -⟩ := shiftOperand_ok hy1
    obtain ⟨z, m4, hz1, -⟩ := bind_ok h3
    obtain ⟨hz, -⟩ := liftUB_ok hz1
    exact ⟨o, ky, y, hto, htb, hky, by rw [hz]; rfl⟩
  · simp only [Flat.Instr.traps] at h
    split at h
    · next ko o kb y eo eb =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h
      obtain ⟨⟨rfl, hk⟩, h⟩ := h
      refine ⟨o, kb, y, eo, eb, fun e => ?_, h⟩
      rcases hk with hk | hk
      · rw [e] at hk; cases hk
      · exact hk
    · cases h

/-- An instruction that traps fails in the plain semantics. -/
theorem traps_fails (env : Env) {tmp : Temps} {i : Flat.Instr} (m : Mem)
    (h : i.traps ctx.dm tmp = true) : ∃ f, i.eval ctx env tmp m = .error f := by
  cases he : i.eval ctx env tmp m with
  | error f => exact ⟨f, rfl⟩
  | ok r =>
    obtain ⟨v, m'⟩ := r
    exfalso
    cases i with
    | unop d op k a =>
      cases op with
      | bnot => cases h
      | neg =>
        obtain ⟨x, hx, h1⟩ := neg_operand (b := true) (.inl ⟨rfl, v, m', he⟩)
        obtain ⟨x', hx', h2⟩ := neg_operand (b := false) (env := env) (m := m) (.inr ⟨rfl, h⟩)
        rw [hx] at hx'; cases hx'; rw [h1] at h2; cases h2
    | binop d op k a c =>
      obtain ⟨x, ky, y, hx, hy, -, h1⟩ := binop_operands (b := true) (.inl ⟨rfl, v, m', he⟩)
      obtain ⟨x', ky', y', hx', hy', -, h2⟩ :=
        binop_operands (b := false) (env := env) (m := m) (.inr ⟨rfl, h⟩)
      rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'; rw [h1] at h2; cases h2
    | assignOp d lk op ck post a old c =>
      obtain ⟨o, ky, y, ho, hy, -, h1⟩ := assignOp_operands (b := true) (.inl ⟨rfl, v, m', he⟩)
      obtain ⟨o', ky', y', ho', hy', -, h2⟩ :=
        assignOp_operands (b := false) (env := env) (m := m) (.inr ⟨rfl, h⟩)
      rw [ho] at ho'; cases ho'; rw [hy] at hy'; cases hy'; rw [h1] at h2; cases h2
    | _ => cases h

end Operands

/-! ## The tests -/

section Tests

variable {ctx : Ctx Cfg.Graph}

/-- Temporaries that agree below `c`. -/
def Agree (c : Temp) (tmp tmp' : Temps) : Prop := ∀ t, t < c → tmp' t = tmp t

theorem Agree.set {c : Temp} {tmp tmp' : Temps} (h : Agree c tmp tmp') (d : Temp) (v : Value) :
    Agree c (tmp.set d v) (tmp'.set d v) := by
  intro t ht
  simp only [Temps.set]
  split
  · rfl
  · exact h t ht

/-- A write above `c` keeps the agreement. -/
theorem Agree.set_above {c : Temp} {tmp tmp' : Temps} (h : Agree c tmp tmp') {d : Temp}
    (hd : c ≤ d) (v : Value) : Agree c tmp (tmp'.set d v) := by
  intro t ht
  simp only [Temps.set]
  split
  · next e => exact absurd ht (by rw [e]; exact Nat.not_lt.2 hd)
  · exact h t ht

/-- An instruction reads the temporaries it mentions only. -/
theorem eval_congr (env : Env) {tmp tmp' : Temps} (i : Flat.Instr)
    (h : ∀ t ∈ Select.instrTemps i, tmp' t = tmp t) :
    i.eval ctx env tmp' = i.eval ctx env tmp := by
  cases i <;> simp only [Select.instrTemps, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at h <;> simp only [Flat.Instr.eval, h]

theorem eval_map (g : Cfg.Graph → Cfg.Graph) (env : Env) (tmp : Temps) (i : Flat.Instr) :
    i.eval (mapCtx g ctx) env tmp = i.eval ctx env tmp := by
  cases i <;> rfl

/-- Run instructions in sequence, none of them a call. -/
def runTests (ctx : Ctx Cfg.Graph) (env : Env) : List Flat.Instr → Temps → Act Temps
  | [], tmp => pure tmp
  | t :: ts, tmp => do
    let v ← t.eval ctx env tmp
    runTests ctx env ts (tmp.set t.dest v)

theorem asIntOf_int (k : IntKind) (x : Int) (m : Mem) : asIntOf k (.int k x) m = .ok (x, m) := by
  simp only [asIntOf, ↓reduceIte]; rfl

theorem operand_int {op : DataModel.ArithOp} {k ky : IntKind} (y : Int) (m : Mem)
    (h : op.isShift = false → ky = k) :
    (if op.isShift then asInt (.int ky y) else asIntOf k (.int ky y)) m = .ok (y, m) := by
  cases hs : op.isShift
  · rw [h hs]; simp only [Bool.false_eq_true, ↓reduceIte]; exact asIntOf_int k y m
  · rfl

/-- The value of a test on integer operands of the right kinds. -/
theorem arithOk_eval (env : Env) {tmp : Temps} {d a b : Temp} {op : DataModel.ArithOp}
    {k ky : IntKind} {x y : Int} (m : Mem) (ha : tmp a = .int k x) (hb : tmp b = .int ky y)
    (hk : op.isShift = false → ky = k) :
    (Flat.Instr.arithOk d op k a b).eval ctx env tmp m =
      .ok (intVal (ctx.dm.arith op k x y).isOk, m) := by
  simp only [Flat.Instr.eval, ha, hb]
  exact bind_ok_of (asIntOf_int k x m) (bind_ok_of (operand_int y m hk) rfl)

theorem truth_intVal (b : Bool) (m : Mem) : truth (intVal b) m = .ok (b, m) := by
  cases b <;> rfl

theorem inRange_zero (dm : DataModel) (k : IntKind) : dm.inRange k 0 := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  have h1 : (0 : Int) < (2 : Int) ^ (dm.width k - 1) := Int.pow_pos (by decide)
  have h2 : (0 : Int) < (2 : Int) ^ dm.width k := Int.pow_pos (by decide)
  split <;> omega

theorem const_zero (env : Env) (tmp : Temps) (d : Temp) (k : IntKind) (m : Mem) :
    (Flat.Instr.const d k 0).eval ctx env tmp m = .ok (.int k 0, m) := by
  simp only [Flat.Instr.eval, constVal, inRange_zero, decide_true, ↓reduceIte]; rfl

theorem cast_int (env : Env) {tmp : Temps} (d a : Temp) (k : IntKind) {k' : IntKind} {x : Int}
    (m : Mem) (ha : tmp a = .int k' x) :
    (Flat.Instr.cast d (.int k) a).eval ctx env tmp m = .ok (.int k (ctx.dm.convert k x), m) := by
  simp only [Flat.Instr.eval, ha]
  cases k <;> rfl

/-- An operator that `Harden.canTrap` excludes is defined on all operands
(§6.2.5p9). -/
theorem arith_isOk {dm : DataModel} {op : DataModel.ArithOp} {k : IntKind} (x y : Int)
    (h : Harden.canTrap dm op k = false) : (dm.arith op k x y).isOk = true := by
  cases op with
  | add | sub | mul =>
    simp only [Harden.canTrap] at h
    simp [DataModel.arith, DataModel.wrapOrOverflow, h, Except.isOk, Except.toBool]
  | band | bor | bxor => simp [DataModel.arith, Except.isOk, Except.toBool]
  | div | rem | shl | shr => simp [Harden.canTrap] at h

theorem neg_isOk {dm : DataModel} {k : IntKind} (x : Int) (h : dm.isSigned k = false) :
    (dm.neg k x).isOk = true := by
  simp [DataModel.neg, DataModel.wrapOrOverflow, h, Except.isOk, Except.toBool]

/-- An instruction that traps has tests. -/
theorem traps_tests {tmp : Temps} {i : Flat.Instr} (c : Temp)
    (h : i.traps ctx.dm tmp = true) : Harden.tests ctx.dm c i ≠ [] := by
  have env : Env := []
  have m : Mem := default
  cases i with
  | unop d op k a =>
    cases op with
    | bnot => cases h
    | neg =>
      obtain ⟨x, -, hx⟩ := neg_operand (env := env) (m := m) (.inr ⟨rfl, h⟩)
      cases hs : ctx.dm.isSigned k
      · rw [neg_isOk x hs] at hx; cases hx
      · simp [Harden.tests, hs]
  | binop d op k a b =>
    obtain ⟨x, ky, y, -, -, -, hx⟩ := binop_operands (env := env) (m := m) (.inr ⟨rfl, h⟩)
    cases hs : Harden.canTrap ctx.dm op k
    · rw [arith_isOk x y hs] at hx; cases hx
    · simp [Harden.tests, hs]
  | assignOp d lk op ck post a old b =>
    obtain ⟨o, ky, y, -, -, -, hx⟩ := assignOp_operands (env := env) (m := m) (.inr ⟨rfl, h⟩)
    cases hs : Harden.canTrap ctx.dm op ck
    · rw [arith_isOk _ y hs] at hx; cases hx
    · simp [Harden.tests, hs]
  | _ => cases h

/-- The tests of an instruction run without touching memory, write
temporaries from `c` on only, and leave in `c` whether the instruction's
operator is defined: 1 where the instruction is evaluated, 0 where it
traps. -/
theorem tests_run (c : Temp) (env : Env) {tmp tmp' : Temps} {i : Flat.Instr} {b : Bool} (m : Mem)
    (hag : Agree c tmp tmp') (hts : ∀ t ∈ Select.instrTemps i, t < c)
    (hne : Harden.tests ctx.dm c i ≠ [])
    (hb : (b = true ∧ ∃ v m', i.eval ctx env tmp m = .ok (v, m')) ∨
      (b = false ∧ i.traps ctx.dm tmp = true)) :
    ∃ tmp'', runTests ctx env (Harden.tests ctx.dm c i) tmp' m = .ok (tmp'', m) ∧
      Agree c tmp tmp'' ∧ tmp'' c = intVal b := by
  have hc1 : c + 1 ≠ c := Nat.succ_ne_self c
  cases i with
  | unop d op k a =>
    cases op with
    | bnot => exact absurd rfl hne
    | neg =>
      cases hs : ctx.dm.isSigned k
      · simp [Harden.tests, hs] at hne
      · obtain ⟨x, hx, hok⟩ := neg_operand hb
        have ha : a < c := hts a (by simp [Select.instrTemps])
        have hne1 : a ≠ c + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt ha)
        simp only [Harden.tests, hs, ↓reduceIte, runTests]
        refine ⟨_, bind_ok_of (const_zero env _ _ _ m) (bind_ok_of
          (arithOk_eval env (k := k) (ky := k) (x := 0) (y := x) m (by simp [Temps.set, Flat.Instr.dest])
            (by simp [Temps.set, Flat.Instr.dest, hne1, hag a ha, hx]) (fun _ => rfl)) rfl),
          (hag.set_above (Nat.le_succ c) _).set_above (Nat.le_refl c) _, ?_⟩
        simp only [Temps.set, Flat.Instr.dest, ↓reduceIte]
        rw [← hok]
        simp only [DataModel.arith, DataModel.neg, Int.zero_sub]
  | binop d op k a b' =>
    cases hs : Harden.canTrap ctx.dm op k
    · simp [Harden.tests, hs] at hne
    · obtain ⟨x, ky, y, hx, hy, hk, hok⟩ := binop_operands hb
      have ha : a < c := hts a (by simp [Select.instrTemps])
      have hb' : b' < c := hts b' (by simp [Select.instrTemps])
      simp only [Harden.tests, hs, ↓reduceIte, runTests]
      refine ⟨_, bind_ok_of (arithOk_eval env m (by rw [hag a ha]; exact hx)
        (by rw [hag b' hb']; exact hy) hk) rfl, hag.set_above (Nat.le_refl c) _, ?_⟩
      simp only [Temps.set, Flat.Instr.dest, ↓reduceIte, hok]
  | assignOp d lk op ck post a old b' =>
    cases hs : Harden.canTrap ctx.dm op ck
    · simp [Harden.tests, hs] at hne
    · obtain ⟨o, ky, y, ho, hy, hk, hok⟩ := assignOp_operands hb
      have hold : old < c := hts old (by simp [Select.instrTemps])
      have hb' : b' < c := hts b' (by simp [Select.instrTemps])
      have hne1 : b' ≠ c + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hb')
      simp only [Harden.tests, hs, ↓reduceIte, runTests]
      refine ⟨_, bind_ok_of (cast_int env _ _ ck m (by rw [hag old hold]; exact ho)) (bind_ok_of
        (arithOk_eval env (k := ck) (ky := ky) (x := ctx.dm.convert ck o) (y := y) m
          (by simp [Temps.set, Flat.Instr.dest])
          (by simp [Temps.set, Flat.Instr.dest, hne1, hag b' hb', hy]) hk) rfl),
        (hag.set_above (Nat.le_succ c) _).set_above (Nat.le_refl c) _, ?_⟩
      simp only [Temps.set, Flat.Instr.dest, ↓reduceIte, hok]
  | _ => exact absurd rfl hne

end Tests

/-! ## Running a check -/

section Machine

theorem runTests_map (g : Cfg.Graph → Cfg.Graph) (ctx : Ctx Cfg.Graph) (env : Env) :
    ∀ (ts : List Flat.Instr) (tmp : Temps),
      runTests (mapCtx g ctx) env ts tmp = runTests ctx env ts tmp
  | [], _ => rfl
  | t :: ts, tmp => by
    simp only [runTests, eval_map]
    congr 1; funext v
    exact runTests_map g ctx env ts _

theorem run_step {c : Ctx Cfg.Graph} {s s' : Cfg.State} {m m' : Mem}
    (hs : Cfg.step c s m = .ok (s', m')) (hf : (Cfg.lts c).final (s, m) = none) (n : Nat) :
    (Cfg.lts c).run (n + 1) (s, m) = (Cfg.lts c).run n (s', m') :=
  (Cfg.lts c).run_succ (s := (s, m)) (s' := (s', m')) hf hs n

theorem run1 {c : Ctx Cfg.Graph} {s s' : Cfg.State} {m m' : Mem}
    (hf : (Cfg.lts c).final (s, m) = none) (hs : Cfg.step c s m = .ok (s', m')) :
    (Cfg.lts c).run (0 + 1) (s, m) = .ok (s', m') := by
  rw [run_step hs hf 0]; rfl

/-- The nodes `Harden.guard` lays out run the remaining tests and branch on
the result: to the instruction if it is 1, to the trap nodes after it if
it is 0. -/
theorem guard_run {c : Ctx Cfg.Graph} {sc : Temp} {i : Flat.Instr} {s : Nat}
    {stk : Cfg.Stack} {b : Bool} :
    ∀ (ts : List Flat.Instr) (a : Cfg.Activation) (next : Nat) (tmp1 : Temps) (m m1 : Mem),
      (∀ t ∈ ts, ∀ d fty f args, t ≠ .call d fty f args) →
      (∀ j (h : j < (Harden.guard sc i s ts next).length),
        a.fd.body.code[next + j]? = some ((Harden.guard sc i s ts next)[j])) →
      a.pc = next →
      runTests c a.env ts a.tmp m = .ok (tmp1, m1) → tmp1 sc = intVal b →
      (∃ n, (Cfg.lts c).run (n + 1) (.run a stk, m) =
        .ok (.run { a with pc := if b then next + ts.length + 1 else next + ts.length + 1 + 1,
                           tmp := tmp1 } stk, m1)) ∧
      a.fd.body.code[next + ts.length + 1]? = some (.op i s) ∧
      a.fd.body.code[next + ts.length + 1 + 1]? =
        some (.op (.const sc .int trapStatus) (next + ts.length + 1 + 2)) ∧
      a.fd.body.code[next + ts.length + 1 + 2]? = some (.exit sc)
  | [], a, next, tmp1, m, m1, _, ht, hpc, hr, hb => by
    obtain ⟨rfl, rfl⟩ := pure_ok hr
    have h0 := ht 0 (by simp [Harden.guard])
    have h1 := ht 1 (by simp [Harden.guard])
    have h2 := ht 2 (by simp [Harden.guard])
    have h3 := ht 3 (by simp [Harden.guard])
    simp only [Harden.guard, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ]
      at h0 h1 h2 h3
    refine ⟨⟨0, run1 rfl ?_⟩, h1, h2, h3⟩
    simp only [Cfg.step, hpc, h0, hb]
    exact bind_ok_of (truth_intVal b _) rfl
  | t :: ts, a, next, tmp1, m, m1, hnc, ht, hpc, hr, hb => by
    simp only [runTests] at hr
    obtain ⟨v, m2, hv, hr⟩ := bind_ok hr
    have h0 := ht 0 (by simp [Harden.guard])
    simp only [Harden.guard, Nat.add_zero, List.getElem_cons_zero] at h0
    let a1 : Cfg.Activation := { a with pc := next + 1, tmp := a.tmp.set t.dest v }
    have ht1 : ∀ j (h : j < (Harden.guard sc i s ts (next + 1)).length),
        a1.fd.body.code[next + 1 + j]? = some ((Harden.guard sc i s ts (next + 1))[j]) := by
      intro j h
      have := ht (j + 1) (by simp only [Harden.guard, List.length_cons]; omega)
      rw [show next + (j + 1) = next + 1 + j by omega] at this
      simpa [Harden.guard] using this
    obtain ⟨⟨n, hn⟩, hc1, hc2, hc3⟩ := guard_run (stk := stk) ts a1 (next + 1) tmp1 m2 m1
      (fun t' h => hnc t' (List.mem_cons_of_mem _ h)) ht1 rfl hr hb
    have e : next + 1 + ts.length + 1 = next + (t :: ts).length + 1 := by
      simp only [List.length_cons]; omega
    rw [e] at hn hc1 hc2 hc3
    refine ⟨⟨n + 1, ?_⟩, hc1, hc2, hc3⟩
    rw [run_step (s' := .run a1 stk) (m' := m2) ?_ rfl]
    · exact hn
    · rw [cfg_step_op (by rw [hpc]; exact h0) (hnc t List.mem_cons_self)]
      exact bind_ok_of hv rfl

end Machine

/-! ## The simulation relation -/

section Relation

variable (ctx : Ctx Cfg.Graph)

/-- The context of the program with checks. -/
abbrev hctx : Ctx Cfg.Graph := mapCtx (Harden.trBody ctx.dm) ctx

/-- The activation of the program with checks for an activation of the
source, with temporaries `tmp'`. -/
def hAct (a : Cfg.Activation) (tmp' : Temps) : Cfg.Activation :=
  { a with fd := mapFun (Harden.trBody ctx.dm) a.fd, tmp := tmp' }

inductive RS : Cfg.Stack → Cfg.Stack → Prop
  | nil : RS [] []
  | cons {f : Cfg.Frame} {tmp' : Temps} {stk stk' : Cfg.Stack} :
      Agree (Select.scratch f.act.fd.body) f.act.tmp tmp' → RS stk stk' →
      RS (f :: stk) (⟨f.d, hAct ctx f.act tmp'⟩ :: stk')

inductive MS : Cfg.State → Cfg.State → Prop
  | run {a : Cfg.Activation} {tmp' : Temps} {stk stk' : Cfg.Stack} :
      Agree (Select.scratch a.fd.body) a.tmp tmp' → RS ctx stk stk' →
      MS (.run a stk) (.run (hAct ctx a tmp') stk')
  | call {fty : CType} {fv : Value} {vs : List Value} {stk stk' : Cfg.Stack} :
      RS ctx stk stk' → MS (.call fty fv vs stk) (.call fty fv vs stk')
  | ret {v : Value} {stk stk' : Cfg.Stack} :
      RS ctx stk stk' → MS (.ret v stk) (.ret v stk')

/-- The simulation relation: matching states and the same memory. -/
def R (s t : Cfg.State × Mem) : Prop := MS ctx s.1 t.1 ∧ t.2 = s.2

end Relation

/-! ## Steps -/

section Steps

variable {ctx : Ctx Cfg.Graph}

theorem tests_noCall (dm : DataModel) (c : Temp) (i : Flat.Instr) :
    ∀ t ∈ Harden.tests dm c i, ∀ d fty f args, t ≠ .call d fty f args := by
  intro t ht d fty f args e
  subst e
  cases i with
  | unop d' op k a => cases op <;> simp only [Harden.tests] at ht <;> (try split at ht) <;> simp at ht
  | binop => simp only [Harden.tests] at ht; split at ht <;> simp at ht
  | assignOp => simp only [Harden.tests] at ht; split at ht <;> simp at ht
  | _ => simp [Harden.tests] at ht

/-- A check runs to its instruction where the instruction is evaluated,
and to the trap nodes after it where it traps. -/
theorem check_run {a : Cfg.Activation} {tmp' : Temps} {stk' : Cfg.Stack} {ins : Flat.Instr}
    {s : Nat} {b : Bool} {m : Mem}
    (hag : Agree (Select.scratch a.fd.body) a.tmp tmp')
    (hi : a.fd.body.code[a.pc]? = some (.op ins s))
    (hne : Harden.tests ctx.dm (Select.scratch a.fd.body) ins ≠ [])
    (hb : (b = true ∧ ∃ v m', ins.eval ctx a.env a.tmp m = .ok (v, m')) ∨
      (b = false ∧ ins.traps ctx.dm a.tmp = true)) :
    ∃ n q tmp'', (Cfg.lts (hctx ctx)).run (n + 1) (.run (hAct ctx a tmp') stk', m) =
        .ok (.run { hAct ctx a tmp'' with pc := if b then q else q + 1 } stk', m) ∧
      Agree (Select.scratch a.fd.body) a.tmp tmp'' ∧
      tmp'' (Select.scratch a.fd.body) = intVal b ∧
      (Harden.trBody ctx.dm a.fd.body).code[q]? = some (.op ins s) ∧
      (Harden.trBody ctx.dm a.fd.body).code[q + 1]? =
        some (.op (.const (Select.scratch a.fd.body) .int trapStatus) (q + 2)) ∧
      (Harden.trBody ctx.dm a.fd.body).code[q + 2]? =
        some (.exit (Select.scratch a.fd.body)) := by
  obtain ⟨next, hh, ht⟩ := trBody_node ctx.dm a.fd.body hi
  obtain ⟨tmp'', hr, hag', hc⟩ := tests_run _ a.env m hag (lt_scratch hi) hne hb
  have hnc := tests_noCall ctx.dm (Select.scratch a.fd.body) ins
  cases htst : Harden.tests ctx.dm (Select.scratch a.fd.body) ins with
  | nil => exact absurd htst hne
  | cons t ts =>
    rw [htst] at hr hnc
    simp only [Harden.hardenNode, htst] at hh ht
    simp only [runTests] at hr
    obtain ⟨v1, m2, hv1, hr⟩ := bind_ok hr
    let a1 : Cfg.Activation := { hAct ctx a tmp' with pc := next, tmp := tmp'.set t.dest v1 }
    obtain ⟨⟨n, hn⟩, hc1, hc2, hc3⟩ :=
      guard_run (c := hctx ctx) (stk := stk') ts a1 next tmp'' m2 m
        (fun t' h => hnc t' (List.mem_cons_of_mem _ h)) ht rfl
        (by rw [runTests_map]; exact hr) hc
    refine ⟨n + 1, next + ts.length + 1, tmp'', ?_, hag', hc, hc1, hc2, hc3⟩
    rw [run_step (s' := .run a1 stk') (m' := m2) ?_ rfl]
    · exact hn
    · rw [cfg_step_op (ctx := hctx ctx) (a := hAct ctx a tmp') hh (hnc t List.mem_cons_self)]
      refine bind_ok_of ?_ rfl
      rw [eval_map]; exact hv1

theorem step_run {a : Cfg.Activation} {tmp' : Temps} {stk stk' : Cfg.Stack}
    (hag : Agree (Select.scratch a.fd.body) a.tmp tmp') (hst : RS ctx stk stk')
    {m m' : Mem} {s' : Cfg.State} (hs : Cfg.step ctx (.run a stk) m = .ok (s', m')) :
    ∃ n t', (Cfg.lts (hctx ctx)).run (n + 1) (.run (hAct ctx a tmp') stk', m) = .ok (t', m') ∧
      MS ctx s' t' := by
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Cfg.step, hi] at hs; exact (stuck_ok hs).elim
  | some i =>
  obtain ⟨next, hh, -⟩ := trBody_node ctx.dm a.fd.body hi
  have hh' : (hAct ctx a tmp').fd.body.code[(hAct ctx a tmp').pc]? =
      some (Harden.hardenNode ctx.dm (Select.scratch a.fd.body) next i).1 := hh
  have hlt := lt_scratch hi
  cases i with
  | jump k s =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨cr, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, run1 rfl ?_,
      .run (a := { a with pc := s, env := cr.1, scopes := cr.2 }) hag hst⟩
    simp only [Harden.hardenNode] at hh'
    simp only [Cfg.step, hh']
    exact bind_ok_of h1 rfl
  | cond t s1 s2 =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨b, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, run1 rfl ?_, .run (a := { a with pc := if b then s1 else s2 }) hag hst⟩
    simp only [Harden.hardenNode] at hh'
    simp only [Cfg.step, hh']
    rw [show (hAct ctx a tmp').tmp t = a.tmp t from hag t (hlt t (by simp [Select.temps]))]
    exact bind_ok_of h1 rfl
  | jumpTable t cases dflt =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨x, m1, h1, h⟩ := bind_ok hs
    obtain ⟨u, m2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, run1 rfl ?_,
      .run (a := { a with pc := (cases.lookup x).getD dflt }) hag hst⟩
    simp only [Harden.hardenNode] at hh'
    simp only [Cfg.step, hh']
    rw [show (hAct ctx a tmp').tmp t = a.tmp t from hag t (hlt t (by simp [Select.temps]))]
    exact bind_ok_of h1 (bind_ok_of h2 rfl)
  | enter decls s =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨er, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, run1 rfl ?_, .run
      (a := { a with pc := s, env := er.1, scopes := (er.2, a.env) :: a.scopes }) hag hst⟩
    simp only [Harden.hardenNode] at hh'
    simp only [Cfg.step, hh']
    exact bind_ok_of h1 rfl
  | uninit x ty s =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨u, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, run1 rfl ?_, .run (a := { a with pc := s }) hag hst⟩
    simp only [Harden.hardenNode] at hh'
    simp only [Cfg.step, hh']
    exact bind_ok_of h1 rfl
  | ret t =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨cr, m1, h1, h⟩ := bind_ok hs
    obtain ⟨v, m2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, run1 rfl ?_, .ret hst⟩
    simp only [Harden.hardenNode] at hh'
    simp only [Cfg.step, hh']
    have e : t.map (hAct ctx a tmp').tmp = t.map a.tmp := by
      cases t with
      | none => rfl
      | some u =>
        show some (tmp' u) = some (a.tmp u)
        rw [hag u (hlt u (by simp [Select.temps]))]
    rw [e]
    exact bind_ok_of h1 (bind_ok_of h2 rfl)
  | exit t =>
    simp only [Cfg.step, hi] at hs
    have e : (hAct ctx a tmp').tmp t = a.tmp t := hag t (hlt t (by simp [Select.temps]))
    simp only [Harden.hardenNode] at hh'
    cases hw : a.tmp t with
    | int k x =>
      cases k with
      | int =>
        rw [hw] at hs
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        refine ⟨0, _, run1 rfl ?_, .ret .nil⟩
        simp only [Cfg.step, hh']
        rw [e, hw]
        rfl
      | _ => rw [hw] at hs; exact (stuck_ok hs).elim
    | _ => rw [hw] at hs; exact (stuck_ok hs).elim
  | unreachable =>
    simp only [Cfg.step, hi] at hs
    exact (stuck_ok hs).elim
  | op ins s =>
    by_cases hcall : ∃ d fty f args, ins = .call d fty f args
    · obtain ⟨d, fty, f, args, rfl⟩ := hcall
      simp only [Cfg.step, hi] at hs
      obtain ⟨fv, m1, hf, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      refine ⟨0, _, run1 rfl ?_, .call (.cons (f := ⟨d, { a with pc := s }⟩) hag hst)⟩
      simp only [Harden.hardenNode, Harden.tests] at hh'
      simp only [Cfg.step, hh']
      have ef : f.eval (hctx ctx) (hAct ctx a tmp').tmp m = .ok (fv, m') := by
        cases f with
        | tmp t =>
          have : (hAct ctx a tmp').tmp t = a.tmp t :=
            hag t (hlt t (by simp [Select.temps, Select.instrTemps, Flat.Callee.temps]))
          simp only [Flat.Callee.eval, this]
          exact hf
        | fn g => exact hf
      have ea : args.map (hAct ctx a tmp').tmp = args.map a.tmp :=
        List.map_congr_left fun u hu =>
          hag u (hlt u (by simp [Select.temps, Select.instrTemps, hu]))
      rw [ea]
      exact bind_ok_of ef rfl
    · have hnc : ∀ d fty f args, ins ≠ .call d fty f args :=
        fun d fty f args e => hcall ⟨d, fty, f, args, e⟩
      rw [cfg_step_op hi hnc] at hs
      obtain ⟨v, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      cases htst : Harden.tests ctx.dm (Select.scratch a.fd.body) ins with
      | nil =>
        simp only [Harden.hardenNode, htst] at hh'
        refine ⟨0, _, run1 rfl ?_, .run (a := { a with pc := s, tmp := a.tmp.set ins.dest v })
          (hag.set _ _) hst⟩
        rw [cfg_step_op hh' hnc]
        refine bind_ok_of ?_ rfl
        rw [eval_map]
        exact (congrFun (eval_congr a.env ins (fun t ht => hag t (hlt t ht))) m).trans h1
      | cons t ts =>
        obtain ⟨n, q, tmp'', hn, hag', -, hq, -, -⟩ := check_run (stk' := stk') (b := true) hag hi
          (by rw [htst]; exact List.cons_ne_nil _ _) (.inl ⟨rfl, v, _, h1⟩)
        refine ⟨n + 1, _, ?_, .run (a := { a with pc := s, tmp := a.tmp.set ins.dest v })
          (hag'.set _ _) hst⟩
        rw [(Cfg.lts (hctx ctx)).run_add_ok hn]
        refine run1 rfl ?_
        rw [cfg_step_op (ctx := hctx ctx) (ins := ins) (s := s) hq hnc]
        refine bind_ok_of ?_ rfl
        rw [eval_map]
        exact (congrFun (eval_congr _ ins (fun t ht => hag' t (hlt t ht))) _).trans h1

theorem step_call {fty : CType} {fv : Value} {vs : List Value} {stk stk' : Cfg.Stack}
    (hst : RS ctx stk stk') {m m' : Mem} {s' : Cfg.State}
    (hs : Cfg.step ctx (.call fty fv vs stk) m = .ok (s', m')) :
    ∃ n t', (Cfg.lts (hctx ctx)).run (n + 1) (.call fty fv vs stk', m) = .ok (t', m') ∧
      MS ctx s' t' := by
  simp only [Cfg.step] at hs
  obtain ⟨er, m1, h1, h⟩ := bind_ok hs
  obtain ⟨rfl, rfl⟩ := pure_ok h
  let a0 : Cfg.Activation :=
    { fd := er.1, params := er.2.2, pc := er.1.body.entry, env := er.2.1, scopes := [],
      tmp := Temps.init }
  refine ⟨0, _, run1 rfl ?_, .run (a := a0) (tmp' := Temps.init) (fun _ _ => rfl) hst⟩
  simp only [Cfg.step]
  exact bind_ok_of (Kit.enterFun_map _ ctx h1) rfl

theorem step_ret {v : Value} {stk stk' : Cfg.Stack} (hst : RS ctx stk stk') {m m' : Mem}
    {s' : Cfg.State} (hs : Cfg.step ctx (.ret v stk) m = .ok (s', m')) :
    ∃ n t', (Cfg.lts (hctx ctx)).run (n + 1) (.ret v stk', m) = .ok (t', m') ∧ MS ctx s' t' := by
  cases hst with
  | nil => exact (stuck_ok hs).elim
  | @cons f tmp' stk stk' hag hst =>
    simp only [Cfg.step] at hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact ⟨0, _, run1 rfl rfl,
      .run (a := { f.act with tmp := f.act.tmp.set f.d v }) (hag.set _ _) hst⟩

/-- Where the source traps, the checks end the program with `trapStatus`. -/
theorem step_trap (hdm : ctx.dm.inRange .int trapStatus) {a : Cfg.Activation} {tmp' : Temps}
    {stk stk' : Cfg.Stack} (hag : Agree (Select.scratch a.fd.body) a.tmp tmp') {m : Mem}
    {f : Fault} {t : Cfg.State × Mem} (htr : Cfg.trap ctx (.run a stk, m) f = some t) :
    ∃ n t', (Cfg.lts (hctx ctx)).run (n + 1) (.run (hAct ctx a tmp') stk', m) = .ok (t', t.2) ∧
      MS ctx t.1 t' := by
  simp only [Cfg.trap] at htr
  split at htr
  · next i s hi =>
    split at htr
    · next htraps =>
      cases htr
      obtain ⟨n, q, tmp'', hn, -, hc, -, hT0, hT1⟩ :=
        check_run (stk' := stk') (b := false) hag hi (traps_tests _ htraps) (.inr ⟨rfl, htraps⟩)
      let c := Select.scratch a.fd.body
      let a2 : Cfg.Activation := { hAct ctx a tmp'' with pc := q + 1 }
      let a3 : Cfg.Activation :=
        { a2 with pc := q + 2, tmp := tmp''.set c (.int .int trapStatus) }
      refine ⟨n + 2, .ret (.int .int trapStatus) [], ?_, .ret .nil⟩
      rw [show n + 2 + 1 = n + 1 + 2 by omega, (Cfg.lts (hctx ctx)).run_add_ok hn]
      show (Cfg.lts (hctx ctx)).run (1 + 1) (.run a2 stk', m) = _
      rw [run_step (c := hctx ctx) (s := .run a2 stk') (s' := .run a3 stk') (m' := m) ?_ rfl,
        run_step (c := hctx ctx) (s := .run a3 stk') (s' := .ret (.int .int trapStatus) [])
          (m' := m) ?_ rfl]
      · rfl
      · have h3 : a3.fd.body.code[a3.pc]? = some (.exit c) := hT1
        simp only [Cfg.step, h3]
        rw [show a3.tmp c = .int .int trapStatus by simp [a3, Temps.set]]
        rfl
      · rw [cfg_step_op (ctx := hctx ctx) (a := a2) hT0 (fun _ _ _ _ => nofun)]
        refine bind_ok_of (a := Value.int .int trapStatus) ?_ rfl
        have hdm' : (hctx ctx).dm.inRange .int trapStatus := hdm
        simp only [Flat.Instr.eval, constVal, hdm', decide_true, ↓reduceIte]
        rfl
    · cases htr
  · cases htr

end Steps

/-! ## The simulation -/

section Sim

variable {ctx : Ctx Cfg.Graph}

/-- The forward simulation of the checked graph machine by the plain graph
machine of the program with checks. -/
def sim (hdm : ctx.dm.inRange .int trapStatus) :
    FwdSim (Cfg.checked ctx) (Cfg.lts (hctx ctx)) where
  R := R ctx
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst he
    cases hm with
    | run => rfl
    | call => rfl
    | ret hst => cases hst <;> rfl
  events := fun {a b} h => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨-, he⟩ := h
    dsimp only at he
    subst he
    rfl
  step := fun {a b a'} h _ hs => .inl (by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m0⟩ := b
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst m0
    cases hst : (Cfg.lts ctx).step (s, m) with
    | ok p =>
      obtain ⟨s', m'⟩ := p
      have e := (LTS.withTraps_step_ok (L := Cfg.lts ctx) (trap := Cfg.trap ctx) hst).symm.trans hs
      cases e
      have hst' : Cfg.step ctx s m = .ok (s', m') := hst
      cases hm with
      | run hag hstk =>
        obtain ⟨n, t', hn, hm'⟩ := step_run hag hstk hst'
        exact ⟨n, (t', m'), hn, hm', rfl⟩
      | call hstk =>
        obtain ⟨n, t', hn, hm'⟩ := step_call hstk hst'
        exact ⟨n, (t', m'), hn, hm', rfl⟩
      | ret hstk =>
        obtain ⟨n, t', hn, hm'⟩ := step_ret hstk hst'
        exact ⟨n, (t', m'), hn, hm', rfl⟩
    | error f =>
      cases htr : Cfg.trap ctx (s, m) f with
      | none =>
        have e : (Cfg.checked ctx).step (s, m) = .error f := by
          simp only [Cfg.checked, LTS.withTraps, hst, htr]
        rw [e] at hs; cases hs
      | some t =>
        have e := (LTS.withTraps_step_trap (L := Cfg.lts ctx) hst htr).symm.trans hs
        cases e
        cases hm with
        | run hag hstk =>
          obtain ⟨n, t', hn, hm'⟩ := step_trap (stk' := _) hdm hag htr
          exact ⟨n, (t', _), hn, hm', rfl⟩
        | call => cases htr
        | ret => cases htr)

/-- **The run-time checks implement the checked semantics**: from the call
of `main`, if the checked semantics of the source does not fail, the
program with checks does not fail in the plain semantics and has the same
behaviour. -/
theorem harden_sim_correct (hdm : ctx.dm.inRange .int trapStatus) {m : Mem} {p : Pointer}
    (hsafe : (Cfg.checked ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    (Cfg.lts (hctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Cfg.checked ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Cfg.lts (hctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Cfg.checked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Cfg.lts (hctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Cfg.checked ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Cfg.lts (hctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) :=
  (sim hdm).preserves (Cfg.lts_eventsGrow _) ⟨.call .nil, rfl⟩ hsafe

end Sim

end safecc.Compiler.HardenProof
