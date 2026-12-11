-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameEval

/-!
# Pass 9, frames: steps of the target

One step of each instruction the translation emits, and runs of the strict
machine (`Stk.strictLts`) built from such steps: a step whose registers
hold no struct value is a step of the strict machine.
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Frame
open AggProof (mixB Fits isAgg)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable {c : Ctx Stk.Graph}

/-! ## Strict runs -/

theorem noAgg_of {R : Raw.Regs} (h : ∀ l, isAgg (R l) = false) : Stk.noAgg R = true := by
  unfold Stk.noAgg
  refine List.all_eq_true.2 fun l _ => ?_
  have := h l
  revert this
  cases R l <;> simp [isAgg]

theorem isAgg_set {R : Raw.Regs} (h : ∀ l, isAgg (R l) = false) {d : Nat} {v : Raw.Val}
    (hv : isAgg v = false) (l : Nat) : isAgg ((R.set d v) l) = false := by
  simp only [Raw.Regs.set]
  split
  · exact hv
  · exact h l

/-- A step from a running state that leaves no struct value in a register
starts a run of the strict machine. -/
theorem strict_cons {A : Stk.Activation} {RT : Raw.Regs} {STK : List Stk.Activation}
    {MT : Raw.Mem} {S' : Stk.State} {MT' : Raw.Mem} {n : Nat} {t' : Stk.State × Raw.Mem}
    (h : Stk.step c (.run A RT STK) MT = .ok (S', MT')) (hn : Stk.noAgg S'.regs = true)
    (hr : (Stk.strictLts c).run n (S', MT') = .ok t') :
    (Stk.strictLts c).run (n + 1) (.run A RT STK, MT) = .ok t' := by
  have hs : (Stk.strictLts c).step (Stk.State.run A RT STK, MT) = .ok (S', MT') := by
    simp only [Stk.strictLts, h, hn, ↓reduceIte]
  exact (LTS.run_succ (L := Stk.strictLts c) (s := (Stk.State.run A RT STK, MT)) rfl hs n).trans hr

/-! ## Single steps -/

/-- The address of a frame access. -/
theorem frameAddr_eq {R : Raw.Regs} {T a : Nat} (hT : R Stk.tp = .int T)
    (hTX : T < 2 ^ Raw.xlen c) {off : Int} (ha : (T : Int) + off = a) (haX : a < 2 ^ Raw.xlen c)
    (M : Raw.Mem) : Stk.frameAddr c R off M = .ok (a, M) := by
  unfold Stk.frameAddr
  rw [hT]
  simp only [Raw.Val.isWord, ↓reduceIte, Raw.Val.bits, Nat.mod_eq_of_lt hTX, ha]
  rw [SelSim.ofInt_ofNat haX]
  rfl

theorem view_tp (R S : Raw.Regs) : Raw.view R S Stk.tp = R Stk.tp := rfl

theorem step_ldf {A : Stk.Activation} {RT : Raw.Regs} {STK : List Stk.Activation} {MT : Raw.Mem}
    {d : Nat} {off : Int} {nx : Nat} (hc : A.fd.body.code[A.pc]? = some (.ldf d off nx))
    (hd : d < 32) {T a : Nat} (hT : RT Stk.tp = .int T) (hTX : T < 2 ^ Raw.xlen c)
    (ha : (T : Int) + off = a) (haX : a < 2 ^ Raw.xlen c) :
    Stk.step c (.run A RT STK) MT = .ok (.run { A with pc := nx }
      (RT.set d (.int (safecc.C.Mem.leValue (MT.read a (Stk.wordBytes c))))) STK, MT) := by
  simp only [Stk.step, hc]
  rw [rbind_of (frameAddr_eq (c := c) (R := Raw.view RT A.slots) hT hTX ha haX MT)]
  simp only [Raw.write, hd, ↓reduceIte]
  rfl

theorem step_stf {A : Stk.Activation} {RT : Raw.Regs} {STK : List Stk.Activation} {MT : Raw.Mem}
    {x : Nat} {off : Int} {nx : Nat} (hc : A.fd.body.code[A.pc]? = some (.stf off x nx))
    {T a : Nat} (hT : RT Stk.tp = .int T) (hTX : T < 2 ^ Raw.xlen c)
    (ha : (T : Int) + off = a) (haX : a < 2 ^ Raw.xlen c) :
    Stk.step c (.run A RT STK) MT = .ok (.run { A with pc := nx } RT STK,
      MT.write a (safecc.C.Mem.leBytes (Stk.wordBytes c)
        ((Raw.view RT A.slots x).bits (Raw.xlen c)))) := by
  simp only [Stk.step, hc]
  rw [rbind_of (frameAddr_eq (c := c) (R := Raw.view RT A.slots) hT hTX ha haX MT)]
  rfl

/-- An operation other than a call. -/
def NotCall : Op → Prop
  | .call .. => False
  | _ => True

theorem step_op {A : Stk.Activation} {RT : Raw.Regs} {STK : List Stk.Activation}
    {MT MT1 : Raw.Mem} {o : Op} {nx : Nat} (hc : A.fd.body.code[A.pc]? = some (.op o nx))
    (ho : NotCall o) {v : Option Raw.Val}
    (he : Raw.Op.eval c [] (Raw.view RT A.slots) o MT = .ok (v, MT1)) :
    Stk.step c (.run A RT STK) MT =
      .ok (.run { A with pc := nx, slots := (Raw.setDest RT A.slots o.dest v).2 }
        (Raw.setDest RT A.slots o.dest v).1 STK, MT1) := by
  have key : Stk.step c (.run A RT STK) MT = (do
      let v ← Raw.Op.eval c [] (Raw.view RT A.slots) o
      let w := Raw.setDest RT A.slots o.dest v
      pure (Stk.State.run { A with pc := nx, slots := w.2 } w.1 STK)) MT := by
    cases o with
    | call => exact absurd ho id
    | _ => simp only [Stk.step, hc]
  rw [key, rbind_of he]
  rfl

theorem step_jump {A : Stk.Activation} {RT RT' : Raw.Regs} {STK : List Stk.Activation}
    {MT MT1 : Raw.Mem} {n nx : Nat} (hc : A.fd.body.code[A.pc]? = some (.jump n nx))
    (hf : Stk.free c n RT MT = .ok (RT', MT1)) :
    Stk.step c (.run A RT STK) MT = .ok (.run { A with pc := nx } RT' STK, MT1) := by
  simp only [Stk.step, hc]
  rw [rbind_of hf]
  rfl

theorem step_alloc {A : Stk.Activation} {RT RT' : Raw.Regs} {STK : List Stk.Activation}
    {MT MT1 : Raw.Mem} {n nx : Nat} (hc : A.fd.body.code[A.pc]? = some (.alloc n nx))
    (hf : Stk.alloc n RT MT = .ok (RT', MT1)) :
    Stk.step c (.run A RT STK) MT = .ok (.run { A with pc := nx } RT' STK, MT1) := by
  simp only [Stk.step, hc]
  rw [rbind_of hf]
  rfl

/-- Moving `tp` by `k` bytes. -/
theorem step_tp {A : Stk.Activation} {RT : Raw.Regs} {STK : List Stk.Activation} {MT : Raw.Mem}
    {k : Int} {nx : Nat} (hc : A.fd.body.code[A.pc]? = some (.op (.alui .add Stk.tp Stk.tp k) nx))
    {T T' : Nat} (hT : RT Stk.tp = .int T) (hTX : T < 2 ^ Raw.xlen c)
    (hk : (T : Int) + k = T') (hX : T' < 2 ^ Raw.xlen c) :
    Stk.step c (.run A RT STK) MT =
      .ok (.run { A with pc := nx } (RT.set Stk.tp (.int T')) STK, MT) := by
  rw [step_op hc trivial (v := some (.int T')) (MT1 := MT)]
  · rfl
  simp only [Raw.Op.eval, view_tp, hT, Raw.Val.isWord, ↓reduceIte,
    Raw.Val.bits, Nat.mod_eq_of_lt hTX, Sel.AluOp.eval]
  have h1 := SelSim.ofInt_cast (Raw.xlen c) k
  have e : (((T + Sel.ofInt (Raw.xlen c) k) % 2 ^ Raw.xlen c : Nat) : Int) = (T' : Int) := by
    push_cast
    rw [h1, Int.add_emod_emod, hk]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hX)
  have e' : (T + Sel.ofInt (Raw.xlen c) k) % 2 ^ Raw.xlen c = T' := by exact_mod_cast e
  rw [e']
  rfl

end safecc.Compiler.FrameProof
