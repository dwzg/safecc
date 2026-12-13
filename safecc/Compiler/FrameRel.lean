-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameCode
import safecc.Compiler.AggRun

/-!
# Pass 9, frames: the relation

The source runs strictly (`Stk.strictLts`): no register holds a struct
value. The target's memory is the source's below the frames' base `FB` and
the frames from there (`mixB FB`, as for the buffers of pass 8).

* **Registers.** A register other than `gp`, `tp`, `t5` and `t6` holds in
  the target what it holds in the source when that is a word, and any
  value otherwise (`LX`): a slot with no value is loaded as whatever its
  bytes say. `gp` holds `top` on both sides; no register of either side
  holds a struct value.
* **Words.** Every word in a source register or slot is below `2 ^ XLEN`
  (`Bnd`), so it fits the `XLEN / 8` bytes of its slot.
* **Frames.** The activations' frames lie from `FB` up, the current one's
  last, which ends at `tp`; together they take the bytes the memory counts
  (`Mem.frames`). Slot `l` of an activation whose frame starts at `b`
  takes the `room` bytes from `b + (l - 32) * room` (`FS`, `SV`).
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg)

section Defs

variable (ctx : Ctx Stk.Graph) (r : Nat)

/-- A function's frame size in a program whose slots take `r` bytes. -/
def size (f : Stk.FunDef) : Nat := frameSize (Stk.wordBytes ctx) r f.body

/-- The translated function. -/
def trFun (f : Stk.FunDef) : Stk.FunDef :=
  { f with body := trBody (layOf (Stk.wordBytes ctx) r f) f.body }

/-- The context of the translated program. -/
def fctx : Ctx Stk.Graph := { ctx with funcs := ctx.funcs.map fun e => (e.1, trFun ctx r e.2) }

/-- The target activation of a source activation at node `n`. -/
def tact (a : Stk.Activation) : Stk.Activation :=
  ⟨trFun ctx r a.fd, node a.pc, Raw.Regs.init⟩

variable (BE : Nat)

/-- A function the proof covers: the translation supports it, its struct
values fit a slot, its buffers end by `BE`, and the platform charges its
calls its frame size. -/
structure Good (f : Stk.FunDef) : Prop where
  ok : funOk f.body = true
  copy : slotCopy f.body ≤ r
  buf : bufEndF f.body ≤ BE
  frame : ctx.platform.frame f.name = size ctx r f

/-- A word that fits `XLEN` bits, or no word. -/
def Bnd (v : Raw.Val) : Prop := ∀ n, v = .int n → n < 2 ^ Raw.xlen ctx

/-- The source's `v` and the target's `v'` agree where `v` is a word. -/
def LX (v v' : Raw.Val) : Prop := v.isWord = true → v' = v

/-- A slot's value and the bytes of its room. -/
def SV : Raw.Val → List UInt8 → Prop
  | .int n, bs => bs.take (Stk.wordBytes ctx) = safecc.C.Mem.leBytes (Stk.wordBytes ctx) n
  | .agg cs, bs => cs.length ≤ bs.length ∧ bs.take cs.length = cs
  | .undef, _ => True

/-- The slots of activation `a`, whose frame starts at `b` in `MT`, and
their words. -/
structure FS (MT : Raw.Mem) (b : Nat) (a : Stk.Activation) : Prop where
  slots : ∀ l, 32 ≤ l → l < 32 + nslots a.fd.body →
    SV ctx (a.slots (l - 32)) (MT.read (b + (l - 32) * r) r)
  bnd : ∀ i, Bnd ctx (a.slots i)

variable (FB top : Nat)

/-- The registers. -/
structure RG (R RT : Raw.Regs) : Prop where
  regs : ∀ l < 32, reserved l = false → LX (R l) (RT l)
  bnd : ∀ l, Bnd ctx (R l)
  src : ∀ l < 32, isAgg (R l) = false
  gp : R Stk.gp = .int top
  gpT : RT Stk.gp = .int top
  tgt : ∀ l, isAgg (RT l) = false

/-- The suspended activations, whose frames end at `b`. -/
inductive SK (MT : Raw.Mem) : Nat → List Stk.Activation → List Stk.Activation → Prop
  | nil : SK MT FB [] []
  | cons {a : Stk.Activation} {b : Nat} {stk STK : List Stk.Activation} :
      Good ctx r BE a.fd → FS ctx r MT b a → SK MT b stk STK →
      SK MT (b + size ctx r a.fd) (a :: stk) (tact ctx r a :: STK)

/-- The states, with the source memory `M` and the target memory `MT`. -/
inductive SS (M MT : Raw.Mem) : Stk.State → Stk.State → Prop
  | run {a : Stk.Activation} {R RT : Raw.Regs} {stk STK : List Stk.Activation} {b : Nat} :
      Good ctx r BE a.fd → RG ctx top R RT → RT Stk.tp = .int (b + size ctx r a.fd) →
      FB + M.frames = b + size ctx r a.fd → FS ctx r MT b a → SK ctx r BE FB MT b stk STK →
      SS M MT (.run a R stk) (.run (tact ctx r a) RT STK)
  | call {fty : CType} {fv fv' : Raw.Val} {R RT : Raw.Regs} {stk STK : List Stk.Activation} :
      RG ctx top R RT → RT Stk.tp = .int (FB + M.frames) → LX fv fv' →
      SK ctx r BE FB MT (FB + M.frames) stk STK →
      SS M MT (.call fty fv R stk) (.call fty fv' RT STK)
  | ret {R RT : Raw.Regs} {stk STK : List Stk.Activation} :
      RG ctx top R RT → RT Stk.tp = .int (FB + M.frames) →
      SK ctx r BE FB MT (FB + M.frames) stk STK →
      SS M MT (.ret R stk) (.ret RT STK)
  /-- The program has ended from inside a call (`Instr.exit`): the frames
  of the calls in progress stay as they are. -/
  | halt {R RT : Raw.Regs} : RG ctx top R RT → SS M MT (.ret R []) (.ret RT [])

/-- The states with their memories. -/
def SR (s : Stk.State × Raw.Mem) (t : Stk.State × Raw.Mem) : Prop :=
  Fits FB s.2 ∧ (∃ F, t.2 = mixB FB s.2 F) ∧ s.2.frames ≤ ctx.platform.frameRoom ∧
    SS ctx r BE FB top s.2 t.2 s.1 t.1

end Defs

end safecc.Compiler.FrameProof
