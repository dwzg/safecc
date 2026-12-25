-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitCode

/-!
# Pass 10, emit: the simulation relation

A state of the stack-pointer machine, with its memory `M`, and a state `s`
of the RISC-V model are related when:

* **registers** other than `x0`, `ra` and `t4` hold the bits of the
  source's (0 where it holds no word), the source's words are below
  `2 ^ XLEN`, and `gp` holds `top` (`RG`);
* **memory** below the return addresses, `FB + R`, is the source's
  (`MR`); the source's objects lie below `top` (`MI`), and the code above
  the return addresses (`Lay`);
* **events** are the source's device events;
* **control** (`SS`): a running activation's node is at its address in its
  function's code (`Placed`); its frame is open between the prologue and
  the release, with its return address in the region of return addresses
  (`RaAt`), and closed at the entry and at a `ret`, with its return
  address in `ra`. Each suspended activation's frame is open, and the
  address its callee returns to holds a jump to its node (`RetTo`, `SK`).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config)
open Emit (items nodeOff Linked reg owned)
open Stk (Graph Activation)

/-- What the machine checks of a load or store (`Rv.exec`): the addresses
`vacant` have no memory, and with `aligned` an address must be a multiple
of the width. -/
structure Checks where
  vacant : Nat → Bool
  aligned : Bool

section Defs

variable (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) (B FB top : Nat)

/-- The items of a function's nodes. -/
abbrev its (f : Stk.FunDef) : Array (List Emit.Item) :=
  items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f

/-- The address of node `n` of `f`, placed at `bf`. -/
def nodeAddr (f : Stk.FunDef) (bf n : Nat) : Nat :=
  bf + nodeOff (Emit.orderOf f.body) (its t ctx c f) n

/-- Function `f` is placed at `bf`: each node's items at its address. -/
def Placed (f : Stk.FunDef) (bf : Nat) : Prop :=
  bf % 4 = 0 ∧ c.halt < bf ∧ (∀ n, n ≤ (its t ctx c f).size → nodeAddr t ctx c f bf n < 2 ^ t.xlen) ∧
  ∀ n (hn : n < (its t ctx c f).size) j (hj : j < (its t ctx c f)[n].length),
    c.code (nodeAddr t ctx c f bf n + 4 * j) =
      some ((its t ctx c f)[n][j] (nodeAddr t ctx c f bf) (nodeAddr t ctx c f bf n + 4 * j)) ∧
    nodeAddr t ctx c f bf n + 4 * j + 4 < 2 ^ t.xlen

/-- The size of a function's frame, from its prologue. -/
def fsz (f : Stk.FunDef) : Nat := ((Emit.frameOf f.body).getD 0).toNat

/-- A function the check accepts. -/
def Good (f : Stk.FunDef) : Prop :=
  Emit.funOk t.xlen t.dataModel B (ctx.platform.frame f.name) f.body = true

/-- Whether a function's frame is closed at node `n`: the entry and the
`ret` nodes. -/
def closed (f : Stk.FunDef) (n : Nat) : Bool :=
  n == f.body.entry ||
    (match f.body.code[n]? with
      | some i => Emit.isRet i
      | none => false)

/-- The room for frames, which is also the distance to the return
addresses. -/
abbrev room : Nat := ctx.platform.frameRoom

/-- The bytes of a word. -/
abbrev wb : Nat := t.dataModel.sizeofPointer

/-- The return address `r` of the frame that ends at `e`. -/
def RaAt (s : State) (e r : Nat) : Prop :=
  s.read (e + room ctx - wb t) (wb t) = safecc.C.Mem.leBytes (wb t) r

/-- Whether `f` jumps with two instructions (`Emit.isFar`). -/
abbrev far (f : Stk.FunDef) : Bool :=
  Emit.isFar t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f

/-- The items of node `n` of `f`, which holds `i`. -/
abbrev trI (f : Stk.FunDef) (n : Nat) (i : Stk.Instr) : List Emit.Item :=
  Emit.trInstr t.xlen (Emit.envOf t ctx c) (wb t) f.ret (far t ctx c f) (Emit.fallsTo (Emit.orderOf f.body) n) i

/-- The items of a node `n` of `f` with straight-line instructions `l`
that continues at `s` (`Emit.seq`). -/
abbrev sq (f : Stk.FunDef) (n : Nat) (l : List Instr) (s : Nat) : List Emit.Item :=
  Emit.seq (far t ctx c f) (Emit.fallsTo (Emit.orderOf f.body) n) l s

/-- Address `r` holds a jump to `target` (`Emit.goto`): a `jal`, or
`auipc t4` and `jalr x0`, which are the instructions of a trampoline. -/
def JumpAt (r target : Nat) : Prop :=
  c.code r = some (.jal Emit.zero ((target : Int) - r)) ∨
    ((∀ e ∈ Emit.trampoline r target, c.code e.1 = some e.2) ∧ r + 8 < 2 ^ t.xlen)

/-- Address `r`, where a callee returns, holds a jump to `target`, or is
`target`. -/
def RetTo (r target : Nat) : Prop :=
  (JumpAt t c r target ∨ r = target) ∧ c.halt < r ∧ r % 4 = 0 ∧
    r < 2 ^ t.xlen ∧ target < 2 ^ t.xlen ∧ target % 4 = 0

/-- The suspended activations, whose frames end at `e`, the innermost of
which resumes at `r`, and the frames the platform charges for them, `q`. -/
inductive SK (s : State) : Nat → Nat → Nat → List Activation → Prop
  | nil : SK s FB c.halt 0 []
  | cons {a : Activation} {e r q : Nat} {stk : List Activation} {bf r' : Nat} :
      SK s e r q stk → Good t ctx B a.fd → Placed t ctx c a.fd bf →
      a.pc < a.fd.body.code.size → closed a.fd a.pc = false →
      RaAt t ctx s (e + fsz a.fd) r → RetTo t c r' (nodeAddr t ctx c a.fd bf a.pc) →
      SK s (e + fsz a.fd) r' (q + ctx.platform.frame a.fd.name) (a :: stk)

/-- The registers. The stack pointer stays above the first page and at or
above the platform's floor, where no object lies below (`Mem.fits`,
`Stk.alloc`). -/
structure RG (R : Raw.Regs) (s : State) : Prop where
  regs : ∀ l < 32, owned l = false → s.get (reg l) = (R l).bits t.xlen
  bnd : ∀ l n, R l = .int n → n < 2 ^ t.xlen
  gp : R Stk.gp = .int top
  sp : ∀ p, R Stk.sp = .int p → max 4096 ctx.platform.floor ≤ p

/-- The memory below the return addresses. -/
def MR (M : Raw.Mem) (s : State) : Prop :=
  ∀ y, y < FB + room ctx → s.mem y = M.bytes y

/-- Where the source's objects lie: its slots are those of start-up, and
those of objects (not of functions, §6.2.5p1) lie below `top`, and so does
its range of automatic objects; the frames in use fit the room. The
slots and the automatic objects lie above the first page and at or above
the platform's floor (`Mem.fits`, `Stk.alloc`), and so does `top`. -/
structure MI (S0 : List Slot) (M : Raw.Mem) : Prop where
  slots : M.slots = S0
  below : ∀ (i : Nat) (sl : Slot), S0[i]? = some sl → i ∉ M.funs → sl.base + sl.size ≤ top
  auto : M.autoHi ≤ top
  frames : M.frames ≤ room ctx
  low : ∀ sl ∈ S0, max 4096 ctx.platform.floor ≤ sl.base
  autoLow : max 4096 ctx.platform.floor ≤ M.autoLo
  floor : max 4096 ctx.platform.floor ≤ top
  fl : M.floor = ctx.platform.floor

/-- Address `p` holds a call of the code at `e` (`Emit.callTo`) that
returns to `r`, just past it: a `jal ra`, or `auipc ra` and `jalr ra`. -/
def CallsAt (p e r : Nat) : Prop :=
  (c.code p = some (.jal Emit.ra ((e : Int) - p)) ∧ r = p + 4) ∨
  (c.code p = some (.auipc Emit.ra (((e : Int) - p - Int.bmod ((e : Int) - p) 4096) / 4096)) ∧
    c.code (p + 4) = some (.jalr Emit.ra Emit.ra (Int.bmod ((e : Int) - p) 4096)) ∧ r = p + 8)

/-- Where the machine is at a call: at the start, at `main`'s trampoline
with the return address where the machine stops; otherwise at the caller's
`jalr` through the register that holds the callee's address, or at its
call of the callee's entry node (`CallsAt`), returning just past it. -/
def CallAt (fv : Raw.Val) (R : Raw.Regs) (stk : List Activation) (r : Nat) (s : State) : Prop :=
  (stk = [] ∧ r = c.halt ∧ s.pc = fv.bits t.xlen ∧ s.get Emit.ra = c.halt) ∨
  (∃ x, x < 32 ∧ owned x = false ∧ R x = fv ∧ c.code s.pc = some (.jalr Emit.ra (reg x) 0) ∧
    r = s.pc + 4 ∧ c.halt < s.pc) ∨
  (CallsAt c s.pc ((c.entries.lookup (fv.bits t.xlen)).getD 0) r ∧ c.halt < s.pc)

/-- The states. -/
inductive SS (M : Raw.Mem) (s : State) : Stk.State → Prop
  | run {a : Activation} {R : Raw.Regs} {stk : List Activation} {e r q bf : Nat} :
      SK t ctx c B FB s e r q stk → Good t ctx B a.fd → Placed t ctx c a.fd bf →
      a.pc < a.fd.body.code.size → M.frames = q + ctx.platform.frame a.fd.name →
      RG t ctx top R s → s.pc = nodeAddr t ctx c a.fd bf a.pc →
      (closed a.fd a.pc = true → R Stk.tp = .int e ∧ s.get Emit.ra = r) →
      (closed a.fd a.pc = false → R Stk.tp = .int (e + fsz a.fd) ∧ RaAt t ctx s (e + fsz a.fd) r) →
      SS M s (.run a R stk)
  | call {fty : safecc.C.CType} {fv : Raw.Val} {R : Raw.Regs} {stk : List Activation} {e r q : Nat} :
      SK t ctx c B FB s e r q stk → M.frames = q → RG t ctx top R s → R Stk.tp = .int e →
      CallAt t c fv R stk r s → SS M s (.call fty fv R stk)
  | ret {R : Raw.Regs} {stk : List Activation} {e r q : Nat} :
      SK t ctx c B FB s e r q stk → M.frames = q → RG t ctx top R s → R Stk.tp = .int e →
      s.pc = r → SS M s (.ret R stk)
  /-- The program has ended from inside a call (`Stk.Instr.exit`): the
  machine is where it halts, whatever the frames hold. -/
  | halt {R : Raw.Regs} : RG t ctx top R s → s.pc = c.halt → SS M s (.ret R [])

/-- How many steps the source may take while the machine stays: to a call
state, and from a node without code to the one that lies next, as often as
nodes are left in the code of the function; and at a return the caller goes
on at one of its nodes. -/
def measure (a : Stk.State × Raw.Mem) : Nat :=
  let left (x : Activation) : Nat :=
    (Emit.orderOf x.fd.body).ord.size - (Emit.orderOf x.fd.body).posOf x.pc
  match a.1 with
  | .call .. => 0
  | .run x _ _ => 1 + left x
  | .ret _ (x :: _) => 2 + left x
  | .ret _ [] => 0

/-- The relation of pass 10, with start-up's slots `slots`. -/
def Rel (slots : List Slot) (a : Stk.State × Raw.Mem) (s : State) : Prop :=
  MI ctx top slots a.2 ∧ MR ctx FB a.2 s ∧
    s.events = safecc.C.Interp.deviceEvents ctx.platform a.2.events ∧
    SS t ctx c B FB top a.2 s a.1

end Defs

/-! ## Functions the check accepts -/

section Good

variable {t : safecc.Target} {ctx : Ctx Graph} {B : Nat} {f : Stk.FunDef}

theorem Good.frame (h : Good t ctx B f) :
    ∃ S : Int, Emit.frameOf f.body = some S ∧ (t.dataModel.sizeofPointer : Int) ≤ S ∧
      S ≤ ctx.platform.frame f.name ∧ fsz f = S.toNat ∧ (S.toNat : Int) = S := by
  unfold Good Emit.funOk at h
  cases hf : Emit.frameOf f.body with
  | none => rw [hf] at h; cases h
  | some S =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨S, rfl, h.1.1.1, h.1.1.2, by simp [fsz, hf], Int.toNat_of_nonneg (by omega)⟩

/-- A frame takes a multiple of 16 bytes. -/
theorem Good.fsz_al (h : Good t ctx B f) : fsz f % 16 = 0 := by
  obtain ⟨S, hS, -, -, hsz, hnn⟩ := h.frame
  unfold Good Emit.funOk at h
  rw [hS] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have := h.1.2
  omega

theorem Good.wb_le (h : Good t ctx B f) : wb t ≤ fsz f ∧ fsz f ≤ ctx.platform.frame f.name := by
  obtain ⟨S, -, h1, h2, h3, h4⟩ := h.frame
  unfold wb
  omega

/-- What the check says of node `n`. -/
theorem Good.node (h : Good t ctx B f) {n : Nat} {i : Stk.Instr} (hi : f.body.code[n]? = some i) :
    ∃ S : Int, Emit.frameOf f.body = some S ∧ fsz f = S.toNat ∧
      Emit.instrOk t.xlen t.dataModel B S (n == f.body.entry) i = true ∧
      ∀ s ∈ Emit.succs i, s ≠ f.body.entry ∧ s < f.body.code.size ∧
        ∃ j, f.body.code[s]? = some j ∧
          Emit.isRet j = (n != f.body.entry && Emit.isRelease S i) := by
  have hn : n < f.body.code.size := (Array.getElem?_eq_some_iff.1 hi).1
  have hfr := h.frame
  obtain ⟨S, hS, -, -, hsz, -⟩ := hfr
  unfold Good Emit.funOk at h
  rw [hS] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 n hn
  rw [hi] at this
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  refine ⟨S, hS, hsz, this.1, fun s hs => ?_⟩
  have h2 := this.2 s hs
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at h2
  obtain ⟨⟨hne, hlt⟩, hj⟩ := h2
  refine ⟨hne, hlt, ?_⟩
  cases hc : f.body.code[s]? with
  | none => rw [hc] at hj; cases hj
  | some j =>
    rw [hc] at hj
    exact ⟨j, rfl, by simpa using hj⟩

end Good

/-! ## Suspended activations -/

section SK

variable {t : safecc.Target} {ctx : Ctx Graph} {c : Linked} {V : Checks} {B FB : Nat}

/-- The frames of suspended activations lie from `FB` up, within what the
platform charges for them; the innermost resumes at a jump, or, with no
suspended activation, where the machine stops. -/
theorem SK.bounds {s : State} {e r q : Nat} {stk : List Activation}
    (h : SK t ctx c B FB s e r q stk) :
    FB ≤ e ∧ e ≤ FB + q ∧
      ((stk = [] ∧ e = FB ∧ r = c.halt ∧ q = 0) ∨ (FB + wb t ≤ e ∧ ∃ x, RetTo t c r x)) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | cons _ hg _ _ _ _ hr ih =>
    obtain ⟨h1, h2, _⟩ := ih
    have := hg.wb_le
    exact ⟨by omega, by omega, Or.inr ⟨by omega, _, hr⟩⟩

/-- The frames end at a multiple of 16 when they start at one. -/
theorem SK.end_al {s : State} {e r q : Nat} {stk : List Activation}
    (h : SK t ctx c B FB s e r q stk) (hFB : FB % 16 = 0) : e % 16 = 0 := by
  induction h with
  | nil => exact hFB
  | cons _ hg _ _ _ _ _ ih => have := hg.fsz_al; omega

/-- The suspended activations depend only on the machine's memory from
`FB + R` up to the return address of the innermost. -/
theorem SK.mem {s s' : State} {e r q : Nat} {stk : List Activation}
    (h : SK t ctx c B FB s e r q stk)
    (hm : ∀ y, FB + room ctx ≤ y → y < e + room ctx → s'.mem y = s.mem y) :
    SK t ctx c B FB s' e r q stk := by
  induction h with
  | nil => exact .nil
  | @cons a e r q stk bf r' hk hg hp hpc hcl hra hrt ih =>
    have hb := hk.bounds
    have hw := hg.wb_le
    refine .cons (ih fun y h1 h2 => hm y h1 (by omega)) hg hp hpc hcl ?_ hrt
    unfold RaAt State.read at hra ⊢
    rw [← hra]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    exact hm _ (by omega) (by omega)

end SK

end safecc.Compiler.EmitProof
