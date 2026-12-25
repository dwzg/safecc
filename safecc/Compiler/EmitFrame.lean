-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitMem

/-!
# Pass 10, emit: taking and releasing a frame

The prologue, `tp += S` at a function's entry, also stores the return
address, from `ra`, in the region of return addresses at `tp + R - W`;
the release, `tp -= S`, loads it back first. That slot lies above
`FB + R`, so it changes neither the source's memory nor a suspended
activation's return address; and it lies below every device.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot IntKind DataModel CType)
open Rv (Instr Reg State Config trunc asSigned LdOp StOp)
open Sel (ofInt Op)
open SelSim (ofInt_ofNat ofInt_lt)
open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open StackProof (rbind_ok rpure_ok)

/-! ## Words in memory -/

theorem write_mem_below (s : State) {a y : Nat} (bs : List UInt8) (h : y < a) :
    (s.write a bs).mem y = s.mem y := by
  simp only [State.write]
  split
  · omega
  · rfl

theorem read_write (s : State) (a : Nat) (bs : List UInt8) : (s.write a bs).read a bs.length = bs := by
  apply List.ext_getElem (by simp [State.read])
  intro i h1 h2
  have hi : i < bs.length := by simpa [State.read] using h1
  simp only [State.read, State.write, List.getElem_map, List.getElem_range]
  have hc : a ≤ a + i ∧ a + i < a + bs.length := ⟨by omega, by omega⟩
  simp [hc, List.getD_eq_getElem?_getD, hi]

/-- The word load and store move `W` bytes, and the load gives the word. -/
theorem word_ops {t : safecc.Target} (ht : t ∈ safecc.Target.all) :
    (Emit.stw t.xlen).bytes = wb t ∧ (Emit.ldw t.xlen).bytes = wb t ∧
      ∀ n, n < 2 ^ t.xlen → (Emit.ldw t.xlen).extend t.xlen n = n := by
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> refine ⟨rfl, rfl, fun n hn => trunc_asSigned hn⟩

theorem leValue_leBytes_word {W n : Nat} (h : n < 2 ^ (8 * W)) :
    safecc.C.Mem.leValue (safecc.C.Mem.leBytes W n) = n := by
  rw [safecc.C.Mem.leValue_leBytes, show 256 ^ W = 2 ^ (8 * W) by rw [Nat.pow_mul],
    Nat.mod_eq_of_lt h]

section Regions

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Emit.Linked} {V : Checks}

/-- An access below the end of the return addresses, at or above the
lowest address of an object, reaches no device. -/
theorem Lay.not_dev' {B FB top : Nat} (L : Lay t ctx c V B FB top) {a n : Nat}
    (ha : a + n ≤ FB + 2 * room ctx) (hn : 0 < n) (hlo : max 4096 ctx.platform.floor ≤ a) :
    safecc.C.Interp.inDevice ctx.platform a n = false := by
  unfold safecc.C.Interp.inDevice
  rw [Bool.and_eq_false_iff, List.any_eq_false]
  left
  intro d hd
  have := L.dev d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le]
  intro h1
  omega

end Regions

/-! ## The prologue and the release -/

section Tp

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

/-- What the check says of a change of `tp`: it adds to `tp` the frame
size at the entry, and subtracts it elsewhere. -/
theorem instrOk_tp {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {a' : Nat}
    {k : Int} {nx : Nat}
    (h : Emit.instrOk X dm B S en (.op (.alui .add Stk.tp a' k) nx) = true) :
    a' = Stk.tp ∧ k = (if en then S else -S) := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact h.2.1

theorem tp_lt : Stk.tp < 32 := by decide
theorem tp_owned : owned Stk.tp = false := by decide
theorem tp_ne_gp : Stk.tp ≠ Stk.gp := by decide
theorem ra_ne_tp : Emit.ra ≠ reg Stk.tp := by decide
theorem ra_ne_t4 : Emit.ra ≠ Emit.t4 := by decide

theorem wb_cases (ht : t ∈ safecc.Target.all) : wb t = 4 ∨ wb t = 8 := by
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> decide

/-- Where the machine checks alignment, the frame that ends at `e` past the
suspended ones ends at a multiple of 16. -/
theorem frame_al (L : Lay t ctx c V B FB top) {f : Stk.FunDef} {s : State} {e r q : Nat}
    {stk : List Activation} (hk : SK t ctx c B FB s e r q stk) (hg : Good t ctx B f)
    (h : V.aligned = true) : (e + fsz f) % 16 = 0 := by
  have := hk.end_al (L.al h).2.1
  have := hg.fsz_al
  omega

/-- The return address is a word at a multiple of its width. -/
theorem ra_al (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top) {f : Stk.FunDef}
    {s : State} {e r q : Nat} {stk : List Activation} (hk : SK t ctx c B FB s e r q stk)
    (hg : Good t ctx B f) (h : V.aligned = true) :
    (e + fsz f + room ctx - wb t) % wb t = 0 := by
  have h1 := frame_al L hk hg h
  have h2 := (L.al h).2.2
  rcases wb_cases ht with hw | hw <;> rw [hw] <;> omega

/-- The prologue (§6.2.4p6: the function's automatic storage): `tp` grows
by the frame, and the return address moves from `ra` to its slot. -/
theorem sim_prologue (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {a' : Nat} {k : Int} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.op (.alui .add Stk.tp a' k) nx))
    (hen : a.pc = a.fd.body.entry)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc trivial h
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, hS, hsz, hok, hsu⟩ := hg.node hc
  obtain ⟨S', hS', hWS, hSF, -, hSnn⟩ := hg.frame
  rw [hS] at hS'; cases hS'
  rw [hen, beq_self_eq_true] at hok
  obtain ⟨rfl, hkS⟩ := instrOk_tp hok
  simp only [↓reduceIte] at hkS
  subst hkS
  have hX := H.xlen
  have hSf : k = ((fsz a.fd : Nat) : Int) := by rw [hsz]; exact hSnn.symm
  -- the frame is closed at the entry
  obtain ⟨htpe, hra⟩ := hcl (by simp [closed, hen])
  -- where things are
  obtain ⟨hFe, heq, hrb⟩ := hk.bounds
  have hfrm := hmi.frames
  rw [hfr] at hfrm
  obtain ⟨hW, hWF⟩ := hg.wb_le
  have hfit := L.fit
  have hwb := H.wbx
  have he2 : e + fsz a.fd + room ctx < 2 ^ t.xlen := by
    show e + fsz a.fd + ctx.platform.frameRoom < _
    unfold room at hfit hfrm; omega
  -- the source
  simp only [Raw.Op.eval, view_low tp_lt, htpe] at hv
  obtain ⟨rfl, rfl⟩ := rpure_ok hv
  simp only [Sel.Op.dest, setDest_low tp_lt]
  have hval : Sel.AluOp.eval (Raw.xlen ctx) .add ((Raw.Val.int e).bits (Raw.xlen ctx))
      (ofInt (Raw.xlen ctx) k) = e + fsz a.fd := by
    rw [hX, hSf, ofInt_ofNat (by omega)]
    simp only [Sel.AluOp.eval, Raw.Val.bits]
    rw [Nat.mod_eq_of_lt (by omega : e < 2 ^ t.xlen), Nat.mod_eq_of_lt (by omega)]
  rw [hval]
  -- the machine
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hx12 : 12 ≤ (cfgOf t ctx c V).xlen := by rw [hcx]; have := H.x32; omega
  have hWp : 0 < wb t := by have := H.x32; omega
  have htpv : s.get (reg Stk.tp) = e := by
    rw [hrg.regs _ tp_lt tp_owned, htpe]; exact bits_int (by omega)
  have hval' : Sel.AluOp.eval t.xlen .add e (ofInt t.xlen k) = e + fsz a.fd := by
    have := hval; rw [hX] at this; simpa [Raw.Val.bits, Nat.mod_eq_of_lt (by omega : e < 2 ^ t.xlen)]
      using this
  have he : trI t ctx c a.fd a.pc (.op (.alui .add Stk.tp Stk.tp k) nx) =
      sq t ctx c a.fd a.pc (Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) k ++
        Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
          fun r i => .store (Emit.stw t.xlen) r Emit.ra i) nx := by
    simp only [trI, sq, Emit.trInstr, ↓reduceIte, show (0 : Int) ≤ k by omega]
  obtain ⟨v1, hv1⟩ := aluImm_spec (cfgOf t ctx c V) hx12 .add (d := reg Stk.tp)
    (reg_ne_zero tp_lt tp_owned) (reg_ne_t4 tp_lt tp_owned) k s (by rw [htpv, hcx]; omega)
  rw [htpv, hcx, hval'] at hv1
  obtain ⟨x, r', i, hfold, haddr⟩ := withOff_spec (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned)
    (Emit.raOff (Emit.envOf t ctx c) (wb t)) (fun r i => .store (Emit.stw t.xlen) r Emit.ra i)
    ((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd))
  have hA : trunc t.xlen ((((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd)).set Emit.t4 x).get r'
      + i) = e + fsz a.fd + room ctx - wb t := by
    rw [hcx] at haddr
    rw [haddr, St.get_set_same (reg_ne_zero tp_lt tp_owned)]
    unfold Emit.raOff
    rw [show ((e + fsz a.fd : Nat) : Int) + (((Emit.envOf t ctx c).room : Nat) - (wb t : Nat) : Int) =
      ((e + fsz a.fd + room ctx - wb t : Nat) : Int) by
        show _ = ((e + fsz a.fd + ctx.platform.frameRoom - wb t : Nat) : Int)
        push_cast [show wb t ≤ e + fsz a.fd + ctx.platform.frameRoom by omega]
        simp only [Emit.envWith]; omega]
    exact trunc_nat (by omega)
  have hnd : safecc.C.Interp.inDevice ctx.platform (e + fsz a.fd + room ctx - wb t)
      (Emit.stw t.xlen).bytes = false := by
    rw [(word_ops ht).1]; exact L.not_dev' (by omega) hWp (by have := hmi.floor; have := L.buf; omega)
  have hs : (Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) k ++
      Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
        fun r i => .store (Emit.stw t.xlen) r Emit.ra i).foldl (sexec (cfgOf t ctx c V)) s =
      ((((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd)).set Emit.t4 x).write
        (e + fsz a.fd + room ctx - wb t) (safecc.C.Mem.leBytes (wb t) r)) := by
    rw [hcx] at hfold
    rw [List.foldl_append, hv1, hfold]
    simp only [sexec]
    rw [hcx, hA, storeBytes_low (cfgOf t ctx c V) _ _ hnd, St.get_set_ne ra_ne_t4,
      St.get_set_ne ra_ne_tp, St.get_set_ne ra_ne_t4, hra, (word_ops ht).1, leBytes_mod]
  have hl : ∀ y ∈ Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) k ++
      Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
        (fun r i => .store (Emit.stw t.xlen) r Emit.ra i), simple y = true := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact aluImm_simple _ _ _ _ _ y hy
    · exact withOff_simple _ _ _ _ (fun _ _ => rfl) y hy
  obtain ⟨hne, hnx, j, hj, hjr⟩ := hsu nx (by simp [Emit.succs])
  have hclx : closed a.fd nx = false := by
    simp only [closed, hen, bne_self_eq_false, Bool.false_and] at hjr ⊢
    simp [hne, hj, hjr]
  have hcl : Clean (cfgOf t ctx c V) s (Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) k ++
      Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
        (fun r i => .store (Emit.stw t.xlen) r Emit.ra i)) := by
    refine (clean_append _).2 ⟨clean_noMem _ _ (aluImm_noMem _ _ _ _ _), ?_⟩
    rw [hv1]
    refine withOff_clean (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned) _ _ _ fun x' r i h => ?_
    show accessOk (cfgOf t ctx c V) true (trunc (cfgOf t ctx c V).xlen
      ((((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd)).set Emit.t4 x').get r + i))
      (Emit.stw t.xlen).bytes
    rw [h, ← haddr, hcx, hA, (word_ops ht).1]
    exact store_ok L (fun k hk =>
      ⟨by have := hmi.floor; have := L.buf; omega, by omega⟩) (ra_al ht L hk hg)
  obtain ⟨kj, xj, hrun, hk0⟩ := run_node (V := V) H.valid hp hc he hnx hl hcl hspc
  rw [hs] at hrun
  refine Follows.of_run hrun (fun e => measure_fall (hk0 e)) (Rel.set_t4 ?_ xj)
  refine ⟨hmi, ?_, ?_, .run (e := e) (r := r) (q := q) ?_ hg hp hnx hfr ?_ rfl
    (fun h => by rw [hclx] at h; cases h) fun _ => ⟨?_, ?_⟩⟩
  · intro y hy
    show (((((s.set Emit.t4 v1).set (reg Stk.tp) _).set Emit.t4 x).write _ _)).mem y = _
    rw [write_mem_below _ _ (by unfold room at hy ⊢; omega), St.set_mem, St.set_mem, St.set_mem]
    exact hmr y hy
  · show ((((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd)).set Emit.t4 x)).events = _
    rw [St.set_events, St.set_events, St.set_events]; exact hev
  · refine hk.mem fun y h1 h2 => ?_
    show (((((s.set Emit.t4 v1).set (reg Stk.tp) _).set Emit.t4 x).write _ _)).mem y = _
    rw [write_mem_below _ _ (by unfold room at h2 ⊢; omega), St.set_mem, St.set_mem, St.set_mem]
  · have hb : Bnd t.xlen (.int (e + fsz a.fd)) := fun n e' => by cases e'; omega
    have := ((((hrg.set_t4 v1).set tp_lt tp_owned tp_ne_gp hb
      (fun e => absurd e (by decide))).set_t4 x).write
      (e + fsz a.fd + room ctx - wb t) (safecc.C.Mem.leBytes (wb t) r)).with_pc
      (nodeAddr t ctx c a.fd bf nx)
    rwa [bits_int (by omega)] at this
  · simp [Raw.Regs.set]
  · unfold RaAt
    show ((((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd)).set Emit.t4 x).write
        (e + fsz a.fd + room ctx - wb t) (safecc.C.Mem.leBytes (wb t) r)).read
        (e + fsz a.fd + room ctx - wb t) (wb t) = _
    have := read_write (((s.set Emit.t4 v1).set (reg Stk.tp) (e + fsz a.fd)).set Emit.t4 x)
      (e + fsz a.fd + room ctx - wb t) (safecc.C.Mem.leBytes (wb t) r)
    rwa [safecc.C.Mem.leBytes_length] at this

/-- `tp - S` in the source's words. -/
theorem release_val {X e f : Nat} (he : e < 2 ^ X) :
    Sel.AluOp.eval X .add (e + f) (ofInt X (-(f : Int))) = e := by
  have h : ((Sel.AluOp.eval X .add (e + f) (ofInt X (-(f : Int))) : Nat) : Int) = e := by
    simp only [Sel.AluOp.eval]
    push_cast
    rw [SelSim.ofInt_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod,
      show (e : Int) + f + -f = e by omega]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast he)
  exact_mod_cast h

/-- The release (§6.2.4p6: the end of the function's automatic storage):
the return address comes back to `ra` from its slot, and `tp` drops by the
frame. -/
theorem sim_release (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {a' : Nat} {k : Int} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.op (.alui .add Stk.tp a' k) nx))
    (hen : a.pc ≠ a.fd.body.entry)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc trivial h
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, hS, hsz, hok, hsu⟩ := hg.node hc
  obtain ⟨S', hS', hWS, hSF, -, hSnn⟩ := hg.frame
  rw [hS] at hS'; cases hS'
  rw [show (a.pc == a.fd.body.entry) = false by simp [hen]] at hok
  obtain ⟨rfl, hkS⟩ := instrOk_tp hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hkS
  subst hkS
  have hX := H.xlen
  have hSf : S = ((fsz a.fd : Nat) : Int) := by rw [hsz]; exact hSnn.symm
  -- the frame is open here
  obtain ⟨htpe, hra⟩ := hop (by simp [closed, hen, hc, Emit.isRet])
  -- where things are
  obtain ⟨hFe, heq, hrb⟩ := hk.bounds
  have hfrm := hmi.frames
  rw [hfr] at hfrm
  obtain ⟨hW, hWF⟩ := hg.wb_le
  have hfit := L.fit
  have hwb := H.wbx
  have he2 : e + fsz a.fd + room ctx < 2 ^ t.xlen := by
    show e + fsz a.fd + ctx.platform.frameRoom < _
    unfold room at hfit hfrm; omega
  have hr : r < 2 ^ t.xlen := by
    rcases hrb with ⟨-, -, rfl, -⟩ | ⟨-, x, hrt⟩
    · exact L.halt_lt hmi
    · have := hrt.2.2.2.1; omega
  -- the source
  simp only [Raw.Op.eval, view_low tp_lt, htpe] at hv
  obtain ⟨rfl, rfl⟩ := rpure_ok hv
  simp only [Sel.Op.dest, setDest_low tp_lt]
  have hval : Sel.AluOp.eval (Raw.xlen ctx) .add ((Raw.Val.int (e + fsz a.fd)).bits (Raw.xlen ctx))
      (ofInt (Raw.xlen ctx) (-S)) = e := by
    rw [hX, hSf]
    simp only [Raw.Val.bits]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact release_val (by omega)
  rw [hval]
  -- the machine
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hx12 : 12 ≤ (cfgOf t ctx c V).xlen := by rw [hcx]; have := H.x32; omega
  have hWp : 0 < wb t := by have := H.x32; omega
  have htpv : s.get (reg Stk.tp) = e + fsz a.fd := by
    rw [hrg.regs _ tp_lt tp_owned, htpe]; exact bits_int (by omega)
  have he : trI t ctx c a.fd a.pc (.op (.alui .add Stk.tp Stk.tp (-S)) nx) =
      sq t ctx c a.fd a.pc ((Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
          fun r i => .load (Emit.ldw t.xlen) Emit.ra r i) ++
        Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) (-S)) nx := by
    simp only [trI, sq, Emit.trInstr, ↓reduceIte, show ¬ (0 : Int) ≤ -S by omega]
  obtain ⟨x, r', i, hfold, haddr⟩ := withOff_spec (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned)
    (Emit.raOff (Emit.envOf t ctx c) (wb t)) (fun r i => .load (Emit.ldw t.xlen) Emit.ra r i) s
  rw [hcx] at hfold haddr
  have hA : trunc t.xlen ((s.set Emit.t4 x).get r' + i) = e + fsz a.fd + room ctx - wb t := by
    rw [haddr, htpv]
    unfold Emit.raOff
    rw [show ((e + fsz a.fd : Nat) : Int) + (((Emit.envOf t ctx c).room : Nat) - (wb t : Nat) : Int) =
      ((e + fsz a.fd + room ctx - wb t : Nat) : Int) by
        show _ = ((e + fsz a.fd + ctx.platform.frameRoom - wb t : Nat) : Int)
        push_cast [show wb t ≤ e + fsz a.fd + ctx.platform.frameRoom by omega]
        simp only [Emit.envWith]; omega]
    exact trunc_nat (by omega)
  have hnd : safecc.C.Interp.inDevice ctx.platform (e + fsz a.fd + room ctx - wb t)
      (Emit.ldw t.xlen).bytes = false := by
    rw [(word_ops ht).2.1]; exact L.not_dev' (by omega) hWp (by have := hmi.floor; have := L.buf; omega)
  have hrd : (s.set Emit.t4 x).read (e + fsz a.fd + room ctx - wb t) (wb t) =
      safecc.C.Mem.leBytes (wb t) r := by
    rw [read_set]; exact hra
  obtain ⟨v1, hv1⟩ := aluImm_spec (cfgOf t ctx c V) hx12 .add (d := reg Stk.tp)
    (reg_ne_zero tp_lt tp_owned) (reg_ne_t4 tp_lt tp_owned) (-S) ((s.set Emit.t4 x).set Emit.ra r)
    (by rw [St.get_set_ne (Ne.symm ra_ne_tp), St.get_set_ne (reg_ne_t4 tp_lt tp_owned), htpv, hcx]
        omega)
  rw [St.get_set_ne (Ne.symm ra_ne_tp), St.get_set_ne (reg_ne_t4 tp_lt tp_owned), htpv, hcx, hSf,
    release_val (by omega)] at hv1
  have hs : ((Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
          fun r i => .load (Emit.ldw t.xlen) Emit.ra r i) ++
        Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) (-S)).foldl (sexec (cfgOf t ctx c V)) s =
      ((((s.set Emit.t4 x).set Emit.ra r).set Emit.t4 v1).set (reg Stk.tp) e) := by
    rw [List.foldl_append, hfold]
    simp only [sexec]
    rw [hcx, hA]
    unfold Rv.loadBytes
    rw [show (cfgOf t ctx c V).platform = ctx.platform from rfl, hnd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(word_ops ht).2.1, hrd, leValue_leBytes_word (by rw [hwb]; exact hr),
      (word_ops ht).2.2 r hr, hSf]
    exact hv1
  have hl : ∀ y ∈ (Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
      fun r i => .load (Emit.ldw t.xlen) Emit.ra r i) ++
        Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) (-S), simple y = true := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact withOff_simple _ _ _ _ (fun _ _ => rfl) y hy
    · exact aluImm_simple _ _ _ _ _ y hy
  obtain ⟨hne, hnx, j, hj, hjr⟩ := hsu nx (by simp [Emit.succs])
  have hclx : closed a.fd nx = true := by
    have hrl : Emit.isRelease S (.op (.alui .add Stk.tp Stk.tp (-S)) nx) = true := by
      simp [Emit.isRelease]
    rw [hrl, show (a.pc != a.fd.body.entry) = true by simp [hen]] at hjr
    simp [closed, hj, hjr]
  have hcln : Clean (cfgOf t ctx c V) s
      ((Emit.withOff t.xlen (reg Stk.tp) (Emit.raOff (Emit.envOf t ctx c) (wb t))
        fun r i => .load (Emit.ldw t.xlen) Emit.ra r i) ++
        Emit.aluImm t.xlen .add (reg Stk.tp) (reg Stk.tp) (-S)) := by
    refine (clean_append _).2 ⟨?_, clean_noMem _ _ (aluImm_noMem _ _ _ _ _)⟩
    refine withOff_clean (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned) _ _ _ fun x' r'' i' h => ?_
    show accessOk (cfgOf t ctx c V) false (trunc (cfgOf t ctx c V).xlen
      ((s.set Emit.t4 x').get r'' + i')) (Emit.ldw t.xlen).bytes
    rw [h, hcx, ← haddr, hA, (word_ops ht).2.1]
    exact load_ok L (fun k hk => ⟨by have := hmi.floor; have := L.buf; omega, by omega⟩)
      (ra_al ht L hk hg)
  obtain ⟨kj, xj, hrun, hk0⟩ := run_node (V := V) H.valid hp hc he hnx hl hcln hspc
  rw [hs] at hrun
  refine Follows.of_run hrun (fun e => measure_fall (hk0 e)) (Rel.set_t4 ?_ xj)
  refine ⟨hmi, ?_, ?_, .run (e := e) (r := r) (q := q) ?_ hg hp hnx hfr ?_ rfl
    (fun _ => ⟨?_, ?_⟩) (fun h => by rw [hclx] at h; cases h)⟩
  · intro y hy
    show ((((s.set Emit.t4 x).set Emit.ra r).set Emit.t4 v1).set (reg Stk.tp) e).mem y = _
    rw [St.set_mem, St.set_mem, St.set_mem, St.set_mem]
    exact hmr y hy
  · show ((((s.set Emit.t4 x).set Emit.ra r).set Emit.t4 v1).set (reg Stk.tp) e).events = _
    rw [St.set_events, St.set_events, St.set_events, St.set_events]; exact hev
  · refine hk.mem fun y _ _ => ?_
    show ((((s.set Emit.t4 x).set Emit.ra r).set Emit.t4 v1).set (reg Stk.tp) e).mem y = _
    rw [St.set_mem, St.set_mem, St.set_mem, St.set_mem]
  · have hb : Bnd t.xlen (.int e) := fun n e' => by cases e'; omega
    have := ((((hrg.set_t4 x).set_ra r).set_t4 v1).set tp_lt tp_owned tp_ne_gp hb
      (fun e => absurd e (by decide))).with_pc
      (nodeAddr t ctx c a.fd bf nx)
    rwa [bits_int (by omega)] at this
  · simp [Raw.Regs.set]
  · show ((((s.set Emit.t4 x).set Emit.ra r).set Emit.t4 v1).set (reg Stk.tp) e).get Emit.ra = r
    rw [St.get_set_ne ra_ne_tp, St.get_set_ne ra_ne_t4, St.get_set_same ra_ne_zero]

/-- Every operation other than a call keeps the relation. -/
theorem sim_nc (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {o : Op} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.op o nx)) (hnc : FrameProof.NotCall o)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
  by_cases hd : ∃ a' k, o = .alui .add Stk.tp a' k
  · obtain ⟨a', k, rfl⟩ := hd
    by_cases hen : a.pc = a.fd.body.entry
    · exact sim_prologue H ht L hrel hc hen h
    · exact sim_release H ht L hrel hc hen h
  · exact sim_op H ht L hrel hc hnc (fun d a' k e => by rintro rfl; exact hd ⟨a', k, e⟩) h

end Tp

end safecc.Compiler.EmitProof
