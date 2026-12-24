-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitRel

/-!
# Pass 10, emit: running a node

The machine runs a node's straight-line instructions and then reaches the
successor (`run_node`): by a jump (`run_jump`), which may change `t4`, or
because the successor lies next (`nodeAddr_fall`). The relation survives
what those instructions change: registers the program does not see, its
own registers set to what the source computes (`RG.set`), memory written
below the return addresses as the source writes it (`MR.write`,
`SK.write`).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx)
open Rv (Instr Reg State Config)
open Emit (items nodeOff Linked reg owned fixed jmp)
open Rv (trunc)
open Stk (Graph Activation)

section Node

variable {t : safecc.Target} {ctx : Ctx Graph} {c : Linked} {V : Nat → Bool}

/-- The machine that runs linked code `c`: it stops where `main` returns
to, the code is read-only, and the addresses `V` are vacant. -/
def cfgOf (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) (V : Nat → Bool) : Config :=
  { xlen := t.xlen, code := c.code, platform := ctx.platform, halt := c.halt, rom := c.rom,
    vacant := V }

theorem cfgOf_eq : cfgOf t ctx c V = c.cfg t ctx V := rfl

/-- Every instruction of the code is valid. -/
def Valid (t : safecc.Target) (c : Linked) : Prop :=
  ∀ a i, c.code a = some i → i.valid t.xlen = true

/-- How the machine keeps up with a step of the source from `x` to `y`: it
takes some instructions to a related state, or stays where it is, which
happens a bounded number of times in a row (`measure`). -/
def Follows (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) (V : Nat → Bool) (B FB top : Nat)
    (S0 : List safecc.C.Slot) (x y : Stk.State × Raw.Mem) (s : State) : Prop :=
  (∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧ Rel t ctx c B FB top S0 y s') ∨
    (measure y < measure x ∧ Rel t ctx c B FB top S0 y s)

theorem Follows.of_run {B FB top : Nat} {S0 : List safecc.C.Slot} {x y : Stk.State × Raw.Mem} {s s' : State}
    {k : Nat} (hrun : (Rv.lts (cfgOf t ctx c V)).run k s = .ok s')
    (hk : k = 0 → measure y < measure x) (h : Rel t ctx c B FB top S0 y s') :
    Follows t ctx c V B FB top S0 x y s := by
  cases k with
  | zero => cases hrun; exact .inr ⟨hk rfl, h⟩
  | succ k => exact .inl ⟨k, s', hrun, h⟩

/-- From a node to the one that lies next, fewer nodes are left. -/
theorem measure_fall {a : Stk.Activation} {R R' sl : Raw.Regs} {stk stk' : List Stk.Activation}
    {M M' : Raw.Mem} {nx : Nat} (h : Emit.fallsTo (Emit.orderOf a.fd.body) a.pc nx = true) :
    measure (.run { a with pc := nx, slots := sl } R' stk', M') < measure (.run a R stk, M) := by
  simp only [Emit.fallsTo, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlt, -⟩ := placed_spec h.1
  simp only [measure]
  omega

theorem its_size (f : Stk.FunDef) : (its t ctx c f).size = f.body.code.size := by
  simp [its, items, Emit.itemsWith]

theorem nodeOff_mod (o : Emit.Order) (its : Array (List Emit.Item)) (n : Nat) :
    nodeOff o its n % 4 = 0 := by
  unfold nodeOff Emit.segOff; omega

theorem Placed.mod {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf) (n : Nat) :
    nodeAddr t ctx c f bf n % 4 = 0 := by
  have := nodeOff_mod (Emit.orderOf f.body) (its t ctx c f) n
  have := hp.1
  unfold nodeAddr; omega

theorem Placed.pos {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf) (n : Nat) :
    c.halt < nodeAddr t ctx c f bf n := by
  have := hp.2.1
  unfold nodeAddr; omega

theorem Placed.lt {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf) {n : Nat}
    (hn : n < f.body.code.size) : nodeAddr t ctx c f bf n < 2 ^ t.xlen :=
  hp.2.2.1 n (by rw [its_size]; omega)

theorem its_get {f : Stk.FunDef} {n : Nat} {i : Stk.Instr} (hi : f.body.code[n]? = some i) :
    ∃ hn : n < (its t ctx c f).size, (its t ctx c f)[n] = trI t ctx c f n i := by
  have hn : n < f.body.code.size := (Array.getElem?_eq_some_iff.1 hi).1
  have he : f.body.code[n] = i := by
    have := Array.getElem?_eq_getElem hn
    rw [this] at hi; cases hi; rfl
  refine ⟨by rw [its_size]; exact hn, ?_⟩
  simp [its, items, Emit.itemsWith, he, trI, far, wb]

/-! ## A successor that lies next -/

/-- A node that lies next after node `n` starts where the items of `n`
end. -/
theorem nodeAddr_fall {f : Stk.FunDef} {n s' : Nat} (bf : Nat)
    (hf : Emit.fallsTo (Emit.orderOf f.body) n s' = true) :
    nodeAddr t ctx c f bf s' = nodeAddr t ctx c f bf n + 4 * ((its t ctx c f).getD n []).length := by
  unfold nodeAddr
  rw [nodeOff_fall _ hf]
  omega

/-- The items of node `n`, as straight-line instructions `l` and the rest. -/
theorem placed_items (hv : Valid t c) {f : Stk.FunDef} {bf n : Nat} {i : Stk.Instr}
    (hp : Placed t ctx c f bf) (hi : f.body.code[n]? = some i) {l : List Instr}
    {rest : List Emit.Item} (he : trI t ctx c f n i = l.map fixed ++ rest) :
    EmitProof.At (cfgOf t ctx c V) (nodeAddr t ctx c f bf n) l ∧
    ∀ j (hj : j < rest.length),
      c.code (nodeAddr t ctx c f bf n + 4 * (l.length + j)) =
        some (rest[j] (nodeAddr t ctx c f bf) (nodeAddr t ctx c f bf n + 4 * (l.length + j))) ∧
      nodeAddr t ctx c f bf n + 4 * (l.length + j) + 4 < 2 ^ t.xlen := by
  obtain ⟨hn, hits⟩ := its_get (ctx := ctx) (t := t) (c := c) hi
  have hc := hp.2.2.2 n hn
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < (its t ctx c f)[n].length := by rw [hits, he]; simp; omega
    have := (hc j hj').1
    have hget : (its t ctx c f)[n][j] = fixed l[j] := by
      simp only [hits, he]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    rw [hget] at this
    exact ⟨this, hv _ _ this⟩
  · have hj' : l.length + j < (its t ctx c f)[n].length := by rw [hits, he]; simp; omega
    have := hc (l.length + j) hj'
    have hget : (its t ctx c f)[n][l.length + j] = rest[j] := by
      simp only [hits, he]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hget] at this
    exact this

/-! ## Jumps -/

theorem set_zero (s : State) (v : Nat) : s.set Emit.zero v = s := by
  simp [State.set, Emit.zero]

theorem set_t4_self (s : State) : s.set Emit.t4 (s.get Emit.t4) = s :=
  set_get_self s t4_ne_zero

/-- A trampoline at `p` to `tg`: `auipc t4` and `jalr x0` reach `tg`,
changing only `t4`. -/
theorem run_tramp (hv : Valid t c) (s : State) {p tg : Nat}
    (hc : ∀ e ∈ Emit.trampoline p tg, c.code e.1 = some e.2) (hpc : s.pc = p) (hp0 : c.halt < p)
    (hp8 : p + 8 < 2 ^ t.xlen) (htg : tg < 2 ^ t.xlen) (htg4 : tg % 4 = 0) :
    ∃ x, (Rv.lts (cfgOf t ctx c V)).run 2 s = .ok { s.set Emit.t4 x with pc := tg } := by
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only at hc0 hc1
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  generalize hd : (tg : Int) - p = d at hc0 hc1
  generalize hx : trunc t.xlen ((p : Int) + (d - Int.bmod d 4096) / 4096 * 4096) = x
  refine ⟨x, ?_⟩
  have h1 : (Rv.lts (cfgOf t ctx c V)).run 1 s = .ok { s.set Emit.t4 x with pc := p + 4 } := by
    refine run_one (cfgOf t ctx c V) (by show s.pc ≠ c.halt; omega) (by rw [hpc]; exact hc0)
      (hv _ _ hc0) ?_
    simp only [Rv.exec, hpc, hcx, hx]
    rw [show ((p : Int) + 4) = ((p + 4 : Nat) : Int) by push_cast; rfl, trunc_nat (by omega)]
  have h2 : (Rv.lts (cfgOf t ctx c V)).run 1 { s.set Emit.t4 x with pc := p + 4 } =
      .ok { s.set Emit.t4 x with pc := tg } := by
    refine run_one (cfgOf t ctx c V) (by show p + 4 ≠ c.halt; omega) hc1 (hv _ _ hc1) ?_
    have hg : ({ s.set Emit.t4 x with pc := p + 4 } : State).get Emit.t4 = x :=
      St.get_set_same (s := s) t4_ne_zero
    simp only [Rv.exec, set_zero]
    rw [hg, ← hx, hcx, trunc_add_trunc, Int.add_assoc, lo_hi, ← hd,
      show (p : Int) + ((tg : Int) - p) = (tg : Int) by omega, trunc_nat htg,
      show tg / 2 * 2 = tg by omega]
    simp only [Rv.jumpTo, htg4, ↓reduceIte]
  rw [show (2 : Nat) = 1 + 1 from rfl, LTS.run_add_ok h1, h2]

/-- A jump: the machine reaches its target, changing at most `t4`. -/
theorem run_jump (hv : Valid t c) (s : State) {tg : Nat} (hj : JumpAt t c s.pc tg)
    (hpos : c.halt < s.pc) (htg : tg < 2 ^ t.xlen) (htg4 : tg % 4 = 0) :
    ∃ k x, (Rv.lts (cfgOf t ctx c V)).run (k + 1) s =
      .ok (({ s with pc := tg } : State).set Emit.t4 x) := by
  rcases hj with hc | ⟨hc, h8⟩
  · refine ⟨0, s.get Emit.t4, ?_⟩
    rw [show (({ s with pc := tg } : State).set Emit.t4 (s.get Emit.t4)) = { s with pc := tg } from
      set_t4_self { s with pc := tg }]
    refine run_one (cfgOf t ctx c V) (by simp [cfgOf]; omega) hc (hv _ _ hc) ?_
    simp only [Rv.exec, cfgOf, Rv.jumpTo, set_zero]
    rw [show (s.pc : Int) + ((tg : Int) - s.pc) = (tg : Nat) by omega]
    simp only [trunc_nat htg, htg4, ↓reduceIte]
  · obtain ⟨x, hx⟩ := run_tramp (V := V) hv s hc rfl hpos h8 htg htg4
    exact ⟨1, x, by rw [St.set_with_pc]; exact hx⟩

theorem ra_ne_zero : Emit.ra ≠ 0 := by decide

/-- A call of the code at `e`: the machine reaches it, with the return
address in `ra`. -/
theorem run_callsAt (hv : Valid t c) (s : State) {e r : Nat} (hj : CallsAt c s.pc e r)
    (hpos : c.halt < s.pc) (hr : r < 2 ^ t.xlen) (he : e < 2 ^ t.xlen) (he4 : e % 4 = 0) :
    ∃ k, (Rv.lts (cfgOf t ctx c V)).run (k + 1) s =
      .ok { s.set Emit.ra r with pc := e } := by
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  rcases hj with ⟨hc, rfl⟩ | ⟨hc0, hc1, rfl⟩
  · refine ⟨0, run_one (cfgOf t ctx c V) (by simp [cfgOf]; omega) hc (hv _ _ hc) ?_⟩
    simp only [Rv.exec, hcx, Rv.jumpTo]
    rw [show (s.pc : Int) + ((e : Int) - s.pc) = (e : Nat) by omega,
      show (s.pc : Int) + 4 = ((s.pc + 4 : Nat) : Int) by push_cast; rfl, trunc_nat he,
      trunc_nat (by omega)]
    simp only [he4, ↓reduceIte]
  · generalize hd : (e : Int) - s.pc = d at hc0 hc1
    generalize hx : trunc t.xlen ((s.pc : Int) + (d - Int.bmod d 4096) / 4096 * 4096) = x
    have h1 : (Rv.lts (cfgOf t ctx c V)).run 1 s = .ok { s.set Emit.ra x with pc := s.pc + 4 } := by
      refine run_one (cfgOf t ctx c V) (by show s.pc ≠ c.halt; omega) hc0 (hv _ _ hc0) ?_
      simp only [Rv.exec, hcx, hx]
      rw [show ((s.pc : Int) + 4) = ((s.pc + 4 : Nat) : Int) by push_cast; rfl, trunc_nat (by omega)]
    have h2 : (Rv.lts (cfgOf t ctx c V)).run 1 { s.set Emit.ra x with pc := s.pc + 4 } =
        .ok { s.set Emit.ra (s.pc + 8) with pc := e } := by
      refine run_one (cfgOf t ctx c V) (by show s.pc + 4 ≠ c.halt; omega) hc1 (hv _ _ hc1) ?_
      have hg : ({ s.set Emit.ra x with pc := s.pc + 4 } : State).get Emit.ra = x :=
        St.get_set_same (s := s) ra_ne_zero
      simp only [Rv.exec]
      rw [hg, ← hx, hcx, trunc_add_trunc, Int.add_assoc, lo_hi, ← hd,
        show (s.pc : Int) + ((e : Int) - s.pc) = (e : Int) by omega, trunc_nat he,
        show e / 2 * 2 = e by omega,
        show ((s.pc + 4 : Nat) : Int) + 4 = ((s.pc + 8 : Nat) : Int) by push_cast; omega,
        trunc_nat (by omega)]
      simp only [Rv.jumpTo, he4, ↓reduceIte]
      congr 1
      unfold State.set
      simp only [ra_ne_zero, ↓reduceIte]
      congr 1
      funext r'
      by_cases h : r' = Emit.ra <;> simp [h]
    exact ⟨1, by rw [show (1 : Nat) + 1 = 1 + 1 from rfl, LTS.run_add_ok h1]; exact h2⟩

/-- The items of a jump to node `s'` of `f` at `p` are a jump to its
address. -/
theorem jumpAt_goto {f : Stk.FunDef} {bf s' p : Nat} {fr : Bool}
    (h : ∀ j (hj : j < (Emit.goto fr s').length),
      c.code (p + 4 * j) = some ((Emit.goto fr s')[j] (nodeAddr t ctx c f bf) (p + 4 * j)) ∧
      p + 4 * j + 4 < 2 ^ t.xlen) :
    JumpAt t c p (nodeAddr t ctx c f bf s') := by
  cases fr with
  | false =>
    exact Or.inl (h 0 (by simp [Emit.goto])).1
  | true =>
    obtain ⟨h0, -⟩ := h 0 (by simp [Emit.goto])
    obtain ⟨h1, hb⟩ := h 1 (by simp [Emit.goto])
    refine Or.inr ⟨fun e he => ?_, by omega⟩
    simp only [Emit.trampoline, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact h0
    · exact h1

/-- A node of straight-line instructions `l` that continues at `s'`: the
machine runs them and reaches `s'`, changing at most `t4` after them. It
takes no step only where the node has no code and `s'` lies next. -/
theorem run_node (hv : Valid t c) {s : State} {f : Stk.FunDef} {bf n s' : Nat}
    {i : Stk.Instr} (hp : Placed t ctx c f bf) (hi : f.body.code[n]? = some i) {l : List Instr}
    (he : trI t ctx c f n i = sq t ctx c f n l s')
    (hs' : s' < f.body.code.size) (hl : ∀ x ∈ l, simple x = true)
    (hr : Clean (cfgOf t ctx c V) s l) (hpc : s.pc = nodeAddr t ctx c f bf n) :
    ∃ k x, (Rv.lts (cfgOf t ctx c V)).run k s =
      .ok (({ l.foldl (sexec (cfgOf t ctx c V)) s with pc := nodeAddr t ctx c f bf s' } : State).set
        Emit.t4 x) ∧
      (k = 0 → Emit.fallsTo (Emit.orderOf f.body) n s' = true) := by
  obtain ⟨hat, hrest⟩ := placed_items (V := V) hv hp hi he
  have h1 := run_seq' (cfgOf t ctx c V) l s (by rw [hpc]; exact hat) hl hr
  have hpos := hp.pos n
  cases hft : Emit.fallsTo (Emit.orderOf f.body) n s' with
  | false =>
    -- the jump after them
    have hg : Emit.tail (far t ctx c f) (Emit.fallsTo (Emit.orderOf f.body) n) s' =
        Emit.goto (far t ctx c f) s' := by simp [Emit.tail, hft]
    rw [hg] at hrest
    have hj : JumpAt t c (nodeAddr t ctx c f bf n + 4 * l.length) (nodeAddr t ctx c f bf s') :=
      jumpAt_goto fun j hj => by
        have := hrest j hj
        rw [show nodeAddr t ctx c f bf n + 4 * l.length + 4 * j =
          nodeAddr t ctx c f bf n + 4 * (l.length + j) by omega]
        exact this
    have hb := (hrest 0 (by cases far t ctx c f <;> simp [Emit.goto])).2
    have h1' := h1 (by show s.pc + 4 * l.length < 2 ^ t.xlen; rw [hpc]; omega)
      (fun j hj => by show s.pc + 4 * j ≠ c.halt; omega)
    obtain ⟨k, x, h2⟩ := run_jump (V := V) hv
      { l.foldl (sexec (cfgOf t ctx c V)) s with pc := s.pc + 4 * l.length }
      (by show JumpAt t c (s.pc + 4 * l.length) _; rw [hpc]; exact hj)
      (by show c.halt < s.pc + 4 * l.length; omega) (hp.lt hs') (hp.mod s')
    exact ⟨l.length + (k + 1), x, by rw [LTS.run_add_ok h1']; exact h2, fun e => by omega⟩
  | true =>
    -- the successor lies next
    obtain ⟨hnn, hits⟩ := its_get (t := t) (ctx := ctx) (c := c) hi
    have hlen : ((its t ctx c f).getD n []).length = l.length := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hnn, hits, he]
      simp [sq, Emit.seq, Emit.tail, hft]
    have hfall := nodeAddr_fall (t := t) (ctx := ctx) (c := c) bf hft
    rw [hlen] at hfall
    have hlt := hp.lt hs'
    have h1' := h1 (by show s.pc + 4 * l.length < 2 ^ t.xlen; rw [hpc]; omega)
      (fun j hj => by show s.pc + 4 * j ≠ c.halt; omega)
    refine ⟨l.length, (l.foldl (sexec (cfgOf t ctx c V)) s).get Emit.t4, ?_, fun _ => rfl⟩
    rw [h1', hpc, ← hfall]
    congr 1
    exact (set_t4_self _).symm

end Node

end safecc.Compiler.EmitProof
