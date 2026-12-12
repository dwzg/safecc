-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitRel

/-!
# Pass 10, emit: running a node

The machine runs a node's straight-line instructions and then its jump to
the successor (`run_node`), and the relation survives what those
instructions change: registers the program does not see, its own
registers set to what the source computes (`RG.set`), memory written below
the return addresses as the source writes it (`MR.write`, `SK.write`).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx)
open Rv (Instr Reg State Config)
open Emit (items nodeOff Linked reg owned fixed jmp)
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

theorem nodeOff_mod (its : Array (List Emit.Item)) (n : Nat) : nodeOff its n % 4 = 0 := by
  unfold nodeOff; omega

theorem Placed.mod {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf) (n : Nat) :
    nodeAddr t ctx f bf n % 4 = 0 := by
  have := nodeOff_mod (its t ctx f) n
  have := hp.1
  unfold nodeAddr; omega

theorem Placed.pos {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf) (n : Nat) :
    c.halt < nodeAddr t ctx f bf n := by
  have := hp.2.1
  unfold nodeAddr; omega

theorem Placed.lt {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf) {n : Nat}
    (hn : n < f.body.code.size) : nodeAddr t ctx f bf n < 2 ^ t.xlen :=
  hp.2.2.1 n (by simp [its, items]; omega)

theorem its_get {f : Stk.FunDef} {n : Nat} {i : Stk.Instr} (hi : f.body.code[n]? = some i) :
    ∃ hn : n < (its t ctx f).size,
      (its t ctx f)[n] = Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) f.ret i := by
  have hn : n < f.body.code.size := (Array.getElem?_eq_some_iff.1 hi).1
  have he : f.body.code[n] = i := by
    have := Array.getElem?_eq_getElem hn
    rw [this] at hi; cases hi; rfl
  refine ⟨by simp [its, items]; exact hn, ?_⟩
  simp [its, items, he]

/-- The items of node `n`, as straight-line instructions `l` and the rest. -/
theorem placed_items (hv : Valid t c) {f : Stk.FunDef} {bf n : Nat} {i : Stk.Instr}
    (hp : Placed t ctx c f bf) (hi : f.body.code[n]? = some i) {l : List Instr}
    {rest : List Emit.Item}
    (he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) f.ret i = l.map fixed ++ rest) :
    EmitProof.At (cfgOf t ctx c V) (nodeAddr t ctx f bf n) l ∧
    ∀ j (hj : j < rest.length),
      c.code (nodeAddr t ctx f bf n + 4 * (l.length + j)) =
        some (rest[j] (nodeAddr t ctx f bf) (nodeAddr t ctx f bf n + 4 * (l.length + j))) ∧
      nodeAddr t ctx f bf n + 4 * (l.length + j) + 4 < 2 ^ t.xlen := by
  obtain ⟨hn, hits⟩ := its_get (ctx := ctx) (t := t) hi
  have hc := hp.2.2.2 n hn
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < (its t ctx f)[n].length := by rw [hits, he]; simp; omega
    have := (hc j hj').1
    have hget : (its t ctx f)[n][j] = fixed l[j] := by
      simp only [hits, he]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    rw [hget] at this
    exact ⟨this, hv _ _ this⟩
  · have hj' : l.length + j < (its t ctx f)[n].length := by rw [hits, he]; simp; omega
    have := hc (l.length + j) hj'
    have hget : (its t ctx f)[n][l.length + j] = rest[j] := by
      simp only [hits, he]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hget] at this
    exact this

/-- The jump at the end of a node. -/
theorem run_jmp (hv : Valid t c) {s : State} {f : Stk.FunDef} {bf s' : Nat}
    (hp : Placed t ctx c f bf) (hs' : s' < f.body.code.size)
    (hc : c.code s.pc = some (jmp s' (nodeAddr t ctx f bf) s.pc)) (hpc : c.halt < s.pc) :
    (Rv.lts (cfgOf t ctx c V)).run 1 s = .ok { s with pc := nodeAddr t ctx f bf s' } := by
  refine run_one (cfgOf t ctx c V) (by simp [cfgOf]; omega) hc (hv _ _ hc) ?_
  simp only [Rv.exec, jmp, cfgOf, Rv.jumpTo]
  have hlt := hp.lt hs'
  have h4 := hp.mod s'
  rw [show (s.pc : Int) + ((nodeAddr t ctx f bf s' : Int) - s.pc) = (nodeAddr t ctx f bf s' : Nat) by
    omega]
  simp only [trunc_nat hlt, h4, ↓reduceIte]
  rfl

/-- A node of straight-line instructions `l` and a jump to `s'`. -/
theorem run_node (hv : Valid t c) {s : State} {f : Stk.FunDef} {bf n s' : Nat}
    {i : Stk.Instr} (hp : Placed t ctx c f bf) (hi : f.body.code[n]? = some i) {l : List Instr}
    (he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) f.ret i = l.map fixed ++ [jmp s'])
    (hs' : s' < f.body.code.size) (hl : ∀ x ∈ l, simple x = true)
    (hr : Clean (cfgOf t ctx c V) s l) (hpc : s.pc = nodeAddr t ctx f bf n) :
    (Rv.lts (cfgOf t ctx c V)).run (l.length + 1) s =
      .ok { l.foldl (sexec (cfgOf t ctx c V)) s with pc := nodeAddr t ctx f bf s' } := by
  obtain ⟨hat, hrest⟩ := placed_items hv hp hi he
  obtain ⟨hj, hjx⟩ := hrest 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hj hjx
  have h1 := run_seq (cfgOf t ctx c V) l s (by rw [hpc]; exact hat) hl hr
    (by show s.pc + 4 * l.length < 2 ^ t.xlen; rw [hpc]; omega)
    (by show c.halt < s.pc; rw [hpc]; exact hp.pos n)
  rw [LTS.run_add_ok h1]
  have h2 := run_jmp (V := V) hv (s := { l.foldl (sexec (cfgOf t ctx c V)) s with pc := s.pc + 4 * l.length })
    hp hs' (by show c.code (s.pc + 4 * l.length) = _; rw [hpc]; exact hj)
    (by show c.halt < s.pc + 4 * l.length; have := hp.pos n; omega)
  rw [h2]

end Node

end safecc.Compiler.EmitProof
