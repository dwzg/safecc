-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackAct

/-!
# Pass 8: layouts and translated code

What the proof of pass 8 uses of the layout check (`Stack.check`) and of
the translation (`Stack.trBody`): the entry's layout, the successors'
layouts, that no instruction mentions the stack pointer, and which
instruction lies at each node of the translated body.
-/

namespace safecc.Compiler.StackProof

open safecc.C (Ident CType)
open Sel (Op Instr Graph)
open Stack (Lay)

variable (sz : CType → Nat)

/-! ## The check -/

theorem check_entry {g : Graph} {ps : List (Ident × CType)} {lay : Array (Option Lay)}
    (h : Stack.check sz g ps lay = true) : lay[g.entry]?.join = some (Stack.entryLay sz ps) := by
  simp only [Stack.check, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem check_succ {g : Graph} {ps : List (Ident × CType)} {lay : Array (Option Lay)}
    (h : Stack.check sz g ps lay = true) {n : Nat} {L : Lay} {i : Instr}
    (hL : lay[n]?.join = some L) (hi : g.code[n]? = some i) :
    ∀ e ∈ Stack.succs sz L i, lay[e.1]?.join = some e.2 := by
  simp only [Stack.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hn : n < g.code.size := (Array.getElem?_eq_some_iff.1 hi).1
  have := h.1.2 n hn
  rw [hL, hi] at this
  simpa using this

theorem check_sp {g : Graph} {ps : List (Ident × CType)} {lay : Array (Option Lay)}
    (h : Stack.check sz g ps lay = true) {n : Nat} {i : Instr} (hi : g.code[n]? = some i) :
    ∀ t ∈ Allocate.Instr.temps i, t ≠ Stk.sp := by
  simp only [Stack.check, Bool.and_eq_true, Array.all_eq_true] at h
  obtain ⟨hn, e⟩ := Array.getElem?_eq_some_iff.1 hi
  have := h.2 n hn
  rw [e] at this
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at this
  exact this.1

/-- An `exit` takes its status from `a0`. -/
theorem check_exit {g : Graph} {ps : List (Ident × CType)} {lay : Array (Option Lay)}
    (h : Stack.check sz g ps lay = true) {n : Nat} {t : Nat} (hi : g.code[n]? = some (.exit t)) :
    t = Abi.argReg 0 := by
  simp only [Stack.check, Bool.and_eq_true, Array.all_eq_true] at h
  obtain ⟨hn, e⟩ := Array.getElem?_eq_some_iff.1 hi
  have := h.2 n hn
  rw [e] at this
  simp only [beq_iff_eq] at this
  exact this.2

/-! ## The translated body -/

theorem trBody_size (ps : List (Ident × CType)) (g : Graph) :
    (Stack.trBody sz ps g).code.size =
      g.code.size + (Stack.prologue sz ps g.code.size g.entry).length := by
  simp [Stack.trBody]

theorem trBody_node (ps : List (Ident × CType)) (g : Graph) {n : Nat} {L : Lay} {i : Instr}
    (hL : (Stack.layouts sz g ps)[n]?.join = some L) (hi : g.code[n]? = some i) :
    (Stack.trBody sz ps g).code[n]? = some (Stack.trInstr sz L i) := by
  have hn : n < g.code.size := (Array.getElem?_eq_some_iff.1 hi).1
  simp only [Stack.trBody, List.getElem?_toArray]
  rw [List.getElem?_append_left (by simpa using hn)]
  simp [List.getElem?_map, List.getElem?_range hn, hL, hi]

theorem trBody_pro (ps : List (Ident × CType)) (g : Graph) (j : Nat) :
    (Stack.trBody sz ps g).code[g.code.size + j]? =
      (Stack.prologue sz ps g.code.size g.entry)[j]? := by
  simp only [Stack.trBody, List.getElem?_toArray]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem trBody_entry (ps : List (Ident × CType)) (g : Graph) :
    (Stack.trBody sz ps g).entry = g.code.size := rfl

end safecc.Compiler.StackProof
