-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Frame

/-!
# Pass 9, frames: the code

Where the translation of `safecc.Compiler.Frame` puts each instruction:
the expansion of source node `n` lies from target node `4 * n` on
(`code_at`), the prologue after the last (`code_entry`); and the bounds the
layout's folds give (`maxSlot_le`, `copyRoom_le`, `bufReach_le`).
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame

/-! ## Largest elements -/

theorem le_foldl_max {α : Type} (h : α → Nat) :
    ∀ (xs : List α) (n : Nat), n ≤ xs.foldl (fun n x => max n (h x)) n
  | [], n => Nat.le_refl n
  | x :: xs, n => Nat.le_trans (Nat.le_max_left n (h x)) (le_foldl_max h xs _)

theorem le_foldl_max_of_mem {α : Type} (h : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∀ n, h x ≤ xs.foldl (fun n x => max n (h x)) n
  | y :: ys, x, hx, n => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right n (h x)) (le_foldl_max h ys _)
    · exact le_foldl_max_of_mem h hx _

theorem le_afoldl_max_of_mem {α : Type} (h : α → Nat) {xs : Array α} {x : α} (hx : x ∈ xs)
    (n : Nat) : h x ≤ xs.foldl (fun n x => max n (h x)) n := by
  rw [← Array.foldl_toList]
  exact le_foldl_max_of_mem h (Array.mem_toList_iff.2 hx) n

/-- The slots an instruction names are among the function's. -/
theorem maxSlot_le {g : Graph} {n : Nat} {i : Instr} (h : g.code[n]? = some i) :
    Instr.maxSlot i ≤ nslots g :=
  le_afoldl_max_of_mem _ (Array.mem_of_getElem? h) 0

theorem lt_nslots {g : Graph} {n : Nat} {i : Instr} (h : g.code[n]? = some i) {l : Nat}
    (hl : l ∈ Instr.locs i) (h32 : 32 ≤ l) : l < 32 + nslots g := by
  have h1 := maxSlot_le h
  have h2 : l - 31 ≤ Instr.maxSlot i := le_foldl_max_of_mem (fun l => l - 31) hl 0
  omega

theorem copyRoom_le {g : Graph} {n : Nat} {i : Instr} (h : g.code[n]? = some i) :
    copyRoom i ≤ slotCopy g :=
  le_afoldl_max_of_mem _ (Array.mem_of_getElem? h) 0

theorem bufReach_le {g : Graph} {n : Nat} {i : Instr} (h : g.code[n]? = some i) :
    bufReach i ≤ bufEndF g :=
  le_afoldl_max_of_mem _ (Array.mem_of_getElem? h) 0

theorem slotCopy_le_room (w : Nat) {prog : Stk.Program} {f : Stk.FunDef} (hf : f ∈ prog.funs) :
    slotCopy f.body ≤ room w prog := by
  have := le_foldl_max_of_mem (fun f : Stk.FunDef => slotCopy f.body) hf w
  unfold room roundUp
  have h8 : ∀ x, x ≤ (x + 8 - 1) / 8 * 8 := fun x => by omega
  exact Nat.le_trans this (h8 _)

theorem w_le_room (w : Nat) (prog : Stk.Program) : w ≤ room w prog := by
  have := le_foldl_max (fun f : Stk.FunDef => slotCopy f.body) prog.funs w
  unfold room roundUp
  have h8 : ∀ x, x ≤ (x + 8 - 1) / 8 * 8 := fun x => by omega
  exact Nat.le_trans this (h8 _)

theorem bufEndF_le {prog : Stk.Program} {f : Stk.FunDef} (hf : f ∈ prog.funs) :
    bufEndF f.body ≤ bufEnd prog :=
  le_foldl_max_of_mem (fun f : Stk.FunDef => bufEndF f.body) hf 0

/-- A frame holds its slots and a word. -/
theorem slots_le_size (w r : Nat) (g : Graph) : nslots g * r + w ≤ frameSize w r g := by
  unfold frameSize roundUp
  omega

/-! ## The expansions -/

theorem loads_length (L : Lay) (o : Op) : (loads L o).length ≤ 2 := by
  unfold loads
  simp only [List.length_append, List.length_map]
  rcases slot1 o with _ | _ <;> rcases slot2 o with _ | _ <;> simp

theorem readLoc_length (L : Lay) (l x : Nat) : (readLoc L l x).1.length ≤ 1 := by
  unfold readLoc; split <;> simp

theorem place_length (L : Lay) (p : Place) (x : Nat) : (place L p x).1.length ≤ 1 := by
  unfold place
  split
  · exact readLoc_length L _ _
  · simp
  · simp

theorem trOp_length (L : Lay) (o : Op) (sn : Node) : (trOp L o sn).length ≤ 4 := by
  have := loads_length L o
  unfold trOp
  split
  · split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- An expansion takes at most four nodes. -/
theorem trInstr_length (L : Lay) (i : Instr) : (trInstr L i).length ≤ 4 := by
  cases i with
  | jump | alloc | unreachable | ldf | stf | exit => simp [trInstr]
  | op o s =>
    cases o with
    | mv d a => simp only [trInstr]; split <;> (try split) <;> simp
    | call d fty f args =>
      cases f with
      | tmp f =>
        have := readLoc_length L f t5
        simp only [trInstr, List.length_append, List.length_singleton]; omega
      | fn g => simp [trInstr]
    | _ => simp only [trInstr]; exact trOp_length L _ _
  | cond t =>
    have := readLoc_length L t t5
    simp only [trInstr, List.length_append, List.length_singleton]; omega
  | jumpTable t =>
    have := readLoc_length L t t5
    simp only [trInstr, List.length_append, List.length_singleton]; omega
  | ret n t =>
    cases t with
    | none => simp [trInstr]
    | some t =>
      have := readLoc_length L t t5
      simp only [trInstr, List.length_append, List.length_cons, List.length_nil]; omega
  | copy d src =>
    have := place_length L d t5
    have := place_length L src t6
    simp only [trInstr, List.length_append, List.length_singleton]; omega

/-- The expansion of node `n` from target node `4 * n` on. -/
theorem code_at (L : Lay) {g : Graph} {n : Nat} {i : Instr} (h : g.code[n]? = some i) {j : Nat}
    (hj : j < (trInstr L i).length) :
    (trBody L g).code[4 * n + j]? = some ((trInstr L i)[j] (4 * n + j + 1)) := by
  have hn : n < g.code.size := by
    rcases Nat.lt_or_ge n g.code.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at h; cases h
  have h4 := trInstr_length L i
  unfold trBody
  simp only [Array.getElem?_map, List.getElem?_toArray]
  rw [List.getElem?_range (by omega)]
  simp only [Option.map_some, show 4 * n + j < 4 * g.code.size by omega, ↓reduceIte,
    show (4 * n + j) / 4 = n by omega, show (4 * n + j) % 4 = j by omega, h,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- The prologue, at the translated entry. -/
theorem code_entry (L : Lay) (g : Graph) :
    (trBody L g).code[(trBody L g).entry]? =
      some (.op (.alui .add Stk.tp Stk.tp L.size) (node g.entry)) := by
  unfold trBody
  simp only [Array.getElem?_map, List.getElem?_toArray]
  rw [List.getElem?_range (by omega)]
  simp

end safecc.Compiler.FrameProof
