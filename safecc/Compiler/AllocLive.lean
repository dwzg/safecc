-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Allocate

/-!
# Pass 5: what the check guarantees

The facts the simulation proof of pass 5 (`safecc.Compiler.AllocProof`)
takes from `Allocate.check`, stated without bit masks:

* `live_use`, `live_succ`: the liveness sets satisfy the liveness
  inequalities, so a temporary an instruction reads is live before it, and
  a temporary live at a successor and not written is live before it;
* `write_ok`: a temporary live after an instruction that writes `d` is `d`,
  the source of a move into `d`, or in another location than `d`;
* `call_ok`: a temporary other than the result live after a call is in a
  callee-saved register or a stack slot.
-/

namespace safecc.Compiler.Allocate

open Flat (Temp)
open Sel (Op Instr Graph)
open Loc (Loc)
open safecc.C (CType)

/-! ## Sets of temporaries -/

namespace TSet

theorem mem_or (a b : TSet) (t : Temp) : mem (a ||| b) t = (mem a t || mem b t) :=
  Nat.testBit_or a b t

theorem mem_single (u t : Temp) : mem (single u) t = decide (u = t) := by
  simp only [mem, single, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem mem_zero (t : Temp) : mem 0 t = false := Nat.zero_testBit t

theorem mem_ofList_foldl (l : List Temp) (s : TSet) (t : Temp) :
    mem (l.foldl (fun s t => s ||| single t) s) t = (mem s t || l.contains t) := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil, List.contains_nil, Bool.or_false]
  | cons u l ih =>
    simp only [List.foldl_cons, ih, mem_or, mem_single, List.contains_cons]
    cases mem s t <;> cases List.contains l t <;> by_cases h : u = t <;>
      simp [h] <;> exact fun e => h e.symm

theorem mem_ofList (l : List Temp) (t : Temp) : mem (ofList l) t = l.contains t := by
  simp [ofList, mem_ofList_foldl, mem_zero]

theorem mem_erase (s : TSet) (u t : Temp) : mem (erase s u) t = (mem s t && !decide (u = t)) := by
  simp only [mem, erase, Nat.testBit_xor, Nat.testBit_and]
  have := mem_single u t
  simp only [mem] at this
  rw [this]
  cases s.testBit t <;> cases decide (u = t) <;> rfl

theorem mem_eraseOpt (s : TSet) (d : Option Temp) (t : Temp) (h : mem (eraseOpt s d) t) :
    mem s t ∧ d ≠ some t := by
  cases d with
  | none => exact ⟨h, fun e => nomatch e⟩
  | some u =>
    simp only [eraseOpt, mem_erase, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    exact ⟨h.1, fun e => h.2 (Option.some.inj e)⟩

theorem mem_eraseOpt_of (s : TSet) (d : Option Temp) (t : Temp) (h : mem s t)
    (hd : d ≠ some t) : mem (eraseOpt s d) t := by
  cases d with
  | none => exact h
  | some u =>
    simp only [eraseOpt, mem_erase, h, Bool.true_and, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact fun e => hd (congrArg some e)

theorem subset_mem {a b : TSet} (h : subset a b) {t : Temp} (ht : mem a t) : mem b t := by
  simp only [subset, beq_iff_eq] at h
  rw [← h, mem_or, ht, Bool.true_or]

theorem mem_elemsFrom (fuel : Nat) : ∀ (base s t : Nat),
    s.testBit t = true → t < 64 * fuel → base + t ∈ elemsFrom base fuel s := by
  induction fuel with
  | zero => intro base s t _ ht; omega
  | succ fuel ih =>
    intro base s t h ht
    have hs : s ≠ 0 := fun e => by
      subst e; simp at h
    simp only [elemsFrom, hs, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_range]
    by_cases h64 : t < 64
    · refine .inl ⟨t, ⟨h64, ?_⟩, rfl⟩
      rw [Nat.testBit_mod_two_pow]
      simp [h64, h]
    · refine .inr ?_
      have ht' : 64 + (t - 64) = t := by omega
      have hb : (s >>> 64).testBit (t - 64) = true := by
        rw [Nat.testBit_shiftRight, ht']; exact h
      have := ih (base + 64) (s >>> 64) (t - 64) hb (by omega)
      have e : base + 64 + (t - 64) = base + t := by omega
      rw [e] at this
      exact this

theorem mem_elems {s : TSet} {t : Temp} (h : mem s t) : t ∈ elems s := by
  have h2 := Nat.ge_two_pow_of_testBit h
  have hs : s ≠ 0 := fun e => by
    subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.two_pow_pos t) h2)
  have hl : t ≤ s.log2 := (Nat.le_log2 hs).2 h2
  have hlt : t < 64 * (s.log2 / 64 + 1) := Nat.lt_of_le_of_lt hl (by omega)
  have := mem_elemsFrom (s.log2 / 64 + 1) 0 s t h hlt
  rw [Nat.zero_add] at this
  exact this

end TSet

/-! ## Liveness -/

theorem mem_liveOut_foldl (live : Array TSet) (l : List Nat) (s : TSet) (t : Temp)
    (h : TSet.mem (l.foldl (fun acc s => acc ||| live.getD s 0) s) t) :
    TSet.mem s t ∨ ∃ n ∈ l, TSet.mem (live.getD n 0) t := by
  induction l generalizing s with
  | nil => exact .inl h
  | cons n l ih =>
    rcases ih _ h with h | ⟨k, hk, h⟩
    · rw [TSet.mem_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr ⟨n, List.mem_cons_self, h⟩
    · exact .inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem mem_liveOut_foldl_of (live : Array TSet) (l : List Nat) (s : TSet) (t : Temp)
    (h : TSet.mem s t ∨ ∃ n ∈ l, TSet.mem (live.getD n 0) t) :
    TSet.mem (l.foldl (fun acc s => acc ||| live.getD s 0) s) t := by
  induction l generalizing s with
  | nil =>
    rcases h with h | ⟨n, hn, _⟩
    · exact h
    · cases hn
  | cons n l ih =>
    apply ih
    rcases h with h | ⟨k, hk, h⟩
    · exact .inl (by rw [TSet.mem_or, h, Bool.true_or])
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact .inl (by rw [TSet.mem_or, h, Bool.or_true])
      · exact .inr ⟨k, hk, h⟩

/-- A temporary live at a successor is live after the instruction. -/
theorem mem_liveOut {live : Array TSet} {i : Instr} {s : Nat} (hs : s ∈ Instr.succs i)
    {t : Temp} (h : TSet.mem (live.getD s 0) t) : TSet.mem (liveOut live i) t :=
  mem_liveOut_foldl_of live _ 0 t (.inr ⟨s, hs, h⟩)

/-- The liveness set of a node. -/
def liveAt (g : Graph) (n : Nat) : TSet := (liveness g).getD n 0

/-- The location of a temporary under the allocation of its function. -/
def phi (g : Graph) : Temp → Loc := locOf (allocate g)

theorem trBody_eq (g : Graph) : trBody g = rename (phi g) g := rfl

section
variable {g : Graph} (hc : check g (allocate g) = true)
include hc

theorem transfer_sub {n : Nat} {i : Instr} (hi : g.code[n]? = some i) {t : Temp}
    (ht : TSet.mem (transfer (liveness g) i) t) : TSet.mem (liveAt g n) t := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨hl, -⟩, -⟩ := hc
  simp only [liveOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨hn, hi'⟩ := Array.getElem?_eq_some_iff.1 hi
  have := hl.2 n hn
  rw [getElem!_pos g.code n hn, hi'] at this
  exact TSet.subset_mem this ht

/-- A temporary an instruction reads is live before it. -/
theorem live_use {n : Nat} {i : Instr} (hi : g.code[n]? = some i) {t : Temp}
    (ht : t ∈ Instr.uses i) : TSet.mem (liveAt g n) t :=
  transfer_sub hc hi (by
    simp only [transfer, TSet.mem_or, TSet.mem_ofList, Bool.or_eq_true]
    exact .inl (List.contains_iff_mem.2 ht))

/-- A temporary live after an instruction that does not write it is live
before it. -/
theorem live_out {n : Nat} {i : Instr} (hi : g.code[n]? = some i) {t : Temp}
    (ht : TSet.mem (liveOut (liveness g) i) t) (hd : Instr.dest i ≠ some t) :
    TSet.mem (liveAt g n) t :=
  transfer_sub hc hi (by
    simp only [transfer, TSet.mem_or, Bool.or_eq_true]
    exact .inr (TSet.mem_eraseOpt_of _ _ _ ht hd))

/-- A temporary live at a successor and not written is live before. -/
theorem live_succ {n : Nat} {i : Instr} (hi : g.code[n]? = some i) {s : Nat}
    (hs : s ∈ Instr.succs i) {t : Temp} (ht : TSet.mem (liveAt g s) t)
    (hd : Instr.dest i ≠ some t) : TSet.mem (liveAt g n) t :=
  live_out hc hi (mem_liveOut hs ht) hd

theorem node_ok {n : Nat} {i : Instr} (hi : g.code[n]? = some i) :
    nodeOk (phi g) (liveness g) i = true := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨-, hn⟩, -⟩ := hc
  obtain ⟨hn', hi'⟩ := Array.getElem?_eq_some_iff.1 hi
  rw [Array.all_eq_true] at hn
  have := hn n hn'
  rw [hi'] at this
  exact this

/-- Writing `d` keeps every other temporary live after the instruction,
except one moved into `d`. -/
theorem write_ok {n : Nat} {o : Op} {s : Nat} (hi : g.code[n]? = some (.op o s)) {d : Temp}
    (hd : o.dest = some d) {t : Temp} (ht : TSet.mem (liveAt g s) t) :
    t = d ∨ Op.isMoveFrom t o = true ∨ phi g t ≠ phi g d := by
  have h := node_ok hc hi
  simp only [nodeOk, hd, Bool.and_eq_true, List.all_eq_true] at h
  have hm : t ∈ TSet.elems (liveOut (liveness g) (.op o s)) :=
    TSet.mem_elems (mem_liveOut (List.mem_singleton_self s) ht)
  have := h.1 t hm
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Across a call, every temporary live after it but its result is in a
location that a call keeps. -/
theorem call_ok {n : Nat} {d : Temp} {fty : CType} {f : Flat.Callee} {args : List Temp} {s : Nat}
    (hi : g.code[n]? = some (.op (.call d fty f args) s)) {t : Temp}
    (ht : TSet.mem (liveAt g s) t) (hne : t ≠ d) :
    Loc.callerSaved (phi g t) = false ∧ phi g t ≠ phi g d := by
  have h := node_ok hc hi
  simp only [nodeOk, Op.dest, Bool.and_eq_true, List.all_eq_true] at h
  have hm : t ∈ TSet.elems (liveOut (liveness g) (.op (.call d fty f args) s)) :=
    TSet.mem_elems (mem_liveOut (List.mem_singleton_self s) ht)
  have h1 := h.1 t hm
  have h2 := h.2 t hm
  simp only [Op.isMoveFrom, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.false_eq_true,
    or_false, Bool.not_eq_true'] at h1 h2
  exact ⟨h2.resolve_left hne, h1.resolve_left hne⟩

end

end safecc.Compiler.Allocate
