-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Elf

/-!
# Segments without the zeros at their end

The memory of a segment may be longer than its bytes in the file: the bytes after them
are zero (System V ABI, "Program Header", `p_filesz` and `p_memsz`; `Elf.Segment.byte?`).
So the zeros at the end of a segment need no place in the file. `chop` makes several
segments of one memory, each of its bytes up to the last one that is not zero, from the
places where it is to be cut (`cutsOf`): each cut is at a page, so that no two segments
share one. The segments together hold the memory wherever the cuts are (`chop_byte`), so
that the choice of the cuts is not part of any theorem.
-/

namespace safecc.Compiler.Emit

open safecc.Rv

/-- The bytes `l` without the zeros at the end. -/
def trimZeros (l : List UInt8) : List UInt8 := (l.reverse.dropWhile (· == 0)).reverse

theorem trimZeros_getD (l : List UInt8) (i : Nat) : (trimZeros l).getD i 0 = l.getD i 0 := by
  have h : l = trimZeros l ++ (l.reverse.takeWhile (· == 0)).reverse := by
    unfold trimZeros
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  conv => rhs; rw [h]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < (trimZeros l).length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega)]
    rcases hj : (l.reverse.takeWhile (· == 0)).reverse[i - (trimZeros l).length]? with _ | b
    · rfl
    · have hb := List.mem_of_getElem? hj
      rw [List.mem_reverse] at hb
      have := List.all_eq_true.1 List.all_takeWhile _ hb
      simp only [beq_iff_eq] at this
      rw [this]; rfl

/-- The writable segments of the memory of `n` bytes from the address `va` on that begins with
the bytes `l` and is zero after them, cut at the distances `cs`, each from the one before, where
these are pages. -/
def chop : Nat → List UInt8 → Nat → List Nat → List Elf.Segment
  | va, l, n, [] => [{ vaddr := va, data := trimZeros l, memsz := n, flags := 6 }]
  | va, l, n, c :: cs =>
    if 0 < c ∧ c % Elf.page = 0 ∧ c ≤ n then
      { vaddr := va, data := trimZeros (l.take c), memsz := c, flags := 6 } :: chop (va + c) (l.drop c) (n - c) cs
    else chop va l n cs

/-- Where to cut the bytes `l` for `chop`: at the page of a byte that is not zero and comes after
`gap` zeros or more. `z` is the number of zeros before the bytes, `i` their place, and `last` that of
the last cut. -/
def cutsAt (gap : Nat) : List UInt8 → Nat → Nat → Nat → List Nat
  | [], _, _, _ => []
  | b :: l, z, i, last =>
    if b == 0 then cutsAt gap l (z + 1) (i + 1) last
    else if gap ≤ z then
      let p := i / Elf.page * Elf.page
      (p - last) :: cutsAt gap l 0 (i + 1) p
    else cutsAt gap l 0 (i + 1) last

/-- The cuts for `chop` after 64 pages of zeros or more, but no more than 64 of them, as a loader
may take a small number of segments only. -/
def cutsOf (l : List UInt8) : List Nat := (cutsAt (64 * Elf.page) l 0 0 0).take 64

/-- The segments lie in the memory, and may be written and not executed. -/
theorem chop_seg : ∀ (cs : List Nat) (va : Nat) (l : List UInt8) (n : Nat), ∀ s ∈ chop va l n cs,
    s.flags = 6 ∧ va ≤ s.vaddr ∧ s.vaddr + s.memsz ≤ va + n
  | [], va, l, n, s, h => by
    simp only [chop, List.mem_singleton] at h
    subst h; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | c :: cs, va, l, n, s, h => by
    unfold chop at h
    split at h
    · rename_i hc
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨rfl, Nat.le_refl _, by show va + c ≤ va + n; omega⟩
      · obtain ⟨h1, h2, h3⟩ := chop_seg cs _ _ _ s h
        exact ⟨h1, by omega, by omega⟩
    · exact chop_seg cs va l n s h

/-- The segments hold nothing outside the memory. -/
theorem chop_out {cs : List Nat} {va : Nat} {l : List UInt8} {n a : Nat} (h : a < va ∨ va + n ≤ a) :
    (chop va l n cs).findSome? (·.byte? a) = none := by
  rw [List.findSome?_eq_none_iff]
  intro s hs
  obtain ⟨-, h1, h2⟩ := chop_seg cs va l n s hs
  unfold Elf.Segment.byte?
  rw [ite_eq_right (by omega)]

/-- **The segments hold the memory** (`chop`), wherever it is cut. -/
theorem chop_byte : ∀ (cs : List Nat) (va : Nat) (l : List UInt8) (n a : Nat), va ≤ a → a < va + n →
    (chop va l n cs).findSome? (·.byte? a) = some (l.getD (a - va) 0)
  | [], va, l, n, a, h1, h2 => by
    simp only [chop, List.findSome?, Elf.Segment.byte?, h1, h2, and_self, ↓reduceIte, trimZeros_getD]
  | c :: cs, va, l, n, a, h1, h2 => by
    unfold chop
    split
    · rename_i hc
      rw [List.findSome?_cons]
      by_cases ha : a < va + c
      · simp only [Elf.Segment.byte?, h1, ha, and_self, ↓reduceIte, trimZeros_getD]
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
      · have hn : Elf.Segment.byte? { vaddr := va, data := trimZeros (l.take c), memsz := c, flags := 6 } a = none := by
          simp only [Elf.Segment.byte?, ha, and_false, ↓reduceIte]
        rw [hn]
        dsimp only
        rw [chop_byte cs (va + c) (l.drop c) (n - c) a (by omega) (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
          show c + (a - (va + c)) = a - va by omega]
    · exact chop_byte cs va l n a h1 h2

/-- Each address of the memory is in one of the segments. -/
theorem chop_has {cs : List Nat} {va : Nat} {l : List UInt8} {n a : Nat} (h1 : va ≤ a) (h2 : a < va + n) :
    ∃ s ∈ chop va l n cs, s.has a := by
  obtain ⟨s, hs, hb⟩ := List.exists_of_findSome?_eq_some (chop_byte cs va l n a h1 h2)
  refine ⟨s, hs, ?_⟩
  unfold Elf.Segment.byte? at hb
  split at hb
  · assumption
  · cases hb

end safecc.Compiler.Emit
