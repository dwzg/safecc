-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Emit
import safecc.Rv.Elf

/-!
# The executable of a linked program

The ELF executable (`safecc.Rv.Elf`) of a program that pass 10 linked
(`Emit.linkProgram`): three loadable segments that hold the start state of
the machine of `Emit.runProgram` (`Emit.initState`), and start-up code.

* **The stack** (read and write), from `lo` up to the page of the stack
  pointer: zeros, where the automatic objects whose address is taken lie.
* **The objects** (read, write and execute), from that page: the bytes of
  the objects up to `top`, with each function's trampoline, then zeros up
  to the text: the compiler's buffers, the frames and the return addresses.
  The trampolines lie among the objects, so this segment is executable;
  the proof shows the code never stores into them (`Emit.funsClear`,
  `EmitProof.emit_correct_fetch`).
* **The text** (read and execute), from `TB`: the code, then the start-up
  code, the entry point.

The start-up code (`startCode`) sets the stack pointer, `gp` and `tp` as
`initState` does, calls `main` with `jalr`, and passes its result to the
Linux system call `exit` (number 93 on RISC-V, with the exit status in
`a0`), so that the executable runs under Linux or `qemu-riscv64`. It is
not part of the proved machine, which starts at `main` with `ra` 0 and
stops when `pc` reaches 0; `ra` is the one register the proved code does
not keep (`EmitRel`), so `main` returns to the start-up code instead.

`elfImage_mem` proves that, from `lo` to the end of the code, the loaded
image holds exactly the bytes of `initState`.
-/

namespace safecc.Compiler.Emit

open safecc.Rv

/-- `a7`, the register of the system call number. -/
def a7 : Reg := 17

/-- The start-up code: set `sp`, `gp` and `tp`, call `main` at `pc`, and
exit with its result (Linux system call 93, `ecall`, encoded as 0x73). -/
def startCode (X : Nat) (sp gp tp pc : Nat) : List UInt8 :=
  (li X (reg Stk.sp) sp ++ li X (reg Stk.gp) gp ++ li X (reg Stk.tp) tp ++ li X ra pc ++
    [Instr.jalr ra ra 0] ++ li X a7 93).flatMap Instr.bytes ++ [0x73, 0, 0, 0]

/-- The executable of linked code `c` with start-up memory `m`, the
objects below `top`, the frames from `FB` and `main` at `pc`, with the
stack from `lo`. Fails unless the objects and the trampolines lie between
the page of the stack pointer and `top`, `lo` is a page at or below it,
and the text starts on a page above `top`. -/
def elfImage (t : safecc.Target) (m : safecc.C.Mem) (c : Linked) (top FB pc lo : Nat) :
    Except String Elf.Image :=
  let q := safecc.C.Placement.sp top m.slots
  let qp := q / Elf.page * Elf.page
  if lo ≤ qp && lo % Elf.page == 0 && qp ≤ top && top ≤ c.TB && c.TB % Elf.page == 0 &&
      m.allocs.all (fun x => !(x.live && x.kind == .object) || (qp ≤ x.base && x.base + x.size ≤ top)) &&
      c.tramps.all (fun p => qp ≤ p.1 && p.1 + 4 ≤ top) then
    .ok { xlen := t.xlen, entry := c.TB + 4 * c.text.length,
          segs := [
            { vaddr := lo, data := [], memsz := qp - lo, flags := 6 },
            { vaddr := qp,
              data := (List.range (top - qp)).map fun k => loadCode c.code (Raw.byteAt m) (qp + k),
              memsz := c.TB - qp, flags := 7 },
            { vaddr := c.TB, data := c.text.flatMap Instr.bytes ++ startCode t.xlen q top FB pc,
              memsz := 4 * c.text.length + (startCode t.xlen q top FB pc).length, flags := 5 }] }
  else .error "elf: the objects, the stack and the text do not lie apart"

/-- The file of the executable (`elfImage`, `Elf.file`). -/
def elfFile (t : safecc.Target) (m : safecc.C.Mem) (c : Linked) (top FB pc lo : Nat) :
    Except String (List UInt8) := do
  Elf.file (← elfImage t m c top FB pc lo)

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp [List.lookup] at h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      cases h
      have : a = x := by simpa using hx
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem flatMap_bytes : ∀ (l : List Instr) (k : Nat), k < 4 * l.length →
    (l.flatMap Instr.bytes)[k]? = l[k / 4]?.bind fun i => i.bytes[k % 4]?
  | [], k, h => by simp at h
  | i :: l, k, h => by
    have hl : i.bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
    rw [List.flatMap_cons]
    by_cases hk : k < 4
    · rw [List.getElem?_append_left (by omega)]
      simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · rw [List.getElem?_append_right (by omega), hl,
        flatMap_bytes l (k - 4) (by simp at h; omega)]
      have h1 : k / 4 = (k - 4) / 4 + 1 := by omega
      have h2 : k % 4 = (k - 4) % 4 := by omega
      rw [h1, h2]; simp

theorem length_flatMap_bytes : ∀ l : List Instr, (l.flatMap Instr.bytes).length = 4 * l.length
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, List.length_append, show i.bytes.length = 4 from safecc.C.Mem.leBytes_length _ _,
      length_flatMap_bytes l, List.length_cons]
    omega

/-- The loaded executable holds the start state's memory from `lo` to the
end of the code. -/
theorem elfImage_mem {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) {a : Nat} (h1 : lo ≤ a)
    (h2 : a < c.TB + 4 * c.text.length) :
    img.mem a = some ((initState m c top FB pc).mem a) := by
  unfold elfImage at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨hlo, hlp⟩, hqt⟩, htop⟩, htb⟩, hobj⟩, htr⟩ := hc
    generalize hq : safecc.C.Placement.sp top m.slots / Elf.page * Elf.page = qp at *
    have htb4 : c.TB % 4 = 0 := by unfold Elf.page at htb; omega
    -- the bytes of objects and trampolines lie in `[qp, top)`
    have hzero : ∀ y, (y < qp ∨ top ≤ y) → Raw.byteAt m y = 0 := by
      intro y hy
      unfold Raw.byteAt
      split
      · rename_i x hx
        have hp := List.find?_some hx
        have hm := hobj x (List.mem_of_find?_eq_some hx)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨⟨hl, hk⟩, hb1⟩, hb2⟩ := hp
        rcases hm with hm | hm
        · simp [hl, hk] at hm
        · omega
      · rfl
    have hnone : ∀ y, y < c.TB → (y < qp ∨ top < y + 4) →
        c.code y = none := by
      intro y hy hy'
      simp only [Linked.code, show ¬ c.TB ≤ y by omega, ↓reduceIte]
      cases hl : c.tramps.lookup y with
      | none => rfl
      | some i =>
        have := htr _ (lookup_mem hl)
        omega
    simp only [initState, loadCode]
    show _ = some (match c.code (a / 4 * 4) with
      | some i => i.bytes.getD (a % 4) 0 | none => Raw.byteAt m a)
    by_cases ha : a < qp
    · rw [hnone _ (by omega) (Or.inl (by omega)), hzero a (Or.inl ha)]
      simp [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, show a < lo + (qp - lo) by omega, h1]
    by_cases hb : a < top
    · simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, show ¬ a < lo + (qp - lo) by omega,
        and_false, ↓reduceIte, show qp ≤ a by omega, show a < qp + (c.TB - qp) by omega, and_self]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, show qp + (a - qp) = a by omega]
      rfl
    by_cases hc : a < c.TB
    · rw [hnone _ (by omega) (Or.inr (by omega)), hzero a (Or.inr (by omega))]
      simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, show ¬ a < lo + (qp - lo) by omega,
        and_false, ↓reduceIte, show qp ≤ a by omega, show a < qp + (c.TB - qp) by omega, and_self]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
    · have hk : a - c.TB < 4 * c.text.length := by omega
      have hcode : c.code (a / 4 * 4) = c.text[(a - c.TB) / 4]? := by
        simp only [Linked.code, show c.TB ≤ a / 4 * 4 by omega, show (a / 4 * 4 - c.TB) % 4 = 0 by omega,
          ↓reduceIte, show (a / 4 * 4 - c.TB) / 4 = (a - c.TB) / 4 by omega]
      simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, show ¬ a < lo + (qp - lo) by omega,
        and_false, ↓reduceIte, show ¬ a < qp + (c.TB - qp) by omega, show c.TB ≤ a by omega,
        show a < c.TB + (4 * c.text.length + (startCode t.xlen (safecc.C.Placement.sp top m.slots)
          top FB pc).length) by omega, and_self]
      rw [hcode, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_flatMap_bytes]; exact hk),
        flatMap_bytes _ _ hk, show (a - c.TB) % 4 = a % 4 by omega]
      have hi : (a - c.TB) / 4 < c.text.length := by omega
      rw [List.getElem?_eq_getElem hi]
      simp [List.getD_eq_getElem?_getD]
  · cases h

/-- The executable's entry point is the start-up code, after the text. -/
theorem elfImage_entry {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) :
    img.entry = c.TB + 4 * c.text.length := by
  unfold elfImage at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

/-- A file `elfFile` produced reads as an image that holds the start
state's memory from `lo` to the end of the code. -/
theorem elfFile_spec {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {f : List UInt8} (h : elfFile t m c top FB pc lo = .ok f) :
    ∃ img, Elf.parse f = some img ∧ img.xlen = t.xlen ∧ img.entry = c.TB + 4 * c.text.length ∧
      ∀ a, lo ≤ a → a < c.TB + 4 * c.text.length →
        img.mem a = some ((initState m c top FB pc).mem a) := by
  unfold elfFile at h
  cases hi : elfImage t m c top FB pc lo with
  | error e => rw [hi] at h; cases h
  | ok img =>
    rw [hi] at h
    refine ⟨img, Elf.parse_file h, ?_, elfImage_entry hi, fun a h1 h2 => elfImage_mem hi h1 h2⟩
    unfold elfImage at hi
    dsimp only at hi
    split at hi
    · cases hi; rfl
    · cases hi

end safecc.Compiler.Emit
