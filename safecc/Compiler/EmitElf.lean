-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Emit
import safecc.Rv.Elf

/-!
# The executable of a linked program

The ELF executable (`safecc.Rv.Elf`) of a program that pass 10 linked
(`Emit.linkProgram`): four loadable segments that hold the start-up code
and the start state of the machine of `Emit.runProgram`
(`Emit.initState`).

* **The start-up code** (read and execute), which ends where `main`
  returns to (`Linked.halt`), below the stack: `Emit.startOf`, the entry
  point, and after it the exit code.
* **The stack** (read and write), from `lo` up to the page of the stack
  pointer: zeros, where the automatic objects whose address is taken lie.
* **The objects** (read and write), from that page: the bytes of the
  objects up to `top`, then zeros up to the code: the compiler's buffers,
  the frames and the return addresses. Objects defined `const` lie here
  too: that the program does not write them is what the C semantics
  excludes (§6.7.3p6), not the machine.
* **The code** (read and execute), from `CB`: the functions' trampolines
  and above them the text.

So no page is both writable and executable: each of the segments starts
on a page of its own but for the start-up code, which ends below the page
of the stack (`elfImage_wx`). And the machine fetches only from the
executable segments and writes only the others
(`safecc.Compiler.compile_wx`).

The start-up code sets the registers as `initState` has them and calls
`main` (`EmitProof.start_run`). `main` returns to the exit code
(`exitInstrs`), which passes its result to the Linux system call `exit`
(number 93 on RISC-V, with the exit status in `a0`), so that the
executable runs under Linux or `qemu-riscv64`. The machine of
`Linked.startCfg` stops where the exit code begins, with the exit status
in `a0`; the machine of `Linked.exitCfg` runs the exit code and stops at
its `ecall` (`EmitProof.exit_correct`). The system call itself is the
platform's.

`elfImage_mem` proves that, from `lo` to the end of the text, the loaded
image holds exactly the bytes of `initState`, and `elfImage_start` that it
holds the start-up code, and `elfImage_exit` the exit code.
`EmitProof.elf_correct` and `EmitProof.elf_exit_correct` join them to the
theorem of pass 10.
-/

namespace safecc.Compiler.Emit

open safecc.Rv

/-- The bytes of the exit code (`exitInstrs`), where `main` returns to. -/
def exitCode : List UInt8 := exitInstrs.flatMap Instr.bytes

/-- The executable of linked code `c` with start-up memory `m`, the
objects below `top`, the frames from `FB` and `main` at `pc`, with the
stack from `lo`. Fails unless the objects lie between the page of the
stack pointer and `top`, `lo` is a page at or below it, the code starts on
a page at or above `top` with the trampolines below the text, and the
start-up code, with valid instructions, and the exit code fit below
`lo`. -/
def elfImage (t : safecc.Target) (m : safecc.C.Mem) (c : Linked) (top FB pc lo : Nat) :
    Except String Elf.Image :=
  let q := safecc.C.Placement.sp top m.slots
  let qp := q / Elf.page * Elf.page
  let is := startOf t m top FB pc
  if 4 * is.length ≤ c.halt && c.halt + exitCode.length ≤ lo &&
      is.all (fun i => i.valid t.xlen) &&
      lo ≤ qp && lo % Elf.page == 0 && qp ≤ top && top ≤ c.CB && c.CB % Elf.page == 0 &&
      c.CB ≤ c.TB && c.TB % 4 == 0 &&
      m.allocs.all (fun x => !(x.live && x.kind == .object) || (qp ≤ x.base && x.base + x.size ≤ top)) &&
      c.tramps.all (fun p => c.CB ≤ p.1 && p.1 + 4 ≤ c.TB) then
    .ok { xlen := t.xlen, entry := c.halt - 4 * is.length,
          segs := [
            { vaddr := c.halt - 4 * is.length, data := is.flatMap Instr.bytes ++ exitCode,
              memsz := 4 * is.length + exitCode.length, flags := 5 },
            { vaddr := lo, data := [], memsz := qp - lo, flags := 6 },
            { vaddr := qp, data := (List.range (top - qp)).map fun k => Raw.byteAt m (qp + k),
              memsz := c.CB - qp, flags := 6 },
            { vaddr := c.CB,
              data := ((List.range (c.TB - c.CB)).map fun k => loadCode c.code (fun _ => 0) (c.CB + k)) ++
                c.text.flatMap Instr.bytes,
              memsz := (c.TB - c.CB) + 4 * c.text.length, flags := 5 }] }
  else .error "elf: the start-up code, the stack, the objects and the code do not lie apart"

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

/-- What `elfImage` checks, and the image it gives. -/
theorem elfImage_eq {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) :
    ∃ qp, qp = safecc.C.Placement.sp top m.slots / Elf.page * Elf.page ∧
      4 * (startOf t m top FB pc).length ≤ c.halt ∧ c.halt + exitCode.length ≤ lo ∧
      (∀ i ∈ startOf t m top FB pc, i.valid t.xlen = true) ∧
      lo ≤ qp ∧ lo % Elf.page = 0 ∧ qp ≤ top ∧ top ≤ c.CB ∧ c.CB % Elf.page = 0 ∧
      c.CB ≤ c.TB ∧ c.TB % 4 = 0 ∧
      (∀ x ∈ m.allocs, (x.live && x.kind == .object) = false ∨ (qp ≤ x.base ∧ x.base + x.size ≤ top)) ∧
      (∀ p ∈ c.tramps, c.CB ≤ p.1 ∧ p.1 + 4 ≤ c.TB) ∧
      img = { xlen := t.xlen, entry := c.halt - 4 * (startOf t m top FB pc).length,
              segs := [
                { vaddr := c.halt - 4 * (startOf t m top FB pc).length,
                  data := (startOf t m top FB pc).flatMap Instr.bytes ++ exitCode,
                  memsz := 4 * (startOf t m top FB pc).length + exitCode.length, flags := 5 },
                { vaddr := lo, data := [], memsz := qp - lo, flags := 6 },
                { vaddr := qp, data := (List.range (top - qp)).map fun k => Raw.byteAt m (qp + k),
                  memsz := c.CB - qp, flags := 6 },
                { vaddr := c.CB,
                  data := ((List.range (c.TB - c.CB)).map fun k =>
                    loadCode c.code (fun _ => 0) (c.CB + k)) ++ c.text.flatMap Instr.bytes,
                  memsz := (c.TB - c.CB) + 4 * c.text.length, flags := 5 }] } := by
  unfold elfImage at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
    exact ⟨_, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩
  · cases h

/-- The loaded executable holds the start state's memory from `lo` to the
end of the code. -/
theorem elfImage_mem {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) {a : Nat} (h1 : lo ≤ a)
    (h2 : a < c.TB + 4 * c.text.length) :
    img.mem a = some ((initState m c top FB pc).mem a) := by
  obtain ⟨qp, -, hsl, hse, -, hlo, hlp, hqt, htop, hcb, hct, htb4, hobj, htr, rfl⟩ := elfImage_eq h
  generalize startOf t m top FB pc = is at *
  have hst : ¬ a < c.halt - 4 * is.length + (4 * is.length + exitCode.length) := by omega
  have hcb4 : c.CB % 4 = 0 := by unfold Elf.page at hcb; omega
  -- the bytes of objects lie in `[qp, top)`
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
  -- there is no code below `CB`
  have hnone : ∀ y, y < c.CB → c.code y = none := by
    intro y hy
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
  · rw [hnone _ (by omega), hzero a (Or.inl ha)]
    simp [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, show a < lo + (qp - lo) by omega, h1, hst]
  by_cases hb : a < c.CB
  · rw [hnone _ (by omega)]
    simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, hst, show ¬ a < lo + (qp - lo) by omega,
      and_false, ↓reduceIte, show qp ≤ a by omega, show a < qp + (c.CB - qp) by omega, and_self]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases htp : a < top
    · rw [List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, show qp + (a - qp) = a by omega]
    · rw [List.getElem?_eq_none (by simp; omega), hzero a (Or.inr (by omega))]
      rfl
  simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?, hst, show ¬ a < lo + (qp - lo) by omega,
    and_false, ↓reduceIte, show ¬ a < qp + (c.CB - qp) by omega, show c.CB ≤ a by omega,
    show a < c.CB + (c.TB - c.CB + 4 * c.text.length) by omega, and_self]
  by_cases hc : a < c.TB
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, show c.CB + (a - c.CB) = a by omega]
    cases hl : c.code (a / 4 * 4) with
    | none => simp only [hzero a (Or.inr (by omega))]
    | some i => rfl
  · have hk : a - c.TB < 4 * c.text.length := by omega
    have hcode : c.code (a / 4 * 4) = c.text[(a - c.TB) / 4]? := by
      simp only [Linked.code, show c.TB ≤ a / 4 * 4 by omega, show (a / 4 * 4 - c.TB) % 4 = 0 by omega,
        ↓reduceIte, show (a / 4 * 4 - c.TB) / 4 = (a - c.TB) / 4 by omega]
    rw [hcode, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.length_map, List.length_range, show a - c.CB - (c.TB - c.CB) = a - c.TB by omega,
      flatMap_bytes _ _ hk, show (a - c.TB) % 4 = a % 4 by omega]
    have hi : (a - c.TB) / 4 < c.text.length := by omega
    rw [List.getElem?_eq_getElem hi]
    simp [List.getD_eq_getElem?_getD]

/-- The executable's entry point is the start-up code, which has valid
instructions and ends where `main` returns to; the exit code after it
ends at or below `lo`. -/
theorem elfImage_entry {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) :
    img.xlen = t.xlen ∧ img.entry = c.halt - 4 * (startOf t m top FB pc).length ∧
      4 * (startOf t m top FB pc).length ≤ c.halt ∧ c.halt ≤ lo ∧
      ∀ i ∈ startOf t m top FB pc, i.valid t.xlen = true := by
  obtain ⟨_, -, h1, h2, h3, -, -, -, -, -, -, -, -, -, rfl⟩ := elfImage_eq h
  exact ⟨rfl, rfl, h1, by omega, h3⟩

/-- The loaded executable holds the start-up code. -/
theorem elfImage_start {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) {j k : Nat}
    (hj : j < (startOf t m top FB pc).length) (hk : k < 4) :
    img.mem (c.halt - 4 * (startOf t m top FB pc).length + 4 * j + k) =
      some ((startOf t m top FB pc)[j].bytes.getD k 0) := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := elfImage_eq h
  · generalize startOf t m top FB pc = is at *
    have hl : is[j].bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
    simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?,
      show c.halt - 4 * is.length ≤ c.halt - 4 * is.length + 4 * j + k by omega,
      show c.halt - 4 * is.length + 4 * j + k <
        c.halt - 4 * is.length + (4 * is.length + exitCode.length) by omega, and_self,
      ↓reduceIte, show c.halt - 4 * is.length + 4 * j + k - (c.halt - 4 * is.length) = 4 * j + k by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_flatMap_bytes]; omega),
      flatMap_bytes _ _ (by omega), show (4 * j + k) / 4 = j by omega, show (4 * j + k) % 4 = k by omega,
      List.getElem?_eq_getElem hj]
    simp [List.getD_eq_getElem?_getD]

/-- The loaded executable holds the exit code, which ends at or below
`lo`. -/
theorem elfImage_exit {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) :
    c.halt + 4 * exitInstrs.length ≤ lo ∧
      ∀ {j k : Nat} (hj : j < exitInstrs.length), k < 4 →
        img.mem (c.halt + 4 * j + k) = some (exitInstrs[j].bytes.getD k 0) := by
  obtain ⟨_, -, hlen, hex, -, -, -, -, -, -, -, -, -, -, rfl⟩ := elfImage_eq h
  ·
    have hel : exitCode.length = 4 * exitInstrs.length := length_flatMap_bytes _
    refine ⟨by omega, fun {j k} hj hk => ?_⟩
    generalize startOf t m top FB pc = is at *
    have hl : exitInstrs[j].bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
    simp only [Elf.Image.mem, Elf.Segment.byte?, List.findSome?,
      show c.halt - 4 * is.length ≤ c.halt + 4 * j + k by omega,
      show c.halt + 4 * j + k < c.halt - 4 * is.length + (4 * is.length + exitCode.length) by omega,
      and_self, ↓reduceIte,
      show c.halt + 4 * j + k - (c.halt - 4 * is.length) = 4 * is.length + (4 * j + k) by omega]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [length_flatMap_bytes]; omega), length_flatMap_bytes,
      show 4 * is.length + (4 * j + k) - 4 * is.length = 4 * j + k by omega]
    unfold exitCode
    rw [flatMap_bytes _ _ (by omega), show (4 * j + k) / 4 = j by omega,
      show (4 * j + k) % 4 = k by omega, List.getElem?_eq_getElem hj]
    simp [List.getD_eq_getElem?_getD]

/-- **No page of the executable is both writable and executable**
(`Elf.Image.WX`). -/
theorem elfImage_wx {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) : img.WX := by
  obtain ⟨qp, hqp, hsl, hse, -, hlo, hlp, hqt, htop, hcb, -, -, -, -, rfl⟩ := elfImage_eq h
  have hq4 : qp % Elf.page = 0 := by rw [hqp]; exact Nat.mul_mod_left _ _
  generalize startOf t m top FB pc = is at *
  intro s hs s' hs' hw hx a b ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
  unfold Elf.Segment.has at ha hb
  unfold Elf.Segment.writable at hw
  unfold Elf.Segment.executable at hx
  unfold Elf.page at *
  rcases hs with rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl <;>
    simp only at ha hb hw hx <;> omega

/-- The start-up code, the exit code and the linked code lie in executable
segments of the executable, and the memory from `lo` to the code in
writable ones. -/
theorem elfImage_segs {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {img : Elf.Image} (h : elfImage t m c top FB pc lo = .ok img) :
    (∃ g ∈ img.segs, g.executable ∧ ∀ a, c.halt - 4 * (startOf t m top FB pc).length ≤ a →
      a < c.halt + 4 * exitInstrs.length → g.has a) ∧
    (∃ g ∈ img.segs, g.executable ∧ ∀ a, c.CB ≤ a → a < c.TB + 4 * c.text.length → g.has a) ∧
    ∀ a, lo ≤ a → a < c.CB → ∃ g ∈ img.segs, g.writable ∧ g.has a := by
  obtain ⟨qp, -, hsl, hse, -, hlo, hlp, hqt, htop, hcb, hct, -, -, -, rfl⟩ := elfImage_eq h
  have hel : exitCode.length = 4 * exitInstrs.length := length_flatMap_bytes _
  refine ⟨⟨_, List.mem_cons_self, by simp [Elf.Segment.executable], fun a h1 h2 => ⟨h1, ?_⟩⟩,
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      by simp [Elf.Segment.executable], fun a h1 h2 => ⟨h1, ?_⟩⟩, fun a h1 h2 => ?_⟩
  · show a < c.halt - 4 * (startOf t m top FB pc).length +
      (4 * (startOf t m top FB pc).length + exitCode.length)
    omega
  · show a < c.CB + (c.TB - c.CB + 4 * c.text.length)
    omega
  · by_cases ha : a < qp
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Elf.Segment.writable], h1, by show a < lo + (qp - lo); omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp [Elf.Segment.writable],
        by show qp ≤ a; omega, by show a < qp + (c.CB - qp); omega⟩

/-- A file `elfFile` produced reads as the image `elfImage` gives, which
holds the start-up code and the start state's memory (`elfImage_entry`,
`elfImage_start`, `elfImage_mem`). -/
theorem elfFile_spec {t : safecc.Target} {m : safecc.C.Mem} {c : Linked} {top FB pc lo : Nat}
    {f : List UInt8} (h : elfFile t m c top FB pc lo = .ok f) :
    ∃ img, Elf.parse f = some img ∧ elfImage t m c top FB pc lo = .ok img := by
  unfold elfFile at h
  cases hi : elfImage t m c top FB pc lo with
  | error e => rw [hi] at h; cases h
  | ok img =>
    rw [hi] at h
    exact ⟨img, Elf.parse_file h, rfl⟩

end safecc.Compiler.Emit
