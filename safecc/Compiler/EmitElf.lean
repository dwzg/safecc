-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.ZeroSegs
import safecc.Compiler.Emit
import safecc.Rv.Elf

/-!
# The executable of a linked program

The ELF executable (`safecc.Rv.Elf`) of a program that pass 10 linked
(`Emit.linkProgram`): loadable segments, at least four, that hold the start-up code
and the start state of the machine of `Emit.runProgram`
(`Emit.initState`).

* **The start-up code** (read and execute), which ends where `main`
  returns to (`Linked.halt`), below the stack: `Emit.startOf`, the entry
  point, and after it the exit code.
* **The stack** (read and write), from `lo` up to the page of the stack
  pointer: zeros, where the automatic objects whose address is taken lie.
* **The objects** (read and write), from that page, in one segment or more, so that long
  runs of zeros are not in the file (`chop`): the bytes of the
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
          segs :=
            { vaddr := c.halt - 4 * is.length, data := is.flatMap Instr.bytes ++ exitCode,
              memsz := 4 * is.length + exitCode.length, flags := 5 } ::
            { vaddr := lo, data := [], memsz := qp - lo, flags := 6 } ::
            let bs := (List.range (top - qp)).map fun k => Raw.byteAt m (qp + k)
            chop qp bs (c.CB - qp) (cutsOf bs) ++ [
            { vaddr := c.CB,
              data := ((List.range (c.TB - c.CB)).map fun k => loadCode c.code (fun _ => 0) (c.CB + k)) ++
                c.text.flatMap Instr.bytes,
              memsz := (c.TB - c.CB) + 4 * c.text.length, flags := 5 }] }
  else .error "elf: the start-up code, the stack, the objects and the code do not lie apart"

/-! ## The same, for the compiled compiler

`elfImage` looks for the object of every byte, and in it for the byte, and
for the trampoline of every byte: time quadratic in the size of an object
and in the number of functions. `elfImageFast` paints the objects and the
trampolines into an array, the first one of a list last, so that it is the
one that counts, as in `List.find?` and `List.lookup`. -/

/-- The array `arr`, which holds the bytes from address `lo` on, with the
first `k` bytes of `bs`, and zeros where `bs` is shorter, from address `a`
on. -/
def paint (lo : Nat) : Nat → List UInt8 → Nat → Array UInt8 → Array UInt8
  | _, _, 0, arr => arr
  | a, [], k + 1, arr => paint lo (a + 1) [] k (if lo ≤ a then arr.setIfInBounds (a - lo) 0 else arr)
  | a, b :: bs, k + 1, arr =>
    paint lo (a + 1) bs k (if lo ≤ a then arr.setIfInBounds (a - lo) b else arr)

theorem paint_size (lo : Nat) : ∀ (k a : Nat) (bs : List UInt8) (arr : Array UInt8),
    (paint lo a bs k arr).size = arr.size
  | 0, _, bs, _ => by cases bs <;> rfl
  | k + 1, a, bs, arr => by
    cases bs <;> simp only [paint] <;> rw [paint_size lo k] <;> split <;> simp

/-- The byte of address `lo + i` after `paint`. -/
theorem paint_get (lo : Nat) : ∀ (k a : Nat) (bs : List UInt8) (arr : Array UInt8) (i : Nat),
    i < arr.size → (paint lo a bs k arr)[i]? =
      if a ≤ lo + i ∧ lo + i < a + k then some (bs[lo + i - a]?.getD 0) else arr[i]?
  | 0, a, bs, _, i, _ => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    cases bs <;> rfl
  | k + 1, a, bs, arr, i, hi => by
    have key : ∀ (b : UInt8) (cs : List UInt8), (∀ j : Nat, cs[j]?.getD 0 = bs[j + 1]?.getD 0) →
        bs[0]?.getD 0 = b →
        (paint lo (a + 1) cs k (if lo ≤ a then arr.setIfInBounds (a - lo) b else arr))[i]? =
          if a ≤ lo + i ∧ lo + i < a + (k + 1) then some (bs[lo + i - a]?.getD 0) else arr[i]? := by
      intro b cs hcs hb
      rw [paint_get lo k (a + 1) cs _ i (by split <;> simpa using hi)]
      by_cases h1 : a + 1 ≤ lo + i ∧ lo + i < a + 1 + k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hcs,
          show lo + i - (a + 1) + 1 = lo + i - a by omega]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases h2 : a = lo + i
        · subst h2
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.sub_self, hb]
          simp [hi]
        · simp only [show ¬ (a ≤ lo + i ∧ lo + i < a + (k + 1)) by omega, ↓reduceIte]
          split
          · rw [Array.getElem?_setIfInBounds_ne (by omega)]
          · rfl
    cases bs with
    | nil => exact key 0 [] (fun j => by simp) rfl
    | cons b bs => exact key b bs (fun j => by simp) rfl

/-- The value of an abstract byte, as `Raw.byteAt` takes it. -/
def byteVal : safecc.C.MemByte → UInt8
  | .byte v _ => v
  | .uninit | .indet => 0

/-- The bytes of the objects `as` from address `lo`, `n` of them. -/
def paintObjs (lo n : Nat) (as : List safecc.C.Allocation) : Array UInt8 :=
  as.foldr (fun x arr => if x.live && x.kind == .object then
    paint lo x.base (x.bytes.map byteVal) x.size arr else arr) (Array.replicate n 0)

theorem paintObjs_spec (m : safecc.C.Mem) (lo n : Nat) :
    (List.range n).map (fun k => Raw.byteAt m (lo + k)) = (paintObjs lo n m.allocs).toList := by
  have hsize : ∀ as, (paintObjs lo n as).size = n := by
    intro as
    induction as with
    | nil => simp [paintObjs]
    | cons x as ih =>
      simp only [paintObjs, List.foldr_cons] at ih ⊢
      split
      · rw [paint_size]; exact ih
      · exact ih
  suffices ∀ (as : List safecc.C.Allocation) (i : Nat), i < n → (paintObjs lo n as)[i]? =
      some (match as.find? fun x => x.live && x.kind == .object && x.base ≤ lo + i &&
          lo + i < x.base + x.size with
        | some x => match x.bytes[lo + i - x.base]? with
          | some (.byte v _) => v
          | _ => 0
        | none => 0) by
    refine List.ext_getElem? fun i => ?_
    rw [show (paintObjs lo n m.allocs).toList[i]? = (paintObjs lo n m.allocs)[i]? from
      Array.getElem?_toList ..]
    by_cases hi : i < n
    · rw [this m.allocs i hi, List.getElem?_map, List.getElem?_range hi]
      rfl
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi),
        Array.getElem?_eq_none (by rw [hsize]; omega)]
  intro as i hi
  induction as with
  | nil => simp [paintObjs, hi]
  | cons x as ih =>
    simp only [paintObjs, List.foldr_cons, List.find?_cons] at ih ⊢
    by_cases hx : (x.live && x.kind == .object) = true
    · simp only [hx, ↓reduceIte, Bool.true_and]
      rw [paint_get _ _ _ _ _ _ (by have := hsize as; unfold paintObjs at this; rw [this]; exact hi)]
      by_cases hb : x.base ≤ lo + i ∧ lo + i < x.base + x.size
      · simp only [hb, and_self, ↓reduceIte, decide_true, Bool.and_self, List.getElem?_map]
        cases x.bytes[lo + i - x.base]? with
        | none => rfl
        | some b => cases b <;> rfl
      · have : (decide (x.base ≤ lo + i) && decide (lo + i < x.base + x.size)) = false := by
          simpa using hb
        simp only [hb, ↓reduceIte, this]
        exact ih
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact ih

/-- The bytes of the trampolines `ts` from address `lo`, `n` of them. -/
def paintTramps (lo n : Nat) (ts : List (Nat × Instr)) : Array UInt8 :=
  ts.foldr (fun p arr => if p.1 % 4 = 0 then paint lo p.1 p.2.bytes 4 arr else arr)
    (Array.replicate n 0)

theorem paintTramps_spec (c : Linked) :
    (List.range (c.TB - c.CB)).map (fun k => loadCode c.code (fun _ => 0) (c.CB + k)) =
      (paintTramps c.CB (c.TB - c.CB) c.tramps).toList := by
  generalize hn : c.TB - c.CB = n
  generalize hlo : c.CB = lo at hn
  have hsize : ∀ ts, (paintTramps lo n ts).size = n := by
    intro ts
    induction ts with
    | nil => simp [paintTramps]
    | cons x ts ih =>
      simp only [paintTramps, List.foldr_cons] at ih ⊢
      split
      · rw [paint_size]; exact ih
      · exact ih
  suffices ∀ (ts : List (Nat × Instr)) (i : Nat), i < n → (paintTramps lo n ts)[i]? =
      some (match ts.lookup ((lo + i) / 4 * 4) with
        | some j => j.bytes.getD ((lo + i) % 4) 0
        | none => 0) by
    refine List.ext_getElem? fun i => ?_
    rw [show (paintTramps lo n c.tramps).toList[i]? = (paintTramps lo n c.tramps)[i]? from
      Array.getElem?_toList ..]
    by_cases hi : i < n
    · rw [this c.tramps i hi, List.getElem?_map, List.getElem?_range hi]
      simp only [Option.map_some, loadCode, Linked.code,
        show ¬ c.TB ≤ (lo + i) / 4 * 4 by omega, ↓reduceIte]
      rfl
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi),
        Array.getElem?_eq_none (by rw [hsize]; omega)]
  intro ts i hi
  induction ts with
  | nil => simp [paintTramps, hi]
  | cons p ts ih =>
    obtain ⟨a, j⟩ := p
    simp only [paintTramps, List.foldr_cons, List.lookup_cons] at ih ⊢
    by_cases ha : (lo + i) / 4 * 4 = a
    · subst ha
      simp only [Nat.mul_mod_left, ↓reduceIte, beq_self_eq_true]
      rw [paint_get _ _ _ _ _ _ (by have := hsize ts; unfold paintTramps at this; rw [this]; exact hi),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        show lo + i - (lo + i) / 4 * 4 = (lo + i) % 4 by omega, List.getD_eq_getElem?_getD]
    · have hb : ((lo + i) / 4 * 4 == a) = false := by simpa using ha
      simp only [hb]
      split
      · rw [paint_get _ _ _ _ _ _
            (by have := hsize ts; unfold paintTramps at this; rw [this]; exact hi),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact ih
      · exact ih

/-- `elfImage` with the bytes of the objects and the trampolines painted. -/
def elfImageFast (t : safecc.Target) (m : safecc.C.Mem) (c : Linked) (top FB pc lo : Nat) :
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
          segs :=
            { vaddr := c.halt - 4 * is.length, data := is.flatMap Instr.bytes ++ exitCode,
              memsz := 4 * is.length + exitCode.length, flags := 5 } ::
            { vaddr := lo, data := [], memsz := qp - lo, flags := 6 } ::
            let bs := (paintObjs qp (top - qp) m.allocs).toList
            chop qp bs (c.CB - qp) (cutsOf bs) ++ [
            { vaddr := c.CB,
              data := (paintTramps c.CB (c.TB - c.CB) c.tramps).toList ++ c.text.flatMap Instr.bytes,
              memsz := (c.TB - c.CB) + 4 * c.text.length, flags := 5 }] }
  else .error "elf: the start-up code, the stack, the objects and the code do not lie apart"

@[csimp] theorem elfImage_eq_fast : @elfImage = @elfImageFast := by
  funext t m c top FB pc lo
  simp only [elfImage, elfImageFast, paintObjs_spec, paintTramps_spec]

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
              segs :=
                { vaddr := c.halt - 4 * (startOf t m top FB pc).length,
                  data := (startOf t m top FB pc).flatMap Instr.bytes ++ exitCode,
                  memsz := 4 * (startOf t m top FB pc).length + exitCode.length, flags := 5 } ::
                { vaddr := lo, data := [], memsz := qp - lo, flags := 6 } ::
                (chop qp ((List.range (top - qp)).map fun k => Raw.byteAt m (qp + k)) (c.CB - qp)
                  (cutsOf ((List.range (top - qp)).map fun k => Raw.byteAt m (qp + k))) ++ [
                { vaddr := c.CB,
                  data := ((List.range (c.TB - c.CB)).map fun k =>
                    loadCode c.code (fun _ => 0) (c.CB + k)) ++ c.text.flatMap Instr.bytes,
                  memsz := (c.TB - c.CB) + 4 * c.text.length, flags := 5 }]) } := by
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
    simp only [Elf.Image.mem, List.findSome?_cons, List.findSome?_append]
    rw [chop_byte _ _ _ _ _ (by omega) (by omega)]
    simp only [Elf.Segment.byte?, hst, show ¬ a < lo + (qp - lo) by omega,
      and_false, ↓reduceIte, Option.some_or]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases htp : a < top
    · rw [List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, show qp + (a - qp) = a by omega]
    · rw [List.getElem?_eq_none (by simp; omega), hzero a (Or.inr (by omega))]
      rfl
  simp only [Elf.Image.mem, List.findSome?_cons, List.findSome?_append]
  rw [chop_out (Or.inr (by omega))]
  simp only [Elf.Segment.byte?, List.findSome?, hst, show ¬ a < lo + (qp - lo) by omega,
    and_false, ↓reduceIte, Option.none_or, show c.CB ≤ a by omega,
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
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs hs'
  unfold Elf.Segment.has at ha hb
  unfold Elf.Segment.writable at hw
  unfold Elf.Segment.executable at hx
  -- the segments of the objects are writable, and lie between the stack and the code
  have hch := chop_seg (cutsOf ((List.range (top - qp)).map fun k => Raw.byteAt m (qp + k))) qp
    ((List.range (top - qp)).map fun k => Raw.byteAt m (qp + k)) (c.CB - qp)
  unfold Elf.page at *
  rcases hs' with rfl | rfl | hs' | rfl
  rotate_left 2
  · have := (hch _ hs').1; omega
  all_goals
    rcases hs with rfl | rfl | hs | rfl
    rotate_left 2
    · obtain ⟨h1, h2, h3⟩ := hch _ hs
      simp only at hb hx; omega
    all_goals simp only at ha hb hw hx <;> omega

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
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)),
      by simp [Elf.Segment.executable], fun a h1 h2 => ⟨h1, ?_⟩⟩, fun a h1 h2 => ?_⟩
  · show a < c.halt - 4 * (startOf t m top FB pc).length +
      (4 * (startOf t m top FB pc).length + exitCode.length)
    omega
  · show a < c.CB + (c.TB - c.CB + 4 * c.text.length)
    omega
  · by_cases ha : a < qp
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Elf.Segment.writable], h1, by show a < lo + (qp - lo); omega⟩
    · obtain ⟨g, hg, hga⟩ := chop_has (cs := cutsOf ((List.range (top - qp)).map fun k => Raw.byteAt m (qp + k)))
        (l := (List.range (top - qp)).map fun k => Raw.byteAt m (qp + k)) (va := qp) (n := c.CB - qp) (a := a)
        (by omega) (by omega)
      exact ⟨g, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
        by simp [Elf.Segment.writable, (chop_seg _ _ _ _ g hg).1], hga⟩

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
