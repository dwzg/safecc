-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Memory

/-!
# ELF executables

An executable for a RISC-V machine as an ELF file: its loadable segments
and its entry point, written as the bytes of a file (`write`), and the
reading of a file that a program loader performs (`parse`), with the proof
that reading a written file gives back the image (`parse_write`).

The format is that of the System V ABI, "Object Files" ("ELF Header",
"Program Header") and "Program Loading", with the RISC-V ELF psABI
(`e_machine` 243, `EM_RISCV`; `e_flags` 0: no compressed instructions and
the soft-float ABI). The file has an ELF header, a program header table of
`PT_LOAD` entries right after it, and each segment's bytes at an offset
congruent to its address modulo the page size (4096), as "Program
Loading" requires. It has no section headers, which loading does not use.

* **Writing.** The header and program headers are little-endian fields
  (`ELFDATA2LSB`), 32-bit wide for RV32 (`ELFCLASS32`) and 64-bit wide
  for RV64 (`ELFCLASS64`).
* **Reading.** `parse` checks the identification, the type (`ET_EXEC`)
  and the machine, reads the program headers from `e_phoff`, and takes the
  `p_filesz` bytes of each `PT_LOAD` entry at its `p_offset`; it fails if
  they lie outside the file. Other entries are ignored.
* **Loading.** A segment's memory is its file bytes followed by zeros up
  to `p_memsz` (`Segment.byte?`); `Image.mem` gives the byte at an address
  from the first segment that contains it.
-/

namespace safecc.Rv.Elf

open safecc.C.Mem (leBytes leValue leBytes_length leValue_leBytes)

/-- A loadable segment (`PT_LOAD`): its address, its bytes in the file,
its size in memory, and its permissions (`p_flags`: 4 read, 2 write,
1 execute). -/
structure Segment where
  vaddr : Nat
  data : List UInt8
  memsz : Nat
  flags : Nat
  deriving DecidableEq, Repr

/-- An executable: its width (32 or 64), its entry point and its
segments. -/
structure Image where
  xlen : Nat
  entry : Nat
  segs : List Segment
  deriving DecidableEq, Repr

/-- The page size, the alignment of segments in the file. -/
def page : Nat := 4096

/-- The size in bytes of an address or an offset. -/
def W (X : Nat) : Nat := if X = 64 then 8 else 4

/-- The size of the ELF header. -/
def ehsize (X : Nat) : Nat := if X = 64 then 64 else 52

/-- The size of a program header. -/
def phentsize (X : Nat) : Nat := if X = 64 then 56 else 32

/-- The size of a section header (`e_shentsize`; the file has none). -/
def shentsize (X : Nat) : Nat := if X = 64 then 64 else 40

/-- The ELF header (System V ABI, "ELF Header"): `e_ident` (the magic
number, the class, little-endian data, version 1, the System V OS ABI and
padding), then `ET_EXEC`, `EM_RISCV`, version 1, the entry point, the
program headers right after the header, no section headers, `e_flags` 0,
the sizes and the number of program headers. -/
def header (X entry phnum : Nat) : List UInt8 :=
  leBytes 4 0x464c457f ++ leBytes 1 (if X = 64 then 2 else 1) ++ leBytes 1 1 ++ leBytes 1 1 ++
  leBytes 1 0 ++ leBytes 8 0 ++
  leBytes 2 2 ++ leBytes 2 243 ++ leBytes 4 1 ++ leBytes (W X) entry ++
  leBytes (W X) (ehsize X) ++ leBytes (W X) 0 ++ leBytes 4 0 ++ leBytes 2 (ehsize X) ++
  leBytes 2 (phentsize X) ++ leBytes 2 phnum ++ leBytes 2 (shentsize X) ++ leBytes 2 0 ++
  leBytes 2 0

/-- The program header of segment `s` at offset `off` in the file
(System V ABI, "Program Header"; the fields are in another order for
`ELFCLASS32`): `PT_LOAD`, with the physical address equal to the virtual
one and the page size as alignment. -/
def phdr (X : Nat) (off : Nat) (s : Segment) : List UInt8 :=
  if X = 64 then
    leBytes 4 1 ++ leBytes 4 s.flags ++ leBytes 8 off ++ leBytes 8 s.vaddr ++ leBytes 8 s.vaddr ++
      leBytes 8 s.data.length ++ leBytes 8 s.memsz ++ leBytes 8 page
  else
    leBytes 4 1 ++ leBytes 4 off ++ leBytes 4 s.vaddr ++ leBytes 4 s.vaddr ++
      leBytes 4 s.data.length ++ leBytes 4 s.memsz ++ leBytes 4 s.flags ++ leBytes 4 page

/-- The first offset from `cur` congruent to `v` modulo the page size. -/
def gap (cur v : Nat) : Nat := cur + (v % page + page - cur % page) % page

/-- The segments' bytes from file offset `cur`: each segment's offset,
and the bytes, each segment's after zeros up to its offset. -/
def place (cur : Nat) : List Segment → List (Nat × Segment) × List UInt8
  | [] => ([], [])
  | s :: ss =>
    let o := gap cur s.vaddr
    let r := place (o + s.data.length) ss
    ((o, s) :: r.1, List.replicate (o - cur) 0 ++ s.data ++ r.2)

/-- The file of an image: the ELF header, the program headers and the
segments' bytes. -/
def write (img : Image) : List UInt8 :=
  let X := img.xlen
  let r := place (ehsize X + phentsize X * img.segs.length) img.segs
  header X img.entry img.segs.length ++ r.1.flatMap (fun p => phdr X p.1 p.2) ++ r.2

/-! ## Reading a file -/

/-- Read `n` bytes, a little-endian number, from the front of `f`: the
number and the rest. -/
def rd (n : Nat) (f : List UInt8) : Option (Nat × List UInt8) :=
  if n ≤ f.length then some (leValue (f.take n), f.drop n) else none

/-- A `PT_LOAD` entry of file `f`: the segment with `filesz` bytes from
`off`, which must lie in the file. Other entries give `none`. -/
def entry (f : List UInt8) (ty off va fs ms fl : Nat) : Option (Option Segment) :=
  if ty = 1 then
    if off + fs ≤ f.length then some (some { vaddr := va, data := (f.drop off).take fs, memsz := ms, flags := fl })
    else none
  else some none

/-- Read a program header of file `f` from the front of `r`. -/
def readPhdr (X : Nat) (f r : List UInt8) : Option (Option Segment × List UInt8) :=
  if X = 64 then do
    let (ty, r) ← rd 4 r
    let (fl, r) ← rd 4 r
    let (off, r) ← rd 8 r
    let (va, r) ← rd 8 r
    let (_, r) ← rd 8 r
    let (fs, r) ← rd 8 r
    let (ms, r) ← rd 8 r
    let (_, r) ← rd 8 r
    let s ← entry f ty off va fs ms fl
    some (s, r)
  else do
    let (ty, r) ← rd 4 r
    let (off, r) ← rd 4 r
    let (va, r) ← rd 4 r
    let (_, r) ← rd 4 r
    let (fs, r) ← rd 4 r
    let (ms, r) ← rd 4 r
    let (fl, r) ← rd 4 r
    let (_, r) ← rd 4 r
    let s ← entry f ty off va fs ms fl
    some (s, r)

/-- Read `n` program headers of file `f` from the front of `r`. -/
def readPhdrs (X : Nat) (f : List UInt8) : Nat → List UInt8 → Option (List (Option Segment))
  | 0, _ => some []
  | n + 1, r => do
    let (s, r) ← readPhdr X f r
    let ss ← readPhdrs X f n r
    some (s :: ss)

/-- What a loader reads from a file (System V ABI, "ELF Header",
"Program Header"): a little-endian RISC-V executable's entry point and
loadable segments. -/
def parse (f : List UInt8) : Option Image := do
  let (mag, r) ← rd 4 f
  let (cls, r) ← rd 1 r
  let (dat, r) ← rd 1 r
  let (_, r) ← rd 1 r
  let (_, r) ← rd 1 r
  let (_, r) ← rd 8 r
  let (ty, r) ← rd 2 r
  let (mach, r) ← rd 2 r
  let (_, r) ← rd 4 r
  if mag ≠ 0x464c457f ∨ dat ≠ 1 ∨ ty ≠ 2 ∨ mach ≠ 243 ∨ (cls ≠ 1 ∧ cls ≠ 2) then none
  else
    let X := if cls = 2 then 64 else 32
    let (entry, r) ← rd (W X) r
    let (phoff, r) ← rd (W X) r
    let (_, r) ← rd (W X) r
    let (_, r) ← rd 4 r
    let (_, r) ← rd 2 r
    let (phent, r) ← rd 2 r
    let (phnum, _) ← rd 2 r
    if phent ≠ phentsize X then none
    else
      let segs ← readPhdrs X f phnum (f.drop phoff)
      some { xlen := X, entry, segs := segs.filterMap id }

/-! ## Loading -/

/-- The byte segment `s` puts at address `a`, if it contains it: from the
file, else 0 (System V ABI, "Program Header": the bytes past `p_filesz`
are zero). -/
def Segment.byte? (s : Segment) (a : Nat) : Option UInt8 :=
  if s.vaddr ≤ a ∧ a < s.vaddr + s.memsz then some (s.data.getD (a - s.vaddr) 0) else none

/-- The byte at address `a` of the loaded image, from the first segment
that contains it; `none` where no segment does. -/
def Image.mem (img : Image) (a : Nat) : Option UInt8 := img.segs.findSome? (·.byte? a)

/-! ## Permissions -/

/-- Address `a` is in the memory of segment `s`. -/
def Segment.has (s : Segment) (a : Nat) : Prop := s.vaddr ≤ a ∧ a < s.vaddr + s.memsz

/-- The process may write the segment (`PF_W`, bit 1 of `p_flags`). -/
def Segment.writable (s : Segment) : Prop := s.flags / 2 % 2 = 1

/-- The process may execute the segment (`PF_X`, bit 0 of `p_flags`). -/
def Segment.executable (s : Segment) : Prop := s.flags % 2 = 1

/-- No page is both writable and executable: no page has an address of a
writable segment and one of an executable segment. An operating system
gives permissions to whole pages (System V ABI, "Program Loading"; RISC-V
Privileged ISA, "Virtual-Memory System"), so this, and not only that the
segments lie apart, is what separates the code from what the program
writes. -/
def Image.WX (img : Image) : Prop :=
  ∀ s ∈ img.segs, ∀ s' ∈ img.segs, s.writable → s'.executable →
    ∀ a b, s.has a → s'.has b → a / page ≠ b / page

/-! ## Reading a written file -/

/-- The fields of an image fit their widths, and the file its offsets. -/
structure Fits (img : Image) : Prop where
  xlen : img.xlen = 32 ∨ img.xlen = 64
  entry : img.entry < 2 ^ img.xlen
  phnum : img.segs.length < 2 ^ 16
  segs : ∀ s ∈ img.segs, s.vaddr < 2 ^ img.xlen ∧ s.memsz < 2 ^ img.xlen ∧ s.flags < 2 ^ 32
  size : (write img).length < 2 ^ img.xlen

/-- Check `Fits`. -/
def fits (img : Image) : Bool :=
  (img.xlen == 32 || img.xlen == 64) && decide (img.entry < 2 ^ img.xlen) &&
    decide (img.segs.length < 2 ^ 16) &&
    img.segs.all (fun s => decide (s.vaddr < 2 ^ img.xlen ∧ s.memsz < 2 ^ img.xlen ∧ s.flags < 2 ^ 32)) &&
    decide ((write img).length < 2 ^ img.xlen)

theorem fits_spec {img : Image} (h : fits img = true) : Fits img := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hx, he⟩, hn⟩, hs⟩, hz⟩ := h
  exact ⟨hx, he, hn, hs, hz⟩

/-- The file of an image whose fields fit. -/
def file (img : Image) : Except String (List UInt8) :=
  if fits img then .ok (write img) else .error "elf: a field does not fit its width"

theorem rd_leBytes (n v : Nat) (r : List UInt8) (h : v < 256 ^ n) :
    rd n (leBytes n v ++ r) = some (v, r) := by
  have hl := leBytes_length n v
  simp only [rd, List.length_append, hl, Nat.le_add_right, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      leValue_leBytes, Nat.mod_eq_of_lt h]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]

theorem pow_W {X : Nat} (hX : X = 32 ∨ X = 64) : 256 ^ W X = 2 ^ X := by
  rcases hX with h | h <;> subst h <;> rfl

theorem length_header (X e n : Nat) : (header X e n).length = ehsize X := by
  simp only [header, List.length_append, leBytes_length, ehsize, W]
  split <;> rfl

theorem length_phdr (X o : Nat) (s : Segment) : (phdr X o s).length = phentsize X := by
  unfold phdr phentsize
  split <;> simp [leBytes_length]

theorem place_segs (cur : Nat) (ss : List Segment) : (place cur ss).1.map (·.2) = ss := by
  induction ss generalizing cur with
  | nil => rfl
  | cons s ss ih => simp only [place, List.map_cons, ih]

theorem gap_ge (cur v : Nat) : cur ≤ gap cur v := by unfold gap; omega

/-- Each segment's bytes lie at its offset. -/
theorem place_at (cur : Nat) (ss : List Segment) (pre : List UInt8) (hp : pre.length = cur) :
    ∀ p ∈ (place cur ss).1, p.1 + p.2.data.length ≤ (pre ++ (place cur ss).2).length ∧
      ((pre ++ (place cur ss).2).drop p.1).take p.2.data.length = p.2.data := by
  induction ss generalizing cur pre with
  | nil => simp [place]
  | cons s ss ih =>
    intro p hp'
    have hg := gap_ge cur s.vaddr
    simp only [place, List.mem_cons] at hp'
    have e : pre ++ (List.replicate (gap cur s.vaddr - cur) 0 ++ s.data ++
        (place (gap cur s.vaddr + s.data.length) ss).2) =
        (pre ++ List.replicate (gap cur s.vaddr - cur) 0 ++ s.data) ++
          (place (gap cur s.vaddr + s.data.length) ss).2 := by simp
    rcases hp' with rfl | hm
    · simp only [place]
      rw [e]
      have hl : (pre ++ List.replicate (gap cur s.vaddr - cur) 0).length = gap cur s.vaddr := by
        simp; omega
      refine ⟨by simp only [List.length_append, List.length_replicate]; omega, ?_⟩
      rw [List.append_assoc (pre ++ _), List.drop_left' hl, List.take_left' rfl]
    · simp only [place]
      rw [e]
      exact ih _ _ (by simp; omega) p hm

theorem readPhdr_phdr {X : Nat} (hX : X = 32 ∨ X = 64) {f r : List UInt8} {o : Nat} {s : Segment}
    (hin : o + s.data.length ≤ f.length) (hd : (f.drop o).take s.data.length = s.data)
    (ho : o < 2 ^ X) (hv : s.vaddr < 2 ^ X) (hn : s.data.length < 2 ^ X) (hm : s.memsz < 2 ^ X)
    (hf : s.flags < 2 ^ 32) :
    readPhdr X f (phdr X o s ++ r) = some (some s, r) := by
  rcases hX with rfl | rfl
  · simp only [phdr, readPhdr, List.append_assoc, show (32:Nat) = 64 ↔ False by decide, ↓reduceIte]
    have h4 : (2:Nat) ^ 32 = 256 ^ 4 := rfl
    rw [h4] at ho hv hn hm hf
    simp only [rd_leBytes _ _ _ ho, rd_leBytes _ _ _ hv, rd_leBytes _ _ _ hn, rd_leBytes _ _ _ hm,
      rd_leBytes _ _ _ hf, rd_leBytes _ _ _ (show 1 < 256 ^ 4 by decide),
      rd_leBytes _ _ _ (show page < 256 ^ 4 by decide), Option.bind_eq_bind, Option.bind_some]
    simp [entry, hin, hd]
  · simp only [phdr, readPhdr, List.append_assoc, ↓reduceIte]
    have h8 : (2:Nat) ^ 64 = 256 ^ 8 := rfl
    have h4 : (2:Nat) ^ 32 = 256 ^ 4 := rfl
    rw [h8] at ho hv hn hm
    rw [h4] at hf
    simp only [rd_leBytes _ _ _ ho, rd_leBytes _ _ _ hv, rd_leBytes _ _ _ hn, rd_leBytes _ _ _ hm,
      rd_leBytes _ _ _ hf, rd_leBytes _ _ _ (show 1 < 256 ^ 4 by decide),
      rd_leBytes _ _ _ (show page < 256 ^ 8 by decide), Option.bind_eq_bind, Option.bind_some]
    simp [entry, hin, hd]

theorem readPhdrs_flat {X : Nat} (hX : X = 32 ∨ X = 64) {f : List UInt8} (r : List UInt8) :
    ∀ ps : List (Nat × Segment), (∀ p ∈ ps, p.1 + p.2.data.length ≤ f.length ∧
      (f.drop p.1).take p.2.data.length = p.2.data ∧ p.1 < 2 ^ X ∧ p.2.vaddr < 2 ^ X ∧
      p.2.data.length < 2 ^ X ∧ p.2.memsz < 2 ^ X ∧ p.2.flags < 2 ^ 32) →
    readPhdrs X f ps.length (ps.flatMap (fun p => phdr X p.1 p.2) ++ r) = some (ps.map (some ·.2))
  | [], _ => rfl
  | p :: ps, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h p (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, readPhdrs,
      readPhdr_phdr hX h1 h2 h3 h4 h5 h6 h7, Option.bind_eq_bind, Option.bind_some,
      readPhdrs_flat hX r ps (fun q hq => h q (List.mem_cons_of_mem _ hq)), List.map_cons]

theorem length_phdrs (X : Nat) :
    ∀ ps : List (Nat × Segment), (ps.flatMap fun p => phdr X p.1 p.2).length = phentsize X * ps.length
  | [] => rfl
  | p :: ps => by
    simp only [List.flatMap_cons, List.length_append, length_phdr, length_phdrs X ps,
      List.length_cons]
    rw [Nat.mul_succ]; omega

theorem parse_header {X : Nat} (hX : X = 32 ∨ X = 64) {e n : Nat} (he : e < 2 ^ X)
    (hn : n < 2 ^ 16) (rest : List UInt8) :
    parse (header X e n ++ rest) = (readPhdrs X (header X e n ++ rest) n
      ((header X e n ++ rest).drop (ehsize X))).map
        fun segs => { xlen := X, entry := e, segs := segs.filterMap id } := by
  generalize hF : header X e n ++ rest = F
  have hF' := hF
  -- The magic number is a variable while the parser is evaluated: with the
  -- literal, an independent checker (scripts/check-independent.sh) runs out
  -- of memory.
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = 0x464c457f := ⟨_, rfl⟩
  have hM4 : M < 256 ^ 4 := by rw [hM]; decide
  rcases hX with rfl | rfl
  · have h4 : (2:Nat) ^ 32 = 256 ^ 4 := rfl
    have h2 : (2:Nat) ^ 16 = 256 ^ 2 := rfl
    rw [h4] at he; rw [h2] at hn
    simp only [header, W, ehsize, phentsize, shentsize, show (32:Nat) = 64 ↔ False by decide,
      ↓reduceIte, List.append_assoc, ← hM] at hF
    subst hF
    simp (config := { decide := true }) only [parse, ← hM, ne_eq, not_true_eq_false, ehsize, rd_leBytes _ _ _ he, rd_leBytes _ _ _ hn, W, ↓reduceIte,
      rd_leBytes _ _ _ hM4, rd_leBytes _ _ _ (show 1 < 256 ^ 1 by decide),
      rd_leBytes _ _ _ (show 0 < 256 ^ 1 by decide), rd_leBytes _ _ _ (show 0 < 256 ^ 8 by decide),
      rd_leBytes _ _ _ (show 2 < 256 ^ 2 by decide), rd_leBytes _ _ _ (show 243 < 256 ^ 2 by decide),
      rd_leBytes _ _ _ (show 1 < 256 ^ 4 by decide), rd_leBytes _ _ _ (show 52 < 256 ^ 4 by decide),
      rd_leBytes _ _ _ (show 0 < 256 ^ 4 by decide), rd_leBytes _ _ _ (show 52 < 256 ^ 2 by decide),
      rd_leBytes _ _ _ (show 32 < 256 ^ 2 by decide),
      Option.bind_eq_bind, Option.bind_some]
    cases readPhdrs _ _ _ _ <;> rfl
  · have h8 : (2:Nat) ^ 64 = 256 ^ 8 := rfl
    have h2 : (2:Nat) ^ 16 = 256 ^ 2 := rfl
    rw [h8] at he; rw [h2] at hn
    simp only [header, W, ehsize, phentsize, shentsize, ↓reduceIte, List.append_assoc, ← hM] at hF
    subst hF
    simp (config := { decide := true }) only [parse, ← hM, ne_eq, not_true_eq_false, ehsize, rd_leBytes _ _ _ he, rd_leBytes _ _ _ hn, W,
      ↓reduceIte, rd_leBytes _ _ _ hM4,
      rd_leBytes _ _ _ (show 1 < 256 ^ 1 by decide), rd_leBytes _ _ _ (show 2 < 256 ^ 1 by decide),
      rd_leBytes _ _ _ (show 0 < 256 ^ 1 by decide), rd_leBytes _ _ _ (show 0 < 256 ^ 8 by decide),
      rd_leBytes _ _ _ (show 2 < 256 ^ 2 by decide), rd_leBytes _ _ _ (show 243 < 256 ^ 2 by decide),
      rd_leBytes _ _ _ (show 1 < 256 ^ 4 by decide), rd_leBytes _ _ _ (show 64 < 256 ^ 8 by decide),
      rd_leBytes _ _ _ (show 0 < 256 ^ 4 by decide), rd_leBytes _ _ _ (show 64 < 256 ^ 2 by decide),
      rd_leBytes _ _ _ (show 56 < 256 ^ 2 by decide),
      Option.bind_eq_bind, Option.bind_some]
    cases readPhdrs _ _ _ _ <;> rfl

theorem parse_write {img : Image} (h : Fits img) : parse (write img) = some img := by
  obtain ⟨X, e, segs⟩ := img
  obtain ⟨hX, he, hn, hs, hz⟩ := h
  simp only at hX he hn hs hz
  have hl : (place (ehsize X + phentsize X * segs.length) segs).1.length = segs.length := by
    have := congrArg List.length (place_segs (ehsize X + phentsize X * segs.length) segs)
    simpa using this
  have hpre : (header X e segs.length ++
      (place (ehsize X + phentsize X * segs.length) segs).1.flatMap (fun p => phdr X p.1 p.2)).length =
      ehsize X + phentsize X * segs.length := by
    rw [List.length_append, length_header, length_phdrs, hl]
  have hat := place_at _ segs _ hpre
  simp only [write] at hz hat ⊢
  generalize hP : place (ehsize X + phentsize X * segs.length) segs = P at hz hat hl hpre
  have hsegs : P.1.map (·.2) = segs := by rw [← hP, place_segs]
  have hc : ∀ p ∈ P.1, p.1 + p.2.data.length ≤ (header X e segs.length ++
      P.1.flatMap (fun p => phdr X p.1 p.2) ++ P.2).length ∧
      ((header X e segs.length ++ P.1.flatMap (fun p => phdr X p.1 p.2) ++ P.2).drop p.1).take
        p.2.data.length = p.2.data ∧ p.1 < 2 ^ X ∧ p.2.vaddr < 2 ^ X ∧
      p.2.data.length < 2 ^ X ∧ p.2.memsz < 2 ^ X ∧ p.2.flags < 2 ^ 32 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hat p hp
    have hm : p.2 ∈ segs := hsegs ▸ List.mem_map_of_mem hp
    obtain ⟨h3, h4, h5⟩ := hs p.2 hm
    exact ⟨h1, h2, by omega, h3, by omega, h4, h5⟩
  have hr := readPhdrs_flat hX P.2 P.1 hc
  rw [hl] at hr
  have hdrop : (header X e segs.length ++ P.1.flatMap (fun p => phdr X p.1 p.2) ++ P.2).drop
      (ehsize X) = P.1.flatMap (fun p => phdr X p.1 p.2) ++ P.2 := by
    rw [List.append_assoc, List.drop_left' (length_header _ _ _)]
  have hfm : (P.1.map fun p => some p.2).filterMap id = segs := by
    rw [← hsegs, List.filterMap_map]; simp
  simp only [List.append_assoc] at hr hdrop ⊢
  rw [parse_header hX he hn, hdrop, hr, Option.map_some, hfm]

/-- A file `file` produced reads back as its image. -/
theorem parse_file {img : Image} {f : List UInt8} (h : file img = .ok f) : parse f = some img := by
  unfold file at h
  by_cases hf : fits img = true
  · simp only [hf, ↓reduceIte] at h
    obtain rfl : write img = f := Except.ok.inj h
    exact parse_write (fits_spec hf)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

end safecc.Rv.Elf
