-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Elf
import safecc.Compiler.EmitElf

/-!
# ELF executables

The header and program headers `Elf.write` produces, read back by
`Elf.parse`, for both classes, and instructions of the start-up code and
the exit code against the words `llvm-mc --show-encoding` gives.
-/

namespace ElfTests

open safecc.Rv safecc.Rv.Elf

def seg : Segment := { vaddr := 0x10010, data := [1, 2, 3], memsz := 0x2000, flags := 5 }
def bss : Segment := { vaddr := 0x20000, data := [], memsz := 0x1000, flags := 6 }
def img64 : Image := { xlen := 64, entry := 0x10010, segs := [seg, bss] }
def img32 : Image := { xlen := 32, entry := 0x10010, segs := [seg, bss] }

-- the identification: magic number, class, little-endian, version 1
#guard (write img64).take 8 = [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]
#guard (write img32).take 8 = [0x7f, 0x45, 0x4c, 0x46, 1, 1, 1, 0]
-- e_type ET_EXEC, e_machine EM_RISCV
#guard ((write img64).drop 16).take 4 = [2, 0, 0xf3, 0]
-- e_phoff right after the header; e_phnum 2
#guard ((write img64).drop 32).take 8 = [64, 0, 0, 0, 0, 0, 0, 0]
#guard ((write img64).drop 56).take 2 = [2, 0]
#guard ((write img32).drop 28).take 4 = [52, 0, 0, 0]
#guard ((write img32).drop 44).take 2 = [2, 0]
-- each segment's bytes at an offset congruent to its address modulo 4096
#guard ((write img64).drop (4096 + 16)).take 3 = [1, 2, 3]
#guard ((write img32).drop (4096 + 16)).take 3 = [1, 2, 3]
#guard (write img64).length = 2 * 4096
-- read back
#guard parse (write img64) = some img64
#guard parse (write img32) = some img32
#guard fits img64 && fits img32
#guard !fits { img32 with entry := 2 ^ 32 }
-- the loaded bytes: the file's, then zeros, then nothing
#guard img64.mem 0x10011 = some 2
#guard img64.mem 0x10013 = some 0
#guard img64.mem 0x20fff = some 0
#guard img64.mem 0x21000 = none
#guard img64.mem 0x1000f = none
-- a file that is not RISC-V
#guard parse ((write img64).set 18 0x3e) = none

-- the zeros at the end of a segment are not in the file, and memory with a long run of zeros is cut at the
-- page of the next byte that is not zero (`chop`)
def zeros : List UInt8 := 5 :: List.replicate 300000 0 ++ [6, 0, 7] ++ List.replicate 5000 0
open safecc.Compiler.Emit in
#guard (chop 0x20000 zeros 400000 (cutsOf zeros)).map (fun s => (s.vaddr, s.data.length, s.memsz, s.flags)) =
  [(0x20000, 1, 299008, 6), (0x20000 + 299008, 996, 400000 - 299008, 6)]
-- a cut that is at no page, or outside, is none; the memory is the same wherever it is cut
open safecc.Compiler.Emit in
#guard (chop 0x20000 zeros 400000 [0, 100, 4096, 500000, 8192]).map (fun s => (s.vaddr, s.data.length, s.memsz)) =
  [(0x20000, 1, 4096), (0x21000, 0, 8192), (0x23000, 300004 - 12288, 400000 - 12288)]
open safecc.Compiler.Emit in
#guard [0, 1, 4096, 299008, 300000, 300001, 300002, 300003, 399999].all fun a =>
  [[], cutsOf zeros, [4096, 8192]].all fun cs =>
    (chop 0x20000 zeros 400000 cs).findSome? (·.byte? (0x20000 + a)) == some (zeros.getD a 0)

-- the start-up code starts with `li ra, 0` and ends with `jalr ra, 0(ra)`
#guard ((safecc.Compiler.Emit.startInstrs 64 0 0 0 0).flatMap Instr.bytes).take 4 =
  [0x93, 0x00, 0x00, 0x00]
#guard ((safecc.Compiler.Emit.startInstrs 64 0 0 0 0).flatMap Instr.bytes).drop (4 * 35) =
  [0xe7, 0x80, 0x00, 0x00]
-- the exit code is `li a7, 93` and `ecall`
#guard safecc.Compiler.Emit.exitCode = [0x93, 0x08, 0xd0, 0x05, 0x73, 0x00, 0x00, 0x00]

end ElfTests
