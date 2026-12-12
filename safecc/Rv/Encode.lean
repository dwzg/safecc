-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Instr

/-!
# Encoding RISC-V instructions

Each instruction as its 32-bit word, in the base formats of the RISC-V
Unprivileged ISA (chapter "RV32I Base Integer Instruction Set", sections
"Base Instruction Formats" and "Immediate Encoding Variants"; the opcodes,
`funct3` and `funct7` from the chapter "RV32/64G Instruction Set
Listings"), and the decoder that reads it back. `decode_encode`: every
valid instruction decodes to itself, so the encoding loses nothing.

A word is built from its fields from the low bits up: the opcode (7
bits), `rd` (5), `funct3` (3), `rs1` (5), `rs2` (5) and `funct7` (7). The
S-, B- and J-formats scatter their immediates over these fields as the
specification says. Shift amounts take 6 bits on RV64 and 5 on RV32, whose
sixth bit is then 0.
-/

namespace safecc.Rv

/-! ## Fields -/

/-- The `b`-bit two's-complement field of `n`. -/
def field (b : Nat) (n : Int) : Nat := (n % 2 ^ b).toNat

/-- The integer a `b`-bit two's-complement field holds: its value,
sign-extended. -/
def sext (b v : Nat) : Int := if v < 2 ^ (b - 1) then v else (v : Int) - 2 ^ b

/-- The register of a 5-bit field. -/
def regOf (n : Nat) : Reg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩

/-- An R-type word: `opcode`, `rd`, `funct3`, `rs1`, `rs2`, `funct7`. The
S- and B-formats put their immediates in the places of `rd` and
`funct7`. -/
def rType (opc rd f3 rs1 rs2 f7 : Nat) : Nat :=
  opc + 128 * (rd + 32 * (f3 + 8 * (rs1 + 32 * (rs2 + 32 * f7))))

/-- An I-type word: the 12-bit immediate in the place of `rs2` and
`funct7`. -/
def iType (opc rd f3 rs1 imm : Nat) : Nat := opc + 128 * (rd + 32 * (f3 + 8 * (rs1 + 32 * imm)))

/-- A U-type word: the 20-bit immediate above `rd`. -/
def uType (opc rd imm : Nat) : Nat := opc + 128 * (rd + 32 * imm)

/-- The B-format's `rd` field of a 13-bit offset field `u`: `imm[4:1]`
and `imm[11]`. -/
def bLo (u : Nat) : Nat := u / 2048 % 2 + 2 * (u / 2 % 16)

/-- The B-format's `funct7` field: `imm[10:5]` and `imm[12]`. -/
def bHi (u : Nat) : Nat := u / 32 % 64 + 64 * (u / 4096 % 2)

/-- The B-format's offset field from its `rd` and `funct7` fields. -/
def bImm (lo hi : Nat) : Nat := hi / 64 % 2 * 4096 + lo % 2 * 2048 + hi % 64 * 32 + lo / 2 * 2

/-- The J-format's 20 bits above `rd` of a 21-bit offset field `u`:
`imm[19:12]`, `imm[11]`, `imm[10:1]` and `imm[20]`. -/
def jBits (u : Nat) : Nat :=
  u / 4096 % 256 + 256 * (u / 2048 % 2 + 2 * (u / 2 % 1024 + 1024 * (u / 2 ^ 20 % 2)))

/-- The J-format's offset field from its 20 bits. -/
def jImm (j : Nat) : Nat :=
  j / 256 / 2 / 1024 % 2 * 2 ^ 20 + j % 256 * 4096 + j / 256 % 2 * 2048 + j / 256 / 2 % 1024 * 2

/-! ## Opcodes and function codes -/

def BrOp.f3 : BrOp → Nat
  | .beq => 0 | .bne => 1 | .blt => 4 | .bge => 5 | .bltu => 6 | .bgeu => 7

def BrOp.ofF3 : Nat → Option BrOp
  | 0 => some .beq | 1 => some .bne | 4 => some .blt | 5 => some .bge
  | 6 => some .bltu | 7 => some .bgeu | _ => none

def LdOp.f3 : LdOp → Nat
  | .lb => 0 | .lh => 1 | .lw => 2 | .ld => 3 | .lbu => 4 | .lhu => 5 | .lwu => 6

/-- The load of a `funct3` at width `X`: `ld` and `lwu` are RV64's. -/
def LdOp.ofF3 (X : Nat) : Nat → Option LdOp
  | 0 => some .lb | 1 => some .lh | 2 => some .lw | 4 => some .lbu | 5 => some .lhu
  | 3 => if X = 64 then some .ld else none
  | 6 => if X = 64 then some .lwu else none
  | _ => none

def StOp.f3 : StOp → Nat
  | .sb => 0 | .sh => 1 | .sw => 2 | .sd => 3

def StOp.ofF3 (X : Nat) : Nat → Option StOp
  | 0 => some .sb | 1 => some .sh | 2 => some .sw
  | 3 => if X = 64 then some .sd else none
  | _ => none

def IOp.f3 : IOp → Nat
  | .addi => 0 | .slli => 1 | .slti => 2 | .sltiu => 3 | .xori => 4
  | .srli | .srai => 5 | .ori => 6 | .andi => 7

/-- The immediate field of a register-immediate operation: a shift's
amount, with bit 10 set for `srai`; otherwise the 12-bit field. -/
def IOp.imm : IOp → Int → Nat
  | .slli, n | .srli, n => n.toNat
  | .srai, n => n.toNat + 1024
  | _, n => field 12 n

def ROp.f3 : ROp → Nat
  | .add | .sub | .mul => 0 | .sll => 1 | .slt => 2 | .sltu => 3
  | .xor | .div => 4 | .srl | .sra | .divu => 5 | .or | .rem => 6 | .and | .remu => 7

def ROp.f7 : ROp → Nat
  | .sub | .sra => 32
  | .mul | .div | .divu | .rem | .remu => 1
  | _ => 0

def ROp.ofF : Nat → Nat → Option ROp
  | 0, 0 => some .add | 0, 1 => some .sll | 0, 2 => some .slt | 0, 3 => some .sltu
  | 0, 4 => some .xor | 0, 5 => some .srl | 0, 6 => some .or | 0, 7 => some .and
  | 32, 0 => some .sub | 32, 5 => some .sra
  | 1, 0 => some .mul | 1, 4 => some .div | 1, 5 => some .divu | 1, 6 => some .rem
  | 1, 7 => some .remu
  | _, _ => none

/-! ## Encoding and decoding -/

/-- The 32-bit word of an instruction (opcodes `LUI` 0x37, `AUIPC` 0x17,
`JAL` 0x6f, `JALR` 0x67, `BRANCH` 0x63, `LOAD` 0x03, `STORE` 0x23,
`OP-IMM` 0x13, `OP` 0x33; `ECALL` is the word 0x73, the opcode `SYSTEM`
with every other field zero). -/
def Instr.encode : Instr → Nat
  | .lui rd imm => uType 0x37 rd (field 20 imm)
  | .auipc rd imm => uType 0x17 rd (field 20 imm)
  | .jal rd off => uType 0x6f rd (jBits (field 21 off))
  | .jalr rd rs1 off => iType 0x67 rd 0 rs1 (field 12 off)
  | .branch o rs1 rs2 off =>
    rType 0x63 (bLo (field 13 off)) o.f3 rs1 rs2 (bHi (field 13 off))
  | .load o rd rs1 off => iType 0x03 rd o.f3 rs1 (field 12 off)
  | .store o rs1 rs2 off => rType 0x23 (field 12 off % 32) o.f3 rs1 rs2 (field 12 off / 32)
  | .opimm o rd rs1 imm => iType 0x13 rd o.f3 rs1 (o.imm imm)
  | .op o rd rs1 rs2 => rType 0x33 rd o.f3 rs1 rs2 o.f7
  | .ecall => 0x73

/-- The register-immediate operation of a `funct3` and immediate field at
width `X`. -/
def decodeOpImm (X : Nat) (rd rs1 : Reg) (f3 imm : Nat) : Option Instr :=
  let sh := imm % 64
  match f3 with
  | 0 => some (.opimm .addi rd rs1 (sext 12 imm))
  | 2 => some (.opimm .slti rd rs1 (sext 12 imm))
  | 3 => some (.opimm .sltiu rd rs1 (sext 12 imm))
  | 4 => some (.opimm .xori rd rs1 (sext 12 imm))
  | 6 => some (.opimm .ori rd rs1 (sext 12 imm))
  | 7 => some (.opimm .andi rd rs1 (sext 12 imm))
  | 1 => if imm / 64 = 0 ∧ sh < X then some (.opimm .slli rd rs1 sh) else none
  | 5 =>
    if imm / 64 = 0 ∧ sh < X then some (.opimm .srli rd rs1 sh)
    else if imm / 64 = 16 ∧ sh < X then some (.opimm .srai rd rs1 sh)
    else none
  | _ => none

/-- The instruction of a word at width `X`, if it is one this model has. -/
def decode (X : Nat) (w : Nat) : Option Instr :=
  let opc := w % 128
  let rd := w / 128 % 32
  let hi := w / 128 / 32
  let f3 := hi % 8
  let rs1 := regOf (hi / 8)
  let imm := hi / 8 / 32 % 4096
  let rs2 := regOf imm
  let f7 := imm / 32
  if opc = 0x37 then some (.lui (regOf rd) (sext 20 (hi % 2 ^ 20)))
  else if opc = 0x17 then some (.auipc (regOf rd) (sext 20 (hi % 2 ^ 20)))
  else if opc = 0x6f then some (.jal (regOf rd) (sext 21 (jImm (hi % 2 ^ 20))))
  else if opc = 0x67 then (if f3 = 0 then some (.jalr (regOf rd) rs1 (sext 12 imm)) else none)
  else if opc = 0x63 then
    (BrOp.ofF3 f3).map fun o => .branch o rs1 rs2 (sext 13 (bImm rd f7))
  else if opc = 0x03 then (LdOp.ofF3 X f3).map fun o => .load o (regOf rd) rs1 (sext 12 imm)
  else if opc = 0x23 then
    (StOp.ofF3 X f3).map fun o => .store o rs1 rs2 (sext 12 (32 * f7 + rd))
  else if opc = 0x13 then decodeOpImm X (regOf rd) rs1 f3 imm
  else if opc = 0x33 then (ROp.ofF f7 f3).map fun o => .op o (regOf rd) rs1 rs2
  else if opc = 0x73 then (if rd = 0 ∧ hi = 0 then some .ecall else none)
  else none

/-! ## Every valid instruction decodes to itself -/

theorem mod_peel {a m q : Nat} (h : a < m) : (a + m * q) % m = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem div_peel {a m q : Nat} (h : a < m) : (a + m * q) / m = q := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem regOf_val (r : Reg) : regOf r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)

theorem regOf_peel (r : Reg) (q : Nat) : regOf (r.val + 32 * q) = r := by
  apply Fin.ext
  show (r.val + 32 * q) % 32 = r.val
  exact mod_peel r.isLt

theorem field_lt (b : Nat) (n : Int) : field b n < 2 ^ b := by
  unfold field
  have hp : (0 : Int) < 2 ^ b := Int.pow_pos (by decide)
  have h1 := Int.emod_nonneg n (b := 2 ^ b) (by omega)
  have h2 := Int.emod_lt_of_pos n (b := 2 ^ b) hp
  have : ((2 : Int) ^ b) = ((2 ^ b : Nat) : Int) := by push_cast; rfl
  omega

/-- A field of a fitting immediate holds it. -/
theorem sext_field {b : Nat} (hb : b = 12 ∨ b = 13 ∨ b = 20 ∨ b = 21) {n : Int}
    (h : fits b n = true) : sext b (field b n) = n := by
  unfold fits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold sext field
  rcases hb with rfl | rfl | rfl | rfl <;> (split <;> omega)

theorem field_even {b : Nat} (hb : 0 < b) {n : Int} (h : n % 2 = 0) : field b n % 2 = 0 := by
  unfold field
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have e : ((2 : Int) ^ (c + 1)) = 2 * 2 ^ c := by rw [Int.pow_succ, Int.mul_comm]
  have hp : (0 : Int) < 2 ^ c := Int.pow_pos (by decide : (0 : Int) < 2)
  rw [e]
  have h1 := Int.emod_nonneg n (b := 2 * 2 ^ c) (by omega)
  have h3 : n % (2 * 2 ^ c) % 2 = 0 := by
    rw [Int.emod_emod_of_dvd _ (Int.dvd_mul_right 2 _)]; exact h
  omega

theorem bImm_bits {u : Nat} (hu : u < 8192) (he : u % 2 = 0) : bImm (bLo u) (bHi u) = u := by
  have e : u = 2 * (u / 2 % 16) + 32 * (u / 32 % 64) + 2048 * (u / 2048 % 2) +
      4096 * (u / 4096 % 2) := by omega
  have h1 : u / 2 % 16 < 16 := Nat.mod_lt _ (by decide)
  have h2 : u / 32 % 64 < 64 := Nat.mod_lt _ (by decide)
  have h3 : u / 2048 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h4 : u / 4096 % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold bImm bLo bHi
  generalize u / 2 % 16 = a at *
  generalize u / 32 % 64 = b at *
  generalize u / 2048 % 2 = c at *
  generalize u / 4096 % 2 = d at *
  simp (disch := omega) only [mod_peel, div_peel, Nat.mod_eq_of_lt h4]
  omega

theorem jImm_bits {u : Nat} (hu : u < 2 ^ 21) (he : u % 2 = 0) :
    jImm (jBits u) = u ∧ jBits u < 2 ^ 20 := by
  have e : u = 2 * (u / 2 % 1024) + 2048 * (u / 2048 % 2) + 4096 * (u / 4096 % 256) +
      2 ^ 20 * (u / 2 ^ 20 % 2) := by omega
  have h1 : u / 2 % 1024 < 1024 := Nat.mod_lt _ (by decide)
  have h2 : u / 2048 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : u / 4096 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h4 : u / 2 ^ 20 % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold jImm jBits
  generalize u / 2 % 1024 = a at *
  generalize u / 2048 % 2 = b at *
  generalize u / 4096 % 256 = c at *
  generalize u / 2 ^ 20 % 2 = d at *
  simp (disch := omega) only [mod_peel, div_peel, Nat.mod_eq_of_lt h4]
  omega

theorem bLo_lt (u : Nat) : bLo u < 32 := by unfold bLo; omega
theorem bHi_lt (u : Nat) : bHi u < 128 := by unfold bHi; omega

theorem BrOp.ofF3_f3 (o : BrOp) : BrOp.ofF3 o.f3 = some o := by cases o <;> rfl
theorem StOp.f3_lt (o : StOp) : o.f3 < 8 := by cases o <;> decide
theorem LdOp.f3_lt (o : LdOp) : o.f3 < 8 := by cases o <;> decide
theorem BrOp.f3_lt (o : BrOp) : o.f3 < 8 := by cases o <;> decide
theorem IOp.f3_lt (o : IOp) : o.f3 < 8 := by cases o <;> decide
theorem ROp.f3_lt (o : ROp) : o.f3 < 8 := by cases o <;> decide
theorem ROp.f7_lt (o : ROp) : o.f7 < 128 := by cases o <;> decide
theorem ROp.ofF_f (o : ROp) : ROp.ofF o.f7 o.f3 = some o := by cases o <;> rfl

theorem LdOp.ofF3_f3 {X : Nat} (o : LdOp) (h : X = 64 ∨ (o ≠ .ld ∧ o ≠ .lwu)) :
    LdOp.ofF3 X o.f3 = some o := by
  cases o <;> simp_all [LdOp.ofF3, LdOp.f3]

theorem StOp.ofF3_f3 {X : Nat} (o : StOp) (h : X = 64 ∨ o ≠ .sd) :
    StOp.ofF3 X o.f3 = some o := by
  cases o <;> simp_all [StOp.ofF3, StOp.f3]

/-- **The encoding loses nothing**: on RV32 and RV64, every valid
instruction decodes to itself. -/
theorem decode_encode {X : Nat} (hX : X = 32 ∨ X = 64) {i : Instr} (h : i.valid X = true) :
    decode X i.encode = some i := by
  cases i with
  | lui rd imm =>
    have hf := field_lt 20 imm
    simp (disch := omega) only [Instr.encode, uType, decode, mod_peel, div_peel, regOf_val,
      Nat.mod_eq_of_lt hf, sext_field (by decide) h, ↓reduceIte]
  | auipc rd imm =>
    have hf := field_lt 20 imm
    simp (disch := omega) only [Instr.encode, uType, decode, mod_peel, div_peel, regOf_val,
      Nat.reduceEqDiff, Nat.mod_eq_of_lt hf, sext_field (by decide) h, ↓reduceIte]
  | jal rd off =>
    simp only [Instr.valid, Bool.and_eq_true, beq_iff_eq] at h
    have hf := field_lt 21 off
    obtain ⟨e1, e2⟩ := jImm_bits hf (field_even (by decide) h.2)
    simp (disch := omega) only [Instr.encode, uType, decode, mod_peel, div_peel, regOf_val,
      Nat.reduceEqDiff, Nat.mod_eq_of_lt e2, e1, sext_field (by decide) h.1, ↓reduceIte]
  | jalr rd rs1 off =>
    have hf := field_lt 12 off
    simp (disch := omega) only [Instr.encode, iType, decode, mod_peel, div_peel, regOf_val,
      regOf_peel, Nat.reduceEqDiff,
      Nat.mod_eq_of_lt hf, sext_field (by decide) h, ↓reduceIte]
  | branch o rs1 rs2 off =>
    simp only [Instr.valid, Bool.and_eq_true, beq_iff_eq] at h
    have hf := field_lt 13 off
    have h1 := bLo_lt (field 13 off)
    have h2 := bHi_lt (field 13 off)
    have h3 := o.f3_lt
    have e := bImm_bits hf (field_even (by decide) h.2)
    have hb : rs2.val + 32 * bHi (field 13 off) < 4096 := by omega
    simp (disch := omega) only [Instr.encode, rType, decode, mod_peel, div_peel, regOf_peel,
      Nat.reduceEqDiff, Nat.mod_eq_of_lt hb, e, sext_field (by decide) h.1, BrOp.ofF3_f3,
      Option.map_some, ↓reduceIte]
  | load o rd rs1 off =>
    simp only [Instr.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at h
    have hf := field_lt 12 off
    have h3 := o.f3_lt
    simp (disch := omega) only [Instr.encode, iType, decode, mod_peel, div_peel, regOf_val,
      regOf_peel, Nat.reduceEqDiff,
      Nat.mod_eq_of_lt hf, sext_field (by decide) h.1, LdOp.ofF3_f3 o h.2, Option.map_some,
      ↓reduceIte]
  | store o rs1 rs2 off =>
    simp only [Instr.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at h
    have hf := field_lt 12 off
    have h3 := o.f3_lt
    have h1 : field 12 off % 32 < 32 := Nat.mod_lt _ (by decide)
    have h2 : field 12 off / 32 < 128 := by omega
    have hb : rs2.val + 32 * (field 12 off / 32) < 4096 := by omega
    simp (disch := omega) only [Instr.encode, rType, decode, mod_peel, div_peel, regOf_peel,
      Nat.reduceEqDiff, Nat.mod_eq_of_lt hb, Nat.div_add_mod, sext_field (by decide) h.1,
      StOp.ofF3_f3 o h.2, Option.map_some, ↓reduceIte]
  | opimm o rd rs1 imm =>
    cases o with
    | slli | srli | srai =>
      simp only [Instr.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt : imm.toNat < X := by omega
      have e0 : ((imm.toNat : Nat) : Int) = imm := Int.toNat_of_nonneg h.1
      have h64 : imm.toNat < 64 := by omega
      have hb : imm.toNat + 1024 < 4096 := by omega
      have e1 : (imm.toNat + 1024) % 64 = imm.toNat := by omega
      have e2 : (imm.toNat + 1024) / 64 = 16 := by omega
      simp (disch := omega) only [Instr.encode, iType, IOp.imm, IOp.f3, decode, decodeOpImm,
        mod_peel, div_peel, regOf_val, regOf_peel, Nat.reduceEqDiff, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt (Nat.lt_trans h64 (by decide : 64 < 4096)), Nat.mod_eq_of_lt h64,
        Nat.div_eq_of_lt h64, e1, e2, e0, hlt, and_self, and_true, ↓reduceIte]
    | addi | slti | sltiu | xori | ori | andi =>
      have hf := field_lt 12 imm
      simp (disch := omega) only [Instr.encode, iType, IOp.imm, IOp.f3, decode, decodeOpImm,
        mod_peel, div_peel, regOf_val, regOf_peel, Nat.reduceEqDiff, Nat.mod_eq_of_lt hf,
        sext_field (by decide) h, ↓reduceIte]
  | op o rd rs1 rs2 =>
    have h3 := o.f3_lt
    have h2 := o.f7_lt
    have hb : rs2.val + 32 * o.f7 < 4096 := by omega
    simp (disch := omega) only [Instr.encode, rType, decode, mod_peel, div_peel, regOf_val,
      regOf_peel, Nat.reduceEqDiff, Nat.mod_eq_of_lt hb, ROp.ofF_f, Option.map_some, ↓reduceIte]
  | ecall => rfl

theorem rType_lt {opc rd f3 rs1 rs2 f7 : Nat} (h1 : opc < 128) (h2 : rd < 32) (h3 : f3 < 8)
    (h4 : rs1 < 32) (h5 : rs2 < 32) (h6 : f7 < 128) : rType opc rd f3 rs1 rs2 f7 < 2 ^ 32 := by
  unfold rType; omega

theorem iType_lt {opc rd f3 rs1 imm : Nat} (h1 : opc < 128) (h2 : rd < 32) (h3 : f3 < 8)
    (h4 : rs1 < 32) (h5 : imm < 4096) : iType opc rd f3 rs1 imm < 2 ^ 32 := by
  unfold iType; omega

theorem uType_lt {opc rd imm : Nat} (h1 : opc < 128) (h2 : rd < 32) (h3 : imm < 2 ^ 20) :
    uType opc rd imm < 2 ^ 32 := by
  unfold uType; omega

/-- A valid instruction's word has 32 bits. -/
theorem encode_lt {X : Nat} (hX : X = 32 ∨ X = 64) {i : Instr} (h : i.valid X = true) :
    i.encode < 2 ^ 32 := by
  cases i with
  | lui rd imm | auipc rd imm => exact uType_lt (by decide) rd.isLt (field_lt 20 imm)
  | jal rd off =>
    simp only [Instr.valid, Bool.and_eq_true, beq_iff_eq] at h
    exact uType_lt (by decide) rd.isLt (jImm_bits (field_lt 21 off) (field_even (by decide) h.2)).2
  | jalr rd rs1 off => exact iType_lt (by decide) rd.isLt (by decide) rs1.isLt (field_lt 12 off)
  | branch o rs1 rs2 off =>
    exact rType_lt (by decide) (bLo_lt _) o.f3_lt rs1.isLt rs2.isLt (bHi_lt _)
  | load o rd rs1 off => exact iType_lt (by decide) rd.isLt o.f3_lt rs1.isLt (field_lt 12 off)
  | store o rs1 rs2 off =>
    have := field_lt 12 off
    exact rType_lt (by decide) (Nat.mod_lt _ (by decide)) o.f3_lt rs1.isLt rs2.isLt (by omega)
  | opimm o rd rs1 imm =>
    refine iType_lt (by decide) rd.isLt o.f3_lt rs1.isLt ?_
    cases o <;> simp only [Instr.valid, Bool.and_eq_true, decide_eq_true_eq] at h <;>
      simp only [IOp.imm] <;> first | exact field_lt 12 imm | omega
  | op o rd rs1 rs2 => exact rType_lt (by decide) rd.isLt o.f3_lt rs1.isLt rs2.isLt o.f7_lt
  | ecall => decide

/-- The four bytes of an instruction, little-endian, as it lies in memory
(chapter "RV32I", "Memory"; instructions are stored as 16-bit parcels in
little-endian order). -/
def Instr.bytes (i : Instr) : List UInt8 := safecc.C.Mem.leBytes 4 i.encode

end safecc.Rv
