-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Encode

/-!
# Encoding RISC-V instructions

Every operation and the extremes of every immediate, encoded by
`Instr.encode`, against the words `llvm-mc --show-encoding` gives for the
same assembly (`-triple=riscv32` or `riscv64` for `ld`, `lwu`, `sd` and
shifts by more than 31, `-mattr=+m`), and decoded back.
-/

namespace EncodeTests

open safecc.Rv

#guard Instr.encode (.lui 5 (0)) = 0x000002b7 -- lui x5, 0
#guard Instr.encode (.auipc 29 (0)) = 0x00000e97 -- auipc x29, 0
#guard Instr.encode (.lui 5 (1)) = 0x000012b7 -- lui x5, 1
#guard Instr.encode (.auipc 29 (1)) = 0x00001e97 -- auipc x29, 1
#guard Instr.encode (.lui 5 (524287)) = 0x7ffff2b7 -- lui x5, 524287
#guard Instr.encode (.auipc 29 (524287)) = 0x7ffffe97 -- auipc x29, 524287
#guard Instr.encode (.lui 5 (-524288)) = 0x800002b7 -- lui x5, 524288
#guard Instr.encode (.auipc 29 (-524288)) = 0x80000e97 -- auipc x29, 524288
#guard Instr.encode (.lui 5 (-1)) = 0xfffff2b7 -- lui x5, 1048575
#guard Instr.encode (.auipc 29 (-1)) = 0xfffffe97 -- auipc x29, 1048575
#guard Instr.encode (.jal 1 (0)) = 0x000000ef -- jal x1, 0
#guard Instr.encode (.jal 1 (2)) = 0x002000ef -- jal x1, 2
#guard Instr.encode (.jal 1 (-2)) = 0xfffff0ef -- jal x1, -2
#guard Instr.encode (.jal 1 (2046)) = 0x7fe000ef -- jal x1, 2046
#guard Instr.encode (.jal 1 (2048)) = 0x001000ef -- jal x1, 2048
#guard Instr.encode (.jal 1 (4096)) = 0x000010ef -- jal x1, 4096
#guard Instr.encode (.jal 1 (1048574)) = 0x7ffff0ef -- jal x1, 1048574
#guard Instr.encode (.jal 1 (-1048576)) = 0x800000ef -- jal x1, -1048576
#guard Instr.encode (.jal 1 (-4)) = 0xffdff0ef -- jal x1, -4
#guard Instr.encode (.jal 1 (1234)) = 0x4d2000ef -- jal x1, 1234
#guard Instr.encode (.jalr 0 1 (0)) = 0x00008067 -- jalr x0, 0(x1)
#guard Instr.encode (.jalr 0 1 (-1)) = 0xfff08067 -- jalr x0, -1(x1)
#guard Instr.encode (.jalr 0 1 (2047)) = 0x7ff08067 -- jalr x0, 2047(x1)
#guard Instr.encode (.jalr 0 1 (-2048)) = 0x80008067 -- jalr x0, -2048(x1)
#guard Instr.encode (.jalr 0 1 (100)) = 0x06408067 -- jalr x0, 100(x1)
#guard Instr.encode (.branch .beq 10 11 (-8)) = 0xfeb50ce3 -- beq x10, x11, -8
#guard Instr.encode (.branch .bne 10 11 (-8)) = 0xfeb51ce3 -- bne x10, x11, -8
#guard Instr.encode (.branch .blt 10 11 (-8)) = 0xfeb54ce3 -- blt x10, x11, -8
#guard Instr.encode (.branch .bge 10 11 (-8)) = 0xfeb55ce3 -- bge x10, x11, -8
#guard Instr.encode (.branch .bltu 10 11 (-8)) = 0xfeb56ce3 -- bltu x10, x11, -8
#guard Instr.encode (.branch .bgeu 10 11 (-8)) = 0xfeb57ce3 -- bgeu x10, x11, -8
#guard Instr.encode (.branch .beq 31 1 (2)) = 0x001f8163 -- beq x31, x1, 2
#guard Instr.encode (.branch .beq 31 1 (4094)) = 0x7e1f8fe3 -- beq x31, x1, 4094
#guard Instr.encode (.branch .beq 31 1 (-4096)) = 0x801f8063 -- beq x31, x1, -4096
#guard Instr.encode (.branch .beq 31 1 (2048)) = 0x001f80e3 -- beq x31, x1, 2048
#guard Instr.encode (.branch .beq 31 1 (-2)) = 0xfe1f8fe3 -- beq x31, x1, -2
#guard Instr.encode (.branch .beq 31 1 (30)) = 0x001f8f63 -- beq x31, x1, 30
#guard Instr.encode (.load .lb 7 2 (-16)) = 0xff010383 -- lb x7, -16(x2)
#guard Instr.encode (.load .lh 7 2 (-16)) = 0xff011383 -- lh x7, -16(x2)
#guard Instr.encode (.load .lw 7 2 (-16)) = 0xff012383 -- lw x7, -16(x2)
#guard Instr.encode (.load .lbu 7 2 (-16)) = 0xff014383 -- lbu x7, -16(x2)
#guard Instr.encode (.load .lhu 7 2 (-16)) = 0xff015383 -- lhu x7, -16(x2)
#guard Instr.encode (.load .ld 7 2 (2047)) = 0x7ff13383 -- ld x7, 2047(x2)
#guard Instr.encode (.load .lwu 7 2 (2047)) = 0x7ff16383 -- lwu x7, 2047(x2)
#guard Instr.encode (.store .sb 2 9 (-2048)) = 0x80910023 -- sb x9, -2048(x2)
#guard Instr.encode (.store .sh 2 9 (-2048)) = 0x80911023 -- sh x9, -2048(x2)
#guard Instr.encode (.store .sw 2 9 (-2048)) = 0x80912023 -- sw x9, -2048(x2)
#guard Instr.encode (.store .sd 8 31 (1000)) = 0x3ff43423 -- sd x31, 1000(x8)
#guard Instr.encode (.store .sw 8 31 (31)) = 0x01f42fa3 -- sw x31, 31(x8)
#guard Instr.encode (.store .sw 8 31 (32)) = 0x03f42023 -- sw x31, 32(x8)
#guard Instr.encode (.opimm .addi 12 13 (-1)) = 0xfff68613 -- addi x12, x13, -1
#guard Instr.encode (.opimm .addi 12 13 (2047)) = 0x7ff68613 -- addi x12, x13, 2047
#guard Instr.encode (.opimm .slti 12 13 (-1)) = 0xfff6a613 -- slti x12, x13, -1
#guard Instr.encode (.opimm .slti 12 13 (2047)) = 0x7ff6a613 -- slti x12, x13, 2047
#guard Instr.encode (.opimm .sltiu 12 13 (-1)) = 0xfff6b613 -- sltiu x12, x13, -1
#guard Instr.encode (.opimm .sltiu 12 13 (2047)) = 0x7ff6b613 -- sltiu x12, x13, 2047
#guard Instr.encode (.opimm .xori 12 13 (-1)) = 0xfff6c613 -- xori x12, x13, -1
#guard Instr.encode (.opimm .xori 12 13 (2047)) = 0x7ff6c613 -- xori x12, x13, 2047
#guard Instr.encode (.opimm .ori 12 13 (-1)) = 0xfff6e613 -- ori x12, x13, -1
#guard Instr.encode (.opimm .ori 12 13 (2047)) = 0x7ff6e613 -- ori x12, x13, 2047
#guard Instr.encode (.opimm .andi 12 13 (-1)) = 0xfff6f613 -- andi x12, x13, -1
#guard Instr.encode (.opimm .andi 12 13 (2047)) = 0x7ff6f613 -- andi x12, x13, 2047
#guard Instr.encode (.opimm .slli 3 4 (31)) = 0x01f21193 -- slli x3, x4, 31
#guard Instr.encode (.opimm .slli 3 4 (63)) = 0x03f21193 -- slli x3, x4, 63
#guard Instr.encode (.opimm .srli 3 4 (31)) = 0x01f25193 -- srli x3, x4, 31
#guard Instr.encode (.opimm .srli 3 4 (63)) = 0x03f25193 -- srli x3, x4, 63
#guard Instr.encode (.opimm .srai 3 4 (31)) = 0x41f25193 -- srai x3, x4, 31
#guard Instr.encode (.opimm .srai 3 4 (63)) = 0x43f25193 -- srai x3, x4, 63
#guard Instr.encode (.op .add 30 29 28) = 0x01ce8f33 -- add x30, x29, x28
#guard Instr.encode (.op .sub 30 29 28) = 0x41ce8f33 -- sub x30, x29, x28
#guard Instr.encode (.op .sll 30 29 28) = 0x01ce9f33 -- sll x30, x29, x28
#guard Instr.encode (.op .slt 30 29 28) = 0x01ceaf33 -- slt x30, x29, x28
#guard Instr.encode (.op .sltu 30 29 28) = 0x01cebf33 -- sltu x30, x29, x28
#guard Instr.encode (.op .xor 30 29 28) = 0x01cecf33 -- xor x30, x29, x28
#guard Instr.encode (.op .srl 30 29 28) = 0x01cedf33 -- srl x30, x29, x28
#guard Instr.encode (.op .sra 30 29 28) = 0x41cedf33 -- sra x30, x29, x28
#guard Instr.encode (.op .or 30 29 28) = 0x01ceef33 -- or x30, x29, x28
#guard Instr.encode (.op .and 30 29 28) = 0x01ceff33 -- and x30, x29, x28
#guard Instr.encode (.op .mul 30 29 28) = 0x03ce8f33 -- mul x30, x29, x28
#guard Instr.encode (.op .div 30 29 28) = 0x03cecf33 -- div x30, x29, x28
#guard Instr.encode (.op .divu 30 29 28) = 0x03cedf33 -- divu x30, x29, x28
#guard Instr.encode (.op .rem 30 29 28) = 0x03ceef33 -- rem x30, x29, x28
#guard Instr.encode (.op .remu 30 29 28) = 0x03ceff33 -- remu x30, x29, x28
#guard decode 32 0x000002b7 == some (.lui 5 (0))
#guard decode 32 0x00000e97 == some (.auipc 29 (0))
#guard decode 32 0x000012b7 == some (.lui 5 (1))
#guard decode 32 0x00001e97 == some (.auipc 29 (1))
#guard decode 32 0x7ffff2b7 == some (.lui 5 (524287))
#guard decode 32 0x7ffffe97 == some (.auipc 29 (524287))
#guard decode 32 0x800002b7 == some (.lui 5 (-524288))
#guard decode 32 0x80000e97 == some (.auipc 29 (-524288))
#guard decode 32 0xfffff2b7 == some (.lui 5 (-1))
#guard decode 32 0xfffffe97 == some (.auipc 29 (-1))
#guard decode 32 0x000000ef == some (.jal 1 (0))
#guard decode 32 0x002000ef == some (.jal 1 (2))
#guard decode 32 0xfffff0ef == some (.jal 1 (-2))
#guard decode 32 0x7fe000ef == some (.jal 1 (2046))
#guard decode 32 0x001000ef == some (.jal 1 (2048))
#guard decode 32 0x000010ef == some (.jal 1 (4096))
#guard decode 32 0x7ffff0ef == some (.jal 1 (1048574))
#guard decode 32 0x800000ef == some (.jal 1 (-1048576))
#guard decode 32 0xffdff0ef == some (.jal 1 (-4))
#guard decode 32 0x4d2000ef == some (.jal 1 (1234))
#guard decode 32 0x00008067 == some (.jalr 0 1 (0))
#guard decode 32 0xfff08067 == some (.jalr 0 1 (-1))
#guard decode 32 0x7ff08067 == some (.jalr 0 1 (2047))
#guard decode 32 0x80008067 == some (.jalr 0 1 (-2048))
#guard decode 32 0x06408067 == some (.jalr 0 1 (100))
#guard decode 32 0xfeb50ce3 == some (.branch .beq 10 11 (-8))
#guard decode 32 0xfeb51ce3 == some (.branch .bne 10 11 (-8))
#guard decode 32 0xfeb54ce3 == some (.branch .blt 10 11 (-8))
#guard decode 32 0xfeb55ce3 == some (.branch .bge 10 11 (-8))
#guard decode 32 0xfeb56ce3 == some (.branch .bltu 10 11 (-8))
#guard decode 32 0xfeb57ce3 == some (.branch .bgeu 10 11 (-8))
#guard decode 32 0x001f8163 == some (.branch .beq 31 1 (2))
#guard decode 32 0x7e1f8fe3 == some (.branch .beq 31 1 (4094))
#guard decode 32 0x801f8063 == some (.branch .beq 31 1 (-4096))
#guard decode 32 0x001f80e3 == some (.branch .beq 31 1 (2048))
#guard decode 32 0xfe1f8fe3 == some (.branch .beq 31 1 (-2))
#guard decode 32 0x001f8f63 == some (.branch .beq 31 1 (30))
#guard decode 32 0xff010383 == some (.load .lb 7 2 (-16))
#guard decode 32 0xff011383 == some (.load .lh 7 2 (-16))
#guard decode 32 0xff012383 == some (.load .lw 7 2 (-16))
#guard decode 32 0xff014383 == some (.load .lbu 7 2 (-16))
#guard decode 32 0xff015383 == some (.load .lhu 7 2 (-16))
#guard decode 64 0x7ff13383 == some (.load .ld 7 2 (2047))
#guard decode 64 0x7ff16383 == some (.load .lwu 7 2 (2047))
#guard decode 32 0x80910023 == some (.store .sb 2 9 (-2048))
#guard decode 32 0x80911023 == some (.store .sh 2 9 (-2048))
#guard decode 32 0x80912023 == some (.store .sw 2 9 (-2048))
#guard decode 64 0x3ff43423 == some (.store .sd 8 31 (1000))
#guard decode 32 0x01f42fa3 == some (.store .sw 8 31 (31))
#guard decode 32 0x03f42023 == some (.store .sw 8 31 (32))
#guard decode 32 0xfff68613 == some (.opimm .addi 12 13 (-1))
#guard decode 32 0x7ff68613 == some (.opimm .addi 12 13 (2047))
#guard decode 32 0xfff6a613 == some (.opimm .slti 12 13 (-1))
#guard decode 32 0x7ff6a613 == some (.opimm .slti 12 13 (2047))
#guard decode 32 0xfff6b613 == some (.opimm .sltiu 12 13 (-1))
#guard decode 32 0x7ff6b613 == some (.opimm .sltiu 12 13 (2047))
#guard decode 32 0xfff6c613 == some (.opimm .xori 12 13 (-1))
#guard decode 32 0x7ff6c613 == some (.opimm .xori 12 13 (2047))
#guard decode 32 0xfff6e613 == some (.opimm .ori 12 13 (-1))
#guard decode 32 0x7ff6e613 == some (.opimm .ori 12 13 (2047))
#guard decode 32 0xfff6f613 == some (.opimm .andi 12 13 (-1))
#guard decode 32 0x7ff6f613 == some (.opimm .andi 12 13 (2047))
#guard decode 32 0x01f21193 == some (.opimm .slli 3 4 (31))
#guard decode 64 0x03f21193 == some (.opimm .slli 3 4 (63))
#guard decode 32 0x01f25193 == some (.opimm .srli 3 4 (31))
#guard decode 64 0x03f25193 == some (.opimm .srli 3 4 (63))
#guard decode 32 0x41f25193 == some (.opimm .srai 3 4 (31))
#guard decode 64 0x43f25193 == some (.opimm .srai 3 4 (63))
#guard decode 32 0x01ce8f33 == some (.op .add 30 29 28)
#guard decode 32 0x41ce8f33 == some (.op .sub 30 29 28)
#guard decode 32 0x01ce9f33 == some (.op .sll 30 29 28)
#guard decode 32 0x01ceaf33 == some (.op .slt 30 29 28)
#guard decode 32 0x01cebf33 == some (.op .sltu 30 29 28)
#guard decode 32 0x01cecf33 == some (.op .xor 30 29 28)
#guard decode 32 0x01cedf33 == some (.op .srl 30 29 28)
#guard decode 32 0x41cedf33 == some (.op .sra 30 29 28)
#guard decode 32 0x01ceef33 == some (.op .or 30 29 28)
#guard decode 32 0x01ceff33 == some (.op .and 30 29 28)
#guard decode 32 0x03ce8f33 == some (.op .mul 30 29 28)
#guard decode 32 0x03cecf33 == some (.op .div 30 29 28)
#guard decode 32 0x03cedf33 == some (.op .divu 30 29 28)
#guard decode 32 0x03ceef33 == some (.op .rem 30 29 28)
#guard decode 32 0x03ceff33 == some (.op .remu 30 29 28)

-- the environment call
#guard decode 64 0x00000073 == some .ecall
#guard decode 32 0x00000073 == some .ecall
#guard Instr.ecall.bytes = [0x73, 0, 0, 0]

-- words this model does not have
#guard decode 64 0x00100073 == none -- ebreak
#guard decode 64 0x00001073 == none -- csrrw x0, 0, x0
#guard decode 32 0x0020b383 == none -- ld on RV32
#guard decode 32 0x03f21193 == none -- slli by 63 on RV32
#guard decode 64 0x0000003b == none -- addw x0, x0, x0, a W operation

end EncodeTests
