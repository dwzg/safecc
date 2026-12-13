#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""bare-shim.py ELF OUT [ADDR]

The execution environment of a bare-metal test, as machine code for the
address ADDR (0x80000000 if not given: the start of the memory of QEMU's
`virt` machine, where a hart starts in machine mode).

An executable of safecc ends with an environment call (`ecall`) that
carries the exit status in a0: the request to the execution environment
to end the program. On Linux the kernel takes it. On a machine without
one, something else has to; for the tests it is these twenty
instructions, which are not compiled by safecc and are no part of what
its theorems are about. They

  - set the trap vector (mtvec) to the handler below,
  - jump to the entry point of the executable ELF, and
  - in the handler, end the machine with the status in a0 (255 for a
    trap that is not an environment call) by a write to the test device
    of the `virt` machine at 0x100000: 0x5555 for the status 0, and the
    status times 0x10000 plus 0x3333 otherwise.

The encodings are those of the RISC-V Instruction Set Manual, volume I
(RV32I base, the same for RV64I here) and volume II (mtvec, mcause).
"""
import struct
import sys

elf, out = sys.argv[1], sys.argv[2]
base = int(sys.argv[3], 0) if len(sys.argv) > 3 else 0x80000000
header = open(elf, 'rb').read(64)
# e_entry, at offset 24 of the ELF header, of the size of the class
entry = struct.unpack_from('<Q' if header[4] == 2 else '<I', header, 24)[0]

T0, T1, A0 = 5, 6, 10


def U(op, rd, imm):
    return ((imm & 0xfffff) << 12) | (rd << 7) | op


def I(op, f3, rd, rs1, imm):
    return ((imm & 0xfff) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op


def R(f7, rs2, rs1, f3, rd):
    return (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | 0x33


def S(f3, rs1, rs2, imm):
    return ((((imm >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12)
            | ((imm & 0x1f) << 7) | 0x23)


def B(f3, rs1, rs2, off):
    return ((((off >> 12) & 1) << 31) | (((off >> 5) & 0x3f) << 25) | (rs2 << 20)
            | (rs1 << 15) | (f3 << 12) | (((off >> 1) & 0xf) << 8)
            | (((off >> 11) & 1) << 7) | 0x63)


def J(rd, off):
    return ((((off >> 20) & 1) << 31) | (((off >> 1) & 0x3ff) << 21)
            | (((off >> 11) & 1) << 20) | (((off >> 12) & 0xff) << 12) | (rd << 7) | 0x6f)


off = entry - (base + 12)
if not -2**31 <= off < 2**31 - 0x800:
    sys.exit('bare-shim: the entry point is too far from the shim')
code = [
    U(0x17, T0, 0),                 # 0: auipc t0, 0
    I(0x13, 0, T0, T0, 20),         # 4: addi  t0, t0, 20     (the handler)
    I(0x73, 1, 0, T0, 0x305),       # 8: csrw  mtvec, t0
    U(0x17, T1, (off + 0x800) >> 12),   # 12: auipc t1, hi(entry)
    I(0x67, 0, 0, T1, off & 0xfff),     # 16: jr    lo(entry)(t1)
    # the handler
    I(0x73, 2, T0, 0, 0x342),       # 20: csrr  t0, mcause
    I(0x13, 0, T1, 0, 11),          # 24: li    t1, 11         (ecall from machine mode)
    B(0, T0, T1, 8),                # 28: beq   t0, t1, +8
    I(0x13, 0, A0, 0, 255),         # 32: li    a0, 255        (any other trap)
    I(0x13, 7, A0, A0, 0xff),       # 36: andi  a0, a0, 255
    U(0x37, T0, 0x5),               # 40: lui   t0, 0x5
    I(0x13, 0, T0, T0, 0x555),      # 44: addi  t0, t0, 0x555  (0x5555: status 0)
    B(0, A0, 0, 16),                # 48: beqz  a0, +16
    I(0x13, 1, A0, A0, 16),         # 52: slli  a0, a0, 16
    U(0x37, T0, 0x3),               # 56: lui   t0, 0x3
    I(0x13, 0, T0, T0, 0x333),      # 60: addi  t0, t0, 0x333  (0x3333: another status)
    R(0, T0, A0, 6, A0),            # 64: or    a0, a0, t0
    U(0x37, T1, 0x100),             # 68: lui   t1, 0x100      (the test device)
    S(2, T1, A0, 0),                # 72: sw    a0, 0(t1)
    J(0, 0),                        # 76: j     .
]
open(out, 'wb').write(b''.join(struct.pack('<I', c) for c in code))
