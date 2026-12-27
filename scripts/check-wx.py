#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check that no page of an executable is both writable and executable, and that its
code uses the registers gp, sp and tp only as the safety manual says of handlers.

    check-wx.py FILE...      read the program headers of each ELF file
    check-wx.py --self-test  the check must fail on planted faults

It reads the files with no help of safecc: the theorem is
`safecc.Compiler.compile_wx`, about the file as `Elf.parse` reads it.
Besides the permissions, the entry point must be in an executable segment,
and an executable segment must have bytes of the file.

A handler of an interrupt or a signal runs between two instructions of the program
(docs/safety-manual, C17 5.2.3). So nothing of the program may be below `sp`, where the
handler's objects go, nor above `tp`, where its frames and return addresses go, and `gp`
may be written by the start only, so that the handler may have buffers of its own
there. The instructions are decoded one by one (`misuse`): no theorem says this.
"""
import struct
import sys

PAGE = 4096
R, W, X = 4, 2, 1


def segments(f):
    """The entry point and the PT_LOAD segments: address, size in the file,
    size in memory, flags."""
    if f[:4] != b"\x7fELF":
        raise ValueError("not an ELF file")
    if f[4] == 2:
        entry, phoff = struct.unpack_from("<QQ", f, 24)
        phentsize, phnum = struct.unpack_from("<HH", f, 54)
        fields = "<IIQQQQQQ"  # type flags offset vaddr paddr filesz memsz align
        order = (0, 3, 5, 6, 1)
    else:
        entry, phoff = struct.unpack_from("<II", f, 24)
        phentsize, phnum = struct.unpack_from("<HH", f, 42)
        fields = "<IIIIIIII"  # type offset vaddr paddr filesz memsz flags align
        order = (0, 2, 4, 5, 6)
    segs = []
    for i in range(phnum):
        h = struct.unpack_from(fields, f, phoff + i * phentsize)
        ty, va, fs, ms, fl = (h[k] for k in order)
        if ty == 1 and ms > 0:
            segs.append((va, fs, ms, fl))
    return entry, segs


def fault(f):
    """Why the file is not acceptable, or None."""
    entry, segs = segments(f)
    pages = lambda s: (s[0] // PAGE, (s[0] + s[2] - 1) // PAGE)
    for s in segs:
        if s[3] & W and s[3] & X:
            return f"the segment at {s[0]:#x} is writable and executable"
        if s[3] & X and s[1] == 0:
            return f"the executable segment at {s[0]:#x} has no code"
    for s in segs:
        for u in segs:
            if s[3] & W and u[3] & X:
                (a, b), (c, d) = pages(s), pages(u)
                if a <= d and c <= b:
                    return f"the writable segment at {s[0]:#x} and the executable one at {u[0]:#x} share a page"
    if not any(s[3] & X and s[0] <= entry < s[0] + s[2] for s in segs):
        return "the entry point is not in an executable segment"
    return None


RA, SP, GP, TP = 1, 2, 3, 4
# the return addresses are in a region of their own, as far above the slots of their
# frames (`Layout.frameRoom`)
ROOM = 1 << 24


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) & 1 else x


def misuse(words, entry):
    """Why the code `words`, pairs of an address and an instruction in the order of the
    addresses, does not keep to what a handler relies on, or None. The start is the code
    from `entry` to the first call."""
    start, prev = False, (0, 0)
    for a, w in words:
        op, rd, f3, rs1, rs2 = w & 0x7F, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31
        if a == entry:
            start = True
        imm = signed(w >> 20, 12)
        if op == 0x23:
            imm = signed(w >> 25 << 5 | rd, 12)
        # a load or a store, or an address that is computed: the one before may have made
        # its base, `lui r, HI` and `add r, r, tp`
        if op in (0x03, 0x23):
            p1, p2 = prev
            far = p1 & 0x7F == 0x33 and p1 >> 7 & 31 == rs1 and p2 & 0x7F == 0x37 and p2 >> 7 & 31 == rs1
            base = {p1 >> 15 & 31, p1 >> 20 & 31} - {rs1} if far else {rs1}
            off = signed(p2 & 0xFFFFF000, 32) + imm if far else imm
            reg = rd if op == 0x03 else rs2
            if base == {TP} and off >= 0 and not (reg == RA and off < ROOM):
                return f"{a:#x}: an access above tp, at {off}, that is not to a return address of an open frame"
            if base == {SP} and off < 0:
                return f"{a:#x}: an access below sp, at {off}"
        if op not in (0x23, 0x63, 0x0F) and not start:
            if rd == GP:
                return f"{a:#x}: gp is written outside the start"
            if rd == TP and not (op in (0x13, 0x33) and f3 == 0 and TP in (rs1, rs2)):
                return f"{a:#x}: tp is written, and not moved"
            if rd == SP and not (op in (0x13, 0x33) and f3 == 0 and SP in (rs1, rs2)):
                return f"{a:#x}: sp is written, and not moved"
        if op == 0x6F and rd == RA or op == 0x67 and rd == RA:
            start = False
        prev = (w, prev[0])
    return None


def code(f):
    """The instructions of the executable segments with their addresses."""
    if f[4] == 2:
        phoff, = struct.unpack_from("<Q", f, 32)
        size, num = struct.unpack_from("<HH", f, 54)
    else:
        phoff, = struct.unpack_from("<I", f, 28)
        size, num = struct.unpack_from("<HH", f, 42)
    for i in range(num):
        h = phoff + i * size
        if f[4] == 2:
            ty, fl, off, va, _, fs = struct.unpack_from("<IIQQQQ", f, h)
        else:
            ty, off, va, _, fs, _, fl = struct.unpack_from("<IIIIIII", f, h)
        if ty == 1 and fl & X:
            for k in range(0, fs - 3, 4):
                yield va + k, struct.unpack_from("<I", f, off + k)[0]


def elf64(entry, segs):
    head = b"\x7fELF\x02\x01\x01" + bytes(9)
    head += struct.pack("<HHIQQQIHHHHHH", 2, 243, 1, entry, 64, 0, 0, 64, 56, len(segs), 64, 0, 0)
    return head + b"".join(
        struct.pack("<IIQQQQQQ", 1, fl, 0, va, va, fs, ms, PAGE) for va, fs, ms, fl in segs)


def self_test():
    code, data = (0x10000, 16, 16, R | X), (0x20000, 0, 4096, R | W)
    cases = [
        (True, 0x10000, [code, data]),
        (False, 0x10000, [code, (0x20000, 0, 4096, R | W | X)]),
        (False, 0x10000, [code, (0x10800, 0, 16, R | W)]),
        (False, 0x20000, [code, data]),
    ]
    for ok, entry, segs in cases:
        if (fault(elf64(entry, segs)) is None) != ok:
            sys.exit(f"wx      FAIL self-test: {segs}")
    # li gp; call; then one instruction or some: addi sp, sp, -16; sd ra, 0x7f0(tp); ...
    begin = [0x000101B7, 0x00000097, 0x000080E7]
    for ok, body in [
        (True, [0xFF010113, 0x00113023]),  # addi sp, sp, -16; sd ra, 0(sp)
        (True, [0x01020213, 0x7E123823]),  # addi tp, tp, 16; sd ra, 0x7f0(tp)
        (True, [0x00001EB7, 0x004E8EB3, 0x001EB023]),  # lui t4, 1; add t4, t4, tp; sd ra, 0(t4)
        (False, [0xFEA13C23]),  # sd a0, -8(sp)
        (False, [0x00A23023]),  # sd a0, 0(tp)
        (True, [0x01000EB7, 0x004E8EB3, 0xFE1EBC23]),  # lui t4, 0x1000; add t4, t4, tp; sd ra, -8(t4)
        (False, [0x01000EB7, 0x004E8EB3, 0x001EB023]),  # lui t4, 0x1000; add t4, t4, tp; sd ra, 0(t4)
        (False, [0x00001EB7, 0x004E8EB3, 0x00AEB023]),  # lui t4, 1; add t4, t4, tp; sd a0, 0(t4)
        (False, [0x00823503]),  # ld a0, 8(tp)
        (False, [0x000101B7]),  # lui gp, 0x10
        (False, [0x00050213]),  # mv tp, a0
        (False, [0x00050113]),  # mv sp, a0
    ]:
        words = [(0x10000 + 4 * i, w) for i, w in enumerate(begin + body)]
        if (misuse(words, 0x10000) is None) != ok:
            sys.exit(f"wx      FAIL self-test: {[hex(w) for w in body]}")
    print("wx      ok   self-test: planted faults are found")


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    if not sys.argv[1:]:
        sys.exit("wx      FAIL no files")
    bad = 0
    for path in sys.argv[1:]:
        with open(path, "rb") as h:
            f = h.read()
            why = fault(f) or misuse(code(f), segments(f)[0])
        if why:
            print(f"wx      FAIL {path}: {why}")
            bad += 1
    if bad:
        sys.exit(1)
    print(f"wx      ok   {len(sys.argv) - 1} executables have no page that is writable and executable, and use gp, sp and tp as a handler needs")


main()
