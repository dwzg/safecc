#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check that no page of an executable is both writable and executable.

    check-wx.py FILE...      read the program headers of each ELF file
    check-wx.py --self-test  the check must fail on planted faults

It reads the files with no help of safecc: the theorem is
`safecc.Compiler.compile_wx`, about the file as `Elf.parse` reads it.
Besides the permissions, the entry point must be in an executable segment,
and an executable segment must have bytes of the file.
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
    print("wx      ok   self-test: planted faults are found")


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    if not sys.argv[1:]:
        sys.exit("wx      FAIL no files")
    bad = 0
    for path in sys.argv[1:]:
        with open(path, "rb") as h:
            why = fault(h.read())
        if why:
            print(f"wx      FAIL {path}: {why}")
            bad += 1
    if bad:
        sys.exit(1)
    print(f"wx      ok   {len(sys.argv) - 1} executables have no page that is writable and executable")


main()
