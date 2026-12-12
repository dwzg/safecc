#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Writes tests/Layout/rv64.c and tests/Layout/rv32.c: random structures and
# unions with bit-fields, and static assertions about their sizes, their
# alignments and the offsets of the members that are no bit-fields.
#
# The numbers come from the rule below, which is the one of the System V
# ABI that the RISC-V psABI takes over: bit-fields are allocated from the
# least significant bit on; a bit-field lies inside a unit of its declared
# type, aligned as that type; a bit-field of width 0 ends the unit; the
# declared type of a named bit-field counts for the alignment of the
# structure. scripts/difftest-run.sh has clang check the files for both
# targets, and safecc.
import random

def types(target):
    long = 8 if target == 'rv64' else 4
    return {'char': 1, 'signed char': 1, 'unsigned char': 1, 'short': 2, 'unsigned short': 2,
            'int': 4, 'unsigned': 4, 'long': long, 'unsigned long': long, 'long long': 8,
            'unsigned long long': 8, '_Bool': 1}

def up(n, a):
    return (n + a - 1) // a * a

def layout(members, target, union):
    """Size, alignment, and the offsets of the members that are no bit-fields."""
    sizes = types(target)
    bitpos = 0
    align = 1
    offsets = []
    end = 0
    for m in members:
        unit = sizes[m[0]] * 8
        if union:
            bitpos = 0
        if len(m) == 3:                     # (type, name or None, width)
            width = m[2]
            if width == 0:
                bitpos = up(bitpos, unit)
            else:
                if bitpos // unit != (bitpos + width - 1) // unit:
                    bitpos = up(bitpos, unit)
                bitpos += width
                if m[1] is not None:
                    align = max(align, unit // 8)
        else:                               # (type, name)
            bitpos = up(up(bitpos, 8), unit)
            offsets.append(bitpos // 8)
            bitpos += unit
            align = max(align, unit // 8)
        end = max(end, bitpos)
    return up(up(end if union else bitpos, 8) // 8, align), align, offsets

def members(rnd, target):
    names = list(types(target).keys())
    ms = []
    named = False
    for j in range(rnd.randint(1, 7)):
        ty = rnd.choice(names)
        if rnd.random() < 0.65:
            most = 1 if ty == '_Bool' else types(target)[ty] * 8
            r = rnd.random()
            if r < 0.12:
                ms.append((ty, None, 0))
            elif r < 0.25:
                ms.append((ty, None, rnd.randint(1, most)))
            else:
                ms.append((ty, 'b%d' % j, rnd.randint(1, most)))
                named = True
        else:
            ms.append((ty, 'm%d' % j))
            named = True
    if not named:
        ms.append(('char', 'z'))
    return ms

def text(i, ms, target, union):
    kw = 'union' if union else 'struct'
    s = '%s s%d {\n' % (kw, i)
    for m in ms:
        if len(m) == 3:
            s += '  %s %s : %d;\n' % (m[0], m[1] or '', m[2])
        else:
            s += '  %s %s;\n' % (m[0], m[1])
    s += '};\n'
    size, align, offsets = layout(ms, target, union)
    s += '_Static_assert(sizeof(%s s%d) == %d, "size s%d");\n' % (kw, i, size, i)
    s += '_Static_assert(_Alignof(%s s%d) == %d, "align s%d");\n' % (kw, i, align, i)
    plain = [m for m in ms if len(m) == 2]
    for m, off in zip(plain, offsets):
        s += '_Static_assert(offsetof(%s s%d, %s) == %d, "off s%d.%s");\n' % (kw, i, m[1], off, i, m[1])
    return s

HEAD = '''/* The layout of structures and unions with bit-fields (C17 6.7.2.1p11,
   implementation-defined) on %s: sizes, alignments and the offsets of
   the members that are no bit-fields, as the RISC-V psABI has them. The
   numbers are those of clang for this target, which scripts/difftest-run.sh
   checks again where clang has the target. Written by
   scripts/gen-layout-tests.py. */
#include <stddef.h>
'''

for target, seed, name in (('rv64', 11, 'RV64 (LP64)'), ('rv32', 12, 'RV32 (ILP32)')):
    rnd = random.Random(seed)
    out = HEAD % name
    for i in range(150):
        ms = members(rnd, target)
        out += text(i, ms, target, rnd.random() < 0.2)
    out += 'int main(void) { return 0; }\n'
    with open('tests/Layout/%s.c' % target, 'w') as f:
        f.write(out)
