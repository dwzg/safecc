-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Target
import safecc.C.Integers

/-!
# The freestanding headers

A freestanding implementation provides `<float.h>`, `<iso646.h>`,
`<limits.h>`, `<stdalign.h>`, `<stdarg.h>`, `<stdbool.h>`, `<stddef.h>`,
`<stdint.h>` and `<stdnoreturn.h>` (C17 §4p6). safecc builds them in, and
generates the integer types and limits from the target's data model, so
they agree with the implementation-defined values the semantics uses
(J.3.5, `safecc.C.DataModel`).

* `size_t` and `ptrdiff_t` (§7.19) are the integer types of a pointer's
  size: `unsigned int` and `int` on RV32, `unsigned long` and `long` on
  RV64, as in the RISC-V ELF psABI; `wchar_t` is `int`.
* The exact-width types of `<stdint.h>` (§7.20.1.1) take the first of
  `signed char`, `short`, `int`, `long` and `long long` of their size;
  `intmax_t` and `intptr_t` likewise.
* Each limit is a constant of the type its macro must have after the
  integer promotions (§5.2.4.2.1p1, §7.20.2p2).
* `<float.h>` describes IEEE 754 binary32, binary64 and binary128 for
  `float`, `double` and `long double` (RISC-V psABI), with the limits as
  hexadecimal floating constants (§5.2.4.2.2).
* `offsetof(type, member)` (§7.19p3) expands to
  `((size_t)&((type *)0)->member)`, which is in the grammar of
  expressions; the elaborator has to take it as an integer constant
  expression (§6.6p10 allows other forms of constant expressions).
* `<stdarg.h>` (§7.16): the arguments after the named ones are in a block
  of 8-byte slots (`safecc.Front.Elab.slotPtr`), and a `va_list` points
  to the next one. `va_start` assigns the address of the first, which the
  elaborator knows as `__safecc_va_start`; `va_arg` steps over the slots
  of its type and reads the argument there. An argument of a type that
  is aligned to 16 bytes is at an address that is a multiple of 16
  (`safecc.Front.Elab.slotAt`): `va_arg` first steps over a slot that is
  not.
-/

namespace safecc.Front

open safecc.C

/-- The lines of a header. -/
def mkHeader (guard : String) (ls : List String) : String :=
  "#ifndef " ++ guard ++ "\n#define " ++ guard ++ "\n" ++ String.join (ls.map (· ++ "\n")) ++
    "#endif\n"

/-- The first signed kind of `n` bytes among `ks`. -/
def kindOfSize (dm : DataModel) (n : Nat) (ks : List IntKind) : IntKind :=
  (ks.find? fun k => dm.sizeOf k == n).getD .llong

/-- The suffix of a constant of kind `k` (§6.4.4.1); none for the kinds
that promote to `int`. -/
def suffixOf : IntKind → String
  | .uint => "U" | .long => "L" | .ulong => "UL" | .llong => "LL" | .ullong => "ULL" | _ => ""

/-- The largest value of `k`, as a constant of its promoted type. -/
def maxLit (dm : DataModel) (k : IntKind) : String := s!"{dm.maxValue k}{suffixOf k}"

/-- The smallest value of signed `k`, written as `(-MAX-1)`. -/
def minLit (dm : DataModel) (k : IntKind) : String := s!"(-{dm.maxValue k}{suffixOf k}-1)"

/-- `<limits.h>` (§5.2.4.2.1). -/
def limitsH (dm : DataModel) : String :=
  mkHeader "__SAFECC_LIMITS_H" <|
    [s!"#define CHAR_BIT {DataModel.charBit}",
     s!"#define SCHAR_MIN {minLit dm .schar}", s!"#define SCHAR_MAX {maxLit dm .schar}",
     s!"#define UCHAR_MAX {maxLit dm .uchar}",
     s!"#define CHAR_MIN {if dm.charIsSigned then minLit dm .schar else "0"}",
     s!"#define CHAR_MAX {if dm.charIsSigned then maxLit dm .schar else maxLit dm .uchar}",
     "#define MB_LEN_MAX 4",
     s!"#define SHRT_MIN {minLit dm .short}", s!"#define SHRT_MAX {maxLit dm .short}",
     s!"#define USHRT_MAX {maxLit dm .ushort}",
     s!"#define INT_MIN {minLit dm .int}", s!"#define INT_MAX {maxLit dm .int}",
     s!"#define UINT_MAX {maxLit dm .uint}",
     s!"#define LONG_MIN {minLit dm .long}", s!"#define LONG_MAX {maxLit dm .long}",
     s!"#define ULONG_MAX {maxLit dm .ulong}",
     s!"#define LLONG_MIN {minLit dm .llong}", s!"#define LLONG_MAX {maxLit dm .llong}",
     s!"#define ULLONG_MAX {maxLit dm .ullong}"]

/-- The kinds of `<stdint.h>`'s types. -/
def exactKind (dm : DataModel) (bits : Nat) : IntKind :=
  kindOfSize dm (bits / 8) [.schar, .short, .int, .long, .llong]

def ptrKind (dm : DataModel) : IntKind := kindOfSize dm dm.sizeofPointer [.int, .long, .llong]

def maxKind (dm : DataModel) : IntKind := kindOfSize dm 8 [.long, .llong]

/-- `<stdint.h>` (§7.20). -/
def stdintH (dm : DataModel) : String :=
  let types := [8, 16, 32, 64].flatMap fun n =>
    let k := exactKind dm n
    let u := k.toUnsigned
    [s!"typedef {k.cName} int{n}_t;", s!"typedef {u.cName} uint{n}_t;",
     s!"typedef {k.cName} int_least{n}_t;", s!"typedef {u.cName} uint_least{n}_t;",
     s!"typedef {k.cName} int_fast{n}_t;", s!"typedef {u.cName} uint_fast{n}_t;"]
  let lims := [8, 16, 32, 64].flatMap fun n =>
    let k := exactKind dm n
    let u := k.toUnsigned
    ["", "_LEAST", "_FAST"].flatMap fun w =>
      [s!"#define INT{w}{n}_MIN {minLit dm k}", s!"#define INT{w}{n}_MAX {maxLit dm k}",
       s!"#define UINT{w}{n}_MAX {maxLit dm u}"]
  let p := ptrKind dm
  let mx := maxKind dm
  let consts := [8, 16, 32, 64].flatMap fun n =>
    let k := exactKind dm n
    [s!"#define INT{n}_C(c) c{if suffixOf k = "" then "" else " ## " ++ suffixOf k}",
     s!"#define UINT{n}_C(c) c{if suffixOf k.toUnsigned = "" then "" else " ## " ++ suffixOf k.toUnsigned}"]
  mkHeader "__SAFECC_STDINT_H" <| types ++
    [s!"typedef {p.cName} intptr_t;", s!"typedef {p.toUnsigned.cName} uintptr_t;",
     s!"typedef {mx.cName} intmax_t;", s!"typedef {mx.toUnsigned.cName} uintmax_t;"] ++ lims ++
    [s!"#define INTPTR_MIN {minLit dm p}", s!"#define INTPTR_MAX {maxLit dm p}",
     s!"#define UINTPTR_MAX {maxLit dm p.toUnsigned}",
     s!"#define INTMAX_MIN {minLit dm mx}", s!"#define INTMAX_MAX {maxLit dm mx}",
     s!"#define UINTMAX_MAX {maxLit dm mx.toUnsigned}",
     s!"#define PTRDIFF_MIN {minLit dm p}", s!"#define PTRDIFF_MAX {maxLit dm p}",
     s!"#define SIG_ATOMIC_MIN {minLit dm .int}", s!"#define SIG_ATOMIC_MAX {maxLit dm .int}",
     s!"#define SIZE_MAX {maxLit dm p.toUnsigned}",
     s!"#define WCHAR_MIN {minLit dm .int}", s!"#define WCHAR_MAX {maxLit dm .int}",
     s!"#define WINT_MIN 0U", s!"#define WINT_MAX {maxLit dm .uint}"] ++ consts ++
    [s!"#define INTMAX_C(c) c ## {suffixOf mx}", s!"#define UINTMAX_C(c) c ## {suffixOf mx.toUnsigned}"]

/-- `<stddef.h>` (§7.19). -/
def stddefH (dm : DataModel) : String :=
  let p := ptrKind dm
  mkHeader "__SAFECC_STDDEF_H"
    [s!"typedef {p.cName} ptrdiff_t;", s!"typedef {p.toUnsigned.cName} size_t;",
     "typedef struct { long long __safecc_ll; long double __safecc_ld; } max_align_t;",
     "typedef int wchar_t;",
     "#define NULL ((void *)0)",
     "#define offsetof(type, member) ((size_t)&((type *)0)->member)"]

/-- `<stdbool.h>` (§7.18). -/
def stdboolH : String :=
  mkHeader "__SAFECC_STDBOOL_H"
    ["#define bool _Bool", "#define true 1", "#define false 0",
     "#define __bool_true_false_are_defined 1"]

/-- `<stdalign.h>` (§7.15). -/
def stdalignH : String :=
  mkHeader "__SAFECC_STDALIGN_H"
    ["#define alignas _Alignas", "#define alignof _Alignof",
     "#define __alignas_is_defined 1", "#define __alignof_is_defined 1"]

/-- `<stdnoreturn.h>` (§7.23). -/
def stdnoreturnH : String := mkHeader "__SAFECC_STDNORETURN_H" ["#define noreturn _Noreturn"]

/-- `<iso646.h>` (§7.9). -/
def iso646H : String :=
  mkHeader "__SAFECC_ISO646_H"
    ["#define and &&", "#define and_eq &=", "#define bitand &", "#define bitor |",
     "#define compl ~", "#define not !", "#define not_eq !=", "#define or ||",
     "#define or_eq |=", "#define xor ^", "#define xor_eq ^="]

/-- `<stdarg.h>` (§7.16). `va_start`, `va_copy` and `va_end` are void
expressions (§7.16.1.2p1, §7.16.1.3p1, §7.16.1.4p1): casts to `void`, not in
parentheses, as no operator that takes a void expression binds more tightly
than a cast (§6.5). -/
def stdargH : String :=
  mkHeader "__SAFECC_STDARG_H"
    ["typedef unsigned long long *va_list;",
     "#define va_start(ap, parmN) (void)(sizeof(parmN), (ap) = __safecc_va_start)",
     "#define va_arg(ap, type) (*(type *)(((ap) += (_Alignof(type) > 8 && ((unsigned long)(ap) & 8) != 0) \
        + (sizeof(type) + 7) / 8) - (sizeof(type) + 7) / 8))",
     "#define va_copy(dest, src) (void)((dest) = (src))",
     "#define va_end(ap) (void)(ap)"]

/-- `<float.h>` (§5.2.4.2.2) for IEEE 754 binary32, binary64 and binary128. -/
def floatH : String :=
  mkHeader "__SAFECC_FLOAT_H"
    ["#define FLT_ROUNDS 1", "#define FLT_EVAL_METHOD 0",
     "#define FLT_HAS_SUBNORM 1", "#define DBL_HAS_SUBNORM 1", "#define LDBL_HAS_SUBNORM 1",
     "#define FLT_RADIX 2",
     "#define FLT_MANT_DIG 24", "#define DBL_MANT_DIG 53", "#define LDBL_MANT_DIG 113",
     "#define FLT_DECIMAL_DIG 9", "#define DBL_DECIMAL_DIG 17", "#define LDBL_DECIMAL_DIG 36",
     "#define DECIMAL_DIG 36",
     "#define FLT_DIG 6", "#define DBL_DIG 15", "#define LDBL_DIG 33",
     "#define FLT_MIN_EXP (-125)", "#define DBL_MIN_EXP (-1021)", "#define LDBL_MIN_EXP (-16381)",
     "#define FLT_MIN_10_EXP (-37)", "#define DBL_MIN_10_EXP (-307)",
     "#define LDBL_MIN_10_EXP (-4931)",
     "#define FLT_MAX_EXP 128", "#define DBL_MAX_EXP 1024", "#define LDBL_MAX_EXP 16384",
     "#define FLT_MAX_10_EXP 38", "#define DBL_MAX_10_EXP 308", "#define LDBL_MAX_10_EXP 4932",
     "#define FLT_MAX 0x1.fffffep+127F", "#define DBL_MAX 0x1.fffffffffffffp+1023",
     "#define LDBL_MAX 0x1.ffffffffffffffffffffffffffffp+16383L",
     "#define FLT_EPSILON 0x1p-23F", "#define DBL_EPSILON 0x1p-52",
     "#define LDBL_EPSILON 0x1p-112L",
     "#define FLT_MIN 0x1p-126F", "#define DBL_MIN 0x1p-1022", "#define LDBL_MIN 0x1p-16382L",
     "#define FLT_TRUE_MIN 0x1p-149F", "#define DBL_TRUE_MIN 0x1p-1074",
     "#define LDBL_TRUE_MIN 0x1p-16494L"]

/-- `<safecc.h>`: what safecc adds to the language. `__counted_by(n)` is
a keyword of safecc; for another compiler the header makes it a macro
that expands to nothing, so that a program with it is a program of the
standard there (`include/safecc.h` has these lines as a file, for such a
compiler). -/
def safeccH : String :=
  "\n".intercalate
    ["#ifndef __safecc__", "#ifndef __counted_by", "#define __counted_by(n)", "#endif", "#endif", ""]

/-- The built-in header of a name, for target `t`. -/
def builtinHeader (t : Target) : String → Option String
  | "safecc.h" => some safeccH
  | "limits.h" => some (limitsH t.dataModel)
  | "stdint.h" => some (stdintH t.dataModel)
  | "stddef.h" => some (stddefH t.dataModel)
  | "stdbool.h" => some stdboolH
  | "stdalign.h" => some stdalignH
  | "stdnoreturn.h" => some stdnoreturnH
  | "iso646.h" => some iso646H
  | "stdarg.h" => some stdargH
  | "float.h" => some floatH
  | _ => none

end safecc.Front
