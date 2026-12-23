-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-!
# Undefined behaviour

Every operation of the semantics that can have undefined behaviour returns
`Except UB α`. Each constructor names one kind of UB and its C17 clause.
-/

namespace safecc.C

/-- Kinds of undefined behaviour detected by the semantics. -/
inductive UB where
  /-- Signed integer overflow (§6.5p5). -/
  | signedOverflow
  /-- Division or remainder by zero (§6.5.5p5). -/
  | divByZero
  /-- Quotient not representable, for example `INT_MIN / -1` (§6.5.5p6). -/
  | divOverflow
  /-- Shift count negative or not less than the width (§6.5.7p3). -/
  | shiftCount
  /-- Left shift of a negative value, or result not representable (§6.5.7p4). -/
  | shiftOverflow
  /-- Indirection through a null or invalid pointer (§6.5.3.2p4). -/
  | invalidDeref
  /-- Access or pointer arithmetic outside the object (§6.5.6p8). -/
  | outOfBounds
  /-- Use of an object after its lifetime has ended (§6.2.4p2). -/
  | deadObject
  /-- Access through a misaligned pointer (§6.3.2.3p7). -/
  | misaligned
  /-- Modification of a read-only object, such as a string literal or a
  `const` object (§6.4.5p7, §6.7.3p6). -/
  | writeReadOnly
  /-- Use of an indeterminate (uninitialised) value. This is conservative;
  see `docs/planning/03-semantics.md` decision 5 (§6.3.2.1p2). -/
  | uninitialized
  /-- Pointer arithmetic on a pointer that does not point into an object
  (§6.5.6p8). -/
  | arithNoObject
  /-- Subtraction of pointers into different objects (§6.5.6p9). -/
  | subDifferentObjects
  /-- Relational comparison of pointers into different objects (§6.5.8p5). -/
  | cmpDifferentObjects
  /-- Pointer difference not representable in `ptrdiff_t` (§6.5.6p9). -/
  | ptrDiffOverflow
  /-- Pointer converted to an integer type that cannot hold it (§6.3.2.3p6). -/
  | ptrToIntRange
  /-- Call through a pointer whose function type does not match, or with the
  wrong number of arguments (§6.5.2.2p6, §6.5.2.2p9). -/
  | callMismatch
  /-- The caller uses the value of a function that reached its closing `}`
  without returning a value (§6.9.1p12). -/
  | missingReturn
  /-- Call through a pointer that does not designate a function
  (§6.5.2.2p9, §6.3.2.3p8). -/
  | notAFunction
  /-- The conversion of a floating value to an integer type that cannot
  represent its integral part, an infinity or a NaN among them (§6.3.1.4p1). -/
  | floatToInt
  deriving DecidableEq, Repr, Inhabited

/-- The C17 clause that makes the behaviour undefined. -/
def UB.clause : UB → String
  | .signedOverflow => "6.5p5"
  | .divByZero => "6.5.5p5"
  | .divOverflow => "6.5.5p6"
  | .shiftCount => "6.5.7p3"
  | .shiftOverflow => "6.5.7p4"
  | .invalidDeref => "6.5.3.2p4"
  | .outOfBounds => "6.5.6p8"
  | .deadObject => "6.2.4p2"
  | .misaligned => "6.3.2.3p7"
  | .writeReadOnly => "6.7.3p6"
  | .uninitialized => "6.3.2.1p2"
  | .arithNoObject => "6.5.6p8"
  | .subDifferentObjects => "6.5.6p9"
  | .cmpDifferentObjects => "6.5.8p5"
  | .ptrDiffOverflow => "6.5.6p9"
  | .ptrToIntRange => "6.3.2.3p6"
  | .callMismatch => "6.5.2.2p9"
  | .missingReturn => "6.9.1p12"
  | .notAFunction => "6.5.2.2p9"
  | .floatToInt => "6.3.1.4p1"

end safecc.C
