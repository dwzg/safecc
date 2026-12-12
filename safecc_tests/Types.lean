-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc

/-!
Unit tests for type layout. `scripts/difftest-layout.sh` checks the same
layouts against Clang for real RISC-V targets.
-/

open safecc.C

private def dm := DataModel.lp64

/-- `struct S { char c; int i; char d; long l; };` -/
private def sDef : CompositeDef :=
  { kind := .struct, tag := "S",
    members := [⟨"c", .int .char⟩, ⟨"i", .int .int⟩, ⟨"d", .int .char⟩, ⟨"l", .int .long⟩] }

/-- `union U { char c[5]; int i; };` -/
private def uDef : CompositeDef :=
  { kind := .union, tag := "U", members := [⟨"c", .array (.int .char) 5⟩, ⟨"i", .int .int⟩] }

private def env : TypeEnv := (TypeEnv.define dm [] sDef).bind (TypeEnv.define dm · uDef) |>.getD []

#guard sizeOf? dm env (.composite .struct "S") == some 24
#guard alignOf? dm env (.composite .struct "S") == some 8
#guard (memberOffset? env .struct "S" "i").map (·.1) == some 4
#guard (memberOffset? env .struct "S" "d").map (·.1) == some 8
#guard (memberOffset? env .struct "S" "l").map (·.1) == some 16
#guard sizeOf? dm env (.composite .union "U") == some 8
#guard sizeOf? dm env (.array (.composite .struct "S") 3) == some 72
#guard sizeOf? dm env .void == none
#guard sizeOf? dm env (.composite .struct "Undefined") == none

-- Redefinition, empty structs and duplicate members are rejected.
#guard (TypeEnv.define dm env sDef).isNone
private def emptyDef : CompositeDef := { kind := .struct, tag := "E", members := [] }
private def dupDef : CompositeDef :=
  { kind := .struct, tag := "D", members := [⟨"x", .int .int⟩, ⟨"x", .int .int⟩] }
private def selfDef : CompositeDef :=
  { kind := .struct, tag := "L", members := [⟨"next", .composite .struct "L"⟩] }
private def listDef : CompositeDef :=
  { kind := .struct, tag := "L", members := [⟨"next", .pointer {} (.composite .struct "L")⟩] }

#guard (TypeEnv.define dm [] emptyDef).isNone
-- A least alignment: `struct A { _Alignas(4) char c; unsigned char b[2]; };`
private def alignedDef (k : CompositeKind) (a : Nat) : CompositeDef :=
  { kind := k, tag := "A", members := [⟨"c", .int .char⟩, ⟨"b", .array (.int .uchar) 2⟩], align := a }
#guard ((TypeEnv.define dm [] (alignedDef .struct 4)).map fun e =>
  (sizeOf? dm e (.composite .struct "A"), alignOf? dm e (.composite .struct "A"),
    (memberOffset? e .struct "A" "b").map (·.1))) == some (some 4, some 4, some 1)
#guard ((TypeEnv.define dm [] (alignedDef .union 8)).map fun e =>
  (sizeOf? dm e (.composite .union "A"), alignOf? dm e (.composite .union "A"))) == some (some 8, some 8)
#guard ((TypeEnv.define dm [] (alignedDef .struct 1)).map fun e =>
  (sizeOf? dm e (.composite .struct "A"), alignOf? dm e (.composite .struct "A"))) == some (some 3, some 1)
#guard (TypeEnv.define dm [] (alignedDef .struct 3)).isNone
#guard (TypeEnv.define dm [] (alignedDef .struct 0)).isNone
#guard (TypeEnv.define dm [] dupDef).isNone
-- A struct cannot contain itself (incomplete type), but it can point to itself.
#guard (TypeEnv.define dm [] selfDef).isNone
#guard (TypeEnv.define dm [] listDef).isSome
#guard (CType.pointer { const := true } (.int .char)).render == "char const *"
#guard (CType.function .void [.int .int, .pointer {} .void] true).render == "void(int, void *, ...)"

-- Type equality is decidable.
#guard (CType.pointer {} (.int .int)) == (CType.pointer {} (.int .int))
#guard (CType.function .void [.int .int] false) != (CType.function .void [.int .uint] false)
