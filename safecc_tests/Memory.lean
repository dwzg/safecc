-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc
import safecc_tests.Util

/-! Unit tests for the memory model. -/

open safecc.C safecc.C.Mem

private def dm := DataModel.lp64

private def isOk {α : Type} : Except UB α → Bool
  | .ok _ => true
  | .error _ => false

private def errOf {α : Type} : Except UB α → Option UB
  | .ok _ => none
  | .error e => some e

/-- Two `int[4]` arrays, `a` (id 0) and `b` (id 1). -/
private def setup : Mem × Pointer × Pointer := Id.run do
  let m := Mem.empty 64
  let some (m, a) := m.alloc .object 16 4 false | return (m, .null, .null)
  let some (m, b) := m.alloc .object 16 4 false | return (m, .null, .null)
  let pa : Pointer := ⟨.alloc a, m.allocs[a]!.base⟩
  let pb : Pointer := ⟨.alloc b, m.allocs[b]!.base⟩
  return (m, pa, pb)

private def m0 := setup.1
private def pa := setup.2.1
private def pb := setup.2.2

-- Allocations are separated by a gap, and addresses are aligned.
#guard pa.addr == 4096
#guard pb.addr > pa.addr + 16
#guard pb.addr % 4 == 0

-- Store an int, load it back.
private def m1 := (m0.storeBytes pa (encodeInt 4 (-5)) 4).toOption.get!
#guard (do let bs ← m1.loadBytes pa 4 4; decodeInt dm .int bs) == .ok (-5)
#guard (do let bs ← m1.loadBytes pa 4 4; decodeInt dm .uint bs) == .ok 4294967291

-- Uninitialised reads, out-of-bounds and misaligned accesses are UB.
#guard errOf (do let bs ← m0.loadBytes pa 4 4; decodeInt dm .int bs) == some .uninitialized
#guard errOf (m0.loadBytes { pa with addr := pa.addr + 16 } 4 4) == some .outOfBounds
#guard errOf (m0.loadBytes { pa with addr := pa.addr + 2 } 4 4) == some .misaligned
#guard errOf (m0.loadBytes .null 4 4) == some .invalidDeref

-- A pointer with a's provenance cannot reach b, even at b's address.
#guard errOf (m0.loadBytes { pa with addr := pb.addr } 4 4) == some .outOfBounds

-- Pointer arithmetic: one past the end is fine, two past is UB.
#guard isOk (m0.ptrAdd pa 4 4)
#guard errOf (m0.ptrAdd pa 5 4) == some .outOfBounds
#guard errOf (m0.ptrAdd pa (-1) 4) == some .outOfBounds
#guard m0.ptrDiff ((m0.ptrAdd pa 3 4).toOption.get!) pa 4 == .ok 3
#guard errOf (m0.ptrDiff pb pa 4) == some .subDifferentObjects
#guard errOf (m0.ptrRel pa pb) == some .cmpDifferentObjects

-- After the lifetime ends, every use is UB.
#guard errOf ((m1.kill 0).loadBytes pa 4 4) == some .deadObject
#guard errOf ((m1.kill 0).ptrAdd pa 1 4) == some .deadObject
#guard errOf ((m1.kill 0).ptrEq pa pb) == some .deadObject

-- Integer-to-pointer conversion only recovers provenance from exposed
-- allocations (PNVI-ae).
#guard (m0.intToPtr pa.addr).prov == .empty
private def m2 := (m0.ptrToInt pa).1
#guard (m2.intToPtr pa.addr).prov == .alloc 0
#guard (m2.intToPtr (pa.addr + 16)).prov == .alloc 0        -- one past the end
#guard (m2.intToPtr pb.addr).prov == .empty                  -- b was never exposed
#guard m2.intToPtr 0 == Pointer.null

-- A pointer stored and reloaded keeps its provenance.
private def m3 := (m0.storeBytes pb (encodePtr 8 pa) 4 |>.toOption).get!
#guard (do let bs ← m3.loadBytes pb 8 4; m3.decodePtr bs) == .ok pa
