-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Difftest.Programs

/-!
# Allocation oracles

Addresses are a choice of the platform (`Platform.place`). These tests use a
second oracle that grows downwards like a stack and reuses the space of
dead objects, and oracles that give addresses that do not fit.
-/

open safecc safecc.C

namespace PlacementTests

/-- Place each allocation just below the lowest live one, starting below
`top`. Dead objects' space is reused. -/
def downward (top : Nat) : Placement := fun slots size align =>
  let low := slots.foldl (fun l s => if s.live then min l s.base else l) top
  (low - size - 1) / align * align

private def mk (pl : Placement) : Mem := Mem.empty 64 pl

private def baseOf (r : Option (Mem × AllocId)) : Option Nat :=
  r.map fun (m, id) => m.allocs[id]!.base

-- The default oracle reproduces a bump allocator from address 4096.
#guard baseOf ((mk Placement.bump).alloc .object 16 4 false) == some 4096

-- A downward oracle: the second object lies below the first, at least one
-- byte away, and a dead object's space is reused.
private def d0 := (((mk (downward 65536)).alloc .object 16 8 false).get!).1
#guard d0.allocs[0]!.base == 65536 - 24
#guard baseOf (d0.alloc .object 16 8 false) == some (65536 - 48)
#guard baseOf ((d0.kill 0).alloc .object 16 8 false) == some (65536 - 24)

-- Answers that do not fit mean the address space is exhausted.
#guard baseOf ((mk fun _ _ _ => 0).alloc .object 4 4 false) == none        -- first page
#guard baseOf ((mk fun _ _ _ => 8194).alloc .object 4 4 false) == none     -- misaligned
#guard baseOf ((mk fun _ _ _ => 2 ^ 64 - 4).alloc .object 4 4 false) == none  -- past the limit
private def o0 := (((mk fun _ _ _ => 8192).alloc .object 16 4 false).get!).1
#guard baseOf (o0.alloc .object 4 4 false) == none                         -- overlaps
#guard baseOf ((o0.kill 0).alloc .object 4 4 false) == some 8192           -- dead: reusable
#guard baseOf ({ o0 with place := fun _ _ _ => 8192 + 16 }.alloc .object 4 4 false) == none
#guard baseOf ({ o0 with place := fun _ _ _ => 8192 + 20 }.alloc .object 4 4 false) == some 8212

/-- A platform with the downward oracle. -/
def stackPf : Platform := { place := downward (2 ^ 32) }

def exitsWith (r : Except Stop Int) (c : Int) : Bool :=
  match r with
  | .ok v => v == c
  | _ => false

-- Programs without UB behave the same under either oracle, in both
-- semantics.
#guard exitsWith (runProgram Target.rv64 Difftest.gcd.prog 2000 stackPf) 21
#guard exitsWith (runProgram Target.rv64 Difftest.primes.prog 100000 stackPf) 155
#guard exitsWith (runProgram Target.rv64 Difftest.duff.prog 10000 stackPf) 247
#guard exitsWith (Machine.runProgram Target.rv64 Difftest.gotoLoops.prog 100000 stackPf) 112
#guard exitsWith (Machine.runProgram Target.rv32 Difftest.primes.prog 1000000 stackPf) 155

end PlacementTests
