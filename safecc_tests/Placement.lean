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
def downward (top : Nat) : Placement := fun _ slots size align =>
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
#guard baseOf ((mk fun _ _ _ _ => 0).alloc .object 4 4 false) == none        -- first page
#guard baseOf ((mk fun _ _ _ _ => 8194).alloc .object 4 4 false) == none     -- misaligned
#guard baseOf ((mk fun _ _ _ _ => 2 ^ 64 - 4).alloc .object 4 4 false) == none  -- past the limit
private def o0 := (((mk fun _ _ _ _ => 8192).alloc .object 16 4 false).get!).1
#guard baseOf (o0.alloc .object 4 4 false) == none                         -- overlaps
#guard baseOf ((o0.kill 0).alloc .object 4 4 false) == some 8192           -- dead: reusable
#guard baseOf ({ o0 with place := fun _ _ _ _ => 8192 + 16 }.alloc .object 4 4 false) == none
#guard baseOf ({ o0 with place := fun _ _ _ _ => 8192 + 20 }.alloc .object 4 4 false) == some 8212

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

/-! ## The stack oracle of pass 8 -/

-- Each object goes `Stack.room size` bytes below the lowest live one: one
-- byte away, aligned to 16. A dead object's space is reused.
private def s0 := (((mk (Placement.stack 65536 (2 ^ 20 + 4))).alloc .object 16 8 false).get!).1
#guard s0.allocs[0]!.base == 65536 - 32
#guard baseOf (s0.alloc .object 1 1 false) == some (65536 - 32 - 16)
#guard baseOf ((s0.kill 0).alloc .object 1 1 false) == some (65536 - 16)
-- The functions lie apart, from the multiple of 16 at or below `code`, and
-- do not move the objects.
private def s1 := ((s0.alloc (.function "f") 1 1 true).get!).1
#guard s1.allocs[1]!.base == 2 ^ 20
#guard baseOf (s1.alloc (.function "g") 1 1 true) == some (2 ^ 20 + 16)
#guard baseOf (s1.alloc .object 1 1 false) == some (65536 - 32 - 16)
#guard Compiler.Stack.room 16 == 32 ∧ Compiler.Stack.room 15 == 16 ∧ Compiler.Stack.room 0 == 16

open Difftest.DSL in
/-- A program whose exit status depends on where objects lie: the
distances between two locals and between a parameter and a local. -/
def addrs : Program := { funs := [
    fn "f" tLong [("a", tInt)] (.block [("z", tInt)]
      (ret (sub (.cast (ptr tInt) tLong (.addrOf (.var "a")))
        (.cast (ptr tInt) tLong (.addrOf (.var "z"))) .long))),
    mainFn [("x", tInt), ("y", tInt), ("d", tLong)] (seqs [
      set "d" (sub (.cast (ptr tInt) tLong (.addrOf (.var "x")))
        (.cast (ptr tInt) tLong (.addrOf (.var "y"))) .long) tLong,
      ret (.cast tLong tInt (add (mul (rd "d" tLong) (.intConst .long 10) .long)
        (callF "f" tLong [tInt] [i 1]) .long))])] }

/-- The program through passes 1 to 8, run with the stack below `2^31`. -/
def stackRun (t : Target) (prog : Program) : Except Stop Int :=
  match Compiler.Pipeline.toAbi t prog >>= Compiler.Stack.trProg t with
  | .ok kp => Compiler.Stk.runProgram t kp (2 ^ 31) (pf := { code := 2 ^ 31 })
  | .error e => .error (.stuck e)

-- On the stack, `y` lies 16 bytes below `x`, and `z` 16 bytes below `a`:
-- the interpreter with the stack oracle and the compiled program agree. With
-- the default oracle, objects go upwards instead.
#guard exitsWith (runProgram Target.rv64 addrs 1000 (Compiler.Stk.stackPlatform { code := 2 ^ 31 } (2 ^ 31)))
  176
#guard exitsWith (stackRun Target.rv64 addrs) 176
#guard exitsWith (stackRun Target.rv32 addrs) 176
#guard exitsWith (runProgram Target.rv64 addrs 1000) (-88)

end PlacementTests
