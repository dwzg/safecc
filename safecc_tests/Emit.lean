-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc
import safecc_tests.Volatile

/-!
# RISC-V code: devices

The UART program of `safecc_tests/Volatile.lean`, compiled by passes 1 to
10, runs on the RISC-V model with the same device trace as in the C
semantics (`Interp.deviceEvents`: every access there reaches the device,
and the values are bytes). The status register is read until the device
is ready, then "Hi" is sent; the exit status is the number of polls.
-/

namespace EmitTests

open safecc safecc.C VolatileTests

def top : Nat := 2 ^ 26
def frameRoom : Nat := 2 ^ 16

/-- Compile `prog` for `t` and run its code with the frame budget of pass 9
on platform `pf`. -/
def runCode (t : Target) (prog : Program) (pf : Platform) : Except String (Int × List Event) := do
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  let cb := Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)
  let pf := { pf with frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom, code := cb }
  Compiler.Emit.runProgram t fp top (Compiler.Frame.bufEnd fp) fb cb 1000000 pf

#guard match runCode Target.rv64 hello uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

#guard match runCode Target.rv32 hello uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

/-- The byte a `_Bool` store of 7 writes at an offset that does not fit in
12 bits: the converted value, 1 (§6.3.1.2), and not a byte of the address. -/
def boolFarStore (t : Target) : Option UInt8 :=
  let cfg : Rv.Config :=
    { xlen := t.xlen, code := fun _ => none, platform := { uart with devices := [] }, halt := 0 }
  let E : Compiler.Emit.Env := { dm := t.dataModel, glob := fun _ => 0, fn := fun _ => 0, room := 0 }
  let s0 : Rv.State :=
    ⟨0, fun r => if r.val = 5 then 8192 else if r.val = 6 then 7 else 0, fun _ => 0, []⟩
  match (Compiler.Emit.trOp t.xlen E (.store (.int .bool) 5 4096 6)).foldlM (Rv.exec cfg) s0 with
  | .ok s => some (s.mem (8192 + 4096))
  | .error _ => none

#guard boolFarStore Target.rv64 == some 1
#guard boolFarStore Target.rv32 == some 1

/-! ## Memory that does not start at address 0

A platform whose memory is `[ramLo, ramHi)`, as the main memory of the Sail
model's default platform: the floor of the platform's memory puts every
object there (`Platform.floor`), the layout the rest, and the machine has
no memory elsewhere (`Rv.Config.vacant`). -/

def ramLo : Nat := 2 ^ 31
def ramHi : Nat := 2 ^ 32

/-- Compile `prog` for `t` and run its code with the stack below `top`, on
a platform with floor `floor`, the devices and input of `pf`, and a
machine without memory at the addresses `vacant`. -/
def runAt (t : Target) (prog : Program) (top floor : Nat) (vacant : Nat → Bool)
    (pf : Platform := {}) : Except String (Int × List Event) := do
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  let cb := Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)
  let pf : Platform :=
    { pf with frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom, floor := floor, code := cb }
  Compiler.Emit.runProgram t fp top (Compiler.Frame.bufEnd fp) fb cb 1000000 pf vacant

def outside (lo hi : Nat) : Nat → Bool := fun a => decide (a < lo) || decide (hi ≤ a)

-- In its memory, the program runs as before.
#guard match runAt Target.rv64 Difftest.gcd.prog (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) with
  | .ok (v, _) => v == 21
  | .error _ => false

#guard match runAt Target.rv64 Difftest.primes.prog (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) with
  | .ok (v, _) => v == 155
  | .error _ => false

-- A stack that starts below the platform's memory is rejected at link time.
#guard match runAt Target.rv64 Difftest.gcd.prog (2 ^ 26) ramLo (outside ramLo ramHi) with
  | .ok _ => false
  | .error _ => true

-- Without the floor nothing keeps the program in the machine's memory: it
-- faults at its first access to a vacant address.
#guard match runAt Target.rv64 Difftest.gcd.prog (2 ^ 26) 0 (outside ramLo ramHi) with
  | .ok _ => false
  | .error _ => true

-- The UART below the memory, as on many boards: the compiled program runs
-- in `[ramLo, ramHi)` and reaches the device with the same trace.
#guard match runAt Target.rv64 hello (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

#guard match runAt Target.rv32 hello (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

/-! ## From the start-up code

The machine starts at the start-up code (`Emit.startOf`), in the page
below the platform's memory, with registers that hold anything, as after a
reset. It has no data memory there (`Rv.Config.vacant`). It runs to the
address after the start-up code with the results of the runs above. -/

/-- `runAt` from the start-up code, which ends in the page below `floor`,
with the registers `regs`. -/
def runStartAt (t : Target) (prog : Program) (top floor : Nat) (regs : Rv.Reg → Nat)
    (pf : Platform := {}) : Except String (Int × List Event) := do
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  let cb := Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)
  let pf : Platform :=
    { pf with frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom, floor := floor,
              halt := floor - 2048, code := cb }
  Compiler.Emit.runStart t fp top (Compiler.Frame.bufEnd fp) fb cb 1000000 pf (floor - 2048)
    (outside floor ramHi) regs

/-- Registers as a reset may leave them. -/
def garbage : Rv.Reg → Nat := fun r => 0xdeadbeef + 4099 * r.val

#guard match runStartAt Target.rv64 Difftest.gcd.prog (ramLo + 2 ^ 26) (ramLo + 4096) garbage with
  | .ok (v, _) => v == 21
  | .error _ => false

#guard match runStartAt Target.rv64 Difftest.primes.prog (ramLo + 2 ^ 26) (ramLo + 4096) garbage with
  | .ok (v, _) => v == 155
  | .error _ => false

#guard match runStartAt Target.rv32 Difftest.gcd.prog (ramLo + 2 ^ 26) (ramLo + 4096) garbage with
  | .ok (v, _) => v == 21
  | .error _ => false

#guard match runStartAt Target.rv64 hello (ramLo + 2 ^ 26) (ramLo + 4096) garbage uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

-- `main`'s return address must lie below the platform's memory.
#guard match Compiler.Pipeline.toAgg Target.rv64 Difftest.gcd.prog >>=
    Compiler.Frame.trProg Target.rv64 with
  | .ok fp => match Compiler.Emit.linkProgram Target.rv64 fp top 0 (2 ^ 27) { halt := 8192, code := 2 ^ 27 } 8192 with
    | .ok _ => false
    | .error _ => true
  | .error _ => false

/-! ## Jumps beyond the reach of `jal`

In a function over 1 MiB of code, pass 10 jumps with `auipc t4` and
`jalr x0, t4` (RISC-V Unprivileged ISA, "Unconditional Jumps" and
"Integer Register-Immediate Instructions"): the two immediates add up to
the distance, the low one within 12 signed bits. A node falls through to
its successor only where the order of the nodes puts it next. -/

/-- The immediates of the far jump at address `a` to a node at `tgt`. -/
def farPair (a tgt : Nat) : Option (Int × Int) :=
  match Compiler.Emit.goto true 0 with
  | [hi, lo] =>
    match hi (fun _ => tgt) a, lo (fun _ => tgt) (a + 4) with
    | .auipc r1 h, .jalr r0 r2 l =>
      if r1 = Compiler.Emit.t4 ∧ r2 = Compiler.Emit.t4 ∧ r0 = Compiler.Emit.zero then some (h, l)
      else none
    | _, _ => none
  | _ => none

#guard [(2 ^ 31, 2 ^ 31 + 2 ^ 21 + 2048), (2 ^ 31 + 2 ^ 22, 2 ^ 31 + 4), (4096, 4096 + 4092),
    (2 ^ 31, 2 ^ 31 - 2052), (2 ^ 31, 2 ^ 31 + 2047), (2 ^ 31 + 8, 2 ^ 31 + 8)].all fun (a, tgt) =>
  match farPair a tgt with
  | some (h, l) => (a : Int) + h * 4096 + l == tgt && decide (-2048 ≤ l) && decide (l < 2048)
  | none => false

/-- The immediates of a call at address `a` of the code at `e` at any
distance (`Compiler.Emit.callTo`): the return address goes to `ra`. -/
def farCallPair (a e : Nat) : Option (Int × Int) :=
  match Compiler.Emit.callTo true e with
  | [hi, lo] =>
    match hi (fun _ => 0) a, lo (fun _ => 0) (a + 4) with
    | .auipc r1 h, .jalr r0 r2 l =>
      if r1 = Compiler.Emit.ra ∧ r2 = Compiler.Emit.ra ∧ r0 = Compiler.Emit.ra then some (h, l)
      else none
    | _, _ => none
  | _ => none

#guard [(2 ^ 31, 2 ^ 31 + 2 ^ 21 + 2048), (2 ^ 31 + 2 ^ 22, 2 ^ 31 + 4), (2 ^ 31, 2 ^ 31 - 2052)].all
    fun (a, e) =>
  match farCallPair a e with
  | some (h, l) => (a : Int) + h * 4096 + l == e && decide (-2048 ≤ l) && decide (l < 2048)
  | none => false

/-! ## Calls

A call of a function by its name goes to its code (`jal ra`), one through
a pointer to the function's address (`jalr ra`, C17 6.5.2.2p1), where its
trampoline lies: in the code's first bytes, 16 apart, below the text. -/

/-- The calls in the code of a program: those with `jal`, and those with
`jalr`. -/
def callsOf (t : Target) (prog : Program) : Option (Nat × Nat) :=
  match Compiler.compile t prog with
  | .ok o => some (o.code.text.countP fun i => (match i with | .jal r _ => r == Compiler.Emit.ra | _ => false),
      o.code.text.countP fun i => (match i with | .jalr r _ _ => r == Compiler.Emit.ra | _ => false))
  | .error _ => none

open Difftest.DSL in
/-- `f` calls `g` by its name and through a pointer. -/
def twoWays : Program := { funs := [
    fn "g" tInt [("a", tInt)] (ret (add (rd "a" tInt) (i 1))),
    mainFn [] (ret (add (callF "g" tInt [tInt] [i 1])
      (.call (.function tInt [tInt] false) (.cond (i 1) (.funcAddr "g") (.funcAddr "g")) [i 2])))] }

#guard callsOf Target.rv64 twoWays == some (1, 1)
#guard callsOf Target.rv32 twoWays == some (1, 1)

#guard match Compiler.compile Target.rv64 twoWays with
  | .ok o => o.code.CB == 2 ^ 31 + 2 ^ 25 && o.code.TB == o.code.CB + 32 &&
      o.code.tramps.map (·.1) == [16, 20, 0, 4].map (o.code.CB + ·)
  | .error _ => false

/-- Whether the code of a program has an instruction that does nothing: a
register moved to itself, or a jump to the next instruction. -/
def idle (t : Target) (prog : Program) : Option Bool :=
  match Compiler.compile t prog with
  | .ok o => some (o.code.text.any fun i =>
      match i with | .opimm .addi d a 0 => d == a | .jal r off => r == Compiler.Emit.zero && off == 4 | _ => false)
  | .error _ => none

#guard [Difftest.gcd, Difftest.primes, Difftest.gotoLoops].all fun p =>
  idle Target.rv64 p.prog == some false && idle Target.rv32 p.prog == some false

#guard (Compiler.Emit.goto false 0).length == 1 && Compiler.Emit.gotoLen true == 2

/-- A graph whose entry 0 continues at node 3, which branches to 1 and 4;
node 2 has no code and node 5 is not reached. -/
def walk : Compiler.Stk.Graph :=
  { entry := 0,
    code := #[.jump 0 3, .jump 0 4, .unreachable, .cond 5 1 4, .exit, .jump 0 5] }

-- Depth first from the entry: 0, 3, 1, 4; then node 5. Node 2 has no place.
#guard (Compiler.Emit.orderOf walk).ord == #[0, 3, 1, 4, 5]
#guard (Compiler.Emit.orderOf walk).pos == #[0, 2, 0, 1, 3, 4]
#guard [0, 1, 3, 4, 5].all (Compiler.Emit.orderOf walk).placed &&
  !(Compiler.Emit.orderOf walk).placed 2
#guard Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 0 3 &&
  Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 3 1 &&
  Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 1 4
#guard !Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 3 4 &&
  !Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 0 1 &&
  !Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 2 0 &&
  !Compiler.Emit.fallsTo (Compiler.Emit.orderOf walk) 4 4
-- An order that does not hold a node at its place gives no fall-through.
#guard !Compiler.Emit.fallsTo { ord := #[1, 0], pos := #[0, 1] } 0 1

/-! ## Copies of structures

A copy uses the widest loads and stores that the alignments of its places
allow (`Emit.copyWidths`). That these are aligned is proved, as the machine
of the theorems faults otherwise (`Compiled.cfg`, `Rv.Config.aligned`); that
they are the widest is not. Here every load and store of a run is checked to
be at a multiple of its width, on the machine that performs all of them, and
the accesses to one byte are counted. -/

/-- A run of at most `n` steps: the state at `halt`, whether every load and
store so far was aligned, and the number of accesses of one byte. -/
def alignedRun (cfg : Rv.Config) : Nat → Rv.State → Bool → Nat → Except String (Rv.State × Bool × Nat)
  | 0, _, _, _ => .error "out of fuel"
  | n + 1, s, ok, bytes =>
    if s.pc = cfg.halt then .ok (s, ok, bytes) else
    match cfg.code s.pc with
    | none => .error "no instruction"
    | some i =>
      let (a, w) := match i with
        | .load op _ r off => (Rv.trunc cfg.xlen (s.get r + off), op.bytes)
        | .store op r _ off => (Rv.trunc cfg.xlen (s.get r + off), op.bytes)
        | _ => (0, 0)
      match Rv.exec cfg s i with
      | .ok s' => alignedRun cfg n s' (ok && (w = 0 || a % w = 0)) (if w = 1 then bytes + 1 else bytes)
      | .error e => .error (reprStr e)

/-- Compile a source text and run it with `alignedRun`: the exit status,
and the rest of its result. -/
def copies (t : Target) (src : String) : Except String (Int × Bool × Nat) := do
  let prog ← Id.run (Front.elabFile t (fun _ => (none : Option String)) "main.c" (src ++ "\n"))
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  let cb := Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)
  let pf : Platform := { frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom, code := cb }
  let (ctx, m, p, c) ← Compiler.Emit.linkProgram t fp top (Compiler.Frame.bufEnd fp) cb pf
  let r ← alignedRun (c.cfg t ctx) 20000 (Compiler.Emit.initState m c top fb p.addr) true 0
  return (Rv.exitStatus r.1, r.2)

/-- Structures of words, of halfwords and of bytes, assigned, passed,
returned and held in a slot across a call. -/
def structs : String := "
struct W { long a; int b, c; }; struct H { short h[5]; }; struct B { char b[7]; };
struct M { char c; struct H h; struct W w; };
struct W gw = {1, 2, 3}; struct H gh = {{4, 5, 6, 7, 8}}; struct B gb = {{1, 2, 3, 4, 5, 6, 7}};
struct W fw(struct W x, struct H y) { x.a += y.h[4]; return x; }
struct H fh(struct B x, struct H y) { y.h[0] = x.b[6]; return y; }
struct M fm(struct M m, int n) { if (n) return fm(m, n - 1); m.c = 9; return m; }
int main(void) {
  struct M m = {1, fh(gb, gh), fw(gw, gh)};
  struct M a[2], *p = a + 1;
  *p = fm(m, 2); a[0] = *p;
  return a[0].c + a[0].h.h[0] + a[0].h.h[4] + (int)a[0].w.a + a[0].w.c;
}"

#guard match copies Target.rv64 structs with
  | .ok (v, aligned, _) => v == 9 + 7 + 8 + 9 + 3 && aligned
  | .error _ => false

#guard match copies Target.rv32 structs with
  | .ok (v, aligned, _) => v == 9 + 7 + 8 + 9 + 3 && aligned
  | .error _ => false

/-- A structure of words is copied by words: no access is to one byte. -/
def wordStruct : String := "
struct W { long a[8]; }; struct W g = {{1, 2, 3, 4, 5, 6, 7, 8}};
struct W f(struct W x) { x.a[7]++; return x; }
int main(void) { struct W y = f(f(g)); return (int)(y.a[7] + y.a[0]); }"

#guard match copies Target.rv64 wordStruct with
  | .ok (v, aligned, bytes) => v == 11 && aligned && bytes == 0
  | .error _ => false

#guard match copies Target.rv32 wordStruct with
  | .ok (v, aligned, bytes) => v == 11 && aligned && bytes == 0
  | .error _ => false

/-- The largest structure has 13 bytes, a size that is no multiple of the
alignment of the other one: the buffers of structure values, one for each
register, must still be aligned for it (`Agg.maxSize`). -/
def oddStructs : String := "
struct B { char b[13]; }; struct W { long a; };
struct B gb = {{1, 2, 3}}; struct W gw = {4};
struct W fw(struct B x, struct W y, struct W z) { y.a += x.b[2] + z.a; return y; }
int main(void) { struct W w = fw(gb, gw, gw); return (int)w.a; }"

#guard match copies Target.rv64 oddStructs with
  | .ok (v, aligned, _) => v == 11 && aligned
  | .error _ => false

#guard match copies Target.rv32 oddStructs with
  | .ok (v, aligned, _) => v == 11 && aligned
  | .error _ => false

-- The parts of a copy: the widest first.
#guard Compiler.Emit.copyParts (Compiler.Emit.copyWidths 64 8) 0 15 == [(0, 8), (8, 4), (12, 2), (14, 1)]
#guard Compiler.Emit.copyParts (Compiler.Emit.copyWidths 32 8) 0 7 == [(0, 4), (4, 2), (6, 1)]
#guard Compiler.Emit.copyParts (Compiler.Emit.copyWidths 64 2) 0 6 == [(0, 2), (2, 2), (4, 2)]
#guard Compiler.Emit.copyParts (Compiler.Emit.copyWidths 32 1) 0 2 == [(0, 1), (1, 1)]

end EmitTests
