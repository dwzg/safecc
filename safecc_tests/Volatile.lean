-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Difftest.Programs

/-!
# Observable behaviour: volatile accesses and device registers

A small UART-like device at `0x10000000`: writing to offset 0 transmits a
byte, and bit 0 of the status register at offset 5 says whether the device
is ready. The platform model makes the device ready from the fourth status
read on. The program polls the status register, then sends "Hi".

The traces below are theorems about both semantics, checked by the kernel.
-/

open safecc safecc.C Difftest.DSL

namespace VolatileTests

def uartBase : Nat := 0x10000000

/-- `*(volatile unsigned char *)(uartBase + off)` as an lvalue. -/
def reg (off : Nat) : Expr :=
  .deref (.cast (.int .ulong) (ptr (.int .uchar)) (.intConst .ulong (uartBase + off)))

def statusReads (evs : List Event) : Nat :=
  (evs.filter fun e => match e with
    | .vread a _ _ => a == uartBase + 5
    | _ => false).length

def uart : Platform where
  devices := [(uartBase, 8)]
  input evs addr _ := if addr == uartBase + 5 && statusReads evs ≥ 3 then 1 else 0

def hello : Program := { funs := [
  mainFn [("n", tInt)] (seqs [
    set "n" (i 0),
    -- while ((STATUS & 1) == 0) n++;
    .while (eq (.binop .band .int (.cast (.int .uchar) tInt (.vload (.int .uchar) (reg 5))) (i 1)) (i 0))
      (.expr (incr "n")),
    .expr (.vstore (.int .uchar) (reg 0) (.cast tInt (.int .uchar) (i 72))),
    .expr (.vstore (.int .uchar) (reg 0) (.cast tInt (.int .uchar) (i 105))),
    ret (rd "n")])] }

def expectedTrace : List Event :=
  [.vread (uartBase + 5) 1 0, .vread (uartBase + 5) 1 0, .vread (uartBase + 5) 1 0,
   .vread (uartBase + 5) 1 1, .vwrite uartBase 1 72, .vwrite uartBase 1 105]

def traceIs (r : Except Stop (Int × List Event)) (code : Int) (tr : List Event) : Bool :=
  match r with
  | .ok (c, t) => c == code && t == tr
  | _ => false

theorem hello_trace :
    traceIs (runTrace Target.rv64 hello uart 10000) 3 expectedTrace = true := by
  decide +kernel

theorem hello_trace_machine :
    traceIs (Machine.runTrace Target.rv64 hello uart 10000) 3 expectedTrace = true := by
  decide +kernel

/-- A device register reached by a non-volatile access is UB: the pointer
has no provenance. -/
def plainAccess : Program := { funs := [
  mainFn [] (ret (.cast (.int .uchar) tInt (.load (.int .uchar) (reg 5))))] }

theorem plain_device_access_is_ub :
    (match runProgram Target.rv64 plainAccess 1000 uart with
     | .error (.ub .invalidDeref) => true
     | _ => false) = true := by
  decide +kernel

/-- Without the device, the same volatile access is UB too. -/
theorem volatile_without_device_is_ub :
    (match runProgram Target.rv64 hello 1000 with
     | .error (.ub .invalidDeref) => true
     | _ => false) = true := by
  decide +kernel

-- A device region below 4096 is rejected.
#guard match runProgram Target.rv64 hello 1000 { devices := [(16, 8)] } with
  | .error (.stuck _) => true
  | _ => false

/-! ## Devices below the memory

On many boards the devices lie below the main memory. With the floor of
the platform's memory above the UART (`Platform.floor`), the objects lie
above the device and the program behaves as before. The allocation oracle
is a stack in that memory, since the default one starts at the first
page. -/

def uartBelow : Platform :=
  { uart with floor := 2 ^ 31, place := Placement.stack (2 ^ 31 + 2 ^ 26) (2 ^ 31 + 2 ^ 26) }

#guard traceIs (runTrace Target.rv64 hello uartBelow 10000) 3 expectedTrace
#guard traceIs (Machine.runTrace Target.rv64 hello uartBelow 10000) 3 expectedTrace

-- A device region that contains the floor is rejected.
#guard match runProgram Target.rv64 hello 1000 { uartBelow with floor := uartBase + 4 } with
  | .error (.stuck _) => true
  | _ => false

-- A device region may start at the floor: allocations then find no room,
-- which is a resource limit and not undefined behaviour.
#guard match runProgram Target.rv64 hello 1000 { uartBelow with floor := uartBase } with
  | .error .outOfMemory => true
  | _ => false

/-! ## Accesses a device accepts

A platform names the accesses its devices accept (`Platform.accepts`).
This UART has its two registers at offsets 0 and 5, one byte each. The
program above uses only those; an access at another offset of the region
reaches no device, and is undefined. -/

def uartRegs : Platform :=
  { uart with accepts := fun a n => n == 1 && (a == uartBase || a == uartBase + 5) }

#guard traceIs (runTrace Target.rv64 hello uartRegs 10000) 3 expectedTrace
#guard traceIs (Machine.runTrace Target.rv64 hello uartRegs 10000) 3 expectedTrace

def otherOffset : Program := { funs := [
  mainFn [] (ret (.cast (.int .uchar) tInt (.vload (.int .uchar) (reg 1))))] }

#guard match runProgram Target.rv64 otherOffset 1000 uart with
  | .ok 0 => true
  | _ => false
#guard match runProgram Target.rv64 otherOffset 1000 uartRegs with
  | .error (.ub .invalidDeref) => true
  | _ => false

end VolatileTests
