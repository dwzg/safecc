-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax
import safecc.Target

/-!
# Reference interpreter

This is an executable semantics of the core language: a definitional
interpreter with explicit UB detection. It is structurally recursive on a
fuel argument (design note 03, decision 6), so both the kernel and compiled
code can run it.

* Evaluation order is left to right (decision 3).
* An execution ends in one of four ways:
  - a value;
  - `Stop.ub` (undefined behaviour, with its reason);
  - `Stop.outOfFuel`;
  - `Stop.stuck`, for an ill-formed core program. That indicates an
    elaborator bug, never a property of the C program.
* `main` returns its exit status. Reaching the closing `}` of `main` returns
  0 (§5.1.2.2.3).

The interpreter is built from two layers:
* `Act`: primitive actions on memory that cannot run out of fuel (loads,
  stores, conversions, operators, function entry and exit);
* `M`: the recursive evaluation functions, which add fuel.

The abstract machine (`safecc.C.Machine`) performs the same primitive
actions, which keeps the proof that the two agree short.

## Jumps

`switch` and `goto` (§6.8.4.2, §6.8.6.1) are handled by a *seek mode*.
`execStmt` takes an optional target label. With a target, a statement does
not run from its start: it descends to the statement carrying the label,
without evaluating anything on the way, and runs from there. Every
enclosing statement then continues normally: a loop body entered by a jump
is followed by the loop's next test, for example.

* `switch` evaluates its controlling expression and seeks the matching
  `case` label, or `default`.
* `goto l` completes with the outcome `goto l`, which travels outwards like
  `break`. The smallest enclosing statement that contains the label (see
  `Stmt.catches`) runs itself again, seeking `l`.
* Blocks left by a jump end the lifetime of their objects; blocks entered
  by a jump create fresh ones (§6.2.4p6).
-/

namespace safecc.C

/-- Why an execution stopped without a result. -/
inductive Stop where
  /-- Undefined behaviour. -/
  | ub (u : UB)
  /-- The fuel ran out. This is not a property of the program. -/
  | outOfFuel
  /-- The address space ran out. -/
  | outOfMemory
  /-- The core program is ill-formed (an elaborator bug). -/
  | stuck (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- Why a primitive action failed. These are the stops other than running
out of fuel. -/
inductive Fault where
  | ub (u : UB)
  | outOfMemory
  | stuck (msg : String)
  deriving DecidableEq, Repr, Inhabited

def Fault.toStop : Fault → Stop
  | .ub u => .ub u
  | .outOfMemory => .outOfMemory
  | .stuck msg => .stuck msg

theorem Fault.toStop_ne_outOfFuel (f : Fault) : f.toStop ≠ .outOfFuel := by
  cases f <;> simp [Fault.toStop]

theorem Fault.toStop_inj {f g : Fault} (h : f.toStop = g.toStop) : f = g := by
  cases f <;> cases g <;> simp_all [Fault.toStop]

/-- Every stop other than `outOfFuel` is a fault. -/
theorem Stop.eq_toStop (e : Stop) (h : e ≠ .outOfFuel) : ∃ f : Fault, e = f.toStop := by
  cases e with
  | ub u => exact ⟨.ub u, rfl⟩
  | outOfFuel => exact absurd rfl h
  | outOfMemory => exact ⟨.outOfMemory, rfl⟩
  | stuck m => exact ⟨.stuck m, rfl⟩

/-- Runtime values. -/
inductive Value where
  | int (k : IntKind) (v : Int)
  /-- A value of the character type `k` that carries the byte it was read from
  (§6.2.6.1p4): the number `v`, or 0 if the byte is indeterminate, and what
  the byte has besides. -/
  | byte (k : IntKind) (v : Int) (tag : ByteTag)
  | ptr (p : Pointer)
  /-- A struct or union value: its object representation. -/
  | agg (bytes : List MemByte)
  | void
  /-- The result of a non-`void` function that reached its closing `}`.
  Using it is UB (§6.9.1p12). -/
  | missing
  deriving Inhabited, Repr

/-- How a statement completed. -/
inductive Outcome where
  | normal
  | brk
  | cont
  | ret (v : Option Value)
  /-- A `goto` whose label lies outside the statement. -/
  | goto (l : Ident)
  deriving Inhabited

/-- The platform a freestanding program runs on: its memory-mapped devices
and the behaviour of their registers.

A volatile read of a device register returns `input events addr size`,
where `events` are the observable events so far, oldest first. Any
deterministic device, or any environment reacting to the program's output,
can be described this way. -/
structure Platform where
  /-- Device regions `(base, size)`. Their addresses must be at least 4096
  (the first page stays unused), and each lies below the floor of the
  platform's memory or at or above it; allocations stay below the lowest
  one at or above the floor. -/
  devices : List (Nat × Nat) := []
  /-- The accesses the devices accept: `accepts addr size` says that a
  register of `size` bytes can be accessed at `addr`. Hardware answers an
  access of another width or at another address inside a device region
  with a fault (RISC-V Privileged ISA, "Physical Memory Attributes": the
  access widths a region supports). Such an access reaches no device and
  no object, so it is undefined (§6.5.3.2p4). By default a region accepts
  every access inside it. -/
  accepts : Nat → Nat → Bool := fun _ _ => true
  input : List Event → Nat → Nat → Int := fun _ _ _ => 0
  /-- The allocation oracle: where objects are placed (§6.2.4p2). -/
  place : Placement := Placement.bump
  /-- The lowest address of the platform's memory: allocations lie at or
  above it, and above the first page (§6.2.4p2 leaves addresses to the
  implementation; on hardware, memory need not start at address 0). -/
  floor : Nat := 0
  /-- The bytes a call of each function takes besides its objects: the
  frame of its compiled code (stack slots, saved registers, return
  address). Recursive calls are permitted (§6.5.2.2p11), but an
  implementation has room for finitely many (§5.2.4.1 sets no minimum);
  the compiler states the frames it needs. -/
  frame : Ident → Nat := fun _ => 0
  /-- The bytes available to the frames of the calls in progress. -/
  frameRoom : Nat := 0
  /-- The address at which the compiled program ends: where `main`
  returns to, and where the code goes to end the program from anywhere
  (pass 10). The semantics of C does not read it (§5.1.2.1: how a
  freestanding program ends is implementation-defined). -/
  halt : Nat := 0
  /-- The address at which the code of the compiled program starts. The
  compiler's allocation oracle puts the functions' addresses there
  (`safecc.Compiler.Stk.stackPlatform`); the semantics of C does not read
  it. -/
  code : Nat := 0

instance : Inhabited Platform := ⟨{}⟩

/-- The end of the address range available to allocations, at most `top`:
the lowest base of a device region at or above the floor of the platform's
memory. Device regions below the floor do not bound it. -/
def Platform.limit (pf : Platform) (top : Nat) : Nat :=
  pf.devices.foldl (fun l d => if pf.floor ≤ d.1 then min l d.1 else l) top

/-- Static context of an execution. -/
structure Ctx (B : Type) where
  platform : Platform := {}
  dm : DataModel
  tenv : TypeEnv
  globals : List (Ident × Pointer)
  funPtrs : List (Ident × Pointer)
  funcs : List (AllocId × Fun B)
  mainName : Ident

/-- The platform with the input `I` in place of its own: other devices'
answers, on the same hardware. What a volatile read of a device register
returns is unknown to the implementation (§6.7.3p7). -/
def Platform.withInput (pf : Platform) (I : List Event → Nat → Nat → Int) : Platform :=
  { pf with input := I }

/-- The context with the input `I` in place of its platform's. -/
def Ctx.withInput {B : Type} (ctx : Ctx B) (I : List Event → Nat → Nat → Int) : Ctx B :=
  { ctx with platform := ctx.platform.withInput I }

/-- Local variables in scope. -/
abbrev Env := List (Ident × Pointer)

/-- Primitive actions: memory state and faults, but no fuel. -/
abbrev Act := StateT Mem (Except Fault)

/-- The interpreter monad: memory state and early stop. -/
abbrev M := StateT Mem (Except Stop)

/-- Run a primitive action in the interpreter monad. -/
def act {α : Type} (x : Act α) : M α := fun m =>
  match x m with
  | .ok p => .ok p
  | .error f => .error f.toStop

namespace Interp

variable {B : Type}

/-! ### Primitive actions -/

def liftUB {α : Type} (x : Except UB α) : Act α :=
  match x with
  | .ok a => pure a
  | .error u => throw (.ub u)

def stuck {α : Type} (msg : String) : Act α := throw (.stuck msg)

def sizeAlignOf (ctx : Ctx B) (t : CType) : Act (Nat × Nat) :=
  match sizeAlign ctx.dm ctx.tenv t with
  | some p => pure p
  | none => stuck s!"type {t} has no size"

/-- The number of a value that carries a byte. There is none if the byte is
indeterminate, and using it is undefined here (stricter than §6.3.2.1p2 and
§3.19.2, which make the value unspecified). -/
def tagInt (x : Int) : ByteTag → Act Int
  | .prov _ => pure x
  | .indet => throw (.ub .uninitialized)

/-- The number an integer value has, if it has one. -/
def _root_.safecc.C.Value.num? : Value → Option Int
  | .int _ x | .byte _ x (.prov _) => some x
  | _ => none

def asInt (v : Value) : Act Int :=
  match v with
  | .int _ x => pure x
  | .byte _ x t => tagInt x t
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected an integer value"

/-- An integer operand after the integer promotions (§6.3.1.1p2), which the
elaborator makes explicit: the count of a shift (§6.5.7p3), the controlling
expression of a `switch` (§6.8.4.2p5). It has no character type, so it
carries no byte. -/
def asPromInt (v : Value) : Act Int :=
  match v with
  | .int _ x => pure x
  | .byte .. => stuck "operand of character type (§6.3.1.1p2)"
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected an integer value"

/-- An integer operand that must have kind `k`: the usual arithmetic
conversions give both operands of an operator the type of the operation
(§6.3.1.8), and the elaborator makes them explicit. Another kind means an
elaborator bug. -/
def asIntOf (k : IntKind) (v : Value) : Act Int :=
  match v with
  | .int k' x => if k' = k then pure x else stuck "operand of the wrong kind (§6.3.1.8)"
  -- the integer promotions leave no operand of character type (§6.3.1.1p2)
  | .byte .. => stuck "operand of character type (§6.3.1.1p2)"
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected an integer value"

def asPtr (v : Value) : Act Pointer :=
  match v with
  | .ptr p => pure p
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected a pointer value"

/-- The value of the integer kind `k` that the bytes `bs` represent
(§6.2.6.1p4, §6.2.6.2). One of character type carries the byte, if it is a
byte of a pointer or indeterminate: a character type can read any byte
(§6.2.6.1p5, §6.5p7), and a copy of it has to represent the same. -/
def decodeIntVal (dm : DataModel) (k : IntKind) (bs : List MemByte) : Except UB Value :=
  match (if k.isChar then Mem.byteTag dm k bs else none) with
  | some (x, t) => .ok (.byte k x t)
  | none => .int k <$> Mem.decodeInt dm k bs

/-- Lvalue conversion: read a value of type `t` at `p` (§6.3.2.1p2). The
value of an object of floating type is the encoding that represents it
(§6.2.6.1p4, §F.2): an `unsigned int` for `float`, an `unsigned long long`
for `double`, and the 16 bytes for `long double`. A program that is
compiled has no such object (`Front.Elab.Fp.coreProgram`). -/
def loadVal (ctx : Ctx B) (t : CType) (p : Pointer) : Act Value := do
  let (s, a) ← sizeAlignOf ctx t
  let m ← get
  let bs ← liftUB (m.loadBytes p s a)
  match t with
  | .int k => liftUB (decodeIntVal ctx.dm k bs)
  | .pointer .. => return .ptr (← liftUB (m.decodePtr bs))
  | .composite .. => return .agg bs
  | .float .float => return .int .uint (← liftUB (Mem.decodeInt ctx.dm .uint bs))
  | .float .double => return .int .ullong (← liftUB (Mem.decodeInt ctx.dm .ullong bs))
  | .float .longDouble => return .agg bs
  | _ => stuck s!"cannot load a value of type {t}"

/-- Store a value of type `t` at `p`; for a floating type, its encoding
(`loadVal`). -/
def storeVal (ctx : Ctx B) (t : CType) (p : Pointer) (v : Value) : Act Unit := do
  let (s, a) ← sizeAlignOf ctx t
  let bs ← match t, v with
    | .int k, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert k x))
    | .int k, .byte _ x t =>
      if k.isChar then pure [Mem.tagByte x t] else stuck "value of the wrong kind"
    | .pointer .., .ptr q => pure (Mem.encodePtr s q)
    | .composite .., .agg bs => if bs.length = s then pure bs else stuck "aggregate size"
    | .float .float, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert .uint x))
    | .float .double, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert .ullong x))
    | .float .longDouble, .agg bs => if bs.length = s then pure bs else stuck "aggregate size"
    | _, .missing => throw (.ub .missingReturn)
    | _, _ => stuck s!"cannot store this value as {t}"
  let m ← get
  set (← liftUB (m.storeBytes p bs a))

/-- The bytes `storeVal` writes for the value `v` of type `t`, `s` bytes
long (§6.2.6.1, §6.2.6.2). -/
def encodeVal (ctx : Ctx B) (t : CType) (s : Nat) (v : Value) : Act (List MemByte) :=
  match t, v with
  | .int k, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert k x))
  | .int k, .byte _ x t =>
    if k.isChar then pure [Mem.tagByte x t] else stuck "value of the wrong kind"
  | .pointer .., .ptr q => pure (Mem.encodePtr s q)
  | .composite .., .agg bs => if bs.length = s then pure bs else stuck "aggregate size"
  | .float .float, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert .uint x))
  | .float .double, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert .ullong x))
  | .float .longDouble, .agg bs => if bs.length = s then pure bs else stuck "aggregate size"
  | _, .missing => throw (.ub .missingReturn)
  | _, _ => stuck s!"cannot store this value as {t}"

/-- The value of type `t` that `loadVal` reads from the bytes `bs`
(§6.2.6.1, §6.3.2.1p2). -/
def decodeVal (ctx : Ctx B) (t : CType) (bs : List MemByte) : Act Value := do
  let m ← get
  match t with
  | .int k => liftUB (decodeIntVal ctx.dm k bs)
  | .pointer .. => return .ptr (← liftUB (m.decodePtr bs))
  | .composite .. => return .agg bs
  | .float .float => return .int .uint (← liftUB (Mem.decodeInt ctx.dm .uint bs))
  | .float .double => return .int .ullong (← liftUB (Mem.decodeInt ctx.dm .ullong bs))
  | .float .longDouble => return .agg bs
  | _ => stuck s!"cannot load a value of type {t}"

/-- The value an object of type `t` holds once `v` has been stored in it:
what `storeVal` followed by `loadVal` gives, without the object
(§6.5.16.1p2, §6.3.2.1p2). A variable kept in a temporary by the compiler
holds this value (pass 3 of `docs/planning/04-compiler.md`). -/
def regVal (ctx : Ctx B) (t : CType) (v : Value) : Act Value := do
  let (s, _) ← sizeAlignOf ctx t
  decodeVal ctx t (← encodeVal ctx t s v)

/-- Whether a scalar value compares unequal to 0 (§6.5.13, §6.8.4.1). -/
def truth (v : Value) : Act Bool := do
  match v with
  | .int _ x => return x != 0
  | .byte _ x t => return (← tagInt x t) != 0
  | .ptr p => return !(← liftUB ((← get).ptrEq p .null))
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected a scalar value"

/-- The address of `p`, exposing its allocation (§6.3.2.3p6). -/
def exposeAddr (p : Pointer) : Act Nat := do
  let (m', a) := (← get).ptrToInt p
  set m'
  return a

/-- Scalar conversions (§6.3.1.2, §6.3.1.3, §6.3.2.2, §6.3.2.3). -/
def castVal (ctx : Ctx B) (dst : CType) (v : Value) : Act Value := do
  match dst, v with
  | .void, _ => return .void
  | _, .missing => throw (.ub .missingReturn)
  | .int .bool, .ptr _ => return .int .bool (if ← truth v then 1 else 0)
  | .int k, .int _ x => return .int k (ctx.dm.convert k x)
  | .int k, .byte _ x t =>
    -- §6.2.6.1p4: a character type keeps the byte; any other takes the number
    if k.isChar then return .byte k (ctx.dm.convert k x) t
    else return .int k (ctx.dm.convert k (← tagInt x t))
  | .int k, .ptr p =>
    let a ← exposeAddr p
    if decide (ctx.dm.inRange k a) then return .int k a else throw (.ub .ptrToIntRange)
  | .pointer .., .int _ x =>
    -- implementation-defined: the value is taken modulo the address space
    return .ptr ((← get).intToPtr (ctx.dm.convert .ulong x).toNat)
  | .pointer .., .byte _ x t => do
    let x ← tagInt x t
    return .ptr ((← get).intToPtr (ctx.dm.convert .ulong x).toNat)
  | .pointer _ t', .ptr p =>
    -- §6.3.2.3p7: the result must be correctly aligned for the pointee
    match sizeAlign ctx.dm ctx.tenv t' with
    | some (_, al) =>
      if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw (.ub .misaligned) else return .ptr p
    | none => return .ptr p
  | _, _ => stuck s!"invalid conversion to {dst}"

def intVal (b : Bool) : Value := .int .int (if b then 1 else 0)

/-- Whether a character type may read the bytes of an object of type `t` and
`s` bytes before anything is stored in it (§6.2.6.1p5): of any object but a
scalar one of one byte, that is, of a character type or `_Bool`. That one can
be read by its name, and is undefined then if its address is not taken
(§6.3.2.1p2); a character type reads any other object through its address. -/
def readable (t : CType) (s : Nat) : Bool :=
  match t with
  | .composite .. | .array .. | .float .longDouble => true
  | _ => s != 1

/-- The contents of an automatic object of type `t` and `s` bytes before
anything is stored in it: indeterminate (§6.2.4p6). Missing bytes are
`uninit` (`Mem.alloc`). -/
def freshBytes (t : CType) (s : Nat) : List MemByte :=
  if readable t s then List.replicate s .indet else []

/-- Allocate an object of `s` bytes aligned to `a` (§6.2.4p6) with the
contents `init`: its ID and base address. Running out of address space is a
resource limit. -/
def allocObject (s a : Nat) (init : List MemByte := []) : Act (AllocId × Nat) := do
  match (← get).alloc .object s a false init with
  | some (m', id) =>
    set m'
    return (id, m'.allocs[id]!.base)
  | none => throw .outOfMemory

/-- Allocate automatic objects. -/
def allocObjects (ctx : Ctx B) (env : Env) (decls : List (Ident × CType)) :
    Act (Env × List AllocId) :=
  decls.foldlM (init := (env, [])) fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    let (id, base) ← allocObject s a (freshBytes t s)
    return ((x, ⟨.alloc id, base⟩) :: env, id :: ids)

def killAll (ids : List AllocId) : Act Unit :=
  modify fun m => ids.foldl Mem.kill m

/-- Take the frame of a call of `f` (`Platform.frame`): out of memory when
the frames of the calls in progress would not fit the platform's room for
them, a resource limit (§5.2.4.1). -/
def pushFrame (ctx : Ctx B) (f : Fun B) : Act Unit := do
  let m ← get
  if ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name then throw .outOfMemory
  set { m with frames := m.frames + ctx.platform.frame f.name }

/-- Give back the frame of a call of `f` when it returns (§6.8.6.4p1). -/
def popFrame (ctx : Ctx B) (f : Fun B) : Act Unit :=
  modify fun m => { m with frames := m.frames - ctx.platform.frame f.name }

/-- Find the function a pointer designates (§6.5.2.2p1) and take the frame
of its call. -/
def lookupFun (ctx : Ctx B) (p : Pointer) : Act (Fun B) := do
  match p.prov with
  | .alloc id =>
    match ctx.funcs.lookup id, (← get).allocs[id]? with
    | some f, some a =>
      if a.base == p.addr then do pushFrame ctx f; return f else throw (.ub .notAFunction)
    | _, _ => throw (.ub .notAFunction)
  | .empty => throw (.ub .notAFunction)

/-- The object named `x` (§6.5.1p2). -/
def lookupVar (ctx : Ctx B) (env : Env) (x : Ident) : Act Pointer :=
  match env.lookup x <|> ctx.globals.lookup x with
  | some p => pure p
  | none => stuck s!"unknown object {x}"

/-- The member `f` of the struct or union at `p` (§6.5.2.3p3). The address
is taken modulo the address space (`2^(8 · sizeof(void *))`), as for
integer-to-pointer conversion; it differs from `p.addr + o` only for a
pointer that designates no object, which cannot be dereferenced. -/
def memberPtr (ctx : Ctx B) (p : Pointer) (k : CompositeKind) (tag f : String) : Act Pointer :=
  match memberOffset? ctx.tenv k tag f with
  | some (o, _) => pure { p with addr := (p.addr + o) % 2 ^ (8 * ctx.dm.sizeofPointer) }
  | none => stuck s!"unknown member {f}"

def constVal (ctx : Ctx B) (k : IntKind) (v : Int) : Act Value :=
  if decide (ctx.dm.inRange k v) then pure (.int k v) else stuck "constant out of range"

def funcVal (ctx : Ctx B) (f : Ident) : Act Value :=
  match ctx.funPtrs.lookup f with
  | some p => pure (.ptr p)
  | none => stuck s!"unknown function {f}"

/-- Unary `-` and `~` of kind `k` (§6.5.3.3p3, §6.5.3.3p4). The operand has
kind `k` already: the integer promotions are performed on it and the result
has the promoted type, and the elaborator makes the promotion explicit. -/
def unopVal (ctx : Ctx B) (op : UnOp) (k : IntKind) (v : Value) : Act Value := do
  let x ← asIntOf k v
  match op with
  | .neg => return .int k (← liftUB (ctx.dm.neg k x))
  | .bnot => return .int k (ctx.dm.bnot k x)

def lnotVal (v : Value) : Act Value := do return intVal !(← truth v)

def truthVal (v : Value) : Act Value := do return intVal (← truth v)

/-- An arithmetic operator of kind `k` applied to the left operand `a`
(of kind `k`, `asIntOf`) and the right operand `v`, which has kind `k` too
unless the operator is a shift (§6.3.1.8, §6.5.7p3). -/
def binopVal (ctx : Ctx B) (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) :
    Act Value := do
  let b ← (if op.isShift then asPromInt v else asIntOf k v)
  return .int k (← liftUB (ctx.dm.arith op k a b))

/-- A comparison of integers of kind `k`: the left operand `a` (of kind
`k`, `asIntOf`) and the right operand `v`, also of kind `k` (§6.5.8p3,
§6.5.9p4, §6.3.1.8). -/
def cmpVal (op : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) : Act Value := do
  let b ← asIntOf k v
  return .int .int (DataModel.cmp op a b)

def ptrCmpVal (op : DataModel.CmpOp) (p : Pointer) (v : Value) : Act Value := do
  let q ← asPtr v
  let m ← get
  match op with
  | .eq => return intVal (← liftUB (m.ptrEq p q))
  | .ne => return intVal !(← liftUB (m.ptrEq p q))
  | op => do
    let (a, b) ← liftUB (m.order p q)
    return .int .int (DataModel.cmp op a b)

def ptrAddVal (ctx : Ctx B) (elem : CType) (p : Pointer) (v : Value) : Act Value := do
  let n ← asInt v
  let (s, _) ← sizeAlignOf ctx elem
  return .ptr (← liftUB ((← get).move (8 * ctx.dm.sizeofPointer) p n s))

def ptrDiffVal (ctx : Ctx B) (elem : CType) (p : Pointer) (v : Value) : Act Value := do
  let q ← asPtr v
  let (s, _) ← sizeAlignOf ctx elem
  -- implementation limit, as GCC and Clang: the distance in bytes and the
  -- element size must be representable in `ptrdiff_t`
  if !decide (ctx.dm.inRange .long ((p.addr : Int) - q.addr)) || !decide (ctx.dm.inRange .long s) then
    throw (.ub .ptrDiffOverflow)
  let d ← liftUB ((← get).dist p q s)
  if decide (ctx.dm.inRange .long d) then return .int .long d else throw (.ub .ptrDiffOverflow)

/-- Simple assignment: store, then the value is the stored value
(§6.5.16p3). -/
def assignVal (ctx : Ctx B) (t : CType) (p : Pointer) (v : Value) : Act Value := do
  storeVal ctx t p v
  loadVal ctx t p

def loadInt (ctx : Ctx B) (k : IntKind) (p : Pointer) : Act Int := do
  asInt (← loadVal ctx (.int k) p)

def loadPtr (ctx : Ctx B) (elem : CType) (p : Pointer) : Act Pointer := do
  asPtr (← loadVal ctx (.pointer {} elem) p)

/-- The number of the left operand `v` of a compound assignment, converted to
the kind `ck` of the operation (§6.5.16.2p3, §6.3.1.8), if it has one. That
kind is no character type (§6.3.1.1p2), so what `v` carries is gone. -/
def opLeft? (dm : DataModel) (ck : IntKind) : Value → Option Int
  | .int _ x => some (dm.convert ck x)
  | .byte _ x (.prov _) => if ck.isChar then none else some (dm.convert ck x)
  | _ => none

/-- `opLeft?`, where using an operand without a number is undefined. -/
def opLeft (dm : DataModel) (ck : IntKind) (v : Value) : Act Int :=
  match opLeft? dm ck v, v with
  | some x, _ => pure x
  | none, .byte _ _ .indet => throw (.ub .uninitialized)
  | none, .missing => throw (.ub .missingReturn)
  | none, _ => stuck "expected an integer value"

/-- The rest of a compound assignment once the right operand is known
(§6.5.16.2p3). `old` is the value of the left operand; it is that of a
postfix operator too (§6.5.2.4p2). -/
def assignOpVal (ctx : Ctx B) (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind)
    (post : Bool) (p : Pointer) (old : Value) (v : Value) : Act Value := do
  let o ← opLeft ctx.dm ck old
  -- §6.5.16.2p3: the right operand has the computation kind, unless the
  -- operator is a shift (§6.5.7p3)
  let r ← (if op.isShift then asPromInt v else asIntOf ck v)
  let res ← liftUB (ctx.dm.arith op ck o r)
  let new := ctx.dm.convert lk res
  storeVal ctx (.int lk) p (.int lk new)
  return if post then old else .int lk new

def ptrAssignAddVal (ctx : Ctx B) (elem : CType) (post : Bool) (p old : Pointer) (v : Value) :
    Act Value := do
  let n ← asInt v
  let (s, _) ← sizeAlignOf ctx elem
  let new ← liftUB ((← get).move (8 * ctx.dm.sizeofPointer) old n s)
  storeVal ctx (.pointer {} elem) p (.ptr new)
  return .ptr (if post then old else new)

/-- Check a call of a function of type `fdty` through an expression of
type `fty` (§6.5.2.2p9), allocate the parameters and store the arguments
(§6.5.2.2p4, §6.9.1p10). -/
def bindParams (ctx : Ctx B) (fty fdty : CType) (params : List (Ident × CType))
    (args : List Value) : Act (Env × List AllocId) := do
  -- §6.5.2.2p9: the called function's type must be compatible
  if !callable fdty fty ∨ params.length != args.length then throw (.ub .callMismatch)
  let (env, ids) ← allocObjects ctx [] params
  for ((x, t), v) in params.zip args do
    match env.lookup x with
    | some p => storeVal ctx t p v
    | none => stuck "parameter"
  return (env, ids)

/-- Enter the function `fv` with the arguments `args` (§6.5.2.2p4,
§6.9.1p10): its definition, the environment of its parameters, and their
allocations. -/
def enterFun (ctx : Ctx B) (fty : CType) (fv : Value) (args : List Value) :
    Act (Fun B × Env × List AllocId) := do
  let fd ← lookupFun ctx (← asPtr fv)
  let r ← bindParams ctx fty fd.type fd.params args
  return (fd, r.1, r.2)

/-- A returned value has the function's return type: `return e` converts
`e` as if by assignment (§6.8.6.4p3), and the elaborator makes the
conversion explicit. Another value means an elaborator bug. Returning a
`missing` value (the value of a call of a function that reached its closing
`}`) uses it, which is undefined (§6.9.1p12). A `return` with an
expression of type `void` violates a constraint (§6.8.6.4p1). -/
def retCheck (t : CType) (v : Value) : Act Unit :=
  match t, v with
  | _, .missing => throw (.ub .missingReturn)
  | _, .void => stuck "returned a void value (§6.8.6.4p1)"
  | .int k, .int k' _ => if k' = k then pure () else stuck "returned value of the wrong kind (§6.8.6.4p3)"
  | .int k, .byte k' _ _ =>
    if k' = k ∧ k.isChar = true then pure () else stuck "returned value of the wrong kind (§6.8.6.4p3)"
  | .int _, _ => stuck "returned value of the wrong type (§6.8.6.4p3)"
  | .pointer .., .ptr _ => pure ()
  | .pointer .., _ => stuck "returned value of the wrong type (§6.8.6.4p3)"
  | .composite .., .agg _ => pure ()
  | .composite .., _ => stuck "returned value of the wrong type (§6.8.6.4p3)"
  | .float .float, .int .uint _ | .float .double, .int .ullong _ | .float .longDouble, .agg _ => pure ()
  | .float _, _ => stuck "returned value of the wrong type (§6.8.6.4p3)"
  | _, _ => pure ()

/-- Leave a function whose body completed with `out`: end the lifetime of
the parameters and produce the return value. -/
def leaveFun (ctx : Ctx B) (fd : Fun B) (ids : List AllocId) (out : Outcome) : Act Value := do
  popFrame ctx fd
  killAll ids
  match out with
  | .ret (some v) => do retCheck fd.ret v; pure v
  | .ret none | .normal =>
    if fd.ret == .void then pure .void
    else if fd.name == ctx.mainName then pure (.int .int 0)  -- §5.1.2.2.3
    else pure .missing
  | .brk | .cont => stuck "break or continue outside a loop"
  | .goto l => stuck s!"goto to an undefined label {l}"

/-- Whether an access of `size` bytes at `addr` goes to a device: the bytes
lie inside one device region, and the devices accept the access
(`Platform.accepts`). -/
def inDevice (pf : Platform) (addr size : Nat) : Bool :=
  (pf.devices.any fun (b, n) => b ≤ addr && addr + size ≤ b + n) && pf.accepts addr size

/-- The events a device sees: the accesses that reach a device region
(§5.1.2.3p6), each with the bytes it carried, as a value modulo
`2 ^ (8 * size)`. Volatile accesses to ordinary objects stay inside the
processor. -/
def deviceEvents (pf : Platform) (evs : List Event) : List Event :=
  evs.filterMap fun e => match e with
    | .vread a s x => if inDevice pf a s then some (.vread a s (x % (2 : Int) ^ (8 * s))) else none
    | .vwrite a s x =>
      if inDevice pf a s then some (.vwrite a s (x % (2 : Int) ^ (8 * s))) else none

/-- The `s` bytes a device read delivers: the oracle's value, given the
device events so far, modulo `2 ^ (8 * s)`. -/
def deviceBits (pf : Platform) (evs : List Event) (addr s : Nat) : Nat :=
  (pf.input (deviceEvents pf evs) addr s % (2 : Int) ^ (8 * s)).toNat

/-- Record an observable event. -/
def emit (ev : Event) : Act Unit :=
  modify fun m => { m with events := ev :: m.events }

/-- The events of one access of `s` bytes at `a` to a volatile object, with the number `x`,
the last one first; `ev` is `Event.vread` or `Event.vwrite`, and `w` the size of a register
in bytes. What constitutes an access is implementation-defined (§6.7.3p7): one of at most `w`
bytes is one event, and a larger one, that of a 64-bit integer on a target of 32 bits, is one
of each half, the lower address first, as the target has no instruction that accesses both. -/
def accessEvents (w : Nat) (ev : Nat → Nat → Int → Event) (a s : Nat) (x : Int) : List Event :=
  if s ≤ w then [ev a s x]
  else [ev (a + w) (s - w) (x / (2 : Int) ^ (8 * w) % (2 : Int) ^ (8 * (s - w))), ev a w (x % (2 : Int) ^ (8 * w))]

/-- An access that fits in a register is one event. -/
theorem accessEvents_one {w s : Nat} (h : s ≤ w) (ev : Nat → Nat → Int → Event) (a : Nat) (x : Int) :
    accessEvents w ev a s x = [ev a s x] := if_pos h

/-- Record the events of an access to a volatile object (`accessEvents`). -/
def emitAccess (ctx : Ctx B) (ev : Nat → Nat → Int → Event) (a s : Nat) (x : Int) : Act Unit :=
  modify fun m => { m with events := accessEvents ctx.dm.sizeofPointer ev a s x ++ m.events }

/-- Whether a volatile access of `size` bytes through `p` goes to a device
register: `p` has no provenance (it came from an integer, §6.3.2.3p5),
its target is a device register (`inDevice`), and the access is one of the target's, of at most
the size of a register. Device registers can only be reached by
volatile accesses; any other access through such a pointer is UB. So a 64-bit access to a device on
a target of 32 bits is undefined: the program has to say which half it accesses first. -/
def isDeviceAccess (ctx : Ctx B) (p : Pointer) (size : Nat) : Bool :=
  p.prov == .empty && decide (size ≤ ctx.dm.sizeofPointer) && inDevice ctx.platform p.addr size

/-- A volatile read of an integer of kind `k` at `p` (§6.7.3p7). A device
register's bytes come from the platform, which sees the device events so
far; an ordinary object is read from memory. Either way the read is an observable event (§5.1.2.3p6),
or two for an object larger than a register (`accessEvents`). -/
def volatileLoad (ctx : Ctx B) (k : IntKind) (p : Pointer) : Act Value := do
  let (s, a) ← sizeAlignOf ctx (.int k)
  if isDeviceAccess ctx p s then
    if a ≠ 0 ∧ p.addr % a ≠ 0 then throw (.ub .misaligned)
    -- the device's bytes are read as memory's would be (`Mem.decodeInt`)
    let n := deviceBits ctx.platform (← get).events.reverse p.addr s
    let x ← if k = .bool then (if n ≤ 1 then pure (n : Int) else throw (.ub .uninitialized))
      else pure (ctx.dm.convert k n)
    emit (.vread p.addr s x)
    return .int k x
  else
    let v ← loadVal ctx (.int k) p
    emitAccess ctx .vread p.addr s (← asInt v)
    return v

/-- The number of `v`, which has been converted to kind `k` (§6.5.16.1p2), so
that it carries a byte only if `k` is a character type. -/
def asIntFor (k : IntKind) (v : Value) : Act Int :=
  if k.isChar then asInt v else asPromInt v

/-- `v`, an integer, converted to kind `k` (§6.3.1.3), where `x` is its number
converted: it keeps the byte that `v` carries, if it does (`k` is then a
character type). -/
def convTag (k : IntKind) (x : Int) : Value → Value
  | .byte _ _ t => .byte k x t
  | _ => .int k x

/-- A volatile write of `v`, converted to kind `k`, at `p`. The value of the
assignment is the value written (§6.5.16p3). -/
def volatileStore (ctx : Ctx B) (k : IntKind) (p : Pointer) (v : Value) : Act Value := do
  let (s, a) ← sizeAlignOf ctx (.int k)
  let x := ctx.dm.convert k (← asIntFor k v)
  if isDeviceAccess ctx p s then
    if a ≠ 0 ∧ p.addr % a ≠ 0 then throw (.ub .misaligned)
  else
    storeVal ctx (.int k) p (convTag k x v)
  emitAccess ctx .vwrite p.addr s x
  return convTag k x v

/-- A volatile read of a pointer of type `t` at `p` (§6.7.3p7): one access, whose
event has the address as a number and whose value keeps its provenance. It is an
access to an object in memory: a device register holds no provenance, so there it is
undefined, as reading any object where there is none. -/
def volatilePtrLoad (ctx : Ctx B) (t : CType) (p : Pointer) : Act Value := do
  let (s, _) ← sizeAlignOf ctx t
  let q ← asPtr (← loadVal ctx t p)
  emit (.vread p.addr s q.addr)
  return .ptr q

/-- A volatile write of the pointer `v` of type `t` at `p`, as `volatilePtrLoad`. The
value of the assignment is the value written (§6.5.16p3). -/
def volatilePtrStore (ctx : Ctx B) (t : CType) (p : Pointer) (v : Value) : Act Value := do
  let (s, _) ← sizeAlignOf ctx t
  let q ← asPtr v
  storeVal ctx t p (.ptr q)
  emit (.vwrite p.addr s q.addr)
  return .ptr q

/-- A volatile read of type `t` (§6.7.3p7): of an integer or a pointer type. The
elaborator reads an object of floating type as the integer of its encoding. -/
def volatileRead (ctx : Ctx B) (t : CType) (p : Pointer) : Act Value :=
  match t with
  | .int k => volatileLoad ctx k p
  | .pointer .. => volatilePtrLoad ctx t p
  | _ => stuck "volatile read of a type that is neither an integer nor a pointer type"

/-- A volatile write of type `t` (§6.7.3p7), as `volatileRead`. -/
def volatileWrite (ctx : Ctx B) (t : CType) (p : Pointer) (v : Value) : Act Value :=
  match t with
  | .int k => volatileStore ctx k p v
  | .pointer .. => volatilePtrStore ctx t p v
  | _ => stuck "volatile write of a type that is neither an integer nor a pointer type"

/-- The `case` constants `cs` of a `switch` on `v` are in range of the kind
of `v`: they have been converted to the promoted type of the controlling
expression (§6.8.4.2p5). Otherwise the elaborator has a bug. -/
def caseCheck (dm : DataModel) (cs : List Int) (v : Value) : Act Unit :=
  match v with
  | .int k _ =>
    if cs.all fun c => decide (dm.inRange k c) then pure ()
    else stuck "case constant outside the controlling type (§6.8.4.2p5)"
  | _ => pure ()

/-- The label a `switch` jumps to (§6.8.4.2p5): the matching `case`, else
`default`, else none (the body is skipped). -/
def switchTarget (dm : DataModel) (body : Stmt) (v : Value) : Act (Option Label) := do
  let x ← asPromInt v
  caseCheck dm body.caseLabels v
  if body.hasLabel (.caseOf x) then return some (.caseOf x)
  else if body.hasLabel .defaultCase then return some .defaultCase
  else return none

/-- The contents of an object of type `t` and `s` bytes whose declaration
without an initializer is reached again (§6.2.4p6): as `freshBytes`. -/
def staleBytes (t : CType) (s : Nat) : List MemByte :=
  List.replicate s (if readable t s then .indet else .uninit)

/-- Make the object of type `t` at `p` indeterminate (§6.2.4p6). -/
def uninitAt (ctx : Ctx B) (p : Pointer) (t : CType) : Act Unit := do
  let (s, a) ← sizeAlignOf ctx t
  set (← liftUB ((← get).storeBytes p (staleBytes t s) a))

/-- Make the object `x` indeterminate (§6.2.4p6). -/
def uninitVar (ctx : Ctx B) (env : Env) (x : Ident) (t : CType) : Act Unit := do
  uninitAt ctx (← lookupVar ctx env x) t

/-! ### Evaluation -/

mutual

/-- Evaluate an lvalue to the location it designates. -/
def evalLv (ctx : Ctx Stmt) (env : Env) (fuel : Nat) (e : Expr) : M Pointer :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match e with
    | .var x => act (lookupVar ctx env x)
    | .deref e => do
      let v ← evalRv ctx env fuel e
      act (asPtr v)
    | .member e k tag f => do
      let p ← evalLv ctx env fuel e
      act (memberPtr ctx p k tag f)
    | _ => act (stuck "not an lvalue")
  termination_by structural fuel

/-- Evaluate an rvalue expression. -/
def evalRv (ctx : Ctx Stmt) (env : Env) (fuel : Nat) (e : Expr) : M Value :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match e with
    | .intConst k v => act (constVal ctx k v)
    | .nullPtr _ => pure (.ptr .null)
    | .load t e => do
      let p ← evalLv ctx env fuel e
      act (loadVal ctx t p)
    | .addrOf e | .decay e => do
      let p ← evalLv ctx env fuel e
      pure (.ptr p)
    | .funcAddr f => act (funcVal ctx f)
    | .unop op k e => do
      let v ← evalRv ctx env fuel e
      act (unopVal ctx op k v)
    | .lnot e => do
      let v ← evalRv ctx env fuel e
      act (lnotVal v)
    | .binop op k e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let a ← act (asIntOf k v1)
      let v2 ← evalRv ctx env fuel e2
      act (binopVal ctx op k a v2)
    | .cmp op k e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let a ← act (asIntOf k v1)
      let v2 ← evalRv ctx env fuel e2
      act (cmpVal op k a v2)
    | .ptrCmp op e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let p ← act (asPtr v1)
      let v2 ← evalRv ctx env fuel e2
      act (ptrCmpVal op p v2)
    | .ptrAdd elem e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let p ← act (asPtr v1)
      let v2 ← evalRv ctx env fuel e2
      act (ptrAddVal ctx elem p v2)
    | .ptrDiff elem e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let p ← act (asPtr v1)
      let v2 ← evalRv ctx env fuel e2
      act (ptrDiffVal ctx elem p v2)
    | .cast _ dst e => do
      let v ← evalRv ctx env fuel e
      act (castVal ctx dst v)
    | .logAnd e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let b ← act (truth v1)
      if b then do
        let v2 ← evalRv ctx env fuel e2
        act (truthVal v2)
      else pure (intVal false)
    | .logOr e1 e2 => do
      let v1 ← evalRv ctx env fuel e1
      let b ← act (truth v1)
      if b then pure (intVal true)
      else do
        let v2 ← evalRv ctx env fuel e2
        act (truthVal v2)
    | .cond c e1 e2 => do
      let v ← evalRv ctx env fuel c
      let b ← act (truth v)
      evalRv ctx env fuel (if b then e1 else e2)
    | .assign t lhs rhs => do
      let p ← evalLv ctx env fuel lhs
      let v ← evalRv ctx env fuel rhs
      act (assignVal ctx t p v)
    | .assignOp lk op ck post lhs rhs => do
      -- the object is read after the right operand: a function that the
      -- operand calls does not run between the read and the store
      -- (§6.5.16.2p3)
      let p ← evalLv ctx env fuel lhs
      let v ← evalRv ctx env fuel rhs
      let old ← act (loadVal ctx (.int lk) p)
      act (assignOpVal ctx lk op ck post p old v)
    | .ptrAssignAdd elem post lhs n => do
      let p ← evalLv ctx env fuel lhs
      let v ← evalRv ctx env fuel n
      let old ← act (loadPtr ctx elem p)
      act (ptrAssignAddVal ctx elem post p old v)
    | .vload t e => do
      let p ← evalLv ctx env fuel e
      act (volatileRead ctx t p)
    | .vstore t lhs rhs => do
      let p ← evalLv ctx env fuel lhs
      let v ← evalRv ctx env fuel rhs
      act (volatileWrite ctx t p v)
    | .comma e1 e2 => do
      let _ ← evalRv ctx env fuel e1
      evalRv ctx env fuel e2
    | .call fty f args => do
      let fv ← evalRv ctx env fuel f
      let vs ← evalArgs ctx env fuel args
      callFun ctx fuel fty fv vs
    | .var _ | .deref _ | .member .. => act (stuck "lvalue used as an rvalue")
  termination_by structural fuel

/-- Evaluate arguments left to right. -/
def evalArgs (ctx : Ctx Stmt) (env : Env) (fuel : Nat) (es : List Expr) : M (List Value) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match es with
    | [] => pure []
    | e :: es => do
      let v ← evalRv ctx env fuel e
      let vs ← evalArgs ctx env fuel es
      pure (v :: vs)
  termination_by structural fuel

/-- Call the function designated by `fv`, expecting function type `fty`. -/
def callFun (ctx : Ctx Stmt) (fuel : Nat) (fty : CType) (fv : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    -- `r` is the function, its local environment, and its parameter objects
    let r ← act (enterFun ctx fty fv args)
    let out ← execStmt ctx r.2.1 fuel r.1.body none
    act (leaveFun ctx r.1 r.2.2 out)
  termination_by structural fuel

/-- Execute a statement. With `tgt = some l`, seek the statement labeled
`l` inside `s` and run from there (see the module documentation). -/
def execStmt (ctx : Ctx Stmt) (env : Env) (fuel : Nat) (s : Stmt) (tgt : Option Label) :
    M Outcome :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    -- an explicit bind, so that the `goto` handler stays outside the cases
    (match s, tgt with
      | .skip, none => pure .normal
      | .expr e, none => do
        let _ ← evalRv ctx env fuel e
        pure .normal
      | .seq s1 s2, none => do
        let o ← execStmt ctx env fuel s1 none
        match o with
        | .normal => execStmt ctx env fuel s2 none
        | o => pure o
      | .seq s1 s2, some l =>
        if s1.hasLabel l then do
          let o ← execStmt ctx env fuel s1 (some l)
          match o with
          | .normal => execStmt ctx env fuel s2 none
          | o => pure o
        else execStmt ctx env fuel s2 (some l)
      | .ite c s1 s2, none => do
        let v ← evalRv ctx env fuel c
        let b ← act (truth v)
        execStmt ctx env fuel (if b then s1 else s2) none
      | .ite _ s1 s2, some l =>
        execStmt ctx env fuel (if s1.hasLabel l then s1 else s2) (some l)
      | .while c body, none => do
        let v ← evalRv ctx env fuel c
        let b ← act (truth v)
        if b then do
          let o ← execStmt ctx env fuel body none
          match o with
          | .normal | .cont => execStmt ctx env fuel (.while c body) none
          | .brk => pure .normal
          | o => pure o
        else pure .normal
      | .while c body, some l => do
        let o ← execStmt ctx env fuel body (some l)
        match o with
        | .normal | .cont => execStmt ctx env fuel (.while c body) none
        | .brk => pure .normal
        | o => pure o
      | .doWhile body c, tgt => do
        let o ← execStmt ctx env fuel body tgt
        match o with
        | .normal | .cont => do
          let v ← evalRv ctx env fuel c
          let b ← act (truth v)
          if b then execStmt ctx env fuel (.doWhile body c) none else pure .normal
        | .brk => pure .normal
        | o => pure o
      | .for (some c) step body, none => do
        let v ← evalRv ctx env fuel c
        let b ← act (truth v)
        if b then do
          let o ← execStmt ctx env fuel body none
          match o with
          | .normal | .cont =>
            match step with
            | some st => do
              let _ ← evalRv ctx env fuel st
              execStmt ctx env fuel (.for (some c) step body) none
            | none => execStmt ctx env fuel (.for (some c) step body) none
          | .brk => pure .normal
          | o => pure o
        else pure .normal
      | .for cond step body, tgt => do
        -- no condition (an infinite loop), or entered by a jump
        let o ← execStmt ctx env fuel body tgt
        match o with
        | .normal | .cont =>
          match step with
          | some st => do
            let _ ← evalRv ctx env fuel st
            execStmt ctx env fuel (.for cond step body) none
          | none => execStmt ctx env fuel (.for cond step body) none
        | .brk => pure .normal
        | o => pure o
      | .break, none => pure .brk
      | .continue, none => pure .cont
      | .return none, none => pure (.ret none)
      | .return (some e), none => do
        let v ← evalRv ctx env fuel e
        pure (.ret (some v))
      | .block decls body, tgt => do
        -- `r` is the extended environment and the new objects
        let r ← act (allocObjects ctx env decls)
        let o ← execStmt ctx r.1 fuel body tgt
        act (killAll r.2)
        pure o
      | .labeled _ s, none => execStmt ctx env fuel s none
      | .labeled l s, some l' => execStmt ctx env fuel s (if l == l' then none else some l')
      | .switch _ e body, none => do
        let v ← evalRv ctx env fuel e
        let t ← act (switchTarget ctx.dm body v)
        match t with
        | some l => do
          let o ← execStmt ctx env fuel body (some l)
          match o with
          | .brk => pure .normal
          | o => pure o
        | none => pure .normal
      | .switch _ _ body, some l => do
        let o ← execStmt ctx env fuel body (some l)
        match o with
        | .brk => pure .normal
        | o => pure o
      | .goto l, none => pure (.goto l)
      | .uninit x t, none => do
        act (uninitVar ctx env x t)
        pure .normal
      | _, some _ => act (stuck "label not found")) >>= fun o =>
    match o with
    | .goto l => if s.catches l then execStmt ctx env fuel s (some (.named l)) else pure o
    | o => pure o
  termination_by structural fuel

end

end Interp

/-! ## Program start-up and execution -/

/-- The result of program start-up, before the function bodies are
attached: composite layouts, the addresses of objects with static storage
duration and of functions, the functions' allocations (last function
first), and the memory. -/
structure Startup where
  tenv : TypeEnv
  globals : List (Ident × Pointer)
  funPtrs : List (Ident × Pointer)
  funIds : List AllocId
  mem : Mem

/-- Set up memory for a program with the given composites, objects with
static storage duration (aligned for their types and as their declarations
ask, §6.7.5p6; zero-initialised, then constant initialisers, §6.7.9p10) and functions (one allocation each). Function bodies play no
part. -/
def startup (dm : DataModel) (xlen : Nat) (composites : List CompositeDef)
    (globalVars : List GlobalVar) (funNames : List Ident) (pf : Platform) :
    Except Stop Startup := do
  let tenv ← composites.foldlM (init := ([] : TypeEnv)) fun env d =>
    match TypeEnv.define dm env d with
    | some env' => .ok env'
    | none => .error (.stuck s!"invalid composite definition {d.tag}")
  if pf.devices.any (fun (b, n) => b < 4096 || (b < pf.floor && pf.floor < b + n)) then
    .error (.stuck
      "device regions must lie at or above address 4096 and on one side of the floor")
  -- allocations stay between the floor and the lowest device region above it
  let mut m := Mem.empty xlen pf.place
  m := { m with limit := pf.limit m.limit, floor := pf.floor, devs := pf.devices }
  let mut globals : List (Ident × Pointer) := []
  let mut ids : List (Ident × AllocId) := []
  for g in globalVars do
    let some (s, a) := sizeAlign dm tenv g.ty | .error (.stuck s!"global {g.name} has no size")
    let some (m', id) := m.alloc .object s (Nat.lcm a (max g.align 1)) false (List.replicate s (.byte 0 .empty))
      | .error .outOfMemory
    m := m'
    globals := (g.name, ⟨.alloc id, m.allocs[id]!.base⟩) :: globals
    ids := (g.name, id) :: ids
  let mut funPtrs : List (Ident × Pointer) := []
  let mut funIds : List AllocId := []
  for f in funNames do
    let some (m', id) := m.alloc (.function f) 1 1 true | .error .outOfMemory
    m := m'
    funPtrs := (f, ⟨.alloc id, m.allocs[id]!.base⟩) :: funPtrs
    funIds := id :: funIds
  -- constant initialisers
  for g in globalVars do
    let some base := globals.lookup g.name | .error (.stuck "global")
    for item in g.init do
      let r : Except UB Mem := match item with
        | .int off k v =>
          let s := dm.sizeOf k
          m.storeBytes { base with addr := base.addr + off } (Mem.encodeInt s (dm.convert k v)) 1
        | .addr off x delta =>
          match globals.lookup x <|> funPtrs.lookup x with
          | some p => m.storeBytes { base with addr := base.addr + off }
              (Mem.encodePtr dm.sizeofPointer { p with addr := p.addr + delta }) 1
          | none => .error .invalidDeref
      match r with
      | .ok m' => m := m'
      | .error u => .error (.stuck s!"invalid initialiser for {g.name}: {repr u}")
  -- objects defined `const` become read-only once initialised
  for g in globalVars do
    if g.readOnly then
      if let some id := ids.lookup g.name then
        m := { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } }
  return { tenv, globals, funPtrs, funIds, mem := m }

/-- Set up memory for a program (`startup`), and its execution context. -/
def initProgram {B : Type} (dm : DataModel) (xlen : Nat) (prog : Prog B) (pf : Platform := {}) :
    Except Stop (Ctx B × Mem) := do
  let r ← startup dm xlen prog.composites prog.globals (prog.funs.map (·.name)) pf
  let ctx : Ctx B := { platform := pf, dm := dm, tenv := r.tenv, globals := r.globals,
                       funPtrs := r.funPtrs, funcs := r.funIds.zip prog.funs.reverse,
                       mainName := prog.main }
  return (ctx, r.mem)

/-- The type of `int main(void)`. -/
def mainType : CType := .function (.int .int) [] false

/-- Program start-up up to the call of `main`: memory, context, and a
pointer to `main`. -/
def startProgram {B : Type} (t : safecc.Target) (prog : Prog B) (pf : Platform := {}) :
    Except Stop (Ctx B × Mem × Pointer) := do
  let (ctx, m) ← initProgram t.dataModel t.xlen prog pf
  let some mainPtr := ctx.funPtrs.lookup prog.main | .error (.stuck "no main function")
  return (ctx, m, mainPtr)

/-- The exit status for the value returned by `main`. -/
def exitStatus (v : Value) : Except Stop Int :=
  match v with
  | .int _ x => .ok x
  | _ => .error (.stuck "main did not return an int")

/-- Run `int main(void)`: its return value and the final memory, which holds
the observable events. -/
def runMain (t : safecc.Target) (prog : Program) (pf : Platform) (fuel : Nat) :
    Except Stop (Value × Mem) := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  Interp.callFun ctx fuel mainType (.ptr mainPtr) [] m

/-- Run a program: call `int main(void)` and return its exit status. -/
def runProgram (t : safecc.Target) (prog : Program) (fuel : Nat := 1000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (v, _) ← runMain t prog pf fuel
  exitStatus v

/-- Run a program and return its exit status and its observable events, oldest
first. -/
def runTrace (t : safecc.Target) (prog : Program) (pf : Platform := {})
    (fuel : Nat := 1000000) : Except Stop (Int × List Event) := do
  let (v, m) ← runMain t prog pf fuel
  return (← exitStatus v, m.events.reverse)

end safecc.C
