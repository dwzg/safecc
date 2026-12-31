-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Abi

/-!
# The raw-memory language

The sixth intermediate language (pass 7 of `docs/planning/04-compiler.md`).
Its programs are those of the calling-convention language
(`safecc.Compiler.Abi`), and so is its control: one register file, stack
slots per activation, arguments and results in `a0`–`a7`. What changes is
the memory and the values.

* **Flat memory.** Memory is a byte at every address. There is no
  provenance, no liveness check, no bounds check and no uninitialised byte:
  the machine reads whatever bytes lie at an address, as RISC-V does.
* **Words.** A pointer is its address. Registers hold words (`int`), the
  bytes of a struct or union (`agg`, until a later pass puts them in
  memory), or no value (`undef`).
* **Where objects lie** is still decided by the platform's allocation
  oracle (`Platform.place`, §6.2.4p2), which sees only the *slots* of the
  allocations: their base, size and liveness. The machine keeps these slots
  to ask the oracle, and so places every object exactly where the C
  semantics does. A later pass replaces the oracle by a stack pointer.
* **Two checks.** Calls and returns do not check types, and accesses do not
  check types or provenance. An access must lie inside a live allocation
  of an object, not of a function (`Mem.canAccess`, §6.2.4p2, §6.5.3.2p4,
  §6.2.5p1: a function is not an object), as every access of a program
  without undefined behaviour does: later passes keep data of their own in
  memory (return addresses, the bytes of structures) where the program
  then cannot reach it. And its address must be a multiple of the alignment
  of its type (`sizeAt`, §6.3.2.3p7, §6.5.3.2p4), so that the RISC-V machine
  makes no misaligned access (`Rv.Config.aligned`). A program that does
  not fail in the calling-convention language never fails these checks, and the
  simulation proof shows that the raw machine then computes the same
  results.
-/

namespace safecc.Compiler.Raw

open safecc.C (callable Ident CType IntKind Pointer Ctx Fun Slot Placement Event Stop Fault Platform
  AllocId startProgram mainType DataModel)
open safecc.C.Interp (inDevice deviceBits)
open Sel (Graph Program FunDef Op Instr ofInt)
open Cfg (Node)

/-- A register value: a word, the bytes of a struct or union, or no value. -/
inductive Val where
  | int (n : Nat)
  | agg (bs : List UInt8)
  | undef
  deriving Inhabited

/-- The registers, or the stack slots of an activation. -/
abbrev Regs := Nat → Val

def Regs.init : Regs := fun _ => .undef

def Regs.set (r : Regs) (d : Nat) (v : Val) : Regs := fun t => if t = d then v else r t

/-- The bits of a value as an `X`-bit word; 0 for anything but a word. -/
def Val.bits (X : Nat) : Val → Nat
  | .int n => n % 2 ^ X
  | _ => 0

/-- Whether a value is a word. -/
def Val.isWord : Val → Bool
  | .int _ => true
  | _ => false

/-- The memory: a byte at every address, the slots of the allocations so
far (for the oracle), the end of the address range available to
allocations, the observable events (most recent first), the oracle, and
the address range `[autoLo, autoHi)` of automatic objects that have no
slot (empty here; the stack-pointer machine `Stk` allocates there). -/
structure Mem where
  bytes : Nat → UInt8
  slots : List Slot
  limit : Nat
  events : List Event
  place : Placement
  autoLo : Nat := 0
  autoHi : Nat := 0
  /-- The bytes of the frames of the calls in progress
  (`Interp.pushFrame`). -/
  frames : Nat := 0
  /-- The allocations of functions, which cannot be accessed (§6.2.5p1,
  §6.5.3.2p4). Start-up makes them; later allocations are objects. -/
  funs : List AllocId := []
  /-- The start of the address range available to allocations
  (`safecc.C.Mem.floor`). -/
  floor : Nat := 0

instance : Inhabited Mem :=
  ⟨{ bytes := fun _ => 0, slots := [], limit := 0, events := [], place := Placement.bump }⟩

/-- The primitive actions: memory state and faults. -/
abbrev Act := StateT Mem (Except Fault)

def stuck {α : Type} (msg : String) : Act α := throw (.stuck msg)

/-- Variables in scope: their addresses. -/
abbrev Env := List (Ident × Nat)

/-- A block's allocations and the variables in scope outside it. -/
abbrev Scope := List AllocId × Env

namespace Mem

/-- `n` bytes from address `a`. -/
def read (m : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => m.bytes (a + i)

/-- Write bytes from address `a`. -/
def write (m : Mem) (a : Nat) (bs : List UInt8) : Mem :=
  { m with bytes := fun x => if a ≤ x ∧ x < a + bs.length then bs.getD (x - a) 0 else m.bytes x }

/-- An allocation fits, as in the C memory (`safecc.C.Mem.fits`). -/
def fits (m : Mem) (base size align : Nat) : Bool :=
  base % align == 0 && max 4096 m.floor ≤ base && base + size + 1 ≤ m.limit &&
    m.slots.all fun a => !a.live || base + size < a.base || a.base + a.size < base

/-- A new allocation where the oracle puts it (§6.2.4p2), or `none` if it
does not fit (`safecc.C.Mem.alloc`). -/
def alloc (m : Mem) (size align : Nat) : Option (Mem × AllocId × Nat) :=
  let size := max size 1
  let align := max align 1
  let base := m.place .object m.slots size align
  if m.fits base size align then
    some ({ m with slots := m.slots ++ [⟨base, size, true⟩] }, m.slots.length, base)
  else none

/-- End the lifetime of an allocation (§6.2.4p2). -/
def kill (m : Mem) (id : AllocId) : Mem :=
  { m with slots := m.slots.modify id fun s => { s with live := false } }

/-- Whether the `n` bytes at `a` lie inside one live allocation of an
object, or inside the range of automatic objects without a slot, if it is
not empty: only an object can be accessed, during its lifetime (§6.2.4p2,
§6.5.3.2p4), and a function is not an object (§6.2.5p1). -/
def canAccess (m : Mem) (a n : Nat) : Bool :=
  (m.autoLo < m.autoHi && m.autoLo ≤ a && a + n ≤ m.autoHi) ||
    m.slots.zipIdx.any fun (s, i) =>
      !m.funs.contains i && s.live && s.base ≤ a && a + n ≤ s.base + s.size

theorem canAccess_iff (m : Mem) (a n : Nat) : m.canAccess a n = true ↔
    (m.autoLo < m.autoHi ∧ m.autoLo ≤ a ∧ a + n ≤ m.autoHi) ∨
    ∃ i s, m.slots[i]? = some s ∧ i ∉ m.funs ∧ s.live = true ∧ s.base ≤ a ∧
      a + n ≤ s.base + s.size := by
  unfold canAccess
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Prod.exists, List.mem_zipIdx_iff_getElem?, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, and_assoc]
  constructor
  · rintro (h | ⟨s, i, h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨i, s, h1, h2⟩
  · rintro (h | ⟨i, s, h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨s, i, h1, h2⟩

/-- An access the memory allows lies in the range of automatic objects or
in a live slot. -/
theorem canAccess_slot {m : Mem} {a n : Nat} (h : m.canAccess a n = true) :
    (m.autoLo < m.autoHi ∧ m.autoLo ≤ a ∧ a + n ≤ m.autoHi) ∨
    ∃ s ∈ m.slots, s.live = true ∧ s.base ≤ a ∧ a + n ≤ s.base + s.size := by
  rcases (canAccess_iff m a n).1 h with h | ⟨i, s, h1, -, h2⟩
  · exact .inl h
  · exact .inr ⟨s, List.mem_of_getElem? h1, h2⟩

end Mem

section Actions

/-! The primitive actions do not look at function bodies: they serve every
language from this one on. -/

variable {B : Type} (ctx : Ctx B)

/-- `XLEN`. -/
def xlen : Nat := 8 * ctx.dm.sizeofPointer

def sizeAlignOf (t : CType) : Act (Nat × Nat) :=
  match safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | some p => pure p
  | none => stuck "raw: type has no size"

/-- The size and the alignment of the type `t`, for an access at `a`, which
must be a multiple of the alignment (§6.3.2.3p7, `Mem.check`). -/
def sizeAt (t : CType) (a : Nat) : Act (Nat × Nat) :=
  match safecc.C.sizeAlign ctx.dm ctx.tenv t with
  | some p => if p.2 ≠ 0 ∧ a % p.2 ≠ 0 then stuck "raw: misaligned access" else pure p
  | none => stuck "raw: type has no size"

/-- Check that the `n` bytes at `a` may be accessed (`Mem.canAccess`). -/
def access (a n : Nat) : Act Unit := do
  if (← get).canAccess a n then pure () else stuck "raw: access outside every object"

/-- Read a value of type `t` at `a` (lvalue conversion, §6.3.2.1p2;
`Interp.loadVal`, then `Sel.ofValue`). -/
def loadVal (t : CType) (a : Nat) : Act Val := do
  let (s, _) ← sizeAt ctx t a
  access a s
  let bs := (← get).read a s
  let n := safecc.C.Mem.leValue bs
  match t with
  | .int k => return .int (ofInt (xlen ctx) (if k = .bool then n else ctx.dm.convert k n))
  | .pointer .. => return .int n
  | .composite .. => return .agg bs
  | _ => stuck "raw: cannot load a value of this type"

/-- Store the value in a register as type `t` at `a` (assignment,
§6.5.16.1p2; `Sel.toValue`, then `Interp.storeVal`). -/
def storeVal (t : CType) (a : Nat) (v : Val) : Act Unit := do
  let (s, _) ← sizeAt ctx t a
  let bs ← match t, v with
    | .int k, .int n =>
      pure (safecc.C.Mem.leBytes s
        ((ctx.dm.convert k (ctx.dm.convert k n)) % (2 : Int) ^ (8 * s)).toNat)
    | .pointer .., .int n => pure (safecc.C.Mem.leBytes s n)
    | .composite .., .agg bs => if bs.length = s then pure bs else stuck "raw: aggregate size"
    | _, _ => stuck "raw: cannot store this value"
  access a s
  modify fun m => m.write a bs

/-- A volatile read of kind `k` at `a` (§6.7.3p7, `Interp.volatileLoad`). An
access inside a device region goes to the device. -/
def volatileLoad (k : IntKind) (a : Nat) : Act Val := do
  let (s, _) ← sizeAt ctx (.int k) a
  let x : Int ← if inDevice ctx.platform a s then do
      let n := deviceBits ctx.platform (← get).events.reverse a s
      pure (if k = .bool then (n : Int) else ctx.dm.convert k n)
    else do
      access a s
      let n := safecc.C.Mem.leValue ((← get).read a s)
      pure (if k = .bool then (n : Int) else ctx.dm.convert k n)
  modify fun m => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vread a s x ++ m.events }
  return .int (ofInt (xlen ctx) x)

/-- A volatile write of the value in a register, as kind `k`, at `a`
(§6.7.3p7, `Interp.volatileStore`). -/
def volatileStore (k : IntKind) (a : Nat) (v : Val) : Act Unit := do
  let (s, _) ← sizeAt ctx (.int k) a
  let x ← match v with
    | .int n => pure (ctx.dm.convert k (ctx.dm.convert k n))
    | _ => stuck "raw: volatile store of a non-word"
  if inDevice ctx.platform a s then pure ()
  else do
    access a s
    modify fun m => m.write a (safecc.C.Mem.leBytes s (x % (2 : Int) ^ (8 * s)).toNat)
  modify fun m => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vwrite a s x ++ m.events }

/-- The integer kind as which the machine accesses a volatile object of type `t`: a
pointer is an address, a number of the kind `unsigned long` (J.3.13), once its
provenance is erased. -/
def volKind : CType → Option IntKind
  | .int k => some k
  | .pointer .. => some .ulong
  | _ => none

/-- A volatile read of type `t` (`Interp.volatileRead`). -/
def volatileRead (t : CType) (a : Nat) : Act Val :=
  match volKind t with
  | some k => volatileLoad ctx k a
  | none => stuck "raw: volatile read of a type that is neither an integer nor a pointer type"

/-- A volatile write of type `t` (`Interp.volatileWrite`). -/
def volatileWrite (t : CType) (a : Nat) (v : Val) : Act Unit :=
  match volKind t with
  | some k => volatileStore ctx k a v
  | none => stuck "raw: volatile write of a type that is neither an integer nor a pointer type"

/-- Allocate one object (§6.2.4p2). -/
def allocObject (s a : Nat) : Act (AllocId × Nat) := do
  match (← get).alloc s a with
  | some (m', id, base) =>
    set m'
    return (id, base)
  | none => throw .outOfMemory

/-- Allocate automatic objects (§6.2.4p6, `Interp.allocObjects`). -/
def allocObjects (env : Env) (decls : List (Ident × CType)) : Act (Env × List AllocId) :=
  decls.foldlM (init := (env, [])) fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    let (id, base) ← allocObject s a
    return ((x, base) :: env, id :: ids)

/-- End the lifetime of objects (§6.2.4p2). -/
def killAll (ids : List AllocId) : Act Unit :=
  modify fun m => ids.foldl Mem.kill m

/-- Close `k` scopes, ending the lifetime of their objects (§6.2.4p6,
`Cfg.closeScopes`). -/
def closeScopes : Nat → Env → List Scope → Act (Env × List Scope)
  | 0, env, scopes => pure (env, scopes)
  | _ + 1, _, [] => stuck "raw: no scope to close"
  | k + 1, _, (ids, env) :: scopes => do
    killAll ids
    closeScopes k env scopes

/-- The address of the object `x` (§6.5.1p2). -/
def lookupVar (env : Env) (x : Ident) : Act Nat :=
  match env.lookup x <|> (ctx.globals.lookup x).map (·.addr) with
  | some a => pure a
  | none => stuck "raw: unknown object"

/-- The address of the function `f` (§6.3.2.1p4). -/
def funcVal (f : Ident) : Act Nat :=
  match ctx.funPtrs.lookup f with
  | some p => pure p.addr
  | none => stuck "raw: unknown function"

/-- The address of the function a call calls (`Sel.callee`). -/
def callee (r : Regs) : Flat.Callee → Act Val
  | .tmp t => pure (r t)
  | .fn f => do return .int (← funcVal ctx f)

/-- The callee's address does not depend on the memory. -/
theorem callee_ok {r : Regs} {f : Flat.Callee} {M M' : Mem} {v : Val}
    (h : callee ctx r f M = .ok (v, M')) : M' = M ∧ ∀ M1, callee ctx r f M1 = .ok (v, M1) := by
  cases f with
  | tmp t => cases h; exact ⟨rfl, fun _ => rfl⟩
  | fn g =>
    unfold callee funcVal at h ⊢
    cases hg : ctx.funPtrs.lookup g with
    | none => simp only [hg] at h; cases h
    | some p => simp only [hg] at h ⊢; cases h; exact ⟨rfl, fun _ => rfl⟩

/-- The callee's address depends on the location that holds it, and on
where the functions are. -/
theorem callee_congr {C : Type} {ctx' : Ctx C} (hp : ctx'.funPtrs = ctx.funPtrs) {r r' : Regs}
    {f : Flat.Callee} (h : ∀ t ∈ f.temps, r' t = r t) : callee ctx' r' f = callee ctx r f := by
  cases f with
  | tmp t => simp only [callee, h t (List.mem_singleton_self t)]
  | fn g => simp only [callee, funcVal, hp]

/-- Take the frame of a call of `f` (`Interp.pushFrame`, §5.2.4.1). -/
def pushFrame (f : Fun B) : Act Unit := do
  let m ← get
  if ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name then throw .outOfMemory
  set { m with frames := m.frames + ctx.platform.frame f.name }

/-- Give back the frame of a call of `f` (`Interp.popFrame`). -/
def popFrame (f : Fun B) : Act Unit :=
  modify fun m => { m with frames := m.frames - ctx.platform.frame f.name }

/-- The function at address `a`: the one whose allocation starts there
(§6.5.2.2p1); its call takes its frame. -/
def lookupFun (a : Nat) : Act (Fun B) := do
  let m ← get
  match ctx.funcs.find? fun (id, _) => (m.slots[id]?.map (·.base)) == some a with
  | some (_, f) => do pushFrame ctx f; pure f
  | none => stuck "raw: no function at this address"

/-- The value an operation writes to its destination, if any
(`Sel.Op.eval`). -/
def Op.eval (env : Env) (r : Regs) : Op → Act (Option Val)
  | .li _ n => pure (some (.int (n % 2 ^ xlen ctx)))
  | .mv _ a => pure (some (r a))
  | .alu o _ a b =>
    if (r a).isWord && (r b).isWord then
      pure (some (.int (o.eval (xlen ctx) ((r a).bits (xlen ctx)) ((r b).bits (xlen ctx)))))
    else stuck "raw: operand is not a word"
  | .alui o _ a imm =>
    if (r a).isWord then
      pure (some (.int (o.eval (xlen ctx) ((r a).bits (xlen ctx)) (ofInt (xlen ctx) imm))))
    else stuck "raw: operand is not a word"
  | .ext _ a s w =>
    let n := (r a).bits (xlen ctx)
    if (r a).isWord then
      pure (some (.int (if s then ofInt (xlen ctx) (Int.bmod n (2 ^ w)) else n % 2 ^ w)))
    else stuck "raw: operand is not a word"
  | .la _ x => do return some (.int (← lookupVar ctx env x))
  | .lfun _ f => do return some (.int (← funcVal ctx f))
  | .toInt _ a _ =>
    match r a with
    | .int n => pure (some (.int n))
    | _ => stuck "raw: operand is not a word"
  | .toPtr _ a =>
    match r a with
    | .int n => pure (some (.int (n % 2 ^ xlen ctx)))
    | _ => stuck "raw: operand is not a word"
  -- the base of an access is a word: a pointer in the source (§6.5.3.2p4)
  | .load _ t a off =>
    if (r a).isWord then do
      return some (← loadVal ctx t (ofInt (xlen ctx) ((r a).bits (xlen ctx) + off)))
    else stuck "raw: address is not a word"
  | .store t a off b =>
    if (r a).isWord then do
      storeVal ctx t (ofInt (xlen ctx) ((r a).bits (xlen ctx) + off)) (r b)
      return none
    else stuck "raw: address is not a word"
  | .vload _ t a =>
    if (r a).isWord then do return some (← volatileRead ctx t ((r a).bits (xlen ctx)))
    else stuck "raw: address is not a word"
  | .vstore t a b =>
    if (r a).isWord then do
      volatileWrite ctx t ((r a).bits (xlen ctx)) (r b)
      return none
    else stuck "raw: address is not a word"
  | .call .. => stuck "raw: call evaluated as an operation"

/-- Allocate the parameters and store the arguments (§6.5.2.2p4, §6.9.1p10,
`Interp.bindParams`). -/
def bindParams (params : List (Ident × CType)) (vs : List Val) : Act (Env × List AllocId) := do
  let (env, ids) ← allocObjects ctx [] params
  for ((x, t), v) in params.zip vs do
    match env.lookup x with
    | some a => storeVal ctx t a v
    | none => stuck "raw: parameter"
  return (env, ids)

/-- Whether a return type is an integer or a pointer type, of which a
struct value is not a value (§6.8.6.4p3). -/
def scalarRet : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

/-- The value a function returns, in a register (`Interp.leaveFun`, then
`Sel.ofValue`): the register's value as the return type, or, without one,
no value (`0` for `main`, §5.1.2.2.3; §6.8.6.4p3). A struct value is not
a value of an integer or pointer return type (§6.8.6.4p3, as
`Interp.retCheck`). -/
def leaveFun (fd : Fun B) (ids : List AllocId) (t : Option Val) : Act Val := do
  popFrame ctx fd
  killAll ids
  match t with
  | some (.int n) =>
    match fd.ret with
    | .int k => pure (.int (ofInt (xlen ctx) (ctx.dm.convert k n)))
    | _ => pure (.int (ofInt (xlen ctx) n))
  | some (.agg bs) =>
    if scalarRet fd.ret then stuck "raw: a struct value returned for a scalar type"
    else pure (.agg bs)
  | some v => pure v
  | none =>
    if fd.ret == .void then pure .undef
    else if fd.name == ctx.mainName then pure (.int 0)
    else pure .undef

end Actions

/-! ## The machine -/

variable (ctx : Ctx Graph)

/-- An activation: as in the calling-convention language, with the
variables' addresses. -/
structure Activation where
  fd : FunDef
  params : List AllocId
  pc : Node
  env : Env
  scopes : List Scope
  slots : Regs
  deriving Inhabited

inductive State where
  | run (a : Activation) (regs : Regs) (stk : List Activation)
  | call (fty : CType) (fv : Val) (regs : Regs) (stk : List Activation)
  | ret (regs : Regs) (stk : List Activation)
  deriving Inhabited

/-- The values of all locations: the registers, then the slots. -/
def view (regs slots : Regs) : Regs :=
  fun l => if l < 32 then regs l else slots (l - 32)

def write (regs slots : Regs) (l : Nat) (v : Val) : Regs × Regs :=
  if l < 32 then (regs.set l v, slots) else (regs, slots.set (l - 32) v)

def setDest (regs slots : Regs) : Option Nat → Option Val → Regs × Regs
  | some d, some v => write regs slots d v
  | _, _ => (regs, slots)

/-- One transition (`Abi.step`). -/
def step : State → Act State
  | .run a regs stk =>
    let r := view regs a.slots
    match a.fd.body.code[a.pc]? with
    | none => stuck "raw: no instruction"
    | some i =>
      match i with
      | .jump k s => do
        let c ← closeScopes k a.env a.scopes
        pure (.run { a with pc := s, env := c.1, scopes := c.2 } regs stk)
      | .op (.call _ fty f _) s => do
        let fv ← callee ctx r f
        pure (.call fty fv regs ({ a with pc := s } :: stk))
      | .op o s => do
        let v ← Op.eval ctx a.env r o
        let w := setDest regs a.slots o.dest v
        pure (.run { a with pc := s, slots := w.2 } w.1 stk)
      | .cond t s1 s2 =>
        if (r t).isWord then
          pure (.run { a with pc := if (r t).bits (xlen ctx) != 0 then s1 else s2 } regs stk)
        else stuck "raw: condition is not a word"
      | .jumpTable t cases dflt =>
        if (r t).isWord then
          pure (.run { a with pc := (cases.lookup ((r t).bits (xlen ctx))).getD dflt } regs stk)
        else stuck "raw: condition is not a word"
      | .enter decls s => do
        let e ← allocObjects ctx a.env decls
        pure (.run { a with pc := s, env := e.1, scopes := (e.2, a.env) :: a.scopes } regs stk)
      | .uninit _ _ s => pure (.run { a with pc := s } regs stk)
      | .ret t => do
        let _ ← closeScopes a.scopes.length a.env a.scopes
        let v ← leaveFun ctx a.fd a.params (t.map r)
        pure (.ret (regs.set (Abi.argReg 0) v) stk)
      | .exit t =>
        match r t with
        | .int n => pure (.ret (regs.set (Abi.argReg 0) (.int n)) [])
        | _ => stuck "raw: the status is not an integer"
      | .unreachable => stuck "raw: unreachable"
  | .call fty fv regs stk =>
    -- the called expression is a pointer (§6.5.2.2p1), so a word
    if fv.isWord then do
      let fd ← lookupFun ctx (fv.bits (xlen ctx))
      if Abi.nArgRegs < fd.params.length then stuck "raw: more than eight arguments"
      -- §6.5.2.2p9: the called function's type must be compatible with the call's
      if !callable fd.type fty then stuck "raw: call through another function type"
      let vs := (List.range fd.params.length).map fun i => regs (Abi.argReg i)
      let b ← bindParams ctx fd.params vs
      pure (.run { fd, params := b.2, pc := fd.body.entry, env := b.1, scopes := [],
                   slots := Regs.init } regs stk)
    else stuck "raw: callee is not a word"
  | .ret regs (a :: stk) => pure (.run a regs stk)
  | .ret _ [] => stuck "raw: return from the program"

/-- The machine as a transition system. `main` returns an `int` in `a0`. -/
def lts : LTS where
  S := State × Mem
  step := fun (s, m) => step ctx s m
  final := fun (s, _) =>
    match s with
    | .ret regs [] =>
      match regs (Abi.argReg 0) with
      | .int n => some (ctx.dm.convert .int n)
      | _ => none
    | _ => none
  events := fun (_, m) => m.events.reverse

def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

def run : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') => run n s' m'
      | .error f => .error f

/-! ## Start-up -/

/-- The byte at address `a` of the C memory: that of the live object
containing it, else 0. -/
def byteAt (m : safecc.C.Mem) (a : Nat) : UInt8 :=
  match m.allocs.find? fun x => x.live && x.kind == .object && x.base ≤ a && a < x.base + x.size with
  | some x =>
    match x.bytes[a - x.base]? with
    | some (.byte v _) => v
    | _ => 0
  | none => 0

/-- The allocations of functions in a C memory. -/
def funIds (m : safecc.C.Mem) : List AllocId :=
  (m.allocs.zipIdx.filter fun (x, _) => x.kind != .object).map (·.2)

/-- The raw memory of a C memory: its bytes without provenance, the same
slots, and which of them are functions'. -/
def ofMem (m : safecc.C.Mem) : Mem :=
  { bytes := byteAt m, slots := m.slots, limit := m.limit, events := m.events, place := m.place,
    frames := m.frames, funs := funIds m, floor := m.floor }

/-- Run `int main(void)` for at most `steps` transitions: its exit status.
The memory starts as the C memory after start-up, without provenance. -/
def runProgram (t : safecc.Target) (prog : Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match run ctx steps (.call safecc.C.mainType (.int mainPtr.addr) Regs.init []) (ofMem m) with
  | .ok (.ret regs [], _) =>
    match regs (Abi.argReg 0) with
    | .int n => .ok (ctx.dm.convert .int n)
    | _ => .error (.stuck "main did not return an int")
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

end safecc.Compiler.Raw
