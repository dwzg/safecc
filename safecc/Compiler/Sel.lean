-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Cfg

/-!
# The selection language

The third intermediate language (pass 4 of `docs/planning/04-compiler.md`).
It keeps the graphs, scopes and abstract memory of the graph language
(`safecc.Compiler.Cfg`), but temporaries hold machine words and the
operations on them are those of RISC-V (RV64IM, the base and `M`
extensions), plus a few pseudo-operations that pass 10 expands.

## Values

A temporary holds an integer word, a pointer word (its address with its
TS 6010 provenance), the bytes of a struct or union, or nothing. The
integer/pointer tag and the provenance are ghost information that pass 7
erases together with the abstract memory. The C integer `x` of any kind is
represented by the word `x mod 2^XLEN` (two's complement, zero-extended for
unsigned kinds and sign-extended for signed ones, §6.2.6.2).

## Operations

Arithmetic follows the RISC-V unprivileged specification (chapter "RV32I/
RV64I Base Integer Instruction Set" and chapter "M Extension"): results are
taken modulo `2^XLEN`, division by zero gives all ones (quotient) or the
dividend (remainder), and signed overflow of division gives the dividend
(quotient) or zero (remainder). Immediates are unrestricted; pass 10
legalises large ones. Memory operations are those of the C semantics, with
values converted to and from words at their C type.
-/

namespace safecc.Compiler.Sel

open safecc.C (Ident Label IntKind CType Value Pointer Provenance ByteTag Env Ctx Act Outcome AllocId
  Fun Prog Mem MemByte Platform Stop Fault Event DataModel startProgram mainType exitStatus)
open safecc.C.Interp
open Flat (Temp)
open Cfg (Node Scope)

/-! ## Words -/

/-- A register value. -/
inductive Val where
  /-- An integer word, below `2^XLEN`. -/
  | int (n : Nat)
  /-- An integer word that carries the byte it was read from
  (`safecc.C.Value.byte`). Pass 7 erases what it carries. -/
  | byte (n : Nat) (tag : ByteTag)
  /-- A pointer word: its address and provenance. -/
  | ptr (p : Pointer)
  /-- The bytes of a struct or union value. -/
  | agg (bs : List MemByte)
  /-- No value (an unwritten temporary, the result of a `void` call). -/
  | undef
  deriving Inhabited

/-- The temporaries of an activation. -/
abbrev Regs := Temp → Val

def Regs.init : Regs := fun _ => .undef

def Regs.set (r : Regs) (d : Temp) (v : Val) : Regs := fun t => if t = d then v else r t

/-- The word `z mod 2^X`. -/
def ofInt (X : Nat) (z : Int) : Nat := (z % (2 : Int) ^ X).toNat

/-- The signed (two's complement) reading of an `X`-bit word. -/
def sgn (X n : Nat) : Int := Int.bmod n (2 ^ X)

/-- The bits of a value as an `X`-bit word: the address of a pointer, 0
for anything else. Addresses lie below `2^X` in every reachable memory
(`Mem.Bounded`), so a pointer's address is its word. -/
def Val.bits (X : Nat) : Val → Nat
  | .int n | .byte n _ => n % 2 ^ X
  | .ptr p => p.addr
  | _ => 0

/-- Whether a value is a word: an integer or a pointer, and not one whose byte
is indeterminate, which the machine has no value for. Arithmetic,
conversions between integers and pointers, conditions and `switch` need
one; a temporary with no value (`undef`, the
C `missing` value, whose use is undefined, §6.9.1p12) or with the bytes of
a struct is never an operand of a C operation that succeeds. -/
def Val.isWord : Val → Bool
  | .int _ | .ptr _ | .byte _ (.prov _) => true
  | _ => false

/-- The register value of a C value. -/
def ofValue (X : Nat) : Value → Val
  | .int _ x => .int (ofInt X x)
  | .byte _ x t => .byte (ofInt X x) t
  | .ptr p => .ptr p
  | .agg bs => .agg bs
  | .void | .missing => .undef

/-- The C value of type `t` a register value stands for, as a store, an
argument or a returned value uses it. -/
def toValue (dm : DataModel) (t : CType) : Val → Value
  | .int n => match t with
    | .int k => .int k (dm.convert k n)
    | .float _ => .missing
    | _ => .int .long n
  | .byte n tag => match t with
    | .int k => if k.isChar then .byte k (dm.convert k n) tag else .missing
    | .float _ => .missing
    | _ => .byte .uchar n tag
  | .ptr p => .ptr p
  | .agg bs => match t with
    | .float _ => .missing
    | _ => .agg bs
  | .undef => .missing

/-! ## Operations -/

/-- The value of an object, not of floating type: a program with floating
objects is not translated (`Select.fitsTy`), as they are objects of their
encodings in a program that is compiled. -/
def loadObj {B : Type} (ctx : Ctx B) (t : CType) (p : Pointer) : Act Value :=
  if t.isFloat then stuck "sel: an object of floating type" else loadVal ctx t p

/-- Register-register operations (RV64IM). -/
inductive AluOp where
  | add | sub | mul | div | divu | rem | remu | sll | srl | sra | slt | sltu | and | or | xor
  deriving DecidableEq, Repr, Inhabited

/-- An operation on `X`-bit words (RISC-V unprivileged specification,
integer computational instructions and the `M` extension). -/
def AluOp.eval (X : Nat) (o : AluOp) (a b : Nat) : Nat :=
  match o with
  | .add => (a + b) % 2 ^ X
  | .sub => ofInt X ((a : Int) - b)
  | .mul => (a * b) % 2 ^ X
  | .div => if b = 0 then 2 ^ X - 1 else ofInt X ((sgn X a).tdiv (sgn X b))
  | .divu => if b = 0 then 2 ^ X - 1 else a / b
  | .rem => if b = 0 then a else ofInt X ((sgn X a).tmod (sgn X b))
  | .remu => if b = 0 then a else a % b
  | .sll => (a <<< (b % X)) % 2 ^ X
  | .srl => a >>> (b % X)
  | .sra => ofInt X ((sgn X a) >>> (b % X))
  | .slt => if sgn X a < sgn X b then 1 else 0
  | .sltu => if a < b then 1 else 0
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

/-- Apply an operation to register values. `add` with a pointer first
operand keeps its provenance (pointer arithmetic, §6.5.6p8); every other
result is an integer. -/
def aluVal (X : Nat) (o : AluOp) (a : Val) (b : Nat) : Val :=
  match o, a with
  | .add, .ptr p => .ptr { p with addr := (p.addr + b) % 2 ^ X }
  | _, _ => .int (o.eval X (a.bits X) b)

/-- Operations. Pseudo-operations (`li`, `mv`, `ext`, `la`, `lfun`,
`toInt`, `toPtr`) expand to at most two RISC-V instructions in pass 10. -/
inductive Op where
  /-- `d := n`. -/
  | li (d : Temp) (n : Nat)
  /-- `d := a`. -/
  | mv (d a : Temp)
  | alu (o : AluOp) (d a b : Temp)
  /-- The operation with the immediate `imm` as its second operand. -/
  | alui (o : AluOp) (d a : Temp) (imm : Int)
  /-- The low `w` bits of `a`, sign- or zero-extended (the conversion to an
  integer kind of width `w`, §6.3.1.3). -/
  | ext (d a : Temp) (signed : Bool) (w : Nat)
  /-- The address of the object `x` (§6.5.1p2). -/
  | la (d : Temp) (x : Ident)
  /-- The address of the function `f` (§6.3.2.1p4). -/
  | lfun (d : Temp) (f : Ident)
  /-- The integer of a pointer's address, exposing its allocation
  (§6.3.2.3p6); an integer stays as it is. A value that carries a byte
  keeps it if `byte` is set, as in a conversion to a character type
  (§6.2.6.1p4), and is its number if not. -/
  | toInt (d a : Temp) (byte : Bool)
  /-- The pointer for an integer, with provenance recovered from the exposed
  allocations (§6.3.2.3p5); a pointer stays as it is. -/
  | toPtr (d a : Temp)
  /-- Read a value of type `t` at `a + off` (§6.3.2.1p2). -/
  | load (d : Temp) (t : CType) (a : Temp) (off : Int)
  /-- Store the value in `b` as type `t` at `a + off`. -/
  | store (t : CType) (a : Temp) (off : Int) (b : Temp)
  /-- A volatile read of kind `k` (§6.7.3p7). -/
  | vload (d : Temp) (k : IntKind) (a : Temp)
  /-- A volatile write of kind `k` (§6.7.3p7). -/
  | vstore (k : IntKind) (a b : Temp)
  /-- A call of `f` (§6.5.2.2). -/
  | call (d : Temp) (fty : CType) (f : Flat.Callee) (args : List Temp)
  deriving Inhabited

/-- Graph instructions: those of the graph language, with operations on
words. -/
inductive Instr where
  | jump (k : Nat) (s : Node)
  | op (o : Op) (s : Node)
  /-- Continue at `s1` if the word in `t` is non-zero, else at `s2`. -/
  | cond (t : Temp) (s1 s2 : Node)
  /-- Continue at the node of the first entry whose word equals the word in
  `t`, else at `dflt`. -/
  | jumpTable (t : Temp) (cases : List (Nat × Node)) (dflt : Node)
  | enter (decls : List (Ident × CType)) (s : Node)
  | uninit (x : Ident) (t : CType) (s : Node)
  | ret (t : Option Temp)
  /-- End the program with the status in `t`: the calls in progress are
  abandoned, as if `main` had returned it (§5.1.2.2.3). -/
  | exit (t : Temp)
  | unreachable
  deriving Inhabited

structure Graph where
  code : Array Instr
  entry : Node
  deriving Inhabited

abbrev FunDef := Fun Graph
abbrev Program := Prog Graph

structure Activation where
  fd : FunDef
  params : List AllocId
  pc : Node
  env : Env
  scopes : List Scope
  regs : Regs
  deriving Inhabited

structure Frame where
  d : Temp
  act : Activation
  deriving Inhabited

abbrev Stack := List Frame

inductive State where
  | run (a : Activation) (stk : Stack)
  | call (fty : CType) (fv : Val) (vs : List Val) (stk : Stack)
  | ret (v : Val) (stk : Stack)
  deriving Inhabited

/-! ## Semantics -/

variable (ctx : Ctx Graph)

/-- `XLEN`: the width of a pointer in bits. -/
def xlen : Nat := 8 * ctx.dm.sizeofPointer

def asPtr (v : Val) : Act Pointer :=
  match v with
  | .ptr p => pure p
  | _ => stuck "sel: expected a pointer"

/-- `p + off`, modulo the address space. -/
def offset (p : Pointer) (off : Int) : Pointer :=
  { p with addr := ofInt (xlen ctx) (p.addr + off) }

/-- The value an operation writes to its destination, if any. -/
def Op.eval (env : Env) (r : Regs) : Op → Act (Option Val)
  | .li _ n => pure (some (.int (n % 2 ^ xlen ctx)))
  | .mv _ a => pure (some (r a))
  | .alu o _ a b =>
    if (r a).isWord && (r b).isWord then
      pure (some (aluVal (xlen ctx) o (r a) ((r b).bits (xlen ctx))))
    else stuck "sel: operand is not a word"
  | .alui o _ a imm =>
    if (r a).isWord then pure (some (aluVal (xlen ctx) o (r a) (ofInt (xlen ctx) imm)))
    else stuck "sel: operand is not a word"
  | .ext _ a s w =>
    let n := (r a).bits (xlen ctx)
    let x := if s then ofInt (xlen ctx) (Int.bmod n (2 ^ w)) else n % 2 ^ w
    match r a with
    | .byte _ t =>
      -- the low 8 bits are the byte: it is still the one that was read
      if w = 8 then pure (some (.byte x t))
      else if (r a).isWord then pure (some (.int x)) else stuck "sel: operand is not a word"
    | v => if v.isWord then pure (some (.int x)) else stuck "sel: operand is not a word"
  | .la _ x => do return some (.ptr (← lookupVar ctx env x))
  | .lfun _ f => do return some (ofValue (xlen ctx) (← funcVal ctx f))
  | .toInt _ a byte =>
    match r a with
    | .byte n t =>
      if byte then pure (some (.byte n t))
      else if (r a).isWord then pure (some (.int n)) else stuck "sel: operand is not a word"
    | .ptr p => do return some (.int ((← exposeAddr p) % 2 ^ xlen ctx))
    | .int n => pure (some (.int n))
    | _ => stuck "sel: operand is not a word"
  | .toPtr _ a =>
    match r a with
    | .int n | .byte n (.prov _) => do return some (.ptr ((← get).intToPtr (n % 2 ^ xlen ctx)))
    | .ptr p => pure (some (.ptr p))
    | _ => stuck "sel: operand is not a word"
  | .load _ t a off => do
    let p ← asPtr (r a)
    return some (ofValue (xlen ctx) (← loadObj ctx t (offset ctx p off)))
  | .store t a off b => do
    let p ← asPtr (r a)
    storeVal ctx t (offset ctx p off) (toValue ctx.dm t (r b))
    return none
  | .vload _ k a => do
    return some (ofValue (xlen ctx) (← volatileLoad ctx k (← asPtr (r a))))
  | .vstore k a b => do
    let _ ← volatileStore ctx k (← asPtr (r a)) (toValue ctx.dm (.int k) (r b))
    return none
  | .call .. => stuck "sel: call evaluated as an operation"

/-- The pointer to the function a call calls: the value in a temporary, or
the address of the function it names (§6.5.2.2p1, §6.3.2.1p4). -/
def callee (ctx : Ctx Graph) (r : Regs) : Flat.Callee → Act Val
  | .tmp t => pure (r t)
  | .fn f => do return ofValue (xlen ctx) (← funcVal ctx f)

/-- The callee's pointer leaves the memory as it is. -/
theorem callee_ok {ctx : Ctx Graph} {r : Regs} {f : Flat.Callee} {m m' : Mem} {v : Val}
    (h : callee ctx r f m = .ok (v, m')) : m' = m := by
  cases f with
  | tmp t => cases h; rfl
  | fn g =>
    unfold callee funcVal at h
    cases hg : ctx.funPtrs.lookup g with
    | none => simp only [hg] at h; cases h
    | some p => simp only [hg] at h; cases h; rfl

/-- The callee's pointer depends on the temporary that holds it, and on
where the functions are. -/
theorem callee_map {ctx ctx' : Ctx Graph} (hp : ctx'.funPtrs = ctx.funPtrs)
    (hd : ctx'.dm = ctx.dm) {r r' : Regs} {φ : Temp → Temp} {f : Flat.Callee}
    (h : ∀ t ∈ f.temps, r' (φ t) = r t) : callee ctx' r' (f.map φ) = callee ctx r f := by
  cases f with
  | tmp t => simp only [callee, Flat.Callee.map, h t (List.mem_singleton_self t)]
  | fn g => simp only [callee, Flat.Callee.map, funcVal, hp, xlen, hd]

/-- The destination of an operation. -/
def Op.dest : Op → Option Temp
  | .li d _ | .mv d _ | .alu _ d .. | .alui _ d .. | .ext d .. | .la d _ | .lfun d _
  | .toInt d .. | .toPtr d _ | .load d .. | .vload d .. | .call d .. => some d
  | .store .. | .vstore .. => none

def setDest (r : Regs) : Option Temp → Option Val → Regs
  | some d, some v => r.set d v
  | _, _ => r

/-- The arguments as C values of the parameters' types. -/
def argValues (dm : DataModel) (params : List (Ident × CType)) (vs : List Val) : List Value :=
  vs.mapIdx fun i v => toValue dm ((params[i]?.map (·.2)).getD .void) v

/-- One transition. -/
def step : State → Act State
  | .run a stk =>
    match a.fd.body.code[a.pc]? with
    | none => stuck "sel: no instruction"
    | some i =>
      match i with
      | .jump k s => do
        let r ← Cfg.closeScopes k a.env a.scopes
        pure (.run { a with pc := s, env := r.1, scopes := r.2 } stk)
      | .op (.call d fty f args) s => do
        let fv ← callee ctx a.regs f
        pure (.call fty fv (args.map a.regs) (⟨d, { a with pc := s }⟩ :: stk))
      | .op o s => do
        let v ← o.eval ctx a.env a.regs
        pure (.run { a with pc := s, regs := setDest a.regs o.dest v } stk)
      | .cond t s1 s2 =>
        if (a.regs t).isWord then
          pure (.run { a with pc := if (a.regs t).bits (xlen ctx) != 0 then s1 else s2 } stk)
        else stuck "sel: condition is not a word"
      | .jumpTable t cases dflt =>
        if (a.regs t).isWord then
          pure (.run { a with pc := (cases.lookup ((a.regs t).bits (xlen ctx))).getD dflt } stk)
        else stuck "sel: condition is not a word"
      | .enter decls s => do
        let r ← allocObjects ctx a.env decls
        pure (.run { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes } stk)
      | .uninit x t s => do
        uninitVar ctx a.env x t
        pure (.run { a with pc := s } stk)
      | .ret t => do
        let _ ← Cfg.closeScopes a.scopes.length a.env a.scopes
        let v ← leaveFun ctx a.fd a.params (.ret (t.map fun t => toValue ctx.dm a.fd.ret (a.regs t)))
        pure (.ret (ofValue (xlen ctx) v) stk)
      | .exit t =>
        match a.regs t with
        | .int n => pure (.ret (.int n) [])
        | _ => stuck "sel: the status is not an integer"
      | .unreachable => stuck "sel: unreachable"
  | .call fty fv vs stk => do
    let fd ← lookupFun ctx (← asPtr fv)
    let r ← bindParams ctx fty fd.type fd.params (argValues ctx.dm fd.params vs)
    pure (.run { fd, params := r.2, pc := fd.body.entry, env := r.1, scopes := [],
                 regs := Regs.init } stk)
  | .ret v (f :: stk) =>
    pure (.run { f.act with regs := f.act.regs.set f.d v } stk)
  | .ret _ [] => stuck "sel: return from the program"

/-- The selection machine as a transition system. `main` returns an `int`
(`retCheck`), the value of its word as an `int` (§6.3.1.3). -/
def lts : LTS where
  S := State × Mem
  step := fun (s, m) => step ctx s m
  final := fun (s, _) =>
    match s with
    | .ret (.int n) [] => some (ctx.dm.convert .int n)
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

/-- Run `int main(void)` for at most `steps` transitions: its exit status. -/
def runProgram (t : safecc.Target) (prog : Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match run ctx steps (.call mainType (.ptr mainPtr) [] []) m with
  | .ok (.ret v [], _) => exitStatus (toValue ctx.dm (.int .int) v)
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

end safecc.Compiler.Sel

namespace safecc.Compiler.Sel

open safecc.C safecc.C.Interp
open Flat (Temp)

/-! ## The trace only grows -/

theorem grows_asPtr (v : Val) : Grows (asPtr v) := by unfold asPtr; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_asPtr _)

theorem grows_loadObj {B : Type} (ctx : Ctx B) (t : CType) (p : Pointer) : Grows (loadObj ctx t p) := by
  unfold loadObj; split <;> grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_loadObj _ _ _)

theorem grows_eval (ctx : Ctx Graph) (env : Env) (r : Regs) (o : Op) :
    Grows (o.eval ctx env r) := by
  cases o <;> simp only [Op.eval] <;> grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_eval _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact Cfg.grows_closeScopes _ _ _)

theorem grows_callee (ctx : Ctx Graph) (r : Regs) (f : Flat.Callee) : Grows (callee ctx r f) := by
  cases f <;> unfold callee <;> grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_callee _ _ _)

theorem grows_step (ctx : Ctx Graph) (s : State) : Grows (step ctx s) := by
  match s with
  | .run a stk =>
    simp only [step]
    split
    · grows
    · rename_i i _
      cases i with
      | op o s => cases o <;> simp only <;> grows
      | _ => simp only; grows
  | .call .. => simp only [step]; grows
  | .ret v [] => simp only [step]; grows
  | .ret v (f :: k) => simp only [step]; grows

theorem lts_eventsGrow (ctx : Ctx Graph) : (lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_step ctx s.1).prop h)

end safecc.Compiler.Sel
