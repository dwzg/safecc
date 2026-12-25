-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Stack
import safecc.Compiler.Allocate

/-!
# Pass 8, second part: struct values out of registers

A translation of the stack-pointer language (`safecc.Compiler.Stk`) into
itself after which no register receives a struct or union value (`agg`):
see `docs/planning/04-compiler.md`, pass 8, "Aggregates".

* **Buffers.** Register `r` has a buffer of `Z` bytes at `gp + r * Z`,
  where `Z` is the size of the program's largest struct or union type. A
  register holds a struct value when its buffer holds its bytes. Stack
  slots keep holding struct values.
* **Kinds.** For every node, the analysis gives every location a kind
  (`Kind`): `word` (it holds no struct value), `agg n` (a struct value of
  `n` bytes, or no value) or `any`. A register that some path reads
  before it writes it has a word from the entry on
  (`safecc.Compiler.CallConv.unset`), so the kinds of the locations a
  function still reads are known. The kinds are found by iteration and
  then checked (`check`): each instruction's own conditions hold and its
  successors' kinds are at least what it leads to. Only the check matters
  for correctness.
* **Copies.** Loading a struct into a location, storing one from it, and
  moving one between locations become `copy` instructions (§6.5.16.1p2); a
  move of a word stays a move. A `copy` says what its addresses are
  multiples of: for an object, the alignment of its type, since the C
  semantics makes a misaligned lvalue undefined (§6.3.2.3p7); the buffers
  are multiples of 16 apart, and so are frames, whose slots take multiples
  of 8 bytes (`safecc.Compiler.Frame`).
* **Calls.** A struct argument or result travels in the buffer of its
  register. A call checks that the function has the call's type
  (§6.5.2.2p9), so the caller knows the kinds of the callee's parameters
  and result: it checks its arguments' kinds, the callee its result's.
  Callee-saved registers never hold a struct value, so their saves need no
  copy; after a call, the registers but these, `sp` and `a0` have kind
  `any`.
* **Returns.** A function returns a struct value in the buffer of `a0`
  and anything else in `a0` itself, which then holds a word. A function
  that ends without a value returns none, also where its type is a struct
  type (§6.9.1p12): then the buffer of `a0` holds whatever it held, and a
  caller that does not fail does not use it.
* **Operands.** An operand of arithmetic, an address and a called function
  may be of any kind: the source stops where it is no word
  (`Raw.Op.eval`, `Stk.step`).
-/

namespace safecc.Compiler.Agg

open safecc.C (CType)
open Sel (Op)
open Stk (Instr Graph Place)
open Flat (Temp)
open Cfg (Node)

/-! ## Kinds -/

/-- What a location holds at a node. -/
inductive Kind where
  /-- No struct value. -/
  | word
  /-- A struct value of `n` bytes, or no value. -/
  | agg (n : Nat)
  /-- Anything. -/
  | any
  deriving DecidableEq, Repr, Inhabited

/-- The least kind above both. -/
def Kind.join (a b : Kind) : Kind := if a = b then a else .any

/-- Whether `a` is at most `b`. -/
def Kind.le (a b : Kind) : Bool := b == .any || a == b

/-- The kinds of the locations `0` to `K.length - 1`; the rest have kind
`any`. -/
abbrev KMap := List Kind

def KMap.get (K : KMap) (l : Nat) : Kind := List.getD K l .any

def KMap.set (K : KMap) (l : Nat) (k : Kind) : KMap := List.set K l k

def KMap.join (K K' : KMap) : KMap := List.zipWith Kind.join K K'

def KMap.le (K K' : KMap) : Bool :=
  K.length == K'.length && (List.zipWith Kind.le K K').all id

/-- Whether a location is a callee-saved register, which never holds a
struct value. -/
def calleeSaved (l : Nat) : Bool := Loc.calleeRegs.contains l

/-- The kind of a value of type `t`, for a parameter or a result. -/
def kindOf (sz : CType → Nat) : CType → Kind
  | .composite kd tag => .agg (sz (.composite kd tag))
  | _ => .word

def isComposite : CType → Bool
  | .composite .. => true
  | _ => false

/-! ## The analysis -/

section Analysis

/-! `dk` is the kind of what a caller-saved register holds at a function's
entry and after a call, but for the parameters and the result: `any`, or
`word` in a program that keeps no struct value in a location (`plain`). -/

variable (sz : CType → Nat) (dk : Kind)

/-- The locations an instruction mentions. -/
def Instr.temps : Instr → List Temp
  | .op o _ => Allocate.Op.uses o ++ o.dest.toList
  | .cond t .. | .jumpTable t .. => [t]
  | .ret _ (some t) => [t]
  | _ => []

/-- The number of locations a function's kinds cover. -/
def width (g : Graph) : Nat :=
  g.code.foldl (fun n i => (Instr.temps i).foldl (fun n t => max n (t + 1)) n) 32

/-- The kinds at a function's entry: callee-saved registers and `sp` hold
words, struct parameters are in their registers' buffers, stack slots hold
no value yet. -/
def entryKinds (N : Nat) (params : List CType) : KMap :=
  (List.range N).map fun l =>
    if 32 ≤ l || calleeSaved l || l == Stk.sp then .word
    else if 10 ≤ l ∧ l < 10 + params.length then
      match params[l - 10]? with
      | some t => if isComposite t then kindOf sz t else dk
      | none => dk
    else dk

/-- Whether a register keeps its value across a call: the callee-saved
registers and `sp`. -/
def kept (l : Nat) : Bool := calleeSaved l || l == Stk.sp

/-- The kinds after a call of type `fty`: the registers but `sp` and the
callee-saved ones are the callee's, `a0` holds its result. -/
def afterCall (K : KMap) (fty : CType) : KMap :=
  let ret := match fty with
    | .function r _ _ => kindOf sz r
    | _ => .any
  (List.range K.length).map fun l =>
    if l == Abi.argReg 0 then ret
    else if l < 32 && !kept l then dk
    else K.get l

/-- What a callee or a caller may find in the registers a call does not
keep, those of `ls` aside, is of the kind they expect. -/
def clobOk (K : KMap) (ls : List Nat) : Bool :=
  dk == .any || (List.range 32).all fun l => kept l || ls.contains l || (K.get l).le dk

/-- The arguments of a call of type `fty` are in their registers' buffers
when they are structs, and the other registers hold what a callee
expects. -/
def argsOk (K : KMap) (fty : CType) : Bool :=
  match fty with
  | .function _ ps _ =>
    ps.length ≤ Abi.nArgRegs &&
      (ps.zipIdx.all fun (t, i) => !isComposite t || K.get (Abi.argReg i) == kindOf sz t) &&
      clobOk dk K ((List.range ps.length).filterMap fun i =>
        if (ps[i]?.map isComposite).getD false then some (Abi.argReg i) else none)
  | _ => false

/-- A move of kind `k` from `s` to `d` is possible: nothing but a word goes
to a callee-saved register, and a move from a stack slot to a register
needs to know whether it moves a struct. -/
def moveOk (K : KMap) (d s : Nat) : Bool :=
  let k := K.get s
  (!calleeSaved d || k == .word) && (k != .any || s < 32 || 32 ≤ d)

/-- The kinds after an operation, or `none` if it fails its conditions. -/
def opKinds (K : KMap) : Op → Option KMap
  | .mv d s => if moveOk K d s then some (K.set d (K.get s)) else none
  | .load d t _ _ =>
    if isComposite t then
      if calleeSaved d then none else some (K.set d (kindOf sz t))
    else some (K.set d .word)
  | .store t _ _ b =>
    if isComposite t && K.get b != kindOf sz t then none else some K
  | .call _ fty _ _ => if argsOk sz dk K fty then some (afterCall sz dk K fty) else none
  | o => match o.dest with
    | some d => some (K.set d .word)
    | none => some K

/-- A returned struct value is in the buffer of `a0`; another returned value
is a word. A function that ends without a value may do so whatever its type
(§6.9.1p12). -/
def retOk (ret : CType) (K : KMap) : Option Temp → Bool
  | some t =>
    if isComposite ret then t == Abi.argReg 0 && K.get t == kindOf sz ret else K.get t == .word
  | none => true

/-- The successors of an instruction with the kinds they get, or `none` if
the instruction fails its conditions. `ret` is the function's return
type. -/
def succKinds (ret : CType) (K : KMap) : Instr → Option (List (Node × KMap))
  | .jump _ s | .alloc _ s => some [(s, K)]
  | .op o s => (opKinds sz dk K o).map fun K' => [(s, K')]
  | .cond _ s1 s2 => some [(s1, K), (s2, K)]
  | .jumpTable _ cases dflt => some ((dflt, K) :: cases.map fun c => (c.2, K))
  | .ret _ t =>
    if retOk sz ret K t && clobOk dk K [Abi.argReg 0] then some [] else none
  | .copy .. | .ldf .. | .stf .. => none
  -- the status is a word
  | .exit =>
    if K.get (Abi.argReg 0) == .word && clobOk dk K [Abi.argReg 0] then some [] else none
  | .unreachable => some []

/-- No instruction mentions `gp`, which holds the buffers' address. -/
def noGp (g : Graph) : Bool := g.code.all fun i => !(Instr.temps i).contains Stk.gp

/-- The iteration, with the nodes still to visit: the kinds of the first
are joined into those of its successors, and a successor whose kinds
change is visited again. Any result will do for the translation, since
`check` checks it; this order visits a node about once. -/
def iterate (ret : CType) (g : Graph) :
    Nat → List Node → Array (Option KMap) → Array (Option KMap)
  | 0, _, ks => ks
  | _, [], ks => ks
  | fuel + 1, n :: todo, ks =>
    match ks[n]?.join, g.code[n]? with
    | some K, some i =>
      match succKinds sz dk ret K i with
      | some ss =>
        match ss.foldl (fun (r : Array (Option KMap) × List Node) (p : Node × KMap) =>
          match r, p with
          | (ks, todo), (s, K') =>
            if s < ks.size then
              match ks[s]?.join with
              | some K0 =>
                let K1 := K0.join K'
                if K1 == K0 then (ks, todo) else (ks.set! s (some K1), s :: todo)
              | none => (ks.set! s (some K'), s :: todo)
            else (ks, todo)) (ks, todo) with
        | (ks, todo) => iterate ret g fuel todo ks
      | none => iterate ret g fuel todo ks
    | _, _ => iterate ret g fuel todo ks

/-- The kinds of a function: words only in a program that keeps no struct
value in a location. Otherwise a node is visited again when its kinds have
changed, at most twice per location, which bounds the visits. -/
def kinds (f : Stk.FunDef) : Array (Option KMap) :=
  let N := width f.body
  if dk = .word then Array.replicate f.body.code.size (some (List.replicate N .word)) else
  let init : Array (Option KMap) := (Array.replicate f.body.code.size none).set!
    f.body.entry (some (entryKinds sz dk N (f.params.map (·.2))))
  iterate sz dk f.ret f.body ((2 * N + 2) * (f.body.code.size + 1)) [f.body.entry] init

/-- A kind fits the buffers of `Z` bytes. -/
def Kind.fits (Z : Nat) : Kind → Bool
  | .agg n => n ≤ Z
  | _ => true

/-- The check of a function's kinds: the entry's are at least the entry
kinds; at every reached node the callee-saved registers and `sp` hold
words, every struct fits a buffer of `Z` bytes, and the instruction meets
its conditions and gives its successors at most their kinds. -/
def check (Z : Nat) (f : Stk.FunDef) (ks : Array (Option KMap)) : Bool :=
  let N := width f.body
  noGp f.body &&
  ks.size == f.body.code.size &&
  (match ks[f.body.entry]?.join with
    | some K => (entryKinds sz dk N (f.params.map (·.2))).le K
    | none => false) &&
  (List.range f.body.code.size).all fun n =>
    match ks[n]?.join, f.body.code[n]? with
    | some K, some i =>
      K.length == N && K.all (Kind.fits Z) &&
      (List.range 32).all (fun l => !kept l || K.get l == .word) &&
      match succKinds sz dk f.ret K i with
      | some ss => ss.all fun (s, K') =>
          match ks[s]?.join with
          | some Ks => K'.le Ks && K'.all (Kind.fits Z)
          | none => false
      | none => false
    | none, _ => true
    | some _, none => false

end Analysis

/-! ## The translation -/

section Translation

variable (sz al : CType → Nat) (Z : Nat)

/-- What the buffers and the stack slots are multiples of. -/
def slotAlign : Nat := 8

/-- What both places of a copy are multiples of, where one is an object of a
type with the alignment `k`, and the other a buffer or a slot: `k`, but at
most `slotAlign`. (`TypeEnv.define` takes 1, 2, 4, 8 and 16; for these it
is the smaller one.) -/
def copyAlign (k : Nat) : Nat := if k = 0 then 1 else if k % slotAlign = 0 then slotAlign else k

/-- Where the struct value in location `l` lives: its register's buffer, or
the stack slot. -/
def place (l : Nat) : Place := if l < 32 then .buf (l * Z) else .slot l

/-- Translate an instruction with the kinds at its node. -/
def trInstr (K : KMap) : Instr → Instr
  | .op (.mv d s) nx =>
    match K.get s with
    | .agg n => .copy (place Z d) (place Z s) n slotAlign nx
    | _ => .op (.mv d s) nx
  | .op (.load d t a off) nx =>
    if isComposite t then .copy (place Z d) (.mem a off) (sz t) (copyAlign (al t)) nx
    else .op (.load d t a off) nx
  | .op (.store t a off b) nx =>
    if isComposite t then .copy (.mem a off) (place Z b) (sz t) (copyAlign (al t)) nx
    else .op (.store t a off b) nx
  | i => i

def trBody (g : Graph) (ks : Array (Option KMap)) : Graph :=
  { g with code := (List.range g.code.size).toArray.map fun n =>
      match ks[n]?.join, g.code[n]? with
      | some K, some i => trInstr sz al Z K i
      | _, some i => i
      | _, none => .unreachable }

end Translation

/-- Whether an operation puts no struct value in a location: it neither
loads nor stores one, passes and returns none, and passes at most as many
arguments as there are registers. -/
def plainOp : Op → Bool
  | .load _ t _ _ | .store t _ _ _ => !isComposite t
  | .call _ (.function r ps _) _ _ =>
    !isComposite r && ps.all (!isComposite ·) && ps.length ≤ Abi.nArgRegs
  | .call .. => false
  | _ => true

/-- `plainOp` for an instruction. -/
def plainInstr : Instr → Bool
  | .op o _ => plainOp o
  | .copy .. | .ldf .. | .stf .. => false
  | _ => true

/-- Whether a function keeps no struct value in a location. -/
def plain (f : Stk.FunDef) : Bool :=
  !isComposite f.ret && f.params.all (!isComposite ·.2) && f.body.code.all plainInstr

/-- The kind of the registers a call does not keep (`Agg.kinds`). -/
def dkOf (prog : Stk.Program) : Kind := if prog.funs.all plain then .word else .any

/-- The size of the largest struct or union type of a program, rounded up
to a multiple of 16: the bytes of a buffer. -/
def maxSize (sz : CType → Nat) (cs : List safecc.C.CompositeDef) : Nat :=
  (cs.foldl (fun n d => max n (sz (.composite d.kind d.tag))) 0 + 15) / 16 * 16

/-- The alignment of a type on target `t` in a program with composites
`cs` (§6.2.8); 1 for a type without one. -/
def alignOf (t : safecc.Target) (cs : List safecc.C.CompositeDef) (ty : CType) : Nat :=
  ((safecc.C.sizeAlign t.dataModel (Select.tenvOf t.dataModel cs) ty).map (·.2)).getD 1

/-- Whether the function `f` is no `main` that returns a struct value: such
a `main` would return the integer 0 at its end (§5.1.2.2.3), which is no
value of its type. No run starts with it: `main` is called as an
`int main(void)` (§5.1.2.2.1p1). -/
def mainOk (main : safecc.C.Ident) (f : Stk.FunDef) : Bool :=
  f.name != main || !isComposite f.ret

/-- Translate a program for target `t`, or say which function fails the
check. -/
def trProg (t : safecc.Target) (prog : Stk.Program) : Except String Stk.Program :=
  let sz := Stack.sizeOf t prog.composites
  let Z := maxSize sz prog.composites
  let dk := dkOf prog
  match prog.funs.find? fun f => !(mainOk prog.main f && check sz dk Z f (kinds sz dk f)) with
  | some f => .error s!"agg: the struct values of {f.name} do not fit the check"
  | none => .ok { prog with funs := prog.funs.map fun f =>
      { f with body := trBody sz (alignOf t prog.composites) Z f.body (kinds sz dk f) } }

/-- `trProg` on a list of functions, with the kinds of each found once;
`acc` holds the functions done, the last one first. -/
def trFunsFast (sz al : CType → Nat) (Z : Nat) (dk : Kind) (main : safecc.C.Ident) :
    List Stk.FunDef → List Stk.FunDef → Except String (List Stk.FunDef)
  | [], acc => .ok acc.reverse
  | f :: fs, acc =>
    let ks := kinds sz dk f
    if mainOk main f && check sz dk Z f ks then
      trFunsFast sz al Z dk main fs ({ f with body := trBody sz al Z f.body ks } :: acc)
    else .error s!"agg: the struct values of {f.name} do not fit the check"

theorem trFunsFast_eq (sz al : CType → Nat) (Z : Nat) (dk : Kind) (main : safecc.C.Ident) :
    ∀ fs acc : List Stk.FunDef, trFunsFast sz al Z dk main fs acc =
    match fs.find? fun f => !(mainOk main f && check sz dk Z f (kinds sz dk f)) with
    | some f => .error s!"agg: the struct values of {f.name} do not fit the check"
    | none => .ok (acc.reverse ++
        fs.map fun f => { f with body := trBody sz al Z f.body (kinds sz dk f) })
  | [], acc => by simp [trFunsFast]
  | f :: fs, acc => by
    simp only [trFunsFast, List.find?_cons]
    cases mainOk main f && check sz dk Z f (kinds sz dk f) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bool.not_true, trFunsFast_eq sz al Z dk main fs]
      cases fs.find? fun f => !(mainOk main f && check sz dk Z f (kinds sz dk f)) with
      | some _ => rfl
      | none => simp only [List.reverse_cons, List.append_assoc, List.map_cons]; rfl

/-- `trProg` for the compiled compiler: `trProg` finds the kinds of a
function to check them and again to use them, and lays out the structures
of the program for every size it needs. -/
def trProgFast (t : safecc.Target) (prog : Stk.Program) : Except String Stk.Program :=
  let tenv := Select.tenvOf t.dataModel prog.composites
  let sz : CType → Nat := fun ty => ((safecc.C.sizeAlign t.dataModel tenv ty).map (·.1)).getD 0
  let al : CType → Nat := fun ty => ((safecc.C.sizeAlign t.dataModel tenv ty).map (·.2)).getD 1
  match trFunsFast sz al (maxSize sz prog.composites) (dkOf prog) prog.main prog.funs [] with
  | .ok funs => .ok { prog with funs }
  | .error e => .error e

@[csimp] theorem trProg_eq_fast : @trProg = @trProgFast := by
  funext t prog
  show _ = (match trFunsFast (Stack.sizeOf t prog.composites) (alignOf t prog.composites)
    (maxSize (Stack.sizeOf t prog.composites) prog.composites) (dkOf prog) prog.main prog.funs [] with
    | .ok funs => .ok { prog with funs }
    | .error e => .error e : Except String Stk.Program)
  unfold trProg
  dsimp only
  rw [trFunsFast_eq]
  generalize (prog.funs.find? fun f => !(mainOk prog.main f &&
    check (Stack.sizeOf t prog.composites) (dkOf prog)
      (maxSize (Stack.sizeOf t prog.composites) prog.composites) f
      (kinds (Stack.sizeOf t prog.composites) (dkOf prog) f))) = r
  cases r <;> rfl

end safecc.Compiler.Agg
