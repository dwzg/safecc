-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Stk
import safecc.Compiler.Allocate

/-!
# Pass 9b: addresses in loads and stores

From the stack-pointer language to itself, after the frames. Pass 8 makes the
address of a variable `sp` plus an offset, in an operation of its own, and a
load or store follows that uses it. This pass

* puts the base and the offset of such a sum into the loads, stores, copies
  and sums that use it, where the offset fits the 12 bits of a RISC-V
  immediate;
* removes a sum, or a copy of a register, whose result is not needed: `d := d`
  takes its place, for which pass 10 emits nothing.

The graph keeps its shape. As in pass 4b, what is known at a node (`Facts`)
and the registers needed there are computed by analyses that are not trusted
and are checked (`check`).

## Registers

The registers belong to the whole program here, not to an activation. So
whether the value in a register is needed depends on the functions called and
on the caller. Only the registers that a call need not keep are taken to be
not needed at some node (`tracked`), and at a call and at a return only the
temporaries `t0` to `t3`: no function of the program may need one of them at its
entry or after a call, which `check` asks of all functions. A program that
fails the check stays as it is.
-/

namespace safecc.Compiler.Fold

open Sel (Op)
open Stk (Instr Graph Place)
open Allocate (TSet)

/-! ## Registers -/

/-- The temporaries `t0` to `t3` (RISC-V ELF psABI, "Integer Register
Convention"), as a set. No register of the calling convention's arguments. -/
def temps : TSet := TSet.ofList [5, 6, 7, 28]

/-- The argument registers `a0` to `a7`. -/
def args : TSet := TSet.ofList [10, 11, 12, 13, 14, 15, 16, 17]

/-- The registers for which the pass finds out where they are needed. The
others, and the slots, are taken to be needed everywhere. -/
def tracked (l : Nat) : Bool := (temps ||| args).mem l

/-! ## Facts -/

/-- What is known at a node: `(d, b, c)` says that `d` holds the word in `b`
plus `c`. -/
abbrev Facts := List (Nat × Nat × Int)

/-- Whether an offset fits an immediate of 12 bits (RISC-V Unprivileged ISA,
"Integer Register-Immediate Instructions"). -/
def small (c : Int) : Bool := -2048 ≤ c && c < 2048

/-- The facts left when `d` is written. -/
def kill (d : Nat) (F : Facts) : Facts := F.filter fun p => p.1 != d && p.2.1 != d

/-- The base and the offset in place of `a` and `c`. -/
def addr (F : Facts) (a : Nat) (c : Int) : Nat × Int :=
  match F.lookup a with
  | some (b, c') => if small (c' + c) then (b, c' + c) else (a, c)
  | none => (a, c)

/-- An operation with what is known of its operands. -/
def foldOp (F : Facts) : Op → Op
  | .alui .add d a c => let r := addr F a c; .alui .add d r.1 r.2
  | .mv d a =>
    match F.lookup a with
    | some (b, c) => .alui .add d b c
    | none => .mv d a
  | .load d t a c => let r := addr F a c; .load d t r.1 r.2
  | .store t a c b => let r := addr F a c; .store t r.1 r.2 b
  | o => o

def foldPlace (F : Facts) : Place → Place
  | .mem a c => let r := addr F a c; .mem r.1 r.2
  | p => p

def foldI (F : Facts) : Instr → Instr
  | .op o s => .op (foldOp F o) s
  | .copy d s n al k => .copy (foldPlace F d) (foldPlace F s) n al k
  | i => i

/-- What is known after an instruction, from what is known before it. -/
def after (F : Facts) : Instr → Facts
  | .op (.call ..) _ => []
  | .op (.alui .add d a c) _ => if a ≠ d ∧ small c then (d, a, c) :: kill d F else kill d F
  | .op o _ => match o.dest with | some d => kill d F | none => F
  | .ldf d _ _ => kill d F
  | .jump .. | .alloc .. => kill Stk.sp F
  | .cond .. | .jumpTable .. | .stf .. | .copy .. => F
  | .ret .. | .exit | .unreachable => []

/-- The successors of an instruction. -/
def succs : Instr → List Nat
  | .jump _ s | .op _ s | .alloc _ s | .copy _ _ _ _ s | .ldf _ _ s | .stf _ _ s => [s]
  | .cond _ s1 s2 => [s1, s2]
  | .jumpTable _ cases dflt => cases.map (·.2) ++ [dflt]
  | .ret .. | .exit | .unreachable => []

/-- The facts at each node: from its predecessor, if it has one only and is
not the entry, starting from the others; each node is followed once. -/
def factsFrom (code : Array Instr) (single : Array Bool) :
    Nat → List Nat → Array Facts → Array Facts
  | 0, _, Fs => Fs
  | _, [], Fs => Fs
  | fuel + 1, n :: work, Fs =>
    match code[n]? with
    | none => factsFrom code single fuel work Fs
    | some i =>
      let F := Fs.getD n []
      let out := after F (foldI F i)
      let next := (succs i).filter fun s => single.getD s false
      factsFrom code single fuel (next ++ work) (next.foldl (fun Fs s => Fs.setIfInBounds s out) Fs)

/-- The facts at every node of a graph. -/
def facts (g : Graph) : Array Facts :=
  let n := g.code.size
  let count := g.code.foldl (init := (Array.replicate n 0).modify g.entry (· + 2)) fun c i =>
    (succs i).foldl (fun c s => c.modify s (· + 1)) c
  let single := count.map (· == 1)
  factsFrom g.code single (n + 1) ((List.range n).filter fun s => !single.getD s false)
    (Array.replicate n [])

/-! ## Registers that are needed -/

/-- The registers and slots a place names. -/
def placeUses : Place → List Nat
  | .mem a _ => [a]
  | .slot l => [l]
  | _ => []

/-- The registers and slots an instruction reads, but for `sp`, `gp` and
`tp`, which are not tracked. -/
def uses : Instr → List Nat
  | .op o _ => Allocate.Op.uses o
  | .cond t .. | .jumpTable t .. => [t]
  | .ret _ (some t) => [t]
  | .copy d s .. => placeUses d ++ placeUses s
  | .stf _ a _ => [a]
  | _ => []

/-- The register or slot an instruction writes, but for `sp` and what a call
writes. -/
def dest : Instr → Option Nat
  | .op (.call ..) _ => none
  | .op o _ => o.dest
  | .ldf d _ _ => some d
  | _ => none

/-- The registers needed after an instruction: those at its successors. -/
def liveOut (N : Array TSet) (i : Instr) : TSet :=
  (succs i).foldl (fun acc s => acc ||| N.getD s 0) 0

/-- Whether an operation can be left out if `out` is needed after it. -/
def dead (out : TSet) : Instr → Bool
  | .op (.alui .add d _ _) _ | .op (.mv d _) _ => tracked d && !out.mem d
  | _ => false

/-- The tracked registers needed before an instruction. -/
def need (N : Array TSet) (i : Instr) : TSet :=
  let out := liveOut N i
  if dead out i then out
  else
    TSet.ofList (uses i) |||
      match i with
      | .op (.call ..) _ | .ret .. | .exit => args
      | _ => TSet.eraseOpt out (dest i)

/-- As `Allocate.solve`, for `need`. -/
def solve (code : Array Instr) (ps : Array (List Nat)) :
    Nat → List Nat → Array Bool → Array TSet → Array TSet
  | 0, _, _, N => N
  | _, [], _, N => N
  | fuel + 1, n :: work, queued, N =>
    let old := N.getD n 0
    let new := old ||| ((need N code[n]!) &&& (temps ||| args))
    let queued := queued.setIfInBounds n false
    if new == old then solve code ps fuel work queued N
    else
      let (work, queued) := (ps.getD n []).foldl
        (fun (acc : List Nat × Array Bool) p =>
          if acc.2.getD p true then acc else (p :: acc.1, acc.2.setIfInBounds p true))
        (work, queued)
      solve code ps fuel work queued (N.setIfInBounds n new)

/-- The tracked registers needed at each node. A node is taken up again only
when the set of a successor grew, by at least one of 12 registers. -/
def needed (code : Array Instr) : Array TSet :=
  let n := code.size
  let edges := code.foldl (fun e i => e + (succs i).length) 0
  let ps := (List.range n).foldl
    (fun ps n => (succs code[n]!).foldl (fun ps s => ps.modify s (n :: ·)) ps) (Array.replicate n [])
  solve code ps (n + 12 * edges + 1) (List.range n) (Array.replicate n true) (Array.replicate n 0)

/-! ## The translation and its check -/

/-- An instruction, or `d := d` if its result is not needed. -/
def drop (N : Array TSet) (i : Instr) : Instr :=
  if dead (liveOut N i) i then
    match i with
    | .op o s => match o.dest with | some d => .op (.mv d d) s | none => i
    | i => i
  else i

/-- A function body, given the results of the analyses. -/
def trWith (g : Graph) (Fs : Array Facts) (N : Array TSet) : Graph :=
  { g with code := g.code.mapIdx fun n i => drop N (foldI (Fs.getD n []) i) }

/-- What the analyses find for a body: the facts, and the registers needed in
the code that uses them. -/
def analyse (g : Graph) : Array Facts × Array TSet :=
  let Fs := facts g
  (Fs, needed (g.code.mapIdx fun n i => foldI (Fs.getD n []) i))

/-- Whether a set has none of the temporaries. -/
def noTemps (s : TSet) : Bool := s &&& temps == 0

/-- Whether an instruction has no struct value in a slot (pass 9 leaves
none). -/
def noSlot : Instr → Bool
  | .copy (.slot _) .. | .copy _ (.slot _) .. => false
  | _ => true

/-- The check of a body: nothing is known at the entry, what is known at a
node is known after each predecessor; what an instruction needs is needed at its
node; and no temporary is needed at the entry or after a call. -/
def bodyOk (g : Graph) (Fs : Array Facts) (N : Array TSet) : Bool :=
  (Fs.getD g.entry []).isEmpty && noTemps (N.getD g.entry 0) &&
    (List.range g.code.size).all fun n =>
      match g.code[n]? with
      | none => true
      | some i =>
        let F := Fs.getD n []
        let i' := foldI F i
        noSlot i &&
          ((succs i).all fun s => let G := Fs.getD s []; G.isEmpty || G == after F i') &&
          TSet.subset (need N i' &&& (temps ||| args)) (N.getD n 0) &&
          match i with
          | .op (.call ..) s => noTemps (N.getD s 0)
          | _ => true

/-- Whether a body passes the check. -/
def okBody (g : Graph) : Bool := let r := analyse g; bodyOk g r.1 r.2

/-- Translate a body. -/
def trBody (g : Graph) : Graph := let r := analyse g; trWith g r.1 r.2

/-- Translate a program, if all its functions pass the check. -/
def trProg (prog : Stk.Program) : Stk.Program :=
  if prog.funs.all fun f => okBody f.body then Kit.mapProg trBody prog else prog

/-- `trProg` for the compiled compiler: each body is analysed once. -/
def trProgFast (prog : Stk.Program) : Stk.Program :=
  let rs := prog.funs.map fun f => (f, analyse f.body)
  if rs.all fun r => bodyOk r.1.body r.2.1 r.2.2 then
    { prog with funs := rs.map fun r => { r.1 with body := trWith r.1.body r.2.1 r.2.2 } }
  else prog

@[csimp] theorem trProg_eq_fast : @trProg = @trProgFast := by
  funext prog
  simp only [trProg, trProgFast, List.all_map, List.map_map]
  rfl

end safecc.Compiler.Fold
