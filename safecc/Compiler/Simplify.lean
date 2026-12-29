-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Allocate

/-!
# Pass 4b: simplification

From the selection language to itself, between passes 4 and 5. Pass 4
translates one flat instruction at a time, so its code copies every
variable to a temporary before it is used, puts every constant in a
temporary and computes every address on its own. This pass

* uses the source of a copy in place of the copy, a constant in place of
  the temporary that holds it, and the base and the offset of an address in
  place of the sum;
* computes operations on constants, and turns a multiplication by a power
  of two into a shift;
* removes operations whose result is not used and that have no other effect.

The graph keeps its shape: each node keeps its successors, and a removed
operation is `jump 0`. So the target takes one step for each step of the
source.

## Facts

What is known at a node (`Facts`) are equations between a temporary and a
constant, or another temporary and an offset, and that a value is extended
from some width. At a node with several predecessors stay the facts that
follow from those after each of them (`implied`), which a worklist finds
(`facts`). They are not trusted: `factsOk` checks that each node's facts
follow from those of every predecessor. The temporaries whose values are
needed (`needed`) are computed as in pass 5 and checked too (`needOk`); an
operation without effects needs its operands only if its result is needed.
Where a check fails, the pass goes on without facts, or removes nothing.
-/

namespace safecc.Compiler.Simplify

open Flat (Temp)
open Sel (Op Instr Graph AluOp)
open Allocate (TSet)
open safecc.C (DataModel)

variable (X : Nat) (dm : DataModel)

/-! ## Facts -/

/-- What a temporary is known to hold. -/
inductive Rhs where
  /-- The integer word `n`. -/
  | cst (n : Nat)
  /-- The same value as `b`. -/
  | same (b : Temp)
  /-- The word in `b` plus `c`, as `alui .add` computes it. -/
  | off (b : Temp) (c : Int)
  /-- A value that extending its low `w` bits leaves as it is. -/
  | ext (signed : Bool) (w : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a fact is about the value of `d` now. -/
def Rhs.uses (d : Temp) : Rhs → Bool
  | .cst _ | .ext .. => false
  | .same b | .off b _ => b == d

/-- Equations between temporaries and what they hold, the newest first. -/
abbrev Facts := List (Temp × Rhs)

/-- The most facts kept at a node. -/
def maxFacts : Nat := 24

/-- The temporary to read in place of `a`. -/
def src (F : Facts) (a : Temp) : Temp :=
  match F.lookup a with
  | some (.same b) => b
  | _ => a

/-- The constant that `a` is known to hold. -/
def cstOf (F : Facts) (a : Temp) : Option Nat :=
  match F.lookup a with
  | some (.cst n) => some n
  | _ => none

/-- The width to which the value in `a` is known to be extended. -/
def extOf (F : Facts) (a : Temp) : Option (Bool × Nat) :=
  match F.lookup (src F a) with
  | some (.ext s w) => some (s, w)
  | _ => none

/-- What is left of a fact when `d` is written: nothing, if it is about the
value of `d` before; but a copy of `d` stays extended as `d` was. -/
def keep (d : Temp) (F : Facts) (p : Temp × Rhs) : Option (Temp × Rhs) :=
  if p.1 = d then none
  else if p.2.uses d then
    match p.2 with
    | .same _ => (extOf F p.1).map fun e => (p.1, .ext e.1 e.2)
    | _ => none
  else some p

/-- The facts left when `d` is written. -/
def kill (d : Temp) (F : Facts) : Facts := F.filterMap (keep d F)

/-- The base and the offset for an address in `a` with the offset `c`. -/
def addr (F : Facts) (a : Temp) (c : Int) : Temp × Int :=
  match F.lookup (src F a) with
  | some (.off b c') => (b, c' + c)
  | _ => (src F a, c)

/-! ## Operations -/

/-- `d := n`, if `n` is a word. -/
def liOr (d : Temp) (n : Nat) (o : Op) : Op := if n < 2 ^ X then .li d n else o

/-- The exponent `k` below `X` with `n = 2 ^ k`. -/
def log2? (n : Nat) : Option Nat := if n = 2 ^ n.log2 && n.log2 < X then some n.log2 else none

/-- The operation `o` on `a` and the constant `n`. -/
def aluC (F : Facts) (o : AluOp) (d a : Temp) (n : Int) : Op :=
  match cstOf F a with
  | some m => liOr X d (o.eval X (m % 2 ^ X) (Sel.ofInt X n)) (.alui o d a n)
  | none =>
    match o with
    | .add => let r := addr F a n; .alui .add d r.1 r.2
    | .mul =>
      match log2? X (Sel.ofInt X n) with
      | some k => .alui .sll d (src F a) k
      | none => .alui .mul d (src F a) n
    | o => .alui o d (src F a) n

/-- Whether the operands of an operation can change places: the ones whose
result is an integer for every pair of words. -/
def comm : AluOp → Bool
  | .mul | .and | .or | .xor => true
  | _ => false

/-- An operation with what is known about its operands. -/
def simp (F : Facts) : Op → Op
  | .li d n => .li d n
  | .mv d a =>
    match F.lookup a with
    | some (.cst n) => liOr X d n (.mv d a)
    | some (.same b) => .mv d b
    | _ => .mv d a
  | .alu o d a b =>
    match cstOf F b with
    | some n => aluC X F o d a n
    | none =>
      match cstOf F a with
      | some n => if comm o then aluC X F o d b n else .alu o d a (src F b)
      | none => .alu o d (src F a) (src F b)
  | .alui o d a imm => aluC X F o d a imm
  | .ext d a s w =>
    match cstOf F a with
    | some n =>
      let m := n % 2 ^ X
      liOr X d (if s then Sel.ofInt X (Int.bmod m (2 ^ w)) else m % 2 ^ w) (.ext d a s w)
    | none => if extOf F a = some (s, w) then .mv d (src F a) else .ext d (src F a) s w
  | .la d x => .la d x
  | .lfun d f => .lfun d f
  | .toInt d a b =>
    match cstOf F a with
    | some n => liOr X d n (.toInt d a b)
    | none =>
      -- a value extended from 8 bits may carry a byte (`Sel.Val.byte`)
      match extOf F a with
      | some (_, w) => if w = 8 then .toInt d (src F a) b else .mv d (src F a)
      | none => .toInt d (src F a) b
  | .toPtr d a => .toPtr d (src F a)
  | .load d t a c => let r := addr F a c; .load d t r.1 r.2
  | .store t a c b => let r := addr F a c; .store t r.1 r.2 (src F b)
  | .vload d t a => .vload d t (src F a)
  | .vstore t a b => .vstore t (src F a) (src F b)
  | .call d fty f args => .call d fty (f.map (src F)) (args.map (src F))

/-- What an operation other than a copy says about its destination. -/
def newFact : Op → Option (Temp × Rhs)
  | .li d n => if n < 2 ^ X then some (d, .cst n) else none
  | .alui .add d a c => if a = d then none else some (d, .off a c)
  | .ext d _ s w => if w ≤ X then some (d, .ext s w) else none
  | .load d (.int k) _ _ =>
    if k = .bool ∨ X < dm.width k then none else some (d, .ext (dm.isSigned k) (dm.width k))
  | _ => none

/-- An instruction with what is known at its node. -/
def simpI (F : Facts) : Instr → Instr
  | .op o s => .op (simp X F o) s
  | .cond t s1 s2 => .cond (src F t) s1 s2
  | .jumpTable t cases dflt => .jumpTable (src F t) cases dflt
  | .ret t => .ret (t.map (src F))
  | .exit t => .exit (src F t)
  | i => i

/-- What is known after the copy `d := a`, `a ≠ d`. Of the two, later uses
should read the variable, so that the other temporary is not needed; the
temporaries of variables are above those of expressions (`Registerise`). -/
def afterMove (F : Facts) (d a : Temp) : Facts :=
  if a < d then
    let own := match extOf F a, F.lookup a with
      | some e, _ => [(d, Rhs.ext e.1 e.2)]
      | none, some (.off b c) => if b = d then [] else [(d, .off b c)]
      | _, _ => []
    (a, .same d) :: own ++ (kill d F).filter (·.1 != a)
  else (d, .same a) :: kill d F

/-- What is known after an instruction, from what is known before it. The
instruction is one of the result, so that a chain of copies gives facts about
its first temporary. -/
def after (F : Facts) (i : Instr) : Facts :=
  match i with
  | .op (.mv d a) _ => if a = d then F else (afterMove F d a).take maxFacts
  | .op o _ =>
    match o.dest with
    | none => F
    | some d =>
      match newFact X dm o with
      | some p => (p :: kill d F).take maxFacts
      | none => kill d F
  | _ => F

/-! ## Where paths join -/

/-- Whether extending the word `n` as `e` says leaves it as it is. -/
def fitsExt (n : Nat) (e : Bool × Nat) : Bool :=
  (if e.1 then Sel.ofInt X (Int.bmod n (2 ^ e.2)) else n % 2 ^ e.2) == n

/-- Whether a fact follows from others. -/
def implied (F : Facts) (p : Temp × Rhs) : Bool :=
  F.contains p ||
    match p.2 with
    | .ext s w =>
      extOf F p.1 == some (s, w) ||
        (match cstOf F p.1 with | some n => fitsExt X n (s, w) | none => false)
    | .same b => src F p.1 == src F b
    | _ => false

/-- What may be left of a fact where it does not hold on every path: that
the value is extended. A variable that is 0 before a loop and counts up in it
is no constant, but always fits its type. -/
def weaker (F : Facts) (p : Temp × Rhs) : Facts :=
  match p.2 with
  | .same _ => match extOf F p.1 with | some e => [(p.1, .ext e.1 e.2)] | none => []
  | .cst _ => [32, 16, 8].flatMap fun w => [(p.1, .ext true w), (p.1, .ext false w)]
  | _ => []

/-- Facts that follow from both `F` and `G`: for each fact of one of them it,
or what is left of it. -/
def meet (F G : Facts) : Facts :=
  let ok := fun p => implied X F p && implied X G p
  let part := fun H => H.flatMap fun p => if ok p then [p] else (weaker H p).filter ok
  let own := part F
  (own ++ (part G).filter fun p => !own.any (·.1 == p.1)).take maxFacts

/-- The facts at each node, `none` for one not reached yet: a node is taken
up again when its facts changed. A node with one predecessor (`single`) has
the facts after that; the facts of others only get fewer. At most `fuel`
nodes are taken. -/
def factsFrom (code : Array Instr) (single : Array Bool) : Nat → List Nat → Array (Option Facts) → Array (Option Facts)
  | 0, _, Fs => Fs
  | _, [], Fs => Fs
  | fuel + 1, n :: work, Fs =>
    match code[n]?, Fs[n]?.join with
    | some i, some F =>
      let out := after X dm F (simpI X F i)
      let r := (Allocate.Instr.succs i).foldl (init := (work, Fs)) fun acc s =>
        match acc.2[s]? with
        | none => acc
        | some none => (s :: acc.1, acc.2.setIfInBounds s (some out))
        | some (some G) =>
          if G == out then acc
          else if single.getD s false then (s :: acc.1, acc.2.setIfInBounds s (some out))
          else if G.all (implied X out) then acc
          else (s :: acc.1, acc.2.setIfInBounds s (some (meet X G out)))
      factsFrom code single fuel r.1 r.2
    | _, _ => factsFrom code single fuel work Fs

/-- The facts at every node of a graph, searched from the entry and then
from each node that this does not reach: its successors are checked too. The
result is checked (`factsOk`), so the bound on the nodes taken need not
suffice. -/
def facts (g : Graph) : Array Facts :=
  let n := g.code.size
  let count := g.code.foldl (init := (Array.replicate n 0).modify g.entry (· + 2)) fun c i =>
    (Allocate.Instr.succs i).foldl (fun c s => c.modify s (· + 1)) c
  let single := count.map (· == 1)
  let start := fun (Fs : Array (Option Facts)) s =>
    if Fs[s]?.join.isSome then Fs
    else factsFrom X dm g.code single (64 * n + 64) [s] (Fs.setIfInBounds s (some []))
  ((List.range n).foldl start (start (Array.replicate n none) g.entry)).map (·.getD [])

/-! ## Results that are not used -/

/-- Whether an operation does nothing but write its destination, when it
succeeds. -/
def pure : Op → Bool
  | .li .. | .mv .. | .alu .. | .alui .. | .ext .. | .la .. | .lfun .. | .toPtr .. | .load .. => true
  | .toInt .. | .store .. | .vload .. | .vstore .. | .call .. => false

/-- Whether an instruction can be left out, if `out` is needed after it. -/
def dead (out : TSet) : Instr → Bool
  | .op (.mv d a) _ => a == d || !out.mem d
  | .op o _ => pure o && (match o.dest with | some d => !out.mem d | none => false)
  | _ => false

/-- The temporaries needed before an instruction. -/
def need (N : Array TSet) (i : Instr) : TSet :=
  let out := Allocate.liveOut N i
  if dead out i then out else TSet.ofList (Allocate.Instr.uses i) ||| TSet.eraseOpt out (Allocate.Instr.dest i)

/-- As `Allocate.solve`, for `need`. -/
def solve (code : Array Instr) (ps : Array (List Nat)) :
    Nat → List Nat → Array Bool → Array TSet → Array TSet
  | 0, _, _, N => N
  | _, [], _, N => N
  | fuel + 1, n :: work, queued, N =>
    let old := N.getD n 0
    let new := old ||| need N code[n]!
    let queued := queued.setIfInBounds n false
    if new == old then solve code ps fuel work queued N
    else
      let (work, queued) := (ps.getD n []).foldl
        (fun (acc : List Nat × Array Bool) p =>
          if acc.2.getD p true then acc else (p :: acc.1, acc.2.setIfInBounds p true))
        (work, queued)
      solve code ps fuel work queued (N.setIfInBounds n new)

/-- The temporaries needed at each node. -/
def needed (g : Graph) : Array TSet :=
  let n := g.code.size
  let edges := g.code.foldl (fun e i => e + (Allocate.Instr.succs i).length) 0
  solve g.code (Allocate.preds g.code) (n + edges * Allocate.tempBound g + 1) (List.range n)
    (Array.replicate n true) (Array.replicate n 0)

/-! ## The translation and its checks -/

/-- An instruction, or nothing if its result is not used or it changes
nothing. -/
def drop (N : Array TSet) (i : Instr) : Instr :=
  if dead (Allocate.liveOut N i) i then
    match i with
    | .op _ s => .jump 0 s
    | i => i
  else i

/-- The code with what is known at each node. -/
def simpCode (code : Array Instr) (Fs : Array Facts) : Array Instr :=
  code.mapIdx fun n i => simpI X (Fs.getD n []) i

/-- The facts at each node follow from those at its predecessors. -/
def factsOk (g : Graph) (Fs : Array Facts) : Bool :=
  (Fs.getD g.entry []).isEmpty &&
    (List.range g.code.size).all fun n =>
      match g.code[n]? with
      | none => true
      | some i =>
        let F := Fs.getD n []
        (Allocate.Instr.succs i).all fun s =>
          let G := Fs.getD s []
          G.isEmpty ||
            let out := after X dm F (simpI X F i)
            G == out || G.all (implied X out)

/-- The needed temporaries solve their inequalities. -/
def needOk (code : Array Instr) (N : Array TSet) : Bool :=
  (List.range code.size).all fun n =>
    match code[n]? with
    | none => true
    | some i => TSet.subset (need N i) (N.getD n 0)

/-- The facts of a graph, or none if they fail the check. -/
def checkedFacts (g : Graph) : Array Facts :=
  let Fs := facts X dm g
  if factsOk X dm g Fs then Fs else #[]

/-- Leave out the operations whose results are not used, if the needed
temporaries pass the check. -/
def dropDead (g : Graph) : Graph :=
  let N := needed g
  if needOk g.code N then { g with code := g.code.map (drop N) } else g

/-- Simplify a function body. -/
def trBody (g : Graph) : Graph :=
  dropDead { g with code := simpCode X g.code (checkedFacts X dm g) }

/-- Simplify a program for a data model and registers of `X` bits. -/
def trProg (prog : Sel.Program) : Sel.Program := Kit.mapProg (trBody X dm) prog

end safecc.Compiler.Simplify
