-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Loc
import safecc.Compiler.Kit

/-!
# Pass 5: register allocation, checked

Give every temporary of a function a location (`safecc.Compiler.Loc`): a
register or a stack slot; see `docs/planning/04-compiler.md`, pass 5. The
translation renames the temporaries of each instruction and changes nothing
else.

The allocation is computed by a heuristic that is not proved: greedy
colouring of the interference graph (Chaitin, "Register allocation and
spilling via graph colouring", SIGPLAN 1982), with moves coalesced where
possible and temporaries that cannot get a register put in stack slots.
Its result is then *checked* (translation validation, as in Rideau and
Leroy, "Validating register allocation and spilling", CC 2010, here for the
simpler case of one location per temporary):

* `liveOk`: the liveness sets are a solution of the liveness inequalities
  (whatever computed them);
* `nodeOk`: where an instruction writes a temporary, no other temporary
  live after it shares its location, except the source of a move, which
  holds the same value; across a call, no temporary live after it is in a
  caller-saved register;
* every temporary gets a location the allocator may use.

A function whose allocation fails the check is not compiled. The proof of
pass 5 relies only on the check.

Sets of temporaries are bit masks: bit `t` of a natural number is set when
temporary `t` is in the set.
-/

namespace safecc.Compiler.Allocate

open Flat (Temp)
open Sel (Op Instr Graph)
open Loc (Loc)

/-! ## Sets of temporaries -/

/-- A set of temporaries, as a bit mask. -/
abbrev TSet := Nat

namespace TSet

def single (t : Temp) : TSet := 1 <<< t

def mem (s : TSet) (t : Temp) : Bool := s.testBit t

def ofList (l : List Temp) : TSet := l.foldl (fun s t => s ||| single t) 0

/-- `s` without `t`. -/
def erase (s : TSet) (t : Temp) : TSet := s ^^^ (s &&& single t)

def eraseOpt (s : TSet) : Option Temp → TSet
  | some t => erase s t
  | none => s

def subset (a b : TSet) : Bool := a ||| b == b

/-- The elements of `s` plus `base`, in increasing order, if `s` has at
most `64 * fuel` bits: those of the lowest 64 bits, then those of the
rest. (Testing every bit of a large number takes time quadratic in its
size.) -/
def elemsFrom (base : Nat) : Nat → TSet → List Temp
  | 0, _ => []
  | fuel + 1, s =>
    if s = 0 then []
    else
      let w := s % 2 ^ 64
      ((List.range 64).filter w.testBit).map (base + ·) ++ elemsFrom (base + 64) fuel (s >>> 64)

/-- The elements, in increasing order. -/
def elems (s : TSet) : List Temp := elemsFrom 0 (s.log2 / 64 + 1) s

end TSet

/-! ## What instructions read and write -/

/-- The temporaries an operation reads. -/
def Op.uses : Op → List Temp
  | .li .. | .la .. | .lfun .. => []
  | .mv _ a | .alui _ _ a _ | .ext _ a .. | .toInt _ a _ | .toPtr _ a | .load _ _ a _
  | .vload _ _ a => [a]
  | .alu _ _ a b | .store _ a _ b | .vstore _ a b => [a, b]
  | .call _ _ f args => f.temps ++ args

/-- Whether an operation is a move from `u`. -/
def Op.isMoveFrom (u : Temp) : Op → Bool
  | .mv _ a => a == u
  | _ => false

/-- The temporaries an instruction reads. -/
def Instr.uses : Instr → List Temp
  | .op o _ => Op.uses o
  | .cond t .. | .jumpTable t .. => [t]
  | .ret (some t) => [t]
  | .exit t => [t]
  | _ => []

/-- The temporary an instruction writes. -/
def Instr.dest : Instr → Option Temp
  | .op o _ => o.dest
  | _ => none

/-- The successors of an instruction. -/
def Instr.succs : Instr → List Nat
  | .jump _ s | .op _ s | .enter _ s | .uninit _ _ s => [s]
  | .cond _ s1 s2 => [s1, s2]
  | .jumpTable _ cases dflt => cases.map (·.2) ++ [dflt]
  | .ret _ | .exit _ | .unreachable => []

/-- Every temporary an instruction mentions. -/
def Instr.temps (i : Instr) : List Temp := (Instr.uses i) ++ (Instr.dest i).toList

/-! ## Liveness -/

/-- The temporaries live after an instruction: those live at its
successors. -/
def liveOut (live : Array TSet) (i : Instr) : TSet :=
  (Instr.succs i).foldl (fun acc s => acc ||| live.getD s 0) 0

/-- The temporaries an instruction needs live before it: those it reads,
and those live after it that it does not write. -/
def transfer (live : Array TSet) (i : Instr) : TSet :=
  TSet.ofList (Instr.uses i) ||| TSet.eraseOpt (liveOut live i) (Instr.dest i)

/-- The nodes that each node is a successor of. -/
def preds (code : Array Instr) : Array (List Nat) :=
  (List.range code.size).foldl
    (fun ps n => (Instr.succs code[n]!).foldl (fun ps s => ps.modify s (n :: ·)) ps)
    (Array.replicate code.size [])

/-- Solve the liveness equations with a worklist: take a node, add what
its instruction needs live before it, and if that grew the set, take up
again the nodes that it is a successor of (`ps`). `queued` tells the nodes
in the worklist. At most `fuel` nodes are taken. -/
def solve (code : Array Instr) (ps : Array (List Nat)) :
    Nat → List Nat → Array Bool → Array TSet → Array TSet
  | 0, _, _, live => live
  | _, [], _, live => live
  | fuel + 1, n :: work, queued, live =>
    let old := live.getD n 0
    let new := old ||| transfer live code[n]!
    let queued := queued.setIfInBounds n false
    if new == old then solve code ps fuel work queued live
    else
      let (work, queued) := (ps.getD n []).foldl
        (fun (acc : List Nat × Array Bool) p =>
          if acc.2.getD p true then acc else (p :: acc.1, acc.2.setIfInBounds p true))
        (work, queued)
      solve code ps fuel work queued (live.setIfInBounds n new)

/-- The largest temporary of a graph, plus one. -/
def tempBound (g : Graph) : Nat :=
  g.code.foldl (fun m i => (Instr.temps i).foldl (fun m t => max m (t + 1)) m) 0

/-- Liveness at the start of each node. A node is taken up again only
when a set of a successor grew, by at least one temporary, so the bound
on the nodes taken is never reached; the result is checked anyway
(`liveOk`). -/
def liveness (g : Graph) : Array TSet :=
  let n := g.code.size
  let edges := g.code.foldl (fun e i => e + (Instr.succs i).length) 0
  solve g.code (preds g.code) (n + edges * tempBound g + 1) (List.range n)
    (Array.replicate n true) (Array.replicate n 0)

/-! ## The check -/

/-- The liveness sets solve the liveness inequalities. -/
def liveOk (code : Array Instr) (live : Array TSet) : Bool :=
  live.size == code.size &&
    (List.range code.size).all fun n => TSet.subset (transfer live code[n]!) (live.getD n 0)

/-- The allocation `φ` is right at an instruction: the location it writes
holds no other temporary live after it (except the source of a move), and
no temporary live after a call is in a caller-saved register. -/
def nodeOk (φ : Temp → Loc) (live : Array TSet) (i : Instr) : Bool :=
  let out := TSet.elems (liveOut live i)
  match i with
  | .op o _ =>
    (match o.dest with
     | some d => out.all fun u => u == d || Op.isMoveFrom u o || φ u != φ d
     | none => true) &&
    (match o with
     | .call d .. => out.all fun u => u == d || !Loc.callerSaved (φ u)
     | _ => true)
  | _ => true

/-- The location of temporary `t` in an allocation. -/
def locOf (a : Array Loc) (t : Temp) : Loc := a.getD t 0

/-- Check the allocation `a` of a graph. -/
def check (g : Graph) (a : Array Loc) : Bool :=
  let live := liveness g
  liveOk g.code live &&
    g.code.all (nodeOk (locOf a) live) &&
    g.code.all fun i => (Instr.temps i).all fun t => Loc.allocatable (locOf a t)

/-! ## The allocator (not proved; its result is checked) -/

/-- Interference: for each temporary, the temporaries live where it is
written (or live where they are written while it is live), except the
source of a move into it; and the temporaries live across a call. -/
def interference (g : Graph) (live : Array TSet) : Array TSet × TSet :=
  g.code.foldl (init := (Array.replicate (tempBound g) 0, 0)) fun (intf, cross) i =>
    match i with
    | .op o _ =>
      let out := liveOut live i
      let intf := match o.dest with
        | some d =>
          let others := (TSet.elems (TSet.erase out d)).filter fun u => !Op.isMoveFrom u o
          let intf := intf.modify d (· ||| TSet.ofList others)
          others.foldl (fun intf u => intf.modify u (· ||| TSet.single d)) intf
        | none => intf
      let cross := match o with
        | .call d .. => cross ||| TSet.erase out d
        | _ => cross
      (intf, cross)
    | _ => (intf, cross)

/-- Pairs of temporaries joined by a move, which should share a location. -/
def moves (g : Graph) : List (Temp × Temp) :=
  g.code.toList.filterMap fun
    | .op (.mv d a) _ => some (d, a)
    | _ => none

/-- The first stack slot not in `used`. -/
def freeSlot (used : List Loc) : Loc :=
  ((List.range (used.length + 1)).map Loc.slot |>.find? fun l => !used.contains l).getD
    (Loc.slot used.length)

/-- The temporaries that may hold a struct or union value: those a load or
a call of such a type writes, and their move partners. -/
def aggTemps (g : Graph) : TSet :=
  let isAgg : safecc.C.CType → Bool
    | .composite .. => true
    | _ => false
  let direct := g.code.foldl (init := 0) fun s i =>
    match i with
    | .op (.load d t _ _) _ => if isAgg t then s ||| TSet.single d else s
    | .op (.call d (.function r _ _) _ _) _ => if isAgg r then s ||| TSet.single d else s
    | _ => s
  let mv := moves g
  let grow (s : TSet) : TSet := mv.foldl (init := s) fun s (d, a) =>
    if s.mem d || s.mem a then s ||| TSet.single d ||| TSet.single a else s
  -- until nothing changes: each round but the last adds a temporary of a move
  let rec fix : Nat → TSet → TSet
    | 0, s => s
    | n + 1, s =>
      let s' := grow s
      if s' == s then s else fix n s'
  if direct == 0 then 0 else fix (2 * mv.length + 1) direct

/-- Greedy colouring, temporaries in increasing order: the first location
not used by an interfering temporary already placed, preferring the
location of a move partner; callee-saved registers for temporaries live
across a call; a stack slot when no register is free. A temporary that may
hold a struct value gets no callee-saved register, so that the second
translation of pass 8 (`safecc.Compiler.Agg`) need not save its buffer. -/
def allocate (g : Graph) : Array Loc :=
  let live := liveness g
  let (intf, cross) := interference g live
  let mv := moves g
  let aggs := aggTemps g
  (List.range (tempBound g)).foldl (init := #[]) fun a t =>
    let used := (TSet.elems (intf.getD t 0)).filterMap fun u => if u < t then a[u]? else none
    let partners := mv.filterMap fun (d, s) =>
      if d = t ∧ s < t then a[s]? else if s = t ∧ d < t then a[d]? else none
    let regs := if cross.testBit t then Loc.calleeRegs else Loc.callerRegs ++ Loc.calleeRegs
    let ok (l : Loc) : Bool :=
      !used.contains l && (!cross.testBit t || !Loc.callerSaved l) && Loc.allocatable l &&
        (!aggs.mem t || !Loc.calleeRegs.contains l)
    match (partners ++ regs).find? ok with
    | some l => a.push l
    | none => a.push (freeSlot used)

/-! ## The translation -/

def Op.rename (φ : Temp → Loc) : Op → Op
  | .li d n => .li (φ d) n
  | .mv d a => .mv (φ d) (φ a)
  | .alu o d a b => .alu o (φ d) (φ a) (φ b)
  | .alui o d a imm => .alui o (φ d) (φ a) imm
  | .ext d a s w => .ext (φ d) (φ a) s w
  | .la d x => .la (φ d) x
  | .lfun d f => .lfun (φ d) f
  | .toInt d a b => .toInt (φ d) (φ a) b
  | .toPtr d a => .toPtr (φ d) (φ a)
  | .load d t a off => .load (φ d) t (φ a) off
  | .store t a off b => .store t (φ a) off (φ b)
  | .vload d k a => .vload (φ d) k (φ a)
  | .vstore k a b => .vstore k (φ a) (φ b)
  | .call d fty f args => .call (φ d) fty (f.map φ) (args.map φ)

def Instr.rename (φ : Temp → Loc) : Instr → Instr
  | .jump k s => .jump k s
  | .op o s => .op (Op.rename φ o) s
  | .cond t s1 s2 => .cond (φ t) s1 s2
  | .jumpTable t cases dflt => .jumpTable (φ t) cases dflt
  | .enter decls s => .enter decls s
  | .uninit x t s => .uninit x t s
  | .ret t => .ret (t.map φ)
  | .exit t => .exit (φ t)
  | .unreachable => .unreachable

/-- A graph with its temporaries renamed. -/
def rename (φ : Temp → Loc) (g : Graph) : Graph :=
  { code := g.code.map (Instr.rename φ), entry := g.entry }

/-- Allocate one function body. -/
def trBody (g : Graph) : Graph := rename (locOf (allocate g)) g

/-- Whether every function's allocation passes the check. -/
def checked (prog : Sel.Program) : Bool :=
  prog.funs.all fun f => check f.body (allocate f.body)

/-- Allocate a program, or fail if some allocation fails the check. -/
def trProg (prog : Sel.Program) : Except String Sel.Program :=
  match prog.funs.find? fun f => !check f.body (allocate f.body) with
  | some f => .error s!"register allocation of {f.name} failed its check"
  | none => .ok (Kit.mapProg trBody prog)

/-- `trProg` on a list of functions, with each allocation made once; `acc`
holds the functions done, the last one first. -/
def trFunsFast : List Sel.FunDef → List Sel.FunDef → Except String (List Sel.FunDef)
  | [], acc => .ok acc.reverse
  | f :: fs, acc =>
    let a := allocate f.body
    if check f.body a then trFunsFast fs ({ f with body := rename (locOf a) f.body } :: acc)
    else .error s!"register allocation of {f.name} failed its check"

/-- `trProg` for the compiled compiler: `trProg` makes each allocation to
check it and again to use it. -/
def trProgFast (prog : Sel.Program) : Except String Sel.Program :=
  match trFunsFast prog.funs [] with
  | .ok funs => .ok { prog with funs }
  | .error e => .error e

theorem trFunsFast_eq : ∀ fs acc : List Sel.FunDef, trFunsFast fs acc =
    match fs.find? fun f => !check f.body (allocate f.body) with
    | some f => .error s!"register allocation of {f.name} failed its check"
    | none => .ok (acc.reverse ++ fs.map (Kit.mapFun trBody))
  | [], acc => by simp [trFunsFast]
  | f :: fs, acc => by
    simp only [trFunsFast, List.find?_cons]
    cases check f.body (allocate f.body) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bool.not_true, trFunsFast_eq fs]
      cases fs.find? fun f => !check f.body (allocate f.body) with
      | some _ => rfl
      | none => simp only [List.reverse_cons, List.append_assoc, List.map_cons]; rfl

@[csimp] theorem trProg_eq_fast : @trProg = @trProgFast := by
  funext prog
  unfold trProg trProgFast
  rw [trFunsFast_eq]
  cases prog.funs.find? fun f => !check f.body (allocate f.body) <;> rfl

/-- The number of temporaries of a function put in stack slots. -/
def spills (g : Graph) : Nat :=
  let a := allocate g
  (List.range (tempBound g)).countP fun t =>
    !Loc.isReg (locOf a t) && g.code.any fun i => (Instr.temps i).contains t

end safecc.Compiler.Allocate
