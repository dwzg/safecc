-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Sel
import safecc.Compiler.Kit

/-!
# Pass 4: instruction selection

Translate the graph language (`safecc.Compiler.Cfg`) to the selection
language (`safecc.Compiler.Sel`); see `docs/planning/04-compiler.md`,
pass 4. Each graph instruction becomes a chain of operations: its first
operation stays at the instruction's node, the others go to new nodes at
the end of the code array, so control flow between graph nodes is
unchanged.

The integer `x` of kind `k` is the word `x mod 2^XLEN`. An operation on a
kind narrower than `XLEN` is done in `XLEN` bits and then *wrapped*: its
result is reduced to the kind's width (`ext`), which is the conversion of
§6.3.1.3. Operands are read before the destination is written, so the
destination may be one of the operands. Operations that need an
intermediate result keep it in a scratch temporary above every temporary
the function uses.

The translation of a body is total. On RV32, 64-bit integer kinds would
need register pairs; `supported` rejects programs that use them, and the
compiler driver refuses to compile those.
-/

namespace safecc.Compiler.Select

open safecc.C (Ident IntKind CType DataModel TypeEnv sizeAlign memberOffset? Prog)
open Flat (Temp)
open Sel (Op AluOp ofInt)

variable (X : Nat) (dm : DataModel) (tenv : TypeEnv)

/-- `d := a` converted to kind `k` (§6.3.1.2, §6.3.1.3): `_Bool` becomes
`a ≠ 0`, a narrower kind keeps the low bits, sign- or zero-extended. -/
def wrap (k : IntKind) (d a : Temp) : List Op :=
  if k = .bool then [.alui .sltu d a 1, .alui .xor d d 1]
  else if X ≤ dm.width k then (if d = a then [] else [.mv d a])
  else [.ext d a (dm.isSigned k) (dm.width k)]

/-- The operation for an arithmetic operator on kind `k`: signedness picks
division, remainder and right shift (§6.5.5, §6.5.7). -/
def aluOf (op : DataModel.ArithOp) (k : IntKind) : AluOp :=
  match op with
  | .add => .add | .sub => .sub | .mul => .mul
  | .div => if dm.isSigned k then .div else .divu
  | .rem => if dm.isSigned k then .rem else .remu
  | .shl => .sll
  | .shr => if dm.isSigned k then .sra else .srl
  | .band => .and | .bor => .or | .bxor => .xor

/-- Whether the result of an operator needs wrapping: the ones that can
leave the kind's range in `XLEN` bits (unsigned wrap-around, §6.2.5p9). -/
def needsWrap : DataModel.ArithOp → Bool
  | .add | .sub | .mul | .shl => true
  | _ => false

/-- A comparison of `a` and `b` into `d`, signed or unsigned (§6.5.8,
§6.5.9). The result is 1 or 0. -/
def compare (op : DataModel.CmpOp) (signed : Bool) (d a b : Temp) : List Op :=
  let lt := if signed then AluOp.slt else AluOp.sltu
  match op with
  | .lt => [.alu lt d a b]
  | .gt => [.alu lt d b a]
  | .le => [.alu lt d b a, .alui .xor d d 1]
  | .ge => [.alu lt d a b, .alui .xor d d 1]
  | .eq => [.alu .xor d a b, .alui .sltu d d 1]
  | .ne => [.alu .xor d a b, .alui .sltu d d 1, .alui .xor d d 1]

/-- The operations for `arithOk d op k a b`: `d` becomes 1 if `a op b` is
defined in kind `k` and 0 if its behaviour is undefined. `s` and `s + 1`
are scratch, and `d` is neither `a` nor `b` (`instrOk`). What each sequence
decides is what `DataModel.arith` checks:

* a shift (§6.5.7p3): the count, read as an unsigned word, is below the
  width. A signed left shift (§6.5.7p4) also needs a left operand that is
  not negative and loses no bit: its bits from `width - 1 - count` up are
  zero.
* `/` and `%` (§6.5.5p5, p6): the divisor is not zero and, for a signed
  kind, the operands are not the least value and −1.
* signed `+`, `-`, `*` (§6.5p5) of a kind at most half as wide as a
  register: the register holds the exact result, which is in range when it
  equals its own conversion to the kind.
* signed `+` and `-` of a kind as wide as a register: the wrapped sum is
  less than the left operand exactly when the right one is negative; the
  wrapped difference is less than the left operand exactly when the right
  one is positive.
* signed `*` of such a kind: the left operand is zero, or the wrapped
  product divided by it gives the right operand back and the operands are
  not −1 and the least value (whose quotient wraps to the right operand).

Unsigned `+`, `-`, `*` and the bitwise operators are always defined. -/
def arithOk (s d : Temp) (op : DataModel.ArithOp) (k : IntKind) (a b : Temp) : List Op :=
  match op with
  | .band | .bor | .bxor => [.li d 1]
  | .shr => [.alui .sltu d b (dm.width k)]
  | .shl =>
    if dm.isSigned k then
      [.alui .sltu d b (dm.width k), .li s (dm.width k - 1), .alu .sub s s b, .alu .srl s a s,
       .alui .sltu s s 1, .alu .and d d s]
    else [.alui .sltu d b (dm.width k)]
  | .div | .rem =>
    if dm.isSigned k then
      [.li d (ofInt X (-(2 : Int) ^ (dm.width k - 1))), .alu .xor d a d, .alui .add s b 1,
       .alu .or d d s, .alui .sltu d d 1, .alui .sltu s b 1, .alu .or d d s, .alui .xor d d 1]
    else [.alui .sltu d b 1, .alui .xor d d 1]
  | .add | .sub | .mul =>
    if dm.isSigned k then
      if 2 * dm.width k ≤ X then
        [.alu (aluOf dm op k) d a b, .ext s d true (dm.width k), .alu .xor d d s,
         .alui .sltu d d 1]
      else
        match op with
        | .add =>
          [.alu .add d a b, .alu .slt d d a, .alui .slt s b 0, .alu .xor d d s,
           .alui .sltu d d 1]
        | .sub => [.alu .sub d a b, .alu .slt d d a, .alui .slt s b 1, .alu .xor d d s]
        | _ =>
          [.alu .mul d a b, .alu .div d d a, .alu .xor d d b, .alui .add s a 1,
           .li (s + 1) (2 ^ (X - 1)), .alu .xor (s + 1) b (s + 1), .alu .or s s (s + 1),
           .alui .sltu s s 1, .alu .or d d s, .alui .sltu d d 1, .alui .sltu s a 1,
           .alu .or d d s]
    else [.li d 1]

/-- The size of a type, or 0 if it has none (the C semantics gets stuck
on such types, so the value is never used). -/
def sizeOf (t : CType) : Nat := ((sizeAlign dm tenv t).map (·.1)).getD 0

/-- The operations for one flat instruction; `s` is the scratch
temporary. -/
def selInstr (s : Temp) : Flat.Instr → List Op
  | .const d _ v => [.li d (ofInt X v)]
  | .bool d b => [.li d (if b then 1 else 0)]
  | .null d => [.li d 0, .toPtr d d]
  | .addrOf d x => [.la d x]
  | .funcAddr d f => [.lfun d f]
  | .member d a kd tag f =>
    [.alui .add d a (((memberOffset? tenv kd tag f).map (·.1)).getD 0)]
  | .load d t a => [.load d t a 0]
  | .unop d .neg k a => [.alui .xor d a (-1), .alui .add d d 1] ++ wrap X dm k d d
  | .unop d .bnot k a =>
    -- `~x` of `_Bool` keeps the low bit (§6.5.3.3p4), it is not `~x ≠ 0`
    if k = .bool then [.alui .xor d a (-1), .alui .and d d 1]
    else .alui .xor d a (-1) :: wrap X dm k d d
  | .lnot d a => [.alui .sltu d a 1]
  | .truth d a => [.alui .sltu d a 1, .alui .xor d d 1]
  | .cast d dst a =>
    match dst with
    | .int .bool => [.alui .sltu d a 1, .alui .xor d d 1]
    | .int k => .toInt d a k.isChar :: wrap X dm k d d
    | .pointer .. => [.toPtr d a]
    | _ => [.li d 0]
  | .binop d op k a b =>
    .alu (aluOf dm op k) d a b :: (if needsWrap op then wrap X dm k d d else [])
  | .cmp d op k a b => compare op (dm.isSigned k) d a b
  | .ptrCmp d op a b => compare op false d a b
  | .ptrAdd d elem a b => [.alui .mul s b (sizeOf dm tenv elem), .alu .add d a s]
  | .ptrDiff d elem a b => [.alu .sub d a b, .alui .div d d (sizeOf dm tenv elem)]
  | .store d t a b => [.store t a 0 b, .load d t a 0]
  | .loadInt d k a => [.load d (.int k) a 0]
  | .loadPtr d elem a => [.load d (.pointer {} elem) a 0]
  | .assignOp d lk op ck post a old b =>
    wrap X dm ck s old ++ .alu (aluOf dm op ck) s s b ::
      ((if needsWrap op then wrap X dm ck s s else []) ++ wrap X dm lk s s ++
        [.store (.int lk) a 0 s, .mv d (if post then old else s)])
  | .ptrAssignAdd d elem post a old b =>
    [.alui .mul s b (sizeOf dm tenv elem), .alu .add s old s,
     .store (.pointer {} elem) a 0 s, .mv d (if post then old else s)]
  | .vload d t a => [.vload d t a]
  | .vstore d t a b =>
    match t with
    | .int k => .vstore t a b :: wrap X dm k d b
    | _ => [.vstore t a b, .mv d b]
  | .copy d a => [.mv d a]
  | .norm d t a =>
    match t with
    | .int k => wrap X dm k d a
    | _ => [.mv d a]
  | .arithOk d op k a b => arithOk X dm s d op k a b
  | .call d fty f args => [.call d fty f args]

/-- A chain of operations continuing at `s`: the instruction for its first
operation and those for the rest, which go to nodes `next`, `next + 1`, …. -/
def expand : List Op → Cfg.Node → Nat → Sel.Instr × List Sel.Instr
  | [], s, _ => (.jump 0 s, [])
  | [o], s, _ => (.op o s, [])
  | o :: os, s, next =>
    let r := expand os s (next + 1)
    (.op o next, r.1 :: r.2)

/-- The temporaries a flat instruction mentions. -/
def instrTemps : Flat.Instr → List Temp
  | .const d .. | .bool d _ | .null d | .addrOf d _ | .funcAddr d _ => [d]
  | .member d a .. | .load d _ a | .unop d _ _ a | .lnot d a | .truth d a | .cast d _ a
  | .loadInt d _ a | .loadPtr d _ a | .vload d _ a | .copy d a | .norm d _ a => [d, a]
  | .binop d _ _ a b | .cmp d _ _ a b | .ptrCmp d _ a b | .ptrAdd d _ a b | .ptrDiff d _ a b
  | .store d _ a b | .vstore d _ a b | .arithOk d _ _ a b => [d, a, b]
  | .assignOp d _ _ _ _ a old b | .ptrAssignAdd d _ _ a old b => [d, a, old, b]
  | .call d _ f args => d :: (f.temps ++ args)

/-- The temporaries a graph instruction mentions. -/
def temps : Cfg.Instr → List Temp
  | .op i _ => instrTemps i
  | .cond t .. | .jumpTable t .. | .exit t => [t]
  | .ret (some t) => [t]
  | _ => []

/-- A temporary above all those of the graph. -/
def scratch (g : Cfg.Graph) : Temp :=
  g.code.foldl (fun m i => (temps i).foldl (fun m t => max m (t + 1)) m) 0

/-- Translate one graph instruction; extra nodes go from `next` on. -/
def selNode (s : Temp) (next : Nat) : Cfg.Instr → Sel.Instr × List Sel.Instr
  | .jump k n => (.jump k n, [])
  | .op i n => expand (selInstr X dm tenv s i) n next
  | .cond t s1 s2 => (.cond t s1 s2, [])
  | .jumpTable t cases dflt => (.jumpTable t (cases.map fun (c, n) => (ofInt X c, n)) dflt, [])
  | .enter decls n => (.enter decls n, [])
  | .uninit x t n => (.uninit x t n, [])
  | .ret t => (.ret t, [])
  | .exit t => (.exit t, [])
  | .unreachable => (.unreachable, [])

/-- The instructions for the graph instructions `is`: those at their own
nodes, and the extra ones, which go from node `n + off` on. -/
def build (s n : Nat) : List Cfg.Instr → Nat → List Sel.Instr × List Sel.Instr
  | [], _ => ([], [])
  | i :: is, off =>
    let r := selNode X dm tenv s (n + off) i
    let rest := build s n is (off + r.2.length)
    (r.1 :: rest.1, r.2 ++ rest.2)

/-- Translate a function body. -/
def trBody (g : Cfg.Graph) : Sel.Graph :=
  let r := build X dm tenv (scratch g) g.code.size g.code.toList 0
  { code := (r.1 ++ r.2).toArray, entry := g.entry }

/-- The type environment start-up builds from a program's composites. -/
def tenvOf (composites : List safecc.C.CompositeDef) : TypeEnv :=
  match composites.foldlM (init := ([] : TypeEnv)) fun env d => TypeEnv.define dm env d with
  | some env => env
  | none => []

/-- Translate a program for target `t`. -/
def trProg (t : safecc.Target) (prog : Cfg.Program) : Sel.Program :=
  Kit.mapProg (trBody t.xlen t.dataModel (tenvOf t.dataModel prog.composites)) prog

/-! ## Supported programs -/

/-- Whether an integer kind fits a register. -/
def fits (k : IntKind) : Bool := dm.width k ≤ X

/-- Whether a type is neither an integer wider than a register nor a
floating type: a program is compiled with its floating objects as those
of their encodings (`Front.Elab.Fp.coreProgram`). -/
def fitsTy : CType → Bool
  | .int k => fits X dm k
  | .float _ => false
  | _ => true

/-- Whether a flat instruction only uses integers that fit registers. -/
def instrOk : Flat.Instr → Bool
  | .const _ k _ | .unop _ _ k _ | .binop _ _ k _ _ | .cmp _ _ k _ _ | .loadInt _ k _ => fits X dm k
  | .assignOp _ lk _ ck _ _ _ _ => fits X dm lk && fits X dm ck
  | .load _ t _ | .cast _ t _ | .store _ t _ _ | .norm _ t _
  | .vload _ t _ | .vstore _ t _ _ => fitsTy X dm t
  | .arithOk d _ k a b =>
    fits X dm k && d != a && d != b && (2 * dm.width k ≤ X || dm.width k == X)
  | _ => true

/-- Whether a function only uses integers that fit registers: in its
instructions and its parameters (an argument is passed in a register), and
does not return a value of floating type. -/
def funOk (f : Cfg.FunDef) : Bool :=
  !f.ret.isFloat && f.params.all (fun p => fitsTy X dm p.2) && f.body.code.all fun
    | .op i _ => instrOk X dm i
    | _ => true

/-- Whether a program can be translated: on RV32, it uses no 64-bit
integers in registers. -/
def supported (t : safecc.Target) (prog : Cfg.Program) : Bool :=
  prog.funs.all (funOk t.xlen t.dataModel)

end safecc.Compiler.Select
