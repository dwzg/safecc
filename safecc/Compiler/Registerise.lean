-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Flat

/-!
# Pass 3: Registerise

Keeps local variables in temporaries instead of memory, on the flat
language (`safecc.Compiler.Flat`), where scopes are still syntactic. See
`docs/planning/04-compiler.md`, "Pass 3: Registerise".

## Which variables

A variable declared by a block is *registerised* if its type is an integer
or pointer type, it is declared once in that block, and in the block's
body (outside inner blocks that declare the same name) its address is used
only by the access patterns below, and its name otherwise only by
`uninit`. The check (`okStmt`) is syntactic and works for any flat
program; Flatten's output meets it for every variable whose address the
C program never takes.

## Access patterns

For a variable `x` kept in the temporary `r`:

* `addrOf d x; load d t d` (lvalue conversion, §6.3.2.1p2) becomes
  `copy d r`.
* `addrOf d x; e; store d t d b` (simple assignment, §6.5.16.1) becomes
  `e; norm r t b; copy d r`, where `norm` gives the value a store and a
  load of type `t` produce.
* `addrOf d x; loadInt o k d; e; assignOp d k op ck post d o b` (compound
  assignment, §6.5.16.2) becomes `copy o r; e; cast d ck o;
  binop d op ck d b; cast d k d; norm r k d`, then `copy d o` for a
  postfix operator: the same arithmetic as `assignOpVal`.
* The pointer form `addrOf d x; loadPtr o elem d; e; ptrAssignAdd …`
  likewise, with `ptrAdd`.

In each pattern the code `e` must not mention `d` (which holds `&x` in the
source program until the pattern ends), nor `o`.

## The variable's object

The block still allocates the object (a *phantom* allocation), so every
object keeps its address and allocation ID; the target program never reads
or writes it. `uninit x t` becomes `skip`: reading an indeterminate value
is undefined (§6.2.4p6), so the source program never observes the
difference.

## Temporaries

Each registerised declaration gets its own temporary, numbered above every
temporary the function mentions (`Stmt.bound`).
-/

namespace safecc.Compiler.Registerise

open safecc.C (Ident CType Fun Prog Quals)
open Flat (Code Instr Stmt Temp)

/-! ## Temporaries mentioned -/

/-- The temporaries an instruction reads or writes. -/
def _root_.safecc.Compiler.Flat.Instr.temps : Instr → List Temp
  | .const d .. | .bool d _ | .null d | .addrOf d _ | .funcAddr d _ => [d]
  | .member d a .. | .load d _ a | .unop d _ _ a | .lnot d a | .truth d a | .cast d _ a
  | .loadInt d _ a | .loadPtr d _ a | .vload d _ a | .copy d a | .norm d _ a => [d, a]
  | .binop d _ _ a b | .cmp d _ _ a b | .ptrCmp d _ a b | .ptrAdd d _ a b | .ptrDiff d _ a b
  | .store d _ a b | .vstore d _ a b | .arithOk d _ _ a b => [d, a, b]
  | .assignOp d _ _ _ _ a o b | .ptrAssignAdd d _ _ a o b => [d, a, o, b]
  | .call d _ f args => d :: f :: args

/-- Whether code mentions the temporary `t`. -/
def _root_.safecc.Compiler.Flat.Code.mentions (t : Temp) : Code → Bool
  | .skip => false
  | .instr i => i.temps.contains t
  | .seq c1 c2 => c1.mentions t || c2.mentions t
  | .ite u c1 c2 => u == t || c1.mentions t || c2.mentions t
  | .exit u => u == t

/-- One more than the largest temporary in a list. -/
def boundList (l : List Temp) : Nat := l.foldr (fun t n => max (t + 1) n) 0

/-- One more than the largest temporary code mentions. -/
def _root_.safecc.Compiler.Flat.Code.bound : Code → Nat
  | .skip => 0
  | .instr i => boundList i.temps
  | .seq c1 c2 => max c1.bound c2.bound
  | .ite u c1 c2 => max (u + 1) (max c1.bound c2.bound)
  | .exit u => u + 1

/-- One more than the largest temporary of an optional test. -/
def testBound : Option (Code × Temp) → Nat
  | none => 0
  | some (c, t) => max c.bound (t + 1)

/-- One more than the largest temporary a statement mentions. -/
def _root_.safecc.Compiler.Flat.Stmt.bound : Stmt → Nat
  | .skip | .break | .continue | .goto _ | .uninit .. => 0
  | .code c => c.bound
  | .seq s1 s2 => max s1.bound s2.bound
  | .ite c t s1 s2 => max (max c.bound (t + 1)) (max s1.bound s2.bound)
  | .while c t b | .doWhile b c t | .switch _ c t b => max (max c.bound (t + 1)) b.bound
  | .for cond st b => max (testBound cond) (max ((st.map Code.bound).getD 0) b.bound)
  | .return e => testBound e
  | .block _ b | .labeled _ b => b.bound

/-! ## The check -/

/-- Types a variable may be kept in a temporary at: integers and pointers. -/
def regType : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

/-- Whether every use of the variable `x` of type `t` in code is one of the
access patterns. -/
def okCode (x : Ident) (t : CType) : Code → Bool
  | .seq (.instr (.addrOf d y)) rest =>
    if y = x then
      match rest with
      | .instr (.load d' t' a) => d' == d && a == d && t' == t
      | .seq e (.instr (.store d' t' a b)) =>
        d' == d && a == d && t' == t && b != d && !e.mentions d && okCode x t e
      | .seq (.instr (.loadInt o lk a)) (.seq e (.instr (.assignOp d' lk' _ _ _ a' o' b))) =>
        a == d && d' == d && a' == d && o' == o && lk' == lk && t == .int lk && o != d &&
          b != d && !e.mentions d && !e.mentions o && okCode x t e
      | .seq (.instr (.loadPtr o elem a)) (.seq e (.instr (.ptrAssignAdd d' elem' _ a' o' b))) =>
        a == d && d' == d && a' == d && o' == o && elem' == elem && t == .pointer {} elem &&
          o != d && b != d && !e.mentions d && !e.mentions o && okCode x t e
      | _ => false
    else okCode x t rest
  | .seq c1 c2 => okCode x t c1 && okCode x t c2
  | .ite _ c1 c2 => okCode x t c1 && okCode x t c2
  | .instr (.addrOf _ y) => y != x
  | .instr _ | .skip | .exit _ => true

/-- `okCode` for an optional test. -/
def okTest (x : Ident) (t : CType) : Option (Code × Temp) → Bool
  | none => true
  | some (c, _) => okCode x t c

/-- Whether every use of the variable `x` of type `t` in a statement is an
access pattern or `uninit x t`. Inner blocks declaring `x` hide it. -/
def okStmt (x : Ident) (t : CType) : Stmt → Bool
  | .skip | .break | .continue | .goto _ => true
  | .uninit y t' => y != x || t' == t
  | .code c => okCode x t c
  | .seq s1 s2 => okStmt x t s1 && okStmt x t s2
  | .ite c _ s1 s2 => okCode x t c && okStmt x t s1 && okStmt x t s2
  | .while c _ b | .doWhile b c _ | .switch _ c _ b => okCode x t c && okStmt x t b
  | .for cond st b => okTest x t cond && (st.map (okCode x t)).getD true && okStmt x t b
  | .return e => okTest x t e
  | .labeled _ b => okStmt x t b
  | .block decls b => decls.any (·.1 == x) || okStmt x t b

/-- Whether the declaration `(x, t)` of a block with declarations `decls` and
body `b` is registerised. -/
def regDecl (decls : List (Ident × CType)) (b : Stmt) (x : Ident) (t : CType) : Bool :=
  regType t && decls.countP (·.1 == x) == 1 && okStmt x t b

/-! ## The translation -/

/-- The variables in scope: kept in a temporary (with its type), or in
memory. The innermost declaration comes first. -/
abbrev Subst := List (Ident × Option (Temp × CType))

/-- The temporary and type of a variable kept in one. -/
def Subst.find (σ : Subst) (x : Ident) : Option (Temp × CType) := (σ.lookup x).join

/-- Translate code. A pattern of a registerised variable becomes its
temporary form; any other use of such a variable is excluded by `okCode`. -/
def trCode (σ : Subst) : Code → Code
  | .seq (.instr (.addrOf d x)) rest =>
    match σ.find x with
    | none => .seq (.instr (.addrOf d x)) (trCode σ rest)
    | some (r, _) =>
      match rest with
      | .instr (.load ..) => .instr (.copy d r)
      | .seq e (.instr (.store _ t _ b)) =>
        .seq (trCode σ e) (.seq (.instr (.norm r t b)) (.instr (.copy d r)))
      | .seq (.instr (.loadInt o _ _)) (.seq e (.instr (.assignOp _ lk op ck post _ _ b))) =>
        .seq (.instr (.copy o r)) (.seq (trCode σ e)
          (.seq (.instr (.cast d (.int ck) o)) (.seq (.instr (.binop d op ck d b))
            (.seq (.instr (.cast d (.int lk) d)) (.seq (.instr (.norm r (.int lk) d))
              (if post then .instr (.copy d o) else .skip))))))
      | .seq (.instr (.loadPtr o _ _)) (.seq e (.instr (.ptrAssignAdd _ elem post _ _ b))) =>
        .seq (.instr (.copy o r)) (.seq (trCode σ e)
          (.seq (.instr (.ptrAdd d elem o b)) (.seq (.instr (.norm r (.pointer {} elem) d))
            (if post then .instr (.copy d o) else .skip))))
      | _ => .skip
  | .seq c1 c2 => .seq (trCode σ c1) (trCode σ c2)
  | .ite t c1 c2 => .ite t (trCode σ c1) (trCode σ c2)
  | c => c

/-- Translate an optional test. -/
def trTest (σ : Subst) : Option (Code × Temp) → Option (Code × Temp)
  | none => none
  | some (c, t) => some (trCode σ c, t)

/-- Extend the scope with a block's declarations, keeping the registerised
ones in temporaries numbered from `n`; also the next free temporary. -/
def enter (b : Stmt) (decls : List (Ident × CType)) (σ : Subst) (n : Nat) : Subst × Nat :=
  decls.foldl (init := (σ, n)) fun (σ, n) (x, t) =>
    if regDecl decls b x t then ((x, some (n, t)) :: σ, n + 1) else ((x, none) :: σ, n)

/-- Translate a statement whose registerised variables get temporaries from
`n` on. -/
def trStmt (σ : Subst) (n : Nat) : Stmt → Stmt
  | .skip => .skip
  | .code c => .code (trCode σ c)
  | .seq s1 s2 => .seq (trStmt σ n s1) (trStmt σ n s2)
  | .ite c t s1 s2 => .ite (trCode σ c) t (trStmt σ n s1) (trStmt σ n s2)
  | .while c t b => .while (trCode σ c) t (trStmt σ n b)
  | .doWhile b c t => .doWhile (trStmt σ n b) (trCode σ c) t
  | .for cond st b => .for (trTest σ cond) (st.map (trCode σ)) (trStmt σ n b)
  | .break => .break
  | .continue => .continue
  | .return e => .return (trTest σ e)
  | .block decls b =>
    let (σ', n') := enter b decls σ n
    .block decls (trStmt σ' n' b)
  | .labeled l s => .labeled l (trStmt σ n s)
  | .switch k c t b => .switch k (trCode σ c) t (trStmt σ n b)
  | .goto l => .goto l
  | .uninit x t =>
    match σ.find x with
    | some _ => .skip
    | none => .uninit x t

/-- Translate a function: its registerised variables get temporaries above
every temporary it mentions. -/
def trFun (f : Fun Stmt) : Fun Stmt := { f with body := trStmt [] f.body.bound f.body }

/-- Translate a program. -/
def trProg (p : Prog Stmt) : Prog Stmt := { p with funs := p.funs.map trFun }

/-! ## Statistics, for tests -/

/-- The number of registerised declarations in a statement. -/
def countStmt (σ : Subst) : Stmt → Nat
  | .seq s1 s2 | .ite _ _ s1 s2 => countStmt σ s1 + countStmt σ s2
  | .while _ _ b | .doWhile b _ _ | .switch _ _ _ b | .for _ _ b | .labeled _ b => countStmt σ b
  | .block decls b => decls.countP (fun (x, t) => regDecl decls b x t) + countStmt σ b
  | _ => 0

/-- The number of registerised declarations in a program. -/
def countProg (p : Prog Stmt) : Nat := (p.funs.map fun f => countStmt [] f.body).sum

end safecc.Compiler.Registerise
