-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt

/-!
# The turns of a loop

A program that runs forever has no value and no last memory, so the relations for executions that complete (`LRun`) say
nothing of it. What it does is what it has done up to each point of its execution (§5.1.2.3p6). The points here are those where a loop is
about to test its controlling expression again: `StmtTurns` says which memory there is after `n` turns. Everything before such a point has completed, so
it is said with the relations there are (`LRun`, `peff`, `pcval`); nothing here refers to the compiler.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable (dm : DataModel)

/-- `n` turns of the loop with the controlling expression `c`, the body `b` and the third clause `st`, from the
memory `m` to `m'` (§6.8.5p4, §6.8.5.3p1; `c` and `st` may be omitted, §6.8.5.3p2). In each of them `c` compares
unequal to 0, the body completes, but not by a `break` (§6.8.6.3p2), maybe by a `continue` (§6.8.6.2p2), and then `st` is evaluated. -/
inductive Turns (σ : PEnv) (c st : Option Ast.Expr) (b : Ast.Stmt) : Nat → Mem → Mem → Prop
  | zero {m} : Turns σ c st b 0 m m
  | next {n m x m1 o m2 m3 m'} : condv (pcval dm σ) m c = .ok (x, m1) → x ≠ 0 →
      LRun dm σ m1 b none (.ok o m2) → o ≠ .brk → stepv (peff dm σ) m2 st = .ok m3 →
      Turns σ c st b n m3 m' → Turns σ c st b (n + 1) m m'

mutual
/-- The statement, executed from the memory `m`, comes to a loop and makes `n` turns of it; then the memory is `m'`. The statement is a `while` or a `for`
statement (§6.8.5), whose first clause is evaluated before the first turn (§6.8.5.3p1); a `for` statement with a declaration in its first clause, which is the block it is
equivalent to (`forBlock`); or a block, whose objects are allocated first (§6.2.4p6, as in `LExec.block`). -/
inductive StmtTurns : PEnv → Mem → Ast.Stmt → Nat → Mem → Prop
  | while {σ m c b n m'} : Turns dm σ (some c) none b n m m' → StmtTurns σ m (.while c b) n m'
  | for {σ m c st b n m'} : Turns dm σ c st b n m m' → StmtTurns σ m (.for none c st b) n m'
  | forInit {σ m i c st b m1 n m'} : peff dm σ m i = .ok m1 → Turns dm σ c st b n m1 m' →
      StmtTurns σ m (.for (some i) c st b) n m'
  | forDecl {σ m d c st b n m'} : StmtTurns σ m (.compound [.decl 0 d, .stmt 0 (.for none c st b)]) n m' →
      StmtTurns σ m (.forDecl d c st b) n m'
  | block {σ m items m1 ps n m'} :
      lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) = some (m1, ps) →
      LoopTurns σ.enter ps m1 items n m' → StmtTurns σ m (.compound items) n m'

/-- The block items, executed from the memory `m`, come to a loop and make `n` turns of it; then the memory is `m'` (§6.8.2, §6.8p3). The items
before the one with the loop complete one after the other: statements, and declarations, which bring their identifiers into scope and
initialize their objects as `LItems` says (§6.2.1p4, p7, §6.2.4p6); `ps` are the objects of the declarations. -/
inductive LoopTurns : PEnv → List Pointer → Mem → List Ast.BlockItem → Nat → Mem → Prop
  | loop {σ ps m l s rest n m'} : StmtTurns σ m s n m' → LoopTurns σ ps m (.stmt l s :: rest) n m'
  | stmt {σ ps m l s rest m1 n m'} : LRun dm σ m s none (.ok .normal m1) →
      LoopTurns (tagsS dm σ s) ps m1 rest n m' → LoopTurns σ ps m (.stmt l s :: rest) n m'
  | decl {σ p ps m l d rest x t c m1 n m'} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, none) →
      lundefB dm (σ.bind x (.obj t c p)) m p t = .ok m1 → LoopTurns (σ.bind x (.obj t c p)) ps m1 rest n m' →
      LoopTurns σ (p :: ps) m (.decl l d :: rest) n m'
  | declI {σ p ps m l d rest x t c i m1 n m'} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some i) →
      linitD dm (σ.bind x (.obj t c p)) m x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i = .ok m1 →
      LoopTurns (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) ps m1 rest n m' →
      LoopTurns σ (p :: ps) m (.decl l d :: rest) n m'
  | fwd {σ ps m l u x rest n m'} : LoopTurns (σ.fwdTag (if u then .union else .struct) x) ps m rest n m' →
      LoopTurns σ ps m (.decl l (.decl [.suRef u x] []) :: rest) n m'
  | tagDef {σ ps m l u o members ds rest σ1 n m'} : σ.defBlock dm u o members = some σ1 →
      LoopTurns σ1 ps m (.decl l (.decl [.suRef u (tagOf o)] ds) :: rest) n m' →
      LoopTurns σ ps m (.decl l (.decl [.su u o members] ds) :: rest) n m'
  | enumD {σ ps m l o items c rest σ1 n m'} : lenumerators dm (σ.enumTag o) items 0 = some σ1 →
      LoopTurns σ1 ps m rest n m' → LoopTurns σ ps m (.decl l (.decl [.enum o items c] []) :: rest) n m'
  | tdefD {σ ps m l d rest x t c n m'} : ltdef dm σ d = some (x, t, c) →
      LoopTurns (σ.bind x (.tdef t c)) ps m rest n m' → LoopTurns σ ps m (.decl l d :: rest) n m'
  | statD {σ ps m l d rest σ1 n m'} : lstatItem dm σ d = some σ1 →
      LoopTurns σ1 ps m rest n m' → LoopTurns σ ps m (.decl l d :: rest) n m'
  | assertD {σ ps m l e msg rest n m'} : LoopTurns σ ps m rest n m' →
      LoopTurns σ ps m (.decl l (.assert e msg) :: rest) n m'
end

end safecc.Front.Sem
