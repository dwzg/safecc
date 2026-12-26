-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Fun
import safecc.Front.Sem.Turns
import safecc.Front.Sem.Eval
import safecc.Rv.Timed

/-!
# A program whose `main` does not return

`LProg.Returns` says what a program does whose `main` returns. For one that runs forever, `LProg.Reaches` says which memory there is
after each number of turns of a loop in the body of `main`, and with the memory the accesses made so far (§5.1.2.3p6).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable (dm : DataModel)

/-- The program `P`, started in the memory `m`, comes to a loop in the body of `main`, which has no parameters, and makes `n` turns of it (`StmtTurns`);
then the memory is `m'`. `main` is called at start-up as `LProg.Returns` says (§5.1.2.2.1): its frame is taken, if there is room for it, and the calls in it
mean what a meaning of the calls says at some depth of calls (`Justified`). Any loop counts, also a finite one before the last: there, too,
the program gets to that memory. -/
def LProg.Reaches (P : LProg) (m : Mem) (n : Nat) (m' : Mem) : Prop :=
  ∃ d call f, Justified dm P d call ∧ P.funs "main" = some f ∧ f.params = [] ∧ m.frames + f.frame ≤ P.room ∧
    StmtTurns dm (f.env P.sigs call [] P.fst) { m with frames := m.frames + f.frame } (.compound f.body) n m'

/-- The program `P` where the devices answer as `I` says (§6.7.3p7, §5.1.2.3p6). The semantics gives no access to a device a
meaning yet (`ldevCast`, `docs/planning/10-volatile.md`, step 7), so no program reads the input, and `P` is as it was. -/
def LProg.withInput (P : LProg) (_ : List Event → Nat → Nat → Int) : LProg := P

/-! ## The turns, computed (for the tests; no statement uses these) -/

/-- `n` turns, as `Turns` says, with the fuel `fuel` for each body. -/
def evalTurns (fuel : Nat) (σ : PEnv) (c st : Option Ast.Expr) (b : Ast.Stmt) : Nat → Mem → Option Mem
  | 0, m => some m
  | n + 1, m =>
    match condv (pcval dm σ) m c with
    | .ok (x, m1) =>
      if x = 0 then none else
      match evalR dm fuel σ m1 b none with
      | .ok (.ok o m2) =>
        if o = .brk then none else
        match stepv (peff dm σ) m2 st with
        | .ok m3 => evalTurns fuel σ c st b n m3
        | .error _ => none
      | _ => none
    | .error _ => none

variable {dm}

/-- What `evalTurns` computes are turns of the loop. -/
theorem evalTurns_sound {fuel : Nat} {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} :
    ∀ {n : Nat} {m m' : Mem}, evalTurns dm fuel σ c st b n m = some m' → Turns dm σ c st b n m m'
  | 0, m, m', h => by cases h; exact .zero
  | n + 1, m, m', h => by
    unfold evalTurns at h
    split at h
    · rename_i x m1 h1
      split at h
      · cases h
      · rename_i hx
        split at h
        · rename_i o m2 h2
          split at h
          · cases h
          · rename_i ho
            split at h
            · rename_i m3 h3
              exact .next h1 hx (evalR_sound h2) ho h3 (evalTurns_sound h)
            · cases h
        · cases h
    · cases h

end safecc.Front.Sem
