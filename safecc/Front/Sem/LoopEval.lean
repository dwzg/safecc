-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Loop

/-!
# The turns of the loop of a program, computed

`LProg.Reaches` says to which memories a program gets whose `main` does not return. `evalReaches` computes such a memory, for the tests: the statements
before the loop are evaluated (`evalR`), and the first one whose evaluation does not come to an end is the one with the loop. `evalReaches_sound` says that
the program gets to what it computes. No theorem on the compiler uses this file.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable (dm : DataModel)

/-- `n` turns, as `DoTurns` says, with the fuel `fuel` for each body. -/
def evalDoTurns (fuel : Nat) (σ : PEnv) (c : Ast.Expr) (b : Ast.Stmt) : Nat → Mem → Option Mem
  | 0, m => some m
  | n + 1, m =>
    match pcval dm (tagsS dm σ b) m c with
    | .ok (x, m1) =>
      if x = 0 then none else
      match evalR dm fuel σ m1 b none with
      | .ok (.ok o m2) => if o = .brk then none else evalDoTurns fuel σ c b n m2
      | _ => none
    | .error _ => none

mutual
/-- The memory after `n` turns of the loop that the statement comes to, as `StmtTurns` says, if this evaluator finds one; `KE` computes it for a call. -/
def evalStmtTurns (KE : String → CType → List CType → List SV → Mem → Nat → Option Mem) (fuel : Nat) :
    Nat → PEnv → Mem → Ast.Stmt → Nat → Option Mem
  | 0, _, _, _, _ => none
  | k + 1, σ, m, s, n =>
    match s with
    | .while c b => evalTurns dm fuel σ (some c) none b n m
    | .for none c st b => evalTurns dm fuel σ c st b n m
    | .for (some i) c st b =>
      match peff dm σ m i with
      | .ok m1 => evalTurns dm fuel σ c st b n m1
      | .error _ => none
    | .forDecl d c st b => evalStmtTurns KE fuel k σ m (.compound [.decl 0 d, .stmt 0 (.for none c st b)]) n
    | .doWhile b c =>
      match evalR dm fuel σ m b none with
      | .ok (.ok o m1) => if o = .brk then none else evalDoTurns dm fuel σ c b n m1
      | _ => none
    | .compound items =>
      match lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) with
      | some (m1, ps) => evalLoopTurns KE fuel k σ.enter ps m1 items n
      | none => none
    | .ifThen c t =>
      match pcval dm σ m c with
      | .ok (x, m1) => if x = 0 then none else evalStmtTurns KE fuel k σ m1 t n
      | .error _ => none
    | .ifElse c t e =>
      match pcval dm σ m c with
      | .ok (x, m1) => if x = 0 then evalStmtTurns KE fuel k (tagsS dm σ t) m1 e n else evalStmtTurns KE fuel k σ m1 t n
      | .error _ => none
    | .labeled _ b => evalStmtTurns KE fuel k σ m b n
    | .expr (some (.call f args)) =>
      match fnId σ f with
      | some (g, r, ps) =>
        match qrunArgs dm σ m (Ast.oldFn f).1 args ps with
        | .ok (vs, m1, _) => KE g r ps vs m1 n
        | .error _ => none
      | none => none
    | _ => none

/-- The same for block items, as `LoopTurns` says: of the declarations, those of one object. -/
def evalLoopTurns (KE : String → CType → List CType → List SV → Mem → Nat → Option Mem) (fuel : Nat) :
    Nat → PEnv → List Pointer → Mem → List Ast.BlockItem → Nat → Option Mem
  | 0, _, _, _, _, _ => none
  | k + 1, σ, ps, m, items, n =>
    match items with
    | .stmt _ s :: rest =>
      match evalR dm fuel σ m s none with
      | .ok (.ok .normal m1) => evalLoopTurns KE fuel k (tagsS dm σ s) ps m1 rest n
      | _ => evalStmtTurns KE fuel k σ m s n
    | .decl _ d :: rest =>
      match ps, ldecl (lsizeT dm σ) σ.stags σ.tds d with
      | p :: ps, some (x, t, c, none) =>
        match lundefB dm (σ.bind x (.obj t c p)) m p t with
        | .ok m1 => evalLoopTurns KE fuel k (σ.bind x (.obj t c p)) ps m1 rest n
        | .error _ => none
      | p :: ps, some (x, t, c, some i) =>
        match linitD dm (σ.bind x (.obj t c p)) m x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i with
        | .ok m1 => evalLoopTurns KE fuel k (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) ps m1 rest n
        | .error _ => none
      | _, _ => none
    | [] => none
end

/-- The memory after `n` turns of the loop that a call comes to, as `LProg.CallTurns` says. -/
def evalCallTurns (P : LProg) (fuel : Nat) : Nat → String → CType → List CType → List SV → Mem → Nat → Option Mem
  | 0 => fun _ _ _ _ _ _ => none
  | e + 1 => fun g r ts vs m n =>
    match P.funs g with
    | none => none
    | some f =>
      if f.ret = r ∧ f.params.map (·.2) = ts ∧ m.frames + f.frame ≤ P.room then
        match lalloc dm f.σ.tags { m with frames := m.frames + f.frame } ts with
        | none => none
        | some (m1, ps) =>
          match lstores dm f.σ ts ps vs m1 with
          | .error _ => none
          | .ok m2 =>
            evalStmtTurns dm (evalCallTurns P fuel e) fuel fuel (f.env P.sigs (evalCalls dm P (fun _ => .unseq) fuel fuel) ps P.fst P.pf) m2
              (.compound f.body) n
      else none

/-- The memory after `n` turns of the loop that the program comes to from the memory `m`, as `LProg.Reaches` says; the loop is at most
`e` calls deep. -/
def evalReaches (P : LProg) (fuel e : Nat) (m : Mem) (n : Nat) : Option Mem :=
  match P.funs "main" with
  | none => none
  | some f =>
    if f.params = [] ∧ m.frames + f.frame ≤ P.room then
      evalStmtTurns dm (evalCallTurns dm P fuel e) fuel fuel (f.env P.sigs (evalCalls dm P (fun _ => .unseq) fuel fuel) [] P.fst P.pf)
        { m with frames := m.frames + f.frame } (.compound f.body) n
    else none

variable {dm}

theorem evalDoTurns_sound {fuel : Nat} {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} :
    ∀ {n : Nat} {m m' : Mem}, evalDoTurns dm fuel σ c b n m = some m' → DoTurns dm σ c b n m m'
  | 0, m, m', h => by cases h; exact .zero
  | n + 1, m, m', h => by
    unfold evalDoTurns at h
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
            exact .next h1 hx (evalR_sound h2) ho (evalDoTurns_sound h)
        · cases h
    · cases h

mutual
theorem evalStmtTurns_sound {KE : String → CType → List CType → List SV → Mem → Nat → Option Mem} {K : CallLoops} {fuel : Nat}
    (hK : ∀ g r ps vs m n m', KE g r ps vs m n = some m' → K g r ps vs m n m') :
    ∀ {k : Nat} {σ : PEnv} {m m' : Mem} {s : Ast.Stmt} {n : Nat}, evalStmtTurns dm KE fuel k σ m s n = some m' → StmtTurns dm K σ m s n m'
  | 0, _, _, _, _, _, h => by unfold evalStmtTurns at h; cases h
  | k + 1, σ, m, m', s, n, h => by
    unfold evalStmtTurns at h
    split at h
    · exact .while (evalTurns_sound h)
    · exact .for (evalTurns_sound h)
    · split at h
      · exact .forInit ‹_› (evalTurns_sound h)
      · cases h
    · exact .forDecl (evalStmtTurns_sound hK h)
    · split at h
      · split at h
        · cases h
        · exact .doWhile (evalR_sound ‹_›) ‹_› (evalDoTurns_sound h)
      · cases h
    · split at h
      · exact .block ‹_› (evalLoopTurns_sound hK h)
      · cases h
    · split at h
      · split at h
        · cases h
        · exact .ifThen ‹_› ‹_› (evalStmtTurns_sound hK h)
      · cases h
    · split at h
      · split at h
        · rename_i h1 h0
          subst h0
          exact .ifElseF h1 (evalStmtTurns_sound hK h)
        · exact .ifElseT ‹_› ‹_› (evalStmtTurns_sound hK h)
      · cases h
    · exact .labeled (evalStmtTurns_sound hK h)
    · split at h
      · split at h
        · exact .call ‹_› ‹_› (hK _ _ _ _ _ _ _ h)
        · cases h
      · cases h
    · cases h

theorem evalLoopTurns_sound {KE : String → CType → List CType → List SV → Mem → Nat → Option Mem} {K : CallLoops} {fuel : Nat}
    (hK : ∀ g r ps vs m n m', KE g r ps vs m n = some m' → K g r ps vs m n m') :
    ∀ {k : Nat} {σ : PEnv} {ps : List Pointer} {m m' : Mem} {items : List Ast.BlockItem} {n : Nat},
      evalLoopTurns dm KE fuel k σ ps m items n = some m' → LoopTurns dm K σ ps m items n m'
  | 0, _, _, _, _, _, _, h => by unfold evalLoopTurns at h; cases h
  | k + 1, σ, ps, m, m', items, n, h => by
    unfold evalLoopTurns at h
    split at h
    · split at h
      · exact .stmt (evalR_sound ‹_›) (evalLoopTurns_sound hK h)
      · exact .loop (evalStmtTurns_sound hK h)
    · split at h
      · split at h
        · exact .decl ‹_› ‹_› (evalLoopTurns_sound hK h)
        · cases h
      · split at h
        · exact .declI ‹_› ‹_› (evalLoopTurns_sound hK h)
        · cases h
      · cases h
    · cases h
end

theorem evalCallTurns_sound {P : LProg} {fuel : Nat} : ∀ (e : Nat) (g : String) (r : CType) (ts : List CType) (vs : List SV) (m : Mem) (n : Nat)
    (m' : Mem), evalCallTurns dm P fuel e g r ts vs m n = some m' → P.CallTurns dm e g r ts vs m n m'
  | 0, _, _, _, _, _, _, _, h => by simp [evalCallTurns] at h
  | e + 1, g, r, ts, vs, m, n, m', h => by
    simp only [evalCallTurns] at h
    split at h
    · cases h
    · rename_i f hf
      split at h
      · rename_i hc
        split at h
        · cases h
        · split at h
          · cases h
          · exact ⟨fuel, _, f, _, _, _, evalCalls_justified P _ fuel fuel, hf, hc.1, hc.2.1, hc.2.2, ‹_›, ‹_›,
              evalStmtTurns_sound (evalCallTurns_sound e) h⟩
      · cases h

/-- **The program gets to what `evalReaches` computes.** -/
theorem evalReaches_sound {P : LProg} {fuel e n : Nat} {m m' : Mem} (h : evalReaches dm P fuel e m n = some m') : P.Reaches dm m n m' := by
  unfold evalReaches at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · rename_i hc
      exact ⟨fuel, e, _, f, evalCalls_justified P _ fuel fuel, hf, hc.1, hc.2, evalStmtTurns_sound (evalCallTurns_sound e) h⟩
    · cases h

end safecc.Front.Sem
