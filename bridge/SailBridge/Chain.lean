-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp

/-!
# The decoder as a chain of clauses

The Sail decoder `encdec_backwards` is one definition of 28.8k lines: it
tries the encoding clauses of the model one after the other, each `try`
nested in the `none` branch of the one before. A proof that rewrites
that term pays for its size at every step (the first decoder proof took
60 seconds for the ninth clause).

`peel_decoder n` therefore splits the first `n` clauses off: it defines
`decTry0`, …, `decTry(n-1)`, the clauses as functions of the word, and
`decRest0`, …, `decRestn`, where `decRest i` is the decoder from clause
`i` on: `decRest i w = orElseTry (decTry i w) (decRest (i+1) w)`, and
`decRestn` is the remainder, unchanged. `encdec_backwards_eq` proves, by
`rfl`, that `decRest0` is the decoder; the kernel checks that the pieces
are the original term; `seal_decoder` then makes the pieces irreducible.
A decoder proof steps through small terms:
`run_orElseTry_none` skips a clause that fails and `run_orElseTry_some`
takes the clause that succeeds.

The first 42 clauses cover RV64IM:

| clauses | encodings |
|---|---|
| 0 | `ZICBOP` (prefetch hints, encoded as `ori` with `rd` zero) |
| 1 | `NTL` hints |
| 2 | `PAUSE`, `LPAD`, `UTYPE` (`lui`, `auipc`) |
| 3, 4, 5 | `JAL`, `JALR`, `BTYPE` |
| 6 | `ITYPE` (`addi`, `slti`, `sltiu`, `xori`, `ori`, `andi`) |
| 7–9 | `SHIFTIOP` (`slli`, `srli`, `srai`) |
| 10–19 | `RTYPE` |
| 20, 21 | `LOAD`, `STORE` |
| 22 | `ADDIW` |
| 23–27 | `RTYPEW` |
| 28–30 | `SHIFTIWOP` |
| 31 | `FENCE_TSO`, `FENCE` |
| 32 | `ECALL`, `MRET`, `SRET`, `EBREAK`, `WFI`, `SFENCE_VMA` |
| 33–35 | `AMO`, `LOADRES`, `STORECON` |
| 36–38 | `MUL`, `DIV`, `REM` |
| 39–41 | `MULW`, `DIVW`, `REMW` |
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- Try a decoder clause, and fall back on the rest. -/
noncomputable def orElseTry (t : SailM (Option instruction)) (rest : SailM instruction) :
    SailM instruction := do
  match (← t) with
  | some r => pure r
  | none => rest

/-- A clause that fails is skipped. -/
theorem run_orElseTry_none {t : SailM (Option instruction)} {rest : SailM instruction} {σ : SState}
    (h : run t σ = .ok (none, σ)) : run (orElseTry t rest) σ = run rest σ := by
  unfold orElseTry; rw [run_bind, h]; rfl

/-- A clause that succeeds gives the result. -/
theorem run_orElseTry_some {t : SailM (Option instruction)} {rest : SailM instruction} {σ : SState}
    {i : instruction} (h : run t σ = .ok (some i, σ)) : run (orElseTry t rest) σ = .ok (i, σ) := by
  unfold orElseTry; rw [run_bind, h]; rfl

open Lean Meta Elab Command in
/-- `peel_decoder n` splits the first `n` clauses off `encdec_backwards`:
it defines `decTry i` for `i < n` and `decRest i` for `i ≤ n`. -/
elab "peel_decoder " n:num : command => liftTermElabM do
  let n := n.getNat
  let ci ← getConstInfo ``encdec_backwards
  let some val := ci.value? | throwError "peel_decoder: encdec_backwards has no value"
  let .forallE _ wordTy restTy _ := ci.type | throwError "peel_decoder: unexpected type"
  let instrTy := mkConst ``instruction
  let tryTy := restTy.replace fun e =>
    if e == instrTy then some (mkApp (mkConst ``Option [Level.zero]) instrTy) else none
  withLocalDeclD `w wordTy fun w => do
    let mut body := val.beta #[w]
    let mut tries : Array Expr := #[]
    for i in [0:n] do
      for _ in [0:16] do
        match body with
        | .letE _ _ v b _ => body := b.instantiate1 v
        | .mdata _ e => body := e
        | _ => break
      unless body.isAppOfArity ``Bind.bind 6 do
        throwError "peel_decoder: clause {i} is not a bind"
      let k := body.getArg! 5
      let rest ← lambdaTelescope k fun xs kb => do
        let some app ← matchMatcherApp? kb | throwError "peel_decoder: clause {i} is not followed by a match"
        unless app.alts.size == 2 do throwError "peel_decoder: clause {i}: expected two alternatives"
        let r ← lambdaTelescope app.alts[1]! fun _ b => pure b
        if xs.any fun x => r.containsFVar x.fvarId! then
          throwError "peel_decoder: clause {i}: the rest depends on the result"
        pure r
      tries := tries.push (body.getArg! 4)
      body := rest
    let restName (i : Nat) : Name := `SailBridge ++ Name.mkSimple s!"decRest{i}"
    let tryName (i : Nat) : Name := `SailBridge ++ Name.mkSimple s!"decTry{i}"
    let add (nm : Name) (ty v : Expr) : MetaM Unit := do
      let v ← mkLambdaFVars #[w] v
      let ty ← mkForallFVars #[w] ty
      addDecl (Declaration.defnDecl (mkDefinitionValEx nm [] ty v .abbrev .safe [nm]))
    add (restName n) restTy body
    for i in [0:n] do
      add (tryName i) tryTy tries[i]!
    for j in [0:n] do
      let i := n - 1 - j
      add (restName i) restTy
        (mkApp2 (mkConst ``orElseTry) (mkApp (mkConst (tryName i)) w) (mkApp (mkConst (restName (i + 1))) w))

set_option maxRecDepth 100000 in
peel_decoder 42

/-- The pieces are the decoder. -/
theorem encdec_backwards_eq (w : BitVec 32) : encdec_backwards w = decRest0 w := rfl

/-- `ext_decode` is the decoder (the model has no extension decoder). -/
theorem ext_decode_eq (w : BitVec 32) : ext_decode w = decRest0 w := rfl

open Lean Elab Command in
/-- Make the clauses and the remainder irreducible, so that unification
does not compare their bodies; `decRest i` for `i < n` stays reducible. -/
elab "seal_decoder " n:num : command => liftCoreM do
  for i in [0:n.getNat] do
    setReducibilityStatus (`SailBridge ++ Name.mkSimple s!"decTry{i}") .irreducible
  setReducibilityStatus (`SailBridge ++ Name.mkSimple s!"decRest{n.getNat}") .irreducible

seal_decoder 42

end SailBridge
