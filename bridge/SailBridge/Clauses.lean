-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Chain
import SailBridge.Decode
import SailBridge.Extensions

/-!
# When a decoder clause fails

For each of the decoder's first 42 clauses (`SailBridge.Chain`),
`decTry k_none` says that the clause fails, leaving the state alone, on a
word that differs from the clause's encoding in one of the fixed fields
it tests: the opcode (`w % 128`), `funct3` (`w / 4096 % 8`), `funct7`
(`w / 2 ^ 25`), or a wider field. The hypothesis is a disjunction of
such differences, in the form `omega` proves from what is known of the
word. The tactic `dec_skip` skips the next clause of the chain with
these lemmas; `dec_clause` evaluates a clause by rewriting.

The lemmas for clauses 2 and 31 to 35, which test several encodings or
further fields, ask for a different opcode only. The `ITYPE` clause (6)
also fails on the `funct3` of the shifts, and the `MUL` clause (36) on
that of the divisions and remainders.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- Evaluate a decoder clause on a word of which fields are known, in the
context or from the lemmas given: the tests of the fields become
arithmetic (`beq_toNat`, `sail_extract_toNat`) that `omega` decides. -/
macro "dec_clause" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [run_zihintpause, reg_matches, run_bind, except_bind_ok,
      run_reg_backwards, beq_toNat, sail_extract_toNat, dec_false, dec_true,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.pow_zero,
      Nat.div_one, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, run_pure, Nat.reduceEqDiff, decide_false, decide_true, $ls,*])

/-- A 7-bit field other than `0110111` and `0010111` is not a `U`-type
opcode. -/
theorem uop_matches_false (x : BitVec 7) (h1 : x.toNat ≠ 55) (h2 : x.toNat ≠ 23) :
    encdec_uop_backwards_matches x = false := by
  unfold encdec_uop_backwards_matches
  split <;> simp_all

/-- `funct3` 1 and 5 are not `ITYPE` operations. -/
theorem iop_matches_false (x : BitVec 3) (h : x.toNat = 1 ∨ x.toNat = 5) :
    encdec_iop_backwards_matches x = false := by
  obtain ⟨⟨n, hn⟩⟩ := x
  simp only [BitVec.toNat_ofFin] at h
  rcases h with rfl | rfl <;> rfl

/-- A 5-bit field other than 0, 1 and 3 is not a prefetch operation. -/
theorem cbop_matches_false (x : BitVec 5) (h : x.toNat ≠ 0 ∧ x.toNat ≠ 1 ∧ x.toNat ≠ 3) :
    encdec_cbop_zicbop_backwards_matches x = false := by
  unfold encdec_cbop_zicbop_backwards_matches
  split <;> simp_all

/-- A 5-bit field outside 2 to 5 is not an `NTL` hint. -/
theorem ntl_matches_false (x : BitVec 5) (h : x.toNat < 2 ∨ 5 < x.toNat) :
    encdec_ntl_backwards_matches x = false := by
  unfold encdec_ntl_backwards_matches
  split <;> simp_all

/-- `funct3` 4 to 7 are not multiplications. -/
theorem mul_op_matches_false (x : BitVec 3) (h : 4 ≤ x.toNat) :
    encdec_mul_op_backwards_matches x = false := by
  obtain ⟨⟨n, hn⟩⟩ := x
  simp only [BitVec.toNat_ofFin] at h
  match n, hn, h with
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, _ => rfl
  | n + 8, hn, _ => exact absurd hn (by omega)

theorem decTry2_none (w : BitVec 32) (σ : SState)
    (h : w.toNat % 128 ≠ 15 ∧ w.toNat % 128 ≠ 23 ∧ w.toNat % 128 ≠ 55) :
    run (decTry2 w) σ = .ok (none, σ) := by
  obtain ⟨b, hb⟩ := run_zicfilp σ
  have hu : encdec_uop_backwards_matches (Sail.BitVec.extractLsb w 6 0) = false := by
    apply uop_matches_false <;> rw [sail_extract_toNat] <;> simp <;> omega
  dec_clause [decTry2, hb, hu]

theorem decTry0_none (w : BitVec 32) (σ : SState)
    (h : w.toNat % 32768 ≠ 24595 ∨ (w.toNat / 1048576 % 32 ≠ 0 ∧ w.toNat / 1048576 % 32 ≠ 1 ∧
      w.toNat / 1048576 % 32 ≠ 3)) :
    run (decTry0 w) σ = .ok (none, σ) := by
  rcases h with h | h
  · dec_clause [decTry0]
  · have hm := cbop_matches_false (Sail.BitVec.extractLsb w 24 20) (by rw [sail_extract_toNat]; simpa using h)
    dec_clause [decTry0, hm]

theorem decTry1_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat % 1048576 ≠ 51 ∨
      w.toNat / 1048576 % 32 < 2 ∨ 5 < w.toNat / 1048576 % 32) :
    run (decTry1 w) σ = .ok (none, σ) := by
  rcases h with h | h | h
  · dec_clause [decTry1]
  · dec_clause [decTry1]
  · have hm : encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) = false := by
      apply ntl_matches_false; rw [sail_extract_toNat]; simpa using h
    dec_clause [decTry1, hm]

theorem decTry3_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 111) :
    run (decTry3 w) σ = .ok (none, σ) := by
  dec_clause [decTry3]

theorem decTry4_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 103) :
    run (decTry4 w) σ = .ok (none, σ) := by
  rcases h with h | h <;>
    dec_clause [decTry4]

theorem decTry5_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 99) :
    run (decTry5 w) σ = .ok (none, σ) := by
  dec_clause [decTry5]

/-- The `ITYPE` clause fails on another opcode, and on the `funct3` of the
shifts (1 and 5), which are clauses of their own. -/
theorem decTry6_none (w : BitVec 32) (σ : SState)
    (h : w.toNat % 128 ≠ 19 ∨ w.toNat / 4096 % 8 = 1 ∨ w.toNat / 4096 % 8 = 5) :
    run (decTry6 w) σ = .ok (none, σ) := by
  rcases h with h | h
  · dec_clause [decTry6]
  · have hm : encdec_iop_backwards_matches (Sail.BitVec.extractLsb w 14 12) = false := by
      apply iop_matches_false; rw [sail_extract_toNat]; simpa using h
    dec_clause [decTry6, hm]

theorem decTry7_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 67108864 % 64 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 1 ∨ w.toNat % 128 ≠ 19) :
    run (decTry7 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry7]

theorem decTry8_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 67108864 % 64 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 19) :
    run (decTry8 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry8]

theorem decTry9_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 67108864 % 64 ≠ 16 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 19) :
    run (decTry9 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry9]

theorem decTry10_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 51) :
    run (decTry10 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry10]

theorem decTry11_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 2 ∨ w.toNat % 128 ≠ 51) :
    run (decTry11 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry11]

theorem decTry12_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 3 ∨ w.toNat % 128 ≠ 51) :
    run (decTry12 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry12]

theorem decTry13_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 7 ∨ w.toNat % 128 ≠ 51) :
    run (decTry13 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry13]

theorem decTry14_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 6 ∨ w.toNat % 128 ≠ 51) :
    run (decTry14 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry14]

theorem decTry15_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 4 ∨ w.toNat % 128 ≠ 51) :
    run (decTry15 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry15]

theorem decTry16_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 1 ∨ w.toNat % 128 ≠ 51) :
    run (decTry16 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry16]

theorem decTry17_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 51) :
    run (decTry17 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry17]

theorem decTry18_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 32 ∨ w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 51) :
    run (decTry18 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry18]

theorem decTry19_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 32 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 51) :
    run (decTry19 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry19]

theorem decTry20_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 3) :
    run (decTry20 w) σ = .ok (none, σ) := by
  dec_clause [decTry20]

theorem decTry21_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 16384 % 2 ≠ 0 ∨ w.toNat % 128 ≠ 35) :
    run (decTry21 w) σ = .ok (none, σ) := by
  rcases h with h | h <;>
    dec_clause [decTry21]

theorem decTry22_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 27) :
    run (decTry22 w) σ = .ok (none, σ) := by
  rcases h with h | h <;>
    dec_clause [decTry22]

theorem decTry23_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 59) :
    run (decTry23 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry23]

theorem decTry24_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 32 ∨ w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 59) :
    run (decTry24 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry24]

theorem decTry25_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 1 ∨ w.toNat % 128 ≠ 59) :
    run (decTry25 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry25]

theorem decTry26_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 59) :
    run (decTry26 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry26]

theorem decTry27_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 32 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 59) :
    run (decTry27 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry27]

theorem decTry28_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 1 ∨ w.toNat % 128 ≠ 27) :
    run (decTry28 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry28]

theorem decTry29_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 0 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 27) :
    run (decTry29 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry29]

theorem decTry30_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 32 ∨ w.toNat / 4096 % 8 ≠ 5 ∨ w.toNat % 128 ≠ 27) :
    run (decTry30 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry30]

theorem decTry31_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 15) :
    run (decTry31 w) σ = .ok (none, σ) := by
  dec_clause [decTry31]

theorem decTry32_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 115) :
    run (decTry32 w) σ = .ok (none, σ) := by
  dec_clause [decTry32]

theorem decTry33_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 47) :
    run (decTry33 w) σ = .ok (none, σ) := by
  dec_clause [decTry33]

theorem decTry34_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 47) :
    run (decTry34 w) σ = .ok (none, σ) := by
  dec_clause [decTry34]

theorem decTry35_none (w : BitVec 32) (σ : SState) (h : w.toNat % 128 ≠ 47) :
    run (decTry35 w) σ = .ok (none, σ) := by
  dec_clause [decTry35]

/-- The `MUL` clause fails on another opcode or `funct7`, and on the
`funct3` of the divisions and remainders (4 to 7), which are clauses of
their own. -/
theorem decTry36_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 1 ∨ w.toNat % 128 ≠ 51 ∨ 4 ≤ w.toNat / 4096 % 8) :
    run (decTry36 w) σ = .ok (none, σ) := by
  rcases h with h | h | h
  · dec_clause [decTry36]
  · dec_clause [decTry36]
  · have hm : encdec_mul_op_backwards_matches (Sail.BitVec.extractLsb w 14 12) = false := by
      apply mul_op_matches_false; rw [sail_extract_toNat]; simpa using h
    dec_clause [decTry36, hm]

theorem decTry37_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 1 ∨ w.toNat / 8192 % 4 ≠ 2 ∨ w.toNat % 128 ≠ 51) :
    run (decTry37 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry37]

theorem decTry38_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 1 ∨ w.toNat / 8192 % 4 ≠ 3 ∨ w.toNat % 128 ≠ 51) :
    run (decTry38 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry38]

theorem decTry39_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 1 ∨ w.toNat / 4096 % 8 ≠ 0 ∨ w.toNat % 128 ≠ 59) :
    run (decTry39 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry39]

theorem decTry40_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 1 ∨ w.toNat / 8192 % 4 ≠ 2 ∨ w.toNat % 128 ≠ 59) :
    run (decTry40 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry40]

theorem decTry41_none (w : BitVec 32) (σ : SState)
    (h : w.toNat / 33554432 % 128 ≠ 1 ∨ w.toNat / 8192 % 4 ≠ 3 ∨ w.toNat % 128 ≠ 59) :
    run (decTry41 w) σ = .ok (none, σ) := by
  rcases h with h | h | h <;>
    dec_clause [decTry41]

open Lean Elab Tactic Meta in
/-- Skip the next clause of the decoder chain: the goal
`run (decRest k w) σ = r` becomes `run (decRest (k+1) w) σ = r`, if
`omega` proves from the context that clause `k` fails on `w`
(`decTry k_none`). -/
elab "dec_skip" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  let some (_, lhs, _) := t.eq? | throwError "dec_skip: the goal is not an equation"
  unless lhs.isAppOfArity ``run 3 do throwError "dec_skip: the goal is not about `run`"
  let some n := (lhs.getArg! 1).getAppFn.constName? | throwError "dec_skip: no decoder chain"
  let str := n.getString!
  unless str.startsWith "decRest" do throwError "dec_skip: no decoder chain"
  let lemma := mkIdent (`SailBridge ++ Name.mkSimple s!"decTry{str.drop 7}_none")
  evalTactic (← `(tactic| refine (run_orElseTry_none ($lemma _ _ (by omega))).trans ?_))

end SailBridge
