-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Loop
import safecc.Front.Sem.Order

/-!
# An invariant of a loop that never ends

The theorem on a program that runs forever (`runFile_loop_spec`) asks for a memory after every number of turns. No computation shows that there
is one; an invariant does. The proof of the program names a property `Inv` of the memory at the head of the loop, and shows that one turn from any
memory with it completes and gives a memory with it.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable {dm : DataModel}

/-- If one turn from every memory with the property `Inv` completes and keeps it, there is a memory after every number of turns. -/
theorem Turns.of_inv {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {Inv : Mem → Prop}
    (turn : ∀ m, Inv m → ∃ m', Turns dm σ c st b 1 m m' ∧ Inv m') :
    ∀ (n : Nat) (m : Mem), Inv m → ∃ m', Turns dm σ c st b n m m' ∧ Inv m'
  | 0, m, h => ⟨m, .zero, h⟩
  | n + 1, m, h => by
    obtain ⟨m1, h1, h2⟩ := turn m h
    obtain ⟨m', h3, h4⟩ := Turns.of_inv turn n m1 h2
    cases h1 with
    | next a b c d e f =>
      cases f
      exact ⟨m', .next a b c d e h3, h4⟩

/-- **A program whose loop has an invariant makes every number of turns** (`LProg.Reaches`). `start` says how the program comes to the loop:
where the loop makes `n` turns from the memory `m0`, the program makes `n` turns from its start; `h0`, that `m0` has the property `Inv`;
and `turn`, that one turn from a memory with it completes and keeps it. -/
theorem LProg.reaches_of_inv {P : LProg} {m m0 : Mem} {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} (Inv : Mem → Prop)
    (start : ∀ n m', Turns dm σ c st b n m0 m' → P.Reaches dm m n m') (h0 : Inv m0)
    (turn : ∀ m, Inv m → ∃ m', Turns dm σ c st b 1 m m' ∧ Inv m') (n : Nat) : ∃ m', P.Reaches dm m n m' := by
  obtain ⟨m', h, -⟩ := Turns.of_inv turn n m0 h0
  exact ⟨m', start n m' h⟩

/-! ## An integer object that the loop reads and writes -/

/-- The object of the integer type `k` at `p` holds the value `x`, and can be read and written (§6.2.4p2, §6.7.3p6). -/
structure IntObj (dm : DataModel) (m : Mem) (k : IntKind) (p : Pointer) (x : Int) : Prop where
  wf : m.WF
  place : ∃ id off a, m.check p (dm.sizeOf k) (dm.sizeOf k) = .ok (id, off) ∧ m.allocs[id]? = some a ∧ a.readOnly = false
  value : readInt dm m k p = .ok x

/-- A value stored in the object is what it holds then (§6.5.16.1p2). -/
theorem IntObj.store {m : Mem} {k : IntKind} {p : Pointer} {x y : Int} (h : IntObj dm m k p x) (hk : k ≠ .bool)
    (hw : 0 < dm.width k) (hy : dm.inRange k y) : ∃ m', writeInt dm m k p y = .ok m' ∧ IntObj dm m' k p y := by
  obtain ⟨id, off, a, h1, h2, h3⟩ := h.place
  have hl : (Mem.encodeInt (dm.sizeOf k) y).length = dm.sizeOf k := by simp [Mem.encodeInt, Mem.leBytes_length]
  obtain ⟨m', hm⟩ : ∃ m', writeInt dm m k p y = .ok m' := by
    refine ⟨{ m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off (Mem.encodeInt (dm.sizeOf k) y) } }, ?_⟩
    unfold writeInt Mem.storeBytes
    rw [hl]
    simp only [h1, h2, h3, bind, Except.bind, Bool.false_eq_true, ite_false]
  refine ⟨m', hm, writeInt_wf h.wf hm, ?_, ?_⟩
  · obtain ⟨id', off', a', h4, h5, h6, h7⟩ := storeBytes_ok hm
    rw [hl, h1] at h4
    cases h4
    rw [h2] at h5
    cases h5
    refine ⟨id, off, { a with bytes := Mem.writeAt a.bytes off (Mem.encodeInt (dm.sizeOf k) y) }, ?_, ?_, h3⟩
    · rw [check_store hm]; exact h1
    · rw [h7]
      simp [(List.getElem?_eq_some_iff.1 h2).1]
  · have h4 := Mem.load_store_same h.wf hm
    rw [hl] at h4
    unfold readInt
    rw [h4]
    exact Mem.decodeInt_encodeInt dm k y hk hw hy

end safecc.Front.Sem
