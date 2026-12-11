-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitSeq

/-!
# Pass 10, emit: constants and operations

What the expansions of `li`, `alu` and `alui` compute on the machine
model, against `Sel.AluOp.eval`, which the stack-pointer machine uses.
-/

namespace safecc.Compiler.EmitProof

open Rv (Instr Reg State Config trunc asSigned ROp IOp)
open Sel (ofInt sgn AluOp)
open Emit (liGo li rop iop aluImm zero t4)

/-! ## Signed words -/

theorem two_pow_pred {X : Nat} (hX : 0 < X) : (2 : Int) ^ X = 2 * 2 ^ (X - 1) := by
  rw [← Int.pow_succ', Nat.sub_add_cancel hX]

theorem asSigned_eq_sgn {X n : Nat} (hX : 0 < X) (hn : n < 2 ^ X) : asSigned X n = sgn X n := by
  unfold asSigned sgn Int.bmod
  have hp := two_pow_pred hX
  have hn' : (n : Int) < 2 ^ X := by exact_mod_cast hn
  simp only [Int.natCast_pow, Int.cast_ofNat_Int]
  rw [Int.emod_eq_of_lt (by omega) hn']
  have h2 : ((2 : Int) ^ X + 1) / 2 = 2 ^ (X - 1) := by omega
  rw [h2]
  have : (n < 2 ^ (X - 1)) ↔ ((n : Int) < 2 ^ (X - 1)) := by
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  by_cases h : n < 2 ^ (X - 1)
  · simp [h, this.1 h]
  · simp [h, show ¬((n : Int) < 2 ^ (X - 1)) from fun h' => h (this.2 h')]

theorem trunc_asSigned {X n : Nat} (hn : n < 2 ^ X) : trunc X (asSigned X n) = n := by
  unfold asSigned
  split
  · exact trunc_nat hn
  · unfold trunc
    have hn' : (n : Int) < 2 ^ X := by exact_mod_cast hn
    have hp : (0 : Int) < 2 ^ X := Int.pow_pos (by decide)
    rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod,
      Int.emod_eq_of_lt (by omega) hn']
    rfl

/-! ## Constants -/

/-- The low 12 bits and the rest. -/
theorem lo_hi (v : Int) : (v - Int.bmod v 4096) / 4096 * 4096 + Int.bmod v 4096 = v := by
  have hd : (4096 : Int) ∣ v - Int.bmod v 4096 := by
    apply Int.dvd_of_emod_eq_zero
    have h : v.bmod 4096 % 4096 = v % 4096 := @Int.bmod_emod v 4096
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  rw [Int.ediv_mul_cancel hd]
  omega

theorem liGo_simple (d : Reg) : ∀ (k : Nat) (v : Int), ∀ i ∈ liGo d k v, simple i = true
  | 0, v => by simp [liGo, simple]
  | k + 1, v => by
    unfold liGo
    split
    · simp [simple]
    · simp only
      split
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · rfl
        · split at hi <;> simp_all [simple]
      · intro i hi
        simp only [List.mem_append, List.mem_cons] at hi
        rcases hi with hi | rfl | hi
        · exact liGo_simple d k _ i hi
        · rfl
        · split at hi <;> simp_all [simple]

theorem liGo_noStore (d : Reg) : ∀ (k : Nat) (v : Int), ∀ i ∈ liGo d k v, isStore i = false
  | 0, v => by simp [liGo, isStore]
  | k + 1, v => by
    unfold liGo
    split
    · simp [isStore]
    · simp only
      split
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · rfl
        · split at hi <;> simp_all [isStore]
      · intro i hi
        simp only [List.mem_append, List.mem_cons] at hi
        rcases hi with hi | rfl | hi
        · exact liGo_noStore d k _ i hi
        · rfl
        · split at hi <;> simp_all [isStore]

section Exec

variable (cfg : Config)

theorem sexec_addi_zero (s : State) (d : Reg) (v : Int) :
    sexec cfg s (.opimm .addi d zero v) = s.set d (trunc cfg.xlen v) := by
  simp [sexec, Rv.IOp.eval, Emit.zero, St.get_zero]

/-- The low part added to a register that holds `hi`. -/
theorem low_spec {d : Reg} (hd : d ≠ 0) (s : State) (a lo : Int) :
    (if lo = 0 then [] else [Instr.opimm .addi d d lo]).foldl (sexec cfg)
      (s.set d (trunc cfg.xlen a)) = s.set d (trunc cfg.xlen (a + lo)) := by
  split
  · simp_all
  · simp only [List.foldl_cons, List.foldl_nil, sexec, Rv.IOp.eval]
    rw [St.get_set_same hd, St.set_set_same, trunc_add_trunc]

theorem liGo_spec {d : Reg} (hd : d ≠ 0) : ∀ (k : Nat) (v : Int) (s : State),
    (liGo d k v).foldl (sexec cfg) s = s.set d (trunc cfg.xlen v)
  | 0, v, s => by simp [liGo, sexec_addi_zero]
  | k + 1, v, s => by
    unfold liGo
    split
    · simp [sexec_addi_zero]
    · simp only
      have hv := lo_hi v
      split
      · simp only [List.foldl_cons]
        rw [show sexec cfg s (.lui d ((v - Int.bmod v 4096) / 4096)) =
          s.set d (trunc cfg.xlen ((v - Int.bmod v 4096) / 4096 * 4096)) from rfl,
          low_spec cfg hd, hv]
      · rw [List.foldl_append, liGo_spec hd k, List.foldl_cons]
        rw [show sexec cfg (s.set d (trunc cfg.xlen ((v - Int.bmod v 4096) / 4096)))
            (.opimm .slli d d 12) =
          s.set d (trunc cfg.xlen ((v - Int.bmod v 4096) / 4096 * 4096)) by
            simp only [sexec, Rv.IOp.eval]
            rw [St.get_set_same hd, St.set_set_same]
            rw [show ((12 : Int).toNat) = 12 from rfl, trunc_mul_trunc]
            rfl]
        rw [low_spec cfg hd, hv]

theorem li_simple (X : Nat) (d : Reg) (n : Nat) : ∀ i ∈ li X d n, simple i = true :=
  liGo_simple d 6 _

theorem li_noStore (X : Nat) (d : Reg) (n : Nat) : ∀ i ∈ li X d n, isStore i = false :=
  liGo_noStore d 6 _

/-- `li` puts the word in its register. -/
theorem li_spec {d : Reg} (hd : d ≠ 0) (n : Nat) (s : State) :
    (li cfg.xlen d n).foldl (sexec cfg) s = s.set d (n % 2 ^ cfg.xlen) := by
  unfold li
  rw [liGo_spec cfg hd, trunc_asSigned (Nat.mod_lt _ (Nat.two_pow_pos _))]

end Exec

end safecc.Compiler.EmitProof
