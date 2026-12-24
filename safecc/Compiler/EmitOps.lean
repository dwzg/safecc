-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitLi

/-!
# Pass 10, emit: operations

The register-register and register-immediate instructions compute what
`Sel.AluOp.eval` does on `X`-bit words (`rop_eval`, `iop_eval`), and so do
the expansions of `alui` (`aluImm_spec`) and of `ext` (`extend_spec`).
-/

namespace safecc.Compiler.EmitProof

open Rv (Instr Reg State Config trunc asSigned ROp IOp)
open Sel (ofInt sgn AluOp)
open Emit (liGo li rop iop aluImm extend zero t4)
open SelSim (ofInt_cast ofInt_lt ofInt_ofNat ofInt_ofNat')

theorem trunc_natCast (X n : Nat) : trunc X (n : Int) = n % 2 ^ X := ofInt_ofNat' X n

theorem asSigned_of_min {X a : Nat} (hX : 0 < X)
    (h : asSigned X a = -(2 : Int) ^ (X - 1)) : a = 2 ^ (X - 1) := by
  have hp := two_pow_pred hX
  have hq : ((2 ^ (X - 1) : Nat) : Int) = (2 : Int) ^ (X - 1) := by simp
  unfold asSigned at h
  split at h <;> omega

theorem ofInt_two_pow_pred {X : Nat} (hX : 0 < X) : ofInt X ((2 : Int) ^ (X - 1)) = 2 ^ (X - 1) := by
  rw [show (2 : Int) ^ (X - 1) = ((2 ^ (X - 1) : Nat) : Int) by simp]
  exact ofInt_ofNat (Nat.pow_lt_pow_right (by decide) (by omega))

/-- A register-register instruction computes the operation. -/
theorem rop_eval {X a b : Nat} (hX : 0 < X) (ha : a < 2 ^ X) (hb : b < 2 ^ X) (o : AluOp) :
    ROp.eval X (rop o) a b = o.eval X a b := by
  have sa := asSigned_eq_sgn hX ha
  have sb := asSigned_eq_sgn hX hb
  cases o
  case add =>
    show trunc X ((a : Int) + b) = (a + b) % 2 ^ X
    rw [show ((a : Int) + b) = ((a + b : Nat) : Int) by push_cast; rfl, trunc_natCast]
  case sub => rfl
  case mul =>
    show trunc X ((a : Int) * b) = (a * b) % 2 ^ X
    rw [show ((a : Int) * b) = ((a * b : Nat) : Int) by push_cast; rfl, trunc_natCast]
  case div =>
    simp only [rop, ROp.eval, AluOp.eval]
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte]
    · simp only [hb0, ↓reduceIte]
      split
      · next h =>
        obtain ⟨h1, h2⟩ := h
        have := asSigned_of_min hX h1
        rw [← sa, ← sb, h1, h2, Int.tdiv_neg, Int.tdiv_one, Int.neg_neg, ofInt_two_pow_pred hX, this]
      · rw [sa, sb]; rfl
  case divu => rfl
  case rem =>
    simp only [rop, ROp.eval, AluOp.eval]
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte]
    · simp only [hb0, ↓reduceIte]
      split
      · next h =>
        obtain ⟨_, h2⟩ := h
        rw [← sa, ← sb, h2, Int.tmod_neg, Int.tmod_one]; rfl
      · rw [sa, sb]; rfl
  case remu => rfl
  case sll =>
    show trunc X ((a : Int) * 2 ^ (b % X)) = (a <<< (b % X)) % 2 ^ X
    rw [Nat.shiftLeft_eq, show ((a : Int) * 2 ^ (b % X)) = ((a * 2 ^ (b % X) : Nat) : Int) by
      push_cast; rfl, trunc_natCast]
  case srl =>
    show a / 2 ^ (b % X) = a >>> (b % X)
    rw [Nat.shiftRight_eq_div_pow]
  case sra =>
    show trunc X (asSigned X a >>> (b % X)) = ofInt X (sgn X a >>> (b % X))
    rw [sa]; rfl
  case slt =>
    show (if asSigned X a < asSigned X b then 1 else 0) = if sgn X a < sgn X b then 1 else 0
    rw [sa, sb]
  case sltu => rfl
  case and => rfl
  case or => rfl
  case xor => rfl

/-- A small immediate stands for itself as a signed word. -/
theorem sgn_ofInt_small {X : Nat} (hX : 12 ≤ X) {imm : Int} (h : Rv.fits 12 imm = true) :
    sgn X (ofInt X imm) = imm := by
  unfold Rv.fits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hp := two_pow_pred (show 0 < X by omega)
  have h12 : (2 : Int) ^ 11 ≤ 2 ^ (X - 1) := SelSim.ipow_le (by omega)
  have h11 : (2 : Int) ^ (12 - 1) = 2048 := by decide
  rw [h11] at h
  have h12' : (2048 : Int) ≤ 2 ^ (X - 1) := by simpa using h12
  unfold sgn Int.bmod
  rw [ofInt_cast]
  simp only [Int.natCast_pow, Int.cast_ofNat_Int, Int.emod_emod]
  have h2 : ((2 : Int) ^ X + 1) / 2 = 2 ^ (X - 1) := by omega
  rw [h2]
  by_cases h0 : 0 ≤ imm
  · rw [Int.emod_eq_of_lt h0 (by omega)]
    simp only [show imm < 2 ^ (X - 1) by omega, ↓reduceIte]
  · have : imm % 2 ^ X = imm + 2 ^ X := by
      rw [show imm = (imm + 2 ^ X) + (-1) * 2 ^ X by rw [Int.neg_one_mul]; omega,
        Int.add_mul_emod_self_right]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rw [Int.neg_one_mul]; omega
    rw [this]
    simp only [show ¬(imm + 2 ^ X < 2 ^ (X - 1)) by omega, ↓reduceIte]
    omega

theorem shift_imm {X : Nat} {imm : Int} (h0 : 0 ≤ imm) (hX : imm < X) :
    ofInt X imm % X = imm.toNat ∧ (imm.toNat : Int) = imm := by
  have ht : (imm.toNat : Int) = imm := Int.toNat_of_nonneg h0
  have hlt : imm.toNat < X := by omega
  have hlt2 : imm.toNat < 2 ^ X := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt (Nat.lt_two_pow_self))
  have e : ofInt X imm = imm.toNat :=
    calc ofInt X imm = ofInt X (imm.toNat : Int) := by rw [ht]
      _ = imm.toNat := ofInt_ofNat hlt2
  exact ⟨by rw [e, Nat.mod_eq_of_lt hlt], ht⟩

/-- A register-immediate instruction computes the operation with the
immediate as an `X`-bit word, when the instruction takes it as it is. -/
theorem iop_eval {X a : Nat} (hX : 12 ≤ X) (ha : a < 2 ^ X) {o : AluOp} {io : IOp} {imm : Int}
    (h : iop X o imm = some io)
    (hf : Rv.fits 12 imm = true ∨ io = .slli ∨ io = .srli ∨ io = .srai) :
    IOp.eval X io a imm = o.eval X a (ofInt X imm) := by
  cases o <;> simp only [iop, Option.some.injEq, reduceCtorEq] at h
  · subst h
    simp only [IOp.eval, AluOp.eval]
    rw [← trunc_natCast, trunc_eq, trunc_eq]
    apply SelSim.ofInt_eq_of_cong
    push_cast
    exact SelSim.Cong.add (SelSim.Cong.refl X _) (SelSim.cong_ofInt X imm).symm
  · split at h
    · next hr =>
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := shift_imm (X := X) hr.1 hr.2
      simp only [IOp.eval, AluOp.eval, h1, Nat.shiftLeft_eq]
      rw [show ((a : Int) * 2 ^ imm.toNat) = ((a * 2 ^ imm.toNat : Nat) : Int) by push_cast; rfl,
        trunc_natCast]
    · cases h
  · split at h
    · next hr =>
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := shift_imm (X := X) hr.1 hr.2
      simp only [IOp.eval, AluOp.eval, h1, Nat.shiftRight_eq_div_pow]
    · cases h
  · split at h
    · next hr =>
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := shift_imm (X := X) hr.1 hr.2
      simp only [IOp.eval, AluOp.eval, h1]
      rw [asSigned_eq_sgn (by omega) ha]; rfl
    · cases h
  · subst h
    have hf' : Rv.fits 12 imm = true := by simpa using hf
    simp only [IOp.eval, AluOp.eval]
    rw [asSigned_eq_sgn (by omega) ha, sgn_ofInt_small hX hf']
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl

section Exec

variable (cfg : Config)

theorem set_get_self (s : State) {r : Reg} (hr : r ≠ 0) : s.set r (s.get r) = s := by
  unfold State.set State.get
  simp only [hr, ↓reduceIte]
  congr 1
  funext r'
  by_cases h : r' = r <;> simp [h]

theorem mvTo_simple (d a : Reg) : ∀ i ∈ Emit.mvTo d a, simple i = true := by
  unfold Emit.mvTo; split <;> simp [simple]

theorem mvTo_noMem (d a : Reg) : ∀ i ∈ Emit.mvTo d a, isMem i = false := by
  unfold Emit.mvTo; split <;> simp [isMem]

/-- `mvTo` puts `a` in `d`. -/
theorem mvTo_spec (s : State) {d a : Reg} (hd : d ≠ 0) (ha : s.get a < 2 ^ cfg.xlen) :
    (Emit.mvTo d a).foldl (sexec cfg) s = s.set d (s.get a) := by
  unfold Emit.mvTo
  split
  · next h => subst h; exact (set_get_self s hd).symm
  · simp only [List.foldl_cons, List.foldl_nil, sexec, Rv.IOp.eval, Int.add_zero]
    rw [trunc_natCast, Nat.mod_eq_of_lt ha]

theorem aluImm_simple (X : Nat) (o : AluOp) (d a : Reg) (imm : Int) :
    ∀ i ∈ aluImm X o d a imm, simple i = true := by
  unfold aluImm
  have hl := li_simple X t4 (ofInt X imm)
  split
  · simp
  split
  · split
    · simp [simple]
    · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hl i hi
      · rfl
  · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact hl i hi
    · rfl

theorem aluImm_noMem (X : Nat) (o : AluOp) (d a : Reg) (imm : Int) :
    ∀ i ∈ aluImm X o d a imm, isMem i = false := by
  unfold aluImm
  have hl := li_noMem X t4 (ofInt X imm)
  split
  · simp
  split
  · split
    · simp [isMem]
    · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hl i hi
      · rfl
  · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact hl i hi
    · rfl

theorem addSp_noMem (X : Nat) (n : Int) : ∀ i ∈ Emit.addSp X n, isMem i = false :=
  aluImm_noMem _ _ _ _ _

theorem t4_ne_zero : t4 ≠ 0 := by decide

/-- `alui` puts the operation's result in `d`, and may change `t4`. -/
theorem aluImm_spec (hX : 12 ≤ cfg.xlen) (o : AluOp) {d a : Reg} (hd : d ≠ 0) (ha : a ≠ t4)
    (imm : Int) (s : State) (hav : s.get a < 2 ^ cfg.xlen) :
    ∃ v, (aluImm cfg.xlen o d a imm).foldl (sexec cfg) s =
      (s.set t4 v).set d (o.eval cfg.xlen (s.get a) (ofInt cfg.xlen imm)) := by
  have hrr : ∀ s : State, s.get a < 2 ^ cfg.xlen →
      (li cfg.xlen t4 (ofInt cfg.xlen imm) ++ [Instr.op (rop o) d a t4]).foldl (sexec cfg) s =
        (s.set t4 (ofInt cfg.xlen imm)).set d (o.eval cfg.xlen (s.get a) (ofInt cfg.xlen imm)) := by
    intro s hav
    rw [List.foldl_append, li_spec cfg t4_ne_zero, List.foldl_cons, List.foldl_nil]
    simp only [sexec]
    rw [St.get_set_ne ha, St.get_set_same t4_ne_zero, Nat.mod_eq_of_lt (ofInt_lt _ _),
      rop_eval (by omega) hav (ofInt_lt _ _)]
  unfold aluImm
  split
  · next h =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨s.get t4, ?_⟩
    rw [set_get_self s t4_ne_zero]
    have e : AluOp.eval cfg.xlen .add (s.get d) (ofInt cfg.xlen 0) = s.get d := by
      have h0 : ofInt cfg.xlen 0 = 0 := by simp [ofInt]
      show (s.get d + ofInt cfg.xlen 0) % 2 ^ cfg.xlen = _
      rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hav]
    rw [e]
    exact (set_get_self s hd).symm
  split
  · next io hio =>
    split
    · next hf =>
      refine ⟨s.get t4, ?_⟩
      rw [set_get_self s t4_ne_zero]
      simp only [List.foldl_cons, List.foldl_nil, sexec]
      rw [iop_eval hX hav hio]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
      rcases hf with ((hf | hf) | hf) | hf
      · exact Or.inl hf
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr (Or.inl hf))
      · exact Or.inr (Or.inr (Or.inr hf))
    · exact ⟨_, hrr s hav⟩
  · exact ⟨_, hrr s hav⟩

/-- The low `w` bits of an `X`-bit word, moved to the top and back. -/
theorem shift_back {X w a : Nat} (hw : 0 < w) (hwX : w < X) :
    trunc X ((a : Int) * 2 ^ (X - w)) = (a % 2 ^ w) * 2 ^ (X - w) ∧
    (trunc X ((a : Int) * 2 ^ (X - w))) / 2 ^ (X - w) = a % 2 ^ w ∧
    trunc X (asSigned X (trunc X ((a : Int) * 2 ^ (X - w))) >>> (X - w)) =
      ofInt X (Int.bmod a (2 ^ w)) := by
  have hc : 0 < 2 ^ (X - w) := Nat.two_pow_pos _
  have hXw : 2 ^ X = 2 ^ w * 2 ^ (X - w) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : trunc X ((a : Int) * 2 ^ (X - w)) = (a % 2 ^ w) * 2 ^ (X - w) := by
    rw [show ((a : Int) * 2 ^ (X - w)) = ((a * 2 ^ (X - w) : Nat) : Int) by push_cast; rfl,
      trunc_natCast, hXw, Nat.mul_mod_mul_right]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, Nat.mul_div_cancel _ hc]
  · rw [h1]
    -- the signed value of the shifted word is the signed low part, shifted
    have hm : a % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hw1 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hX1 : 2 ^ (X - 1) = 2 ^ (w - 1) * 2 ^ (X - w) := by rw [← Nat.pow_add]; congr 1; omega
    have hs : asSigned X ((a % 2 ^ w) * 2 ^ (X - w)) = asSigned w (a % 2 ^ w) * 2 ^ (X - w) := by
      unfold asSigned
      have e : ((a % 2 ^ w) * 2 ^ (X - w) < 2 ^ (X - 1)) ↔ (a % 2 ^ w < 2 ^ (w - 1)) := by
        rw [hX1]; exact Nat.mul_lt_mul_right hc
      by_cases h : a % 2 ^ w < 2 ^ (w - 1)
      · simp only [e.2 h, h, ↓reduceIte]; push_cast; rfl
      · simp only [show ¬((a % 2 ^ w) * 2 ^ (X - w) < 2 ^ (X - 1)) from fun h' => h (e.1 h'), h,
          ↓reduceIte]
        have hXw' : (2 : Int) ^ X = 2 ^ w * 2 ^ (X - w) := by exact_mod_cast hXw
        rw [hXw']; push_cast; rw [Int.sub_mul]
    have hc' : ((2 ^ (X - w) : Nat) : Int) = (2 : Int) ^ (X - w) := by push_cast; rfl
    rw [hs, Int.shiftRight_eq_div_pow, hc',
      Int.mul_ediv_cancel _ (by have := @Int.pow_pos 2 (X - w) (by decide); omega)]
    rw [asSigned_eq_sgn hw hm]
    unfold sgn
    rw [show ((a % 2 ^ w : Nat) : Int) = (a : Int) % ((2 ^ w : Nat) : Int) by push_cast; rfl,
      Int.emod_bmod]
    rfl

theorem extend_simple (X : Nat) (d a : Reg) (sg : Bool) (w : Nat) :
    ∀ i ∈ extend X d a sg w, simple i = true := by
  unfold extend
  split
  · simp [simple]
  · split
    · exact mvTo_simple _ _
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> rfl

theorem extend_noMem (X : Nat) (d a : Reg) (sg : Bool) (w : Nat) :
    ∀ i ∈ extend X d a sg w, isMem i = false := by
  unfold extend
  split
  · simp [isMem]
  · split
    · exact mvTo_noMem _ _
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> rfl

/-- `ext` puts the low `w` bits of `a`, extended, in `d`. -/
theorem extend_spec {d a : Reg} (hd : d ≠ 0) (sg : Bool) (w : Nat) (s : State)
    (hav : s.get a < 2 ^ cfg.xlen) :
    (extend cfg.xlen d a sg w).foldl (sexec cfg) s =
      s.set d (if sg then ofInt cfg.xlen (Int.bmod (s.get a) (2 ^ w)) else s.get a % 2 ^ w) := by
  unfold extend
  split
  · next hw =>
    subst hw
    simp only [List.foldl_cons, List.foldl_nil, sexec_addi_zero]
    cases sg <;> simp [Int.bmod_one, Nat.mod_one] <;> rfl
  · next hw0 =>
    split
    · next hwX =>
      rw [mvTo_spec cfg s hd hav]
      congr 1
      have hle : 2 ^ cfg.xlen ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwX
      cases sg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
      · simp only [↓reduceIte]
        symm
        rw [← trunc_eq]
        conv => rhs; rw [← trunc_nat hav]
        rw [trunc_eq, trunc_eq]
        apply SelSim.ofInt_eq_of_cong
        unfold SelSim.Cong
        have hd : (2 : Int) ^ cfg.xlen ∣ ((2 ^ w : Nat) : Int) := by
          push_cast; exact SelSim.two_pow_dvd hwX
        rw [← Int.emod_emod_of_dvd _ hd, Int.bmod_emod, Int.emod_emod_of_dvd _ hd]
    · next hwX =>
      obtain ⟨h1, h2, h3⟩ := shift_back (X := cfg.xlen) (w := w) (a := s.get a) (Nat.pos_of_ne_zero hw0) (by omega)
      simp only [List.foldl_cons, List.foldl_nil, sexec, Rv.IOp.eval]
      rw [St.get_set_same hd, St.set_set_same]
      congr 1
      have ht : ((cfg.xlen - w : Nat) : Int).toNat = cfg.xlen - w := rfl
      cases sg
      · simp only [Bool.false_eq_true, ↓reduceIte, ht]
        exact h2
      · simp only [↓reduceIte, ht]
        exact h3

end Exec

end safecc.Compiler.EmitProof
