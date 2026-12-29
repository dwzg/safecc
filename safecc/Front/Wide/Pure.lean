-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Kinds
import safecc.C.InterpMono

/-!
# Expressions without side effects

An expression with `pureE` leaves the memory as it is (`pure_mem`), so the
lowered program may evaluate it more than once, or later than the core
program does. With `Src` for the kinds of values: the conversion of a
pointer to an integer exposes its provenance (§6.3.2.3p6), which `pureE`
leaves out.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

open safecc.Compiler.Kit (bind_ok pure_ok)

section
variable {chk : Bool} {ctx : Ctx Stmt}

theorem liftUB_mem {α : Type} {x : Except UB α} {m m1 : Mem} {a : α} (h : (liftUB x : Act α) m = .ok (a, m1)) :
    m1 = m := by
  cases x with
  | error e => cases h
  | ok y => cases h; rfl

theorem tagInt_mem {x : Int} {t : ByteTag} {m m1 : Mem} {y : Int} (h : tagInt x t m = .ok (y, m1)) : m1 = m := by
  cases t <;> cases h; rfl

theorem asInt_mem {v : Value} {x : Int} {m m1 : Mem} (h : asInt v m = .ok (x, m1)) : m1 = m := by
  cases v with
  | int k x => cases h; rfl
  | byte k x t => exact tagInt_mem h
  | _ => cases h

theorem lnotVal_mem {v r : Value} {m m1 : Mem} (h : lnotVal v m = .ok (r, m1)) : m1 = m := by
  unfold lnotVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  cases h2; exact truth_mem h1

theorem ptrAddVal_mem {t : CType} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrAddVal ctx t p v m = .ok (r, m1)) : m1 = m := by
  unfold ptrAddVal at h
  obtain ⟨n, m2, h1, h2⟩ := bind_ok h
  obtain rfl := asInt_mem h1
  obtain ⟨⟨s, a⟩, m3, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, -⟩ := sizeAlignOf_ok h3
  obtain ⟨m4, m5, h5, h6⟩ := bind_ok h4
  cases h5
  obtain ⟨q, m6, h7, h8⟩ := bind_ok h6
  cases h8; exact liftUB_mem h7

/-- The conversion of an integer to an integer type changes nothing. -/
theorem castVal_mem {k : IntKind} {v r : Value} {m m1 : Mem} (hv : ∀ p, v ≠ .ptr p)
    (h : castVal ctx (.int k) v m = .ok (r, m1)) : m1 = m := by
  cases v with
  | int k' x => rw [castVal_int] at h; cases h; rfl
  | ptr p => exact absurd rfl (hv p)
  | byte k' x t =>
    rw [Compiler.Kit.castVal_int_byte] at h
    split at h
    · cases h; rfl
    · cases t <;> cases h; rfl
  | missing => cases k <;> cases h
  | _ => cases k <;> cases h

/-- An integer is in the range of its kind (§6.2.6.2). -/
def InR (v : Value) : Prop := ∀ k x, (v = .int k x ∨ ∃ t, v = .byte k x t) → DataModel.ilp32.inRange k x

theorem InR.int {k : IntKind} {x : Int} (h : DataModel.ilp32.inRange k x) : InR (.int k x) := by
  rintro _ _ (h1 | ⟨_, h1⟩) <;> cases h1; exact h
theorem InR.byte {k : IntKind} {x : Int} {t : ByteTag} (h : DataModel.ilp32.inRange k x) : InR (.byte k x t) := by
  rintro _ _ (h1 | ⟨_, h1⟩) <;> cases h1; exact h
theorem InR.ptr {p : Pointer} : InR (.ptr p) := by rintro _ _ (h1 | ⟨_, h1⟩) <;> cases h1

theorem loadVal_range (hd : ctx.dm = .ilp32) {t : CType} (ht : tyOk t = true) {m m1 : Mem} (hwf : m.WF) {p : Pointer}
    {v : Value} (h : loadVal ctx t p m = .ok (v, m1)) : InR v := by
  obtain ⟨-, -, -, s, al, bs, -, -, -, h1⟩ := loadVal_src hd ht hwf h
  cases t with
  | int k =>
    simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure] at h1
    cases hx : decodeIntVal ctx.dm k bs with
    | error e => rw [hx] at h1; cases h1
    | ok w =>
      rw [hx] at h1; cases h1
      rw [hd] at hx
      rcases Compiler.Kit.decodeIntVal_ok hx with ⟨x, rfl, h2⟩ | ⟨x, tg, rfl, -, h2⟩
      · obtain ⟨-, -, h3, -⟩ := decodeInt_ok h2; exact .int h3
      · unfold Mem.byteTag at h2
        split at h2 <;> cases h2
        · exact .byte (conv_range k _)
        · exact .byte (by cases k <;> decide)
  | pointer q t =>
    simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure] at h1
    cases hp : m.decodePtr bs with
    | error e => rw [hp] at h1; cases h1
    | ok p => rw [hp] at h1; cases h1; exact .ptr
  | composite k tg => cases h1; rintro _ _ (h1 | ⟨_, h1⟩) <;> cases h1
  | float k => simp [tyOk] at ht
  | void => cases h1
  | array t n => cases h1
  | function r ps v => cases h1

theorem castVal_range (hd : ctx.dm = .ilp32) {k : IntKind} {v r : Value} {m m1 : Mem} (hv : ∀ p, v ≠ .ptr p)
    (h : castVal ctx (.int k) v m = .ok (r, m1)) : InR r := by
  cases v with
  | int k' x => rw [castVal_int, hd] at h; cases h; exact .int (conv_range k x)
  | ptr p => exact absurd rfl (hv p)
  | byte k' x t =>
    rw [Compiler.Kit.castVal_int_byte, hd] at h
    split at h
    · cases h; exact .byte (conv_range k x)
    · cases t <;> cases h; exact .int (conv_range k x)
  | missing => cases k <;> cases h
  | _ => cases k <;> cases h

/-- **An expression without side effects changes nothing** (§5.1.2.3p2), and its value is in the range of its kind. -/
theorem pure_mem (hd : ctx.dm = .ilp32) (hsrc : ∀ n, Src ctx n) {env : Env} {m : Mem} (hwf : m.WF) : ∀ n,
    (∀ (e : Expr) (p : Pointer) (m1 : Mem), pureLv .ilp32 chk e = true → okE .ilp32 e = true →
      evalLv ctx env n e m = .ok (p, m1) → m1 = m) ∧
    (∀ (e : Expr) (v : Value) (m1 : Mem), pureE .ilp32 chk e = true → okE .ilp32 e = true →
      evalRv ctx env n e m = .ok (v, m1) → m1 = m ∧ InR v) := by
  intro n
  induction n with
  | zero => exact ⟨fun e p m1 _ _ h => (by rw [evalLv] at h; cases h), fun e v m1 _ _ h => (by rw [evalRv] at h; cases h)⟩
  | succ n ih =>
    obtain ⟨il, ir⟩ := ih
    refine ⟨fun e p m1 hp hok h => ?_, fun e v m1 hp hok h => ?_⟩
    · cases e with
      | var x => rw [evalLv] at h; exact lookupVar_mem (act_ok h)
      | member e k tg fd =>
        rw [evalLv] at h
        simp only [pureLv, okE, Bool.and_eq_true] at hp hok
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        obtain rfl := il e q m2 hp hok.2 h1
        exact memberPtr_mem (act_ok h2)
      | deref e =>
        rw [evalLv] at h
        simp only [pureLv, okE] at hp hok
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ir e q m2 hp hok h1
        exact (asPtr_ok (act_ok h2)).2
      | _ => simp [pureLv] at hp
    · cases e with
      | intConst k x =>
        rw [evalRv] at h
        obtain ⟨rfl, rfl, hx⟩ := constVal_ok (act_ok h)
        rw [hd] at hx; exact ⟨rfl, .int hx⟩
      | load t e =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        obtain rfl := il e q m2 hp hok.2 h1
        exact ⟨(loadVal_src hd hok.1 hwf (act_ok h2)).1, loadVal_range hd hok.1 hwf (act_ok h2)⟩
      | addrOf e | decay e =>
        rw [evalRv] at h
        simp only [pureE, okE] at hp hok
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        cases h2; exact ⟨il e q _ hp hok h1, .ptr⟩
      | lnot e =>
        rw [evalRv] at h
        simp only [pureE, okE] at hp hok
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ir e q m2 hp hok h1
        obtain ⟨b, m3, h3, h4⟩ := bind_ok (act_ok h2)
        cases h4; exact ⟨truth_mem h3, .int (by cases b <;> decide)⟩
      | binop op k a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, ra⟩ := ir a v1 m2 hp.1.2 hok.1.2 h1
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨rfl, rfl⟩ := asIntOf_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, rb⟩ := ir b v2 m4 hp.2 hok.2 h5
        obtain ⟨rfl, k', y, z, rfl, hs, h7, rfl⟩ := binopVal_ok (act_ok h6)
        rw [hd] at h7
        exact ⟨rfl, .int (DataModel.arith_inRange' _ op k x y z (width_pos k) (ra _ _ (.inl rfl))
          (fun h => hs h ▸ rb _ _ (.inl rfl)) h7)⟩
      | cmp op k a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ir a v1 m2 hp.1 hok.1.2 h1
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asIntOf_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, -⟩ := ir b v2 m4 hp.2 hok.2 h5
        obtain ⟨rfl, y, -, rfl⟩ := cmpVal_ok (act_ok h6)
        exact ⟨rfl, .int (cmp_range _ _ _)⟩
      | ptrAdd t a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ir a v1 m2 hp.1 hok.1.2 h1
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asPtr_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, -⟩ := ir b v2 m4 hp.2 hok.2 h5
        obtain ⟨r, rfl⟩ := ptrAddVal_kind (act_ok h6)
        exact ⟨ptrAddVal_mem (act_ok h6), .ptr⟩
      | cast s d e =>
        rw [evalRv] at h
        cases s <;> cases d <;> first | (simp [pureE] at hp; done) | skip
        rename_i ks kd
        simp only [pureE, okE, srcOk, Bool.and_eq_true, beq_iff_eq] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ir e v1 m2 hp hok.2 h1
        have hk := (hsrc n).rv hok.2 h1
        have hv : ∀ p, v1 ≠ .ptr p := fun p e => by
          subst e
          have hk : kindOf _ = none := hk
          rw [hk] at hok; cases hok.1.1
        exact ⟨castVal_mem hv (act_ok h2), castVal_range hd hv (act_ok h2)⟩
      | _ => simp [pureE] at hp

end

end safecc.Front.Wide
