-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Simplify
import safecc.Compiler.AllocProof

/-!
# Pass 4b: the simulation proof

A forward simulation of the selection machine by itself, from a program to
its simplified form (`safecc.Compiler.Simplify`). Every step of the source
is matched by exactly one step of the target, with the same memory.

The relation between two bodies (`Rel`) has a list of facts and a set of
needed temporaries for every node; the checks of the pass give them. In
matching states the facts of the node hold in the registers of the *source*
(`Hold`), and every temporary needed there has the same value in both.
-/

namespace safecc.Compiler.SimplifyProof

open safecc.C (CType DataModel IntKind Value Pointer Env Ctx Act Mem Fun mainType startProgram Platform)
open safecc.C.Interp
open Flat (Temp)
open Sel (Val Regs Op Instr Graph AluOp aluVal ofInt)
open Allocate (TSet)
open Simplify
open Kit (mapFun mapCtx bind_ok bind_ok_of pure_ok)
open SelCorrect (stuck_ok lookup_mem lookupFun_mem)
open SelSim (ofInt_cast ofInt_lt ofInt_ofNat ofInt_ofInt two_pow_dvd DMOK)

variable {X : Nat} {dm : DataModel}

/-! ## Words -/

/-- Adding twice is adding the sum. -/
theorem add_add (X a : Nat) (c c' : Int) :
    ((a + ofInt X c) % 2 ^ X + ofInt X c') % 2 ^ X = (a + ofInt X (c + c')) % 2 ^ X := by
  apply Int.ofNat_inj.1
  have e : ((2 ^ X : Nat) : Int) = 2 ^ X := by simp
  simp only [Int.natCast_emod, Int.natCast_add, ofInt_cast, e, Int.emod_add_emod, Int.add_emod_emod]
  congr 1
  omega

theorem ofInt_add (X a : Nat) (c c' : Int) :
    ofInt X (((a + ofInt X c) % 2 ^ X : Nat) + c') = ofInt X (a + (c + c')) := by
  apply Int.ofNat_inj.1
  have e : ((2 ^ X : Nat) : Int) = 2 ^ X := by simp
  simp only [ofInt_cast, Int.natCast_emod, Int.natCast_add, e, Int.emod_add_emod]
  rw [Int.add_right_comm, Int.add_emod_emod]
  congr 1
  omega

/-- What `ext` gives, if anything (`Sel.Op.eval`). -/
def extV (X : Nat) (s : Bool) (w : Nat) (v : Val) : Option Val :=
  let n := v.bits X
  let x := if s then ofInt X (Int.bmod n (2 ^ w)) else n % 2 ^ w
  match v with
  | .byte _ t => if w = 8 then some (.byte x t) else if v.isWord then some (.int x) else none
  | v => if v.isWord then some (.int x) else none

theorem extV_lt {s : Bool} {w n : Nat} (hw : w ≤ X) :
    (if s then ofInt X (Int.bmod n (2 ^ w)) else n % 2 ^ w) < 2 ^ X := by
  split
  · exact ofInt_lt _ _
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) hw)

/-- Extending twice is extending once. -/
theorem ext_ext {s : Bool} {w n : Nat} (hw : w ≤ X) :
    let f := fun n : Nat => if s then ofInt X (Int.bmod n (2 ^ w)) else n % 2 ^ w
    f (f n % 2 ^ X) = f n := by
  intro f
  have h1 : f n % 2 ^ X = f n := Nat.mod_eq_of_lt (extV_lt hw)
  rw [h1]
  show (if s then _ else _) = _
  cases s with
  | false => simp [f]
  | true =>
    simp only [f, ↓reduceIte, ofInt_cast]
    congr 1
    rw [← Int.emod_bmod, Int.natCast_pow, Int.cast_ofNat_Int,
      Int.emod_emod_of_dvd _ (two_pow_dvd hw), ← Int.cast_ofNat_Int, ← Int.natCast_pow, Int.emod_bmod,
      Int.bmod_bmod]

theorem extV_int {s : Bool} {w : Nat} {n : Nat} : extV X s w (.int n) =
    some (.int (if s then ofInt X (Int.bmod ((n % 2 ^ X : Nat) : Int) (2 ^ w)) else n % 2 ^ X % 2 ^ w)) := rfl

/-- What `ext` gives, it leaves as it is. -/
theorem extV_extV {s : Bool} {w : Nat} {u v : Val} (hw : w ≤ X) (h : extV X s w u = some v) :
    extV X s w v = some v := by
  have e := fun n => ext_ext (X := X) (s := s) (w := w) (n := n) hw
  unfold extV at h
  cases u with
  | byte n t =>
    dsimp only at h
    split at h
    · rename_i h8
      cases h
      unfold extV
      simp only [h8, ↓reduceIte, Val.bits]
      rw [h8] at e
      exact congrArg (fun x => some (Val.byte x t)) (e _)
    · split at h
      · cases h
        unfold extV
        simp only [Val.isWord, ↓reduceIte, Val.bits]
        exact congrArg (fun x => some (Val.int x)) (e _)
      · cases h
  | _ =>
    dsimp only at h
    split at h
    · cases h
      unfold extV
      simp only [Val.isWord, ↓reduceIte, Val.bits]
      exact congrArg (fun x => some (Val.int x)) (e _)
    · cases h

/-- A value extended from a width other than 8 is an integer word. -/
theorem extV_isInt {s : Bool} {w : Nat} {v : Val} (h8 : w ≠ 8) (h : extV X s w v = some v) :
    ∃ n, v = .int n := by
  unfold extV at h
  cases v with
  | int n => exact ⟨n, rfl⟩
  | byte n t => simp only [h8, ↓reduceIte] at h; split at h <;> cases h
  | ptr p => simp [Val.isWord] at h
  | agg bs => simp [Val.isWord] at h
  | undef => simp [Val.isWord] at h

theorem eval_ext (ctx : Ctx Graph) (env : Env) (r : Regs) (d a : Temp) (s : Bool) (w : Nat) (m : Mem) {v : Option Val}
    {m' : Mem} : (Op.ext d a s w).eval ctx env r m = .ok (v, m') ↔
      ∃ u, extV (Sel.xlen ctx) s w (r a) = some u ∧ v = some u ∧ m' = m := by
  simp only [Sel.Op.eval, extV]
  generalize r a = x
  constructor
  · intro h
    cases x <;> dsimp only at h ⊢ <;> repeat' split at h
    all_goals first
      | exact (stuck_ok h).elim
      | (obtain ⟨rfl, rfl⟩ := pure_ok h; simp_all [Val.isWord])
  · rintro ⟨u, h, rfl, rfl⟩
    cases x <;> dsimp only at h ⊢ <;> repeat' split at h
    all_goals first
      | cases h; done
      | (cases h; simp_all [Val.isWord]; done)
      | (cases h; simp_all [Val.isWord]; rfl)

/-! ## Facts -/

/-- What a fact says about the registers. -/
def Means (X : Nat) (r : Regs) (t : Temp) : Rhs → Prop
  | .cst n => r t = .int n ∧ n < 2 ^ X
  | .same b => r t = r b
  | .off b c => (r b).isWord = true ∧ r t = aluVal X .add (r b) (ofInt X c)
  | .ext s w => extV X s w (r t) = some (r t)

/-- All facts hold. -/
def Hold (X : Nat) (F : Facts) (r : Regs) : Prop := ∀ p ∈ F, Means X r p.1 p.2

theorem Hold.nil {r : Regs} : Hold X [] r := nofun

theorem lookup_pair {β : Type} {l : List (Temp × β)} {a : Temp} {b : β} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [beq_iff_eq] at e
      subst e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem Hold.get {F : Facts} {r : Regs} (h : Hold X F r) {a : Temp} {x : Rhs}
    (hl : F.lookup a = some x) : Means X r a x := h (a, x) (lookup_pair hl)

theorem src_ok {F : Facts} {r : Regs} (h : Hold X F r) (a : Temp) : r (src F a) = r a := by
  unfold src
  split
  · rename_i b hl; exact (h.get hl).symm
  · rfl

theorem cstOf_ok {F : Facts} {r : Regs} (h : Hold X F r) {a : Temp} {n : Nat}
    (hc : cstOf F a = some n) : r a = .int n ∧ n < 2 ^ X := by
  unfold cstOf at hc
  split at hc
  · rename_i m hl; cases hc; exact h.get hl
  · cases hc

theorem extOf_ok {F : Facts} {r : Regs} (h : Hold X F r) {a : Temp} {s : Bool} {w : Nat}
    (hc : extOf F a = some (s, w)) : extV X s w (r a) = some (r a) := by
  unfold extOf at hc
  split at hc
  · rename_i s' w' hl; cases hc
    have := h.get hl
    simp only [Means, src_ok h] at this
    exact this
  · cases hc

theorem word_add {v : Val} (h : v.isWord = true) (b : Nat) : (aluVal X .add v b).isWord = true := by
  cases v <;> first | rfl | cases h

/-- Adding a constant to a sum with one. -/
theorem aluVal_add_add (v : Val) (c c' : Int) :
    aluVal X .add (aluVal X .add v (ofInt X c)) (ofInt X c') = aluVal X .add v (ofInt X (c + c')) := by
  cases v with
  | ptr p => simp only [aluVal, add_add]
  | _ => simp only [aluVal, AluOp.eval, Val.bits, Nat.mod_mod, add_add]

/-- The base and the offset of a sum. -/
theorem addr_add {F : Facts} {r : Regs} (h : Hold X F r) {a : Temp} (c : Int) (hw : (r a).isWord = true) :
    (r (addr F a c).1).isWord = true ∧
      aluVal X .add (r (addr F a c).1) (ofInt X (addr F a c).2) = aluVal X .add (r a) (ofInt X c) := by
  unfold addr
  split
  · rename_i b c' hl
    obtain ⟨h1, h2⟩ := h.get hl
    rw [src_ok h] at h2
    exact ⟨h1, by rw [h2, aluVal_add_add]⟩
  · rw [src_ok h]; exact ⟨hw, rfl⟩

/-- The base and the offset of an address. -/
theorem addr_ptr {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) {F : Facts} {r : Regs} (h : Hold X F r)
    {a : Temp} (c : Int) {p : Pointer} (hp : r a = .ptr p) :
    ∃ q, r (addr F a c).1 = .ptr q ∧ Sel.offset ctx q (addr F a c).2 = Sel.offset ctx p c := by
  unfold addr
  split
  · rename_i b c' hl
    obtain ⟨h1, h2⟩ := h.get hl
    rw [src_ok h, hp] at h2
    cases hb : r b with
    | ptr q =>
      rw [hb] at h2
      simp only [aluVal, Val.ptr.injEq] at h2
      subst h2
      refine ⟨q, rfl, ?_⟩
      simp only [Sel.offset, hX, ofInt_add]
    | _ => rw [hb] at h2; simp [aluVal] at h2
  · exact ⟨p, by rw [src_ok h, hp], rfl⟩

/-! ## Operations -/

theorem li_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) {env : Env} {r : Regs} {d n : Nat} {m : Mem}
    (h : n < 2 ^ X) : (Op.li d n).eval ctx env r m = .ok (some (.int n), m) := by
  simp only [Sel.Op.eval, hX, Nat.mod_eq_of_lt h]; rfl

theorem liOr_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) {env : Env} {r : Regs} {d n : Nat} {o : Op}
    {m m' : Mem} {v : Option Val} (h : o.eval ctx env r m = .ok (v, m')) (hv : v = some (.int n)) (hm : m' = m) :
    (liOr X d n o).eval ctx env r m = .ok (v, m') := by
  unfold liOr
  split
  · rename_i hn; rw [li_ok hX hn, hv, hm]
  · exact h

theorem alui_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) {env : Env} {r : Regs} {o : AluOp} {d a : Temp} {n : Int}
    {m : Mem} (h : (r a).isWord = true) :
    (Op.alui o d a n).eval ctx env r m = .ok (some (aluVal X o (r a) (ofInt X n)), m) := by
  simp only [Sel.Op.eval, h, ↓reduceIte, hX]; rfl

theorem aluVal_ne_add {o : AluOp} (h : o ≠ .add) (v : Val) (b : Nat) :
    aluVal X o v b = .int (o.eval X (v.bits X) b) := by
  cases o <;> first | exact absurd rfl h | rfl

theorem log2?_ok {n k : Nat} (h : log2? X n = some k) : n = 2 ^ k ∧ k < X := by
  unfold log2? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h; exact hc
  · cases h

/-- An operation with a constant. -/
theorem aluC_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) {env : Env} {F : Facts} {r : Regs} (h : Hold X F r)
    {o : AluOp} {d a : Temp} {n : Int} {m : Mem} (hw : (r a).isWord = true) :
    (aluC X F o d a n).eval ctx env r m = .ok (some (aluVal X o (r a) (ofInt X n)), m) := by
  have hs : (r (src F a)).isWord = true := by rw [src_ok h]; exact hw
  unfold aluC
  split
  · rename_i k hk
    obtain ⟨hk, hlt⟩ := cstOf_ok h hk
    refine liOr_ok hX (alui_ok hX hw) ?_ rfl
    rw [hk]
    cases o <;> rfl
  · cases o with
    | add =>
      obtain ⟨h1, h2⟩ := addr_add h n hw
      simp only
      rw [alui_ok hX h1, h2]
    | mul =>
      simp only
      split
      · rename_i k hk
        obtain ⟨hn, hk⟩ := log2?_ok hk
        have hkX : k < 2 ^ X := Nat.lt_trans hk Nat.lt_two_pow_self
        rw [alui_ok hX hs, src_ok h, aluVal_ne_add (by decide), aluVal_ne_add (by decide), hn, ofInt_ofNat hkX]
        simp only [AluOp.eval, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
      · rw [alui_ok hX hs, src_ok h]
    | _ => simp only; rw [alui_ok hX hs, src_ok h]

theorem comm_ok {o : AluOp} (h : comm o = true) (a b : Val) :
    aluVal X o a (b.bits X) = aluVal X o b (a.bits X) := by
  cases o <;> first | (cases h; done) | (rw [aluVal_ne_add (by decide), aluVal_ne_add (by decide)]; simp only [AluOp.eval, Nat.mul_comm, Nat.and_comm, Nat.or_comm, Nat.xor_comm])

theorem alu_inv {ctx : Ctx Graph} {env : Env} {r : Regs} {o : AluOp} {d a b : Temp} {m m' : Mem} {v : Option Val}
    (h : (Op.alu o d a b).eval ctx env r m = .ok (v, m')) : (r a).isWord = true ∧ (r b).isWord = true ∧
      v = some (aluVal (Sel.xlen ctx) o (r a) ((r b).bits (Sel.xlen ctx))) ∧ m' = m := by
  simp only [Sel.Op.eval] at h
  split at h
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hw.1, hw.2, rfl, rfl⟩
  · exact (stuck_ok h).elim

theorem alui_inv {ctx : Ctx Graph} {env : Env} {r : Regs} {o : AluOp} {d a : Temp} {n : Int} {m m' : Mem} {v : Option Val}
    (h : (Op.alui o d a n).eval ctx env r m = .ok (v, m')) : (r a).isWord = true ∧
      v = some (aluVal (Sel.xlen ctx) o (r a) (ofInt (Sel.xlen ctx) n)) ∧ m' = m := by
  simp only [Sel.Op.eval] at h
  split at h
  · rename_i hw
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hw, rfl, rfl⟩
  · exact (stuck_ok h).elim

/-- The operation does not look at where its operands come from. -/
theorem eval_congr {ctx : Ctx Graph} {o : Op} {env : Env} {r r' : Regs}
    (hu : ∀ u ∈ Allocate.Op.uses o, r u = r' u) : o.eval ctx env r' = o.eval ctx env r := by
  cases o <;> simp only [Allocate.Op.uses, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hu <;> simp only [Sel.Op.eval, hu]

/-- **A simplified operation does what the operation does**, where that
succeeds. -/
theorem simp_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) {env : Env} {F : Facts} {r : Regs} (h : Hold X F r)
    {o : Op} {m m' : Mem} {v : Option Val} (he : o.eval ctx env r m = .ok (v, m')) :
    (simp X F o).eval ctx env r m = .ok (v, m') := by
  cases o with
  | li | la | lfun => exact he
  | call => exact (stuck_ok he).elim
  | mv d a =>
    simp only [simp]
    obtain ⟨hv, hm⟩ := pure_ok he
    split
    · rename_i n hl
      exact liOr_ok hX he (by rw [← hv, (h.get hl).1]) hm.symm
    · rename_i b hl
      rw [← he]
      have : r a = r b := h.get hl
      simp only [Sel.Op.eval, this]
    · exact he
  | alu o d a b =>
    obtain ⟨h1, h2, rfl, rfl⟩ := alu_inv he
    simp only [simp]
    split
    · rename_i n hn
      obtain ⟨hb, hlt⟩ := cstOf_ok h hn
      rw [aluC_ok hX h h1, hb, hX, ofInt_ofNat hlt]
      simp only [Val.bits, Nat.mod_eq_of_lt hlt]
    · split
      · rename_i n hn
        obtain ⟨ha, hlt⟩ := cstOf_ok h hn
        split
        · rename_i hc
          rw [aluC_ok hX h h2, hX, comm_ok hc (r a), ha, ofInt_ofNat hlt]
          simp only [Val.bits, Nat.mod_eq_of_lt hlt]
        · rw [← he]; simp only [Sel.Op.eval, src_ok h]
      · rw [← he]; simp only [Sel.Op.eval, src_ok h]
  | alui o d a n =>
    obtain ⟨h1, rfl, rfl⟩ := alui_inv he
    simp only [simp]
    rw [aluC_ok hX h h1, hX]
  | ext d a s w =>
    simp only [simp]
    obtain ⟨u, hu, rfl, rfl⟩ := (eval_ext ..).1 he
    rw [hX] at hu
    split
    · rename_i n hn
      obtain ⟨ha, hlt⟩ := cstOf_ok h hn
      refine liOr_ok hX he ?_ rfl
      rw [ha, extV_int] at hu
      exact hu.symm
    · split
      · rename_i hs
        rw [extOf_ok h hs] at hu
        cases hu
        simp only [Sel.Op.eval, src_ok h]; rfl
      · rw [← he]; simp only [Sel.Op.eval, src_ok h]
  | toInt d a b =>
    simp only [simp]
    split
    · rename_i n hn
      obtain ⟨ha, hlt⟩ := cstOf_ok h hn
      have he' := he
      simp only [Sel.Op.eval, ha] at he'
      obtain ⟨rfl, rfl⟩ := pure_ok he'
      exact liOr_ok hX he rfl rfl
    · split
      · rename_i s w hs
        split
        · rw [← he]; simp only [Sel.Op.eval, src_ok h]
        · rename_i h8
          obtain ⟨n, hn⟩ := extV_isInt h8 (extOf_ok h hs)
          rw [← he]; simp only [Sel.Op.eval, src_ok h, hn]
      · rw [← he]; simp only [Sel.Op.eval, src_ok h]
  | toPtr d a => rw [← he]; simp only [simp, Sel.Op.eval, src_ok h]
  | vload d t a => rw [← he]; simp only [simp, Sel.Op.eval, src_ok h]
  | vstore t a b => rw [← he]; simp only [simp, Sel.Op.eval, src_ok h]
  | load d t a c =>
    simp only [simp, Sel.Op.eval] at he ⊢
    cases ha : r a with
    | ptr p =>
      obtain ⟨q, hq, e⟩ := addr_ptr hX h c ha
      rw [hq]; rw [ha] at he
      show ((do return some (Sel.ofValue _ (← Sel.loadObj ctx t (Sel.offset ctx q _)))) : Act _) m = _
      rw [e]; exact he
    | _ => rw [ha] at he; cases he
  | store t a c b =>
    simp only [simp, Sel.Op.eval] at he ⊢
    cases ha : r a with
    | ptr p =>
      obtain ⟨q, hq, e⟩ := addr_ptr hX h c ha
      rw [hq, src_ok h]; rw [ha] at he
      show ((do storeVal ctx t (Sel.offset ctx q _) _; return none) : Act _) m = _
      rw [e]; exact he
    | _ => rw [ha] at he; cases he

theorem simp_dest (F : Facts) (o : Op) : (simp X F o).dest = o.dest := by
  have hl : ∀ d n o', (liOr X d n o').dest = if n < 2 ^ X then some d else o'.dest := by
    intro d n o'; unfold liOr; split <;> rfl
  have hc : ∀ o' d a n, (aluC X F o' d a n).dest = some d := by
    intro o' d a n
    unfold aluC
    split
    · rw [hl]; split <;> rfl
    · cases o' <;> simp only <;> (try split) <;> rfl
  cases o <;> simp only [simp] <;> repeat' split
  all_goals first
    | rfl
    | (rw [hl]; split <;> rfl)
    | (rw [hc]; rfl)

theorem simp_call (F : Facts) (o : Op) (h : SelSim.Op.isCall o = false) :
    SelSim.Op.isCall (simp X F o) = false := by
  have hl : ∀ d n o', SelSim.Op.isCall o' = false → SelSim.Op.isCall (liOr X d n o') = false := by
    intro d n o' h; unfold liOr; split
    · rfl
    · exact h
  have hc : ∀ o' d a n, SelSim.Op.isCall (aluC X F o' d a n) = false := by
    intro o' d a n
    unfold aluC
    split
    · exact hl _ _ _ rfl
    · cases o' <;> simp only <;> (try split) <;> rfl
  cases o <;> simp only [simp] <;> repeat' split
  all_goals first
    | rfl
    | exact hc ..
    | exact hl _ _ _ rfl
    | cases h

/-! ## What is known after an operation -/

theorem Hold.kill {F : Facts} {r : Regs} (h : Hold X F r) (d : Temp) (w : Val) :
    Hold X (Simplify.kill d F) (r.set d w) := by
  intro q hq
  obtain ⟨p, hp, hk⟩ := List.mem_filterMap.1 hq
  have hm := h p hp
  unfold keep at hk
  split at hk
  · cases hk
  rename_i hne
  have e1 : r.set d w p.1 = r p.1 := by simp [Regs.set, hne]
  split at hk
  · split at hk
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
      have := extOf_ok h (s := e.1) (w := e.2) he
      simp only [Means, e1]; exact this
    · cases hk
  · rename_i hu
    cases hk
    obtain ⟨t, x⟩ := q
    dsimp only at e1 hm hu
    cases x with
    | cst n => simp only [Means, e1]; exact hm
    | ext s w' => simp only [Means, e1]; exact hm
    | same b =>
      have e2 : r.set d w b = r b := by simp [Regs.set, show b ≠ d by simpa [Rhs.uses] using hu]
      simp only [Means, e1, e2]; exact hm
    | off b c =>
      have e2 : r.set d w b = r b := by simp [Regs.set, show b ≠ d by simpa [Rhs.uses] using hu]
      simp only [Means, e1, e2]; exact hm

/-- A fact that follows from others holds where they do. -/
theorem implied_ok {F : Facts} {r : Regs} (h : Hold X F r) {p : Temp × Rhs} (hi : implied X F p = true) :
    Means X r p.1 p.2 := by
  unfold implied at hi
  rcases Bool.or_eq_true_iff.1 hi with hc | hi
  · exact h p (List.contains_iff_mem.1 hc)
  obtain ⟨t, x⟩ := p
  cases x with
  | ext s w =>
    dsimp only at hi
    rcases Bool.or_eq_true_iff.1 hi with he | hi
    · exact extOf_ok h (beq_iff_eq.1 he)
    · split at hi
      · rename_i n hn
        obtain ⟨h1, h2⟩ := cstOf_ok h hn
        simp only [fitsExt, beq_iff_eq] at hi
        simp only [Means, h1, extV_int, Nat.mod_eq_of_lt h2, hi]
      · cases hi
  | same b =>
    have := beq_iff_eq.1 hi
    simp only [Means]
    rw [← src_ok h t, ← src_ok h b, this]
  | _ => cases hi

theorem loadVal_mem {B : Type} {ctx : Ctx B} {t : CType} {p : Pointer} {m m' : Mem} {v : Value}
    (h : loadVal ctx t p m = .ok (v, m')) : m' = m := by
  unfold loadVal at h
  obtain ⟨sa, m2, hsa, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := SelSim.sizeAlignOf_ok hsa
  obtain ⟨sz, al⟩ := sa
  dsimp only at h
  obtain ⟨_, m3, hg, h⟩ := bind_ok h
  cases hg
  obtain ⟨bs, hbs, h⟩ := SelSim.liftUB_bind_ok h
  split at h
  · exact (SelSim.liftUB_ok h).2
  · obtain ⟨q, hq, h⟩ := SelSim.liftUB_bind_ok h; exact (pure_ok h).2.symm
  · exact (pure_ok h).2.symm
  · obtain ⟨q, hq, h⟩ := SelSim.liftUB_bind_ok h; exact (pure_ok h).2.symm
  · obtain ⟨q, hq, h⟩ := SelSim.liftUB_bind_ok h; exact (pure_ok h).2.symm
  · exact (pure_ok h).2.symm
  · exact (stuck_ok h).elim

/-- An integer read from an object is extended from the width of its kind. -/
theorem load_ext {B : Type} {ctx : Ctx B} (hdm : DMOK ctx.dm X) {k : IntKind} (hk : k ≠ .bool)
    (hw : ctx.dm.width k ≤ X) {p : Pointer} {m m' : Mem} {v : Value} (h : loadVal ctx (.int k) p m = .ok (v, m')) :
    extV X (ctx.dm.isSigned k) (ctx.dm.width k) (Sel.ofValue X v) = some (Sel.ofValue X v) := by
  have key : ∀ x, ctx.dm.inRange k x → (if ctx.dm.isSigned k then
      ofInt X (Int.bmod ((ofInt X x % 2 ^ X : Nat) : Int) (2 ^ ctx.dm.width k))
      else ofInt X x % 2 ^ X % 2 ^ ctx.dm.width k) = ofInt X x := by
    intro x hx
    have h1 := SelSim.convert_ofInt_eq hdm hx hw
    rw [Nat.mod_eq_of_lt (ofInt_lt X x)]
    unfold DataModel.convert at h1
    simp only [hk, ↓reduceIte] at h1
    split at h1
    · rename_i hs; simp only [hs, ↓reduceIte, h1]
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have h2 : ((ofInt X x % 2 ^ ctx.dm.width k : Nat) : Int) = x := by
        rw [Int.natCast_emod, Int.natCast_pow]; exact h1
      rw [← ofInt_ofNat (X := X) (n := ofInt X x % 2 ^ ctx.dm.width k)
        (Nat.lt_of_le_of_lt (Nat.mod_le ..) (ofInt_lt X x)), h2]
  obtain ⟨hv, -⟩ := SelSim.loadVal_vm hdm (by simpa [Select.fitsTy, Select.fits] using hw) h
  rcases SelSim.loadVal_int h with ⟨x, rfl⟩ | ⟨x, t, rfl⟩
  · obtain ⟨-, hx, -⟩ := hv.int_inv
    simp only [Sel.ofValue, extV_int, key x hx]
  · obtain ⟨-, hc, hx, -, -⟩ := hv.byte_inv
    have h8 := (SelSim.isChar_width (dm := ctx.dm) hc).2.1
    simp only [Sel.ofValue, extV, Val.bits, h8, ↓reduceIte]
    rw [← h8, key x hx]

/-- An operation without effects leaves the memory as it is. -/
theorem pure_mem {ctx : Ctx Graph} {o : Op} (hp : Simplify.pure o = true) {env : Env} {r : Regs} {m m' : Mem}
    {v : Option Val} (h : o.eval ctx env r m = .ok (v, m')) : m' = m := by
  cases o with
  | li | mv => exact (pure_ok h).2.symm
  | alu => exact (alu_inv h).2.2.2
  | alui => exact (alui_inv h).2.2
  | ext => obtain ⟨_, _, _, e⟩ := (eval_ext ..).1 h; exact e
  | la d x =>
    simp only [Sel.Op.eval] at h
    obtain ⟨p, m1, h1, h⟩ := bind_ok h
    obtain ⟨-, rfl⟩ := pure_ok h
    unfold lookupVar at h1
    generalize (env.lookup x <|> ctx.globals.lookup x) = q at h1
    cases q with
    | some q => exact (pure_ok h1).2.symm
    | none => cases h1
  | lfun d f =>
    simp only [Sel.Op.eval] at h
    obtain ⟨p, m1, h1, h⟩ := bind_ok h
    obtain ⟨-, rfl⟩ := pure_ok h
    unfold funcVal at h1
    generalize ctx.funPtrs.lookup f = q at h1
    cases q with
    | some q => exact (pure_ok h1).2.symm
    | none => cases h1
  | toPtr d a =>
    simp only [Sel.Op.eval] at h
    generalize r a = x at h
    rcases x with _ | ⟨_, _ | _⟩ | _ | _ | _ <;> dsimp only at h
    all_goals first
      | exact (stuck_ok h).elim
      | exact (pure_ok h).2.symm
      | (obtain ⟨_, _, h1, h⟩ := bind_ok h; cases h1; exact (pure_ok h).2.symm)
  | load d t a c =>
    simp only [Sel.Op.eval] at h
    obtain ⟨p, m1, h1, h⟩ := bind_ok h
    obtain ⟨u, m2, h2, h⟩ := bind_ok h
    obtain ⟨-, rfl⟩ := pure_ok h
    have e1 : m1 = m := by
      cases hv : r a with
      | ptr q => rw [hv] at h1; exact (pure_ok h1).2.symm
      | _ => rw [hv] at h1; exact (stuck_ok h1).elim
    subst e1
    unfold Sel.loadObj at h2
    split at h2
    · exact (stuck_ok h2).elim
    · exact loadVal_mem h2
  | _ => cases hp

/-- The fact an operation gives holds after it. -/
theorem newFact_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) (hdm : DMOK ctx.dm X) {o : Op} {env : Env} {r : Regs}
    {m m' : Mem} {w : Val} {d : Temp} (hd : o.dest = some d) (h : o.eval ctx env r m = .ok (some w, m'))
    {p : Temp × Rhs} (hp : newFact X ctx.dm o = some p) : Means X (r.set d w) p.1 p.2 := by
  cases o with
  | li d' n =>
    cases hd
    simp only [newFact] at hp
    split at hp <;> cases hp
    rename_i hn
    rw [li_ok hX hn] at h
    cases h
    exact ⟨by simp [Regs.set], hn⟩
  | alui o d' a c =>
    cases hd
    cases o <;> first | (cases hp; done) | skip
    simp only [newFact] at hp
    split at hp <;> cases hp
    rename_i hn
    obtain ⟨h1, h2, -⟩ := alui_inv h
    cases h2
    simp [Means, Regs.set, hn, h1, hX]
  | ext d' a s w' =>
    cases hd
    simp only [newFact] at hp
    split at hp <;> cases hp
    rename_i hn
    obtain ⟨u, h1, h2, -⟩ := (eval_ext ..).1 h
    cases h2
    rw [hX] at h1
    simp only [Means, Regs.set, ↓reduceIte]
    exact extV_extV hn h1
  | load d' t a c =>
    cases hd
    cases t <;> first | (cases hp; done) | skip
    rename_i k
    simp only [newFact] at hp
    split at hp <;> cases hp
    rename_i hn
    obtain ⟨hk, hw⟩ := not_or.1 hn
    simp only [Sel.Op.eval] at h
    obtain ⟨p, m1, h1, h⟩ := bind_ok h
    obtain ⟨u, m2, h2, h⟩ := bind_ok h
    obtain ⟨h3, -⟩ := pure_ok h
    cases h3
    unfold Sel.loadObj at h2
    split at h2
    · exact (stuck_ok h2).elim
    simp only [Means, Regs.set, ↓reduceIte]
    rw [hX]
    exact load_ext hdm hk (Nat.le_of_not_lt hw) h2
  | _ => cases hp

/-- What is known after a copy. -/
theorem afterMove_ok {F : Facts} {r : Regs} (h : Hold X F r) {d a : Temp} (hne : a ≠ d) :
    Hold X (afterMove F d a) (r.set d (r a)) := by
  have hd : r.set d (r a) d = r a := by simp [Regs.set]
  have ho : ∀ b, b ≠ d → r.set d (r a) b = r b := fun b hb => by simp [Regs.set, hb]
  unfold afterMove
  split
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · show r.set d (r a) a = r.set d (r a) d
        rw [ho a hne, hd]
      · split at hq
        · rename_i e he
          cases List.mem_singleton.1 hq
          show extV X e.1 e.2 (r.set d (r a) d) = some (r.set d (r a) d)
          rw [hd]; exact extOf_ok h he
        · rename_i b c _ hl
          split at hq
          · cases hq
          · rename_i hb
            cases List.mem_singleton.1 hq
            have := h.get hl
            simp only [Means, hd, ho b hb]
            exact this
        · cases hq
    · exact h.kill d (r a) q (List.mem_filter.1 hq).1
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · show r.set d (r a) d = r.set d (r a) a
      rw [ho a hne, hd]
    · exact h.kill d (r a) q hq

theorem after_ok {ctx : Ctx Graph} (hX : Sel.xlen ctx = X) (hdm : DMOK ctx.dm X) {F : Facts} {o : Op} {s : Nat}
    {env : Env} {r : Regs} {m m' : Mem} {v : Option Val} (h : Hold X F r)
    (he : o.eval ctx env r m = .ok (v, m')) : Hold X (after X ctx.dm F (.op o s)) (Sel.setDest r o.dest v) := by
  by_cases hmv : ∃ d a, o = .mv d a
  · obtain ⟨d, a, rfl⟩ := hmv
    obtain ⟨rfl, -⟩ := pure_ok he
    simp only [after]
    split
    · rename_i e
      subst e
      have : Sel.setDest r (Op.mv a a).dest (some (r a)) = r := by
        funext t
        show (if t = a then r a else r t) = r t
        split
        · rename_i e; rw [e]
        · rfl
      rw [this]; exact h
    · rename_i hne
      exact fun q hq => afterMove_ok h hne q (List.mem_of_mem_take hq)
  have ha : after X ctx.dm F (.op o s) = match o.dest with
      | none => F
      | some d => match newFact X ctx.dm o with
        | some p => (p :: Simplify.kill d F).take maxFacts
        | none => Simplify.kill d F := by
    cases o <;> first | rfl | exact (hmv ⟨_, _, rfl⟩).elim
  rw [ha]
  cases hd : o.dest with
  | none => exact h
  | some d =>
    cases v with
    | none => cases AllocProof.eval_some he hd
    | some w =>
      simp only
      split
      · rename_i p hp
        intro q hq
        rcases List.mem_cons.1 (List.mem_of_mem_take hq) with rfl | hq
        · exact newFact_ok hX hdm hd he hp
        · exact h.kill d w q hq
      · exact h.kill d w

/-! ## Bodies -/

/-- An instruction `i` of the source at a node with the facts `F n` and the
one of the target there: the simplified one, or nothing if that only writes
a temporary that is not needed, or copies one to itself. `L` says which temporaries are. -/
structure Node (X : Nat) (dm : DataModel) (F : Nat → Facts) (L : Nat → Temp → Prop) (n : Nat) (i i' : Instr) : Prop where
  facts : ∀ s ∈ Allocate.Instr.succs i, ∀ r, Hold X (after X dm (F n) (simpI X (F n) i)) r → Hold X (F s) r
  code : (i' = simpI X (F n) i ∧ (∀ u ∈ Allocate.Instr.uses i', L n u) ∧
      ∀ s ∈ Allocate.Instr.succs i, ∀ t, L s t → Allocate.Instr.dest i ≠ some t → L n t) ∨
    ∃ o s d, simpI X (F n) i = .op o s ∧ i' = .jump 0 s ∧ Simplify.pure o = true ∧ o.dest = some d ∧
      (L s d → o = .mv d d) ∧ ∀ t, L s t → L n t

/-- A body and its simplified form. -/
structure Rel (X : Nat) (dm : DataModel) (g g' : Graph) (F : Nat → Facts) (L : Nat → Temp → Prop) : Prop where
  entry : g'.entry = g.entry
  start : F g.entry = []
  node : ∀ n i, g.code[n]? = some i → ∃ i', g'.code[n]? = some i' ∧ Node X dm F L n i i'

theorem simpI_succs (F : Facts) (i : Instr) : Allocate.Instr.succs (simpI X F i) = Allocate.Instr.succs i := by
  cases i <;> rfl

theorem simpI_dest (F : Facts) (i : Instr) : Allocate.Instr.dest (simpI X F i) = Allocate.Instr.dest i := by
  cases i <;> first | rfl | exact simp_dest F _

theorem checkedFacts_ok (g : Graph) : (checkedFacts X dm g).getD g.entry [] = [] ∧
    ∀ n i, g.code[n]? = some i → ∀ s ∈ Allocate.Instr.succs i, ∀ r,
      Hold X (after X dm ((checkedFacts X dm g).getD n []) (simpI X ((checkedFacts X dm g).getD n []) i)) r →
        Hold X ((checkedFacts X dm g).getD s []) r := by
  unfold checkedFacts
  dsimp only
  split
  · rename_i h
    simp only [factsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.isEmpty_iff] at h
    refine ⟨h.1, fun n i hi s hs r hr => ?_⟩
    have := h.2 n (Array.getElem?_eq_some_iff.1 hi).1
    rw [hi] at this
    have := List.all_eq_true.1 this s hs
    simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at this
    rcases this with e | e | e
    · rw [e]; exact .nil
    · rw [e]; exact hr
    · exact fun p hp => implied_ok hr (List.all_eq_true.1 e p hp)
  · exact ⟨rfl, fun _ _ _ _ _ _ _ => .nil⟩

/-- What the checks of the pass give. -/
theorem rel_trBody (g : Graph) : ∃ F L, Rel X dm g (trBody X dm g) F L := by
  let Fs := checkedFacts X dm g
  obtain ⟨he, hf⟩ := checkedFacts_ok (X := X) (dm := dm) g
  let g1 : Graph := { g with code := simpCode X g.code Fs }
  have hg1 : ∀ n i, g.code[n]? = some i → g1.code[n]? = some (simpI X (Fs.getD n []) i) := by
    intro n i hi
    show (simpCode X g.code Fs)[n]? = _
    simp [simpCode, Array.getElem?_mapIdx, hi]
  show ∃ F L, Rel X dm g (dropDead g1) F L
  unfold dropDead
  dsimp only
  split
  · rename_i hn
    simp only [needOk, List.all_eq_true, List.mem_range] at hn
    refine ⟨fun n => Fs.getD n [], fun n t => TSet.mem ((needed g1).getD n 0) t = true, rfl, he, fun n i hi => ?_⟩
    have hi1 := hg1 n i hi
    refine ⟨drop (needed g1) (simpI X (Fs.getD n []) i), by simp [Array.getElem?_map, hi1], hf n i hi, ?_⟩
    have hsub := hn n (Array.getElem?_eq_some_iff.1 hi1).1
    rw [hi1] at hsub
    generalize hj : simpI X (Fs.getD n []) i = j at hsub ⊢
    simp only [need] at hsub
    unfold drop
    split
    · rename_i hd
      refine .inr ?_
      simp only [hd, ↓reduceIte] at hsub
      cases j with
      | op o s =>
        have hd : Simplify.pure o = true ∧ ∃ d, o.dest = some d ∧
            (TSet.mem (Allocate.liveOut (needed g1) (.op o s)) d = true → o = .mv d d) := by
          cases o with
          | mv d a =>
            simp only [dead, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd
            refine ⟨rfl, d, rfl, fun h => ?_⟩
            rcases hd with rfl | hd
            · rfl
            · rw [hd] at h; cases h
          | _ =>
            simp only [dead, Bool.and_eq_true] at hd
            obtain ⟨hp, hd⟩ := hd
            first
              | (cases hp; done)
              | exact ⟨hp, _, rfl, fun h => by
                  simp only [Sel.Op.dest, Bool.not_eq_true'] at hd
                  rw [hd] at h; cases h⟩
        obtain ⟨hp, d, hdo, hd⟩ := hd
        · refine ⟨o, s, d, rfl, rfl, hp, hdo, fun h => ?_, fun t ht => ?_⟩
          · exact hd (Allocate.mem_liveOut (i := .op o s) (List.mem_singleton_self s) h)
          · exact TSet.subset_mem hsub (Allocate.mem_liveOut (i := .op o s) (List.mem_singleton_self s) ht)
      | _ => cases hd
    · rename_i hd
      refine .inl ⟨rfl, fun u hu => ?_, fun s hs t ht hne => ?_⟩
      all_goals
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsub
        refine TSet.subset_mem hsub ?_
        simp only [TSet.mem_or, Bool.or_eq_true]
      · exact .inl (by rw [TSet.mem_ofList]; exact List.contains_iff_mem.2 hu)
      · refine .inr (TSet.mem_eraseOpt_of _ _ _ (Allocate.mem_liveOut (s := s) ?_ ht) ?_)
        · rw [← hj, simpI_succs]; exact hs
        · rw [← hj, simpI_dest]; exact hne
  · refine ⟨fun n => Fs.getD n [], fun _ _ => True, rfl, he, fun n i hi => ?_⟩
    exact ⟨_, hg1 n i hi, hf n i hi, .inl ⟨rfl, fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩⟩

/-! ## Matching states -/

/-- The context of the simplified program. -/
abbrev tctx (X : Nat) (dm : DataModel) (ctx : Ctx Graph) : Ctx Graph := mapCtx (trBody X dm) ctx

/-- The activation of the simplified function, with registers `r`. -/
def tact (X : Nat) (dm : DataModel) (a : Sel.Activation) (r : Regs) : Sel.Activation :=
  { a with fd := mapFun (trBody X dm) a.fd, regs := r }

@[simp] theorem tact_regs (a : Sel.Activation) (r : Regs) : (tact X dm a r).regs = r := rfl

/-- Matching call stacks: a waiting frame matches with every result. -/
inductive RS (X : Nat) (dm : DataModel) : Sel.Stack → Sel.Stack → Prop
  | nil : RS X dm [] []
  | cons {f : Sel.Frame} {r' : Regs} {stk stk' : Sel.Stack} {F : Nat → Facts} {L : Nat → Temp → Prop}
      (rel : Rel X dm f.act.fd.body (trBody X dm f.act.fd.body) F L)
      (hold : ∀ v, Hold X (F f.act.pc) (f.act.regs.set f.d v))
      (agree : ∀ t, L f.act.pc t → t ≠ f.d → f.act.regs t = r' t)
      (tail : RS X dm stk stk') : RS X dm (f :: stk) (⟨f.d, tact X dm f.act r'⟩ :: stk')

/-- Matching machine states. -/
inductive MS (X : Nat) (dm : DataModel) : Sel.State → Sel.State → Prop
  | run {a : Sel.Activation} {r' : Regs} {stk stk' : Sel.Stack} {F : Nat → Facts} {L : Nat → Temp → Prop}
      (rel : Rel X dm a.fd.body (trBody X dm a.fd.body) F L) (hold : Hold X (F a.pc) a.regs)
      (agree : ∀ t, L a.pc t → a.regs t = r' t) (hst : RS X dm stk stk') :
      MS X dm (.run a stk) (.run (tact X dm a r') stk')
  | call {fty : CType} {fv : Val} {vs : List Val} {stk stk' : Sel.Stack} (hst : RS X dm stk stk') :
      MS X dm (.call fty fv vs stk) (.call fty fv vs stk')
  | ret {v : Val} {stk stk' : Sel.Stack} (hst : RS X dm stk stk') : MS X dm (.ret v stk) (.ret v stk')

/-! ## Steps -/

section Steps

variable (ctx : Ctx Graph)

theorem eval_tctx (o : Op) (env : Env) (r : Regs) : o.eval (tctx X dm ctx) env r = o.eval ctx env r := by
  cases o <;> rfl

theorem step_run (hX : Sel.xlen ctx = X) (hdm : DMOK ctx.dm X) {a : Sel.Activation} {r' : Regs} {stk stk' : Sel.Stack}
    {F : Nat → Facts} {L : Nat → Temp → Prop} (rel : Rel X ctx.dm a.fd.body (trBody X ctx.dm a.fd.body) F L)
    (hold : Hold X (F a.pc) a.regs) (agree : ∀ t, L a.pc t → a.regs t = r' t) (hst : RS X ctx.dm stk stk')
    {m m' : Mem} {s' : Sel.State} (hs : Sel.step ctx (.run a stk) m = .ok (s', m')) :
    ∃ t', Sel.step (tctx X ctx.dm ctx) (.run (tact X ctx.dm a r') stk') m = .ok (t', m') ∧ MS X ctx.dm s' t' := by
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
  | some i =>
  obtain ⟨i', hi', hn⟩ := rel.node a.pc i hi
  have hc : (tact X ctx.dm a r').fd.body.code[(tact X ctx.dm a r').pc]? = some i' := hi'
  -- the successors of an instruction that writes nothing
  have hF : ∀ s ∈ Allocate.Instr.succs i, Allocate.Instr.dest i = none → Hold X (F s) a.regs := by
    intro s hs hd
    refine hn.facts s hs _ ?_
    · have : after X ctx.dm (F a.pc) (simpI X (F a.pc) i) = F a.pc := by
        have hd' := simpI_dest (X := X) (F a.pc) i
        rw [hd] at hd'
        cases i with
        | op o s => simp only [simpI, Allocate.Instr.dest] at hd'; simp only [simpI]; unfold after; split <;> simp_all [Sel.Op.dest]
        | _ => rfl
      rw [this]; exact hold
  have hsrc := src_ok hold
  rcases hn.code with ⟨rfl, hu, hl⟩ | ⟨o, s, d, ho, rfl, hp, hd, hnl, hl⟩
  · have hu' : ∀ u ∈ Allocate.Instr.uses (simpI X (F a.pc) i), a.regs u = r' u := fun u h => agree u (hu u h)
    have hL : ∀ s ∈ Allocate.Instr.succs i, Allocate.Instr.dest i = none → ∀ t, L s t → a.regs t = r' t :=
      fun s hs hd t ht => agree t (hl s hs t ht (by rw [hd]; nofun))
    cases i with
    | jump k s =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.run (tact X ctx.dm { a with pc := s, env := r.1, scopes := r.2 } r') stk', ?_,
        .run rel (hF s (by simp [Allocate.Instr.succs]) rfl) (hL s (by simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Sel.step, hc, simpI]
      exact bind_ok_of h1 rfl
    | cond t s1 s2 =>
      simp only [Sel.step, hi] at hs
      have ht : r' (src (F a.pc) t) = a.regs t := by
        rw [← hu' _ (by simp [simpI, Allocate.Instr.uses]), hsrc]
      split at hs
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hm : (if (a.regs t).bits (Sel.xlen ctx) != 0 then s1 else s2) ∈
            Allocate.Instr.succs (.cond t s1 s2) := by split <;> simp [Allocate.Instr.succs]
        refine ⟨.run (tact X ctx.dm { a with pc := if (a.regs t).bits (Sel.xlen ctx) != 0 then s1 else s2 }
          r') stk', ?_, .run rel (hF _ hm rfl) (hL _ hm rfl) hst⟩
        simp only [Sel.step, hc, simpI, tact_regs, ht, hw, ↓reduceIte]
        rfl
      · exact (stuck_ok hs).elim
    | jumpTable t cases dflt =>
      simp only [Sel.step, hi] at hs
      have ht : r' (src (F a.pc) t) = a.regs t := by
        rw [← hu' _ (by simp [simpI, Allocate.Instr.uses]), hsrc]
      split at hs
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hm : (cases.lookup ((a.regs t).bits (Sel.xlen ctx))).getD dflt ∈
            Allocate.Instr.succs (.jumpTable t cases dflt) := AllocProof.lookup_getD_mem
        refine ⟨.run (tact X ctx.dm { a with pc := (cases.lookup ((a.regs t).bits (Sel.xlen ctx))).getD dflt }
          r') stk', ?_, .run rel (hF _ hm rfl) (hL _ hm rfl) hst⟩
        simp only [Sel.step, hc, simpI, tact_regs, ht, hw, ↓reduceIte]
        rfl
      · exact (stuck_ok hs).elim
    | enter decls s =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.run (tact X ctx.dm { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes } r') stk', ?_,
        .run rel (hF s (by simp [Allocate.Instr.succs]) rfl) (hL s (by simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Sel.step, hc, simpI]
      exact bind_ok_of h1 rfl
    | uninit x ty s =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.run (tact X ctx.dm { a with pc := s } r') stk', ?_,
        .run rel (hF s (by simp [Allocate.Instr.succs]) rfl) (hL s (by simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Sel.step, hc, simpI]
      exact bind_ok_of h1 rfl
    | unreachable => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
    | exit t =>
      have ht : r' (src (F a.pc) t) = a.regs t := by
        rw [← hu' _ (by simp [simpI, Allocate.Instr.uses]), hsrc]
      cases hw : a.regs t with
      | int n =>
        simp only [Sel.step, hi, hw] at hs
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        refine ⟨.ret (.int n) [], ?_, .ret .nil⟩
        simp only [Sel.step, hc, simpI, tact_regs, ht, hw]
        rfl
      | _ => simp only [Sel.step, hi, hw] at hs; exact (stuck_ok hs).elim
    | ret t =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨v, m2, h2, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.ret (Sel.ofValue (Sel.xlen ctx) v) stk', ?_, .ret hst⟩
      have hv : (t.map (src (F a.pc))).map (fun t => Sel.toValue ctx.dm a.fd.ret (r' t)) =
          t.map fun t => Sel.toValue ctx.dm a.fd.ret (a.regs t) := by
        cases t with
        | none => rfl
        | some t =>
          have ht : r' (src (F a.pc) t) = a.regs t := by
            rw [← hu' _ (by simp [simpI, Allocate.Instr.uses]), hsrc]
          simp [ht]
      simp only [Sel.step, hc, simpI]
      refine bind_ok_of h1 (bind_ok_of ?_ rfl)
      show leaveFun (tctx X ctx.dm ctx) (mapFun (trBody X ctx.dm) a.fd) a.params
        (.ret ((t.map (src (F a.pc))).map fun t => Sel.toValue ctx.dm a.fd.ret (r' t))) m1 = _
      rw [hv, Kit.leaveFun_map]
      exact h2
    | op o s =>
      by_cases hcall : ∃ d fty f args, o = .call d fty f args
      · obtain ⟨d, fty, f, args, rfl⟩ := hcall
        simp only [Sel.step, hi] at hs
        obtain ⟨fv, m1, h1, hs⟩ := bind_ok hs
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hf : Sel.callee (tctx X ctx.dm ctx) r' (f.map (src (F a.pc))) = Sel.callee ctx a.regs f :=
          Sel.callee_map rfl rfl fun t ht => by
            have hm : src (F a.pc) t ∈ (f.map (src (F a.pc))).temps := by
              cases f with
              | tmp u => cases List.mem_singleton.1 ht; exact List.mem_singleton_self _
              | fn g => cases ht
            rw [← hu' _ (List.mem_append_left _ hm), hsrc]
        have hargs : (args.map (src (F a.pc))).map r' = args.map a.regs := by
          rw [List.map_map]
          exact List.map_congr_left fun u hu1 => by
            show r' (src _ u) = _
            rw [← hu' _ (by simp [simpI, simp, Allocate.Instr.uses, Allocate.Op.uses]; exact .inr ⟨u, hu1, rfl⟩), hsrc]
        refine ⟨_, ?_, .call (.cons (f := ⟨d, { a with pc := s }⟩) (r' := r') rel ?_ ?_ hst)⟩
        · simp only [Sel.step, hc, simpI, simp, tact_regs, hf, hargs]
          exact bind_ok_of h1 rfl
        · intro v
          exact hn.facts s (List.mem_singleton_self s) _ (hold.kill d v)
        · intro t ht hne
          exact agree t (hl s (List.mem_singleton_self s) t ht fun e => hne (Option.some.inj e).symm)
      · have hnc : SelSim.Op.isCall o = false := by
          cases o with
          | call d fty f args => exact (hcall ⟨d, fty, f, args, rfl⟩).elim
          | _ => rfl
        rw [SelSim.step_op ctx hi hnc] at hs
        cases he : o.eval ctx a.env a.regs m with
        | error e => rw [he] at hs; cases hs
        | ok p =>
        rw [he] at hs
        cases hs
        have hsimp := simp_ok hX hold he
        refine ⟨.run (tact X ctx.dm { a with pc := s, regs := Sel.setDest a.regs o.dest p.1 }
          (Sel.setDest r' o.dest p.1)) stk', ?_, .run rel ?_ ?_ hst⟩
        · rw [SelSim.step_op (tctx X ctx.dm ctx) hc (simp_call _ _ hnc), eval_tctx, simp_dest]
          show ((simp X (F a.pc) o).eval ctx a.env r' m).bind _ = _
          rw [eval_congr hu', hsimp]
          rfl
        · have := after_ok (s := s) hX hdm hold hsimp
          rw [simp_dest] at this
          exact hn.facts s (List.mem_singleton_self s) _ this
        · intro t ht
          have hag := fun h => agree t (hl s (List.mem_singleton_self s) t ht h)
          simp only [Allocate.Instr.dest] at hag
          show Sel.setDest a.regs o.dest p.1 t = Sel.setDest r' o.dest p.1 t
          cases hd : o.dest with
          | none => exact hag (by rw [hd]; nofun)
          | some d =>
            cases hv : p.1 with
            | none =>
              have := AllocProof.eval_some he hd
              rw [hv] at this; cases this
            | some w =>
              show (if t = d then w else a.regs t) = (if t = d then w else r' t)
              split
              · rfl
              · rename_i hne; exact hag (by rw [hd]; exact fun e => hne (Option.some.inj e).symm)
  · -- an operation that is left out
    cases i with
    | op o1 s1 =>
      simp only [simpI, Instr.op.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      have hnc : SelSim.Op.isCall o1 = false := by
        cases o1 with
        | call => cases hp
        | _ => rfl
      rw [SelSim.step_op ctx hi hnc] at hs
      cases he : o1.eval ctx a.env a.regs m with
      | error e => rw [he] at hs; cases hs
      | ok p =>
      rw [he] at hs
      cases hs
      have hsimp := simp_ok hX hold he
      have hm := pure_mem hp hsimp
      rw [simp_dest] at hd
      refine ⟨.run (tact X ctx.dm { a with pc := s1, regs := Sel.setDest a.regs o1.dest p.1 } r') stk', ?_,
        .run rel ?_ ?_ hst⟩
      · simp only [Sel.step, hc, Cfg.closeScopes, hm]; rfl
      · have := after_ok (s := s1) hX hdm hold hsimp
        rw [simp_dest] at this
        exact hn.facts s1 (List.mem_singleton_self s1) _ this
      · intro t ht
        show Sel.setDest a.regs o1.dest p.1 t = r' t
        rw [hd]
        by_cases hne : t = d
        · -- a copy to itself
          have e := hnl (hne ▸ ht)
          rw [e] at hsimp
          obtain ⟨h1, -⟩ := pure_ok hsimp
          rw [← h1]
          show (if t = d then a.regs d else a.regs t) = _
          rw [ite_eq_left hne, ← hne]; exact agree t (hl t ht)
        cases p.1 with
        | none => exact agree t (hl t ht)
        | some w =>
          show (if t = d then w else a.regs t) = _
          rw [ite_eq_right hne]; exact agree t (hl t ht)
    | _ => cases ho

theorem step_call {fty : CType} {fv : Val} {vs : List Val} {stk stk' : Sel.Stack} (hst : RS X ctx.dm stk stk')
    {m m' : Mem} {s' : Sel.State} (hs : Sel.step ctx (.call fty fv vs stk) m = .ok (s', m')) :
    ∃ t', Sel.step (tctx X ctx.dm ctx) (.call fty fv vs stk') m = .ok (t', m') ∧ MS X ctx.dm s' t' := by
  simp only [Sel.step] at hs
  obtain ⟨p, m1, h1, h⟩ := bind_ok hs
  obtain ⟨fd, m2, h2, h⟩ := bind_ok h
  obtain ⟨br, m3, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  let a0 : Sel.Activation :=
    { fd := fd, params := br.2, pc := fd.body.entry, env := br.1, scopes := [], regs := Sel.Regs.init }
  obtain ⟨F, L, rel⟩ := rel_trBody (X := X) (dm := ctx.dm) fd.body
  refine ⟨.run (tact X ctx.dm a0 Sel.Regs.init) stk', ?_,
    .run (a := a0) rel (by rw [show F a0.pc = [] from rel.start]; exact .nil) (fun _ _ => rfl) hst⟩
  simp only [Sel.step]
  refine bind_ok_of h1 (bind_ok_of (Kit.lookupFun_map _ ctx h2) (bind_ok_of h3 ?_))
  simp only [tact, a0, mapFun, rel.entry]
  rfl

theorem step_ret {v : Val} {stk stk' : Sel.Stack} (hst : RS X ctx.dm stk stk') {m m' : Mem}
    {s' : Sel.State} (hs : Sel.step ctx (.ret v stk) m = .ok (s', m')) :
    ∃ t', Sel.step (tctx X ctx.dm ctx) (.ret v stk') m = .ok (t', m') ∧ MS X ctx.dm s' t' := by
  cases hst with
  | nil => simp only [Sel.step] at hs; exact (stuck_ok hs).elim
  | @cons f r' stk stk' F L rel hold agree hst =>
    simp only [Sel.step] at hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine ⟨.run (tact X ctx.dm { f.act with regs := f.act.regs.set f.d v } (r'.set f.d v)) stk', rfl,
      .run rel (hold v) (fun t ht => ?_) hst⟩
    show (if t = f.d then v else f.act.regs t) = (if t = f.d then v else r' t)
    split
    · rfl
    · rename_i hne; exact agree t ht hne

theorem final_eq {s t : Sel.State} (h : MS X dm s t) (m : Mem) :
    (Sel.lts (tctx X dm ctx)).final (t, m) = (Sel.lts ctx).final (s, m) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret v _ _ hst => cases hst <;> cases v <;> rfl

/-- The forward simulation of a program by its simplified form. -/
def sim (hX : Sel.xlen ctx = X) (hdm : DMOK ctx.dm X) : FwdSim (Sel.lts ctx) (Sel.lts (tctx X ctx.dm ctx)) where
  R := fun a b => MS X ctx.dm a.1 b.1 ∧ b.2 = a.2
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst he
    exact final_eq ctx hm _
  events := fun {a b} h => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨-, he⟩ := h
    dsimp only at he
    subst he
    rfl
  step := fun {a b a'} h hf hs => .inl (by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m0⟩ := b
    obtain ⟨s', m'⟩ := a'
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst m0
    have hs' : Sel.step ctx s m = .ok (s', m') := hs
    obtain ⟨t', ht, hm'⟩ : ∃ t', Sel.step (tctx X ctx.dm ctx) t m = .ok (t', m') ∧ MS X ctx.dm s' t' := by
      cases hm with
      | run rel hold agree hst => exact step_run ctx hX hdm rel hold agree hst hs'
      | call hst => exact step_call ctx hst hs'
      | ret hst => exact step_ret ctx hst hs'
    have hft : (Sel.lts (tctx X ctx.dm ctx)).final (t, m) = none := by rw [final_eq ctx hm]; exact hf
    exact ⟨0, (t', m'), (Sel.lts (tctx X ctx.dm ctx)).run_succ (s' := (t', m')) hft ht 0, hm', rfl⟩)

end Steps

/-! ## The theorem -/

/-- **Pass 4b is correct.** If the selected program starts up, so does its
simplified form, with the same memory; and if the selected program does not
fail, then neither does the simplified one, which terminates exactly when
the selected program does, with the same exit status and trace, and
otherwise produces the same trace prefixes. -/
theorem simplify_correct {t : safecc.Target} (ht : t ∈ safecc.Target.all) {prog : Sel.Program} {pf : Platform}
    {ctx : Ctx Graph} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Sel.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (Simplify.trProg t.xlen t.dataModel prog) pf = .ok (tctx t.xlen t.dataModel ctx, m, p) ∧
    (Sel.lts (tctx t.xlen t.dataModel ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Sel.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Sel.lts (tctx t.xlen t.dataModel ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Sel.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Sel.lts (tctx t.xlen t.dataModel ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Sel.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Sel.lts (tctx t.xlen t.dataModel ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨hd, -, -, -⟩ := SelStart.start_sel h
  have hdm := SelSim.dmok_all t ht
  rw [← hd] at hdm ⊢
  refine ⟨by unfold Simplify.trProg; rw [Kit.startProgram_map, h]; rfl, ?_⟩
  exact (sim ctx hdm.ptr hdm).preserves (Sel.lts_eventsGrow _) ⟨.call .nil, rfl⟩ hsafe

end safecc.Compiler.SimplifyProof
