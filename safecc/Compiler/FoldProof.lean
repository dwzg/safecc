-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Fold
import safecc.Compiler.SimplifyProof
import safecc.Compiler.FrameStart

/-!
# Pass 9b: the simulation proof

A forward simulation of the strict stack-pointer machine by itself, from a
program to the one with its addresses folded (`safecc.Compiler.Fold`). Every
step of the source is matched by exactly one step of the target, with the same
memory and the same slots.

In matching states the facts of the node hold in the registers of the source
(`Hold`), and every register needed there has the same value in both. Between
functions all registers but the temporaries `t0` to `t3` are the same.
-/

namespace safecc.Compiler.FoldProof

open safecc.C (Ident CType Ctx mainType startProgram Platform Mem Pointer Placement)
open Sel (Op)
open Stk (Instr Graph Place)
open Allocate (TSet)
open Fold
open Kit (mapFun mapCtx)
open AggProof (isAgg)
open StackProof (rbind_ok rbind_of rpure_ok)

/-! ## Registers and slots -/

/-- The registers and slots after a write. -/
theorem view_write (R S : Raw.Regs) (d : Nat) (v : Raw.Val) :
    Raw.view (Raw.write R S d v).1 (Raw.write R S d v).2 = (Raw.view R S).set d v := by
  funext l
  unfold Raw.view Raw.write Raw.Regs.set
  by_cases hd : d < 32
  · simp only [hd, ↓reduceIte]
    by_cases hl : l < 32
    · simp only [hl, ↓reduceIte]
    · simp only [hl, ↓reduceIte]
      split
      · omega
      · rfl
  · simp only [hd, ↓reduceIte]
    by_cases hl : l < 32
    · simp only [hl, ↓reduceIte]
      split
      · omega
      · rfl
    · simp only [hl, ↓reduceIte]
      by_cases e : l = d
      · simp [e]
      · have : l - 32 ≠ d - 32 := by omega
        simp [e, this]

theorem tracked_lt {l : Nat} (h : tracked l = true) : l < 32 := by
  apply Classical.byContradiction
  intro hl
  have h1 : (temps ||| args) < 2 ^ 32 := by decide
  have h2 := Nat.ge_two_pow_of_testBit h
  have h3 : 2 ^ 32 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 h2))

/-- Agreement of two register files on the registers of `L`. -/
def Ag (L : Nat → Prop) (R R' : Raw.Regs) : Prop := ∀ l, l < 32 → L l → R l = R' l

theorem Ag.view {L : Nat → Prop} {R R' : Raw.Regs} (h : Ag L R R') (S : Raw.Regs) {l : Nat} (hl : L l) :
    Raw.view R S l = Raw.view R' S l := by
  unfold Raw.view
  split
  · rename_i hlt; exact h l hlt hl
  · rfl

/-- The same value written to the same place. -/
theorem Ag.write {L L' : Nat → Prop} {R R' : Raw.Regs} (h : Ag L R R') (S : Raw.Regs) {d : Nat} (v : Raw.Val)
    (hl : ∀ l, L' l → d ≠ l → L l) :
    Ag L' (Raw.write R S d v).1 (Raw.write R' S d v).1 ∧ (Raw.write R' S d v).2 = (Raw.write R S d v).2 := by
  unfold Raw.write
  split
  · refine ⟨fun l hlt hL => ?_, rfl⟩
    show (if l = d then v else R l) = (if l = d then v else R' l)
    split
    · rfl
    · rename_i hne; exact h l hlt (hl l hL fun e => hne e.symm)
  · refine ⟨fun l hlt hL => h l hlt (hl l hL (by omega)), rfl⟩

theorem Ag.set {L L' : Nat → Prop} {R R' : Raw.Regs} (h : Ag L R R') {d : Nat} (v : Raw.Val)
    (hl : ∀ l, L' l → d ≠ l → L l) : Ag L' (R.set d v) (R'.set d v) := by
  intro l hlt hL
  show (if l = d then v else R l) = (if l = d then v else R' l)
  split
  · rfl
  · rename_i hne; exact h l hlt (hl l hL fun e => hne e.symm)

/-- No struct value is in a register. -/
def NA (R : Raw.Regs) : Prop := ∀ l, l < 32 → isAgg (R l) = false

theorem na_iff {R : Raw.Regs} : Stk.noAgg R = true ↔ NA R := by
  constructor
  · exact fun h l hl => FrameProof.noAgg_get h hl
  · intro h
    unfold Stk.noAgg
    refine List.all_eq_true.2 fun l hl => ?_
    have := h l (List.mem_range.1 hl)
    revert this
    cases R l <;> simp [isAgg]

/-- What the source may write, the target may. -/
theorem NA.write {R R' S : Raw.Regs} {d : Nat} {v : Raw.Val} (h : NA (Raw.write R S d v).1) (h' : NA R') :
    NA (Raw.write R' S d v).1 := by
  unfold Raw.write at h ⊢
  split at h
  · rename_i hd
    simp only [hd, ↓reduceIte]
    intro l hl
    have hv := h d hd
    simp only [Raw.Regs.set, ↓reduceIte] at hv ⊢
    split
    · exact hv
    · exact h' l hl
  · rename_i hd
    simp only [hd, ↓reduceIte]; exact h'

theorem NA.set {R R' : Raw.Regs} {d : Nat} {v : Raw.Val} (hd : d < 32) (h : NA (R.set d v)) (h' : NA R') :
    NA (R'.set d v) := by
  have := NA.write (R := R) (R' := R') (S := Raw.Regs.init) (d := d) (v := v)
    (by simpa [Raw.write, hd] using h) h'
  simpa [Raw.write, hd] using this

/-! ## Facts -/

section Eval

variable {ctx : Ctx Graph}

/-- What the facts say. -/
def Hold (X : Nat) (F : Facts) (r : Raw.Regs) : Prop :=
  ∀ p ∈ F, (r p.2.1).isWord = true ∧
    r p.1 = .int (((r p.2.1).bits X + Sel.ofInt X p.2.2) % 2 ^ X)

theorem Hold.nil {X : Nat} {r : Raw.Regs} : Hold X [] r := nofun

theorem Hold.kill {X : Nat} {F : Facts} {r : Raw.Regs} (h : Hold X F r) (d : Nat) (v : Raw.Val) :
    Hold X (Fold.kill d F) (r.set d v) := by
  intro p hp
  obtain ⟨hp, hc⟩ := List.mem_filter.1 hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  have := h p hp
  simpa [Raw.Regs.set, hc.1, hc.2] using this

/-- The address stays the same with the base and the offset of a fact. -/
theorem addr_ok {X : Nat} {F : Facts} {r : Raw.Regs} (h : Hold X F r) {a : Nat} (c : Int)
    (hw : (r a).isWord = true) : (r (addr F a c).1).isWord = true ∧
      (Sel.ofInt X (((r (addr F a c).1).bits X : Nat) + (addr F a c).2) = Sel.ofInt X (((r a).bits X : Nat) + c)) ∧
      ((r (addr F a c).1).bits X + Sel.ofInt X (addr F a c).2) % 2 ^ X = ((r a).bits X + Sel.ofInt X c) % 2 ^ X := by
  unfold addr
  split
  · rename_i b c' hl
    split
    · obtain ⟨h1, h2⟩ := h _ (SimplifyProof.lookup_pair hl)
      dsimp only at h1 h2 ⊢
      refine ⟨h1, ?_, ?_⟩
      · rw [h2]
        simp only [Raw.Val.bits, Nat.mod_mod]
        exact (SimplifyProof.ofInt_add X _ c' c).symm
      · rw [h2]
        simp only [Raw.Val.bits, Nat.mod_mod]
        exact (SimplifyProof.add_add X _ c' c).symm
    · exact ⟨hw, rfl, rfl⟩
  · exact ⟨hw, rfl, rfl⟩

theorem rstuck {α : Type} {msg : String} {M M' : Raw.Mem} {a : α} (h : (Raw.stuck msg : Raw.Act α) M = .ok (a, M')) :
    False := by cases h

/-- **A folded operation does what the operation does**, where that
succeeds. -/
theorem foldOp_ok {F : Facts} {r : Raw.Regs} (h : Hold (Raw.xlen ctx) F r) {o : Op} {M M' : Raw.Mem}
    {v : Option Raw.Val} (he : Raw.Op.eval ctx [] r o M = .ok (v, M')) :
    Raw.Op.eval ctx [] r (foldOp F o) M = .ok (v, M') := by
  cases o with
  | alui o d a c =>
    cases o <;> first | exact he | skip
    simp only [Raw.Op.eval] at he
    split at he
    · rename_i hw
      obtain ⟨h1, -, h3⟩ := addr_ok h c hw
      simp only [foldOp, Raw.Op.eval, h1, ↓reduceIte]
      simp only [Sel.AluOp.eval] at he ⊢
      rw [h3]; exact he
    · exact (rstuck he).elim
  | mv d a =>
    simp only [foldOp]
    split
    · rename_i b c hl
      obtain ⟨h1, h2⟩ := h _ (SimplifyProof.lookup_pair hl)
      dsimp only at h1 h2
      simp only [Raw.Op.eval] at he ⊢
      rw [h2] at he
      simp only [h1, ↓reduceIte]
      exact he
    · exact he
  | load d t a c =>
    simp only [Raw.Op.eval] at he
    split at he
    · rename_i hw
      obtain ⟨h1, h2, -⟩ := addr_ok h c hw
      simp only [foldOp, Raw.Op.eval, h1, ↓reduceIte]
      rw [h2]; exact he
    · exact (rstuck he).elim
  | store t a c b =>
    simp only [Raw.Op.eval] at he
    split at he
    · rename_i hw
      obtain ⟨h1, h2, -⟩ := addr_ok h c hw
      simp only [foldOp, Raw.Op.eval, h1, ↓reduceIte]
      rw [h2]; exact he
    · exact (rstuck he).elim
  | _ => exact he

theorem foldOp_dest (F : Facts) (o : Op) : (foldOp F o).dest = o.dest := by
  cases o with
  | alui o d a c => cases o <;> rfl
  | mv d a => simp only [foldOp]; split <;> rfl
  | _ => rfl

theorem foldOp_call (F : Facts) (o : Op) : SelSim.Op.isCall (foldOp F o) = SelSim.Op.isCall o := by
  cases o with
  | alui o d a c => cases o <;> rfl
  | mv d a => simp only [foldOp]; split <;> rfl
  | _ => rfl

/-- An operation depends on the registers and slots it reads. -/
theorem eval_congr {o : Op} {r r' : Raw.Regs} (hu : ∀ u ∈ Allocate.Op.uses o, r u = r' u) :
    Raw.Op.eval ctx [] r' o = Raw.Op.eval ctx [] r o := by
  cases o <;> simp only [Allocate.Op.uses, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hu <;> simp only [Raw.Op.eval, hu]

theorem eval_some {o : Op} {r : Raw.Regs} {M M' : Raw.Mem} {v : Option Raw.Val}
    (h : Raw.Op.eval ctx [] r o M = .ok (v, M')) {d : Nat} (hd : o.dest = some d) : ∃ w, v = some w := by
  cases o with
  | store => cases hd
  | vstore => cases hd
  | call => cases h
  | toInt d a b =>
    simp only [Raw.Op.eval] at h
    cases hv : r a <;> rw [hv] at h <;> first | exact ⟨_, (rpure_ok h).1⟩ | exact (rstuck h).elim
  | toPtr d a =>
    simp only [Raw.Op.eval] at h
    cases hv : r a <;> rw [hv] at h <;> first | exact ⟨_, (rpure_ok h).1⟩ | exact (rstuck h).elim
  | _ =>
    simp only [Raw.Op.eval] at h
    first
      | exact ⟨_, (rpure_ok h).1⟩
      | (split at h
         · first
            | exact ⟨_, (rpure_ok h).1⟩
            | (obtain ⟨_, _, _, h⟩ := rbind_ok h; exact ⟨_, (rpure_ok h).1⟩)
         · exact (rstuck h).elim)
      | (obtain ⟨_, _, _, h⟩ := rbind_ok h; exact ⟨_, (rpure_ok h).1⟩)

/-- What is known after an operation. -/
theorem after_op {F : Facts} {r : Raw.Regs} (h : Hold (Raw.xlen ctx) F r) {o : Op} {s : Nat} {M M' : Raw.Mem}
    {v : Option Raw.Val} (he : Raw.Op.eval ctx [] r o M = .ok (v, M')) :
    (∀ d w, o.dest = some d → v = some w → Hold (Raw.xlen ctx) (after F (.op o s)) (r.set d w)) ∧
      (o.dest = none → Hold (Raw.xlen ctx) (after F (.op o s)) r) := by
  by_cases hadd : ∃ d a c, o = .alui .add d a c
  · obtain ⟨d, a, c, rfl⟩ := hadd
    refine ⟨fun d' w hd hw => ?_, nofun⟩
    cases hd
    subst hw
    simp only [Raw.Op.eval] at he
    split at he
    · rename_i hword
      cases (rpure_ok he).1
      simp only [after]
      split
      · rename_i hc
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only [Raw.Regs.set, hc.1, ↓reduceIte, hword, true_and]
          rfl
        · exact h.kill _ _ p hp
      · exact h.kill _ _
    · exact (rstuck he).elim
  by_cases hcall : ∃ d fty f args, o = .call d fty f args
  · obtain ⟨d, fty, f, args, rfl⟩ := hcall
    cases he
  have ha : after F (.op o s) = match o.dest with | some d => Fold.kill d F | none => F := by
    cases o with
    | alui o d a c => cases o <;> first | rfl | exact (hadd ⟨_, _, _, rfl⟩).elim
    | call => exact (hcall ⟨_, _, _, _, rfl⟩).elim
    | _ => rfl
  refine ⟨fun d w hd hw => ?_, fun hd => ?_⟩
  · rw [ha, hd]; exact h.kill _ _
  · rw [ha, hd]; exact h

end Eval

/-! ## Bodies -/

/-- The facts at a node. -/
def factsAt (g : Graph) (n : Nat) : Facts := (analyse g).1.getD n []

/-- The registers and slots needed at a node. -/
def Need (g : Graph) (n l : Nat) : Prop := tracked l = false ∨ TSet.mem ((analyse g).2.getD n 0) l = true

/-- All but the temporaries. -/
def Kept (l : Nat) : Prop := TSet.mem temps l = false

/-- Whether an instruction leaves the function. -/
def leaves : Instr → Bool
  | .op (.call ..) _ | .ret .. | .exit => true
  | _ => false

/-- What the check says of the instruction `i` at node `n`, with `i'` its
folded form and `j` the one of the target. -/
structure Node (g : Graph) (n : Nat) (i i' j : Instr) : Prop where
  slot : noSlot i = true
  facts : ∀ X, ∀ s ∈ succs i, ∀ r, Hold X (after (factsAt g n) i') r → Hold X (factsAt g s) r
  call : ∀ d fty f as s, i = .op (.call d fty f as) s → ∀ l, Need g s l → Kept l
  code : (j = i' ∧ (∀ u ∈ uses i', Need g n u) ∧ (leaves i' = true → ∀ l, Kept l → Need g n l) ∧
      (leaves i' = false → ∀ s ∈ succs i, ∀ l, Need g s l → dest i' ≠ some l → Need g n l)) ∨
    ∃ o s d, i' = .op o s ∧ j = .op (.mv d d) s ∧ o.dest = some d ∧ SelSim.Op.isCall o = false ∧
      (∀ (ctx : Ctx Graph) r M v M', Raw.Op.eval ctx [] r o M = .ok (v, M') → M' = M) ∧
      ¬ Need g s d ∧ ∀ l, Need g s l → Need g n l

theorem foldI_succs (F : Facts) (i : Instr) : succs (foldI F i) = succs i := by cases i <;> rfl

theorem mem_liveOut {N : Array TSet} {i : Instr} {s : Nat} (hs : s ∈ succs i) {l : Nat}
    (h : TSet.mem (N.getD s 0) l) : TSet.mem (liveOut N i) l :=
  Allocate.mem_liveOut_foldl_of N _ 0 l (.inr ⟨s, hs, h⟩)

theorem noTemps_ok {g : Graph} {n : Nat} (h : noTemps ((analyse g).2.getD n 0) = true) {l : Nat}
    (hl : Need g n l) : Kept l := by
  unfold Kept
  cases ht : TSet.mem temps l with
  | false => rfl
  | true =>
    rcases hl with hl | hl
    · simp only [tracked, TSet.mem_or, ht, Bool.true_or] at hl; cases hl
    · have h1 := beq_iff_eq.1 h
      have : (((analyse g).2.getD n 0) &&& temps).testBit l = true := by
        rw [Nat.testBit_and]; simp only [TSet.mem] at hl ht; rw [hl, ht]; rfl
      rw [h1, Nat.zero_testBit] at this; cases this

/-- What the check gives at a node. -/
theorem node_ok {g : Graph} (h : okBody g = true) {n : Nat} {i : Instr} (hi : g.code[n]? = some i) :
    ∃ j, (trBody g).code[n]? = some j ∧ Node g n i (foldI (factsAt g n) i) j := by
  refine ⟨drop (analyse g).2 (foldI (factsAt g n) i), by
    simp [trBody, trWith, Array.getElem?_mapIdx, hi, factsAt], ?_⟩
  simp only [okBody, bodyOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hn := h.2 n (Array.getElem?_eq_some_iff.1 hi).1
  simp only [hi, Bool.and_eq_true, List.all_eq_true] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
  have hsub : ∀ l, TSet.mem (need (analyse g).2 (foldI (factsAt g n) i)) l = true → Need g n l := by
    intro l hl
    cases ht : tracked l with
    | false => exact .inl ht
    | true =>
      refine .inr (TSet.subset_mem h3 ?_)
      show Nat.testBit _ _ = true
      rw [Nat.testBit_and]
      have h5 : (temps ||| args).testBit l = true := ht
      have h6 : (need (analyse g).2 (foldI (factsAt g n) i)).testBit l = true := hl
      rw [h5, Bool.and_true]
      exact h6
  refine ⟨h1, fun X s hs r hr => ?_, ?_, ?_⟩
  · have := h2 s hs
    simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at this
    show Hold X ((analyse g).1.getD s []) r
    rcases this with e | e
    · rw [e]; exact .nil
    · rw [e]; exact hr
  · rintro d fty f as s rfl l hl
    exact noTemps_ok h4 hl
  · have hsc := foldI_succs (factsAt g n) i
    generalize foldI (factsAt g n) i = i' at hsub hsc ⊢
    unfold drop
    split
    · rename_i hd
      refine .inr ?_
      have hneed : need (analyse g).2 i' = liveOut (analyse g).2 i' := by unfold need; simp only [hd, ↓reduceIte]
      rw [hneed] at hsub
      have hlive : ∀ s ∈ succs i', ∀ l, Need g s l → Need g n l := fun s hs l hl => by
        rcases hl with hl | hl
        · exact .inl hl
        · exact hsub l (mem_liveOut hs hl)
      have hnot : ∀ s ∈ succs i', ∀ d, tracked d = true → TSet.mem (liveOut (analyse g).2 i') d = false →
          ¬ Need g s d := fun s hs d h1 h2 hl => by
        rcases hl with hl | hl
        · rw [h1] at hl; cases hl
        · have := mem_liveOut hs hl
          rw [h2] at this; cases this
      cases i' with
      | op o s =>
        cases o with
        | alui o d a c =>
          cases o <;> first | (cases hd; done) | skip
          simp only [dead, Bool.and_eq_true, Bool.not_eq_true'] at hd
          refine ⟨_, s, d, rfl, rfl, rfl, rfl, fun ctx r M v M' he => ?_, hnot s (List.mem_singleton_self s) d hd.1 hd.2,
            hlive s (List.mem_singleton_self s)⟩
          simp only [Raw.Op.eval] at he
          split at he
          · exact (rpure_ok he).2
          · exact (rstuck he).elim
        | mv d a =>
          simp only [dead, Bool.and_eq_true, Bool.not_eq_true'] at hd
          exact ⟨_, s, d, rfl, rfl, rfl, rfl, fun ctx r M v M' he => (rpure_ok he).2,
            hnot s (List.mem_singleton_self s) d hd.1 hd.2, hlive s (List.mem_singleton_self s)⟩
        | _ => cases hd
      | _ => cases hd
    · rename_i hd
      refine .inl ⟨rfl, fun u hu => hsub u ?_, fun hlv l hl => ?_, fun hlv s hs l hl hne => ?_⟩
      · simp only [need, hd, Bool.false_eq_true, ↓reduceIte, TSet.mem_or, Bool.or_eq_true]
        exact .inl (by rw [TSet.mem_ofList]; exact List.contains_iff_mem.2 hu)
      · cases ht : tracked l with
        | false => exact .inl ht
        | true =>
          refine hsub l ?_
          have ha : TSet.mem args l = true := by
            simp only [tracked, TSet.mem_or, Bool.or_eq_true] at ht
            rcases ht with ht | ht
            · rw [hl] at ht; cases ht
            · exact ht
          simp only [need, hd, Bool.false_eq_true, ↓reduceIte, TSet.mem_or, Bool.or_eq_true]
          refine .inr ?_
          cases i' with
          | op o s => cases o <;> first | exact ha | cases hlv
          | ret => exact ha
          | exit => exact ha
          | _ => cases hlv
      · rcases hl with hl | hl
        · exact .inl hl
        · refine hsub l ?_
          simp only [need, hd, Bool.false_eq_true, ↓reduceIte, TSet.mem_or, Bool.or_eq_true]
          refine .inr ?_
          have h5 := TSet.mem_eraseOpt_of _ (dest i') l (mem_liveOut (hsc ▸ hs) hl) hne
          cases i' with
          | op o s => cases o <;> first | exact h5 | cases hlv
          | ret => cases hlv
          | exit => cases hlv
          | _ => exact h5

theorem entry_ok {g : Graph} (h : okBody g = true) : factsAt g g.entry = [] ∧ ∀ l, Need g g.entry l → Kept l := by
  simp only [okBody, bodyOk, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, fun l hl => noTemps_ok h.1.2 hl⟩

/-! ## Matching states -/

/-- The context of the translated program. -/
abbrev tctx (ctx : Ctx Graph) : Ctx Graph := mapCtx trBody ctx

/-- The activation of the translated function. -/
def tact (a : Stk.Activation) : Stk.Activation := { a with fd := mapFun trBody a.fd }

/-- A waiting activation: nothing is known at its node, and none of the
temporaries is needed there. -/
structure Wait (a : Stk.Activation) : Prop where
  ok : okBody a.fd.body = true
  facts : ∀ X r, Hold X (factsAt a.fd.body a.pc) r
  need : ∀ l, Need a.fd.body a.pc l → Kept l

/-- Matching machine states. -/
inductive MS (X : Nat) : Stk.State → Stk.State → Prop
  | run {a : Stk.Activation} {R R' : Raw.Regs} {stk : List Stk.Activation} (ok : okBody a.fd.body = true)
      (hold : Hold X (factsAt a.fd.body a.pc) (Raw.view R a.slots)) (ag : Ag (Need a.fd.body a.pc) R R')
      (na : NA R') (hst : ∀ b ∈ stk, Wait b) : MS X (.run a R stk) (.run (tact a) R' (stk.map tact))
  | call {fty : CType} {fv : Raw.Val} {R R' : Raw.Regs} {stk : List Stk.Activation} (ag : Ag Kept R R')
      (na : NA R') (hst : ∀ b ∈ stk, Wait b) : MS X (.call fty fv R stk) (.call fty fv R' (stk.map tact))
  | ret {R R' : Raw.Regs} {stk : List Stk.Activation} (ag : Ag Kept R R') (na : NA R')
      (hst : ∀ b ∈ stk, Wait b) : MS X (.ret R stk) (.ret R' (stk.map tact))

theorem MS.noAgg {X : Nat} {s t : Stk.State} (h : MS X s t) : Stk.noAgg t.regs = true := by
  cases h with
  | run _ _ _ na => exact na_iff.2 na
  | call _ na => exact na_iff.2 na
  | ret _ na => exact na_iff.2 na

/-! ## Steps -/

section Steps

variable {ctx : Ctx Graph}

theorem eval_tctx (o : Op) (r : Raw.Regs) : Raw.Op.eval (tctx ctx) [] r o = Raw.Op.eval ctx [] r o := by
  cases o <;> rfl

theorem foldPlace_uses (F : Facts) : ∀ p, (∀ l, p ≠ .slot l) → ∀ l, foldPlace F p ≠ .slot l
  | .mem .., _, _ => nofun
  | .buf _, _, _ => nofun
  | .frame _, _, _ => nofun
  | .slot l, h, _ => absurd rfl (h l)

/-- The address of a place with what is known of its base. -/
theorem memAddr_fold {F : Facts} {r : Raw.Regs} (h : Hold (Raw.xlen ctx) F r) {a : Nat} {c : Int}
    (hw : (r a).isWord = true) : (r (addr F a c).1).isWord = true ∧
      Stk.memAddr ctx r (addr F a c).1 (addr F a c).2 = Stk.memAddr ctx r a c := by
  obtain ⟨h1, h2, -⟩ := addr_ok h c hw
  exact ⟨h1, h2⟩

/-- How the target reads the registers a place uses. -/
theorem place_view {F : Facts} {r r' : Raw.Regs} {p : Place} (hu : ∀ u ∈ placeUses (foldPlace F p), r u = r' u)
    {a : Nat} {c : Int} (hp : p = .mem a c) : r' (addr F a c).1 = r (addr F a c).1 := by
  subst hp
  exact (hu _ (List.mem_singleton_self _)).symm

theorem placeAligned_fold {F : Facts} {r r' : Raw.Regs} (h : Hold (Raw.xlen ctx) F r) {al : Nat} {p : Place}
    (hu : ∀ u ∈ placeUses (foldPlace F p), r u = r' u) (ha : Stk.placeAligned ctx r al p = true) :
    Stk.placeAligned (tctx ctx) r' al (foldPlace F p) = true := by
  cases p with
  | mem a c =>
    have e := place_view hu rfl
    simp only [Stk.placeAligned, Bool.and_eq_true] at ha
    obtain ⟨h1, h2⟩ := memAddr_fold (ctx := ctx) h (c := c) ha.1
    simp only [foldPlace, Stk.placeAligned, Bool.and_eq_true]
    refine ⟨by rw [e]; exact h1, ?_⟩
    have e2 : Stk.memAddr (tctx ctx) r' (addr F a c).1 (addr F a c).2 = Stk.memAddr ctx r a c := by
      rw [← h2]; unfold Stk.memAddr; rw [e]; rfl
    rw [e2]; exact ha.2
  | _ => rfl

theorem readPlace_fold {F : Facts} {r r' : Raw.Regs} (h : Hold (Raw.xlen ctx) F r) (hg : r Stk.gp = r' Stk.gp)
    (ht : r Stk.tp = r' Stk.tp)
    {p : Place} (hs : ∀ l, p ≠ .slot l) (hu : ∀ u ∈ placeUses (foldPlace F p), r u = r' u) {n : Nat}
    {M M' : Raw.Mem} {bs : List UInt8} (hr : Stk.readPlace ctx r p n M = .ok (bs, M')) :
    Stk.readPlace (tctx ctx) r' (foldPlace F p) n M = .ok (bs, M') := by
  cases p with
  | mem a c =>
    have e := place_view hu rfl
    simp only [Stk.readPlace] at hr
    split at hr
    · rename_i hw
      obtain ⟨h1, h2⟩ := memAddr_fold (ctx := ctx) h (c := c) hw
      have e2 : Stk.memAddr (tctx ctx) r' (addr F a c).1 (addr F a c).2 = Stk.memAddr ctx r a c := by
        rw [← h2]; unfold Stk.memAddr; rw [e]; rfl
      simp only [foldPlace, Stk.readPlace, e, h1, ↓reduceIte, e2]
      exact hr
    · exact (rstuck hr).elim
  | buf off =>
    simp only [foldPlace, Stk.readPlace] at hr ⊢
    rw [← hg]; exact hr
  | slot l => exact absurd rfl (hs l)
  | frame off =>
    simp only [foldPlace, Stk.readPlace, Stk.frameAddr] at hr ⊢
    rw [← ht]; exact hr

theorem writePlace_fold {F : Facts} {R R' S : Raw.Regs} (h : Hold (Raw.xlen ctx) F (Raw.view R S))
    (hg : R Stk.gp = R' Stk.gp) (ht : R Stk.tp = R' Stk.tp)
    {p : Place} (hs : ∀ l, p ≠ .slot l) (hu : ∀ u ∈ placeUses (foldPlace F p), Raw.view R S u = Raw.view R' S u)
    {bs : List UInt8} {M M' : Raw.Mem} {w : Raw.Regs × Raw.Regs}
    (hr : Stk.writePlace ctx R S p bs M = .ok (w, M')) :
    w = (R, S) ∧ Stk.writePlace (tctx ctx) R' S (foldPlace F p) bs M = .ok ((R', S), M') := by
  cases p with
  | mem a c =>
    have e := place_view hu rfl
    simp only [Stk.writePlace] at hr
    split at hr
    · rename_i hw
      obtain ⟨h1, h2⟩ := memAddr_fold (ctx := ctx) h (c := c) hw
      have e2 : Stk.memAddr (tctx ctx) (Raw.view R' S) (addr F a c).1 (addr F a c).2 =
          Stk.memAddr ctx (Raw.view R S) a c := by
        rw [← h2]; unfold Stk.memAddr; rw [e]; rfl
      obtain ⟨u, M1, h3, hr⟩ := rbind_ok hr
      obtain ⟨u2, M2, h4, hr⟩ := rbind_ok hr
      obtain ⟨rfl, rfl⟩ := rpure_ok hr
      refine ⟨rfl, ?_⟩
      simp only [foldPlace, Stk.writePlace, e, h1, ↓reduceIte, e2]
      rw [rbind_of (show Raw.access _ _ M = _ from h3), rbind_of h4]
      rfl
    · exact (rstuck hr).elim
  | buf off =>
    simp only [Stk.writePlace] at hr
    cases hg' : R Stk.gp with
    | int g =>
      rw [hg'] at hr
      obtain ⟨u2, M2, h4, hr⟩ := rbind_ok hr
      obtain ⟨rfl, rfl⟩ := rpure_ok hr
      refine ⟨rfl, ?_⟩
      simp only [foldPlace, Stk.writePlace, ← hg, hg']
      rw [rbind_of h4]
      rfl
    | _ => rw [hg'] at hr; exact (rstuck hr).elim
  | slot l => exact absurd rfl (hs l)
  | frame off =>
    have e : Raw.view R S Stk.tp = Raw.view R' S Stk.tp := ht
    simp only [Stk.writePlace] at hr
    obtain ⟨u, M1, h3, hr⟩ := rbind_ok hr
    obtain ⟨u2, M2, h4, hr⟩ := rbind_ok hr
    obtain ⟨rfl, rfl⟩ := rpure_ok hr
    refine ⟨rfl, ?_⟩
    simp only [foldPlace, Stk.writePlace]
    rw [rbind_of (show Stk.frameAddr (tctx ctx) (Raw.view R' S) off M = .ok (u, M1) by
      unfold Stk.frameAddr at h3 ⊢; rw [← e]; exact h3), rbind_of h4]
    rfl

theorem mem_wait {stk : List Stk.Activation} (h : ∀ b ∈ stk, Wait b) {a : Stk.Activation} (ha : Wait a) :
    ∀ b ∈ a :: stk, Wait b := fun b hb => by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ha
  · exact h b hb

/-- The register that a step sets to a word. -/
theorem na_int {R' : Raw.Regs} (h : NA R') (d n : Nat) : NA (R'.set d (.int n)) := fun l hl => by
  simp only [Raw.Regs.set]
  split
  · rfl
  · exact h l hl

/-- The stack pointer after an allocation. -/
theorem alloc_eq {n : Nat} {R R1 : Raw.Regs} {M M1 : Raw.Mem} (h : Stk.alloc n R M = .ok (R1, M1)) :
    ∃ p, R1 = R.set Stk.sp (.int p) ∧ ∀ R', R Stk.sp = R' Stk.sp →
      Stk.alloc n R' M = .ok (R'.set Stk.sp (.int p), M1) := by
  unfold Stk.alloc at h
  cases hp : R Stk.sp with
  | int p =>
    rw [hp] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hlt
      cases h
      refine ⟨_, rfl, fun R' e => ?_⟩
      unfold Stk.alloc
      rw [← e]
      simp only [hlt, ↓reduceIte]
  | _ => rw [hp] at h; exact (rstuck h).elim

/-- And after a release. -/
theorem free_eq {n : Nat} {R R1 : Raw.Regs} {M M1 : Raw.Mem} (h : Stk.free ctx n R M = .ok (R1, M1)) :
    ∃ p, R1 = R.set Stk.sp (.int p) ∧ ∀ R', R Stk.sp = R' Stk.sp →
      Stk.free (tctx ctx) n R' M = .ok (R'.set Stk.sp (.int p), M1) := by
  unfold Stk.free at h
  cases hp : R Stk.sp with
  | int p =>
    rw [hp] at h
    dsimp only at h
    split at h
    · rename_i hlt
      obtain ⟨u, M2, h1, h2⟩ := rbind_ok h
      obtain ⟨rfl, rfl⟩ := rpure_ok h2
      refine ⟨_, rfl, fun R' e => ?_⟩
      unfold Stk.free
      rw [← e]
      simp only [show p + n < 2 ^ Raw.xlen (tctx ctx) from hlt, ↓reduceIte]
      rw [rbind_of h1]
      rfl
    · exact (rstuck h).elim
  | _ => rw [hp] at h; exact (rstuck h).elim

theorem view_set_sp (R S : Raw.Regs) (v : Raw.Val) :
    Raw.view (R.set Stk.sp v) S = (Raw.view R S).set Stk.sp v := by
  have := view_write R S Stk.sp v
  simpa [Raw.write, show Stk.sp < 32 by decide] using this

/-- A step at an operation other than a call. -/
theorem step_op_eq {a : Stk.Activation} {R : Raw.Regs} {stk : List Stk.Activation} {o : Op} {s : Nat}
    (hi : a.fd.body.code[a.pc]? = some (.op o s)) (hnc : SelSim.Op.isCall o = false) (M : Raw.Mem) :
    Stk.step ctx (.run a R stk) M = (do
      let v ← Raw.Op.eval ctx [] (Raw.view R a.slots) o
      let w := Raw.setDest R a.slots o.dest v
      pure (Stk.State.run { a with pc := s, slots := w.2 } w.1 stk)) M := by
  cases o with
  | call => cases hnc
  | _ => simp only [Stk.step, hi]

theorem step_op_inv {a : Stk.Activation} {R : Raw.Regs} {stk : List Stk.Activation} {o : Op} {s : Nat}
    (hi : a.fd.body.code[a.pc]? = some (.op o s)) (hnc : SelSim.Op.isCall o = false) {M M' : Raw.Mem}
    {s' : Stk.State} (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    ∃ v, Raw.Op.eval ctx [] (Raw.view R a.slots) o M = .ok (v, M') ∧
      s' = .run { a with pc := s, slots := (Raw.setDest R a.slots o.dest v).2 }
        (Raw.setDest R a.slots o.dest v).1 stk := by
  rw [step_op_eq hi hnc] at h
  obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  exact ⟨v, h1, rfl⟩

theorem step_op_of {a : Stk.Activation} {R : Raw.Regs} {stk : List Stk.Activation} {o : Op} {s : Nat}
    (hi : a.fd.body.code[a.pc]? = some (.op o s)) (hnc : SelSim.Op.isCall o = false) {M M' : Raw.Mem}
    {v : Option Raw.Val} (h : Raw.Op.eval ctx [] (Raw.view R a.slots) o M = .ok (v, M')) :
    Stk.step ctx (.run a R stk) M = .ok (.run { a with pc := s, slots := (Raw.setDest R a.slots o.dest v).2 }
        (Raw.setDest R a.slots o.dest v).1 stk, M') := by
  rw [step_op_eq hi hnc, rbind_of h]
  rfl

theorem step_run {a : Stk.Activation} {R R' : Raw.Regs} {stk : List Stk.Activation}
    (ok : okBody a.fd.body = true) (hold : Hold (Raw.xlen ctx) (factsAt a.fd.body a.pc) (Raw.view R a.slots))
    (ag : Ag (Need a.fd.body a.pc) R R') (na : NA R') (hst : ∀ b ∈ stk, Wait b)
    {M M' : Raw.Mem} {s' : Stk.State} (hs : Stk.step ctx (.run a R stk) M = .ok (s', M'))
    (hna : NA s'.regs) :
    ∃ t', Stk.step (tctx ctx) (.run (tact a) R' (stk.map tact)) M = .ok (t', M') ∧ MS (Raw.xlen ctx) s' t' := by
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Stk.step, hi] at hs; exact (rstuck hs).elim
  | some i =>
  obtain ⟨j, hj, hn⟩ := node_ok ok hi
  have hc : (tact a).fd.body.code[(tact a).pc]? = some j := hj
  have hview : ∀ l, Need a.fd.body a.pc l → Raw.view R a.slots l = Raw.view R' a.slots l := fun l h => ag.view _ h
  have hut : ∀ l, tracked l = false → l < 32 → R l = R' l := fun l h hl => ag l hl (.inl h)
  have hsp : R Stk.sp = R' Stk.sp := hut _ (by decide) (by decide)
  have hgp : R Stk.gp = R' Stk.gp := hut _ (by decide) (by decide)
  have htp : R Stk.tp = R' Stk.tp := hut _ (by decide) (by decide)
  rcases hn.code with ⟨rfl, hu, hlv, hl⟩ | ⟨o, s, d, ho, rfl, hd, hnc, hpure, hnl, hl⟩
  · have hu' : ∀ u ∈ uses (foldI (factsAt a.fd.body a.pc) i), Raw.view R a.slots u = Raw.view R' a.slots u :=
      fun u h => hview u (hu u h)
    cases i with
    | jump n s =>
      simp only [Stk.step, hi] at hs
      obtain ⟨R1, M1, h1, h⟩ := rbind_ok hs
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      obtain ⟨p, rfl, h2⟩ := free_eq h1
      refine ⟨.run (tact { a with pc := s }) (R'.set Stk.sp (.int p)) (stk.map tact), ?_, .run ok ?_ ?_ (na_int na _ _) hst⟩
      · simp only [Stk.step, hc, foldI]
        rw [rbind_of (h2 R' hsp)]; rfl
      · rw [view_set_sp]
        exact hn.facts _ s (List.mem_singleton_self s) _ (hold.kill _ _)
      · exact ag.set _ fun l h _ => hl rfl s (List.mem_singleton_self s) l h nofun
    | alloc n s =>
      simp only [Stk.step, hi] at hs
      obtain ⟨R1, M1, h1, h⟩ := rbind_ok hs
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      obtain ⟨p, rfl, h2⟩ := alloc_eq h1
      refine ⟨.run (tact { a with pc := s }) (R'.set Stk.sp (.int p)) (stk.map tact), ?_, .run ok ?_ ?_ (na_int na _ _) hst⟩
      · simp only [Stk.step, hc, foldI]
        rw [rbind_of (h2 R' hsp)]; rfl
      · rw [view_set_sp]
        exact hn.facts _ s (List.mem_singleton_self s) _ (hold.kill _ _)
      · exact ag.set _ fun l h _ => hl rfl s (List.mem_singleton_self s) l h nofun
    | cond t s1 s2 =>
      simp only [Stk.step, hi] at hs
      have ht : Raw.view R a.slots t = Raw.view R' a.slots t := hu' t (List.mem_singleton_self t)
      split at hs
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := rpure_ok hs
        have hm : (if (Raw.view R a.slots t).bits (Raw.xlen ctx) != 0 then s1 else s2) ∈
            succs (.cond t s1 s2) := by split <;> simp [succs]
        refine ⟨.run (tact { a with pc := if (Raw.view R a.slots t).bits (Raw.xlen ctx) != 0 then s1 else s2 }) R'
          (stk.map tact), ?_, .run ok (hn.facts _ _ hm _ hold)
            (fun l h h2 => ag l h (hl rfl _ hm l h2 nofun)) na hst⟩
        have hw' : (Raw.view R' a.slots t).isWord = true := ht ▸ hw
        simp only [Stk.step, hc, foldI, show (tact a).slots = a.slots from rfl, hw', ↓reduceIte]
        rw [ht]; rfl
      · exact (rstuck hs).elim
    | jumpTable t cases dflt =>
      simp only [Stk.step, hi] at hs
      have ht : Raw.view R a.slots t = Raw.view R' a.slots t := hu' t (List.mem_singleton_self t)
      split at hs
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := rpure_ok hs
        have hm : (cases.lookup ((Raw.view R a.slots t).bits (Raw.xlen ctx))).getD dflt ∈
            succs (.jumpTable t cases dflt) := AllocProof.lookup_getD_mem
        refine ⟨.run (tact { a with pc := (cases.lookup ((Raw.view R a.slots t).bits (Raw.xlen ctx))).getD dflt }) R'
          (stk.map tact), ?_, .run ok (hn.facts _ _ hm _ hold)
            (fun l h h2 => ag l h (hl rfl _ hm l h2 nofun)) na hst⟩
        have hw' : (Raw.view R' a.slots t).isWord = true := ht ▸ hw
        simp only [Stk.step, hc, foldI, show (tact a).slots = a.slots from rfl, hw', ↓reduceIte]
        rw [ht]; rfl
      · exact (rstuck hs).elim
    | ret n t =>
      simp only [Stk.step, hi] at hs
      obtain ⟨R1, M1, h1, h⟩ := rbind_ok hs
      obtain ⟨v, M2, h2, h⟩ := rbind_ok h
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      obtain ⟨p, rfl, h3⟩ := free_eq h1
      have ht : t.map (Raw.view R' a.slots) = t.map (Raw.view R a.slots) := by
        cases t with
        | none => rfl
        | some t => simp [hu' t (List.mem_singleton_self t)]
      have hk : Ag Kept R R' := fun l h h2 => ag l h (hlv rfl l h2)
      refine ⟨.ret ((R'.set Stk.sp (.int p)).set (Abi.argReg 0) v) (stk.map tact), ?_,
        .ret ((hk.set (L' := Kept) _ fun l h _ => h).set _ fun l h _ => h)
          (NA.set (by decide) hna (na_int na _ _)) hst⟩
      simp only [Stk.step, hc, foldI, show (tact a).slots = a.slots from rfl]
      rw [rbind_of (h3 R' hsp), ht,
        rbind_of (show Raw.leaveFun (tctx ctx) (tact a).fd [] (t.map (Raw.view R a.slots)) M1 = .ok (v, _) from h2)]
      rfl
    | exit =>
      simp only [Stk.step, hi] at hs
      obtain ⟨rfl, rfl⟩ := rpure_ok hs
      refine ⟨.ret R' [], ?_, .ret (stk := []) (fun l h h2 => ag l h (hlv rfl l h2)) na nofun⟩
      simp only [Stk.step, hc, foldI]; rfl
    | unreachable => simp only [Stk.step, hi] at hs; exact (rstuck hs).elim
    | ldf d off s =>
      simp only [Stk.step, hi] at hs
      obtain ⟨ad, M1, h1, h⟩ := rbind_ok hs
      obtain ⟨M2, M3, h2, h⟩ := rbind_ok h
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      have hw := ag.write (L' := Need a.fd.body s) a.slots (d := d)
        (.int (safecc.C.Mem.leValue (M2.read ad (Stk.wordBytes ctx)))) fun l h hne =>
          hl rfl s (List.mem_singleton_self s) l h fun e => hne (Option.some.inj e)
      refine ⟨.run (tact { a with pc := s, slots := (Raw.write R a.slots d
          (.int (safecc.C.Mem.leValue (M2.read ad (Stk.wordBytes ctx))))).2 })
        (Raw.write R' a.slots d (.int (safecc.C.Mem.leValue (M2.read ad (Stk.wordBytes ctx))))).1 (stk.map tact), ?_,
        .run ok ?_ hw.1 (hna.write na) hst⟩
      · simp only [Stk.step, hc, foldI, show (tact a).slots = a.slots from rfl]
        rw [rbind_of (show Stk.frameAddr (tctx ctx) (Raw.view R' a.slots) off M = .ok (ad, M1) by
          unfold Stk.frameAddr at h1 ⊢; rw [show Raw.view R' a.slots Stk.tp = Raw.view R a.slots Stk.tp from htp.symm]
          exact h1), rbind_of h2]
        rw [← hw.2]; rfl
      · show Hold _ _ (Raw.view (Raw.write R a.slots d _).1 (Raw.write R a.slots d _).2)
        rw [view_write]
        exact hn.facts _ s (List.mem_singleton_self s) _ (hold.kill _ _)
    | stf off x s =>
      simp only [Stk.step, hi] at hs
      obtain ⟨ad, M1, h1, h⟩ := rbind_ok hs
      obtain ⟨u, M2, h2, h⟩ := rbind_ok h
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      have hx : Raw.view R a.slots x = Raw.view R' a.slots x := hu' x (List.mem_singleton_self x)
      refine ⟨.run (tact { a with pc := s }) R' (stk.map tact), ?_,
        .run ok (hn.facts _ s (List.mem_singleton_self s) _ hold)
          (fun l h h2 => ag l h (hl rfl s (List.mem_singleton_self s) l h2 nofun)) na hst⟩
      simp only [Stk.step, hc, foldI, show (tact a).slots = a.slots from rfl]
      rw [rbind_of (show Stk.frameAddr (tctx ctx) (Raw.view R' a.slots) off M = .ok (ad, M1) by
          unfold Stk.frameAddr at h1 ⊢; rw [show Raw.view R' a.slots Stk.tp = Raw.view R a.slots Stk.tp from htp.symm]
          exact h1), ← hx]
      exact (rbind_of h2).trans rfl
    | copy dst src n al s =>
      have hs1 : ∀ l, dst ≠ .slot l := fun l e => by have := hn.slot; rw [e] at this; cases this
      have hs2 : ∀ l, src ≠ .slot l := fun l e => by
        have := hn.slot; rw [e] at this; cases dst <;> cases this
      simp only [foldI, uses, List.mem_append] at hu'
      have hud := fun u h => hu' u (.inl h)
      have hus := fun u h => hu' u (.inr h)
      simp only [Stk.step, hi] at hs
      split at hs
      · rename_i hal
        simp only [Bool.and_eq_true] at hal
        obtain ⟨bs, M1, h1, h⟩ := rbind_ok hs
        obtain ⟨w, M2, h2, h⟩ := rbind_ok h
        obtain ⟨rfl, rfl⟩ := rpure_ok h
        obtain ⟨rfl, h3⟩ := writePlace_fold hold hgp htp hs1 hud h2
        refine ⟨.run (tact { a with pc := s }) R' (stk.map tact), ?_,
          .run ok (hn.facts _ s (List.mem_singleton_self s) _ hold)
            (fun l h h2 => ag l h (hl rfl s (List.mem_singleton_self s) l h2 nofun)) na hst⟩
        simp only [Stk.step, hc, foldI, show (tact a).slots = a.slots from rfl,
          placeAligned_fold hold hud hal.1, placeAligned_fold hold hus hal.2, Bool.and_self, ↓reduceIte]
        rw [rbind_of (readPlace_fold (r' := Raw.view R' a.slots) hold hgp htp hs2 hus h1), rbind_of h3]
        rfl
      · exact (rstuck hs).elim
    | op o s =>
      by_cases hcall : ∃ d fty f args, o = .call d fty f args
      · obtain ⟨d, fty, f, args, rfl⟩ := hcall
        simp only [Stk.step, hi] at hs
        obtain ⟨fv, M1, h1, h⟩ := rbind_ok hs
        obtain ⟨rfl, rfl⟩ := rpure_ok h
        have hf : Raw.callee (tctx ctx) (Raw.view R' a.slots) f = Raw.callee ctx (Raw.view R a.slots) f :=
          Raw.callee_congr ctx rfl fun t ht => (hu' t (List.mem_append_left _ ht)).symm
        refine ⟨.call fty fv R' (({ a with pc := s } :: stk).map tact), ?_,
          .call (fun l h h2 => ag l h (hlv rfl l h2)) na (mem_wait (a := { a with pc := s }) hst ⟨ok, fun X r => ?_, ?_⟩)⟩
        · simp only [Stk.step, hc, foldI, foldOp, show (tact a).slots = a.slots from rfl, hf]
          rw [rbind_of h1]; rfl
        · exact hn.facts X s (List.mem_singleton_self s) r .nil
        · exact hn.call _ _ _ _ _ rfl
      · have hnc : SelSim.Op.isCall o = false := by
          cases o with
          | call d fty f args => exact (hcall ⟨d, fty, f, args, rfl⟩).elim
          | _ => rfl
        obtain ⟨v, he, rfl⟩ := step_op_inv hi hnc hs
        have he' := foldOp_ok hold he
        have he2 : Raw.Op.eval (tctx ctx) [] (Raw.view R' a.slots) (foldOp (factsAt a.fd.body a.pc) o) M = .ok (v, M') := by
          rw [eval_tctx, eval_congr hu']; exact he'
        have hlv0 : leaves (foldI (factsAt a.fd.body a.pc) (.op o s)) = false := by
          have := foldOp_call (factsAt a.fd.body a.pc) o
          rw [hnc] at this
          simp only [foldI]
          generalize foldOp (factsAt a.fd.body a.pc) o = o' at this
          cases o' <;> first | rfl | cases this
        have hdst : dest (foldI (factsAt a.fd.body a.pc) (.op o s)) = o.dest := by
          have := foldOp_call (factsAt a.fd.body a.pc) o
          have h2 := foldOp_dest (factsAt a.fd.body a.pc) o
          rw [hnc] at this
          rw [← h2]
          simp only [foldI]
          generalize foldOp (factsAt a.fd.body a.pc) o = o' at this
          cases o' <;> first | rfl | cases this
        have hl' := hl hlv0 s (List.mem_singleton_self s)
        rw [hdst] at hl'
        have haft := after_op hold (s := s) he'
        rw [foldOp_dest] at haft
        have hstep := step_op_of (ctx := tctx ctx) (stk := stk.map tact) hc
          (by rw [foldOp_call]; exact hnc) he2
        rw [foldOp_dest] at hstep
        cases hd : o.dest with
        | none =>
          rw [hd] at hstep hl'
          exact ⟨_, hstep, .run (a := { a with pc := s }) ok (hn.facts _ s (List.mem_singleton_self s) _ (haft.2 hd))
            (fun l h h2 => ag l h (hl' l h2 nofun)) na hst⟩
        | some d =>
          obtain ⟨w, rfl⟩ := eval_some he hd
          rw [hd] at hstep hl' hna
          have hw := ag.write (L' := Need a.fd.body s) a.slots (d := d) w fun l h hne =>
            hl' l h fun e => hne (Option.some.inj e)
          refine ⟨_, hstep, ?_⟩
          have e : (Raw.setDest R' (tact a).slots (some d) (some w)).2 = (Raw.write R a.slots d w).2 := hw.2
          rw [e]
          refine .run (a := { a with pc := s, slots := (Raw.write R a.slots d w).2 }) ok ?_ hw.1 (hna.write na) hst
          show Hold _ _ (Raw.view (Raw.write R a.slots d w).1 (Raw.write R a.slots d w).2)
          rw [view_write]
          exact hn.facts _ s (List.mem_singleton_self s) _ (haft.1 d w hd rfl)
  · -- an operation that is left out
    cases i with
    | op o1 s1 =>
      simp only [foldI, Instr.op.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      have hnc1 := foldOp_call (factsAt a.fd.body a.pc) o1
      rw [hnc] at hnc1
      obtain ⟨v, he, rfl⟩ := step_op_inv hi hnc1.symm hs
      have he' := foldOp_ok hold he
      cases hpure _ _ _ _ _ he'
      have haft := after_op hold (s := s1) he'
      rw [foldOp_dest] at haft hd
      obtain ⟨w, rfl⟩ := eval_some he hd
      have hd32 : d < 32 := by
        cases ht : tracked d with
        | false => exact (hnl (.inl ht)).elim
        | true => exact tracked_lt ht
      have hstep := step_op_of (ctx := tctx ctx) (stk := stk.map tact) hc rfl
        (show Raw.Op.eval (tctx ctx) [] (Raw.view R' a.slots) (.mv d d) M = .ok (some (Raw.view R' a.slots d), M) from rfl)
      have e1 : Raw.setDest R' (tact a).slots (Op.mv d d).dest (some (Raw.view R' a.slots d)) = (R', a.slots) := by
        show Raw.write R' a.slots d _ = _
        simp only [Raw.write, hd32, ↓reduceIte, Raw.view]
        congr 1
        funext l
        simp only [Raw.Regs.set]
        split
        · rename_i e; rw [e]
        · rfl
      rw [e1] at hstep
      rw [hd]
      have e2 : Raw.setDest R a.slots (some d) (some w) = (R.set d w, a.slots) := by
        show Raw.write R a.slots d w = _
        simp only [Raw.write, hd32, ↓reduceIte]
      rw [e2]
      refine ⟨_, hstep, .run (a := { a with pc := s1 }) ok ?_ (fun l h h2 => ?_) na hst⟩
      · have := haft.1 d w hd rfl
        rw [← view_write R a.slots d w, show Raw.write R a.slots d w = (R.set d w, a.slots) from e2] at this
        exact hn.facts _ s1 (List.mem_singleton_self s1) _ this
      · show (if l = d then w else R l) = R' l
        have hne : l ≠ d := fun e => hnl (e ▸ h2)
        rw [ite_eq_right hne]
        exact ag l h (hl l h2)
    | _ => cases ho

theorem lookupFun_map {n : Nat} {M M1 : Raw.Mem} {fd : Stk.FunDef} (h : Raw.lookupFun ctx n M = .ok (fd, M1)) :
    (∃ id, (id, fd) ∈ ctx.funcs) ∧ Raw.lookupFun (tctx ctx) n M = .ok (mapFun trBody fd, M1) := by
  obtain ⟨id, hl, hc, rfl⟩ := Raw.lookupFun_ok h
  refine ⟨⟨id, List.mem_of_find?_eq_some hl⟩, Raw.lookupFun_of (id := id) ?_ hc⟩
  simp only [tctx, mapCtx, List.find?_map, Function.comp_def]
  exact congrArg (Option.map _) hl

theorem step_call {fty : CType} {fv : Raw.Val} {R R' : Raw.Regs} {stk : List Stk.Activation}
    (hok : ∀ id f, (id, f) ∈ ctx.funcs → okBody f.body = true)
    (ag : Ag Kept R R') (na : NA R') (hst : ∀ b ∈ stk, Wait b)
    {M M' : Raw.Mem} {s' : Stk.State} (hs : Stk.step ctx (.call fty fv R stk) M = .ok (s', M')) :
    ∃ t', Stk.step (tctx ctx) (.call fty fv R' (stk.map tact)) M = .ok (t', M') ∧ MS (Raw.xlen ctx) s' t' := by
  simp only [Stk.step] at hs
  split at hs
  · rename_i hw
    obtain ⟨fd, M1, h1, h⟩ := rbind_ok hs
    obtain ⟨⟨id, hm⟩, h2⟩ := lookupFun_map h1
    split at h
    · obtain ⟨_, _, h3, _⟩ := rbind_ok h
      exact (rstuck h3).elim
    rename_i hty
    obtain ⟨rfl, rfl⟩ := rpure_ok h
    have ok := hok id fd hm
    obtain ⟨he, hk⟩ := entry_ok ok
    refine ⟨.run (tact ⟨fd, fd.body.entry, Raw.Regs.init⟩) R' (stk.map tact), ?_,
      .run ok (by rw [he]; exact .nil) (fun l h h2 => ag l h (hk l h2)) na hst⟩
    simp only [Stk.step, hw, ↓reduceIte]
    rw [rbind_of (show Raw.lookupFun (tctx ctx) (fv.bits (Raw.xlen (tctx ctx))) M = _ from h2)]
    simp only [show (mapFun trBody fd).type = fd.type from rfl, hty, Bool.false_eq_true, ↓reduceIte]
    rfl
  · exact (rstuck hs).elim

theorem step_ret {R R' : Raw.Regs} {stk : List Stk.Activation}
    (ag : Ag Kept R R') (na : NA R') (hst : ∀ b ∈ stk, Wait b)
    {M M' : Raw.Mem} {s' : Stk.State} (hs : Stk.step ctx (.ret R stk) M = .ok (s', M')) :
    ∃ t', Stk.step (tctx ctx) (.ret R' (stk.map tact)) M = .ok (t', M') ∧ MS (Raw.xlen ctx) s' t' := by
  cases stk with
  | nil => simp only [Stk.step] at hs; exact (rstuck hs).elim
  | cons a stk =>
    simp only [Stk.step] at hs
    obtain ⟨rfl, rfl⟩ := rpure_ok hs
    have hw := hst a List.mem_cons_self
    exact ⟨.run (tact a) R' (stk.map tact), rfl, .run hw.ok (hw.facts _ _) (fun l h h2 => ag l h (hw.need l h2)) na
      fun b hb => hst b (List.mem_cons_of_mem _ hb)⟩

theorem final_eq {s t : Stk.State} (h : MS (Raw.xlen ctx) s t) (M : Raw.Mem) :
    (Stk.lts (tctx ctx)).final (t, M) = (Stk.lts ctx).final (s, M) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret R R' stk ag _ _ =>
    cases stk with
    | nil =>
      have : R (Abi.argReg 0) = R' (Abi.argReg 0) := ag _ (by decide) (by show TSet.mem temps _ = false; decide)
      simp only [Stk.lts, List.map_nil, this]; rfl
    | cons => rfl

/-- The forward simulation of a program by its translation. -/
def sim (hok : ∀ id f, (id, f) ∈ ctx.funcs → okBody f.body = true) :
    FwdSim (Stk.strictLts ctx) (Stk.strictLts (tctx ctx)) where
  R := fun a b => MS (Raw.xlen ctx) a.1 b.1 ∧ b.2 = a.2
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst he
    exact final_eq hm m'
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
    obtain ⟨hs', hna⟩ : Stk.step ctx s m = .ok (s', m') ∧ Stk.noAgg s'.regs = true := by
      simp only [Stk.strictLts] at hs
      split at hs
      · rename_i s1 m1 e
        split at hs
        · rename_i hn; cases hs; exact ⟨e, hn⟩
        · cases hs
      · cases hs
    obtain ⟨t', ht, hm'⟩ : ∃ t', Stk.step (tctx ctx) t m = .ok (t', m') ∧ MS (Raw.xlen ctx) s' t' := by
      cases hm with
      | run ok hold ag na hst => exact step_run ok hold ag na hst hs' (na_iff.1 hna)
      | call ag na hst => exact step_call hok ag na hst hs'
      | ret ag na hst => exact step_ret ag na hst hs'
    have hft : (Stk.strictLts (tctx ctx)).final (t, m) = none := by
      have := final_eq hm m
      exact this.trans hf
    have hst : (Stk.strictLts (tctx ctx)).step (t, m) = .ok (t', m') := by
      simp only [Stk.strictLts, ht, hm'.noAgg, ↓reduceIte]
    exact ⟨0, (t', m'), (Stk.strictLts (tctx ctx)).run_succ (s' := (t', m')) hft hst 0, hm', rfl⟩)

end Steps

/-! ## The theorem -/

/-- The context of the translated program: the same one if the program does not
pass the check. -/
def octx (ok : Bool) (ctx : Ctx Graph) : Ctx Graph := if ok then tctx ctx else ctx

/-- Whether all functions of a program pass the check. -/
def progOk (prog : Stk.Program) : Bool := prog.funs.all fun f => okBody f.body

/-- **Pass 9b is correct.** If a program of the stack-pointer language starts
up, so does its translation, with the same memory; and if the strict run of
`main` from registers without struct values does not fail, then neither does
that of the translation, which terminates exactly when the program does, with
the same exit status and trace, and otherwise produces the same trace
prefixes. -/
theorem fold_correct {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {ctx : Ctx Graph} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p))
    {R : Raw.Regs} (hR : Stk.noAgg R = true) {M : Raw.Mem}
    (hsafe : (Stk.strictLts ctx).Safe (.call mainType (.int p.addr) R [], M)) :
    startProgram t (Fold.trProg prog) pf = .ok (octx (progOk prog) ctx, m, p) ∧
    (Stk.strictLts (octx (progOk prog) ctx)).Safe (.call mainType (.int p.addr) R [], M) ∧
    (∀ v tr, (Stk.strictLts ctx).Terminates (.call mainType (.int p.addr) R [], M) v tr ↔
      (Stk.strictLts (octx (progOk prog) ctx)).Terminates (.call mainType (.int p.addr) R [], M) v tr) ∧
    ((Stk.strictLts ctx).Diverges (.call mainType (.int p.addr) R [], M) ↔
      (Stk.strictLts (octx (progOk prog) ctx)).Diverges (.call mainType (.int p.addr) R [], M)) ∧
    (∀ tr, (Stk.strictLts ctx).Observes (.call mainType (.int p.addr) R [], M) tr ↔
      (Stk.strictLts (octx (progOk prog) ctx)).Observes (.call mainType (.int p.addr) R [], M) tr) := by
  unfold octx Fold.trProg
  show startProgram t (if progOk prog = true then _ else _) pf = _ ∧ _
  cases hc : progOk prog with
  | false => exact ⟨h, hsafe, fun _ _ => .rfl, .rfl, fun _ => .rfl⟩
  | true =>
    simp only [↓reduceIte]
    refine ⟨by rw [Kit.startProgram_map, h]; rfl, ?_⟩
    have hok : ∀ id f, (id, f) ∈ ctx.funcs → okBody f.body = true := fun id f hf => by
      have hm : f ∈ prog.funs := by
        obtain ⟨-, -, hf', -⟩ := SelStart.start_sel h
        exact hf' f (List.mem_map.2 ⟨_, hf, rfl⟩)
      exact List.all_eq_true.1 hc f hm
    exact (sim hok).preserves (AggProof.strict_eventsGrow _)
      ⟨.call (stk := []) (fun _ _ _ => rfl) (na_iff.1 hR) nofun, rfl⟩ hsafe

/-! ## Passes 9 and 9b together -/

/-- Whether the program that pass 9 makes passes the check of pass 9b. -/
def framesOk (t : safecc.Target) (prog : Stk.Program) : Bool :=
  match Frame.trFrames t prog with
  | .ok p => progOk p
  | .error _ => false

/-- The context of the program that both make. -/
def fctx (t : safecc.Target) (prog : Stk.Program) (ctx : Ctx Graph) : Ctx Graph :=
  octx (framesOk t prog) (FrameProof.fctx ctx (Frame.room t.dataModel.sizeofPointer prog))

/-- `FrameProof.frame_correct` for passes 9 and 9b. -/
theorem frames_correct {t : safecc.Target} {prog prog' : Stk.Program} {pf : Platform}
    {top FB : Nat} {ctx : Ctx Graph} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (htr : Frame.trProg t prog = .ok prog')
    (hpf : pf.frame = Frame.sizes t prog) (hfb : top + Frame.bufEnd prog ≤ FB)
    (hX : FB + pf.frameRoom < 2 ^ t.xlen)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (Stk.strictLts ctx).Safe (.call mainType (.int p.addr)
      ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
      Stk.initMem m (Placement.sp top m.slots))) :
    startProgram t prog' (Stk.stackPlatform pf top) =
      .ok (fctx t prog ctx, m, p) ∧
    (Stk.strictLts (fctx t prog ctx)).Safe
      (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
        (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
        Stk.initMem m (Placement.sp top m.slots)) ∧
    (∀ v tr, (Stk.strictLts ctx).Terminates (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) v tr ↔
      (Stk.strictLts (fctx t prog ctx)).Terminates
        (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
          Stk.initMem m (Placement.sp top m.slots)) v tr) ∧
    ((Stk.strictLts ctx).Diverges (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) ↔
      (Stk.strictLts (fctx t prog ctx)).Diverges
        (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
          Stk.initMem m (Placement.sp top m.slots))) ∧
    (∀ tr, (Stk.strictLts ctx).Observes (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) tr ↔
      (Stk.strictLts (fctx t prog ctx)).Observes
        (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
          Stk.initMem m (Placement.sp top m.slots)) tr) := by
  unfold Frame.trProg at htr
  cases hf : Frame.trFrames t prog with
  | error e => rw [hf] at htr; cases htr
  | ok p1 =>
  rw [hf] at htr
  cases htr
  obtain ⟨h1, s1, t1, d1, o1⟩ := FrameProof.frame_correct ht hf hpf hfb hX h hsafe
  have hR : Stk.noAgg (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
      (.int top)).set Stk.tp (.int FB)) = true :=
    na_iff.2 (na_int (na_int (na_int (fun _ _ => rfl) _ _) _ _) _ _)
  obtain ⟨h2, s2, t2, d2, o2⟩ := fold_correct h1 hR s1
  have e : framesOk t prog = progOk p1 := by simp only [framesOk, hf]
  unfold fctx
  rw [e]
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2, fun tr => (o1 tr).trans (o2 tr)⟩

end safecc.Compiler.FoldProof
