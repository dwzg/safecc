-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AggMem
import safecc.Compiler.Agg

/-!
# Pass 8, struct values: the matching relation

The source and the target of `safecc.Compiler.Agg` run on the
stack-pointer machine. At a node with kinds `K` (`Agg.kinds`, checked by
`Agg.check`):

* a register of kind `word` holds no struct value, and the same value in
  both (`LR`);
* a register of kind `agg n` holds no value in the source, or a struct
  value of `n` bytes, which its buffer at `gp + r * Z` holds in the
  target;
* a register of kind `any` holds the same word in both if the source holds
  a word;
* `gp` holds `top` in the target;
* the stack slots hold what their kinds say (`SL`): the same in both, but
  that a slot of kind `agg n` always holds `n` bytes in the target, also
  where the source has no value: the result of a function that ended
  without one (§6.9.1p12);
* the target memory is the source memory with other bytes from `top` up
  (`AggMem.mixB`).

A suspended activation remembers the kinds its caller expects of the
registers when the callee returns (`FR`): callee-saved registers and `sp`
hold words, `a0` the result.
-/

namespace safecc.Compiler.AggProof

open safecc.C (Ident CType Ctx Slot Placement)
open Sel (Op)
open Agg (Kind KMap)

/-! ## Kinds -/

theorem Kind.le_refl (k : Kind) : Kind.le k k = true := by
  cases k <;> simp [Kind.le]

theorem Kind.le_any (k : Kind) : Kind.le k .any = true := by
  simp [Kind.le]

theorem Kind.le_cases {k k' : Kind} (h : Kind.le k k' = true) : k' = .any ∨ k' = k := by
  unfold Kind.le at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr h.symm

theorem KMap.get_of_lt (K : KMap) {l : Nat} (h : l < K.length) : K.get l = K[l] := by
  simp [KMap.get, List.getD, h]

theorem KMap.get_of_ge (K : KMap) {l : Nat} (h : K.length ≤ l) : K.get l = .any := by
  simp [KMap.get, List.getD, List.getElem?_eq_none h]

theorem KMap.le_get {K K' : KMap} (h : K.le K' = true) (l : Nat) :
    Kind.le (K.get l) (K'.get l) = true := by
  unfold KMap.le at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id] at h
  obtain ⟨hl, hall⟩ := h
  by_cases hk : l < K.length
  · have hk' : l < K'.length := hl ▸ hk
    rw [KMap.get_of_lt K hk, KMap.get_of_lt K' hk']
    have hz : l < (List.zipWith Kind.le K K').length := by
      simp only [List.length_zipWith]; omega
    have := hall _ (List.getElem_mem hz)
    simpa using this
  · rw [KMap.get_of_ge K (by omega), KMap.get_of_ge K' (by omega)]
    exact Kind.le_refl _

theorem KMap.get_set (K : KMap) (d : Nat) (k : Kind) (l : Nat) :
    (K.set d k).get l = if l = d ∧ d < K.length then k else K.get l := by
  simp only [KMap.set, KMap.get, List.getD, List.getElem?_set]
  by_cases h1 : l = d
  · subst h1
    by_cases h2 : l < K.length
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

/-! ## Values -/

/-- Whether a value is a struct value. -/
def isAgg : Raw.Val → Bool
  | .agg _ => true
  | _ => false

variable (Z top : Nat)

/-- Register `l` of kind `k` holds `v` in the source and `v'` in the target,
whose memory is `MT`. The target's register never holds a struct value. -/
def LR (MT : Raw.Mem) (l : Nat) : Kind → Raw.Val → Raw.Val → Prop
  | .word, v, v' => isAgg v = false ∧ v' = v
  | .agg n, v, v' => isAgg v' = false ∧
    (v = .undef ∨ ∃ bs, v = .agg bs ∧ bs.length = n ∧ MT.read (top + l * Z) n = bs)
  | .any, v, v' => isAgg v' = false ∧ (v.isWord = true → v' = v)

/-- A stack slot of kind `k` holds `v` in the source and `v'` in the
target. -/
def SL : Kind → Raw.Val → Raw.Val → Prop
  | .word, v, v' => isAgg v = false ∧ v' = v
  | .agg n, v, v' => ∃ bs, v' = .agg bs ∧ bs.length = n ∧ (v = .undef ∨ v = .agg bs)
  | .any, v, v' => v.isWord = true → v' = v

/-- The registers: `R` in the source, `RT` in the target with memory `MT`. -/
def RR (MT : Raw.Mem) (K : KMap) (R RT : Raw.Regs) : Prop :=
  RT Stk.gp = .int top ∧ ∀ l < 32, l ≠ Stk.gp → LR Z top MT l (K.get l) (R l) (RT l)

/-- The stack slots of an activation with kinds `K`: `slots` in the source,
`ST` in the target. -/
def SLs (K : KMap) (slots ST : Raw.Regs) : Prop :=
  ∀ l, 32 ≤ l → SL (K.get l) (slots (l - 32)) (ST (l - 32))

variable {Z top}

theorem LR.mono {MT : Raw.Mem} {l : Nat} {k k' : Kind} {v v' : Raw.Val}
    (h : LR Z top MT l k v v') (hk : Kind.le k k' = true) : LR Z top MT l k' v v' := by
  rcases Kind.le_cases hk with rfl | rfl
  · cases k with
    | word => exact ⟨by rw [h.2]; exact h.1, fun _ => h.2⟩
    | agg n =>
      refine ⟨h.1, fun h' => ?_⟩
      rcases h.2 with rfl | ⟨bs, rfl, -⟩ <;> cases h'
    | any => exact h
  · exact h

theorem SL.mono {k k' : Kind} {v v' : Raw.Val} (h : SL k v v') (hk : Kind.le k k' = true) :
    SL k' v v' := by
  rcases Kind.le_cases hk with rfl | rfl
  · cases k with
    | word => exact fun _ => h.2
    | agg n =>
      obtain ⟨bs, -, -, rfl | rfl⟩ := h <;> intro h' <;> cases h'
    | any => exact h
  · exact h

/-- A register that holds a word in the source holds it in the target. -/
theorem LR.eq {MT : Raw.Mem} {l : Nat} {k : Kind} {v v' : Raw.Val} (h : LR Z top MT l k v v')
    (hv : v.isWord = true) : v' = v :=
  (h.mono (Kind.le_any k)).2 hv

/-- A slot that holds a word in the source holds it in the target. -/
theorem SL.eq {k : Kind} {v v' : Raw.Val} (h : SL k v v') (hv : v.isWord = true) : v' = v :=
  h.mono (Kind.le_any k) hv

/-- The target's register holds no struct value. -/
theorem LR.tgt {MT : Raw.Mem} {l : Nat} {k : Kind} {v v' : Raw.Val} (h : LR Z top MT l k v v') :
    isAgg v' = false := by
  cases k with
  | word => rw [h.2]; exact h.1
  | agg n => exact h.1
  | any => exact h.1

theorem RR.mono {MT : Raw.Mem} {K K' : KMap} {R RT : Raw.Regs} (h : RR Z top MT K R RT)
    (hk : ∀ l < 32, l ≠ Stk.gp → Kind.le (K.get l) (K'.get l) = true) :
    RR Z top MT K' R RT :=
  ⟨h.1, fun l hl hg => (h.2 l hl hg).mono (hk l hl hg)⟩

theorem SLs.mono {K K' : KMap} {slots ST : Raw.Regs} (h : SLs K slots ST)
    (hk : ∀ l, 32 ≤ l → Kind.le (K.get l) (K'.get l) = true) : SLs K' slots ST :=
  fun l hl => (h l hl).mono (hk l hl)

/-- A location other than `gp` that holds a word in the source holds it in
the target. -/
theorem view_eq {MT : Raw.Mem} {K : KMap} {R RT slots ST : Raw.Regs} (h : RR Z top MT K R RT)
    (hs : SLs K slots ST) {l : Nat} (hg : l ≠ Stk.gp)
    (hv : (Raw.view R slots l).isWord = true) :
    Raw.view RT ST l = Raw.view R slots l := by
  unfold Raw.view at hv ⊢
  split
  · rename_i hl
    simp only [hl, ↓reduceIte] at hv
    exact (h.2 l hl hg).eq hv
  · rename_i hl
    simp only [hl, ↓reduceIte] at hv
    exact (hs l (by omega)).eq hv

/-- A location of kind `word` holds the same value in the target, and no
struct value. -/
theorem view_word {MT : Raw.Mem} {K : KMap} {R RT slots ST : Raw.Regs} (h : RR Z top MT K R RT)
    (hs : SLs K slots ST) {l : Nat} (hg : l ≠ Stk.gp) (hw : K.get l = .word) :
    isAgg (Raw.view R slots l) = false ∧ Raw.view RT ST l = Raw.view R slots l := by
  unfold Raw.view
  split
  · rename_i hl
    have := h.2 l hl hg
    rw [hw] at this
    exact this
  · have := hs l (by omega)
    rw [hw] at this
    exact this

/-! ## Buffers -/

theorem read_write_same (M : Raw.Mem) (a : Nat) (bs : List UInt8) :
    (M.write a bs).read a bs.length = bs := by
  unfold Raw.Mem.read Raw.Mem.write
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show a ≤ a + i ∧ a + i < a + bs.length by omega))]
    simp [List.getD, h2]

theorem read_write_apart (M : Raw.Mem) {a b n : Nat} (bs : List UInt8)
    (h : a + bs.length ≤ b ∨ b + n ≤ a) : (M.write a bs).read b n = M.read b n := by
  unfold Raw.Mem.read Raw.Mem.write
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- Writing `n ≤ Z` bytes to the buffer of `d` keeps the other buffers. -/
theorem read_buf_other (M : Raw.Mem) {d l n' : Nat} (bs : List UInt8) (hd : bs.length ≤ Z)
    (hn : n' ≤ Z) (hl : l ≠ d) :
    (M.write (top + d * Z) bs).read (top + l * Z) n' = M.read (top + l * Z) n' := by
  apply read_write_apart
  rcases Nat.lt_or_gt_of_ne hl with h | h
  · right
    have : (l + 1) * Z ≤ d * Z := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    omega
  · left
    have : (d + 1) * Z ≤ l * Z := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    omega

/-- The memory changes only from `top` up. -/
theorem read_high {M : Raw.Mem} {B : Nat → UInt8} {a n : Nat} (h : top ≤ a) :
    (mixB top M B).read a n = (List.range n).map fun i => B (a + i) := by
  unfold Raw.Mem.read mixB
  refine List.map_congr_left fun i _ => ?_
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-! ## Registers at calls and returns -/

/-- The kinds of the registers when a function returns a result of kind
`rk`: `sp` and the callee-saved registers hold words. -/
def retKinds (dk rk : Kind) : KMap :=
  (List.range 32).map fun l => if l == Abi.argReg 0 then rk else if Agg.kept l then .word else dk

theorem retKinds_get (dk rk : Kind) {l : Nat} (hl : l < 32) :
    (retKinds dk rk).get l =
      if l == Abi.argReg 0 then rk else if Agg.kept l then .word else dk := by
  rw [KMap.get_of_lt _ (by simp [retKinds, hl])]
  simp [retKinds]

/-- The entry kinds of the registers do not depend on the number of
locations. -/
theorem entryKinds_reg (sz : CType → Nat) (dk : Kind) {N : Nat} (ps : List CType) {l : Nat} (hl : l < 32)
    (hN : 32 ≤ N) : (Agg.entryKinds sz dk N ps).get l = (Agg.entryKinds sz dk 32 ps).get l := by
  rw [KMap.get_of_lt _ (by simp [Agg.entryKinds]; omega),
    KMap.get_of_lt _ (by simp [Agg.entryKinds, hl])]
  simp only [Agg.entryKinds, List.getElem_map, List.getElem_range]

/-! ## The width of the kinds -/

theorem foldl_max_ge (l : List Nat) (n : Nat) : n ≤ l.foldl (fun n t => max n (t + 1)) n := by
  induction l generalizing n with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_mem {l : List Nat} (n : Nat) {t : Nat} (h : t ∈ l) :
    t < l.foldl (fun n t => max n (t + 1)) n := by
  induction l generalizing n with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        (foldl_max_ge _ _)
    · exact ih _ h

theorem width_step_ge (is : List Stk.Instr) (n : Nat) :
    n ≤ is.foldl (fun n i => (Agg.Instr.temps i).foldl (fun n t => max n (t + 1)) n) n := by
  induction is generalizing n with
  | nil => exact Nat.le_refl _
  | cons i is ih => exact Nat.le_trans (foldl_max_ge _ _) (ih _)

theorem width_step_mem {is : List Stk.Instr} (n : Nat) {i : Stk.Instr} (hi : i ∈ is) {t : Nat}
    (ht : t ∈ Agg.Instr.temps i) :
    t < is.foldl (fun n i => (Agg.Instr.temps i).foldl (fun n t => max n (t + 1)) n) n := by
  induction is generalizing n with
  | nil => cases hi
  | cons x is ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Nat.lt_of_lt_of_le (foldl_max_mem _ ht) (width_step_ge _ _)
    · exact ih _ hi

/-- Every location an instruction mentions is below the width of the
kinds. -/
theorem lt_width {g : Stk.Graph} {n : Nat} {i : Stk.Instr} (hi : g.code[n]? = some i) {t : Nat}
    (ht : t ∈ Agg.Instr.temps i) : t < Agg.width g := by
  unfold Agg.width
  rw [← Array.foldl_toList]
  obtain ⟨hn, rfl⟩ := Array.getElem?_eq_some_iff.1 hi
  exact width_step_mem _ (Array.getElem_mem_toList hn) ht

theorem le_width (g : Stk.Graph) : 32 ≤ Agg.width g := by
  unfold Agg.width
  rw [← Array.foldl_toList]
  exact width_step_ge _ _

/-! ## Functions -/

variable (sz : CType → Nat) (dk : Kind) (al : CType → Nat) (Z : Nat)

/-- The translation of a function. -/
def trFun (f : Stk.FunDef) : Stk.FunDef :=
  { f with body := Agg.trBody sz al Z f.body (Agg.kinds sz dk f) }

/-- A function whose kinds pass the check, in a program whose `main` is
`mn`. -/
def Ok (mn : Ident) (f : Stk.FunDef) : Prop :=
  Agg.mainOk mn f = true ∧ Agg.check sz dk Z f (Agg.kinds sz dk f) = true

/-- The context of the translated program. -/
def tctx (ctx : Ctx Stk.Graph) : Ctx Stk.Graph :=
  { ctx with funcs := ctx.funcs.map fun e => (e.1, trFun sz dk al Z e.2) }

variable {sz dk al Z} {mn : Ident}

theorem trFun_type (f : Stk.FunDef) : (trFun sz dk al Z f).type = f.type := rfl

/-- A function that ends without a value returns none, if its type is a
struct type (§6.9.1p12). -/
theorem Ok.main {f : Stk.FunDef} (h : Ok sz dk Z mn f) (hc : Agg.isComposite f.ret = true) :
    f.name ≠ mn := by
  have := h.1
  unfold Agg.mainOk at this
  simpa [hc] using this

/-- What the check says of a function's entry. -/
theorem Ok.entry {f : Stk.FunDef} (h : Ok sz dk Z mn f) :
    ∃ K, (Agg.kinds sz dk f)[f.body.entry]?.join = some K ∧
      (Agg.entryKinds sz dk (Agg.width f.body) (f.params.map (·.2))).le K = true := by
  replace h := h.2
  unfold Agg.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, he⟩, -⟩ := h
  revert he
  cases (Agg.kinds sz dk f)[f.body.entry]?.join with
  | none => intro he; cases he
  | some K => intro he; exact ⟨K, rfl, he⟩

/-- No instruction of a checked function mentions `gp`. -/
theorem Ok.noGp {f : Stk.FunDef} (h : Ok sz dk Z mn f) {n : Nat} {i : Stk.Instr}
    (hi : f.body.code[n]? = some i) : Stk.gp ∉ Agg.Instr.temps i := by
  replace h := h.2
  unfold Agg.check at h
  simp only [Bool.and_eq_true] at h
  have h1 := h.1.1.1
  unfold Agg.noGp at h1
  rw [Array.all_eq_true] at h1
  obtain ⟨hn, rfl⟩ := Array.getElem?_eq_some_iff.1 hi
  have := h1 n hn
  simpa using this

/-- What the check says of a reached node. -/
theorem Ok.node {f : Stk.FunDef} (h : Ok sz dk Z mn f) {n : Nat} {K : KMap}
    (hn : (Agg.kinds sz dk f)[n]?.join = some K) :
    ∃ i, f.body.code[n]? = some i ∧ K.length = Agg.width f.body ∧
      K.all (Agg.Kind.fits Z) = true ∧
      (∀ l < 32, Agg.kept l = true → K.get l = .word) ∧
      ∃ ss, Agg.succKinds sz dk f.ret K i = some ss ∧
        ∀ p ∈ ss, ∃ Ks, (Agg.kinds sz dk f)[p.1]?.join = some Ks ∧ p.2.le Ks = true ∧
          p.2.all (Agg.Kind.fits Z) = true := by
  replace h := h.2
  unfold Agg.check at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, hsz⟩, -⟩, hall⟩ := h
  have hlt : n < f.body.code.size := by
    rw [← hsz]
    cases e : (Agg.kinds sz dk f)[n]? with
    | none => rw [e] at hn; cases hn
    | some _ => exact (Array.getElem?_eq_some_iff.1 e).1
  have := List.all_eq_true.1 hall n (List.mem_range.2 hlt)
  rw [hn] at this
  revert this
  cases hi : f.body.code[n]? with
  | none => intro this; cases this
  | some i =>
    intro this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨⟨hl, hf⟩, hk⟩, hs⟩ := this
    refine ⟨i, rfl, hl, hf, fun l hl1 hl2 => ?_, ?_⟩
    · have := List.all_eq_true.1 hk l (List.mem_range.2 hl1)
      simpa [hl2] using this
    · revert hs
      cases Agg.succKinds sz dk f.ret K i with
      | none => intro hs; cases hs
      | some ss =>
        intro hs
        refine ⟨ss, rfl, fun p hp => ?_⟩
        have := List.all_eq_true.1 hs p hp
        revert this
        cases (Agg.kinds sz dk f)[p.1]?.join with
        | none => intro this; cases this
        | some Ks =>
          intro this
          simp only [Bool.and_eq_true] at this
          exact ⟨Ks, rfl, this.1, this.2⟩

/-- The translated function's instruction at a reached node. -/
theorem trFun_code {f : Stk.FunDef} {n : Nat} {K : KMap} {i : Stk.Instr}
    (hn : (Agg.kinds sz dk f)[n]?.join = some K) (hi : f.body.code[n]? = some i) :
    (trFun sz dk al Z f).body.code[n]? = some (Agg.trInstr sz al Z K i) := by
  have hlt := (Array.getElem?_eq_some_iff.1 hi).1
  simp only [trFun, Agg.trBody, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range hlt, Option.map_some, hn, hi]

end safecc.Compiler.AggProof
