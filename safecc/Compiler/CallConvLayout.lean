-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.CallConv

/-!
# Pass 6: where the translation puts things

Facts about `CallConv.trBody` that the simulation proof of pass 6
(`safecc.Compiler.CallConvProof`) uses:

* every node keeps its index, and its extra instructions follow one another
  (`trBody_node`); the entry runs `entryOps` and reaches the original entry
  (`trBody_entry`);
* a `Chain` of operations: each one's successor is the node of the next;
* every location a function mentions lies below `slotBase`, and the
  registers among them are the saved ones or caller-saved ones
  (`lt_slotBase`, `mem_saved`).
-/

namespace safecc.Compiler.CallConv

open Sel (Op Instr Graph)
open Loc (Loc)

/-! ## Chains of operations -/

/-- From node `pc`, the operations `ops` follow one another and the last one
continues at `e`. -/
def Chain (code : Array Instr) : Nat → List Op → Nat → Prop
  | pc, [], e => pc = e
  | pc, o :: os, e => ∃ p, code[pc]? = some (.op o p) ∧ Chain code p os e

theorem Chain.append {code : Array Instr} :
    ∀ {pc : Nat} {ops1 ops2 : List Op} {e : Nat}, Chain code pc (ops1 ++ ops2) e →
      ∃ mid, Chain code pc ops1 mid ∧ Chain code mid ops2 e
  | pc, [], ops2, e, h => ⟨pc, rfl, h⟩
  | pc, o :: os, ops2, e, h => by
    obtain ⟨p, hp, h⟩ := h
    obtain ⟨mid, h1, h2⟩ := Chain.append h
    exact ⟨mid, ⟨p, hp, h1⟩, h2⟩

theorem expand_chain {code : Array Instr} :
    ∀ (ops : List Op) (s next pc : Nat), ops ≠ [] →
      code[pc]? = some (Select.expand ops s next).1 →
      (∀ j (h : j < (Select.expand ops s next).2.length),
        code[next + j]? = some ((Select.expand ops s next).2[j])) →
      Chain code pc ops s
  | [], _, _, _, h, _, _ => (h rfl).elim
  | [o], s, next, pc, _, h1, _ => ⟨s, by simpa [Select.expand] using h1, rfl⟩
  | o :: o2 :: os, s, next, pc, _, h1, h2 => by
    refine ⟨next, by simpa [Select.expand] using h1, ?_⟩
    refine expand_chain (o2 :: os) s (next + 1) next (by simp) ?_ fun j hj => ?_
    · have := h2 0 (by simp [Select.expand])
      simpa [Select.expand] using this
    · have := h2 (j + 1) (by simp only [Select.expand, List.length_cons] at hj ⊢; omega)
      simp only [Select.expand, List.getElem_cons_succ] at this
      rw [show next + 1 + j = next + (j + 1) by omega]
      exact this

theorem layout_chain {code : Array Instr} :
    ∀ (ops : List Op) (fin : Instr) (next pc : Nat),
      code[pc]? = some (layout ops fin next).1 →
      (∀ j (h : j < (layout ops fin next).2.length),
        code[next + j]? = some ((layout ops fin next).2[j])) →
      ∃ e, Chain code pc ops e ∧ code[e]? = some fin
  | [], fin, next, pc, h1, _ => ⟨pc, rfl, by simpa [layout] using h1⟩
  | o :: os, fin, next, pc, h1, h2 => by
    obtain ⟨e, hc, he⟩ := layout_chain os fin (next + 1) next
      (by have := h2 0 (by simp [layout]); simpa [layout] using this)
      (fun j hj => by
        have := h2 (j + 1) (by simp only [layout, List.length_cons] at hj ⊢; omega)
        simp only [layout, List.getElem_cons_succ] at this
        rw [show next + 1 + j = next + (j + 1) by omega]
        exact this)
    exact ⟨e, ⟨next, by simpa [layout] using h1, hc⟩, he⟩

/-! ## The translated body -/

theorem build_length (g : Graph) (n : Nat) :
    ∀ (is : List Instr) (off : Nat), (build g n is off).1.length = is.length
  | [], _ => rfl
  | _ :: is, off => by simp [build, build_length g n is]

theorem build_spec (g : Graph) (n : Nat) :
    ∀ (is : List Instr) (off i : Nat) (ins : Instr), is[i]? = some ins →
      ∃ q, (build g n is off).1[i]? = some (trNode g (n + off + q) ins).1 ∧
        ∀ j (h : j < (trNode g (n + off + q) ins).2.length),
          (build g n is off).2[q + j]? = some ((trNode g (n + off + q) ins).2[j])
  | [], _, _, _, h => by simp at h
  | i0 :: is, off, 0, ins, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨0, by simp [build], fun j hj => ?_⟩
    simp only [build, Nat.add_zero, Nat.zero_add] at hj ⊢
    rw [List.getElem?_append_left hj]
    simp [List.getElem?_eq_getElem hj]
  | i0 :: is, off, i + 1, ins, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨q, h1, h2⟩ := build_spec g n is (off + (trNode g (n + off) i0).2.length) i ins h
    let L := (trNode g (n + off) i0).2.length
    refine ⟨L + q, ?_, fun j hj => ?_⟩
    · simp only [build, List.getElem?_cons_succ]
      rw [h1]; congr 3; omega
    · have e : n + (off + L) + q = n + off + (L + q) := by omega
      have := h2 j (by rw [e]; exact hj)
      simp only [build]
      rw [List.getElem?_append_right (by omega), show L + q + j - L = q + j by omega]
      rw [this]
      congr 2 <;> rw [e]

/-- The translated code starts with the nodes and their extra
instructions. -/
theorem trBody_code (g : Graph) : ∃ extra,
    (trBody g).code.toList =
      (build g g.code.size g.code.toList 0).1 ++ (build g g.code.size g.code.toList 0).2 ++
        extra := by
  unfold trBody
  dsimp only
  split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

theorem trBody_get {g : Graph} {extra : List Instr}
    (he : (trBody g).code.toList =
      (build g g.code.size g.code.toList 0).1 ++ (build g g.code.size g.code.toList 0).2 ++
        extra)
    {k : Nat} {i : Instr}
    (hk : ((build g g.code.size g.code.toList 0).1 ++
      (build g g.code.size g.code.toList 0).2)[k]? = some i) :
    (trBody g).code[k]? = some i := by
  rw [← Array.getElem?_toList, he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]
  exact hk

/-- The instructions of node `i`: its first one at `i`, the others from some
node `next` on. -/
theorem trBody_node (g : Graph) {i : Nat} {ins : Instr} (h : g.code[i]? = some ins) :
    ∃ next, (trBody g).code[i]? = some (trNode g next ins).1 ∧
      ∀ j (hj : j < (trNode g next ins).2.length),
        (trBody g).code[next + j]? = some ((trNode g next ins).2[j]) := by
  obtain ⟨extra, he⟩ := trBody_code g
  have hl : g.code.toList[i]? = some ins := by simpa using h
  obtain ⟨q, h1, h2⟩ := build_spec g g.code.size g.code.toList 0 i ins hl
  have hlen := build_length g g.code.size g.code.toList 0
  have hi : i < g.code.size := by
    have := (List.getElem?_eq_some_iff.1 hl).1; simpa using this
  have hs : g.code.toList.length = g.code.size := by simp
  refine ⟨g.code.size + 0 + q, trBody_get he ?_, fun j hj => trBody_get he ?_⟩
  · rw [List.getElem?_append_left (by rw [hlen]; simpa using hi), h1]
  · rw [List.getElem?_append_right (by rw [hlen, hs]; omega), hlen, hs,
      show g.code.size + 0 + q + j - g.code.size = q + j by omega]
    exact h2 j hj

/-- The entry runs its operations and continues at the original entry. -/
theorem trBody_entry (g : Graph) :
    Chain (trBody g).code (trBody g).entry (entryOps g) g.entry := by
  cases hs : entryOps g with
  | nil => simp only [trBody, hs]; rfl
  | cons o os =>
    let r := build g g.code.size g.code.toList 0
    let P := g.code.size + r.2.length
    let pro := Select.expand (o :: os) g.entry (P + 1)
    have e : trBody g = { code := (r.1 ++ r.2 ++ pro.1 :: pro.2).toArray, entry := P } := by
      simp only [trBody, hs]; rfl
    rw [e]
    have hlen : (r.1 ++ r.2).length = P := by
      simp [r, P, build_length]
    refine expand_chain (o :: os) g.entry (P + 1) P (by simp) ?_ ?_
    · simp only [List.getElem?_toArray]
      rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_refl _), hlen, Nat.sub_self]
      rfl
    · intro j hj
      simp only [List.getElem?_toArray]
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show P + 1 + j - P = j + 1 by omega]
      simp [List.getElem?_eq_getElem hj, pro]

/-! ## Locations -/

/-- The function mentions location `l`. -/
def Mentions (g : Graph) (l : Nat) : Prop :=
  ∃ (n : Nat) (i : Instr), g.code[n]? = some i ∧ l ∈ Allocate.Instr.temps i

theorem foldl_max_ge : ∀ (l : List Nat) (m : Nat), m ≤ l.foldl (fun m t => max m (t + 1)) m
  | [], _ => Nat.le_refl _
  | t :: l, m => Nat.le_trans (Nat.le_max_left m (t + 1)) (foldl_max_ge l _)

theorem foldl_max_gt : ∀ (l : List Nat) (m t : Nat), t ∈ l → t < l.foldl (fun m t => max m (t + 1)) m
  | [], _, _, h => by cases h
  | u :: l, m, t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_max_right m (t + 1)))
        (foldl_max_ge l _)
    · exact foldl_max_gt l _ t h

theorem outer_ge (f : Nat → Instr → Nat) (hf : ∀ m i, m ≤ f m i) :
    ∀ (l : List Instr) (m : Nat), m ≤ l.foldl f m
  | [], _ => Nat.le_refl _
  | i :: l, m => Nat.le_trans (hf m i) (outer_ge f hf l _)

theorem lt_tempBound {g : Graph} {l : Nat} (h : Mentions g l) : l < Allocate.tempBound g := by
  obtain ⟨n, i, hi, hl⟩ := h
  unfold Allocate.tempBound
  rw [← Array.foldl_toList]
  have hm : i ∈ g.code.toList := by
    obtain ⟨hn, hi'⟩ := Array.getElem?_eq_some_iff.1 hi
    rw [← hi']; exact Array.getElem_mem_toList hn
  generalize g.code.toList = L at hm
  have hf : ∀ m (i : Instr), m ≤ (Allocate.Instr.temps i).foldl (fun m t => max m (t + 1)) m :=
    fun m i => foldl_max_ge _ m
  suffices ∀ (L : List Instr) m, i ∈ L →
      l < L.foldl (fun m i => (Allocate.Instr.temps i).foldl (fun m t => max m (t + 1)) m) m from
    this L 0 hm
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons j L ih =>
    intro m h
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (foldl_max_gt _ m l hl) (outer_ge _ hf L _)
    · exact ih _ h

theorem lt_slotBase {g : Graph} {l : Nat} (h : Mentions g l) : l < slotBase g :=
  Nat.lt_of_lt_of_le (lt_tempBound h) (Nat.le_max_left _ _)

theorem le_slotBase (g : Graph) : 32 ≤ slotBase g := Nat.le_max_right _ _

theorem mentions_of {g : Graph} {l : Nat} (h : Mentions g l) : mentions g l = true := by
  obtain ⟨n, i, hi, hl⟩ := h
  unfold mentions
  rw [Array.any_eq_true]
  obtain ⟨hn, hi'⟩ := Array.getElem?_eq_some_iff.1 hi
  exact ⟨n, hn, by rw [hi']; exact List.contains_iff_mem.2 hl⟩

theorem allocatable_of {g : Graph} (hok : bodyOk g = true) {l : Nat} (h : Mentions g l) :
    Loc.allocatable l = true := by
  obtain ⟨n, i, hi, hl⟩ := h
  unfold bodyOk at hok
  rw [Array.all_eq_true] at hok
  obtain ⟨hn, hi'⟩ := Array.getElem?_eq_some_iff.1 hi
  have := hok n hn
  rw [hi', Bool.and_eq_true, List.all_eq_true] at this
  exact this.1 l hl

theorem callee_of_allocatable' :
    ∀ l : Nat, l < 32 → Loc.allocatable l = true → Loc.callerSaved l = false →
      Loc.calleeRegs.contains l = true := by
  decide

theorem callee_of_allocatable (l : Nat) (h1 : l < 32) (h2 : Loc.allocatable l = true)
    (h3 : Loc.callerSaved l = false) : l ∈ Loc.calleeRegs :=
  List.contains_iff_mem.1 (callee_of_allocatable' l h1 h2 h3)

/-- A register the function mentions and a call keeps is saved. -/
theorem mem_saved {g : Graph} (hok : bodyOk g = true) {l : Nat} (h : Mentions g l)
    (hl : l < 32) (hc : Loc.callerSaved l = false) : l ∈ saved g :=
  List.mem_filter.2 ⟨callee_of_allocatable l hl (allocatable_of hok h) hc, mentions_of h⟩

theorem calleeRegs_spec : ∀ l : Nat, l ∈ Loc.calleeRegs → l < 32 ∧ Loc.callerSaved l = false := by
  intro l h
  simp only [Loc.calleeRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem saved_spec {g : Graph} {l : Nat} (h : l ∈ saved g) : l < 32 ∧ Loc.callerSaved l = false :=
  calleeRegs_spec l (List.mem_filter.1 h).1

/-- The registers the entry gives a word are caller-saved ones that the
function mentions. -/
theorem unset_spec {g : Graph} {l : Nat} (h : l ∈ unset g) :
    l < 32 ∧ Loc.callerSaved l = true ∧ Mentions g l := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  rw [Bool.and_eq_true] at h2
  have h3 : ∀ l ∈ Loc.callerRegs, l < 32 ∧ Loc.callerSaved l = true := by decide
  refine ⟨(h3 l h1).1, (h3 l h1).2, ?_⟩
  have h4 := h2.2
  unfold mentions at h4
  rw [Array.any_eq_true] at h4
  obtain ⟨n, hn, h5⟩ := h4
  exact ⟨n, _, Array.getElem?_eq_getElem hn, List.contains_iff_mem.1 h5⟩

theorem saved_length (g : Graph) : (saved g).length ≤ 12 :=
  List.length_filter_le _ _

theorem argReg_spec' : ∀ i : Nat, i < 8 →
    Abi.argReg i < 32 ∧ Loc.callerSaved (Abi.argReg i) = true := by
  decide

theorem argReg_spec {i : Nat} (h : i < 8) :
    Abi.argReg i < 32 ∧ Loc.callerSaved (Abi.argReg i) = true := argReg_spec' i h

/-- The temporaries of an instruction at a node are mentioned. -/
theorem mentions_temp {g : Graph} {n : Nat} {i : Instr} (hi : g.code[n]? = some i) {l : Nat}
    (hl : l ∈ Allocate.Instr.temps i) : Mentions g l := ⟨n, i, hi, hl⟩

theorem call_args_le {g : Graph} (hok : bodyOk g = true) {n : Nat} {d : Loc} {fty : safecc.C.CType}
    {f : Flat.Callee} {args : List Loc} {s : Nat} (hi : g.code[n]? = some (.op (.call d fty f args) s)) :
    args.length ≤ 8 := by
  unfold bodyOk at hok
  rw [Array.all_eq_true] at hok
  obtain ⟨hn, hi'⟩ := Array.getElem?_eq_some_iff.1 hi
  have := hok n hn
  rw [hi', Bool.and_eq_true] at this
  simpa [Abi.nArgRegs] using of_decide_eq_true this.2

end safecc.Compiler.CallConv
