-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitOps

/-!
# Pass 10, emit: where the code lies

Linked code holds, from each function's start `b`, the items of node `n`
at `b + nodeOff its n`, one instruction every 4 bytes, each resolved with
the function's node addresses and its own address (`code_node`); each
function's trampoline lies at the base of its allocation (`link_fun`).
Every instruction of linked code is valid (`link_valid`).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx)
open Rv (Instr Reg State Config)
open Emit (Item items nodeOff code layout trampoline Linked link Env)

/-! ## Lists -/

section Lists

variable {α : Type} (g : Nat → List α)

/-- The total length of `g 0`, …, `g (n - 1)`. -/
def lenSum (n : Nat) : Nat := ((List.range n).map fun m => (g m).length).sum

theorem lenSum_succ (n : Nat) : lenSum g (n + 1) = lenSum g n + (g n).length := by
  simp [lenSum, List.range_succ, List.map_append, List.sum_append]

theorem lenSum_mono {n N : Nat} (h : n < N) : lenSum g n + (g n).length ≤ lenSum g N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [lenSum_succ]
    by_cases hn : n = N
    · subst hn; omega
    · have := ih (by omega); omega

theorem length_flatMap_range (N : Nat) : ((List.range N).flatMap g).length = lenSum g N := by
  simp [lenSum, List.length_flatMap]

theorem getElem?_flatMap_range : ∀ (N n j : Nat), n < N → j < (g n).length →
    ((List.range N).flatMap g)[lenSum g n + j]? = (g n)[j]?
  | 0, _, _, h, _ => by omega
  | N + 1, n, j, hn, hj => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hnN : n = N
    · subst hnN
      rw [← length_flatMap_range g n, List.getElem?_append_right (by omega)]
      simp
    · have hlt : lenSum g n + j < ((List.range N).flatMap g).length := by
        rw [length_flatMap_range]; have := lenSum_mono g (show n < N by omega); omega
      rw [List.getElem?_append_left hlt]
      exact getElem?_flatMap_range N n j (by omega) hj

end Lists

/-! ## A function's code -/

/-- The items of the `k`th node of the code, which is node
`its.size - 1 - k`. -/
abbrev rev (its : Array (List Item)) (k : Nat) : List Item := its.getD (its.size - 1 - k) []

theorem nodeOff_eq (its : Array (List Item)) {n : Nat} (hn : n < its.size) :
    nodeOff its n = 4 * lenSum (rev its) (its.size - 1 - n) := by
  unfold nodeOff lenSum
  congr 1
  have h1 : (List.range (its.size - 1 - n)).map (fun m => (rev its m).length) =
      ((its.toList.reverse.take (its.size - 1 - n)).map List.length) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp at h1
      simp only [List.getElem_map, List.getElem_take, List.getElem_range, rev,
        Array.getD_eq_getD_getElem?, List.getElem_reverse, Array.length_toList]
      rw [Array.getElem?_eq_getElem (by omega)]
      simp
  rw [h1, List.take_reverse, List.map_reverse, List.sum_reverse]
  simp only [Array.length_toList]
  rw [show its.size - (its.size - 1 - n) = n + 1 by omega]

/-- The instruction `j` of node `n` of a function whose code starts at
`b`. -/
theorem code_node (its : Array (List Item)) (b : Nat) {n j : Nat} (hn : n < its.size)
    (hj : j < its[n].length) :
    (code its b)[nodeOff its n / 4 + j]? =
      some (its[n][j] (fun m => b + nodeOff its m) (b + nodeOff its n + 4 * j)) := by
  unfold code
  rw [nodeOff_eq its hn]
  rw [show 4 * lenSum (rev its) (its.size - 1 - n) / 4 = lenSum (rev its) (its.size - 1 - n) by omega]
  have hl : ∀ k, (((its.getD (its.size - 1 - k) []).zipIdx).map fun (p : Item × Nat) =>
      p.1 (fun m => b + nodeOff its m) (b + nodeOff its (its.size - 1 - k) + 4 * p.2)).length =
      (rev its k).length := by intro m; simp
  have hk : its.size - 1 - (its.size - 1 - n) = n := by omega
  have := getElem?_flatMap_range (fun k => ((its.getD (its.size - 1 - k) []).zipIdx).map
      fun (p : Item × Nat) =>
        p.1 (fun m => b + nodeOff its m) (b + nodeOff its (its.size - 1 - k) + 4 * p.2))
    its.size (its.size - 1 - n) j (by omega)
    (by rw [hl]; simp [rev, hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn]; exact hj)
  have hls : lenSum (fun k => ((its.getD (its.size - 1 - k) []).zipIdx).map
      fun (p : Item × Nat) =>
        p.1 (fun m => b + nodeOff its m) (b + nodeOff its (its.size - 1 - k) + 4 * p.2))
      (its.size - 1 - n) = lenSum (rev its) (its.size - 1 - n) := by
    unfold lenSum; simp only [hl]
  rw [hls] at this
  rw [this]
  simp [hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, hj, nodeOff_eq its hn]

theorem lenSum_le {α : Type} (g : Nat → List α) {n N : Nat} (h : n ≤ N) : lenSum g n ≤ lenSum g N := by
  induction N with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ N ih =>
    by_cases hn : n = N + 1
    · subst hn; exact Nat.le_refl _
    · rw [lenSum_succ]; have := ih (by omega); omega

theorem length_code (its : Array (List Item)) (b : Nat) :
    (code its b).length = lenSum (rev its) its.size := by
  unfold code
  rw [length_flatMap_range]
  unfold lenSum
  simp

/-- Every node lies in the code. -/
theorem nodeOff_le (its : Array (List Item)) (b n : Nat) :
    nodeOff its n ≤ 4 * (code its b).length := by
  by_cases hn : n < its.size
  · rw [nodeOff_eq its hn, length_code]
    have := lenSum_le (rev its) (show its.size - 1 - n ≤ its.size by omega)
    omega
  · unfold nodeOff
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp

/-! ## Layout -/

section Layout

variable {X W : Nat} {E : Env} {base : Nat → Option Nat}

/-- Where `layout` put a function: its code from text index `k`, its
trampoline at `p`. -/
theorem layout_fun : ∀ {b : Nat} {fs : List (Nat × Stk.FunDef)} {text : List Instr}
    {tr : List (Nat × Instr)}, layout X W E base b fs = .ok (text, tr) →
    ∀ {id : Nat} {f : Stk.FunDef}, (id, f) ∈ fs →
    ∃ k p, base id = some p ∧
      (∀ i, i < (code (items X W E f) (b + 4 * k)).length →
        text[k + i]? = (code (items X W E f) (b + 4 * k))[i]?) ∧
      k + (code (items X W E f) (b + 4 * k)).length ≤ text.length ∧
      (∀ e ∈ trampoline p (b + 4 * k + nodeOff (items X W E f) f.body.entry), e ∈ tr)
  | b, [], text, tr, _, id, f, hm => by simp at hm
  | b, (id', f') :: fs, text, tr, h, id, f, hm => by
    simp only [layout] at h
    cases hb : base id' with
    | none => rw [hb] at h; cases h
    | some p' =>
      rw [hb] at h
      simp only at h
      cases hl : layout X W E base (b + 4 * (code (items X W E f') b).length) fs with
      | error e => rw [hl] at h; cases h
      | ok r =>
        rw [hl] at h
        obtain ⟨text', tr'⟩ := r
        simp only [pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm
        · refine ⟨0, p', hb, fun i hi => ?_, by simp, fun e he => ?_⟩
          · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hi ⊢
            rw [List.getElem?_append_left hi]
          · simp only [Nat.mul_zero, Nat.add_zero] at he
            exact List.mem_append_left _ he
        · obtain ⟨k, p, hp, hc, hk, ht⟩ := layout_fun hl hm
          refine ⟨(code (items X W E f') b).length + k, p, hp, fun i hi => ?_, ?_, fun e he => ?_⟩
          · rw [show b + 4 * ((code (items X W E f') b).length + k) =
              b + 4 * (code (items X W E f') b).length + 4 * k by omega] at hi ⊢
            rw [show (code (items X W E f') b).length + k + i =
              (code (items X W E f') b).length + (k + i) by omega,
              List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact hc i hi
          · rw [show b + 4 * ((code (items X W E f') b).length + k) =
              b + 4 * (code (items X W E f') b).length + 4 * k by omega]
            simp only [List.length_append]
            omega
          · apply List.mem_append_right
            apply ht
            rw [show b + 4 * (code (items X W E f') b).length + 4 * k =
              b + 4 * ((code (items X W E f') b).length + k) by omega]
            exact he

end Layout

/-! ## Linked code -/

theorem lookup_of_mem {l : List (Nat × Instr)} (hn : (l.map (·.1)).Nodup) {a : Nat} {i : Instr}
    (h : (a, i) ∈ l) : l.lookup a = some i := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a', i'⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [List.lookup]
    · have hne : a ≠ a' := by
        rintro rfl
        exact hn.1 ⟨(a, i), h, rfl⟩
      simp only [List.lookup]
      rw [show (a == a') = false by simp [hne]]
      exact ih hn.2 h

theorem mem_of_lookup {l : List (Nat × Instr)} {a : Nat} {i : Instr} (h : l.lookup a = some i) :
    (a, i) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e l ih =>
    obtain ⟨a', i'⟩ := e
    simp only [List.lookup] at h
    by_cases hq : a = a'
    · subst hq
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [show (a == a') = false by simp [hq]] at h
      exact List.mem_cons_of_mem _ (ih h)

section Link

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {base : Nat → Option Nat} {TB : Nat} {c : Linked} {V : Nat → Bool}
  {H : Nat}

theorem link_eq (h : link t ctx base TB H = .ok c) :
    ∃ text tr, layout t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) base TB ctx.funcs =
      .ok (text, tr) ∧ c = { TB, text, tramps := tr, halt := H } ∧
      (∀ i ∈ text, i.valid t.xlen = true) ∧ (∀ e ∈ tr, e.2.valid t.xlen = true) ∧
      (∀ e ∈ tr, 0 < e.1 ∧ e.1 % 4 = 0 ∧ e.1 + 4 < TB ∧
        ∃ fp ∈ ctx.funPtrs, fp.2.addr ≤ e.1 ∧ e.1 ≤ fp.2.addr + 4) ∧ (tr.map (·.1)).Nodup ∧
      TB + 4 * text.length < 2 ^ t.xlen ∧
      TB % 4 = 0 := by
  unfold link at h
  cases hl : layout t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) base TB ctx.funcs with
  | error e => rw [hl] at h; cases h
  | ok r =>
    obtain ⟨text, tr⟩ := r
    rw [hl] at h
    simp only at h
    split at h
    · cases h
    · next h1 =>
      split at h
      · cases h
      · next h2 =>
        split at h
        · cases h
        · next h3 =>
          split at h
          · cases h
          cases h
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.any_eq_true, not_exists, not_and] at h1
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.all_eq_true, decide_eq_true_eq] at h2
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or,
            Decidable.not_not] at h3
          refine ⟨text, tr, rfl, rfl, ?_, ?_, ?_, ?_, by omega, h3.2⟩
          · intro i hi
            have := h1.1 i hi
            simpa using this
          · intro e he
            have := h1.2 e he
            simpa using this
          · intro e he
            have := h2.1 e he
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
              Prod.exists] at this
            obtain ⟨⟨⟨h0, h4⟩, ht⟩, a, b, hm, hb1, hb2⟩ := this
            exact ⟨h0, h4, ht, ⟨(a, b), hm, hb1, show e.1 ≤ b.addr + 4 by omega⟩⟩
          · simpa using h2.2

/-- `main` returns to the platform's end of the program. -/
theorem link_halt (h : link t ctx base TB H = .ok c) : c.halt = ctx.platform.halt := by
  unfold link at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · next h4 =>
            cases h
            simpa using h4

/-- Every instruction of linked code is valid. -/
theorem link_valid (h : link t ctx base TB H = .ok c) {a : Nat} {i : Instr} (hc : c.code a = some i) :
    i.valid t.xlen = true := by
  obtain ⟨text, tr, _, rfl, hv1, hv2, -⟩ := link_eq h
  unfold Linked.code at hc
  split at hc
  · split at hc
    · exact hv1 i (List.mem_of_getElem? hc)
    · cases hc
  · exact hv2 _ (mem_of_lookup hc)

/-- Linked code lies at multiples of 4. -/
theorem link_aligned (h : link t ctx base TB H = .ok c) {a : Nat} {i : Instr}
    (hc : c.code a = some i) : a % 4 = 0 := by
  obtain ⟨text, tr, _, rfl, -, -, hlo, -, -, h4⟩ := link_eq h
  unfold Linked.code at hc
  split at hc
  · split at hc
    · rename_i h1 h2; simp only at h1 h2; omega
    · cases hc
  · exact (hlo _ (mem_of_lookup hc)).2.1

/-- Below the text, the code is the trampolines, each within 8 bytes of a
function's address. -/
theorem link_tramps (h : link t ctx base TB H = .ok c) {y : Nat} (hy : y < c.TB)
    (hr : c.rom y = true) : ∃ fp ∈ ctx.funPtrs, fp.2.addr ≤ y ∧ y < fp.2.addr + 8 := by
  obtain ⟨text, tr, _, rfl, -, -, hlo, -⟩ := link_eq h
  unfold Linked.rom Linked.code at hr
  simp only at hy hr
  simp only [show ¬ TB ≤ y / 4 * 4 by omega, ↓reduceIte] at hr
  cases hl : tr.lookup (y / 4 * 4) with
  | none => rw [hl] at hr; cases hr
  | some i =>
    obtain ⟨-, -, -, fp, hm, h1, h2⟩ := hlo _ (mem_of_lookup hl)
    exact ⟨fp, hm, by simp only at h1; omega, by simp only at h2; omega⟩

/-- Where linked code puts a function: from `bf` in the text, node `n`'s
items at `bf + nodeOff its n`, resolved, all below `2 ^ X`; its trampoline
at the base `p` of its allocation, to its entry. -/
theorem link_fun (h : link t ctx base TB H = .ok c) {id : Nat} {f : Stk.FunDef}
    (hm : (id, f) ∈ ctx.funcs) :
    ∃ bf p, base id = some p ∧ 0 < p ∧ p % 4 = 0 ∧ p + 8 < TB ∧ TB ≤ bf ∧
      (∀ n (hn : n < (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f).size) j
        (hj : j < (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f)[n].length),
        c.code (bf + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n +
            4 * j) =
          some ((items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f)[n][j]
            (fun m => bf + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) m)
            (bf + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n +
              4 * j)) ∧
        bf + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n + 4 * j + 4 <
          2 ^ t.xlen) ∧
      (∀ n, n ≤ (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f).size →
        bf + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n < 2 ^ t.xlen) ∧
      bf % 4 = 0 ∧
      (∀ e ∈ trampoline p
          (bf + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) f.body.entry),
        c.code e.1 = some e.2) := by
  obtain ⟨text, tr, hl, rfl, -, -, hlo, hnd, hx, h4⟩ := link_eq h
  obtain ⟨k, p, hp, hc, hk, ht⟩ := layout_fun hl hm
  have hp0 := hlo _ (ht _ (List.mem_cons_self))
  have hp4 := hlo _ (ht _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only at hp0 hp4
  have hp4t := hp4.2.2.1
  refine ⟨TB + 4 * k, p, hp, hp0.1, hp0.2.1, by omega, by omega, fun n hn j hj => ?_,
    fun n hn => ?_, by omega, fun e he => ?_⟩
  · have hcn := code_node (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f)
      (TB + 4 * k) hn hj
    have hi : nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n / 4 + j <
        (code (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) (TB + 4 * k)).length :=
      (List.getElem?_eq_some_iff.1 hcn).1
    have htx := hc _ hi
    rw [hcn] at htx
    have h4 : nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n % 4 = 0 := by
      unfold nodeOff; omega
    have hlt : k + (nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n / 4 + j)
        < text.length := (List.getElem?_eq_some_iff.1 htx).1
    refine ⟨?_, by omega⟩
    unfold Linked.code
    simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [show (TB + 4 * k + nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n +
        4 * j - TB) / 4 =
        k + (nodeOff (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f) n / 4 + j) by omega]
    exact htx
  · have h1 := nodeOff_le (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx) f)
      (TB + 4 * k) n
    omega
  · have hmem := ht e he
    have hlt := (hlo e hmem).2.2
    unfold Linked.code
    simp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact lookup_of_mem hnd hmem

end Link

end safecc.Compiler.EmitProof
