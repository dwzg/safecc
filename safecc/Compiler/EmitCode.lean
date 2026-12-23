-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitOps

/-!
# Pass 10, emit: where the code lies

Linked code holds, from each function's start `b`, the items of node `n`
at `b + nodeOff o its n`, one instruction every 4 bytes, each resolved
with the function's node addresses and its own address (`code_node`), for
every node the order `o` holds at its place; a node that falls through is
followed by its successor (`nodeOff_fall`). Each function's trampoline
lies at the base of its allocation (`link_fun`).
Every instruction of linked code is valid (`link_valid`).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx)
open Rv (Instr Reg State Config)
open Emit (Item items nodeOff segOff code layout trampoline Linked link Env Order orderOf covers)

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

/-- The items of the `k`th node laid. -/
abbrev seg (o : Order) (its : Array (List Item)) (k : Nat) : List Item :=
  its.getD (o.ord.getD k 0) []

theorem segOff_eq (o : Order) (its : Array (List Item)) {k : Nat} (hk : k ≤ o.ord.size) :
    segOff o its k = 4 * lenSum (seg o its) k := by
  unfold segOff lenSum
  congr 2
  apply List.ext_getElem
  · simp [Emit.lens]; omega
  · intro i h1 h2
    simp [Emit.lens] at h1
    simp only [Emit.lens, List.getElem_take, List.getElem_map, List.getElem_range, seg,
      Array.getElem_toList, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_getElem (xs := o.ord) (by omega)]
    simp

theorem sum_take_le (l : List Nat) (k : Nat) : (l.take k).sum ≤ l.sum := by
  have := congrArg List.sum (List.take_append_drop k l)
  rw [List.sum_append] at this
  omega

/-- A node that lies at its place. -/
theorem placed_spec {o : Order} {n : Nat} (hp : o.placed n = true) :
    o.posOf n < o.ord.size ∧ o.ord.getD (o.posOf n) 0 = n := by
  unfold Order.placed at hp
  have h : o.ord[o.posOf n]? = some n := by simpa using hp
  obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 h
  exact ⟨hlt, by rw [Array.getD_eq_getD_getElem?, h]; rfl⟩

/-- The instruction `j` of node `n` of a function whose code starts at
`b`. -/
theorem code_node (o : Order) (its : Array (List Item)) (b : Nat) {n j : Nat}
    (hp : o.placed n = true) (hn : n < its.size) (hj : j < its[n].length) :
    (code o its b)[nodeOff o its n / 4 + j]? =
      some (its[n][j] (fun m => b + nodeOff o its m) (b + nodeOff o its n + 4 * j)) := by
  obtain ⟨hlt, hk⟩ := placed_spec hp
  unfold code nodeOff
  rw [segOff_eq o its (Nat.le_of_lt hlt)]
  rw [show 4 * lenSum (seg o its) (o.posOf n) / 4 = lenSum (seg o its) (o.posOf n) by omega]
  have hl : ∀ k, (((its.getD (o.ord.getD k 0) []).zipIdx).map fun (p : Item × Nat) =>
      p.1 (fun m => b + segOff o its (o.posOf m)) (b + segOff o its k + 4 * p.2)).length =
      (seg o its k).length := by intro m; simp
  have := getElem?_flatMap_range (fun k => ((its.getD (o.ord.getD k 0) []).zipIdx).map
      fun (p : Item × Nat) =>
        p.1 (fun m => b + segOff o its (o.posOf m)) (b + segOff o its k + 4 * p.2))
    o.ord.size (o.posOf n) j hlt
    (by rw [hl]; simp [seg, hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn]; exact hj)
  have hls : lenSum (fun k => ((its.getD (o.ord.getD k 0) []).zipIdx).map
      fun (p : Item × Nat) =>
        p.1 (fun m => b + segOff o its (o.posOf m)) (b + segOff o its k + 4 * p.2))
      (o.posOf n) = lenSum (seg o its) (o.posOf n) := by
    unfold lenSum; simp only [hl]
  rw [hls] at this
  rw [this]
  simp [hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, hj,
    segOff_eq o its (Nat.le_of_lt hlt)]

theorem length_code (o : Order) (its : Array (List Item)) (b : Nat) :
    (code o its b).length = lenSum (seg o its) o.ord.size := by
  unfold code
  rw [length_flatMap_range]
  unfold lenSum
  simp

/-- Every node lies in the code. -/
theorem nodeOff_le (o : Order) (its : Array (List Item)) (b n : Nat) :
    nodeOff o its n ≤ 4 * (code o its b).length := by
  rw [length_code, ← segOff_eq o its (Nat.le_refl _)]
  unfold nodeOff segOff
  have h1 := sum_take_le (Emit.lens o its) (o.posOf n)
  have h2 : (Emit.lens o its).take o.ord.size = Emit.lens o its :=
    List.take_of_length_le (by simp [Emit.lens])
  rw [h2]
  omega

/-- A node that falls through to `s` is followed by it. -/
theorem nodeOff_fall {o : Order} (its : Array (List Item)) {n s : Nat}
    (h : Emit.fallsTo o n s = true) :
    nodeOff o its s = nodeOff o its n + 4 * (its.getD n []).length := by
  simp only [Emit.fallsTo, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlt, hk⟩ := placed_spec h.1
  unfold nodeOff
  rw [h.2, segOff_eq o its (show o.posOf n + 1 ≤ o.ord.size by omega),
    segOff_eq o its (Nat.le_of_lt hlt), lenSum_succ]
  simp only [seg, hk]
  omega

/-! ## Layout -/

section Layout

variable {X W : Nat} {E : Env} {base : Nat → Option Nat}

/-- Where `layout` put a function: its code from text index `k`, its
trampoline at `p`; every node with code lies at its place. -/
theorem layout_fun : ∀ {b : Nat} {fs : List (Nat × Stk.FunDef)} {text : List Instr}
    {tr : List (Nat × Instr)} {en : List (Nat × Nat)}, layout X W E base b fs = .ok (text, tr, en) →
    ∀ {id : Nat} {f : Stk.FunDef}, (id, f) ∈ fs →
    ∃ k p, base id = some p ∧
      (∀ i, i < (code (orderOf f.body) (items X W E f) (b + 4 * k)).length →
        text[k + i]? = (code (orderOf f.body) (items X W E f) (b + 4 * k))[i]?) ∧
      k + (code (orderOf f.body) (items X W E f) (b + 4 * k)).length ≤ text.length ∧
      (∀ e ∈ trampoline p (b + 4 * k + nodeOff (orderOf f.body) (items X W E f) f.body.entry),
        e ∈ tr) ∧
      (p, b + 4 * k + nodeOff (orderOf f.body) (items X W E f) f.body.entry) ∈ en ∧
      covers (orderOf f.body) (items X W E f) = true
  | b, [], text, tr, en, _, id, f, hm => by simp at hm
  | b, (id', f') :: fs, text, tr, en, h, id, f, hm => by
    simp only [layout] at h
    cases hb : base id' with
    | none => rw [hb] at h; cases h
    | some p' =>
      rw [hb] at h
      simp only at h
      cases hcv : covers (orderOf f'.body) (items X W E f') with
      | false => rw [hcv] at h; cases h
      | true =>
      rw [hcv] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : layout X W E base
          (b + 4 * (code (orderOf f'.body) (items X W E f') b).length) fs with
      | error e => rw [hl] at h; cases h
      | ok r =>
        rw [hl] at h
        obtain ⟨text', tr', en'⟩ := r
        simp only [pure, Except.pure] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm
        · refine ⟨0, p', hb, fun i hi => ?_, by simp, fun e he => ?_,
            by simp only [Nat.mul_zero, Nat.add_zero]; exact List.mem_cons_self, hcv⟩
          · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hi ⊢
            rw [List.getElem?_append_left hi]
          · simp only [Nat.mul_zero, Nat.add_zero] at he
            exact List.mem_append_left _ he
        · obtain ⟨k, p, hp, hc, hk, ht, hen, hcv'⟩ := layout_fun hl hm
          generalize hL : (code (orderOf f'.body) (items X W E f') b).length = L at *
          refine ⟨L + k, p, hp, fun i hi => ?_, ?_, fun e he => ?_, ?_, hcv'⟩
          · rw [show b + 4 * (L + k) = b + 4 * L + 4 * k by omega] at hi ⊢
            rw [show L + k + i = L + (k + i) by omega,
              List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
            exact hc i hi
          · rw [show b + 4 * (L + k) = b + 4 * L + 4 * k by omega]
            simp only [List.length_append]
            omega
          · apply List.mem_append_right
            apply ht
            rw [show b + 4 * L + 4 * k = b + 4 * (L + k) by omega]
            exact he
          · rw [show b + 4 * (L + k) = b + 4 * L + 4 * k by omega]
            exact List.mem_cons_of_mem _ hen

end Layout

/-! ## Linked code -/

theorem lookup_of_mem {α : Type} {l : List (Nat × α)} (hn : (l.map (·.1)).Nodup) {a : Nat} {i : α}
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

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {base : Nat → Option Nat} {CB : Nat} {c : Linked} {V : Nat → Bool}
  {H : Nat}

theorem link_eq (h : link t ctx base CB H = .ok c) :
    ∃ TB, TB = Emit.textBase CB ctx.funcs.length ∧
    ∃ text tr en fc, layout t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) base TB ctx.funcs =
      .ok (text, tr, en) ∧
      c = { TB, text, tramps := tr, halt := H, CB, entries := en, farCall := fc } ∧
      (∀ i ∈ text, i.valid t.xlen = true) ∧ (∀ e ∈ tr, e.2.valid t.xlen = true) ∧
      (∀ e ∈ tr, 0 < e.1 ∧ e.1 % 4 = 0 ∧ e.1 + 4 < TB ∧ CB ≤ e.1) ∧ (tr.map (·.1)).Nodup ∧
      TB + 4 * text.length < 2 ^ t.xlen ∧
      TB % 4 = 0 ∧ (en.map (·.1)).Nodup := by
  obtain ⟨TB, hTB⟩ : ∃ TB, TB = Emit.textBase CB ctx.funcs.length := ⟨_, rfl⟩
  refine ⟨TB, hTB, ?_⟩
  unfold link at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r _
  obtain ⟨en, fc⟩ := r
  unfold Emit.linkWith at h
  simp only [← hTB] at h
  cases hl : layout t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) base TB ctx.funcs with
  | error e => rw [hl] at h; cases h
  | ok r =>
    obtain ⟨text, tr, en'⟩ := r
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
          split at h
          · cases h
          rename_i h5
          cases h
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true',
            Bool.not_eq_false, decide_eq_true_eq] at h5
          obtain ⟨rfl, h5⟩ := h5
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.any_eq_true, not_exists, not_and] at h1
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
            List.all_eq_true, decide_eq_true_eq] at h2
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or,
            Decidable.not_not] at h3
          refine ⟨text, tr, _, fc, hl, rfl, ?_, ?_, ?_, ?_, by omega, h3.2, h5⟩
          · intro i hi
            have := h1.1 i hi
            simpa using this
          · intro e he
            have := h1.2 e he
            simpa using this
          · intro e he
            have := h2.1 e he
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
            obtain ⟨⟨⟨h0, h4⟩, hc⟩, ht⟩ := this
            exact ⟨h0, h4, ht, hc⟩
          · simpa using h2.2

/-- `main` returns to the platform's end of the program. -/
theorem link_halt (h : link t ctx base CB H = .ok c) : c.halt = ctx.platform.halt := by
  unfold link at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  unfold Emit.linkWith at h
  dsimp only at h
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
            split at h
            · cases h
            cases h
            simpa using h4

/-- Every instruction of linked code is valid. -/
theorem link_valid (h : link t ctx base CB H = .ok c) {a : Nat} {i : Instr} (hc : c.code a = some i) :
    i.valid t.xlen = true := by
  obtain ⟨_, _, text, tr, _, _, _, rfl, hv1, hv2, -⟩ := link_eq h
  unfold Linked.code at hc
  split at hc
  · split at hc
    · exact hv1 i (List.mem_of_getElem? hc)
    · cases hc
  · exact hv2 _ (mem_of_lookup hc)

/-- Linked code lies at multiples of 4. -/
theorem link_aligned (h : link t ctx base CB H = .ok c) {a : Nat} {i : Instr}
    (hc : c.code a = some i) : a % 4 = 0 := by
  obtain ⟨TB, _, text, tr, _, _, _, rfl, -, -, hlo, -, -, h4, -⟩ := link_eq h
  unfold Linked.code at hc
  split at hc
  · split at hc
    · rename_i h1 h2; simp only at h1 h2; omega
    · cases hc
  · exact (hlo _ (mem_of_lookup hc)).2.1

/-- Where linked code starts and where its text does. -/
theorem link_bases (h : link t ctx base CB H = .ok c) :
    c.CB = CB ∧ c.TB = Emit.textBase CB ctx.funcs.length ∧ CB ≤ c.TB := by
  obtain ⟨TB, hTB, text, tr, _, _, _, rfl, -⟩ := link_eq h
  refine ⟨rfl, hTB, ?_⟩
  show CB ≤ TB
  rw [hTB]; exact Nat.le_add_right _ _

/-- Linked code lies from `CB` up: the trampolines, and then the text. -/
theorem link_rom (h : link t ctx base CB H = .ok c) {y : Nat} (hr : c.rom y = true) : CB ≤ y := by
  have hle := (link_bases h).2.2
  obtain ⟨TB, -, text, tr, _, _, _, rfl, -, -, hlo, -⟩ := link_eq h
  simp only at hle
  by_cases hy : TB ≤ y / 4 * 4
  · omega
  unfold Linked.rom Linked.code at hr
  simp only [hy, ↓reduceIte] at hr
  cases hl : tr.lookup (y / 4 * 4) with
  | none => rw [hl] at hr; cases hr
  | some i =>
    have h1 := (hlo _ (mem_of_lookup hl)).2.2.2
    simp only at h1
    omega

/-- Where linked code puts a function: from `bf` in the text, node `n`'s
items at `bf + nodeOff its n`, resolved, all below `2 ^ X`; its trampoline
at the base `p` of its allocation, below the text, to its entry. -/
theorem link_fun (h : link t ctx base CB H = .ok c) {id : Nat} {f : Stk.FunDef}
    (hm : (id, f) ∈ ctx.funcs) :
    ∃ bf p, base id = some p ∧ CB ≤ p ∧ p % 4 = 0 ∧ p + 8 < c.TB ∧ c.TB ≤ bf ∧
      (∀ n (hn : n < (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f).size) j
        (hj : j < (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f)[n].length),
        c.code (bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) n +
            4 * j) =
          some ((items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f)[n][j]
            (fun m => bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) m)
            (bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) n +
              4 * j)) ∧
        bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) n + 4 * j + 4 <
          2 ^ t.xlen) ∧
      (∀ n, n ≤ (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f).size →
        bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) n < 2 ^ t.xlen) ∧
      bf % 4 = 0 ∧
      (∀ e ∈ trampoline p
          (bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) f.body.entry),
        c.code e.1 = some e.2) ∧
      c.entries.lookup p = some
        (bf + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envOf t ctx c) f) f.body.entry) := by
  obtain ⟨TB, _, text, tr, en, fc, hl, rfl, -, -, hlo, hnd, hx, h4, hne⟩ := link_eq h
  simp only [Emit.envOf]
  obtain ⟨k, p, hp, hc, hk, ht, hen, hcv⟩ := layout_fun hl hm
  have hp0 := hlo _ (ht _ (List.mem_cons_self))
  have hp4 := hlo _ (ht _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only at hp0 hp4
  have hp4t := hp4.2.2.1
  refine ⟨TB + 4 * k, p, hp, hp0.2.2.2, hp0.2.1, by show p + 8 < TB; omega, Nat.le_add_right _ _, fun n hn j hj => ?_,
    fun n hn => ?_, by omega, fun e he => ?_, lookup_of_mem hne hen⟩
  · have hpl : (orderOf f.body).placed n = true := by
      have := List.all_eq_true.1 hcv n (List.mem_range.2 hn)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn] at this
      rcases Bool.or_eq_true _ _ ▸ this with he | hpl
      · have : (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f)[n] = [] := by
          simpa using he
        rw [this] at hj; cases hj
      · exact hpl
    have hcn := code_node (orderOf f.body)
      (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) (TB + 4 * k) hpl hn hj
    have hi : nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) n / 4 + j <
        (code (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) (TB + 4 * k)).length :=
      (List.getElem?_eq_some_iff.1 hcn).1
    have htx := hc _ hi
    rw [hcn] at htx
    have h4 : nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) n % 4 = 0 := by
      unfold nodeOff segOff; omega
    have hlt : k + (nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) n / 4 + j)
        < text.length := (List.getElem?_eq_some_iff.1 htx).1
    refine ⟨?_, by omega⟩
    unfold Linked.code
    simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [show (TB + 4 * k + nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) n +
        4 * j - TB) / 4 =
        k + (nodeOff (orderOf f.body) (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) n / 4 + j) by omega]
    exact htx
  · have h1 := nodeOff_le (orderOf f.body)
      (items t.xlen t.dataModel.sizeofPointer (Emit.envWith t ctx en fc) f) (TB + 4 * k) n
    omega
  · have hmem := ht e he
    have hlt := (hlo e hmem).2.2.1
    unfold Linked.code
    simp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact lookup_of_mem hnd hmem

end Link

end safecc.Compiler.EmitProof
