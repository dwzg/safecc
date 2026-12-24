-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Stack

/-!
# Pass 8: the stack oracle and blocks of objects

Facts about the stack allocation oracle (`Placement.stack`) for the proof of
pass 8. The live automatic objects of a run lie in **blocks**: the
parameters of each activation and each open block of declarations, from
the oldest to the newest. Each block covers an address range just below
the previous one, from the stack pointer `Placement.sp top S0` of
start-up's allocations `S0` down (`Chain`). The invariant `Good` says that
every live allocation after start-up's is in a block, inside its range,
and that a non-empty range starts at an object. Then the oracle's stack
pointer is the low end of the last block (`good_sp`): allocating puts an
object `Stack.room size` bytes below it (`alloc_good`), and ending the
lifetimes of the last block's objects moves it back up to the block's
high end (`kill_good`).
-/

namespace safecc.Compiler.StackProof

open safecc.C (Slot Placement AllocId)

/-! ## The oracle's stack pointer -/

/-- One step of the fold of `Placement.sp`. -/
def lowStep (b : Nat) (s : Slot) : Nat := if s.live then min b s.base else b

theorem sp_def (top : Nat) (slots : List Slot) :
    Placement.sp top slots = slots.foldl lowStep (top / 16 * 16) := rfl

theorem low_le_init (l : List Slot) (d : Nat) : l.foldl lowStep d ≤ d := by
  induction l generalizing d with
  | nil => exact Nat.le_refl _
  | cons s l ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    unfold lowStep
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem low_le (l : List Slot) (d : Nat) {s : Slot} (hs : s ∈ l) (hl : s.live = true) :
    l.foldl lowStep d ≤ s.base := by
  induction l generalizing d with
  | nil => cases hs
  | cons x l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hs with rfl | hs
    · refine Nat.le_trans (low_le_init _ _) ?_
      simp only [lowStep, hl, ↓reduceIte]
      exact Nat.min_le_right _ _
    · exact ih _ hs

theorem low_cases (l : List Slot) (d : Nat) :
    l.foldl lowStep d = d ∨ ∃ s ∈ l, s.live = true ∧ l.foldl lowStep d = s.base := by
  induction l generalizing d with
  | nil => exact .inl rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rcases ih (lowStep d x) with h | ⟨s, hs, hl, h⟩
    · rw [h]
      unfold lowStep
      split
      · rename_i hx
        rcases Nat.le_total d x.base with h1 | h1
        · exact .inl (Nat.min_eq_left h1)
        · exact .inr ⟨x, List.mem_cons_self .., hx, Nat.min_eq_right h1⟩
      · exact .inl rfl
    · exact .inr ⟨s, List.mem_cons_of_mem _ hs, hl, h⟩

/-- The fold is the lowest of `d` and the live bases. -/
theorem low_eq (l : List Slot) (d v : Nat) (h1 : v ≤ d)
    (h2 : ∀ s ∈ l, s.live = true → v ≤ s.base)
    (h3 : v = d ∨ ∃ s ∈ l, s.live = true ∧ s.base = v) : l.foldl lowStep d = v := by
  apply Nat.le_antisymm
  · rcases h3 with rfl | ⟨s, hs, hl, rfl⟩
    · exact low_le_init _ _
    · exact low_le _ _ hs hl
  · rcases low_cases l d with h | ⟨s, hs, hl, h⟩
    · rw [h]; exact h1
    · rw [h]; exact h2 s hs hl

theorem low_mod (l : List Slot) (d : Nat) (hd : d % 16 = 0)
    (hl : ∀ s ∈ l, s.live = true → s.base % 16 = 0) : l.foldl lowStep d % 16 = 0 := by
  rcases low_cases l d with h | ⟨s, hs, hv, h⟩
  · rw [h]; exact hd
  · rw [h]; exact hl s hs hv

/-! ## Blocks -/

/-- A block of objects: their allocations and the range `[lo, hi)` they lie
in. -/
structure Blk where
  ids : List AllocId
  lo : Nat
  hi : Nat

/-- Blocks one below the other, from `q` down. -/
def Chain : Nat → List Blk → Prop
  | _, [] => True
  | q, b :: bs => b.hi = q ∧ b.lo ≤ b.hi ∧ Chain b.lo bs

/-- The low end of the last block, or `q`. -/
def topOf : Nat → List Blk → Nat
  | q, [] => q
  | _, b :: bs => topOf b.lo bs

theorem topOf_append (q : Nat) (bs : List Blk) (b : Blk) : topOf q (bs ++ [b]) = b.lo := by
  induction bs generalizing q with
  | nil => rfl
  | cons x bs ih => exact ih _

theorem chain_append {q : Nat} {bs : List Blk} {b : Blk} :
    Chain q (bs ++ [b]) ↔ Chain q bs ∧ b.hi = topOf q bs ∧ b.lo ≤ b.hi := by
  induction bs generalizing q with
  | nil => simp [Chain, topOf]
  | cons x bs ih =>
    simp only [List.cons_append, Chain, topOf, ih]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

theorem chain_le {q : Nat} {bs : List Blk} (h : Chain q bs) :
    topOf q bs ≤ q ∧ ∀ b ∈ bs, topOf q bs ≤ b.lo ∧ b.hi ≤ q := by
  induction bs generalizing q with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x bs ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih h3
    simp only [topOf]
    refine ⟨by omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨i1, by omega⟩
    · have := i2 b hb; omega

/-- A later block lies below an earlier one. -/
theorem chain_below {q : Nat} {bs : List Blk} {b : Blk} (h : Chain q (bs ++ [b])) :
    ∀ b' ∈ bs, b.hi ≤ b'.lo := by
  obtain ⟨h1, h2, _⟩ := chain_append.1 h
  intro b' hb
  rw [h2]
  exact ((chain_le h1).2 b' hb).1

/-- The low end of the last block is `q` or the low end of a non-empty
block. -/
theorem chain_attained {q : Nat} {bs : List Blk} (h : Chain q bs) :
    topOf q bs = q ∨ ∃ b ∈ bs, b.lo < b.hi ∧ b.lo = topOf q bs := by
  induction bs generalizing q with
  | nil => exact .inl rfl
  | cons x bs ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [topOf]
    rcases ih h3 with e | ⟨b, hb, e1, e2⟩
    · rw [e]
      rcases Nat.lt_or_ge x.lo x.hi with hx | hx
      · exact .inr ⟨x, List.mem_cons_self .., hx, rfl⟩
      · exact .inl (by omega)
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, e1, e2⟩

/-! ## The invariant -/

/-- The live allocations after start-up's `S0` lie in the blocks `bs`, below
the stack pointer of `S0`, each within its block. -/
structure Good (top : Nat) (S0 : List Slot) (M : Raw.Mem) (bs : List Blk) : Prop where
  pre : ∀ i < S0.length, M.slots[i]? = S0[i]?
  chain : Chain (Placement.sp top S0) bs
  mem : ∀ b ∈ bs, ∀ id ∈ b.ids, S0.length ≤ id ∧ ∃ s, M.slots[id]? = some s ∧
    s.live = true ∧ b.lo ≤ s.base ∧ s.base < b.hi
  low : ∀ b ∈ bs, b.lo < b.hi → ∃ id ∈ b.ids, ∃ s, M.slots[id]? = some s ∧ s.base = b.lo
  only : ∀ id s, S0.length ≤ id → M.slots[id]? = some s → s.live = true →
    ∃ b ∈ bs, id ∈ b.ids
  align : ∀ b ∈ bs, b.lo % 16 = 0
  start : Placement.sp top S0 % 16 = 0
  fit : ∀ b ∈ bs, ∀ id ∈ b.ids, ∀ s, M.slots[id]? = some s → s.base + s.size ≤ b.hi
  /-- The raw machine has no range of automatic objects. -/
  auto : M.autoHi = 0

theorem split_slots {S0 : List Slot} {M : Raw.Mem} (pre : ∀ i < S0.length, M.slots[i]? = S0[i]?) :
    M.slots = S0 ++ M.slots.drop S0.length := by
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i S0.length with h | h
  · rw [List.getElem?_append_left h, pre i h]
  · rw [List.getElem?_append_right h, List.getElem?_drop]
    congr 1
    omega

/-- The oracle's stack pointer is the low end of the last block. -/
theorem good_sp {top : Nat} {S0 : List Slot} {M : Raw.Mem} {bs : List Blk}
    (h : Good top S0 M bs) : Placement.sp top M.slots = topOf (Placement.sp top S0) bs := by
  rw [sp_def, split_slots h.pre, List.foldl_append, ← sp_def]
  have hrest : ∀ id s, S0.length ≤ id → M.slots[id]? = some s →
      s ∈ M.slots.drop S0.length := by
    intro id s h1 h2
    rw [split_slots h.pre, List.getElem?_append_right h1] at h2
    exact List.mem_of_getElem? h2
  have hrest' : ∀ s ∈ M.slots.drop S0.length, ∃ id, S0.length ≤ id ∧ M.slots[id]? = some s := by
    intro s hs
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hs
    refine ⟨S0.length + j, by omega, ?_⟩
    rw [List.getElem_drop] at e
    rw [List.getElem?_eq_getElem (by simp at hj; omega), e]
  obtain ⟨c1, c2⟩ := chain_le h.chain
  apply low_eq _ _ _ c1
  · intro s hs hl
    obtain ⟨id, h1, h2⟩ := hrest' s hs
    obtain ⟨b, hb, hid⟩ := h.only id s h1 h2 hl
    obtain ⟨-, s', e1, -, e2, -⟩ := h.mem b hb id hid
    rw [h2] at e1
    cases e1
    exact Nat.le_trans (c2 b hb).1 e2
  · rcases chain_attained h.chain with e | ⟨b, hb, e1, e2⟩
    · exact .inl e
    · obtain ⟨id, hid, s, e3, e4⟩ := h.low b hb e1
      obtain ⟨hn, s', e5, e6, -⟩ := h.mem b hb id hid
      rw [e3] at e5
      cases e5
      exact .inr ⟨s, hrest id s hn e3, e6, by rw [e4, e2]⟩

/-! ## Allocation -/

/-- The bytes `Placement.stack` puts an object below a stack pointer that
is a multiple of 16. -/
theorem stack_base (q s F : Nat) (hq : q % 16 = 0) (h : max 4096 F ≤ (q - s - 1) / 16 * 16) :
    (q - s - 1) / 16 * 16 = q - Stack.room s ∧ Stack.room s ≤ q := by
  unfold Stack.room
  omega

theorem room_pos (s : Nat) : 16 ≤ Stack.room s := by
  unfold Stack.room; omega

theorem room_mod (s : Nat) : Stack.room s % 16 = 0 := by
  unfold Stack.room; omega

/-- Allocating with the stack oracle puts the object `room size` bytes
below the last block, which grows down to it. -/
theorem alloc_good {top : Nat} {S0 : List Slot} {M M' : Raw.Mem} {bs : List Blk} {b : Blk}
    {s a : Nat} {id base : Nat} (hp : ∃ code, M.place = Placement.stack top code)
    (h : Good top S0 M (bs ++ [b])) (ha : M.alloc s a = some (M', id, base)) :
    base = b.lo - Stack.room s ∧ Stack.room s ≤ b.lo ∧ max 4096 M.floor ≤ base ∧
      base + max s 1 + 1 ≤ M.limit ∧
      M' = { M with slots := M.slots ++ [⟨base, max s 1, true⟩] } ∧
      Good top S0 M' (bs ++ [⟨id :: b.ids, base, b.hi⟩]) := by
  have hsp := good_sp h
  rw [topOf_append] at hsp
  obtain ⟨code, hp⟩ := hp
  unfold Raw.Mem.alloc at ha
  simp only [hp, Placement.stack, hsp] at ha
  split at ha
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨e1, e2, e3⟩ := ha
    subst e1 e2 e3
    simp only [Raw.Mem.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨-, h4096⟩, hlim⟩, -⟩ := hf
    have hlo : b.lo % 16 = 0 := h.align b (by simp)
    obtain ⟨eb, hr⟩ := stack_base b.lo (max s 1) M.floor hlo h4096
    have hroom : Stack.room (max s 1) = Stack.room s := by unfold Stack.room; omega
    rw [hroom] at eb hr
    have hlen : S0.length ≤ M.slots.length := by
      rw [split_slots h.pre]; simp
    obtain ⟨c1, c2, c3⟩ := chain_append.1 h.chain
    have hpos := room_pos s
    refine ⟨eb, hr, h4096, hlim, by rw [hp], ?_⟩
    have old : ∀ i, i < M.slots.length →
        (M.slots ++ [(⟨(b.lo - max s 1 - 1) / 16 * 16, max s 1, true⟩ : Slot)])[i]? =
          M.slots[i]? := fun i hi => List.getElem?_append_left hi
    have new : (M.slots ++ [(⟨(b.lo - max s 1 - 1) / 16 * 16, max s 1, true⟩ : Slot)])[
        M.slots.length]? = some ⟨(b.lo - max s 1 - 1) / 16 * 16, max s 1, true⟩ := by simp
    have below := chain_below h.chain
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, h.start, ?_, h.auto⟩
    · show (M.slots ++ _)[i]? = _
      rw [old i (by omega)]; exact h.pre i hi
    · refine chain_append.2 ⟨c1, c2, ?_⟩
      show (b.lo - max s 1 - 1) / 16 * 16 ≤ b.hi
      omega
    · intro b' hb' x hx
      rcases List.mem_append.1 hb' with hb' | hb'
      · obtain ⟨n0, s', e1, e2, e3, e4⟩ := h.mem b' (List.mem_append_left _ hb') x hx
        have : x < M.slots.length := (List.getElem?_eq_some_iff.1 e1).1
        exact ⟨n0, s', by show (M.slots ++ _)[x]? = _; rw [old x this]; exact e1, e2, e3, e4⟩
      · simp only [List.mem_singleton] at hb'
        subst hb'
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hlen, _, new, rfl, Nat.le_refl _, by simp only; omega⟩
        · obtain ⟨n0, s', e1, e2, e3, e4⟩ := h.mem b (by simp) x hx
          have : x < M.slots.length := (List.getElem?_eq_some_iff.1 e1).1
          exact ⟨n0, s', by show (M.slots ++ _)[x]? = _; rw [old x this]; exact e1, e2,
            by simp only; omega, e4⟩
    · intro b' hb' hlt
      rcases List.mem_append.1 hb' with hb' | hb'
      · obtain ⟨x, hx, s', e1, e2⟩ := h.low b' (List.mem_append_left _ hb') hlt
        have : x < M.slots.length := (List.getElem?_eq_some_iff.1 e1).1
        exact ⟨x, hx, s', by show (M.slots ++ _)[x]? = _; rw [old x this]; exact e1, e2⟩
      · simp only [List.mem_singleton] at hb'
        subst hb'
        exact ⟨_, List.mem_cons_self .., _, new, rfl⟩
    · intro x s' hx e hl
      rcases Nat.lt_or_ge x M.slots.length with hlt | hge
      · have e' : M.slots[x]? = some s' := by rw [← old x hlt]; exact e
        obtain ⟨b', hb', hxb⟩ := h.only x s' hx e' hl
        rcases List.mem_append.1 hb' with hb' | hb'
        · exact ⟨b', List.mem_append_left _ hb', hxb⟩
        · simp only [List.mem_singleton] at hb'
          subst hb'
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            List.mem_cons_of_mem _ hxb⟩
      · have : x = M.slots.length := by
          have := (List.getElem?_eq_some_iff.1 e).1
          simp at this; omega
        subst this
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.mem_cons_self ..⟩
    · intro b' hb'
      rcases List.mem_append.1 hb' with hb' | hb'
      · exact h.align b' (List.mem_append_left _ hb')
      · simp only [List.mem_singleton] at hb'
        subst hb'
        show (b.lo - max s 1 - 1) / 16 * 16 % 16 = 0
        omega
    · intro b' hb' x hx s' e
      rcases Nat.lt_or_ge x M.slots.length with hlt | hge
      · have e' : M.slots[x]? = some s' := by rw [← old x hlt]; exact e
        rcases List.mem_append.1 hb' with hb' | hb'
        · exact h.fit b' (List.mem_append_left _ hb') x hx s' e'
        · simp only [List.mem_singleton] at hb'
          subst hb'
          rcases List.mem_cons.1 hx with rfl | hx
          · have := (List.getElem?_eq_some_iff.1 e').1
            omega
          · exact h.fit b (by simp) x hx s' e'
      · have : x = M.slots.length := by
          have := (List.getElem?_eq_some_iff.1 e).1
          simp at this; exact Nat.le_antisymm (Nat.lt_succ_iff.1 this) hge
        subst this
        rw [new] at e
        cases e
        rcases List.mem_append.1 hb' with hb' | hb'
        · obtain ⟨-, s2, e2, -⟩ := h.mem b' (List.mem_append_left _ hb') _ hx
          have := (List.getElem?_eq_some_iff.1 e2).1
          omega
        · simp only [List.mem_singleton] at hb'
          subst hb'
          show (b.lo - max s 1 - 1) / 16 * 16 + max s 1 ≤ b.hi
          omega
  · cases ha

/-! ## Ending lifetimes -/

theorem kills_slots (ids : List AllocId) (M : Raw.Mem) (i : Nat) :
    (ids.foldl Raw.Mem.kill M).slots[i]? =
      (M.slots[i]?).map fun s => if i ∈ ids then { s with live := false } else s := by
  induction ids generalizing M with
  | nil => simp
  | cons x ids ih =>
    simp only [List.foldl_cons, ih, Raw.Mem.kill, List.getElem?_modify]
    cases M.slots[i]? with
    | none => rfl
    | some s =>
      simp only [Option.map_some, List.mem_cons]
      by_cases h1 : x = i
      · subst h1; simp
      · by_cases h2 : i ∈ ids <;> simp [h1, h2, Ne.symm h1]

theorem kills_other (ids : List AllocId) (M : Raw.Mem) :
    ids.foldl Raw.Mem.kill M = { M with slots := (ids.foldl Raw.Mem.kill M).slots } := by
  induction ids generalizing M with
  | nil => rfl
  | cons x ids ih => simp only [List.foldl_cons]; rw [ih]; rfl

/-- Ending the lifetimes of the last block's objects removes the block. -/
theorem kill_good {top : Nat} {S0 : List Slot} {M : Raw.Mem} {bs : List Blk} {b : Blk}
    (h : Good top S0 M (bs ++ [b])) : Good top S0 (b.ids.foldl Raw.Mem.kill M) bs := by
  have below := chain_below h.chain
  -- an object of an earlier block is not in the last one
  have disj : ∀ b' ∈ bs, ∀ x ∈ b'.ids, x ∉ b.ids := by
    intro b' hb' x hx hxb
    obtain ⟨-, s1, e1, -, f1, f2⟩ := h.mem b' (List.mem_append_left _ hb') x hx
    obtain ⟨-, s2, e2, -, -, g2⟩ := h.mem b (by simp) x hxb
    rw [e1] at e2
    cases e2
    have := below b' hb'
    omega
  have same : ∀ x, x ∉ b.ids → (b.ids.foldl Raw.Mem.kill M).slots[x]? = M.slots[x]? := by
    intro x hx
    rw [kills_slots]
    cases M.slots[x]? <;> simp [hx]
  refine ⟨fun i hi => ?_, (chain_append.1 h.chain).1, ?_, ?_, ?_,
    fun b' hb' => h.align b' (List.mem_append_left _ hb'), h.start, ?_,
    by rw [kills_other]; exact h.auto⟩
  · rw [same i fun hx => by
      obtain ⟨n0, -⟩ := h.mem b (by simp) i hx
      omega]
    exact h.pre i hi
  · intro b' hb' x hx
    rw [same x (disj b' hb' x hx)]
    exact h.mem b' (List.mem_append_left _ hb') x hx
  · intro b' hb' hlt
    obtain ⟨x, hx, s, e1, e2⟩ := h.low b' (List.mem_append_left _ hb') hlt
    exact ⟨x, hx, s, by rw [same x (disj b' hb' x hx)]; exact e1, e2⟩
  · intro x s hx e hl
    by_cases hxb : x ∈ b.ids
    · rw [kills_slots] at e
      cases e' : M.slots[x]? with
      | none => rw [e'] at e; cases e
      | some s' =>
        rw [e'] at e
        simp only [Option.map_some, hxb, ↓reduceIte, Option.some.injEq] at e
        subst e
        cases hl
    · rw [same x hxb] at e
      obtain ⟨b', hb', hx'⟩ := h.only x s hx e hl
      rcases List.mem_append.1 hb' with hb' | hb'
      · exact ⟨b', hb', hx'⟩
      · simp only [List.mem_singleton] at hb'
        subst hb'
        exact absurd hx' hxb
  · intro b' hb' x hx s e
    rw [same x (disj b' hb' x hx)] at e
    exact h.fit b' (List.mem_append_left _ hb') x hx s e

end safecc.Compiler.StackProof
