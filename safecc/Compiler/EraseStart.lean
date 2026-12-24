-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EraseAct

/-!
# Pass 7: the start of a program

Program start-up (§5.1.2, §6.7.9p10) leaves a memory that satisfies the
invariant of the simulation proof of pass 7 (`MInv`): allocations have
their size, live ones are separated, all lie below every device region, and
the functions' allocations are live, so that they lie at distinct
addresses. The raw machine starts from the bytes of that memory
(`Raw.ofMem`), which are related to it (`MR`).
-/

namespace safecc.Compiler.Erase

open safecc.C (Ident Pointer Mem MemByte Platform AllocId Allocation Slot DataModel)
open RegStart (forIn_inv)

/-! ## The invariant of start-up -/

/-- The allocations `ids` exist and are live. -/
def Live (ids : List AllocId) (m : Mem) : Prop :=
  ∀ i ∈ ids, ∃ s : Slot, m.slots[i]? = some s ∧ s.live = true

/-- What start-up keeps. -/
structure SI (pf : Platform) (m : Mem) : Prop where
  wf : m.WF
  sep : m.Sep
  devices : ∀ d ∈ pf.devices, m.limit ≤ d.1 ∨ d.1 + d.2 ≤ m.floor

theorem Live.of_slots {ids : List AllocId} {m m' : Mem} (h : Live ids m)
    (he : m'.slots = m.slots) : Live ids m' := by
  intro i hi
  rw [he]
  exact h i hi

theorem alloc_slots {m m' : Mem} {kind : safecc.C.AllocKind} {s a : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : m.alloc kind s a ro init = some (m', id)) :
    ∃ sl : Slot, m'.slots = m.slots ++ [sl] ∧ sl.live = true ∧ id = m.slots.length := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨⟨m.place kind m.slots (max s 1) (max a 1), max s 1, true⟩,
      by simp [Mem.slots, Allocation.slot], rfl, by simp [Mem.slots]⟩
  · cases h

theorem Live.alloc {ids : List AllocId} {m m' : Mem} {kind : safecc.C.AllocKind} {s a : Nat}
    {ro : Bool} {init : List MemByte} {id : AllocId} (h : Live ids m)
    (ha : m.alloc kind s a ro init = some (m', id)) : Live (id :: ids) m' := by
  obtain ⟨sl, he, hl, rfl⟩ := alloc_slots ha
  intro i hi
  rw [he]
  rcases List.mem_cons.1 hi with rfl | hi
  · exact ⟨sl, by simp, hl⟩
  · obtain ⟨s', hs, hl'⟩ := h i hi
    exact ⟨s', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1]; exact hs, hl'⟩

theorem SI.alloc {pf : Platform} {m m' : Mem} {kind : safecc.C.AllocKind} {s a : Nat}
    {ro : Bool} {init : List MemByte} {id : AllocId} (h : SI pf m)
    (ha : m.alloc kind s a ro init = some (m', id)) : SI pf m' :=
  ⟨Mem.alloc_wf h.wf ha, Mem.alloc_sep h.sep ha, fun d hd => by
    rw [(Mem.alloc_extends ha).limit, (Mem.alloc_extends ha).floor]; exact h.devices d hd⟩

theorem SI.store {pf : Platform} {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : SI pf m) (hs : m.storeBytes p bs al = .ok m') : SI pf m' :=
  ⟨storeBytes_wf h.wf hs, h.sep.of_slots (storeBytes_slots hs), fun d hd => by
    rw [(Mem.storeBytes_extends hs).limit, (Mem.storeBytes_extends hs).floor]
    exact h.devices d hd⟩

theorem slots_readOnly (m : Mem) (id : AllocId) :
    ({ m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } : Mem).slots =
      m.slots := by
  apply List.ext_getElem?
  intro j
  simp only [Mem.slots, List.getElem?_map, List.getElem?_modify]
  cases m.allocs[j]? with
  | none => rfl
  | some a => simp only [Option.map_some]; split <;> rfl

theorem SI.readOnly {pf : Platform} {m : Mem} (h : SI pf m) (id : AllocId) :
    SI pf { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } := by
  refine ⟨?_, h.sep.of_slots (slots_readOnly m id), h.devices⟩
  intro b hb
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hb
  simp only [List.getElem_modify] at e
  have hj' : j < m.allocs.length := by simpa using hj
  split at e <;> subst e
  · exact h.wf m.allocs[j] (List.getElem_mem hj')
  · exact h.wf _ (List.getElem_mem hj')

theorem foldl_min_dev (F : Nat) (l : List (Nat × Nat)) (a : Nat) :
    ∀ d ∈ l, F ≤ d.1 → l.foldl (fun l d => if F ≤ d.1 then min l d.1 else l) a ≤ d.1 := by
  induction l generalizing a with
  | nil => intro d hd; cases hd
  | cons x l ih =>
    intro d hd hF
    rcases List.mem_cons.1 hd with rfl | hd
    · refine Nat.le_trans (SelStart.foldl_min_le F l _) ?_
      simp only [hF, ↓reduceIte]
      exact Nat.min_le_right _ _
    · exact ih _ d hd hF

theorem startup_si {dm : DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : SI pf r.mem ∧ Live r.funIds r.mem := by
  unfold safecc.C.startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hchk
  split at h
  · cases h
  rename_i v1 hv1
  -- the objects with static storage duration
  have g1 : SI pf v1.1 := by
    refine forIn_inv gs (fun s => SI pf s.1) ?_ _ _
      ⟨fun a ha => by simp [Mem.empty] at ha, fun i _ _ _ _ ha => by simp [Mem.empty] at ha,
        fun d hd => by
          by_cases hF : pf.floor ≤ d.1
          · exact Or.inl (foldl_min_dev pf.floor pf.devices _ d hd hF)
          · right
            show d.1 + d.2 ≤ pf.floor
            simp only [List.any_eq_true, not_exists, not_and, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq, not_or] at hchk
            have := (hchk d hd).2
            omega⟩ hv1
    intro g s r hs hf
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        exact hs.alloc hal
      · cases hf
    · cases hf
  split at h
  · cases h
  rename_i v2 hv2
  -- the functions
  have g2 : SI pf v2.1 ∧ Live v2.2.2 v2.1 := by
    refine forIn_inv fs (fun s => SI pf s.1 ∧ Live s.2.2 s.1) ?_ _ _
      ⟨g1, fun i hi => by simp at hi⟩ hv2
    intro f s r hs hf
    split at hf
    · rename_i m' id hal
      cases hf
      exact ⟨hs.1.alloc hal, hs.2.alloc hal⟩
    · cases hf
  split at h
  · cases h
  rename_i v3 hv3
  -- the constant initialisers
  have g3 : SI pf v3 ∧ Live v2.2.2 v3 := by
    refine forIn_inv gs (fun s => SI pf s ∧ Live v2.2.2 s) ?_ _ _ g2 hv3
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
      · rename_i m' hin
        cases hf
        refine forIn_inv g.init (fun s => SI pf s ∧ Live v2.2.2 s) ?_ _ _ hs hin
        intro item s1 r1 hs1 hf1
        split at hf1
        · rename_i m2 hm2
          cases hf1
          split at hm2
          · exact ⟨hs1.1.store hm2, hs1.2.of_slots (storeBytes_slots hm2)⟩
          · split at hm2
            · exact ⟨hs1.1.store hm2, hs1.2.of_slots (storeBytes_slots hm2)⟩
            · cases hm2
        · cases hf1
    · cases hf
  split at h
  · cases h
  rename_i v4 hv4
  -- objects defined `const` become read-only
  have g4 : SI pf v4 ∧ Live v2.2.2 v4 := by
    refine forIn_inv gs (fun s => SI pf s ∧ Live v2.2.2 s) ?_ _ _ g3 hv4
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
        exact ⟨hs.1.readOnly _, hs.2.of_slots (slots_readOnly _ _)⟩
      · cases hf; exact hs
    · cases hf; exact hs
  cases h
  exact g4

/-- Live allocations at distinct identifiers lie at distinct addresses. -/
theorem funsOK_of_live {fs : List AllocId} {m : Mem} (hs : m.Sep) (hl : Live fs m) :
    FunsOK fs m := by
  refine ⟨fun i hi => ?_, fun i hi j hj a b ha hb hab => ?_⟩
  · obtain ⟨s, hs', -⟩ := hl i hi
    have := (List.getElem?_eq_some_iff.1 hs').1
    simpa [Mem.slots] using this
  · refine Classical.byContradiction fun hne => ?_
    have live : ∀ k ∈ fs, ∀ c : Allocation, m.allocs[k]? = some c → c.live = true := by
      intro k hk c hc
      obtain ⟨s, hs', hl'⟩ := hl k hk
      simp only [Mem.slots, List.getElem?_map, hc, Option.map_some, Option.some.injEq] at hs'
      rw [← hs'] at hl'
      exact hl'
    rcases hs i j a b hne ha hb (live i hi a ha) (live j hj b hb) with h1 | h1 <;> omega

/-! ## The raw memory at the start -/

theorem find_some_mem {α : Type} {p : α → Bool} {l : List α} {x : α} (h : l.find? p = some x) :
    x ∈ l ∧ p x = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- The raw memory of a C memory represents it. -/
theorem ofMem_rel {m : Mem} (hw : m.WF) (hs : m.Sep) : MR m (Raw.ofMem m) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun id a ha hl hk i hi => ?_, fun i hi => ?_, rfl⟩
  rotate_left
  · simp only [Raw.ofMem, Raw.funIds, List.mem_map, List.mem_filter] at hi
    obtain ⟨⟨a, j⟩, ⟨hm, hk⟩, rfl⟩ := hi
    rw [List.mem_zipIdx_iff_getElem?] at hm
    exact ⟨a, hm, by simpa using hk⟩
  have hsz : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  show BR a.bytes[i] (Raw.byteAt m (a.base + i))
  unfold Raw.byteAt
  have hp : (a.live && a.kind == .object && a.base ≤ a.base + i &&
      a.base + i < a.base + a.size) = true := by
    simp [hl, hk]; omega
  cases hf : m.allocs.find? (fun x => x.live && x.kind == .object && x.base ≤ a.base + i &&
      a.base + i < x.base + x.size) with
  | none =>
    exact absurd (List.find?_eq_none.1 hf a (List.mem_of_getElem? ha)) (by simp only [hp]; simp)
  | some x =>
    obtain ⟨hx, hpx⟩ := find_some_mem hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpx
    obtain ⟨⟨⟨hxl, -⟩, h1⟩, h2⟩ := hpx
    have hja : m.allocs[j]? = some m.allocs[j] := List.getElem?_eq_getElem hj
    by_cases e : j = id
    · subst e
      rw [ha] at hja
      cases hja
      simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
      generalize m.allocs[j].bytes[i] = b
      cases b with
      | uninit | indet => trivial
      | byte v pr => rfl
    · rcases hs j id _ a e hja ha hxl hl with h3 | h3 <;> omega

end safecc.Compiler.Erase
