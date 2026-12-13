-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegCorrect

/-!
# Pass 3: the start of a program

Program start-up (§5.1.2, §6.7.9p10) only stores pointers to the objects and
functions it has allocated: no byte of memory and no address in the context
refers to an allocation that does not exist. So the memory invariant of
pass 3 holds at the start with no registerised object (`R` empty).
-/

namespace safecc.Compiler.RegStart

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome Prog Platform
  MemByte Provenance Allocation)
open safecc.C.Interp
open RegMem RegAct

/-- No registerised object. -/
abbrev R0 : AllocId → Bool := fun _ => false

theorem forIn_inv {α σ ε : Type} (l : List α) {f : α → σ → Except ε (ForInStep σ)}
    (P : σ → Prop) (hf : ∀ a s r, P s → f a s = .ok r → P r.value) :
    ∀ s0 s, P s0 → forIn l s0 f = .ok s → P s := by
  induction l with
  | nil => intro s0 s h e; cases e; exact h
  | cons a l ih =>
    intro s0 s h e
    rw [List.forIn_cons] at e
    cases hfa : f a s0 with
    | error err => rw [hfa] at e; cases e
    | ok r =>
      rw [hfa] at e
      have hr := hf a s0 r h hfa
      cases r with
      | done b => cases e; exact hr
      | yield b => exact ih b s hr e

theorem ok0 {m : Mem} (h : ∀ a ∈ m.allocs, ∀ b ∈ a.bytes, BG R0 m b) : Ok R0 m :=
  ⟨nofun, h, fun _ _ _ _ => rfl⟩

theorem Ok.alloc_init {m m' : Mem} {kind size align ro} {init : List MemByte} {id : AllocId}
    (ho : Ok R0 m) (hi : ∀ b ∈ init, BG R0 m b)
    (h : m.alloc kind size align ro init = some (m', id)) :
    Ok R0 m' ∧ m.allocs.length < m'.allocs.length ∧ id = m.allocs.length := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨ok0 fun a ha b hb => ?_, by simp, rfl⟩
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact BG.mono (ho.bytes a ha b hb) (by simp)
    · rcases List.mem_append.mp (List.mem_of_mem_take hb) with hb | hb
      · exact BG.mono (hi b hb) (by simp)
      · rw [(List.mem_replicate.mp hb).2]; trivial
  · cases h

theorem Ok.readOnly {m : Mem} (ho : Ok R0 m) (id : AllocId) :
    Ok R0 { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } ∧
      (m.allocs.modify id fun a => { a with readOnly := true }).length = m.allocs.length := by
  have hl : (m.allocs.modify id fun a => { a with readOnly := true }).length = m.allocs.length :=
    List.length_modify ..
  refine ⟨ok0 fun a ha b hb => ?_, hl⟩
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
  have hj' : j < m.allocs.length := hl ▸ hj
  rw [List.getElem_modify] at e
  split at e
  · subst e
    exact BG.mono (ho.bytes _ (List.getElem_mem hj') b hb) (Nat.le_of_eq hl.symm)
  · subst e
    exact BG.mono (ho.bytes _ (List.getElem_mem hj') b hb) (Nat.le_of_eq hl.symm)

/-- The start-up memory and addresses refer to existing allocations only. -/
structure Good (m : Mem) (ps : List (Ident × Pointer)) : Prop where
  ok : Ok R0 m
  ptrs : ∀ x q, (x, q) ∈ ps → PG R0 m q.prov

theorem startup_good {dm : safecc.C.DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : Good r.mem (r.globals ++ r.funPtrs) := by
  unfold safecc.C.startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i tenv _
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  -- the objects with static storage duration
  have g1 : Good v1.1 v1.2.1 := by
    refine forIn_inv gs (fun s => Good s.1 s.2.1) ?_ _ _ ⟨ok0 (fun a ha => by simp [Mem.empty] at ha), fun _ _ h => by simp at h⟩ hv1
    intro g s r hs hf
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        obtain ⟨ho', hl, hid⟩ := Ok.alloc_init hs.ok
          (fun b hb => by rw [(List.mem_replicate.mp hb).2]; trivial) hal
        refine ⟨ho', fun x q hq => ?_⟩
        rcases List.mem_cons.mp hq with e | hq
        · cases e; exact ⟨by rw [hid]; exact hl, rfl⟩
        · exact PG.mono (hs.ptrs x q hq) (Nat.le_of_lt hl)
      · cases hf
    · cases hf
  split at h
  · cases h
  rename_i v2 hv2
  -- the functions
  have g2 : Good v2.1 (v1.2.1 ++ v2.2.1) := by
    refine forIn_inv fs (fun s => Good s.1 (v1.2.1 ++ s.2.1)) ?_ _ _
      ⟨g1.ok, by simpa using g1.ptrs⟩ hv2
    intro f s r hs hf
    split at hf
    · rename_i m' id hal
      cases hf
      obtain ⟨ho', hl, hid⟩ := Ok.alloc_init (init := []) hs.ok nofun hal
      refine ⟨ho', fun x q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact PG.mono (hs.ptrs x q (List.mem_append_left _ hq)) (Nat.le_of_lt hl)
      · rcases List.mem_cons.mp hq with e | hq
        · cases e; exact ⟨by rw [hid]; exact hl, rfl⟩
        · exact PG.mono (hs.ptrs x q (List.mem_append_right _ hq)) (Nat.le_of_lt hl)
    · cases hf
  split at h
  · cases h
  rename_i v3 hv3
  -- the constant initialisers
  have hstore : ∀ (m m' : Mem) (p : Pointer) (bs : List MemByte) (al : Nat),
      Good m (v1.2.1 ++ v2.2.1) → (∀ b ∈ bs, BG R0 m b) → m.storeBytes p bs al = .ok m' →
      Good m' (v1.2.1 ++ v2.2.1) := by
    intro m m' p bs al hg hbs hst
    obtain ⟨ho', hl⟩ := Ok.store hg.ok hbs hst
    exact ⟨ho', fun x q hq => PG.mono (hg.ptrs x q hq) (Nat.le_of_eq hl)⟩
  have g3 : Good v3 (v1.2.1 ++ v2.2.1) := by
    refine forIn_inv gs (fun s => Good s (v1.2.1 ++ v2.2.1)) ?_ _ _ g2 hv3
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
      · rename_i m' hin
        cases hf
        refine forIn_inv g.init (fun s => Good s (v1.2.1 ++ v2.2.1)) ?_ _ _ hs hin
        intro item s1 r1 hs1 hf1
        split at hf1
        · rename_i m2 hm2
          cases hf1
          split at hm2
          · exact hstore _ _ _ _ _ hs1 (fun b hb => by
              simp only [Mem.encodeInt, List.mem_map] at hb
              obtain ⟨_, _, rfl⟩ := hb; trivial) hm2
          · split at hm2
            · rename_i p hp
              refine hstore _ _ _ _ _ hs1 (fun b hb => ?_) hm2
              simp only [Mem.encodePtr, List.mem_map] at hb
              obtain ⟨_, _, rfl⟩ := hb
              show PG R0 s1 p.prov
              cases hl : List.lookup _ v1.2.1 with
              | some q =>
                rw [hl] at hp; cases hp
                exact hs1.ptrs _ _ (List.mem_append_left _ (RegSim.mem_of_lookup hl))
              | none =>
                rw [hl] at hp
                exact hs1.ptrs _ _ (List.mem_append_right _ (RegSim.mem_of_lookup hp))
            · cases hm2
        · cases hf1
    · cases hf
  split at h
  · cases h
  rename_i v4 hv4
  -- objects defined `const` become read-only
  have g4 : Good v4 (v1.2.1 ++ v2.2.1) := by
    refine forIn_inv gs (fun s => Good s (v1.2.1 ++ v2.2.1)) ?_ _ _ g3 hv4
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
        obtain ⟨ho', hl⟩ := Ok.readOnly hs.ok _
        exact ⟨ho', fun x q hq => PG.mono (hs.ptrs x q hq) (Nat.le_of_eq hl.symm)⟩
      · cases hf; exact hs
    · cases hf; exact hs
  cases h
  exact g4

/-! ## The theorem -/

open Flat (Stmt State)
open RegStep RegCorrect
open safecc.C (startProgram initProgram mainType)

theorem erase_empty (m : Mem) : erase R0 m = m := by
  cases m with
  | mk allocs next limit events =>
    simp only [erase, eraseA, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp

/-- What start-up gives: the data model of the target, memory and addresses
that refer to existing allocations, and `main` among the functions. -/
theorem start_good {B : Type} {t : safecc.Target} {prog : Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    ctx.dm = t.dataModel ∧ Good m (ctx.globals ++ ctx.funPtrs) ∧ ∃ x, (x, p) ∈ ctx.funPtrs := by
  unfold startProgram initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · rename_i hm
    cases h
    exact ⟨rfl, startup_good hsu, _, RegSim.mem_of_lookup hm⟩
  · cases h

/-- The data models of the supported targets give every scalar a positive
size. -/
theorem dmPos_all : ∀ t ∈ safecc.Target.all, RegProof.DMPos t.dataModel := by
  intro t ht
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨fun k => by cases k <;> decide, by decide⟩

theorem trProg_eq (prog : Flat.Program) : Registerise.trProg prog = Kit.mapProg tb prog := rfl

/-- The initial states correspond: the call of `main` in the memory of
start-up. -/
theorem match_start {t : safecc.Target} {prog : Flat.Program} {pf : Platform}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    RS ctx (.call mainType (.ptr p) [] [], m) (.call mainType (.ptr p) [] [], m) := by
  obtain ⟨-, hg, x, hp⟩ := start_good h
  exact ⟨R0, hg.ok, (erase_empty m).symm,
    ⟨fun x q hq => hg.ptrs x q (List.mem_append_right _ hq),
      fun x q hq => hg.ptrs x q (List.mem_append_left _ hq)⟩,
    .call .nil (Nat.zero_le _) (hg.ptrs x p (List.mem_append_right _ hp)) nofun⟩

/-- **Pass 3 is correct.** If the flat program starts up, so does its
registerised form, with the same memory; and if the flat program does not
fail, then neither does the registerised program, which terminates exactly
when the flat program does, with the same exit status and trace, and
otherwise produces the same trace prefixes. The data model must give every
scalar type a positive size (§6.2.6.1p2, §6.2.5); `dmPos_all` shows the
supported targets do. -/
theorem reg_correct {t : safecc.Target} {prog : Flat.Program} {pf : Platform}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (hdm : RegProof.DMPos t.dataModel)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Flat.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (Registerise.trProg prog) pf = .ok (tctx ctx, m, p) ∧
    (Flat.lts (tctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Flat.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Flat.lts (tctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Flat.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Flat.lts (tctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Flat.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Flat.lts (tctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  refine ⟨by rw [trProg_eq, Kit.startProgram_map, h]; rfl, ?_⟩
  obtain ⟨hd, -, -⟩ := start_good h
  exact (sim (hd ▸ hdm)).preserves (Flat.lts_eventsGrow _) (match_start h) hsafe

end safecc.Compiler.RegStart
