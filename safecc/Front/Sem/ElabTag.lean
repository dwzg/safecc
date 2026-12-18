-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProto
import safecc.Front.Sem.LUnit

/-!
# The elaborator on definitions of structure and union types

A definition of a structure or union type of the fragment at file scope
(`ltagDecl`, §6.7.2.1, §6.7.2.3p6) gives the elaborator the type the
surface semantics has, with the same tag and the same layout
(`elabStruct_ok`, `TypeEnv.define`), and records which members are
`const` (§6.7.3). `FileTags` says that the structure and union types in
scope at file scope agree with the elaborator's state, and with the
core program's types (`defineAll`); a definition keeps it
(`FileTags.define`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-! ## The elaborator on the members -/


theorem newCoreTag_fresh {x : String} {k : CompositeKind} {s s' : Elab.St} {c : String}
    (hct : x ∉ s.coreTags) (hnx : s.tagNext.lookup x = none)
    (h : newCoreTag x k s = .ok (c, s')) :
    c = x ∧ s' = { s with coreTags := x :: s.coreTags, tagSrc := (x, k, x, s.unit) :: s.tagSrc,
                          tagNext := (x, 1) :: s.tagNext.filter (·.1 != x) } := by
  unfold newCoreTag at h
  esimp h
  rw [hnx] at h
  simp only [Option.getD_none, freshFrom, hct, decide_false, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A loop each of whose steps goes on keeps an invariant of the prefix of
the list it has gone through. -/
theorem forIn_pre {α β : Type} (l0 : List α) (I : List α → β → Elab.St → Prop)
    (f : α → β → E (ForInStep β))
    (hstep : ∀ pre x rest b s r s', pre ++ x :: rest = l0 → I pre b s → f x b s = .ok (r, s') →
      ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s') :
    ∀ (rest pre : List α) (b : β) (s : Elab.St) (b1 : β) (s1 : Elab.St), pre ++ rest = l0 →
      I pre b s → forIn rest b f s = .ok (b1, s1) → I l0 b1 s1
  | [], pre, b, s, b1, s1, hl, hI, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [← hl] using hI
  | x :: rest, pre, b, s, b1, s1, hl, hI, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, s2, h2, h⟩ := stbind_ok h
    obtain ⟨b', rfl, hI'⟩ := hstep pre x rest b s r s2 hl hI h2
    exact forIn_pre l0 I f hstep rest (pre ++ [x]) b' s2 b1 s1 (by simpa using hl) hI' h

theorem mapM_split {α β : Type} (f : α → Option β) :
    ∀ (pre : List α) (x : α) (rest : List α) (ms : List β), (pre ++ x :: rest).mapM f = some ms →
      ∃ pms m rms, pre.mapM f = some pms ∧ f x = some m ∧ rest.mapM f = some rms ∧
        ms = pms ++ m :: rms
  | [], x, rest, ms, h => by
    simp only [List.nil_append, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨m, hm, rms, hr, rfl⟩ := h
    exact ⟨[], m, rms, rfl, hm, hr, rfl⟩
  | a :: pre, x, rest, ms, h => by
    simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, ms', h', rfl⟩ := h
    obtain ⟨pms, m, rms, h1, h2, h3, rfl⟩ := mapM_split f pre x rest ms' h'
    refine ⟨b :: pms, m, rms, ?_, h2, h3, rfl⟩
    simp [List.mapM_cons, hb, h1]

theorem mapM_snoc {α β : Type} (f : α → Option β) {pre : List α} {x : α} {pms : List β} {m : β}
    (h1 : pre.mapM f = some pms) (h2 : f x = some m) : (pre ++ [x]).mapM f = some (pms ++ [m]) := by
  induction pre generalizing pms with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1
    simp [List.mapM_cons, h2]
  | cons a pre ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h1
    obtain ⟨b, hb, pms', h', rfl⟩ := h1
    simp [List.mapM_cons, hb, ih h']

theorem lmember_some {st : String → Option (CompositeKind × String)} {d : Ast.StructDecl}
    {x : String} {t : CType} {c : Bool} (h : lmember st d = some (x, t, c)) :
    ∃ specs ptrs dd t0 c0, d = .field specs [.mk (.mk ptrs dd) none] ∧
      lbase st specs = some (t0, c0) ∧ ptrs.all (·.all (· == "const")) = true ∧
      ldirect (ptrDecl (t0, c0) ptrs).1 dd = some (x, t) ∧ (ptrDecl (t0, c0) ptrs).2 = c := by
  unfold lmember at h
  split at h
  · rename_i specs ptrs dd
    rcases hp : lbase st specs with _ | ⟨t0, c0⟩ <;> simp only [hp] at h
    · cases h
    split at h
    · rename_i hq
      obtain ⟨⟨x', t'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨specs, ptrs, dd, t0, c0, rfl, hp, hq, hd, rfl⟩
    · cases h
  · cases h

theorem hasFlex_nil {s : Elab.St} (h : s.flex = []) : ∀ n t, hasFlex s n t = false
  | 0, _ => by simp [hasFlex]
  | n + 1, .composite k tag => by
    simp only [hasFlex, h, List.lookup_nil, Option.isSome_none, Bool.false_or, Bool.and_eq_false_iff]
    right
    split
    · simp [hasFlex_nil h n]
    · rfl
  | n + 1, .void | n + 1, .int _ | n + 1, .float _ | n + 1, .pointer .. | n + 1, .array ..
  | n + 1, .function .. => by simp [hasFlex]

theorem checkAlignas_zero (t : CType) (w : String) (s : Elab.St) :
    checkAlignas 0 t w s = .ok ((), s) := by
  simp [checkAlignas, pure, StateT.pure, Except.pure]

theorem alignOf_eq {t : CType} {s : Elab.St} {n a : Nat} (h : sizeAlign s.dm s.tenv t = some (n, a)) :
    alignOf t s = .ok (a, s) := by
  simp [alignOf, h, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure]


theorem eraseDups_length_le {α : Type} [BEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := List.length_filter_le (fun b => !b == a) as
    have := eraseDups_length_le n (as.filter fun b => !b == a) (by simp at h; omega)
    omega

theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, h, he => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons] at he
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_length_le (n+1) (as.filter fun b => !b == a) (by simp at h; omega)
    have h3 : (as.filter fun b => !b == a).length = as.length := by omega
    have h4 : (as.filter fun b => !b == a) = as :=
      List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 h3)
    rw [h4] at he
    refine List.nodup_cons.2 ⟨?_, nodup_of_eraseDups n as (by simp at h; omega) (by omega)⟩
    intro ha
    have := List.length_filter_eq_length_iff.1 h3 a ha
    simp at this

/-- The members of the fragment as the core has them: the names and
types of the members (§6.7.2.1p6, p7). -/
def coreMembers (ms : List (String × CType × Bool)) : List Member :=
  ms.map fun m => { name := m.1, ty := m.2.1 }

/-- The qualifiers the elaborator records of the members `ms` of the type
`(k, tag)`, the last first: the `const` members (§6.7.3). -/
def memberQs (k : CompositeKind) (tag : String) (ms : List (String × CType × Bool)) :
    List ((CompositeKind × String × String) × Bool × Bool) :=
  (ms.filterMap fun m => if m.2.2 then some ((k, tag, m.1), true, false) else none).reverse

theorem memberQs_snoc (k : CompositeKind) (tag : String) (pms : List (String × CType × Bool))
    (y : String) (ty : CType) (cq : Bool) :
    memberQs k tag (pms ++ [(y, ty, cq)]) =
      (if cq then [((k, tag, y), true, false)] else []) ++ memberQs k tag pms := by
  cases cq <;> simp [memberQs]

theorem define_nodup {dm : DataModel} {env E : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm env d = some E) : (d.members.map (·.name)).Nodup ∧ d.members ≠ [] := by
  unfold TypeEnv.define at h
  split at h
  · cases h
  rename_i h0
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  rename_i h4
  refine ⟨nodup_of_eraseDups _ _ (Nat.le_refl _) ?_, by simpa using h1⟩
  simpa using h4

set_option maxHeartbeats 1000000 in
theorem elabStruct_ok (n : Nat) (u : Bool) (tag : String) (members : List Ast.StructDecl) (s s' : Elab.St) (t : CType)
  (st : String → Option (CompositeKind × String)) (ms : List (String × CType × Bool))
  (hm : members.mapM (lmember st) = some ms)
  (hok : ∀ m ∈ ms, objTy s.tenv m.2.1 = true) {E : TypeEnv}
  (hdef : TypeEnv.define s.dm s.tenv { kind := if u then .union else .struct, tag := tag, members := coreMembers ms } = some E)
  (hpos : ∀ ci ∈ s.tenv, 0 < ci.size) (hs : PSane s.dm)
  (hfl : s.flex = [])
  (f0 : List (String × TagInfo)) (fs0 : List (List (String × TagInfo))) (htg : s.tags = f0 :: fs0)
  (hT : ∀ (s1 : Elab.St), s1.tags = ((tag, ({ isEnum := false, kind := if u then .union else .struct, core := tag } : TagInfo)) :: f0) :: fs0 → TagsOk st s1)
  (hhere : s.tags.head?.bind (·.lookup tag) = none)
  (hct : tag ∉ s.coreTags) (hnx : s.tagNext.lookup tag = none)
  (he : elabStruct (n+1) u (some tag) members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) tag ∧
    s' = { s with
      coreTags := tag :: s.coreTags
      tagSrc := (tag, (if u then .union else .struct : CompositeKind), tag, s.unit) :: s.tagSrc
      tagNext := (tag, 1) :: s.tagNext.filter (·.1 != tag)
      tags := ((tag, ({ isEnum := false, kind := if u then .union else .struct, core := tag } : TagInfo)) :: f0) :: fs0
      memberQuals := memberQs (if u then .union else .struct) tag ms ++ s.memberQuals
      tenv := E
      composites := s.composites.push { kind := if u then .union else .struct, tag := tag, members := coreMembers ms } } := by
  have hnd : (ms.map (·.1)).Nodup := by
    have := (define_nodup hdef).1
    simpa [coreMembers, Function.comp_def] using this
  rw [elabStruct] at he
  simp only [bind] at he
  obtain ⟨c, s1, h1, he⟩ := stbind_ok he
  obtain ⟨d, s0, h0, h1⟩ := stbind_ok h1
  have hd : lookupTagHere tag s = .ok (none, s) := by
    simp only [lookupTagHere, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]; rw [hhere]
  rw [hd] at h0
  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨c2, s2, h2, h1⟩ := stbind_ok h1
  obtain ⟨hc2, rfl⟩ := newCoreTag_fresh hct hnx h2
  subst hc2
  obtain ⟨u3, s3, h3, h1⟩ := stbind_ok h1
  simp only [bindTag, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, htg,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h3
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨-, rfl⟩ := h3
  obtain ⟨r, sL, hL, he⟩ := stbind_ok he
  generalize hS1 : ({ s with
      coreTags := c2 :: s.coreTags
      tagSrc := (c2, (if u then .union else .struct : CompositeKind), c2, s.unit) :: s.tagSrc
      tagNext := (c2, 1) :: s.tagNext.filter (·.1 != c2)
      tags := ((c2, ({ isEnum := false, kind := if u then .union else .struct, core := c2 } : TagInfo)) :: f0) :: fs0 } : Elab.St) = S0 at hL
  have hS0d : S0.dm = s.dm := by rw [← hS1]
  have hS0t : S0.tenv = s.tenv := by rw [← hS1]
  have hS0f : S0.flex = [] := by rw [← hS1]; exact hfl
  have := forIn_pre members (fun pre (b : List Member × List String × Nat × Nat × Option Nat × Nat × List BitField × List Member × Nat × Option (String × CType × Bool × Bool) × Nat) sx =>
      ∃ pms, pre.mapM (lmember st) = some pms ∧ b.1 = coreMembers pms ∧ b.2.1 = (pms.map (·.1)).reverse ∧
        b.2.2.2.2.1 = none ∧ b.2.2.2.2.2.2.1 = [] ∧ b.2.2.2.2.2.2.2.1 = [] ∧ b.2.2.2.2.2.2.2.2.1 = 1 ∧
        b.2.2.2.2.2.2.2.2.2.1 = none ∧
        sx = { S0 with memberQuals := memberQs (if u then .union else .struct) c2 pms ++ S0.memberQuals })
      _ ?step members [] _ _ _ _ rfl ?init hL
  case init => exact ⟨[], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case step =>
    intro pre x rest b sx r s'' hpre hI hf
    obtain ⟨pms, hpm, hb1, hb2, hb5, hb7, hb8, hb9, hb10, rfl⟩ := hI
    obtain ⟨pms', m, rms, hpm', hxm, hrm, hms⟩ := mapM_split _ pre x rest ms (by rw [hpre]; exact hm)
    rw [hpm] at hpm'
    cases hpm'
    obtain ⟨y, ty, cq⟩ := m
    obtain ⟨specs, ptrs, dd, t0, c0, rfl, hb, hq, hdd, hc⟩ := lmember_some hxm
    obtain ⟨bm, bn, bc, bbp, bst, brun, bbf, bpad, bmin, bfl, bfa⟩ := b
    simp only at hb1 hb2 hb5 hb7 hb8 hb9 hb10
    subst hb1 hb2 hb5 hb7 hb8 hb9 hb10
    dsimp only at hf
    have hTx : TagsOk st { S0 with memberQuals := memberQs (if u then .union else .struct) c2 pms ++ S0.memberQuals } :=
      hT _ (by rw [← hS1])
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨info, s5, h5, hf⟩ := stbind_ok hf
    obtain ⟨rfl, rfl⟩ := elabSpecs_lbase hb hTx h5
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
    simp only [List.forIn_cons, List.forIn_nil] at h6
    obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
    obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
    obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect hq (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h8
    rw [ptrQ_fold _ _ _ hq] at h7
    simp only at h7
    have hy : y ∉ pms.map (·.1) := by
      have h := hnd
      rw [hms] at h
      simp only [List.map_append, List.map_cons] at h
      intro hy
      exact (List.nodup_append.1 h).2.2 _ hy _ List.mem_cons_self rfl
    have hny : ((pms.map (·.1)).reverse.contains y) = false := by simp [hy]
    simp only [hny, Bool.false_eq_true, ↓reduceIte] at h7
    have hot : objTy s.tenv ty = true := hok (y, ty, cq) (by rw [hms]; simp)
    obtain ⟨al, hsa, hsz⟩ := objTy_size hs _ hpos ty hot
    split at h7
    · simp [objTy] at hot
    obtain ⟨b4, s9, h9, h7⟩ := stbind_ok h7
    rw [isComplete_eq] at h9
    simp only [Except.ok.injEq, Prod.mk.injEq] at h9
    obtain ⟨rfl, rfl⟩ := h9
    simp only [hS0d, hS0t, hsa, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
    have hal : ∀ sx : Elab.St, sx.dm = s.dm → sx.tenv = s.tenv → alignOf ty sx = .ok (al, sx) :=
      fun sx h1 h2 => alignOf_eq (by rw [h1, h2]; exact hsa)
    have hso : ∀ sx : Elab.St, sx.dm = s.dm → sx.tenv = s.tenv →
        Elab.sizeOf ty sx = .ok (szOf s.dm s.tenv ty, sx) :=
      fun sx h1 h2 => sizeOf_eq (by rw [h1, h2]; exact hsa)
    have hfx : ∀ sx : Elab.St, sx.flex = [] → hasFlex sx fuel ty = false := fun sx h => hasFlex_nil h _ _
    rw [hc] at h7
    cases u <;> cases cq <;>
    simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
      StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      checkAlignas_zero, hal, hso, hfx, hS0f, Bool.and_false, Bool.or_false,
      Nat.max_zero, Nat.lt_irrefl, Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, Bool.false_eq_true,
      Bool.not_false] at h7 <;>
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h7
      obtain ⟨rfl, rfl⟩ := h7
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
      obtain ⟨rfl, rfl⟩ := h6
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨_, rfl, _, mapM_snoc _ hpm hxm, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simp [coreMembers]
      · simp
      · subst hS1
        simp [memberQs_snoc, hfl]
  obtain ⟨pms, hpm, hr1, hr2, hr5, hr7, hr8, hr9, hr10, rfl⟩ := this
  rw [hm] at hpm
  cases hpm
  obtain ⟨rm, rn, rc, rbp, rst, rrun, rbf, rpad, rmin, rfl0, rfa⟩ := r
  simp only at hr1 hr2 hr5 hr7 hr8 hr9 hr10
  subst hr1 hr2 hr5 hr7 hr8 hr9 hr10
  have hne : ms ≠ [] := by
    have := (define_nodup hdef).2
    simpa [coreMembers] using this
  simp only [List.isEmpty_reverse, List.isEmpty_map, List.isEmpty_iff, hne, 
    ↓reduceIte, List.append_nil, List.isEmpty_nil, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
  rw [hS0d, hS0t, hdef] at he
  simp only [set, StateT.set, MonadStateOf.set, StateT.bind, StateT.pure, pure,
    Except.pure] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨rfl, ?_⟩
  subst hS1
  simp [hfl]


/-- The declaration specifiers of a definition of a structure or union
type give the type the definition gives (§6.7.2.1, §6.7.2.3p6). -/
theorem elabSpecs_def {n : Nat} {u : Bool} {tag : String} {members : List Ast.StructDecl}
    {s s' s2 : Elab.St} {info : SpecInfo} {k : CompositeKind} {c : String}
    (hs : elabStruct n u (some tag) members s = .ok (.composite k c, s2))
    (h : elabSpecs (n + 1) [.su u (some tag) members] s = .ok (info, s')) :
    s' = s2 ∧ info = { ty := { ty := .composite k c } } := by
  rw [elabSpecs] at h
  simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  simp only [StateT.bind, hs, pure, StateT.pure, Except.pure] at h
  simp [StateT.pure, pure, Except.pure, bind, Except.bind, PrimCount.total] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-! ## Layouts -/

/-- The structure and union types `E'` have those of `E`, with the same
layout: `E'` defines more types after them (§6.7.2.1, §6.2.1p4). -/
def TExt (E E' : TypeEnv) : Prop :=
  ∀ k tag ci, E.find? k tag = some ci → E'.find? k tag = some ci

theorem TExt.refl (E : TypeEnv) : TExt E E := fun _ _ _ h => h

theorem TExt.trans {E1 E2 E3 : TypeEnv} (h1 : TExt E1 E2) (h2 : TExt E2 E3) : TExt E1 E3 :=
  fun k tag ci h => h2 k tag ci (h1 k tag ci h)

theorem TExt.nil (E : TypeEnv) : TExt [] E := fun _ _ _ h => by simp [TypeEnv.find?] at h

theorem sizeAlign_ext {dm : DataModel} {E E' : TypeEnv} (hx : TExt E E') :
    ∀ (t : CType) {r : Nat × Nat}, sizeAlign dm E t = some r → sizeAlign dm E' t = some r
  | .void, _, h | .int _, _, h | .pointer .., _, h | .function .., _, h => h
  | .float k, _, h => by cases k <;> exact h
  | .array t n, r, h => by
    rw [sizeAlign] at h ⊢
    split at h
    · cases h
    rename_i hn
    rcases ht : sizeAlign dm E t with _ | ⟨s, a⟩ <;> rw [ht] at h
    · cases h
    rw [sizeAlign_ext hx t ht]
    simp only [hn, ↓reduceIte]
    exact h
  | .composite k tag, r, h => by
    simp only [sizeAlign] at h ⊢
    obtain ⟨ci, hci, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hx k tag ci hci]
    rfl

theorem objTy_ext {E E' : TypeEnv} (hx : TExt E E') : ∀ t, objTy E t = true → objTy E' t = true
  | .int _, h => h
  | .pointer q t, h => by
    simp only [objTy, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, h.2.imp id (objTy_ext hx t)⟩
  | .array t n, h => by
    simp only [objTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, objTy_ext hx t h.2⟩
  | .composite k tag, h => by
    simp only [objTy, Option.isSome_iff_exists] at h ⊢
    obtain ⟨ci, hci⟩ := h
    exact ⟨ci, hx k tag ci hci⟩
  | .void, h | .float _, h | .function .., h => h

/-- What `TypeEnv.define` gives: the new type, first, whose tag no type
had (§6.7.2.3p1), with members (§6.7.2.1p8) of distinct names; the
types before keep their layout. -/
theorem define_cons {dm : DataModel} {env E : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm env d = some E) :
    ∃ ci, E = ci :: env ∧ ci.decl = d ∧ env.find? d.kind d.tag = none ∧
      ((d.kind = .struct ∧ ∃ endOff, structOffsets dm env d.members 0 d.align =
          some (ci.offsets, endOff, ci.align) ∧ ci.size = alignUp endOff ci.align) ∨
       (d.kind = .union ∧ ∃ sz al, unionSizeAlign dm env d.members = some (sz, al) ∧
          ci.size = alignUp sz ci.align)) := by
  unfold TypeEnv.define at h
  split at h
  · cases h
  rename_i h0
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  have hf : env.find? d.kind d.tag = none := by
    simpa using h0
  split at h
  · rename_i hk
    split at h
    · cases h
    rename_i offs e al hso
    cases h
    exact ⟨_, rfl, rfl, hf, .inl ⟨hk, e, hso, rfl⟩⟩
  · rename_i hk
    split at h
    · cases h
    rename_i sz al hu
    cases h
    exact ⟨_, rfl, rfl, hf, .inr ⟨hk, sz, al, hu, rfl⟩⟩

theorem define_ext {dm : DataModel} {env E : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm env d = some E) : TExt env E := by
  obtain ⟨ci, rfl, hd, hf, -⟩ := define_cons h
  intro k tag ci' h'
  simp only [TypeEnv.find?, List.find?_cons] at h' ⊢
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hd] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [TypeEnv.find?] at hf
    rw [hf] at h'
    cases h'
  · exact h'

/-- The size of the type `t` (§6.5.3.4p2), of the types `E`, or 0. -/
abbrev szE (dm : DataModel) (E : TypeEnv) (t : CType) : Nat := (sizeAlign dm E t).elim 0 (·.1)

/-- The offsets `structOffsets` gives the members of a structure, from
`cur`: each member lies after `cur`, before the next, and before the
end (§6.7.2.1p15). -/
theorem structOffsets_lay {dm : DataModel} {env : TypeEnv} :
    ∀ (ms : List Member) (cur al : Nat) (offs : List Nat) (e al' : Nat),
      structOffsets dm env ms cur al = some (offs, e, al') →
      offs.length = ms.length ∧ cur ≤ e ∧
      (∀ (i : Nat) (a : Member × Nat), (ms.zip offs)[i]? = some a →
        cur ≤ a.2 ∧ a.2 + szE dm env a.1.ty ≤ e) ∧
      ∀ (i j : Nat) (a b : Member × Nat), (ms.zip offs)[i]? = some a →
        (ms.zip offs)[j]? = some b → i < j → a.2 + szE dm env a.1.ty ≤ b.2
  | [], cur, al, offs, e, al', h => by
    simp only [structOffsets, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | m :: ms, cur, al, offs, e, al', h => by
    simp only [structOffsets] at h
    rcases hm : sizeAlign dm env m.ty with _ | ⟨sz, a⟩ <;> rw [hm] at h
    · cases h
    dsimp only at h
    rcases hr : structOffsets dm env ms (alignUp cur a + sz) (max al a) with _ | ⟨offs', e', al''⟩ <;>
      rw [hr] at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := structOffsets_lay ms _ _ offs' _ al'' hr
    have hc := le_alignUp cur a
    have hsz : szE dm env m.ty = sz := by simp [szE, hm]
    refine ⟨by simp [h1], by omega, fun i x hx => ?_, fun i j x y hx hy hij => ?_⟩
    · cases i with
      | zero =>
        simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        simp only [hsz]
        omega
      | succ i =>
        simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hx
        have := h3 i x hx
        omega
    · cases j with
      | zero => omega
      | succ j =>
        simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hy
        cases i with
        | zero =>
          simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          simp only [hsz]
          exact (h3 j y hy).1
        | succ i =>
          simp only [List.zip_cons_cons, List.getElem?_cons_succ] at hx
          exact h4 i j x y hx hy (by omega)

/-- A union is at least as large as its first member (§6.7.2.1p16). -/
theorem unionSizeAlign_le {dm : DataModel} {env : TypeEnv} {m : Member} {ms : List Member}
    {sz al s a : Nat} (h : unionSizeAlign dm env (m :: ms) = some (sz, al))
    (hm : sizeAlign dm env m.ty = some (s, a)) : s ≤ sz := by
  simp only [unionSizeAlign, hm] at h
  split at h
  · rename_i s' a' _ h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h1 h
    obtain ⟨rfl, rfl⟩ := h1
    omega
  · cases h

/-! ## The types at file scope -/

/-- The structure and union types of the core program of the
definitions `ds`, in order, after the types `E`, as start-up lays them
out (`startup`, §6.7.2.1). -/
def defineAll (dm : DataModel) : List CompositeDef → TypeEnv → Option TypeEnv
  | [], E => some E
  | d :: ds, E => (TypeEnv.define dm E d).bind (defineAll dm ds)

theorem defineAll_append {dm : DataModel} (d : CompositeDef) :
    ∀ (l : List CompositeDef) (E : TypeEnv),
      defineAll dm (l ++ [d]) E = (defineAll dm l E).bind fun E' => TypeEnv.define dm E' d
  | [], E => by simp [defineAll]
  | a :: l, E => by
    simp only [List.cons_append, defineAll]
    cases TypeEnv.define dm E a with
    | none => rfl
    | some E' => exact defineAll_append d l E'

/-- The tag information the elaborator binds a structure or union tag of
the kind `k` and the core tag `c` to (§6.7.2.3). -/
def tagInfoOf (kc : CompositeKind × String) : TagInfo :=
  { isEnum := false, kind := kc.1, core := kc.2 }

/-- The structure and union types of the identifiers `σ` at file scope
agree with the elaborator's state `s`, for the data model `dm`: they are
the elaborator's types (`tenv`) and the core program's (`defineAll` of
the composites), with the layout `StructLayout` says, of members of
complete types (§6.7.2.1p3) of positive sizes, none a name of the
implementation, none a flexible array member or `volatile`; the tags at
file scope are those of `σ`, each the tag of its type in the core
(§6.7.2.3p4); the `const` members are those of `σ` (§6.7.3); and a tag
`σ` does not declare names no type of the elaborator or the core. -/
structure FileTags (dm : DataModel) (σ : PEnv) (s : Elab.St) : Prop where
  tenv : s.tenv = σ.tags
  flex : s.flex = []
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  noRun : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, isRunMember m.name = false
  quals : ∀ k tag f, (s.memberQuals.lookup (k, tag, f)).getD (false, false) = (σ.cq k tag f, false)
  scope : ∃ f0, s.tags = [f0] ∧ ∀ y, f0.lookup y = (σ.stags y).map tagInfoOf
  undef : ∀ y, σ.stags y = none → (∀ k, σ.tags.find? k y = none) ∧
    (∀ k f, s.memberQuals.lookup (k, y, f) = none ∧ σ.cq k y f = false) ∧
    y ∉ s.coreTags ∧ s.tagNext.lookup y = none
  lay : ∀ tag ci, σ.tags.find? .struct tag = some ci → StructLayout dm σ.tags ci
  complete : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, (sizeAlign dm σ.tags m.ty).isSome = true
  comps : defineAll dm s.composites.toList [] = some σ.tags
  impl : ∀ d ∈ s.composites.toList, implTag d.tag = false

/-- At the start of a translation unit no structure or union type is
declared (§6.2.1p4). -/
theorem FileTags.init {dm : DataModel} {s : Elab.St} (ht : s.tenv = []) (hf : s.flex = [])
    (hq : s.memberQuals = []) (hs : s.tags = [[]]) (hc : s.coreTags = [])
    (hn : s.tagNext = []) (hco : s.composites = #[]) :
    FileTags dm { ids := fun _ => none } s := by
  refine ⟨ht, hf, fun _ h => (by cases h), fun _ h => (by cases h), fun k tag f => (by simp [hq]),
    ⟨[], hs, fun y => rfl⟩, fun y _ => ⟨fun k => rfl, fun k f => (by simp [hq]), (by simp [hc]),
      (by simp [hn])⟩, fun tag ci h => (by cases h), fun _ h => (by cases h),
    (by simp [hco, defineAll]), (by simp [hco])⟩

/-- The tags in scope at file scope name their types in the elaborator. -/
theorem FileTags.tagsOk {dm : DataModel} {σ : PEnv} {s : Elab.St} (h : FileTags dm σ s) :
    TagsOk σ.stags s := fun tg k c h' => by
  obtain ⟨f0, hf, hl⟩ := h.scope
  rw [hf]
  simp [hl, h', tagInfoOf]

/-- A state that keeps the types, the tags and what the elaborator has
of the program's types keeps `FileTags`; so do identifiers in scope of
the same types. -/
theorem FileTags.keep {dm : DataModel} {σ σ' : PEnv} {s s' : Elab.St} (h : FileTags dm σ s)
    (htg : σ'.tags = σ.tags) (hst : σ'.stags = σ.stags) (hcq : σ'.cq = σ.cq)
    (ht : s'.tenv = s.tenv) (hf : s'.flex = s.flex) (hq : s'.memberQuals = s.memberQuals)
    (hs : s'.tags = s.tags) (hc : s'.coreTags = s.coreTags) (hn : s'.tagNext = s.tagNext)
    (hco : s'.composites = s.composites) : FileTags dm σ' s' := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨f0, h6, h6'⟩, h7, h8, h9, h10, h11⟩ := h
  refine ⟨by rw [ht, htg, h1], by rw [hf, h2], by rw [htg]; exact h3, by rw [htg]; exact h4,
    by rw [hq, hcq]; exact h5, ⟨f0, by rw [hs, h6], by rw [hst]; exact h6'⟩, fun y hy => ?_,
    by rw [htg]; exact h8, by rw [htg]; exact h9, by rw [hco, htg]; exact h10,
    by rw [hco]; exact h11⟩
  rw [hst] at hy
  obtain ⟨e1, e2, e3, e4⟩ := h7 y hy
  exact ⟨by rw [htg]; exact e1, by rw [hq, hcq]; exact e2, by rw [hc]; exact e3, by rw [hn]; exact e4⟩

theorem lookup_const {α β : Type} [BEq α] [LawfulBEq α] (v : β) :
    ∀ (l : List (α × β)), (∀ p ∈ l, p.2 = v) → ∀ a,
      l.lookup a = if a ∈ l.map (·.1) then some v else none
  | [], _, a => by simp
  | (k, b) :: l, h, a => by
    have hb : b = v := h (k, b) List.mem_cons_self
    subst hb
    by_cases e : a = k
    · subst e
      simp
    · have : (a == k) = false := by simpa using e
      simp only [List.lookup_cons, this, List.map_cons, List.mem_cons, e, false_or]
      exact lookup_const b l (fun q hq => h q (List.mem_cons_of_mem _ hq)) a

theorem lookup_getD_true {f : String} :
    ∀ (ms : List (String × CType × Bool)), (ms.map (·.1)).Nodup →
      (((ms.lookup f).map (·.2)).getD false = true ↔ ∃ m ∈ ms, m.1 = f ∧ m.2.2 = true)
  | [], _ => by simp
  | (a1, a2) :: l, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    by_cases e : f = a1
    · subst e
      simp only [List.lookup_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
        List.mem_cons]
      constructor
      · intro h; exact ⟨_, .inl rfl, rfl, h⟩
      · rintro ⟨m, hm | hm, h1, h2⟩
        · subst hm; exact h2
        · exact absurd ⟨m, hm, h1⟩ hnd.1
    · have : (f == a1) = false := by simpa using e
      simp only [List.lookup_cons, this, List.mem_cons]
      rw [lookup_getD_true l hnd.2]
      constructor
      · rintro ⟨m, hm, h⟩; exact ⟨m, .inr hm, h⟩
      · rintro ⟨m, hm | hm, h1, h2⟩
        · subst hm; exact absurd h1.symm e
        · exact ⟨m, hm, h1, h2⟩

theorem memberQs_lookup (k : CompositeKind) (tag : String) (ms : List (String × CType × Bool))
    (hnd : (ms.map (·.1)).Nodup) (k' : CompositeKind) (tg f : String) :
    (memberQs k tag ms).lookup (k', tg, f) =
      if k' = k ∧ tg = tag ∧ ((ms.lookup f).map (·.2)).getD false = true then some (true, false)
      else none := by
  rw [lookup_const (true, false) _ (fun p hp => by
    simp only [memberQs, List.mem_reverse, List.mem_filterMap] at hp
    obtain ⟨m, -, hm⟩ := hp
    split at hm
    · cases hm; rfl
    · cases hm)]
  suffices key : (k', tg, f) ∈ (memberQs k tag ms).map (·.1) ↔
      k' = k ∧ tg = tag ∧ ((ms.lookup f).map (·.2)).getD false = true by
    split <;> rename_i h1 <;> split <;> rename_i h2
    · rfl
    · exact absurd (key.1 h1) h2
    · exact absurd (key.2 h2) h1
    · rfl
  rw [lookup_getD_true ms hnd]
  simp only [memberQs, List.map_reverse, List.mem_reverse, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨kk, vv⟩, ⟨m, hm, hm'⟩, he⟩
    split at hm'
    · rename_i hc
      cases hm'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, m, hm, rfl, hc⟩
    · cases hm'
  · rintro ⟨rfl, rfl, m, hm, rfl, hc⟩
    exact ⟨((k', tg, m.1), true, false), ⟨m, hm, by simp [hc]⟩, rfl⟩

theorem lookup_filter_ne {β : Type} (x y : String) (h : y ≠ x) :
    ∀ (l : List (String × β)), (l.filter (·.1 != x)).lookup y = l.lookup y
  | [] => rfl
  | (k, b) :: l => by
    by_cases e : k = x
    · subst e
      have : (y == k) = false := by simpa using h
      simp [List.lookup_cons, this, lookup_filter_ne _ y h l]
    · have : (k != x) = true := by simp [e]
      simp only [List.filter_cons, this, ↓reduceIte, List.lookup_cons, lookup_filter_ne x y h l]

/-- A layout keeps when more types are defined, if its members have
complete types (§6.7.2.1p3). -/
theorem StructLayout.ext {dm : DataModel} {E E' : TypeEnv} {ci : CompositeInfo}
    (h : StructLayout dm E ci) (hc : ∀ m ∈ ci.decl.members, (sizeAlign dm E m.ty).isSome = true)
    (hx : TExt E E') : StructLayout dm E' ci := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i j a b ha hb hij => ?_⟩
  have := h3 i j a b ha hb hij
  have hm : a.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hc a.1 hm)
  rw [sizeAlign_ext hx _ hr]
  rwa [hr] at this

theorem lookup_append' {α β : Type} [BEq α] (a : α) :
    ∀ (l1 l2 : List (α × β)), (l1 ++ l2).lookup a = (l1.lookup a).or (l2.lookup a)
  | [], l2 => by simp
  | (k, b) :: l1, l2 => by
    simp only [List.cons_append, List.lookup_cons]
    cases a == k
    · exact lookup_append' a l1 l2
    · rfl

/-- **A definition of a structure or union type at file scope** (§6.7.2.1,
§6.7.2.3p6): the elaborator gives the type the surface semantics has,
of the same tag, and keeps `FileTags` for the identifiers after the
definition; it changes nothing of the state but the tags and the types. -/
theorem FileTags.define {dm : DataModel} (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {n : Nat}
    {u : Bool} {tag : String} {members : List Ast.StructDecl} {ms : List (String × CType × Bool)}
    {t : CType} (h : FileTags dm σ s) (hdm : s.dm = dm)
    (hm : members.mapM (lmember σ.stags) = some ms)
    (hd : σ.defTag dm (if u then .union else .struct) tag ms = some σ1)
    (he : elabStruct (n + 1) u (some tag) members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) tag ∧ FileTags dm σ1 s' ∧
    ∃ ct tsrc tn tg mq te co, s' = { s with
      coreTags := ct
      tagSrc := tsrc
      tagNext := tn
      tags := tg
      memberQuals := mq
      tenv := te
      composites := co } := by
  obtain ⟨hst, himpl, hms, E, hE, rfl⟩ := defTag_some hd
  obtain ⟨f0, hf0, hl0⟩ := h.scope
  generalize hk : (if u then CompositeKind.union else .struct) = k at hE he ⊢
  have hdef : TypeEnv.define s.dm s.tenv { kind := k, tag := tag, members := coreMembers ms } =
      some E := by rw [hdm, h.tenv]; exact hE
  have hok : ∀ m ∈ ms, objTy s.tenv m.2.1 = true := fun m hm' => by rw [h.tenv]; exact (hms m hm').1
  have hpos : ∀ ci ∈ s.tenv, 0 < ci.size := by rw [h.tenv]; exact h.pos
  have hhere : s.tags.head?.bind (·.lookup tag) = none := by simp [hf0, hl0, hst]
  obtain ⟨hct, hnx⟩ := (h.undef tag hst).2.2
  have hT : ∀ (s1 : Elab.St), s1.tags = ((tag, ({ isEnum := false, kind := k, core := tag } : TagInfo)) :: f0) :: [] → TagsOk σ.stags s1 := by
    intro s1 h1 tg k' c h'
    rw [h1]
    by_cases e : tg = tag
    · subst e; rw [hst] at h'; cases h'
    · have : (tg == tag) = false := by simpa using e
      simp [List.lookup_cons, this, hl0, h', tagInfoOf]
  subst hk
  obtain ⟨rfl, rfl⟩ := elabStruct_ok n u tag members s s' t σ.stags ms hm hok hdef hpos
    (by rw [hdm]; exact hs) h.flex f0 [] hf0 hT hhere hct hnx he
  refine ⟨rfl, ?_, _, _, _, _, _, _, _, rfl⟩
  have hx : TExt σ.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  have hnd : (ms.map (·.1)).Nodup := by simpa [Function.comp_def] using hnd0
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = ms.map fun m => { name := m.1, ty := m.2.1 } := by rw [hci]
  simp only at hlay
  -- the members have complete types, of positive sizes
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σ.tags m.ty = some (szOf dm σ.tags m.ty, a) ∧
      0 < szOf dm σ.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    obtain ⟨m', hm2, rfl⟩ := List.mem_map.1 hm'
    exact objTy_size hs σ.tags h.pos _ (hms m' hm2).1
  have hszE : ∀ m ∈ ci.decl.members, szE dm (ci :: σ.tags) m.ty = szE dm σ.tags m.ty := by
    intro m hm'
    obtain ⟨a, ha, -⟩ := hsz m hm'
    simp [szE, ha, sizeAlign_ext hx _ ha]
  have hpos' : 0 < ci.size := by
    obtain ⟨m0, ms0, hm0⟩ : ∃ m0 ms0, ci.decl.members = m0 :: ms0 := by
      rw [hcm]
      cases ms with
      | nil => exact absurd rfl hne
      | cons m ms => exact ⟨_, _, rfl⟩
    obtain ⟨a0, ha0, hp0⟩ := hsz m0 (by rw [hm0]; exact List.mem_cons_self)
    rw [← hcm, hm0] at hlay
    rcases hlay with ⟨-, e, hso, hsize⟩ | ⟨-, sz, al, hu, hsize⟩
    · obtain ⟨h1, -, h3, -⟩ := structOffsets_lay _ _ _ _ _ _ hso
      obtain ⟨o0, ho0⟩ : ∃ o0, ((m0 :: ms0).zip ci.offsets)[0]? = some (m0, o0) := by
        cases hoff : ci.offsets with
        | nil => rw [hoff] at h1; simp at h1
        | cons o0 os => exact ⟨o0, by simp⟩
      have := (h3 0 _ ho0).2
      simp only [szE, ha0, Option.elim_some] at this
      rw [hsize]
      exact Nat.lt_of_lt_of_le (by omega) (le_alignUp e ci.align)
    · have := unionSizeAlign_le hu ha0
      rw [hsize]
      exact Nat.lt_of_lt_of_le (by omega) (le_alignUp sz ci.align)
  have hkind : ci.decl.kind = (if u then .union else .struct) := by rw [hci]
  have htag : ci.decl.tag = tag := by rw [hci]
  refine ⟨rfl, h.flex, fun c hc => ?_, fun c hc m hm' => ?_, fun k' tg f => ?_,
    ⟨(tag, tagInfoOf ((if u then .union else .struct), tag)) :: f0, rfl, fun y => ?_⟩,
    fun y hy => ?_, fun tg c hc => ?_, fun c hc m hm' => ?_, ?_, fun d hd' => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · rw [hcm] at hm'
      obtain ⟨m', hm2, rfl⟩ := List.mem_map.1 hm'
      exact (hms m' hm2).2
    · exact h.noRun c hc m hm'
  · simp only
    rw [lookup_append', memberQs_lookup _ _ _ hnd]
    by_cases hkt : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := hkt
      simp only [true_and, and_self, ↓reduceIte]
      split
      · rename_i hc; simp [hc]
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        simp [hc, ((h.undef tg hst).2.1 _ f).1]
    · have : ¬(k' = (if u then .union else .struct) ∧ tg = tag ∧
          ((ms.lookup f).map (·.2)).getD false = true) := fun h' => hkt ⟨h'.1, h'.2.1⟩
      simp only [this, hkt, ↓reduceIte, Option.none_or]
      exact h.quals k' tg f
  · simp only [List.lookup_cons]
    by_cases e : y = tag
    · subst e; simp
    · have : (y == tag) = false := by simpa using e
      simp [this, e, hl0]
  · simp only at hy
    have hyt : y ≠ tag := fun e => by subst e; simp at hy
    simp only [hyt, ↓reduceIte] at hy
    obtain ⟨e1, e2, e3, e4⟩ := h.undef y hy
    refine ⟨fun k' => ?_, fun k' f => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [TypeEnv.find?, List.find?_cons, htag]
      simp only [show (tag == y) = false by simpa using Ne.symm hyt, Bool.and_false]
      exact e1 k'
    · simp only
      rw [lookup_append', memberQs_lookup _ _ _ hnd]
      simp [hyt, (e2 k' f).1]
    · simp [hyt, (e2 k' f).2]
    · simp only [List.mem_cons, not_or]; exact ⟨hyt, e3⟩
    · simp only [List.lookup_cons]
      have : (y == tag) = false := by simpa using hyt
      simp only [this, lookup_filter_ne tag y hyt]
      exact e4
  · simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · rename_i hm'
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hm'
      rcases hlay with ⟨-, e, hso, -⟩ | ⟨hu, -⟩
      · rw [← hcm] at hso
        obtain ⟨h1, -, -, h4⟩ := structOffsets_lay _ _ _ _ _ _ hso
        refine ⟨h1, by rw [hcm]; simpa [Function.comp_def] using hnd, fun i j a b ha hb hij => ?_⟩
        have hma : a.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
        have := h4 i j a b ha hb hij
        rw [← hszE a.1 hma] at this
        exact this
      · rw [hm'.1] at hkind
        rw [← hkind] at hu
        cases hu
    · exact (h.lay tg c hc).ext (fun m hm => h.complete c (List.mem_of_find?_eq_some hc) m hm) hx
  · rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨a, ha, -⟩ := hsz m hm'
      simp [sizeAlign_ext hx _ ha]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h.complete c hc m hm')
      simp [sizeAlign_ext hx _ hr]
  · simp only [Array.toList_push, defineAll_append, h.comps, Option.bind_some]
    exact hE
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact h.impl d hd'
    · exact himpl
end safecc.Front.Sem
