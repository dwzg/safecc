-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabDim
import safecc.Front.Sem.Fun

/-!
# The elaborator on definitions of structure and union types: the members

A definition of a structure or union type of the fragment (§6.7.2.1,
§6.7.2.3p6) gives the elaborator the type the surface semantics has,
with the layout `TypeEnv.define` gives, and records which members are
`const` (§6.7.3) (`elabStruct_core`). The layouts of the types `define`
gives are those `StructLayout` says (`define_cons`, `structOffsets_lay`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- Unfold the monad of the elaborator in `h`. -/
macro "esimp " h:ident : tactic => `(tactic| simp [err, throw, throwThe, MonadExceptOf.throw,
  StateT.lift, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
  modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind, Except.bind,
  pure, StateT.pure, Except.pure] at $h:ident)

/-- The tags in scope name the same types in the elaborator. -/
def TagsOk (st : String → Option (CompositeKind × String)) (s : Elab.St) : Prop :=
  ∀ tg k c, st tg = some (k, c) →
    s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c }

/-- The declaration specifiers of the fragment give the type `lbase`
gives, and nothing else (§6.7.2p2, §6.7.2.3p7, §6.7.3). -/
theorem elabSpecs_lbase {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Bool} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : lbase st td specs = some (t0, c0)) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0 } } := by
  rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩ |
    ⟨y, c, c', -, -, hy, hty, rfl⟩
  · exact elabSpecs_prim hp hk h
  · exact elabSpecs_su hsu (ht _ _ _ htg) rfl hk h
  · exact elabSpecs_td hy (htd _ _ _ hty).1 (htd _ _ _ hty).2.1 h

theorem stbind_ok {α β : Type} {x : E α} {f : α → E β} {s : Elab.St} {r : β × Elab.St}
    (h : StateT.bind x f s = .ok r) : ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok r := by
  simp only [StateT.bind, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    exact ⟨v.1, v.2, hv, h⟩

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

theorem lmember_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {d : Ast.StructDecl}
    {x : String} {t : CType} {c : Bool} (h : lmember st td d = some (x, t, c)) :
    ∃ specs ptrs dd t0 c0, d = .field specs [.mk (.mk ptrs dd) none] ∧
      lbase st td specs = some (t0, c0) ∧ ptrs.all (·.all (· == "const")) = true ∧
      ldirect litSize (ptrDecl (t0, c0) ptrs).1 dd = some (x, t) ∧
      (ptrDecl (t0, c0) ptrs).2 = c := by
  unfold lmember at h
  split at h
  · rename_i specs ptrs dd
    rcases hp : lbase st td specs with _ | ⟨t0, c0⟩ <;> simp only [hp] at h
    · cases h
    split at h
    · rename_i hq
      obtain ⟨⟨x', t'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨specs, ptrs, dd, t0, c0, rfl, hp, hq, hd, rfl⟩
    · cases h
  · cases h

theorem lfield_plain {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {d : Ast.StructDecl}
    {x : String} {t : CType} {c : Bool} (h : lfield st td d = some (.plain x t c)) :
    ∃ specs ptrs dd t0 c0, d = .field specs [.mk (.mk ptrs dd) none] ∧
      lbase st td specs = some (t0, c0) ∧ ptrs.all (·.all (· == "const")) = true ∧
      ldirect litSize (ptrDecl (t0, c0) ptrs).1 dd = some (x, t) ∧
      (ptrDecl (t0, c0) ptrs).2 = c := by
  unfold lfield at h
  split at h
  · rename_i specs ptrs dd
    rcases hp : lbase st td specs with _ | ⟨t0, c0⟩ <;> simp only [hp] at h
    · cases h
    split at h
    · rename_i hq
      obtain ⟨⟨x', t'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
      simp only [LMem.plain.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨specs, ptrs, dd, t0, c0, rfl, hp, hq, hd, rfl⟩
    · cases h
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · cases h

theorem lfield_bits {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {d : Ast.StructDecl}
    {x : Option String} {k : IntKind} {w : Nat} (h : lfield st td d = some (.bits x k w)) :
    ∃ specs dd we wi, d = .field specs [.mk (.mk [] dd) (some we)] ∧
      lbase st td specs = some (.int k, false) ∧ litSize we = some wi ∧ 0 ≤ wi ∧ w = wi.toNat ∧
      ((∃ y, dd = .ident y ∧ x = some y) ∨ (dd = .none ∧ x = none)) := by
  unfold lfield at h
  split at h
  · rename_i specs ptrs dd
    rcases hp : lbase st td specs with _ | ⟨t0, c0⟩ <;> simp only [hp] at h
    · cases h
    split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
    · cases h
  · rename_i specs dd we
    split at h
    · rename_i k' wi hb hw
      split at h
      · rename_i h0
        split at h
        · rename_i y
          simp only [Option.some.injEq, LMem.bits.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨specs, _, we, wi, rfl, hb, hw, h0, rfl, .inl ⟨y, rfl, rfl⟩⟩
        · simp only [Option.some.injEq, LMem.bits.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨specs, _, we, wi, rfl, hb, hw, h0, rfl, .inr ⟨rfl, rfl⟩⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- A layout from the members `l1 ++ l2` is that from `l1`, then from
`l2`. -/
theorem lpack_append (dm : DataModel) (E : TypeEnv) (u : Bool) :
    ∀ (l1 l2 : List LMem) (p : LPack),
      lpack dm E u p (l1 ++ l2) = (lpack dm E u p l1).bind fun q => lpack dm E u q l2
  | [], l2, p => by simp [lpack]
  | .plain x t c :: l1, l2, p => by
    simp only [List.cons_append, lpack]
    split <;> simp [lpack_append dm E u l1 l2]
  | .bits x k w :: l1, l2, p => by
    simp only [List.cons_append, lpack]
    split
    · rfl
    · split <;> simp [lpack_append dm E u l1 l2]

theorem lpack_snoc {dm : DataModel} {E : TypeEnv} {u : Bool} {pre rest : List LMem} {m : LMem}
    {q r : LPack} (h0 : lpack dm E u {} pre = some q)
    (h : lpack dm E u {} (pre ++ m :: rest) = some r) :
    ∃ q', lpack dm E u q [m] = some q' ∧ lpack dm E u {} (pre ++ [m]) = some q' := by
  rw [lpack_append, h0, Option.bind_some, show m :: rest = [m] ++ rest from rfl,
    lpack_append] at h
  rcases h1 : lpack dm E u q [m] with _ | q'
  · rw [h1] at h; cases h
  · exact ⟨q', rfl, by rw [lpack_append, h0, Option.bind_some, h1]⟩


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
/-- A structure or union specifier with a member list of the fragment
(`lmember`, with the tags `st` in scope in it) whose core tag is `c`
(`structCore`): the elaborator defines the type of the layout
`TypeEnv.define` gives, with the `const` members of the fragment. -/
theorem elabStruct_core (n : Nat) (u : Bool) (tag : Option String) (members : List Ast.StructDecl)
  (s s' : Elab.St) (t : CType)
  (st : String → Option (CompositeKind × String)) (ms : List (String × CType × Bool))
  (hm : members.mapM (lmember st fun _ => none) = some ms)
  (hok : ∀ m ∈ ms, objTy s.tenv m.2.1 = true) {E : TypeEnv} {c : String} {S0 : Elab.St}
  (hdef : TypeEnv.define s.dm s.tenv { kind := if u then .union else .struct, tag := c, members := coreMembers ms } = some E)
  (hpos : ∀ ci ∈ s.tenv, 0 < ci.size) (hs : PSane s.dm)
  (hfl : s.flex = [])
  (hc : structCore (if u then .union else .struct) tag s = .ok (c, S0))
  (hS0d : S0.dm = s.dm) (hS0t : S0.tenv = s.tenv) (hS0f : S0.flex = s.flex)
  (hT : TagsOk st S0)
  (he : elabStruct (n+1) u tag members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) c ∧
    s' = { S0 with
      memberQuals := memberQs (if u then .union else .struct) c ms ++ S0.memberQuals
      tenv := E
      composites := S0.composites.push { kind := if u then .union else .struct, tag := c, members := coreMembers ms } } := by
  have hnd : (ms.map (·.1)).Nodup := by
    have := (define_nodup hdef).1
    simpa [coreMembers, Function.comp_def] using this
  rw [elabStruct] at he
  simp only [bind] at he
  obtain ⟨c2, s1, h1, he⟩ := stbind_ok he
  rw [hc] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨r, sL, hL, he⟩ := stbind_ok he
  replace hS0f : S0.flex = [] := hS0f.trans hfl
  have := forIn_pre members (fun pre (b : List Member × List String × Nat × Nat × Option Nat × Nat × List BitField × List Member × Nat × Option (String × CType × Bool × Bool) × Nat) sx =>
      ∃ pms, pre.mapM (lmember st fun _ => none) = some pms ∧ b.1 = coreMembers pms ∧ b.2.1 = (pms.map (·.1)).reverse ∧
        b.2.2.2.2.1 = none ∧ b.2.2.2.2.2.2.1 = [] ∧ b.2.2.2.2.2.2.2.1 = [] ∧ b.2.2.2.2.2.2.2.2.1 = 1 ∧
        b.2.2.2.2.2.2.2.2.2.1 = none ∧
        sx = { S0 with memberQuals := memberQs (if u then .union else .struct) c pms ++ S0.memberQuals })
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
    have hTx : TagsOk st { S0 with memberQuals := memberQs (if u then .union else .struct) c pms ++ S0.memberQuals } :=
      hT
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨info, s5, h5, hf⟩ := stbind_ok hf
    obtain ⟨rfl, rfl⟩ := elabSpecs_lbase hb hTx (TdOk.none _) h5
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
    simp only [List.forIn_cons, List.forIn_nil] at h6
    obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
    obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
    obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect (sizeOk_lit _) hq
      (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h8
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
      · simp [memberQs_snoc, hS0d, hS0t, hS0f]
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
  have hdef' : TypeEnv.define S0.dm S0.tenv
      { kind := if u then .union else .struct, tag := c, members := coreMembers ms } = some E := by
    rw [hS0d, hS0t]; exact hdef
  rw [hdef'] at he
  simp only [set, StateT.set, MonadStateOf.set, StateT.bind, StateT.pure, pure,
    Except.pure] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, rfl⟩


theorem plainsOf_snoc_plain (pms : List LMem) (y : String) (ty : CType) (cq : Bool) :
    plainsOf (pms ++ [.plain y ty cq]) = plainsOf pms ++ [(y, ty, cq)] := by
  simp [plainsOf]

theorem plainsOf_snoc_bits (pms : List LMem) (y : Option String) (k : IntKind) (w : Nat) :
    plainsOf (pms ++ [.bits y k w]) = plainsOf pms := by
  simp [plainsOf]

theorem names_rev_contains {pms : List LMem} {m : LMem} {rest : List LMem} {y : String}
    (hnd : ((pms ++ m :: rest).filterMap LMem.name?).Nodup) (hy : m.name? = some y) :
    ((pms.filterMap LMem.name?).reverse.contains y) = false := by
  simp only [List.filterMap_append, List.filterMap_cons, hy] at hnd
  have := (List.nodup_append.1 hnd).2.2
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not]
  intro h
  exact this _ h _ List.mem_cons_self rfl


set_option maxHeartbeats 4000000 in
/-- A structure or union specifier with a member list of the fragment at
file scope (`lfield`, with the tags `st` in scope in it, bit-fields
too) whose core tag is `c` (`structCore`): the elaborator defines the
type of the layout `lpack` gives (the psABI's, §6.7.2.1p11), with its
bit-fields and the `const` members. -/
theorem elabStruct_coreF (n : Nat) (u : Bool) (tag : Option String) (members : List Ast.StructDecl)
  (s s' : Elab.St) (t : CType)
  (st : String → Option (CompositeKind × String)) (ms : List LMem)
  (hm : members.mapM (lfield st fun _ => none) = some ms)
  (hok : ∀ m ∈ ms, lmemOk s.dm s.tenv m = true)
  (hnd : (ms.filterMap LMem.name?).Nodup)
  {p : LPack} (hp : lpack s.dm s.tenv u {} ms = some p) {E : TypeEnv} {c2 : String} {S0 : Elab.St}
  (hdef : TypeEnv.define s.dm s.tenv
    { kind := (if u then .union else .struct), tag := c2, members := p.final, align := p.align } = some E)
  (hpos : ∀ ci ∈ s.tenv, 0 < ci.size) (hs : PSane s.dm)
  (hfl : s.flex = [])
  (hcore : structCore (if u then .union else .struct) tag s = .ok (c2, S0))
  (hS0d : S0.dm = s.dm) (hS0t : S0.tenv = s.tenv) (hS0f : S0.flex = s.flex)
  (hT : TagsOk st S0)
  (he : elabStruct (n+1) u tag members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) c2 ∧
    s' = { S0 with
      memberQuals := memberQs (if u then .union else .struct) c2 (plainsOf ms) ++ S0.memberQuals
      tenv := E
      composites := S0.composites.push
        { kind := (if u then .union else .struct), tag := c2, members := p.final, align := p.align }
      bitFields := if p.bfs.isEmpty then S0.bitFields
        else (((if u then .union else .struct : CompositeKind), c2), p.bfs) :: S0.bitFields } := by
  rw [elabStruct] at he
  simp only [bind] at he
  obtain ⟨c, s1, h1, he⟩ := stbind_ok he
  rw [hcore] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨r, sL, hL, he⟩ := stbind_ok he
  replace hS0f : S0.flex = [] := hS0f.trans hfl
  have := forIn_pre members (fun pre (b : List Member × List String × Nat × Nat × Option Nat × Nat × List BitField × List Member × Nat × Option (String × CType × Bool × Bool) × Nat) sx =>
      ∃ pms q, pre.mapM (lfield st fun _ => none) = some pms ∧ lpack s.dm s.tenv u {} pms = some q ∧
        b = (q.ms, (pms.filterMap LMem.name?).reverse, q.cur, q.bitpos, q.start, q.runs, q.bfs, [],
          q.align, none, 1) ∧
        sx = { S0 with memberQuals := memberQs (if u then .union else .struct) c2 (plainsOf pms) ++ S0.memberQuals })
      _ ?step members [] _ _ _ _ rfl ?init hL
  case init => exact ⟨[], {}, rfl, rfl, rfl, rfl⟩
  case step =>
    intro pre x rest b sx r s'' hpre hI hf
    obtain ⟨pms, q, hpm, hq, rfl, rfl⟩ := hI
    obtain ⟨pms', m, rms, hpm', hxm, hrm, hms⟩ := mapM_split _ pre x rest ms (by rw [hpre]; exact hm)
    rw [hpm] at hpm'
    cases hpm'
    obtain ⟨q', hq1, hq'⟩ := lpack_snoc hq (by rw [← hms]; exact hp)
    have hmok : lmemOk s.dm s.tenv m = true := hok m (by rw [hms]; simp)
    have hTx : TagsOk st { S0 with memberQuals := memberQs (if u then .union else .struct) c2 (plainsOf pms) ++ S0.memberQuals } :=
      hT
    dsimp only at hf
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
    cases m with
    | plain y ty cq =>
      obtain ⟨specs, ptrs, dd, t0, c0, rfl, hb, hqc, hdd, hc⟩ := lfield_plain hxm
      obtain ⟨info, s5, h5, hf⟩ := stbind_ok hf
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbase hb hTx (TdOk.none _) h5
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
      simp only [List.forIn_cons, List.forIn_nil] at h6
      obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
      obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
      obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect (sizeOk_lit _) hqc
        (by rw [ptrQ_fold _ _ _ hqc]; exact hdd) h8
      rw [ptrQ_fold _ _ _ hqc] at h7
      simp only at h7
      have hny := names_rev_contains (by rw [← hms]; exact hnd) (y := y) rfl
      simp only [hny, Bool.false_eq_true, ↓reduceIte] at h7
      have hot : objTy s.tenv ty = true := by
        simp only [lmemOk, Bool.and_eq_true] at hmok; exact hmok.1.1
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
      simp only [lpack, hsa] at hq1
      cases hq1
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
        refine ⟨_, rfl, _, _, mapM_snoc _ hpm hxm, hq', ?_, ?_⟩
        · rcases hst : q.start with _ | st
          · simp [LPack.close, hst, List.filterMap_append, LMem.name?]
          · by_cases hl : (q.bitpos + 7) / 8 - st = 0 <;>
              simp [LPack.close, hst, hl, List.filterMap_append, LMem.name?]
        · simp [memberQs_snoc, plainsOf_snoc_plain, hS0d, hS0t, hS0f]
    | bits y k w =>
      obtain ⟨specs, dd, we, wi, rfl, hb, hw, h0, rfl, hdd⟩ := lfield_bits hxm
      cases u
      case true => simp [lpack] at hq1
      simp only [lmemOk, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hmok
      obtain ⟨⟨hk, hwle⟩, hy⟩ := hmok
      obtain ⟨info, s5, h5, hf⟩ := stbind_ok hf
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbase hb hTx (TdOk.none _) h5
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
      simp only [List.forIn_cons, List.forIn_nil] at h6
      obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at h7
      obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
      have hdi : s8 = { S0 with memberQuals := memberQs .struct c2 (plainsOf pms) ++ S0.memberQuals } ∧
          di = { name := y, ty := { ty := .int k, const := false } } := by
        rcases hdd with ⟨y', rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := elabDeclarator_ldirect (sz := litSize) (sizeOk_lit _) (ptrs := []) rfl rfl h8
          simpa using this
        · have := elabDeclarator_none (ptrs := []) rfl h8
          simpa using this
      obtain ⟨rfl, rfl⟩ := hdi
      simp only at h7
      obtain ⟨⟨kw, wv⟩, s9, h9, h7⟩ := stbind_ok h7
      obtain ⟨rfl, hwv⟩ := elabICE_litSize hw h9
      simp only at hwv
      subst hwv
      simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
        Except.pure, hS0d] at h7
      have hbits : ((if (k == IntKind.bool) = true then 1 else s.dm.width k : Nat)) =
          (if k = .bool then 1 else s.dm.width k) := by
        by_cases e : k = .bool <;> simp [e]
      have hc1 : (decide (wv < 0) ||
          decide (wv > (((if (k == IntKind.bool) = true then 1 else s.dm.width k : Nat)) : Int))) = false := by
        rw [hbits]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt, gt_iff_lt]
        exact ⟨h0, by omega⟩
      have hc2 : (wv.toNat == 0 && y.isSome) = false := by
        rcases y with _ | x
        · simp
        · have := (hy x rfl).1; simp; omega
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at h7
      simp only [lpack, Bool.false_eq_true, ↓reduceIte] at hq1
      have hnm : ∀ x, y = some x → ((pms.filterMap LMem.name?).reverse.contains x) = false :=
        fun x hx => names_rev_contains (by rw [← hms]; exact hnd) (m := .bits y k _)
          (by simp [LMem.name?, hx])
      by_cases hcr : (if q.start.isNone then 8 * q.cur else q.bitpos) / (8 * s.dm.sizeOf k) =
          ((if q.start.isNone then 8 * q.cur else q.bitpos) + wv.toNat - 1) / (8 * s.dm.sizeOf k) <;>
      by_cases hw0 : wv.toNat = 0 <;>
      rcases hst : q.start with _ | st <;>
      rcases y with _ | x <;>
      simp only [hst, Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true] at hcr <;>
      simp only [hst, hw0, hcr, Option.isNone_none, Option.isNone_some, Option.getD_none, Option.getD_some,
        beq_self_eq_true, beq_iff_eq, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false, bne_iff_ne, ne_eq,
        not_false_eq_true, not_true_eq_false, hnm] at h7 hq1 <;>
      first
      | (have := (hy _ rfl).1; omega)
      | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
            Option.some.injEq] at h7 hq1
         obtain ⟨rfl, rfl⟩ := h7
         subst hq1
         simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
         obtain ⟨rfl, rfl⟩ := h6
         obtain ⟨rfl, rfl⟩ := hf
         refine ⟨_, rfl, _, _, mapM_snoc _ hpm hxm, hq', ?_, ?_⟩
         · simp [List.filterMap_append, LMem.name?]
         · simp [plainsOf_snoc_bits, hS0d, hS0t, hS0f])
  obtain ⟨pms, q, hpm, hq, rfl, rfl⟩ := this
  rw [hm] at hpm
  cases hpm
  rw [hp] at hq
  cases hq
  dsimp only at he
  have hne : (List.filterMap LMem.name? ms).reverse.isEmpty = false := by
    cases h : (List.filterMap LMem.name? ms).reverse.isEmpty
    · rfl
    · exfalso
      rcases hst : p.start with _ | st <;> simp only [hst, h, ↓reduceIte] at he
      · exact absurd he err_bind_ok
      · split at he <;> exact absurd he err_bind_ok
  rcases hst : p.start with _ | st
  · simp only [hst, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    have hf : p.final = p.ms := by simp [LPack.final, hst]
    · rw [← hf, hS0d, hS0t, hdef] at he
      simp only [set, StateT.set, MonadStateOf.set, StateT.bind, StateT.pure, pure, Except.pure] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, by rw [← hS0d]⟩
  · by_cases hl : (p.bitpos + 7) / 8 - st > 0
    · simp only [hst, hl, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
        getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
      have hf : p.final = p.ms ++
          [({ name := s!".bf{p.runs}", ty := .array (.int .uchar) ((p.bitpos + 7) / 8 - st) } : Member)] := by
        simp [LPack.final, hst, hl]
      rw [← hf, hS0d, hS0t, hdef] at he
      simp only [set, StateT.set, MonadStateOf.set, StateT.bind, StateT.pure, pure, Except.pure] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, by rw [← hS0d]⟩
    · simp only [hst, hl, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
        getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
      have hf : p.final = p.ms := by simp [LPack.final, hst, hl]
      rw [← hf, hS0d, hS0t, hdef] at he
      simp only [set, StateT.set, MonadStateOf.set, StateT.bind, StateT.pure, pure, Except.pure] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, by rw [← hS0d]⟩


theorem elabStruct_ok (n : Nat) (u : Bool) (tag : String) (members : List Ast.StructDecl) (s s' : Elab.St) (t : CType)
  (st : String → Option (CompositeKind × String)) (ms : List LMem)
  (hm : members.mapM (lfield st fun _ => none) = some ms)
  (hok : ∀ m ∈ ms, lmemOk s.dm s.tenv m = true)
  (hnd : (ms.filterMap LMem.name?).Nodup)
  {p : LPack} (hp : lpack s.dm s.tenv u {} ms = some p) {E : TypeEnv}
  (hdef : TypeEnv.define s.dm s.tenv
    { kind := (if u then .union else .struct), tag := tag, members := p.final, align := p.align } = some E)
  (hpos : ∀ ci ∈ s.tenv, 0 < ci.size) (hs : PSane s.dm)
  (hfl : s.flex = [])
  (f0 : List (String × TagInfo)) (fs0 : List (List (String × TagInfo))) (htg : s.tags = f0 :: fs0)
  (hT : ∀ (s1 : Elab.St), s1.tags = ((tag, ({ isEnum := false, kind := if u then .union else .struct, core := tag } : TagInfo)) :: f0) :: fs0 → TagsOk st s1)
  (hhere : s.tags.head?.bind (·.lookup tag) = none) (hfile : s.ids.length ≤ 1)
  (hct : tag ∉ s.coreTags) (hnx : s.tagNext.lookup tag = none)
  (he : elabStruct (n+1) u (some tag) members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) tag ∧
    s' = { s with
      coreTags := tag :: s.coreTags
      tagSrc := (tag, (if u then .union else .struct : CompositeKind), tag, s.unit) :: s.tagSrc
      tagNext := (tag, 1) :: s.tagNext.filter (·.1 != tag)
      tags := ((tag, ({ isEnum := false, kind := if u then .union else .struct, core := tag } : TagInfo)) :: f0) :: fs0
      memberQuals := memberQs (if u then .union else .struct) tag (plainsOf ms) ++ s.memberQuals
      tenv := E
      composites := s.composites.push
        { kind := (if u then .union else .struct), tag := tag, members := p.final, align := p.align }
      bitFields := if p.bfs.isEmpty then s.bitFields
        else (((if u then .union else .struct : CompositeKind), tag), p.bfs) :: s.bitFields } := by
  have hd : lookupTagHere tag s = .ok (none, s) := by
    simp only [lookupTagHere, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]; rw [hhere]
  have hfs : atFileScope s = .ok (true, s) := by
    simp [atFileScope, hfile, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
  generalize hk : (if u then CompositeKind.union else .struct) = k at *
  obtain ⟨c, S0, hc⟩ : ∃ c S0, structCore k (some tag) s = .ok (c, S0) := by
    rw [elabStruct] at he
    obtain ⟨c, s1, h1, -⟩ := stbind_ok he
    exact ⟨c, s1, by rw [← hk]; exact h1⟩
  have hc' := hc
  simp only [structCore, bind, StateT.bind, hd, Except.bind, newTag, hfs, ↓reduceIte] at hc'
  rcases h2 : newCoreTag tag k s with _ | ⟨c2, s2⟩ <;> rw [h2] at hc'
  · cases hc'
  obtain ⟨hc2, rfl⟩ := newCoreTag_fresh hct hnx h2
  rw [hc2] at hc'
  simp only [bindTag, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, htg,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  subst hk
  obtain ⟨rfl, rfl⟩ := elabStruct_coreF n u (some tag) members s s' t st ms hm hok hnd hp hdef hpos hs
    hfl hc rfl rfl rfl (hT _ rfl) he
  exact ⟨rfl, rfl⟩

/-- The declaration specifiers of a definition of a structure or union
type give the type the definition gives (§6.7.2.1, §6.7.2.3p6). -/
theorem elabSpecs_def {n : Nat} {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {s s' s2 : Elab.St} {info : SpecInfo} {k : CompositeKind} {c : String}
    (hs : elabStruct n u tag members s = .ok (.composite k c, s2))
    (h : elabSpecs (n + 1) [.su u tag members] s = .ok (info, s')) :
    s' = s2 ∧ info = { ty := { ty := .composite k c } } := by
  rw [elabSpecs] at h
  simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  simp only [StateT.bind, hs, pure, StateT.pure, Except.pure] at h
  simp [StateT.pure, pure, Except.pure, bind, Except.bind, PrimCount.total] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-! ## Layouts -/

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

/-- The declaration specifiers of a definition of a structure or union
type elaborate its definition (§6.7.2.1). -/
theorem elabSpecs_su_ok {n : Nat} {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {s s' : Elab.St} {info : SpecInfo}
    (h : elabSpecs (n + 1) [.su u tag members] s = .ok (info, s')) :
    ∃ t s2, elabStruct n u tag members s = .ok (t, s2) := by
  rw [elabSpecs] at h
  simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨r, s1, h1, -⟩ := stbind_ok h
  obtain ⟨r0, s0, h0, -⟩ := stbind_ok h1
  obtain ⟨t, s2, h2, -⟩ := stbind_ok h0
  exact ⟨t, s2, h2⟩


/-! ## The types the blocks of a statement declare -/

section
variable {dm : DataModel}

theorem PEnv.defineTag_some {σ σ1 : PEnv} {k : CompositeKind} {c : String}
    {ms : List (String × CType × Bool)} (h : σ.defineTag dm k c ms = some σ1) :
    implTag c = false ∧ (∀ m ∈ ms, objTy σ.tags m.2.1 = true ∧ Elab.isRunMember m.1 = false ∧
      m.1.startsWith "." = false) ∧
    ∃ E, TypeEnv.define dm σ.tags
        { kind := k, tag := c, members := ms.map fun m => { name := m.1, ty := m.2.1 } } = some E ∧
      σ1 = { σ with tags := E, cq := fun k' tg f =>
        if k' = k ∧ tg = c then ((ms.lookup f).map (·.2)).getD false else σ.cq k' tg f } := by
  unfold PEnv.defineTag at h
  split at h
  · rename_i hc
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by simpa using hc.1, fun m hm => ⟨(hc.2 m hm).1.1, (hc.2 m hm).1.2, (hc.2 m hm).2⟩,
      E, hE, rfl⟩
  · cases h

theorem PEnv.defineTag_ext {σ σ1 : PEnv} {k : CompositeKind} {c : String}
    {ms : List (String × CType × Bool)} (h : σ.defineTag dm k c ms = some σ1) :
    TExt σ.tags σ1.tags := by
  obtain ⟨-, -, E, hE, rfl⟩ := PEnv.defineTag_some h
  exact define_ext hE

@[simp] theorem PEnv.fwdTag_tags (σ : PEnv) (k : CompositeKind) (x : String) :
    (σ.fwdTag k x).tags = σ.tags := by unfold PEnv.fwdTag; split <;> rfl

@[simp] theorem PEnv.declTag_tags (σ : PEnv) (k : CompositeKind) (o : Option String) :
    (σ.declTag k o).tags = σ.tags := by cases o <;> simp [PEnv.declTag, PEnv.freshTag]

theorem PEnv.defBlock_some {σ σ1 : PEnv} {k : CompositeKind} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm k x members = some σ1) :
    ∃ ms c, members.mapM (lmember (σ.declTag k x).stags fun _ => none) = some ms ∧
      (σ.declTag k x).stags (tagOf x) = some (k, c) ∧ (σ.declTag k x).defineTag dm k c ms = some σ1 := by
  unfold PEnv.defBlock at h
  split at h
  · rename_i ms k' c hm hs
    split at h
    · rename_i hk
      subst hk
      exact ⟨ms, c, hm, hs, h⟩
    · cases h
  · cases h

theorem PEnv.defBlock_ext {σ σ1 : PEnv} {k : CompositeKind} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm k x members = some σ1) :
    TExt σ.tags σ1.tags := by
  obtain ⟨ms, c, -, -, hd⟩ := PEnv.defBlock_some h
  have := PEnv.defineTag_ext hd
  simpa using this

theorem ltagItem_ext {σ σ1 : PEnv} {d : Ast.Decl} {o : Option (String × CType × Bool × Option Ast.Init)}
    (h : ltagItem dm σ d = some (σ1, o)) : TExt σ.tags σ1.tags := by
  unfold ltagItem at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simpa using TExt.refl σ.tags
  · split at h
    · rename_i hd
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact PEnv.defBlock_ext hd
      · cases h
    · rename_i hd _
      obtain ⟨r, -, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact PEnv.defBlock_ext hd
    · cases h
  · cases h

theorem tagsD_ext (σ : PEnv) (d : Ast.Decl) : TExt σ.tags (tagsD dm σ d).tags := by
  unfold tagsD
  rcases h : ltagItem dm σ d with _ | ⟨σ1, o⟩
  · exact TExt.refl _
  · exact ltagItem_ext h

mutual
theorem tagsS_ext : ∀ (σ : PEnv) (st : Ast.Stmt), TExt σ.tags (tagsS dm σ st).tags
  | σ, .compound items => by
    simp only [tagsS]; exact tagsI_ext σ.enter items
  | σ, .ifThen _ t | σ, .while _ t | σ, .doWhile t _ | σ, .for _ _ _ t
  | σ, .labeled _ t | σ, .case _ t | σ, .default t | σ, .switch _ t => by
    simp only [tagsS]; exact tagsS_ext σ t
  | σ, .ifElse _ t e => by
    simp only [tagsS]; exact (tagsS_ext σ t).trans (tagsS_ext _ e)
  | σ, .forDecl d _ _ b => by
    simp only [tagsS]; exact (tagsD_ext σ.enter d).trans (tagsS_ext _ b)
  | σ, .expr _ | σ, .goto _ | σ, .continue | σ, .break | σ, .return _ => TExt.refl _

theorem tagsI_ext : ∀ (σ : PEnv) (items : List Ast.BlockItem), TExt σ.tags (tagsI dm σ items).tags
  | σ, [] => TExt.refl _
  | σ, .stmt _ s :: rest => by
    simp only [tagsI]; exact (tagsS_ext σ s).trans (tagsI_ext _ rest)
  | σ, .decl _ d :: rest => by
    simp only [tagsI]; exact (tagsD_ext σ d).trans (tagsI_ext _ rest)
end

theorem ldecl_nil (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (specs : List Ast.Spec) :
    ldecl dm ec st td (.decl specs []) = none := by simp [ldecl]

theorem ldecl_su (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (u : Bool) (x : Option String)
    (members : List Ast.StructDecl) (ds : List Ast.InitDeclarator) :
    ldecl dm ec st td (.decl [.su u x members] ds) = none := by
  unfold ldecl
  split
  · rename_i specs ptrs dd init he
    simp only [Ast.Decl.decl.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs]
  · rfl

theorem ltagItem_ldecl {ec : String → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {σ : PEnv} {d : Ast.Decl}
    {r : String × CType × Bool × Option Ast.Init} (h : ldecl dm ec st td d = some r) : ltagItem dm σ d = none := by
  unfold ltagItem
  split
  · simp [ldecl] at h
  · rename_i u x members ds
    exfalso
    unfold ldecl at h
    split at h
    · rename_i specs ptrs dd init he
      simp only [Ast.Decl.decl.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs] at h
    · cases h
  · rfl

theorem tagsD_ldecl {σ : PEnv} {d : Ast.Decl} {r : String × CType × Bool × Option Ast.Init}
    (h : ldecl dm σ.ecs σ.stags σ.tds d = some r) : tagsD dm σ d = σ := by
  unfold tagsD; rw [ltagItem_ldecl h]

theorem lenumerators_withTy (σ τ : PEnv) :
    ∀ (items : List Ast.Enumerator) (n : Int),
    lenumerators dm (σ.withTy τ) items n = (lenumerators dm σ items n).map (·.withTy τ)
  | [], _ => rfl
  | .mk x v :: rest, n => by
    have hi : ∀ e, iceVal dm (σ.withTy τ) e = iceVal dm σ e :=
      iceVal_congrE dm σ (fun _ => rfl)
    simp only [lenumerators, hi]
    split
    · split
      · rw [show (σ.withTy τ).bind x (.enumC _) = (σ.bind x (.enumC _)).withTy τ from rfl]
        exact lenumerators_withTy _ τ rest _
      · rfl
    · rfl

theorem lenumDecl_withTy' (σ τ : PEnv) (d : Ast.Decl) :
    lenumDecl dm (σ.withTy τ) d = (lenumDecl dm σ d).map (·.withTy τ) := by
  unfold lenumDecl
  split
  · exact lenumerators_withTy σ τ _ 0
  · rfl

theorem lenumDecl_ecs {σ τ σ1 : PEnv} {d : Ast.Decl} (he : τ.ecs = σ.ecs)
    (h : lenumDecl dm σ d = some σ1) : ∃ τ1, lenumDecl dm τ d = some τ1 ∧ τ1.ecs = σ1.ecs := by
  obtain ⟨items, c, rfl, h1⟩ := lenumDecl_some h
  obtain ⟨τ1, h2, e⟩ := lenumerators_ecs he h1
  exact ⟨τ1, by simpa [lenumDecl] using h2, e⟩

theorem lenumerators_mem {dm : DataModel} :
    ∀ {σ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int},
    lenumerators dm σ items next = some σ1 → ∀ y, y ∈ lenumIds items → ∃ v, σ1.ids y = some (.enumC v)
  | σ, σ1, [], _, _, y, hy => by simp [lenumIds] at hy
  | σ, σ1, .mk x v :: rest, next, h, y, hy => by
    simp only [lenumerators] at h
    split at h
    · rename_i w _
      split at h
      · by_cases hr : y ∈ lenumIds rest
        · exact lenumerators_mem h y hr
        · have hyx : y = x := by simpa [lenumIds, hr] using hy
          subst hyx
          exact ⟨w, by rw [lenumerators_other h y hr]; simp [PEnv.bind]⟩
      · cases h
    · cases h

/-- After a declaration of enumeration constants, the typedef names in
scope are those before it but its identifiers (§6.2.1p4). -/
theorem lenumDecl_tds {σ σ1 : PEnv} {d : Ast.Decl} (h : lenumDecl dm σ d = some σ1) :
    σ1.tds = fun y => if y ∈ lenumDeclIds d then none else σ.tds y := by
  obtain ⟨items, c, rfl, h1⟩ := lenumDecl_some h
  funext y
  simp only [lenumDeclIds]
  by_cases hy : y ∈ lenumIds items
  · obtain ⟨v, hv⟩ := lenumerators_mem h1 y hy
    simp [PEnv.tds, hv, hy]
  · simp [PEnv.tds, lenumerators_other h1 y hy, hy]

theorem ltdef_withTy {σ τ : PEnv} (he : σ.ecs = τ.ecs) (ht : σ.tds = τ.tds) (d : Ast.Decl) :
    ltdef dm (σ.withTy τ) d = ltdef dm τ d := by
  have he' : (σ.withTy τ).ecs = τ.ecs := he
  have ht' : (σ.withTy τ).tds = τ.tds := ht
  unfold ltdef; rw [he', ht']; rfl

theorem PEnv.bind_tds (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).tds = fun y => if y = x then (match d with | .tdef t c => some (t, c) | _ => none)
      else σ.tds y := by
  funext y
  by_cases hy : y = x
  · subst hy; simp only [PEnv.tds, PEnv.bind, ite_true]; cases d <;> rfl
  · simp only [PEnv.tds, PEnv.bind, hy, ite_false]

/-- The types of the objects of a block depend on the identifiers in
scope only through the enumeration constants and the typedef names
(`blockTys`). -/
theorem blockTys_withTy : ∀ (σ τ : PEnv) (items : List Ast.BlockItem), σ.ecs = τ.ecs →
    σ.tds = τ.tds → blockTys dm (σ.withTy τ) items = blockTys dm τ items
  | σ, τ, [], _, _ => rfl
  | σ, τ, .stmt _ s :: rest, he, ht => by
    simp only [blockTys]; rw [tagsS_withTy]
    exact blockTys_withTy σ _ rest (by rw [tagsS_ecs, he])
      (by rw [PEnv.tds_of_ids (tagsS_ids dm τ s), ht])
  | σ, τ, .decl _ d :: rest, he, ht => by
    have he' : (σ.withTy τ).ecs = τ.ecs := he
    have ht' : (σ.withTy τ).tds = τ.tds := ht
    simp only [blockTys, PEnv.withTy_stags, PEnv.withTy_tags, he', ht']
    split
    · rename_i x t c i _
      rw [show (σ.withTy τ).bind x (.obj (ldim dm τ.tags t i) c default) =
        (σ.bind x (.obj (ldim dm τ.tags t i) c default)).withTy
          (τ.bind x (.obj (ldim dm τ.tags t i) c default)) from rfl,
        blockTys_withTy _ _ rest (by rw [PEnv.bind_ecs, PEnv.bind_ecs, he])
          (by rw [PEnv.bind_tds, PEnv.bind_tds, ht])]
    · rw [ltagItem_withTy]
      rcases h1 : ltagItem dm τ d with _ | ⟨σ1, _ | ⟨x, t, c, i⟩⟩
      · simp only [Option.map_none]
        rw [lenumDecl_withTy']
        rcases hσ : lenumDecl dm σ d with _ | σ1
        · rcases hτ : lenumDecl dm τ d with _ | τ1
          · simp only [Option.map_none]
            unfold ltdefDecl
            rw [ltdef_withTy he ht]
            rcases ltdef dm τ d with _ | ⟨x, t, c⟩
            · exact blockTys_withTy σ τ rest he ht
            · simp only [Option.map_some]
              rw [show (σ.withTy τ).bind x (.tdef t c) =
                (σ.bind x (.tdef t c)).withTy (τ.bind x (.tdef t c)) from rfl]
              exact blockTys_withTy _ _ rest (by rw [PEnv.bind_ecs, PEnv.bind_ecs, he])
                (by rw [PEnv.bind_tds, PEnv.bind_tds, ht])
          · obtain ⟨σ2, h2, -⟩ := lenumDecl_ecs he hτ
            rw [hσ] at h2; cases h2
        · obtain ⟨τ1, hτ, e1⟩ := lenumDecl_ecs he.symm hσ
          rw [hτ]
          simp only [Option.map_some]
          have et : σ1.tds = τ1.tds := by rw [lenumDecl_tds hσ, lenumDecl_tds hτ, ht]
          obtain ⟨items, c, rfl, h3⟩ := lenumDecl_some hτ
          obtain ⟨f, rfl, -⟩ := lenumerators_some h3
          exact blockTys_withTy σ1 _ rest e1.symm et
      · have e1 : σ1 = τ.withTy σ1 := by
          have h2 := ltagItem_withTy dm τ τ d
          rw [PEnv.withTy_self, h1] at h2
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          exact h2.1
        exact blockTys_withTy σ σ1 rest (by rw [he, e1]; rfl) (by rw [ht, e1]; rfl)
      · have e1 : σ1 = τ.withTy σ1 := by
          have h2 := ltagItem_withTy dm τ τ d
          rw [PEnv.withTy_self, h1] at h2
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          exact h2.1
        simp only [Option.map_some, PEnv.withTy_tags]
        rw [show (σ.withTy σ1).bind x (.obj (ldim dm σ1.tags t i) c default) =
          (σ.bind x (.obj (ldim dm σ1.tags t i) c default)).withTy
            (σ1.bind x (.obj (ldim dm σ1.tags t i) c default)) from rfl,
          blockTys_withTy _ _ rest (by rw [PEnv.bind_ecs, PEnv.bind_ecs, he, e1]; rfl)
            (by rw [PEnv.bind_tds, PEnv.bind_tds, ht, e1]; rfl)]

/-- Binding an identifier to an object as another object does not change
the types of the objects of a block. -/
theorem blockTys_bindObj (σ : PEnv) (x : String) (t t' : CType) (c c' : Bool) (p p' : Pointer)
    (items : List Ast.BlockItem) :
    blockTys dm (σ.bind x (.obj t c p)) items = blockTys dm (σ.bind x (.obj t' c' p')) items := by
  rw [show σ.bind x (.obj t c p) = (σ.bind x (.obj t c p)).withTy (σ.bind x (.obj t' c' p')) from rfl,
    blockTys_withTy]
  · rw [PEnv.bind_ecs, PEnv.bind_ecs]; rfl
  · rw [PEnv.bind_tds, PEnv.bind_tds]

theorem blockTys_mem_bind {σ : PEnv} {x : String} {t T : CType} {c C : Bool} {p P : Pointer}
    {items : List Ast.BlockItem} {u : CType} (h : u ∈ blockTys dm (σ.bind x (.obj t c p)) items) :
    u ∈ blockTys dm (σ.bind x (.obj T C P)) items := by
  rwa [blockTys_bindObj σ x T t C c P p]

/-- The objects a block of the fragment declares have a positive size
that a `ptrdiff_t` holds (§6.2.6.1p2, §6.5.6p9), in the types `E` that
have those the block declares. -/
theorem ldeclOk_size (hs : PSane dm) {σ : PEnv} {x : String} {t : CType} {E : TypeEnv}
    (hx : TExt σ.tags E) (hpos : ∀ ci ∈ E, 0 < ci.size) (hok : ldeclOk dm σ x t = true) :
    ∀ sz a, sizeAlign dm E t = some (sz, a) → 0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm) := by
  intro sz a hsa
  simp only [ldeclOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨-, hot⟩, hsz⟩ := hok
  obtain ⟨a', ha', hp⟩ := objTy_size hs E hpos _ (objTy_ext hx _ hot)
  rw [hsa] at ha'
  simp only [Option.some.injEq, Prod.mk.injEq] at ha'
  rcases h1 : sizeAlign dm σ.tags t with _ | ⟨sz1, a1⟩
  · rw [h1] at hsz; cases hsz
  · rw [h1] at hsz
    have h2 := sizeAlign_ext hx _ h1
    rw [hsa] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [Option.any_some, decide_eq_true_eq] at hsz
    exact ⟨ha'.1 ▸ hp, hsz⟩

theorem litemsOk_sizes (hs : PSane dm) :
    ∀ {σ : PEnv} {items : List Ast.BlockItem} {E : TypeEnv}, TExt (tagsI dm σ items).tags E →
    (∀ ci ∈ E, 0 < ci.size) → litemsOk dm σ items = true →
    ∀ t ∈ blockTys dm σ items, ∀ sz a, sizeAlign dm E t = some (sz, a) →
      0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm)
  | _, [], _, _, _, _ => by simp [blockTys]
  | σ, .stmt _ s :: rest, E, hx, hpos, h => by
    simp only [litemsOk, Bool.and_eq_true] at h
    simp only [blockTys]
    exact litemsOk_sizes hs (by simpa [tagsI] using hx) hpos h.2
  | σ, .decl _ d :: rest, E, hx, hpos, h => by
    simp only [tagsI] at hx
    simp only [litemsOk] at h
    simp only [blockTys]
    split at h
    · rename_i x t c hd
      rw [hd]
      simp only [Bool.and_eq_true] at h
      rw [tagsD_ldecl hd] at hx
      have hx' : TExt (tagsI dm (σ.bind x (.obj t c default)) rest).tags E := by
        rwa [tagsI_bind]
      intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact ldeclOk_size hs ((tagsI_ext σ rest).trans hx) hpos h.1.1
      · exact litemsOk_sizes hs hx' hpos h.2 t' (blockTys_mem_bind ht')
    · rename_i x t c e hd
      rw [hd]
      simp only [Bool.and_eq_true] at h
      rw [tagsD_ldecl hd] at hx
      have hx' : TExt (tagsI dm (σ.bind x (.obj (ldim dm σ.tags t (some e)) c default)) rest).tags E := by
        rwa [tagsI_bind]
      intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact ldeclOk_size hs ((tagsI_ext σ rest).trans hx) hpos h.1.1
      · exact litemsOk_sizes hs hx' hpos h.2 t' (blockTys_mem_bind ht')
    · rename_i hn
      rw [hn]
      simp only
      unfold tagsD at hx
      split at h
      · rename_i σ1 h1
        rw [h1] at hx ⊢
        exact litemsOk_sizes hs hx hpos h
      · rename_i σ1 x t c h1
        rw [h1] at hx ⊢
        simp only [Bool.and_eq_true] at h
        have hx' : TExt (tagsI dm (σ1.bind x (.obj t c default)) rest).tags E := by
          rwa [tagsI_bind]
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · exact ldeclOk_size hs ((tagsI_ext σ1 rest).trans hx) hpos h.1.1
        · exact litemsOk_sizes hs hx' hpos h.2 t' (blockTys_mem_bind ht')
      · rename_i σ1 x t c e h1
        rw [h1] at hx ⊢
        simp only [Bool.and_eq_true] at h
        have hx' : TExt (tagsI dm (σ1.bind x (.obj (ldim dm σ1.tags t (some e)) c default)) rest).tags E := by
          rwa [tagsI_bind]
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · exact ldeclOk_size hs ((tagsI_ext σ1 rest).trans hx) hpos h.1.1
        · exact litemsOk_sizes hs hx' hpos h.2 t' (blockTys_mem_bind ht')
      · rename_i h1
        rw [h1] at hx ⊢
        split at h
        · rename_i σ1 he
          have e := lenumDecl_withTy he
          intro t' ht'
          refine litemsOk_sizes hs (σ := σ1) (by rw [e, tagsI_withTy]; exact hx) hpos h t' ?_
          simpa only [he] using ht'
        · rename_i hn
          split at h
          · rename_i σ1 he
            have e := ltdefDecl_withTy he
            intro t' ht'
            refine litemsOk_sizes hs (σ := σ1) (by rw [e, tagsI_withTy]; exact hx) hpos h t' ?_
            simpa only [hn, he] using ht'
          · cases h

/-- **A definition of a structure or union type** (§6.7.2.1, §6.7.2.3p6):
the types of the elaborator after it, with the qualifiers of the members
it records, agree with those of the surface semantics after it. -/
theorem TyAg.define (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {k : CompositeKind}
    {c : String} {ms : List (String × CType × Bool)} (h : TyAg σ s) (hdm : s.dm = dm)
    (hd : σ.defineTag dm k c ms = some σ1) (ht : s'.tenv = σ1.tags)
    (hq : s'.memberQuals = memberQs k c ms ++ s.memberQuals)
    (hco : s'.composites = s.composites.push { kind := k, tag := c, members := coreMembers ms })
    (hf : s'.flex = s.flex) (hd' : s'.dm = s.dm) (hn : s'.tagCount = s.tagCount)
    (hbf : s'.bitFields = s.bitFields) :
    TyAg σ1 s' := by
  obtain ⟨himpl, hms, E, hE, rfl⟩ := PEnv.defineTag_some hd
  have hx : TExt σ.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  have hnd : (ms.map (·.1)).Nodup := by simpa [Function.comp_def] using hnd0
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = ms.map fun m => { name := m.1, ty := m.2.1 } := by rw [hci]
  simp only at hlay
  have hpos0 : ∀ ci ∈ σ.tags, 0 < ci.size := h.pos
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σ.tags m.ty = some (szOf dm σ.tags m.ty, a) ∧
      0 < szOf dm σ.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    obtain ⟨m', hm2, rfl⟩ := List.mem_map.1 hm'
    exact objTy_size hs σ.tags hpos0 _ (hms m' hm2).1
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
  have hkind : ci.decl.kind = k := by rw [hci]
  have htag : ci.decl.tag = c := by rw [hci]
  have hcomplete : ∀ ci' ∈ σ.tags, ∀ m ∈ ci'.decl.members, (sizeAlign dm σ.tags m.ty).isSome = true := by
    have := h.complete; rwa [← hdm]
  refine ⟨ht, fun c' hc => ?_, fun c' hc m hm' => ?_, hbf.trans h.bits,
    fun k' tg f hf' b hb m hm' => ?_, fun k' tg hb => ?_, hf.trans h.flex, fun k' tg f => ?_,
    fun tg c' hc => ?_, by rw [hn, h.cnt], ?_, fun d hd2 => ?_, fun c' hc m hm' => ?_,
    fun k' tg f hq' => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c' hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · rw [hcm] at hm'
      obtain ⟨m', hm2, rfl⟩ := List.mem_map.1 hm'
      simp [isAnonMember, (hms m' hm2).2.2]
    · exact h.noAnon c' hc m hm'
  · simp only [TypeEnv.find?, List.find?_cons] at hf'
    split at hf'
    · rename_i hkt
      cases hf'
      simp only [Bool.and_eq_true, beq_iff_eq, hkind, htag] at hkt
      obtain ⟨rfl, rfl⟩ := hkt
      have hf0 : σ.tags.find? k c = none := by simpa using hfind
      have hnone : (σ.bits.lookup (k, c)).isSome = false := by
        cases e : (σ.bits.lookup (k, c)).isSome
        · rfl
        · have := h.bitsIn _ _ e
          rw [hf0] at this
          cases this
      have hn' : σ.bits.lookup (k, c) = none := by simpa using hnone
      simp [hn'] at hb
    · exact h.bitsOk k' tg f hf' b hb m hm'
  · obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.bitsIn k' tg hb)
    rw [hx k' tg ci' hci']; rfl
  · simp only
    rw [hq, lookup_append', memberQs_lookup _ _ _ hnd]
    by_cases hkt : k' = k ∧ tg = c
    · obtain ⟨rfl, rfl⟩ := hkt
      simp only [true_and, and_self, ↓reduceIte]
      split
      · rename_i hc; simp [hc]
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        simp only [Option.none_or]
        rw [h.quals, hc]
        congr 1
        cases hcq : σ.cq k' tg f
        · rfl
        · have := h.qdef k' tg f hcq
          rw [hfind] at this
          cases this
    · have : ¬(k' = k ∧ tg = c ∧ ((ms.lookup f).map (·.2)).getD false = true) :=
        fun h' => hkt ⟨h'.1, h'.2.1⟩
      simp only [this, hkt, ↓reduceIte, Option.none_or]
      exact h.quals k' tg f
  · rw [hd', hdm]
    simp only [TypeEnv.find?, List.find?_cons] at hc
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
    · have hl := h.lay tg c' hc
      rw [hdm] at hl
      exact hl.ext (fun m hm => hcomplete c' (List.mem_of_find?_eq_some hc) m hm) hx
  · rw [hco, hd', hdm]
    have hc0 := h.comps
    rw [hdm] at hc0
    simp only [Array.toList_push, defineAll_append, hc0, Option.bind_some]
    exact hE
  · rw [hco] at hd2
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd2
    rcases hd2 with hd2 | rfl
    · exact h.impl d hd2
    · exact himpl
  · rw [hd', hdm]
    rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨a, ha, -⟩ := hsz m hm'
      simp [sizeAlign_ext hx _ ha]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hcomplete c' hc m hm')
      simp [sizeAlign_ext hx _ hr]
  · simp only at hq'
    by_cases hkt : k' = k ∧ tg = c
    · obtain ⟨rfl, rfl⟩ := hkt
      simp [TypeEnv.find?, hkind, htag]
    · simp only [hkt, ↓reduceIte] at hq'
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.qdef k' tg f hq')
      rw [hx k' tg ci' hci']; rfl

end

end safecc.Front.Sem
