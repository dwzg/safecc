-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabDeclr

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

theorem lmember_some {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {d : Ast.StructDecl}
    {x : String} {t : CType} {c : Qual} (h : lmember sz st td d = some (x, t, c)) :
    ∃ specs dr, d = .field specs [.mk dr none] ∧ ldeclr sz st td specs dr = some (x, t, c) := by
  unfold lmember at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

theorem flexOr_plain {x x' : String} {t t' : CType} {c c' : Qual} {a a' : Nat}
    (h : flexOr x t c a = .plain x' t' c' a') : x = x' ∧ t = t' ∧ c = c' ∧ a = a' := by
  unfold flexOr at h
  split at h
  · cases h
  · simp only [LMem.plain.injEq] at h; exact h

theorem flexOr_flex {x x' : String} {t e : CType} {c c' : Qual} {a a' : Nat}
    (h : flexOr x t c a = .flex x' e c' a') : x = x' ∧ t = .array e 0 ∧ c = c' ∧ a = a' := by
  unfold flexOr at h
  split at h
  · simp only [LMem.flex.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

theorem flexOr_bits {x : String} {t : CType} {c : Qual} {y : Option String} {k : IntKind} {w : Nat} {q : Qual} {n : Bool} {a : Nat} :
    flexOr x t c a ≠ .bits y k w q n := by
  unfold flexOr; split <;> simp

theorem flexOr_anon {x : String} {t t' : CType} {c : Qual} {q : Bool} {a a' : Nat} : flexOr x t c a ≠ .anon t' q a' := by
  unfold flexOr; split <;> simp

theorem lfield_plain {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {d : Ast.StructDecl}
    {x : String} {t : CType} {c : Qual} {a : Nat} (h : lfield al sz st td d = some (.plain x t c a)) :
    ∃ specs dr, d = .field specs [.mk dr none] ∧ lmdeclr sz st td specs dr = some (x, t, c) ∧ a = al.getD 0 := by
  unfold lfield at h
  split at h
  · rename_i specs dr
    obtain ⟨⟨x', t', c'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := flexOr_plain h
    exact ⟨specs, dr, rfl, hd, rfl⟩
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- A flexible array member read by `lfield` (§6.7.2.1p18): a declarator
of an array of unknown size. -/
theorem lfield_flex {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {d : Ast.StructDecl}
    {x : String} {t : CType} {c : Qual} {a : Nat} (h : lfield al sz st td d = some (.flex x t c a)) :
    ∃ specs dr, d = .field specs [.mk dr none] ∧ lmdeclr sz st td specs dr = some (x, .array t 0, c) ∧ a = al.getD 0 := by
  unfold lfield at h
  split at h
  · rename_i specs dr
    obtain ⟨⟨x', t', c'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := flexOr_flex h
    exact ⟨specs, dr, rfl, hd, rfl⟩
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem lfield_bits {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {d : Ast.StructDecl}
    {x : Option String} {k : IntKind} {w : Nat} {q : Qual} {n : Bool} (h : lfield al sz st td d = some (.bits x k w q n)) :
    ∃ specs dd we wi we', d = .field specs [.mk (.mk [] dd) (some we)] ∧
      lbase st td specs = some (.int k, q) ∧ Ast.widthOf we = (n, we') ∧
      sz we' = some wi ∧ 0 ≤ wi ∧ w = wi.toNat ∧ al = none ∧
      ((∃ y, dd = .ident y ∧ x = some y) ∨ (dd = .none ∧ x = none)) := by
  unfold lfield at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; exact absurd h flexOr_bits
  · rename_i specs dd we
    split at h
    · rename_i k' q' wi hb hw
      split at h
      · rename_i h0
        split at h
        · rename_i y
          simp only [Option.some.injEq, LMem.bits.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨specs, _, we, wi, _, rfl, hb, rfl, hw, h0.1, rfl, h0.2, .inl ⟨y, rfl, rfl⟩⟩
        · simp only [Option.some.injEq, LMem.bits.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨specs, _, we, wi, _, rfl, hb, rfl, hw, h0.1, rfl, h0.2, .inr ⟨rfl, rfl⟩⟩
        · cases h
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem lfield_anon {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {d : Ast.StructDecl} {t : CType} {q : Bool} {a : Nat}
    (h : lfield al sz st td d = some (.anon t q a)) :
    ∃ specs r k c, d = .field specs [] ∧ suSpecs specs = some r ∧ r.2.1 = anonTag ∧
      lbase st td specs = some (.composite k c, ⟨q, false⟩) ∧ t = .composite k c ∧ a = al.getD 0 := by
  unfold lfield at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; exact absurd h flexOr_anon
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · rename_i specs
    split at h
    · rename_i hsu
      split at h
      · rename_i hy
        split at h
        · rename_i k c q' hb
          split at h
          · cases h
          · rename_i hqv
            cases h
            obtain ⟨q', qv⟩ := q'
            obtain rfl : qv = false := by simpa using hqv
            exact ⟨specs, _, k, c, rfl, hsu, hy, hb, rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- Specifiers that name a structure or union type by its tag define none. -/
theorem suSpecs_noSu (f : Ast.Spec → Bool) (h1 : ∀ u y, f (.suRef u y) = false)
    (h2 : ∀ q, f (.qual q) = false) {specs : List Ast.Spec} {r : Bool × String × Qual}
    (h : suSpecs specs = some r) : specs.any f = false := by
  rw [List.any_eq_false]
  intro x hx
  rcases suSpecs_mem' specs r h x hx with ⟨q, rfl⟩ | ⟨u, y, rfl⟩
  · simp [h2]
  · simp [h1]

/-- A layout from the members `l1 ++ l2` is that from `l1`, then from
`l2`. -/
theorem lpack_append (dm : DataModel) (E : TypeEnv) (u : Bool) :
    ∀ (l1 l2 : List LMem) (p : LPack),
      lpack dm E u p (l1 ++ l2) = (lpack dm E u p l1).bind fun q => lpack dm E u q l2
  | [], l2, p => by simp [lpack]
  | .plain x t c a :: l1, l2, p => by
    simp only [List.cons_append, lpack]
    split <;> simp [lpack_append dm E u l1 l2]
  | .bits x k w c n :: l1, l2, p => by
    simp only [List.cons_append, lpack]
    split
    · split
      · simp [lpack_append dm E u l1 l2]
      · rcases x with _ | y
        · rfl
        · simp [lpack_append dm E u l1 l2]
    · split
      · split <;> simp [lpack_append dm E u l1 l2]
      · simp [lpack_append dm E u l1 l2]
  | .anon t c a :: l1, l2, p => by
    simp only [List.cons_append, lpack]
    split <;> simp [lpack_append dm E u l1 l2]
  | .flex x t c a :: l1, l2, p => by
    simp only [List.cons_append, lpack]
    split <;> simp [lpack_append dm E u l1 l2]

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

theorem alignOf_eq {t : CType} {s : Elab.St} {n a : Nat} (h : sizeAlign s.dm s.tenv t = some (n, a)) :
    alignOf t s = .ok (a, s) := by
  simp [alignOf, h, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure]


set_option maxHeartbeats 1000000 in
/-- A structure or union specifier with a member list of the fragment
(`lmember`, with the tags `st` in scope in it) whose core tag is `c`
(`structCore`): the elaborator defines the type of the layout
`TypeEnv.define` gives, with the `const` members of the fragment. -/
theorem elabStruct_core (n : Nat) (u : Bool) (tag : Option String) (members : List Ast.StructDecl)
  (s s' : Elab.St) (t : CType)
  (st : String → Option (CompositeKind × String)) (ms : List (String × CType × Qual))
  {sz : Ast.Expr → Option Int} {td : String → Option (CType × Qual)}
  (hm : members.mapM (lmember sz st td) = some ms)
  (hok : ∀ m ∈ ms, objTy s.tenv m.2.1 = true) {E : TypeEnv} {c : String} {S0 : Elab.St}
  (hdef : TypeEnv.define s.dm s.tenv { kind := if u then .union else .struct, tag := c, members := coreMembers ms } = some E)
  (hpos : ∀ ci ∈ s.tenv, 0 < ci.size) (hs : PSane s.dm)
  (hc : structCore (if u then .union else .struct) tag s = .ok (c, S0))
  (hS0d : S0.dm = s.dm) (hS0t : S0.tenv = s.tenv) (hS0f : S0.flex = s.flex)
  (hT : TagsOk st S0) (htd : TdOk td S0.ids)
  (hsz : ∀ q, SizeOk sz { S0 with memberQuals := q })
  (hS0a : tag = none → S0.tags.head?.bind (·.lookup anonTag) =
    some { isEnum := false, kind := if u then .union else .struct, core := c })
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
  have := forIn_pre members (fun pre (b : List Member × List String × Nat × Nat × Option Nat × Nat × List BitField × List Member × Nat × Option (String × CType × Bool × Bool) × Nat) sx =>
      ∃ pms, pre.mapM (lmember sz st td) = some pms ∧ b.1 = coreMembers pms ∧ b.2.1 = (pms.map (·.1)).reverse ∧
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
    obtain ⟨specs, dr, rfl, hdr⟩ := lmember_some hxm
    obtain ⟨ps0, t0, c0, hb, hD⟩ := ldeclr_elab hdr
    obtain ⟨bm, bn, bc, bbp, bst, brun, bbf, bpad, bmin, bfl, bfa⟩ := b
    simp only at hb1 hb2 hb5 hb7 hb8 hb9 hb10
    subst hb1 hb2 hb5 hb7 hb8 hb9 hb10
    dsimp only at hf
    have hTx : TagsOk st { S0 with memberQuals := memberQs (if u then .union else .struct) c pms ++ S0.memberQuals } :=
      hT
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨info, s5, h5, hf⟩ := stbind_ok hf
    obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb hTx htd h5
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
    simp only [List.forIn_cons, List.forIn_nil] at h6
    obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
    obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
    obtain ⟨rfl, rfl⟩ := hD _ (hsz _) hTx htd _ _ _ h8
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
    cases u <;> rcases cq with ⟨_ | _, _ | _⟩ <;>
    simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
      StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      checkAlignas_zero, hal, hso, Bool.and_false, Bool.or_false, Bool.or_true, Bool.not_true, Bool.false_and,
      Nat.max_zero, Nat.lt_irrefl, Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, Bool.false_eq_true,
      Bool.not_false, Bool.true_and] at h7 <;>
    (try (split at h7; exact absurd h7 err_bind_ok)) <;>
    (try simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
      StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      checkAlignas_zero, hal, hso, Nat.max_zero, Nat.lt_irrefl, Nat.not_lt_zero, gt_iff_lt, ↓reduceIte,
      Bool.false_eq_true, Bool.or_true, Bool.or_false] at h7) <;>
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h7
      obtain ⟨rfl, rfl⟩ := h7
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
      obtain ⟨rfl, rfl⟩ := h6
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨_, rfl, _, mapM_snoc _ hpm hxm, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simp [coreMembers]
      · simp
      · simp [memberQs_snoc, hS0d, hS0t]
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
  simp only [set, StateT.set, MonadStateOf.set, StateT.bind, pure,
    Except.pure] at he
  cases tag with
  | some x =>
    simp only [StateT.pure, pure, Except.pure] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | none =>
    simp only [lookupTagHere, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind, hS0a rfl, ne_eq, not_true_eq_false, ↓reduceIte,
      Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩


theorem plainsOf_snoc_plain (pms : List LMem) (y : String) (ty : CType) (cq : Qual) (a : Nat) :
    plainsOf (pms ++ [.plain y ty cq a]) = plainsOf pms ++ [(y, ty, cq)] := by
  simp [plainsOf]

theorem plainsOf_snoc_bits (pms : List LMem) (y : Option String) (k : IntKind) (w : Nat)
    (q : Qual) (n : Bool) : plainsOf (pms ++ [.bits y k w q n]) = plainsOf pms := by
  simp [plainsOf]

theorem names_rev_contains {pms : List LMem} {m : LMem} {rest : List LMem} {y : String}
    (hnd : ((pms ++ m :: rest).filterMap LMem.name?).Nodup) (hy : m.name? = some y) :
    ((pms.filterMap LMem.name?).reverse.contains y) = false := by
  simp only [List.filterMap_append, List.filterMap_cons, hy] at hnd
  have := (List.nodup_append.1 hnd).2.2
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not]
  intro h
  exact this _ h _ List.mem_cons_self rfl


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

/-- `elabSpecs_def`, with `const` before the definition (`SuPre`, §6.7.3). -/
theorem elabSpecs_defP {n : Nat} {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {s s' s2 : Elab.St} {info : SpecInfo} {k : CompositeKind} {c : String} {pre : List Ast.Spec}
    (hp : SuPre pre) (hs : elabStruct n u tag members s = .ok (.composite k c, s2))
    (h : elabSpecs (n + 1) (pre ++ [.su u tag members]) s = .ok (info, s')) :
    s' = s2 ∧ info = { ty := { ty := .composite k c, const := !pre.isEmpty } } := by
  rcases hp with rfl | rfl
  · exact elabSpecs_def hs h
  rw [List.singleton_append, elabSpecs] at h
  simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  simp only [StateT.bind, hs, pure, StateT.pure, Except.pure, bind, Except.bind, beq_self_eq_true,
    ↓reduceIte] at h
  simp [StateT.bind, hs, StateT.pure, pure, Except.pure, bind, Except.bind, PrimCount.total] at h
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

theorem lookup_fn {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (g : α → β) :
    ∀ (l : List (α × β)), (∀ q ∈ l, q.2 = g q.1) → ∀ a,
      l.lookup a = if a ∈ l.map (·.1) then some (g a) else none
  | [], _, a => by simp
  | (k, v) :: l, h, a => by
    have hv : v = g k := h (k, v) List.mem_cons_self
    by_cases e : a = k
    · subst e
      simp [hv]
    · have : (a == k) = false := by simpa using e
      simp only [List.lookup_cons, this, List.map_cons, List.mem_cons, e, false_or]
      exact lookup_fn g l (fun q hq => h q (List.mem_cons_of_mem _ hq)) a

theorem lookup_nodup {β : Type} {f : String} {b : β} :
    ∀ {ms : List (String × β)}, (ms.map (·.1)).Nodup → (f, b) ∈ ms → ms.lookup f = some b
  | (a1, a2) :: l, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp
    · have : (f == a1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact hnd.1 ⟨_, h, rfl⟩
      simp only [List.lookup_cons, this]
      exact lookup_nodup hnd.2 h

/-- The qualifiers the elaborator records of a member (§6.7.3), if any. -/
theorem memberQs_lookup (k : CompositeKind) (tag : String) (ms : List (String × CType × Qual))
    (hnd : (ms.map (·.1)).Nodup) (k' : CompositeKind) (tg f : String) :
    (memberQs k tag ms).lookup (k', tg, f) =
      if k' = k ∧ tg = tag ∧ ((ms.lookup f).map fun x : CType × Qual => x.2).getD {} ≠ {} then
        some ((((ms.lookup f).map fun x : CType × Qual => x.2).getD {}).const, (((ms.lookup f).map fun x : CType × Qual => x.2).getD {}).volatile)
      else none := by
  have hne : ∀ c : Qual, (c.const || c.volatile) = true ↔ c ≠ {} := by
    rintro ⟨_ | _, _ | _⟩ <;> decide
  rw [lookup_fn (fun a => ((((ms.lookup a.2.2).map fun x : CType × Qual => x.2).getD {}).const,
    (((ms.lookup a.2.2).map fun x : CType × Qual => x.2).getD {}).volatile)) _ (fun p hp => by
    simp only [memberQs, List.mem_reverse, List.mem_filterMap] at hp
    obtain ⟨m, hm, he⟩ := hp
    split at he
    · cases he
      simp only [lookup_nodup hnd (f := m.1) (b := m.2) hm, Option.map_some, Option.getD_some]
    · cases he)]
  have key : (k', tg, f) ∈ (memberQs k tag ms).map (·.1) ↔
      k' = k ∧ tg = tag ∧ ((ms.lookup f).map fun x : CType × Qual => x.2).getD {} ≠ {} := by
    simp only [memberQs, List.map_reverse, List.mem_reverse, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨⟨kk, vv⟩, ⟨m, hm, hm'⟩, he⟩
      split at hm'
      · rename_i hc
        cases hm'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨rfl, rfl, ?_⟩
        rw [lookup_nodup hnd (f := m.1) (b := m.2) hm]
        exact (hne _).1 hc
      · cases hm'
    · rintro ⟨rfl, rfl, hq⟩
      rcases hl : ms.lookup f with _ | b
      · simp [hl] at hq
      · rw [hl] at hq
        have hm := lookup_memP hl
        exact ⟨((k', tg, f), b.2.const, b.2.volatile), ⟨(f, b), hm, by simp [(hne b.2).2 hq]⟩, rfl⟩
  simp only [key]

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

theorem elabSpecs_su_okP {n : Nat} {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {s s' : Elab.St} {info : SpecInfo} {pre : List Ast.Spec} (hp : SuPre pre)
    (h : elabSpecs (n + 1) (pre ++ [.su u tag members]) s = .ok (info, s')) :
    ∃ t s2, elabStruct n u tag members s = .ok (t, s2) := by
  rcases hp with rfl | rfl
  · exact elabSpecs_su_ok h
  rw [List.singleton_append, elabSpecs] at h
  simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  simp only [StateT.bind, pure, StateT.pure, Except.pure, bind, Except.bind, beq_self_eq_true,
    ↓reduceIte] at h
  rcases h2 : elabStruct n u tag members s with _ | ⟨t, s2⟩
  · simp [StateT.bind, bind, Except.bind, h2] at h
  · exact ⟨t, s2, rfl⟩


/-! ## The types the blocks of a statement declare -/

section
variable {dm : DataModel}

theorem PEnv.defineTag_some {σ σ1 : PEnv} {k : CompositeKind} {c : String}
    {ms : List (String × CType × Qual)} (h : σ.defineTag dm k c ms = some σ1) :
    implTag c = false ∧ (∀ m ∈ ms, objTy σ.tags m.2.1 = true ∧ Elab.isRunMember m.1 = false ∧
      m.1.startsWith "." = false) ∧
    ∃ E, TypeEnv.define dm σ.tags
        { kind := k, tag := c, members := ms.map fun m => { name := m.1, ty := m.2.1 } } = some E ∧
      σ1 = { σ with tags := E, cq := fun k' tg f =>
        if k' = k ∧ tg = c then ((ms.lookup f).map (·.2)).getD {} else σ.cq k' tg f } := by
  unfold PEnv.defineTag at h
  split at h
  · rename_i hc
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by simpa using hc.1, fun m hm => ⟨(hc.2 m hm).1.1, (hc.2 m hm).1.2, (hc.2 m hm).2⟩,
      E, hE, rfl⟩
  · cases h

theorem PEnv.defineTag_ext {σ σ1 : PEnv} {k : CompositeKind} {c : String}
    {ms : List (String × CType × Qual)} (h : σ.defineTag dm k c ms = some σ1) :
    TExt σ.tags σ1.tags := by
  obtain ⟨-, -, E, hE, rfl⟩ := PEnv.defineTag_some h
  exact define_ext hE

@[simp] theorem PEnv.fwdTag_tags (σ : PEnv) (k : CompositeKind) (x : String) :
    (σ.fwdTag k x).tags = σ.tags := by unfold PEnv.fwdTag; split <;> rfl

theorem PEnv.defAgain_some {σ σ1 : PEnv} {k : CompositeKind} {x : String}
    {members : List Ast.StructDecl} (h : σ.defAgain dm k x members = some σ1) :
    ∃ ms c, members.mapM (lmember (lsizeM dm σ) σ.stags σ.tds) = some ms ∧
      σ.stags x = some (k, c) ∧ σ.defineTag dm k c ms = some σ1 := by
  unfold PEnv.defAgain at h
  split at h
  · rename_i ms k' c hm hs
    split at h
    · rename_i hk
      subst hk
      exact ⟨ms, c, hm, hs, h⟩
    · cases h
  · cases h

mutual
/-- A definition only adds types, and counts on. -/
theorem ldefine_ext : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool}
    {tag : Option String} {members : List Ast.StructDecl},
    ldefine dm blk σ u tag members = some σ1 → TExt σ.tags σ1.tags ∧ σ.ntag ≤ σ1.ntag
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, hd, -, -, -, h4, -, -, h7, -⟩ := ldefine_some h
    obtain ⟨_, _, _, p, E, _, hE, rfl⟩ := defCore_some hd
    have := lfields_ext hf
    exact ⟨(h4 ▸ this.1).trans (define_ext hE), Nat.le_trans h7 this.2⟩

theorem lfields_ext : ∀ {blk : Bool} {σ σ2 : PEnv}
    {members : List Ast.StructDecl} {ms : List LMem},
    lfields dm blk σ members = some (σ2, ms) → TExt σ.tags σ2.tags ∧ σ.ntag ≤ σ2.ntag
  | blk, σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TExt.refl _, Nat.le_refl _⟩
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    have h2 := lfields_ext hr
    rcases hd with ⟨rfl, -⟩ | ⟨u, x, members, pre, -, rfl, h1, -, hlt⟩
    · exact h2
    · have h1' := ldefine_ext h1
      exact ⟨h1'.1.trans h2.1, Nat.le_trans h1'.2 h2.2⟩
end

theorem PEnv.defBlock_ext {σ σ1 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u x members = some σ1) :
    TExt σ.tags σ1.tags := by
  cases x with
  | some x =>
    by_cases hx : x ∈ σ.here
    · simp only [PEnv.defBlock, hx, ↓reduceIte] at h
      obtain ⟨ms, c, -, -, hd⟩ := PEnv.defAgain_some h
      exact PEnv.defineTag_ext hd
    · simp only [PEnv.defBlock, hx, ↓reduceIte] at h
      exact (ldefine_ext h).1
  | none => exact (ldefine_ext h).1

/-- The storage of an object with alignment specifiers adds at most a type. -/
theorem PEnv.padTy_ext {σ σ1 : PEnv} {t ty : CType} {a : Nat}
    (h : σ.padTy dm t a = some (σ1, ty)) : TExt σ.tags σ1.tags := by
  rcases PEnv.padTy_some h with ⟨rfl, -⟩ | ⟨E, sz, al, hE, rfl, -⟩
  · exact TExt.refl _
  · exact define_ext hE

theorem lalignD_ext {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    TExt σ.tags σ1.tags := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, h1, -⟩ := lalignD_some h
  exact PEnv.padTy_ext h1

theorem ltagItem_ext {σ σ1 : PEnv} {d : Ast.Decl} {o : Option (String × CType × Qual × Option Ast.Init)}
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
  · split at h
    · rename_i hd
      obtain ⟨r, -, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact lalignD_ext hd
    · cases h

theorem lstatTy_ext {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lstatTy dm σ d = some (σ1, d')) :
    TExt σ.tags σ1.tags := by
  obtain ⟨_, _, _, _, -, -, ⟨rfl, -⟩ | ⟨pre, u, o, members, -, -, hb, -⟩⟩ := lstatTy_some h
  · exact TExt.refl _
  · exact PEnv.defBlock_ext hb

theorem ldecl_nil (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) :
    ldecl sz st td (.decl specs []) = none := by simp [ldecl]

theorem ldecl_su (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (u : Bool) (x : Option String)
    (members : List Ast.StructDecl) (ds : List Ast.InitDeclarator) :
    ldecl sz st td (.decl [.su u x members] ds) = none := by
  rcases h : ldecl sz st td (.decl [.su u x members] ds) with _ | r
  · rfl
  · obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h
    simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb

theorem ltagItem_ldecl {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {σ : PEnv} {d : Ast.Decl}
    {r : String × CType × Qual × Option Ast.Init} (h : ldecl sz st td d = some r) : ltagItem dm σ d = none := by
  unfold ltagItem
  split
  · simp [ldecl] at h
  · rename_i u x members ds
    exfalso
    obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h
    simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb
  · rcases h1 : lalignD dm σ d with _ | r1
    · rfl
    · rw [lalignD_ldecl h1] at h; cases h

/-- The storage of the object a declaration declares after its tags or with
alignment specifiers is of the type of the object, or a structure of a size that a
`ptrdiff_t` holds. -/
theorem lstoreTy_item {σ σ1 : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : ltagItem dm σ d = some (σ1, some (x, t, c, i))) :
    lstoreTy dm σ (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) d = ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i ∨
      ∃ tag sz al, lstoreTy dm σ (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) d = .composite .struct tag ∧
        sizeAlign dm σ1.tags (.composite .struct tag) = some (sz, al) ∧ (sz : Int) ≤ dm.maxValue (pdKind dm) := by
  unfold ltagItem at h
  split at h
  · cases h
  · exact .inl (by simp [lstoreTy, PEnv.oalign, lalign, isAl, isTagSpec])
  · split at h
    · rename_i σ2 d' hd
      obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨specs, ds, a, ss, x', t', c', i', ty, rfl, -, ha, rfl, -, -, hp, ht⟩ := lalignD_some hd
      rw [hr] at ht
      cases ht
      have hne : ∀ e, t ≠ .array e 0 := by
        rintro e rfl
        simp [PEnv.padTy, sizeAlign] at hp
      rw [ldim_ne i hne]
      have e : lstoreTy dm σ t (.decl specs ds) = ty := by simp [lstoreTy, ha, hp]
      rw [e]
      rcases PEnv.padTy_some hp with ⟨-, h1⟩ | ⟨E, sz, al, -, rfl, h1, h2, h3⟩
      · exact .inl h1
      · exact .inr ⟨_, sz, al, h1, by rw [← h1]; exact h2, h3⟩
    · cases h

theorem lstoreTy_size (hs : PSane dm) {σ σ1 : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : ltagItem dm σ d = some (σ1, some (x, t, c, i))) {E : TypeEnv}
    (hx : TExt σ1.tags E) (hpos : ∀ ci ∈ E, 0 < ci.size)
    (hok : ∀ sz a, sizeAlign dm E (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) = some (sz, a) →
      0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm)) :
    ∀ sz a, sizeAlign dm E (lstoreTy dm σ (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) d) = some (sz, a) →
      0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm) := by
  rcases lstoreTy_item h with e | ⟨tag, sz, al, e, h1, h2⟩
  · rw [e]; exact hok
  · rw [e]
    intro sz' a' h3
    have h4 := sizeAlign_ext hx _ h1
    rw [h3] at h4
    cases h4
    refine ⟨?_, h2⟩
    simp only [sizeAlign, Option.map_eq_some_iff] at h3
    obtain ⟨ci, hci, he⟩ := h3
    cases he
    exact hpos ci (List.mem_of_find?_eq_some hci)

theorem scopeD_item {σ σ1 : PEnv} {d : Ast.Decl} (h : ltagItem dm σ d = some (σ1, none)) :
    scopeD dm σ d = σ1 := by
  unfold scopeD
  split
  · rename_i hd; rw [ltagItem_ldecl hd] at h; cases h
  · rw [h]

theorem scopeD_itemO {σ σ1 : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : ltagItem dm σ d = some (σ1, some (x, t, c, i))) :
    scopeD dm σ d = σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default) := by
  unfold scopeD
  split
  · rename_i hd; rw [ltagItem_ldecl hd] at h; cases h
  · rw [h]

theorem scopeD_stat {σ σ1 : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : lstatDecl dm σ d = some (σ1, x, t, c, i)) :
    scopeD dm σ d =
      σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default) := by
  obtain ⟨d', h1, -⟩ := lstatDecl_some h
  obtain ⟨specs, ds, _, _, rfl, -⟩ := lstatTy_some h1
  have h2 : ltdefDecl dm σ (.decl (.storage "static" :: specs) ds) = none := by
    simp [ltdefDecl, ltdef]
  simp only [scopeD, ldecl_storage, ltagItem_storage, lenumDecl, h2, h]

/-- The types in scope after a declaration are those before it, and those
it defines. -/
theorem scopeD_ext (σ : PEnv) (d : Ast.Decl) : TExt σ.tags (scopeD dm σ d).tags := by
  unfold scopeD
  split
  · exact TExt.refl _
  split
  · rename_i h; exact (ltagItem_ext h : TExt σ.tags _)
  · rename_i h; exact ltagItem_ext h
  split
  · rename_i h
    obtain ⟨o, items, c, rfl, h1⟩ := lenumDecl_some h
    obtain ⟨f, rfl, -⟩ := lenumerators_some h1
    simpa using TExt.refl σ.tags
  split
  · rename_i h
    obtain ⟨x, t, c, -, rfl⟩ := ltdefDecl_some h
    exact TExt.refl _
  split
  · rename_i h
    obtain ⟨d', h1, -⟩ := lstatDecl_some h
    exact (lstatTy_ext h1 : TExt σ.tags _)
  split
  · exact TExt.refl _
  split
  · rcases h : σ.defBlock dm _ _ _ with _ | σ1
    · exact TExt.refl _
    · exact PEnv.defBlock_ext h
  · exact TExt.refl _

/-- A declaration `struct x;` or `union x;` declares its tag (§6.7.2.3p7). -/
theorem scopeD_suRef (σ : PEnv) (u : Bool) (x : String) :
    scopeD dm σ (.decl [.suRef u x] []) = σ.fwdTag (if u then .union else .struct) x := by
  simp only [scopeD, ldecl_nil, ltagItem]

/-- A definition of a type in a block declares its tag, or `tagOf none`,
there (§6.7.2.3p6, §6.2.1p4). -/
theorem PEnv.defBlock_here {σ σ1 : PEnv} {u : Bool} {o : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u o members = some σ1) :
    tagOf o ∈ σ1.here := by
  have key : ∀ {σ0 : PEnv} {x : String} {r : PEnv × List LMem}, x ∈ σ0.here →
      lfields dm true σ0 members = some r → x ∈ r.1.here :=
    fun hx hf => ((lfields_here (σ2 := _) (ms := _) hf).1 _ hx).1
  cases o with
  | some x =>
    simp only [PEnv.defBlock] at h
    split at h
    · rename_i hx
      obtain ⟨ms, c, -, -, h1⟩ := PEnv.defAgain_some h
      obtain ⟨-, -, E, -, rfl⟩ := PEnv.defineTag_some h1
      exact hx
    · simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · rename_i σ' ms hf
        obtain ⟨-, -, -, p, E, -, -, rfl⟩ := defCore_some h
        exact key (by simp [PEnv.openTag, tagOf]) hf
      · cases h
  | none =>
    simp only [PEnv.defBlock, ldefine, ↓reduceIte] at h
    split at h
    · rename_i σ' ms hf
      obtain ⟨-, -, -, p, E, -, -, rfl⟩ := defCore_some h
      exact key (by simp [PEnv.openTag, tagOf]) hf
    · cases h

/-- A declaration that defines a type declares what the declaration with
the type by its tag declares after the definition (§6.7.2.3p6, p9). -/
theorem scopeD_su {σ σ1 : PEnv} {u : Bool} {o : Option String} {members : List Ast.StructDecl}
    (h : σ.defBlock dm u o members = some σ1) (ds : List Ast.InitDeclarator) :
    scopeD dm σ (.decl [.su u o members] ds) = scopeD dm σ1 (.decl [.suRef u (tagOf o)] ds) := by
  have hl1 : ∀ (d : Ast.InitDeclarator) ds' ρ, lstatDecl dm ρ (.decl [.suRef u (tagOf o)] (d :: ds')) = none := by
    intros; simp [lstatDecl, lstatTy]
  have hl2 : ∀ ρ, lstatDecl dm ρ (.decl [.su u o members] ds) = none := by
    intros; simp [lstatDecl, lstatTy]
  cases ds with
  | nil =>
    rw [scopeD_suRef]
    have e : σ1.fwdTag (if u then .union else .struct) (tagOf o) = σ1 := by
      simp [PEnv.fwdTag, PEnv.defBlock_here h]
    rw [e]
    cases o <;> simp [scopeD, ldecl_nil, ltagItem, h, lenumDecl, ltdefDecl, ltdef, hl2, lextDecl]
  | cons d ds' =>
    unfold scopeD
    rw [ldecl_su]
    rw [show ltagItem dm σ1 (.decl [.suRef u (tagOf o)] (d :: ds')) = none by
      simp only [ltagItem, lalignD_none (specs := [.suRef u (tagOf o)]) rfl]]
    simp only [ltagItem, h]
    rcases ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.suRef u (tagOf o)] (d :: ds')) with _ | ⟨x, t, c, i⟩
    · simp [lenumDecl, ltdefDecl, ltdef, hl1, hl2, h, lextDecl]
    · rfl

/-- The scope after a declaration of an object, wherever the object is. -/
theorem scopeD_ldecl_sim {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, i)) (p : Pointer) :
    (scopeD dm σ d).Sim (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c p)) := by
  rw [scopeD_ldecl dm h]; exact (PEnv.Sim.refl σ).bind x rfl

theorem scopeD_stat_sim {σ σ1 : PEnv} {d : Ast.Decl} (h : lstatItem dm σ d = some σ1) :
    (scopeD dm σ d).Sim σ1 := by
  obtain ⟨σ2, x, t, c, i, p, h1, -, -, -, rfl⟩ := lstatItem_some h
  rw [scopeD_stat h1]; exact (PEnv.Sim.refl σ2.nextStat).bind x rfl

/-- The scope after a declaration of an object with `extern`. -/
theorem scopeD_extern {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    (h : lextDecl dm σ d = some (x, t, c)) : scopeD dm σ d = σ.bind x (.obj t c default) := by
  have h0 := h
  obtain ⟨specs, ds, rfl, -⟩ := lextDecl_some h
  simp [scopeD, ldecl_storage, ltagItem, lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy, h0]

theorem scopeD_extern_sim {σ σ1 : PEnv} {d : Ast.Decl} (h : lextItem dm σ d = some σ1) :
    (scopeD dm σ d).Sim σ1 := by
  obtain ⟨x, t, c, p, h1, -, -, -, rfl⟩ := lextItem_some h
  rw [scopeD_extern h1]; exact (PEnv.Sim.refl σ).bind x rfl

/-- The labels of the block items after a declaration of an object, with
the object wherever it is (`hasLI`). -/
theorem hasLI_ldecl {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, i)) (p : Pointer)
    (tg : Tgt) (rest : List Ast.BlockItem) :
    hasLI dm (scopeD dm σ d) tg rest =
      hasLI dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c p)) tg rest :=
  hasLI_sim tg (scopeD_ldecl_sim h p) rest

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
    simp only [tagsS]; exact (scopeD_ext σ.enter d).trans (tagsS_ext _ b)
  | σ, .expr _ | σ, .goto _ | σ, .continue | σ, .break | σ, .return _ => TExt.refl _

theorem tagsI_ext : ∀ (σ : PEnv) (items : List Ast.BlockItem), TExt σ.tags (tagsI dm σ items).tags
  | σ, [] => TExt.refl _
  | σ, .stmt _ s :: rest => by
    simp only [tagsI]; exact (tagsS_ext σ s).trans (tagsI_ext _ rest)
  | σ, .decl _ d :: rest => by
    simp only [tagsI]; exact (scopeD_ext σ d).trans (tagsI_ext _ rest)
end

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
  obtain ⟨o, items, c, rfl, h1⟩ := lenumDecl_some h
  funext y
  simp only [lenumDeclIds]
  by_cases hy : y ∈ lenumIds items
  · obtain ⟨v, hv⟩ := lenumerators_mem h1 y hy
    simp [PEnv.tds, hv, hy]
  · simp [PEnv.tds, lenumerators_other h1 y hy, hy]

theorem PEnv.bind_tds (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).tds = fun y => if y = x then (match d with | .tdef t c => some (t, c) | _ => none)
      else σ.tds y := by
  funext y
  by_cases hy : y = x
  · subst hy; simp only [PEnv.tds, PEnv.bind, ite_true]; cases d <;> rfl
  · simp only [PEnv.tds, PEnv.bind, hy, ite_false]

/-- The types of the objects of a block do not depend on where the objects
in scope are (`blockTys`). -/
theorem blockTys_sim : ∀ {σ τ : PEnv} (_ : σ.Sim τ) (items : List Ast.BlockItem),
    blockTys dm σ items = blockTys dm τ items
  | _, _, _, [] => rfl
  | σ, τ, h, .stmt _ s :: rest => by
    simp only [blockTys]; exact blockTys_sim (tagsS_sim h s) rest
  | σ, τ, h, .decl _ d :: rest => by
    have e1 : ltagItem dm σ d = (ltagItem dm τ d).map fun r => (σ.withTy r.1, r.2) := by
      rw [← ltagItem_withTy dm σ τ d h.ids, h.ty]
    have e2 : lstatDecl dm σ d = (lstatDecl dm τ d).map fun r => (σ.withTy r.1, r.2) := by
      rw [← lstatDecl_withTy dm σ τ d h.ids, h.ty]
    simp only [blockTys, lsizeT_sim h, h.stags, h.tds, h.tags, h.bits, PEnv.ecsIn_congr h.ecs]
    split
    · exact congrArg _ (blockTys_sim (h.bind _ rfl) rest)
    · rw [e1]
      rcases h1 : ltagItem dm τ d with _ | ⟨σ1, _ | ⟨x, t, c, i⟩⟩
      · simp only [Option.map_none]
        rcases lenumDecl_sim (dm := dm) h d with ⟨h2, h3⟩ | ⟨σ2, τ2, h2, h3, hS⟩
        · rw [h2, h3]
          simp only [ltdefDecl, ltdef_sim h]
          rcases ltdef dm τ d with _ | ⟨x, t, c⟩
          · simp only [Option.map_none]
            rw [e2]
            rcases h4 : lstatDecl dm τ d with _ | ⟨σ1, x, t, c, i⟩
            · simp only [Option.map_none, lextDecl_sim h]
              rcases lextDecl dm τ d with _ | ⟨x, t, c⟩
              · exact blockTys_sim h rest
              · exact blockTys_sim (h.bind x rfl) rest
            · have hS := h.ids.withTy_ids (lstatDecl_ids h4)
              have hS' : (σ.withTy σ1).nextStat.Sim σ1.nextStat := ⟨hS.ids, rfl⟩
              simp only [Option.map_some, PEnv.withTy_tags, PEnv.withTy_bits,
                PEnv.ecsIn_congr hS.ecs x]
              exact blockTys_sim (hS'.bind x rfl) rest
          · exact blockTys_sim (h.bind x rfl) rest
        · rw [h2, h3]; exact blockTys_sim hS rest
      · exact blockTys_sim (h.ids.withTy_ids (ltagItem_ids h1)) rest
      · have hS := h.ids.withTy_ids (ltagItem_ids h1)
        simp only [Option.map_some, PEnv.withTy_tags, PEnv.withTy_bits, PEnv.ecsIn_congr hS.ecs x, lstoreTy_sim h]
        exact congrArg _ (blockTys_sim (hS.bind x rfl) rest)

theorem PEnv.bind_sim (σ : PEnv) (x : String) (t : CType) (c : Qual) (p p' : Pointer) :
    (σ.bind x (.obj t c p)).Sim (σ.bind x (.obj t c p')) := (PEnv.Sim.refl σ).bind x rfl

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
      rw [scopeD_ldecl dm hd] at hx
      intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact ldeclOk_size hs ((tagsI_ext (σ.bind x _) rest).trans hx) hpos h.1.1
      · exact litemsOk_sizes hs hx hpos h.2 t' ht'
    · rename_i x t c e hd
      rw [hd]
      simp only [Bool.and_eq_true] at h
      rw [scopeD_ldecl dm hd] at hx
      intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact ldeclOk_size hs ((tagsI_ext (σ.bind x _) rest).trans hx) hpos h.1.1
      · exact litemsOk_sizes hs hx hpos h.2 t' ht'
    · rename_i hn
      rw [hn]
      simp only
      split at h
      · rename_i σ1 h1
        rw [scopeD_item h1] at hx; rw [h1]
        exact litemsOk_sizes hs hx hpos h
      · rename_i σ1 x t c h1
        rw [scopeD_itemO h1] at hx; rw [h1]
        simp only [Bool.and_eq_true] at h
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · have hx1 := (tagsI_ext (σ1.bind x _) rest).trans hx
          exact lstoreTy_size hs h1 hx1 hpos (ldeclOk_size hs hx1 hpos h.1.1)
        · exact litemsOk_sizes hs hx hpos h.2 t' ht'
      · rename_i σ1 x t c e h1
        rw [scopeD_itemO h1] at hx; rw [h1]
        simp only [Bool.and_eq_true] at h
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · have hx1 := (tagsI_ext (σ1.bind x _) rest).trans hx
          exact lstoreTy_size hs h1 hx1 hpos (ldeclOk_size hs hx1 hpos h.1.1)
        · exact litemsOk_sizes hs hx hpos h.2 t' ht'
      · rename_i h1
        rw [h1]
        split at h
        · rename_i σ1 he
          obtain ⟨o, items, c, rfl, h3⟩ := lenumDecl_some he
          rw [scopeD_enum dm h3] at hx
          intro t' ht'
          refine litemsOk_sizes hs hx hpos h t' ?_
          simpa only [he] using ht'
        · rename_i hn
          split at h
          · rename_i σ1 he
            obtain ⟨x, t, c, h3, rfl⟩ := ltdefDecl_some he
            rw [scopeD_tdef dm h3] at hx
            intro t' ht'
            refine litemsOk_sizes hs hx hpos h t' ?_
            simpa only [hn, he] using ht'
          · rename_i hn2
            split at h
            · rename_i σ1 he
              obtain ⟨σ2, x, t, c, i, p, h2, -, -, -, rfl⟩ := lstatItem_some he
              rw [scopeD_stat h2] at hx
              intro t' ht'
              simp only [hn, hn2, h2] at ht'
              have hS := σ2.nextStat.bind_sim x (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) c p default
              rw [← blockTys_sim hS] at ht'
              exact litemsOk_sizes hs (by rw [(tagsI_sim hS rest).tags]; exact hx) hpos h t' ht'
            · split at h
              · rename_i σ1 he
                obtain ⟨x, t, c, p, h2, -, -, -, rfl⟩ := lextItem_some he
                rw [scopeD_extern h2] at hx
                have h3 : lstatDecl dm σ d = none := by
                  obtain ⟨specs, ds, rfl, -⟩ := lextDecl_some h2
                  simp [lstatDecl, lstatTy]
                intro t' ht'
                simp only [hn, hn2, h2, h3] at ht'
                have hS := σ.bind_sim x t c p default
                rw [← blockTys_sim hS] at ht'
                exact litemsOk_sizes hs (by rw [(tagsI_sim hS rest).tags]; exact hx) hpos h t' ht'
              simp only [Bool.and_eq_true] at h
              obtain ⟨e, msg, -, -, rfl, -⟩ := lassertOk_some h.1
              rw [scopeD_assert] at hx
              intro t' ht'
              refine litemsOk_sizes hs hx hpos h.2 t' ?_
              simpa [lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy, lextDecl] using ht'

/-- **A definition of a structure or union type** (§6.7.2.1, §6.7.2.3p6):
the types of the elaborator after it, with the qualifiers of the members
it records, agree with those of the surface semantics after it. -/
theorem TyAg.define (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {k : CompositeKind}
    {c : String} {ms : List (String × CType × Qual)} (h : TyAg σ s) (hdm : s.dm = dm)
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
  refine ⟨ht, fun c' hc => ?_, hbf.trans h.bits,
    fun k' tg f hf' b hb m hm' => ?_, fun k' tg hb => ?_,
    ⟨hf.trans h.flex.1, h.flex.2.ext rfl hx (fun _ _ _ => rfl)⟩, fun k' tg f => ?_,
    fun tg c' hc => ?_, by rw [hn, h.cnt], ?_, fun d hd2 => ?_, fun c' hc m hm' => ?_,
    fun k' tg f hq' => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c' hc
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
      · simp
      · rename_i hc
        replace hc := Decidable.not_not.1 hc
        simp only [Option.none_or]
        rw [h.quals, hc]
        by_cases hcq : σ.cq k' tg f = {}
        · rw [hcq]
        · have := h.qdef k' tg f hcq
          rw [hfind] at this
          cases this
    · have : ¬(k' = k ∧ tg = c ∧ ((ms.lookup f).map fun x : CType × Qual => x.2).getD {} ≠ {}) :=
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

theorem implTag_pad (a n : Nat) : implTag (blockTag (padTag a) n) = false := by
  have h1 : (blockTag (padTag a) n).toList =
      ['.', 'a', 'l', 'i', 'g', 'n'] ++ ((toString a).toList ++ (".b".toList ++ (toString n).toList)) := by
    simp [blockTag, padTag, String.toList_append]
  unfold implTag
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨?_, fun e => ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [String.startsWith_string_iff, h1] at h
    revert h
    simp
  · rw [e] at h1
    revert h1
    simp

/-- **The storage of an object with an alignment specifier** (§6.7.5p6, `PEnv.padTy`):
the types of the elaborator with the structure that holds it are those of the
surface semantics with it. -/
theorem TyAg.pad {σ : PEnv} {s s' : Elab.St} {c : String} {t : CType} {a sz al : Nat} {E : TypeEnv}
    (h : TyAg σ s) (hdm : s.dm = dm) (hE : TypeEnv.define dm σ.tags (padDef c t a) = some E)
    (ht : sizeAlign dm σ.tags t = some (sz, al)) (hpos : 0 < sz) (himpl : implTag c = false)
    (hte : s'.tenv = E) (hq : s'.memberQuals = s.memberQuals)
    (hco : s'.composites = s.composites.push (padDef c t a)) (hf : s'.flex = s.flex) (hd' : s'.dm = s.dm)
    (hn : s'.tagCount = s.tagCount + 1) (hbf : s'.bitFields = s.bitFields) :
    TyAg { σ with tags := E, ntag := σ.ntag + 1 } s' := by
  have hx : TExt σ.tags E := define_ext hE
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hkind : ci.decl.kind = .struct := by rw [hci]; rfl
  have htag : ci.decl.tag = c := by rw [hci]; rfl
  have hmem : ci.decl.members = [{ name := "v", ty := t }] := by rw [hci]; rfl
  replace hfind : σ.tags.find? .struct c = none := hfind
  have hlay' : ∃ e, structOffsets dm σ.tags ci.decl.members 0 a = some (ci.offsets, e, ci.align) ∧
      ci.size = alignUp e ci.align := by
    rcases hlay with ⟨-, e, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨e, by rw [hmem]; exact h1, h2⟩
    · cases h1
  obtain ⟨e, hso, hsize⟩ := hlay'
  obtain ⟨l1, l2, l3, l4⟩ := structOffsets_lay _ _ _ _ _ _ hso
  have hszE : szE dm (ci :: σ.tags) t = szE dm σ.tags t := by simp [szE, ht, sizeAlign_ext hx _ ht]
  have hpos' : 0 < ci.size := by
    obtain ⟨o0, ho0⟩ : ∃ o0, (ci.decl.members.zip ci.offsets)[0]? = some ({ name := "v", ty := t }, o0) := by
      rw [hmem] at l1 ⊢
      cases hoff : ci.offsets with
      | nil => rw [hoff] at l1; simp at l1
      | cons o0 os => exact ⟨o0, by simp⟩
    have := (l3 0 _ ho0).2
    simp only [szE, ht, Option.elim_some] at this
    rw [hsize]
    exact Nat.lt_of_lt_of_le (by omega) (le_alignUp e ci.align)
  have hcomplete : ∀ ci' ∈ σ.tags, ∀ m ∈ ci'.decl.members, (sizeAlign dm σ.tags m.ty).isSome = true := by
    have := h.complete; rwa [← hdm]
  refine ⟨hte, fun c' hc => ?_, hbf.trans h.bits,
    fun k' tg f hf' b hb m hm' => ?_, fun k' tg hb => ?_,
    ⟨hf.trans h.flex.1, h.flex.2.ext rfl hx (fun _ _ _ => rfl)⟩, fun k' tg f => ?_,
    fun tg c' hc => ?_, by rw [hn, h.cnt], ?_, fun d hd2 => ?_, fun c' hc m hm' => ?_,
    fun k' tg f hq' => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c' hc
  · simp only [TypeEnv.find?, List.find?_cons] at hf'
    split at hf'
    · rename_i hkt
      simp only [Bool.and_eq_true, beq_iff_eq, hkind, htag] at hkt
      obtain ⟨rfl, rfl⟩ := hkt
      have hnone : (σ.bits.lookup (.struct, c)).isSome = false := by
        cases e : (σ.bits.lookup (.struct, c)).isSome
        · rfl
        · have := h.bitsIn _ _ e
          rw [hfind] at this
          cases this
      have hn' : σ.bits.lookup (.struct, c) = none := by simpa using hnone
      simp [hn'] at hb
    · exact h.bitsOk k' tg f hf' b hb m hm'
  · obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.bitsIn k' tg hb)
    rw [hx k' tg ci' hci']; rfl
  · rw [hq]; exact h.quals k' tg f
  · rw [hd', hdm]
    simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · cases hc
      refine ⟨l1, by rw [hmem]; simp, fun i j a' b ha hb hij => ?_⟩
      have hma : a'.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
      have := l4 i j a' b ha hb hij
      rw [hmem, List.mem_singleton] at hma
      rw [hma] at this ⊢
      rw [← hszE] at this
      exact this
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
    · rw [hmem, List.mem_singleton] at hm'
      rw [hm']
      simp [sizeAlign_ext hx _ ht]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hcomplete c' hc m hm')
      simp [sizeAlign_ext hx _ hr]
  · obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.qdef k' tg f hq')
    rw [hx k' tg ci' hci']; rfl

/-! ## Declarations with alignment specifiers in a block -/

/-- What a declaration with alignment specifiers declares (`lalignD`, §6.7.5). -/
theorem ltagItem_lalignD {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    ∃ r, ldecl (lsizeT dm σ1) σ1.stags σ1.tds d' = some r ∧ ltagItem dm σ d = some (σ1, some r) := by
  obtain ⟨specs, ds, a, ss, x, t, c, i, ty, rfl, hal, -, -, -, -, -, ht⟩ := lalignD_some h
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 ht
  exact ⟨r, hr, by rw [ltagItem_al hal, h]; simp only [hr, Option.map_some]⟩

/-- It declares what it declares without them, after its storage. -/
theorem scopeD_align {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    scopeD dm σ d = scopeD dm σ1 d' := by
  obtain ⟨⟨x, t, c, i⟩, h1, h2⟩ := ltagItem_lalignD h
  rw [scopeD_itemO h2, scopeD_ldecl dm h1]

end

end safecc.Front.Sem
