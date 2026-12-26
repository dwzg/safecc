-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabAlign
import Std.Data.String.ToNat

/-!
# The elaborator on member lists that define types

What a definition of a structure or union type of the fragment
(`ldefine`, §6.7.2.1, §6.7.2.3p6), at file scope or in a block, gives
the elaborator, member by member: the layout of its members (`lpack`,
`LPInv`), the `const` members the elaborator records (`OwnQ`, §6.7.3),
and what of the elaborator's state the definition changes (`TagFrame`).
`TyAgP` says that the elaborator's types agree with those of the
surface semantics inside the member lists of the definitions `P`, whose
types are not complete yet (§6.7.2.1p8), and a definition keeps it
(`TyAgP.close`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

theorem isRunMember_bf (n : Nat) : isRunMember s!".bf{n}" = true := by
  simp [isRunMember]
  show ['.', 'b', 'f'] <+: ['.', 'b', 'f'] ++ Nat.toDigits 10 n
  exact List.prefix_append _ _

/-- Two elements of a list whose images by `f` have no duplicates are
the same where they have the same image. -/
theorem nodup_filterMap_eq {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).Nodup → ∀ a ∈ l, ∀ b ∈ l, ∀ x, f a = some x → f b = some x → a = b
  | [], _, a, ha, _, _, _, _, _ => by cases ha
  | c :: l, hnd, a, ha, b, hb, x, hfa, hfb => by
    have key : ∀ d ∈ l, f c = some x → f d = some x → False := by
      intro d hd h1 h2
      simp only [List.filterMap_cons, h1, List.nodup_cons, List.mem_filterMap] at hnd
      exact hnd.1 ⟨d, hd, h2⟩
    have hnd' : (l.filterMap f).Nodup := by
      simp only [List.filterMap_cons] at hnd
      split at hnd
      · exact hnd
      · exact (List.nodup_cons.1 hnd).2
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (key b hb' hfa hfb).elim
    · exact (key a ha' hfb hfa).elim
    · exact nodup_filterMap_eq f l hnd' a ha' b hb' x hfa hfb

theorem plainsOf_nodup : ∀ (ms : List LMem), (ms.filterMap LMem.name?).Nodup →
    ((plainsOf ms).map (·.1)).Nodup
  | [], _ => by simp [plainsOf]
  | .plain x t c a :: ms, h => by
    simp only [List.filterMap_cons, LMem.name?, List.nodup_cons, List.mem_filterMap] at h
    simp only [plainsOf, List.filterMap_cons, List.map_cons, List.nodup_cons, List.mem_map,
      List.mem_filterMap] at h ⊢
    refine ⟨?_, plainsOf_nodup ms h.2⟩
    rintro ⟨⟨y, t', c'⟩, ⟨m, hm, hm'⟩, rfl⟩
    apply h.1
    refine ⟨m, hm, ?_⟩
    cases m <;> simp_all
  | .bits x k w c n :: ms, h => by
    have h' : (ms.filterMap LMem.name?).Nodup := by
      simp only [List.filterMap_cons, LMem.name?] at h
      split at h
      · exact h
      · exact (List.nodup_cons.1 h).2
    simpa [plainsOf] using plainsOf_nodup ms h'
  | .anon t c a :: ms, h => by
    simp only [List.filterMap_cons, LMem.name?] at h
    simpa [plainsOf] using plainsOf_nodup ms h
  | .flex x t c a :: ms, h => by
    simp only [List.filterMap_cons, LMem.name?, List.nodup_cons] at h
    simpa [plainsOf] using plainsOf_nodup ms h.2

theorem startsWith_dot (n : Nat) : (s!".{n}").startsWith "." = true := by
  simp
  exact List.prefix_append _ _

/-- What the members of the core type and the bit-fields of a layout
are: an ordinary member of the source, or a run of bit-fields, an array
of `unsigned char` of positive length, which no member of the source is
called; a named bit-field of the source. -/
def LPInv (l0 : List LMem) (p : LPack) : Prop :=
  (∀ m ∈ p.ms, (∃ c a, LMem.plain m.name m.ty c a ∈ l0) ∨
    (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len) ∨
    ((∃ q a, LMem.anon m.ty q a ∈ l0) ∧ m.name.startsWith "." = true)) ∧
  ∀ b ∈ p.bfs, ∃ k w q n, LMem.bits (some b.name) k w q n ∈ l0

theorem LPInv.close {l0 : List LMem} {p : LPack} (h : LPInv l0 p) (lim : Option Nat) :
    LPInv l0 (p.close lim) := by
  unfold LPack.close
  dsimp only
  split
  · split
    · exact h
    · refine ⟨fun m hm => ?_, h.2⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h.1 m hm
      · exact .inr (.inl ⟨isRunMember_bf _, _, by omega, rfl⟩)
  · exact h

theorem LPInv.pad {l0 : List LMem} {p : LPack} (h : LPInv l0 p) (al a : Nat) :
    LPInv l0 (p.pad al a) := by
  unfold LPack.pad
  split
  · rename_i hlt
    refine ⟨fun m hm => ?_, h.2⟩
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact h.1 m hm
    · exact .inr (.inl ⟨isRunMember_bf _, _, Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (le_alignUp _ _) hlt), rfl⟩)
  · exact h

/-- What `LPInv` says holds with a member of the source next. -/
theorem LPInv.add {l0 : List LMem} {p : LPack} (h : LPInv l0 p) (u : Bool) (sz al a : Nat)
    (m : Member) (cqs : List String) (hm : (∃ c a, LMem.plain m.name m.ty c a ∈ l0) ∨
      (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len) ∨
      ((∃ q a, LMem.anon m.ty q a ∈ l0) ∧ m.name.startsWith "." = true)) :
    LPInv l0 (p.add u sz al a m cqs) := by
  have key : ∀ (p' : LPack) (e : Nat), LPInv l0 p' → LPInv l0 { p' with
      ms := p'.ms ++ [m]
      cur := e
      start := none
      align := max p.align a
      cqs := cqs } := fun p' _ h' => ⟨fun m' hm' => by
    simp only [List.mem_append, List.mem_singleton] at hm'
    rcases hm' with hm' | rfl
    · exact h'.1 m' hm'
    · exact hm, h'.2⟩
  unfold LPack.add
  cases u
  · exact key _ _ ((h.close _).pad al a)
  · exact key _ _ (h.close _)

theorem lpack_inv {dm : DataModel} {E : TypeEnv} {u : Bool} {l0 : List LMem} :
    ∀ (l : List LMem) (p q : LPack), lpack dm E u p l = some q → (∀ m ∈ l, m ∈ l0) →
      LPInv l0 p → LPInv l0 q
  | [], p, q, h, _, hI => by simp only [lpack, Option.some.injEq] at h; subst h; exact hI
  | .plain x t c a :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    split at h
    · exact lpack_inv l _ q h (fun m hm => hl m (List.mem_cons_of_mem _ hm))
        (hI.add _ _ _ _ _ _ (.inl ⟨c, a, hl _ List.mem_cons_self⟩))
    · cases h
  | .anon t c a :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    split at h
    · exact lpack_inv l _ q h (fun m hm => hl m (List.mem_cons_of_mem _ hm))
        (hI.add _ _ _ _ _ _ (.inr (.inr ⟨⟨c, a, hl _ List.mem_cons_self⟩, startsWith_dot _⟩)))
    · cases h
  | .flex x t c a :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    split at h
    · exact lpack_inv l _ q h (fun m hm => hl m (List.mem_cons_of_mem _ hm)) ⟨hI.1, hI.2⟩
    · cases h
  | .bits x k w c n :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    have hl' : ∀ m ∈ l, m ∈ l0 := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    split at h
    · split at h
      · exact lpack_inv l _ q h hl' hI
      · rcases x with _ | y
        · cases h
        · refine lpack_inv l _ q h hl' ⟨fun m hm => ?_, fun b hb => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact hI.1 m hm
            · exact .inr (.inl ⟨isRunMember_bf _, _, by omega, rfl⟩)
          · simp only [List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact hI.2 b hb
            · exact ⟨k, w, c, n, hl _ List.mem_cons_self⟩
    split at h
    · split at h
      · refine lpack_inv l _ q h hl' ⟨fun m hm => ?_, hI.2⟩
        dsimp only at hm
        repeat' split at hm
        all_goals first
          | exact hI.1 m hm
          | (simp only [List.mem_append, List.mem_singleton] at hm
             rcases hm with hm | rfl
             · exact hI.1 m hm
             · exact .inr (.inl ⟨isRunMember_bf _, _, by assumption, rfl⟩))
      · exact lpack_inv l _ q h hl' ⟨hI.1, hI.2⟩
    · refine lpack_inv l _ q h hl' ⟨?_, ?_⟩
      · rcases x with _ | y <;> exact hI.1
      · rcases x with _ | y
        · exact hI.2
        · intro b hb
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hI.2 b hb
          · exact ⟨k, w, c, n, hl _ List.mem_cons_self⟩

theorem LPInv.final {l0 : List LMem} {p : LPack} (h : LPInv l0 p) :
    ∀ m ∈ p.final, (∃ c a, LMem.plain m.name m.ty c a ∈ l0) ∨
      (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len) ∨
    ((∃ q a, LMem.anon m.ty q a ∈ l0) ∧ m.name.startsWith "." = true) := by
  intro m hm
  unfold LPack.final at hm
  dsimp only at hm
  repeat' split at hm
  all_goals first
    | exact h.1 m hm
    | (simp only [List.mem_append, List.mem_singleton] at hm
       rcases hm with hm | rfl
       · exact h.1 m hm
       · exact .inr (.inl ⟨isRunMember_bf _, _, by assumption, rfl⟩))

/-- The flexible array member of a layout is one of the member
declarations, or the one before. -/
theorem lpack_flex {dm : DataModel} {E : TypeEnv} {u : Bool} :
    ∀ (l : List LMem) (p q : LPack), lpack dm E u p l = some q →
      q.flex = p.flex ∨ ∃ x t c a, q.flex = some (x, t, c) ∧ LMem.flex x t c a ∈ l
  | [], p, q, h => by simp only [lpack, Option.some.injEq] at h; subst h; exact .inl rfl
  | .plain x t c a :: l, p, q, h => by
    simp only [lpack] at h
    split at h
    · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
      · left; rw [e, LPack.add_flex]
      · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
    · cases h
  | .anon t c a :: l, p, q, h => by
    simp only [lpack] at h
    split at h
    · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
      · left; rw [e, LPack.add_flex]
      · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
    · cases h
  | .bits x k w c n :: l, p, q, h => by
    simp only [lpack] at h
    split at h
    · split at h
      · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
        · exact .inl e
        · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
      · rcases x with _ | y
        · cases h
        · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
          · exact .inl e
          · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
    split at h
    · split at h <;>
      · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
        · exact .inl e
        · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
    · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
      · left; rw [e]; rcases x with _ | y <;> rfl
      · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
  | .flex x t c a :: l, p, q, h => by
    simp only [lpack] at h
    split at h
    · rcases lpack_flex l _ q h with e | ⟨x', t', c', a', e, hm⟩
      · exact .inr ⟨x, t, c, a, e, List.mem_cons_self⟩
      · exact .inr ⟨x', t', c', a', e, List.mem_cons_of_mem _ hm⟩
    · cases h

/-- **The flexible array member of a new type** (§6.7.2.1p18): after
the definition of a type with the members `ms`, its flexible array
member, if any, has a name that no member of the core type and no
bit-field has, and those of the types before stay as `PEnv.FlexOk`
says. -/
theorem PEnv.FlexOk.define {dm : DataModel} {σL : PEnv} {K : CompositeKind} {c : String}
    {ms : List LMem} {p : LPack} {E : TypeEnv} {u : Bool}
    (h : σL.FlexOk) (hfc : ∀ k', σL.tags.find? k' c = none) (hbn : ∀ k', σL.bits.lookup (k', c) = none)
    (hms : ∀ m ∈ ms, lmemOk dm σL.tags m = true) (hnd : (ms.filterMap LMem.name?).Nodup)
    (hp : lpack dm σL.tags u {} ms = some p)
    (hE : TypeEnv.define dm σL.tags { kind := K, tag := c, members := p.final, align := p.align } =
      some E)
    (ST : String → Option (CompositeKind × String)) (CQ : CompositeKind → String → String → Qual) :
    PEnv.FlexOk { σL with
      tags := E
      stags := ST
      cq := CQ
      bits := if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits
      flex := flexEntry dm σL.tags K c p ++ σL.flex } := by
  have hx : TExt σL.tags E := define_ext hE
  obtain ⟨ci, rfl, hci, -, -⟩ := define_cons hE
  have hcm : ci.decl.members = p.final := by rw [hci]
  have hinv := lpack_inv ms {} p hp (fun _ h => h) ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hfK : ∀ k', σL.flex.lookup (k', c) = none := by
    intro k'
    cases e : σL.flex.lookup (k', c) with
    | none => rfl
    | some r =>
      obtain ⟨ci', hci', -⟩ := h k' c r.1 r.2 e
      rw [hfc k'] at hci'; cases hci'
  have hbk : ∀ k' tg, (σL.tags.find? k' tg).isSome = true →
      (if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits).lookup (k', tg) =
        σL.bits.lookup (k', tg) := by
    intro k' tg hs
    split
    · rfl
    · have : ((k', tg) == (K, c)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
        intro _ e; subst e; rw [hfc k'] at hs; cases hs
      simp [List.lookup_cons, this]
  have hold : PEnv.FlexOk { σL with
      tags := ci :: σL.tags
      stags := ST
      cq := CQ
      bits := if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits } :=
    h.ext rfl hx hbk
  intro k tag x r hx'
  simp only [List.lookup_append] at hx'
  rcases hpf : p.flex with _ | ⟨x0, t0, q0⟩
  · simp only [flexEntry, hpf, List.lookup_nil, Option.none_or] at hx'
    exact hold k tag x r hx'
  · simp only [flexEntry, hpf, List.lookup_cons, List.lookup_nil] at hx'
    by_cases hkt : (k, tag) = (K, c)
    · simp only [hkt, beq_self_eq_true, Option.some_or, Option.some.injEq, Prod.mk.injEq] at hx'
      have hxe : x0 = x := hx'.1
      subst hxe
      obtain ⟨hk, htg⟩ := Prod.mk.inj hkt
      rw [hk, htg]
      obtain ⟨a0, hmem⟩ : ∃ a0, LMem.flex x0 t0 q0 a0 ∈ ms := by
        rcases lpack_flex ms {} p hp with e | ⟨x', t', c', a', e, hm⟩
        · rw [hpf] at e; cases e
        · rw [hpf] at e
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨_, hm⟩
      have hok := hms _ hmem
      simp only [lmemOk, Bool.and_eq_true] at hok
      have hbK : σL.bits.lookup (K, c) = none := hbn K
      refine ⟨ci, ?_, fun m hm e => ?_, fun b hb e => ?_⟩
      · simp [TypeEnv.find?, hci]
      · rw [hcm] at hm
        rcases hinv.final m hm with ⟨c', _, hc'⟩ | ⟨hr, -⟩ | ⟨-, hd⟩
        · have := nodup_filterMap_eq LMem.name? ms hnd _ hc' _ hmem m.name rfl
            (by simp [LMem.name?, e])
          cases this
        · rw [e] at hr; simp [hr] at hok
        · rw [e] at hd; simp [hd] at hok
      · simp only at hb
        have hb' : b ∈ p.bfs := by
          split at hb
          · simp [hbK] at hb
          · simpa using hb
        obtain ⟨kb, wb, qb, nb, hbm⟩ := hinv.2 b hb'
        have := nodup_filterMap_eq LMem.name? ms hnd _ hbm _ hmem b.name rfl
          (by simp [LMem.name?, e])
        cases this
    · have : ((k, tag) == (K, c)) = false := by simpa using hkt
      simp only [this, Option.none_or] at hx'
      exact hold k tag x r hx'

/-- A structure or union specifier with a member list and the tag `x`
is not accepted where `x` is the tag of an enumeration in the current
scope (§6.7.2.3p2). -/
theorem structCore_notEnum {K : CompositeKind} {x : String} {s S0 : Elab.St} {c : String}
    {ti : TagInfo} (h : structCore K (some x) s = .ok (c, S0))
    (hx : s.tags.head?.bind (·.lookup x) = some ti) : ti.isEnum = false := by
  simp only [structCore, bind, StateT.bind, Except.bind, lookupTagHere, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [hx] at h
  split at h
  · exact absurd h err_bind_ok
  · rename_i hc
    simp only [Bool.or_eq_true, not_or] at hc
    simpa using hc.1

/-- The state `s'` differs from `s` at most in what the elaborator has
of the structure, union and enumeration tags and types (with their
flexible array members, §6.7.2.1p18). -/
def TagFrame (s s' : Elab.St) : Prop :=
  s' = { s with coreTags := s'.coreTags, tagSrc := s'.tagSrc, tagNext := s'.tagNext,
                tagCount := s'.tagCount, tags := s'.tags, memberQuals := s'.memberQuals,
                tenv := s'.tenv, composites := s'.composites, bitFields := s'.bitFields,
                flex := s'.flex }

theorem TagFrame.refl (s : Elab.St) : TagFrame s s := rfl

theorem TagFrame.trans {s1 s2 s3 : Elab.St} (h1 : TagFrame s1 s2) (h2 : TagFrame s2 s3) :
    TagFrame s1 s3 := by
  unfold TagFrame at *
  rw [h2]
  conv => lhs; rw [h1]

theorem TagFrame.dm {s s' : Elab.St} (h : TagFrame s s') : s'.dm = s.dm := by rw [h]
theorem TagFrame.ids {s s' : Elab.St} (h : TagFrame s s') : s'.ids = s.ids := by rw [h]

theorem blockTag_inj {x : String} {i j : Nat} (h : blockTag x i = blockTag x j) : i = j := by
  unfold blockTag at h
  have h2 := congrArg String.toList h
  simp only [String.toList_append] at h2
  have h3 : (toString i).toList = (toString j).toList := by simpa using h2
  exact Nat.repr_injective (String.ext h3)

theorem lfields_split {dm : DataModel} {blk : Bool} {σ0 σk σL : PEnv}
    {pre rest : List Ast.StructDecl} {x : Ast.StructDecl} {pms ms : List LMem}
    (h : lfields dm blk σ0 (pre ++ x :: rest) = some (σL, ms))
    (hp : lfields dm blk σ0 pre = some (σk, pms)) :
    ∃ σk1 m rms, lfstep dm blk σk x = some (σk1, m) ∧ lfields dm blk σk1 rest = some (σL, rms) ∧
      ms = pms ++ m :: rms := by
  rw [lfields_append, hp, Option.bind_some, lfields_cons_eq] at h
  obtain ⟨⟨σ2, ms2⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨⟨σk1, m⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨⟨σ3, rms⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h4
  simp only [Prod.mk.injEq] at h6
  obtain ⟨rfl, rfl⟩ := h6
  exact ⟨σk1, m, rms, h3, h5, rfl⟩

theorem lfields_snoc {dm : DataModel} {blk : Bool} {σ0 σk σk1 : PEnv}
    {pre : List Ast.StructDecl} {x : Ast.StructDecl} {pms : List LMem} {m : LMem}
    (hp : lfields dm blk σ0 pre = some (σk, pms)) (hx : lfstep dm blk σk x = some (σk1, m)) :
    lfields dm blk σ0 (pre ++ [x]) = some (σk1, pms ++ [m]) := by
  rw [lfields_append, hp, Option.bind_some, lfields_cons_eq, hx]
  simp [lfields]

theorem lfield_memSpecs {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {d : Ast.StructDecl} {m : LMem}
    (h : lfield al sz st td d = some m) :
    ∃ specs ds t0 c0, d = .field specs ds ∧ MemSpecs st td specs t0 c0 := by
  cases m with
  | plain x t c a =>
    obtain ⟨specs, dr, rfl, hdr, -⟩ := lfield_plain h
    obtain ⟨t0, c0, hb, -⟩ := lmdeclr_elab hdr
    exact ⟨_, _, _, _, rfl, hb⟩
  | bits x k w q =>
    obtain ⟨specs, dd, we, wi, we', rfl, hb, -⟩ := lfield_bits h
    exact ⟨_, _, _, _, rfl, .inr hb⟩
  | anon t q a =>
    obtain ⟨specs, r, k, c, rfl, -, -, hb, -⟩ := lfield_anon h
    exact ⟨_, _, _, _, rfl, .inr hb⟩
  | flex x t c a =>
    obtain ⟨specs, dr, rfl, hdr, -⟩ := lfield_flex h
    obtain ⟨t0, c0, hb, -⟩ := lmdeclr_elab hdr
    exact ⟨_, _, _, _, rfl, hb⟩

/-- A member declaration of the fragment in a block (`LMem.inBlock`) has
specifiers of `lbaseP`. -/
theorem lfield_lbaseP {sz : Ast.Expr → Option Int} {dm : DataModel} {E : TypeEnv} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {d : Ast.StructDecl} {m : LMem}
    (h : lfield al sz st td d = some m) (_ : lmemOk dm E m = true) (hin : m.inBlock = true) :
    ∃ specs ds ps t0 c0, d = .field specs ds ∧ lbaseP st td specs ps = some (t0, c0) := by
  have hl : ∀ {specs t c}, lbase st td specs = some (t, c) → lbaseP st td specs [] = some (t, c) := by
    intro specs t c h
    simp [lbaseP, h]
  cases m with
  | plain x t c a =>
    obtain ⟨specs, dr, rfl, hdr, -⟩ := lfield_plain h
    unfold lmdeclr at hdr
    split at hdr
    · rename_i hr
      obtain ⟨ps, ⟨t0, c0⟩, hb⟩ := ldeclr_lbaseP hr
      exact ⟨_, _, _, _, _, rfl, hb⟩
    split at hdr
    · rename_i tc0 ptrs dd hb _
      obtain ⟨t0, c0⟩ := tc0
      split at hdr
      · obtain ⟨⟨y, t'⟩, hdd, he⟩ := Option.map_eq_some_iff.1 hdr
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨_, _, _, _, _, rfl, hl hb⟩
      · cases hdr
    · cases hdr
  | bits x k w q =>
    obtain ⟨specs, dd, we, wi, we', rfl, hb, -⟩ := lfield_bits h
    exact ⟨_, _, _, _, _, rfl, hl hb⟩
  | anon t q a =>
    obtain ⟨specs, r, k, c, rfl, -, -, hb, -⟩ := lfield_anon h
    exact ⟨_, _, _, _, _, rfl, hl hb⟩
  | flex x t c a =>
    simp [LMem.inBlock] at hin

theorem incPtr_size {dm : DataModel} (hs : PSane dm) (E : TypeEnv) :
    ∀ t, incPtr t = true → ∃ a, sizeAlign dm E t = some (szOf dm E t, a) ∧ 0 < szOf dm E t
  | .pointer _ _, _ => ⟨dm.sizeofPointer, rfl, hs.ptr⟩
  | .array t n, h => by
    simp only [incPtr, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨a, ha, hp⟩ := incPtr_size hs E t h.2
    have e2 : szOf dm E (.array t n) = n * szOf dm E t := by
      show ((sizeAlign dm E (.array t n)).map (·.1)).getD 0 = _
      rw [sizeAlign]; simp only [ha, h.1, ite_false]; rfl
    refine ⟨a, ?_, ?_⟩
    · rw [e2, sizeAlign]; simp only [h.1, ite_false, ha]
    · rw [e2]; exact Nat.mul_pos (Nat.pos_of_ne_zero h.1) hp
  | .void, h | .int _, h | .float _, h | .function .., h | .composite .., h => by
    simp [incPtr] at h

/-- A type of a member of the fragment is complete, of a positive size. -/
theorem memTy_size {dm : DataModel} (hs : PSane dm) (E : TypeEnv) (hpos : ∀ ci ∈ E, 0 < ci.size)
    (t : CType) (h : memTy E t = true) :
    ∃ a, sizeAlign dm E t = some (szOf dm E t, a) ∧ 0 < szOf dm E t := by
  simp only [memTy, Bool.or_eq_true] at h
  rcases h with h | h
  · exact objTy_size hs E hpos t h
  · exact incPtr_size hs E t h

theorem plainsOf_lookup_none {pms : List LMem} {y : String}
    (h : ((pms.filterMap LMem.name?).reverse.contains y) = false) : (plainsOf pms).lookup y = none := by
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not] at h
  induction pms with
  | nil => rfl
  | cons a pms ih =>
    cases a with
    | plain x t c a =>
      have hxy : x ≠ y := fun e => h (by simp [LMem.name?, e])
      have : (y == x) = false := by simpa using Ne.symm hxy
      simp only [plainsOf, List.filterMap_cons, List.lookup_cons, this] at ih ⊢
      exact ih (fun h' => h (by simp only [List.filterMap_cons, LMem.name?]; exact List.mem_cons_of_mem _ h'))
    | bits x k w q =>
      simp only [plainsOf, List.filterMap_cons] at ih ⊢
      refine ih (fun h' => h ?_)
      simp only [List.filterMap_cons, LMem.name?]
      cases x <;> simp [h']
    | anon t q a =>
      simp only [plainsOf, List.filterMap_cons] at ih ⊢
      exact ih (fun h' => h (by simpa [LMem.name?] using h'))
    | flex x t c a =>
      simp only [plainsOf, List.filterMap_cons] at ih ⊢
      exact ih (fun h' => h (by simp only [List.filterMap_cons, LMem.name?]; exact List.mem_cons_of_mem _ h'))

/-- A name of the implementation's, of a member of the core type that holds
bit-fields or is an anonymous structure or union: no member of the source
has it (`lmemOk`). -/
def ImplMem (x : String) : Prop := isRunMember x = true ∨ x.startsWith "." = true

/-- The names of `LPack.cqs` are the implementation's or those of members. -/
theorem lpack_cqs {dm : DataModel} {E : TypeEnv} {u : Bool} :
    ∀ (l : List LMem) (p q : LPack), lpack dm E u p l = some q → ∀ y ∈ q.cqs,
      y ∈ p.cqs ∨ ImplMem y ∨ y ∈ l.filterMap LMem.name?
  | [], p, q, h, y, hy => by simp only [lpack, Option.some.injEq] at h; subst h; exact .inl hy
  | .plain x t c a :: l, p, q, h, y, hy => by
    simp only [lpack] at h
    split at h
    · rcases lpack_cqs l _ q h y hy with e | e | e
      · refine .inl ?_
        unfold LPack.add at e
        split at e <;> exact e
      · exact .inr (.inl e)
      · exact .inr (.inr (by simp [LMem.name?, e]))
    · cases h
  | .anon t c a :: l, p, q, h, y, hy => by
    simp only [lpack] at h
    split at h
    · rcases lpack_cqs l _ q h y hy with e | e | e
      · have e' : y ∈ (if c then s!".{p.ms.length}" :: p.cqs else p.cqs) := by
          unfold LPack.add at e
          split at e <;> exact e
        split at e'
        · rcases List.mem_cons.1 e' with rfl | e'
          · exact .inr (.inl (.inr (startsWith_dot _)))
          · exact .inl e'
        · exact .inl e'
      · exact .inr (.inl e)
      · exact .inr (.inr (by simpa [LMem.name?] using e))
    · cases h
  | .flex x t c a :: l, p, q, h, y, hy => by
    simp only [lpack] at h
    split at h
    · rcases lpack_cqs l _ q h y hy with e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (by simp [LMem.name?, e]))
    · cases h
  | .bits x k w c n :: l, p, q, h, y, hy => by
    have hn : y ∈ l.filterMap LMem.name? → y ∈ (LMem.bits x k w c n :: l).filterMap LMem.name? := by
      intro e
      simp only [List.filterMap_cons]
      split
      · exact e
      · exact List.mem_cons_of_mem _ e
    have key : ∀ z, x = some z → y ∈ (if c.const then z :: s!".bf{p.runs}" :: p.cqs else p.cqs) →
        y ∈ p.cqs ∨ ImplMem y ∨ y ∈ (LMem.bits x k w c n :: l).filterMap LMem.name? := by
      rintro z rfl e
      split at e
      · simp only [List.mem_cons] at e
        rcases e with rfl | rfl | e
        · exact .inr (.inr (by simp [LMem.name?]))
        · exact .inr (.inl (.inl (isRunMember_bf _)))
        · exact .inl e
      · exact .inl e
    simp only [lpack] at h
    split at h
    · split at h
      · rcases lpack_cqs l _ q h y hy with e | e | e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (hn e))
      · rcases x with _ | z
        · cases h
        · rcases lpack_cqs l _ q h y hy with e | e | e
          · exact key z rfl e
          · exact .inr (.inl e)
          · exact .inr (.inr (hn e))
    split at h
    · split at h <;>
      · rcases lpack_cqs l _ q h y hy with e | e | e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (hn e))
    · rcases x with _ | z
      · rcases lpack_cqs l _ q h y hy with e | e | e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (hn e))
      · rcases lpack_cqs l _ q h y hy with e | e | e
        · exact key z rfl e
        · exact .inr (.inl e)
        · exact .inr (.inr (hn e))

/-- A name of the implementation's is not that of an ordinary member. -/
theorem plainsOf_impl_none {dm : DataModel} {E : TypeEnv} {pms : List LMem} {y : String}
    (hok : ∀ m ∈ pms, lmemOk dm E m = true) (hy : ImplMem y) : (plainsOf pms).lookup y = none := by
  cases e : (plainsOf pms).lookup y with
  | none => rfl
  | some v =>
    exfalso
    have hm := lookup_memP e
    simp only [plainsOf, List.mem_filterMap] at hm
    obtain ⟨m, hm, he⟩ := hm
    have := hok m hm
    cases m <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simp only [lmemOk, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases hy with hy | hy
    · rw [this.1.1.2] at hy; cases hy
    · rw [this.1.2] at hy; cases hy

/-- A name that neither the implementation gives nor a member before has is none of `LPack.cqs`. -/
theorem cqs_none {dm : DataModel} {E : TypeEnv} {u : Bool} {pms : List LMem} {q : LPack} {y : String}
    (hq : lpack dm E u {} pms = some q) (hi : ¬ ImplMem y)
    (hn : ((pms.filterMap LMem.name?).reverse.contains y) = false) : q.cqs.contains y = false := by
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not] at hn ⊢
  intro hy
  rcases lpack_cqs pms {} q hq y hy with e | e | e
  · cases e
  · exact hi e
  · exact hn e

/-- The name of a bit-field of the fragment is none of the implementation's. -/
theorem lmemOk_bits {dm : DataModel} {E : TypeEnv} {x : String} {k : IntKind} {w : Nat} {q : Qual} {n : Bool}
    (h : lmemOk dm E (.bits (some x) k w q n) = true) : ¬ ImplMem x := by
  simp only [lmemOk, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at h
  rintro (e | e)
  · rw [h.2.1.2] at e; cases e
  · rw [h.2.2] at e; cases e

/-- An ordinary member has no name of `LPack.cqs`, of the members before. -/
theorem cqs_contains {dm : DataModel} {E E' : TypeEnv} {u : Bool} {pms : List LMem} {q : LPack}
    {y : String} {t : CType} {c : Qual} {a : Nat} (hq : lpack dm E u {} pms = some q)
    (hok : lmemOk dm E' (.plain y t c a) = true)
    (hn : ((pms.filterMap LMem.name?).reverse.contains y) = false) : q.cqs.contains y = false := by
  simp only [lmemOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not] at hn ⊢
  intro hy
  rcases lpack_cqs pms {} q hq y hy with e | (e | e) | e
  · cases e
  · rw [hok.1.1.2] at e; cases e
  · rw [hok.1.2] at e; cases e
  · exact hn e

/-- The qualified members the elaborator has recorded for the type of core
tag `c` it is defining (§6.7.3) are those of the members so far: the
ordinary ones, the `const` ones of the names `cqs` (`LPack.cqs`), and the `volatile`
bit-fields (`volBits`). -/
def OwnQ (mq : List ((CompositeKind × String × String) × Bool × Bool)) (K : CompositeKind) (c : String)
    (pms : List LMem) (cqs : List String) : Prop :=
  ∀ k' f, (mq.lookup (k', c, f)).getD (false, false) =
    if k' = K then
      ((((plainsOf pms).lookup f).map (·.2.const)).getD false || cqs.contains f,
        (((plainsOf pms).lookup f).map (·.2.volatile)).getD false || (volBits pms).contains f)
    else (false, false)

theorem volBits_snoc (pms : List LMem) (m : LMem) : volBits (pms ++ [m]) = volBits pms ++ volBits [m] := by
  simp [volBits]

/-- A name that no member has is not that of a `volatile` bit-field. -/
theorem volBits_contains {pms : List LMem} {y : String}
    (h : ((pms.filterMap LMem.name?).reverse.contains y) = false) : (volBits pms).contains y = false := by
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not] at h ⊢
  intro hy
  apply h
  simp only [volBits, List.mem_filterMap] at hy ⊢
  obtain ⟨m, hm, he⟩ := hy
  refine ⟨m, hm, ?_⟩
  cases m <;> simp only [reduceCtorEq] at he
  split at he
  · exact he
  · cases he

/-- Nor is a name of the implementation's. -/
theorem volBits_impl {dm : DataModel} {E : TypeEnv} {pms : List LMem} {y : String}
    (hok : ∀ m ∈ pms, lmemOk dm E m = true) (hy : ImplMem y) : (volBits pms).contains y = false := by
  simp only [List.contains_eq_mem, decide_eq_false_iff_not]
  intro h
  simp only [volBits, List.mem_filterMap] at h
  obtain ⟨m, hm, he⟩ := h
  have := hok m hm
  cases m <;> simp only [reduceCtorEq] at he
  split at he
  · subst he
    simp only [lmemOk, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases hy with hy | hy
    · rw [this.2.1.2] at hy; cases hy
    · rw [this.2.2] at hy; cases hy
  · cases he

theorem OwnQ.plain {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K : CompositeKind}
    {c : String} {pms : List LMem} {cqs : List String} (h : OwnQ mq K c pms cqs) {y : String}
    {ty : CType} (cq : Qual) (al : Nat) (hy : (plainsOf pms).lookup y = none)
    (hyc : cqs.contains y = false) (hyv : (volBits pms).contains y = false) :
    OwnQ (if cq.const || cq.volatile then ((K, c, y), cq.const, cq.volatile) :: mq else mq) K c
      (pms ++ [.plain y ty cq al]) cqs := by
  intro k' f
  rw [plainsOf_snoc_plain, lookup_append', volBits_snoc, show volBits [.plain y ty cq al] = [] from rfl,
    List.append_nil]
  by_cases e : k' = K ∧ f = y
  · obtain ⟨rfl, rfl⟩ := e
    have h0 := h k' f
    simp only [hy, hyc, hyv, ↓reduceIte, Option.map_none, Option.getD_none, Bool.or_false] at h0
    split
    · simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some, ↓reduceIte, hy, Option.none_or,
        Option.map_some, hyc, hyv, Bool.or_false]
    · rename_i hq
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hq
      simp only [h0, ↓reduceIte, hy, Option.none_or, List.lookup_cons, beq_self_eq_true,
        Option.map_some, Option.getD_some, hyc, hyv, hq.1, hq.2, Bool.or_false]
  · have h2 : (k' = K → ([(y, ty, cq)] : List (String × CType × Qual)).lookup f = none) := by
      intro hk
      have : (f == y) = false := by simpa using fun e' => e ⟨hk, e'⟩
      simp [List.lookup_cons, this]
    have h3 : ((k', c, f) == (K, c, y)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, true_and]
      exact e
    have hl : (if cq.const || cq.volatile then ((K, c, y), cq.const, cq.volatile) :: mq else mq).lookup
        (k', c, f) = mq.lookup (k', c, f) := by
      split
      · simp only [List.lookup_cons, h3]
      · rfl
    rw [hl, h k' f]
    by_cases hk : k' = K
    · rw [h2 hk, Option.or_none]
    · simp [hk]

/-- What the elaborator records for a member declaration that is no ordinary
member and declares the names `ns`, of the source or of the core type,
`const`-qualified. -/
theorem OwnQ.names {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K : CompositeKind}
    {c : String} {pms : List LMem} {cqs : List String} (h : OwnQ mq K c pms cqs) {m : LMem}
    (hm : plainsOf (pms ++ [m]) = plainsOf pms) (hv : volBits [m] = []) (ns : List String)
    (hns : ∀ x ∈ ns, (plainsOf pms).lookup x = none ∧ (volBits pms).contains x = false) :
    OwnQ (ns.map (fun x => ((K, c, x), true, false)) ++ mq) K c (pms ++ [m]) (ns ++ cqs) := by
  intro k' f
  rw [hm, volBits_snoc, hv, List.append_nil]
  induction ns with
  | nil => exact h k' f
  | cons x ns ih =>
    simp only [List.map_cons, List.cons_append, List.lookup_cons, List.contains_cons]
    by_cases e : k' = K ∧ f = x
    · obtain ⟨rfl, rfl⟩ := e
      have := hns f List.mem_cons_self
      simp [this.1, show f ∉ volBits pms by simpa using this.2]
    · have ih := ih fun x hx => hns x (List.mem_cons_of_mem _ hx)
      have h3 : ((k', c, f) == (K, c, x)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, true_and]
        exact e
      simp only [h3, ih]
      by_cases hk : k' = K
      · have : (f == x) = false := by simpa using fun e' => e ⟨hk, e'⟩
        simp [hk, this]
      · simp [hk]

/-- A bit-field without a name declares none. -/
theorem volBits_none (k : IntKind) (w : Nat) (q : Qual) (n : Bool) : volBits [.bits none k w q n] = [] := by
  obtain ⟨c, v⟩ := q
  cases v <;> rfl

/-- What the elaborator records for a `volatile` bit-field `x`, whose bits are in the member `r` of the core
type. -/
theorem OwnQ.volBit {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K : CompositeKind}
    {c : String} {pms : List LMem} {cqs : List String} (h : OwnQ mq K c pms cqs) {x r : String} {k : IntKind} {w : Nat}
    {q : Qual} {n : Bool} (hv : q.volatile = true) (hxr : r ≠ x)
    (hx : (plainsOf pms).lookup x = none ∧ (volBits pms).contains x = false) (hxc : cqs.contains x = false)
    (hr : (plainsOf pms).lookup r = none ∧ (volBits pms).contains r = false) :
    OwnQ (((K, c, x), q.const, q.volatile) :: (if q.const then [((K, c, r), true, false)] else []) ++ mq) K c
      (pms ++ [.bits (some x) k w q n]) (if q.const then x :: r :: cqs else cqs) := by
  obtain ⟨qc, qv⟩ := q
  obtain rfl : qv = true := hv
  have hp : plainsOf (pms ++ [.bits (some x) k w ⟨qc, true⟩ n]) = plainsOf pms := by simp [plainsOf]
  have hb : volBits (pms ++ [.bits (some x) k w ⟨qc, true⟩ n]) = volBits pms ++ [x] := by
    rw [volBits_snoc]; rfl
  have h1 : OwnQ ((if qc then [((K, c, r), true, false)] else []) ++ mq) K c pms (if qc then r :: cqs else cqs) := by
    cases qc with
    | false => exact h
    | true =>
      intro k' f
      by_cases e : k' = K ∧ f = r
      · obtain ⟨rfl, rfl⟩ := e
        simp [hr.1, show f ∉ volBits pms by simpa using hr.2]
      · have h3 : ((k', c, f) == (K, c, r)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, true_and]; exact e
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.lookup_cons, h3, h k' f, List.contains_cons]
        by_cases hk : k' = K
        · have : (f == r) = false := by simpa using fun e' => e ⟨hk, e'⟩
          simp [hk, this]
        · simp [hk]
  intro k' f
  rw [hp, hb]
  have hc' : (volBits pms ++ [x]).contains f = ((volBits pms).contains f || decide (f = x)) := by
    simp
  by_cases e : k' = K ∧ f = x
  · obtain ⟨rfl, rfl⟩ := e
    have hrx : (f == r) = false := by simpa using fun e : f = r => hxr e.symm
    cases qc <;> simp [hx.1, show f ∉ cqs by simpa using hxc]
  · have h3 : ((k', c, f) == (K, c, x)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, true_and]; exact e
    have h2 := h1 k' f
    simp only [List.cons_append, List.lookup_cons, h3]
    rw [h2, hc']
    by_cases hk : k' = K
    · have : ¬ f = x := fun e' => e ⟨hk, e'⟩
      cases qc <;> simp [hk, this]
    · simp [hk]

/-- A name that is recorded for a type of the core tag `c` is not one of a
type of another. -/
theorem lookup_names {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K k : CompositeKind}
    {c c' : String} (hc : c' ≠ c) (f : String) :
    ∀ ns : List String, (ns.map (fun x => ((K, c, x), true, false)) ++ mq).lookup (k, c', f) =
      mq.lookup (k, c', f)
  | [] => rfl
  | x :: ns => by
    have : ((k, c', f) == (K, c, x)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
      exact fun _ e => absurd e hc
    simp only [List.map_cons, List.cons_append, List.lookup_cons, this]
    exact lookup_names hc f ns

theorem lookup_other {mq : List ((CompositeKind × String × String) × Bool × Bool)} {k : CompositeKind}
    {c c' : String} (hc : c' ≠ c) (f : String) :
    ∀ l : List ((CompositeKind × String × String) × Bool × Bool), (∀ e ∈ l, e.1.2.1 = c) →
      (l ++ mq).lookup (k, c', f) = mq.lookup (k, c', f)
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨⟨k1, c1, f1⟩, v⟩ := e
    obtain rfl : c1 = c := h _ List.mem_cons_self
    have : ((k, c', f) == (k1, c1, f1)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
      exact fun _ e => absurd e hc
    simp only [List.cons_append, List.lookup_cons, this]
    exact lookup_other hc f l fun e he => h e (List.mem_cons_of_mem _ he)

theorem elabSpecs_zero {specs : List Ast.Spec} {s : Elab.St} {r : SpecInfo × Elab.St} :
    elabSpecs 0 specs s ≠ .ok r := by
  rw [elabSpecs]; exact err_ok

theorem elabStruct_zero {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {s : Elab.St} {r : CType × Elab.St} : elabStruct 0 u tag members s ≠ .ok r := by
  rw [elabStruct]; exact err_ok

theorem stget_bind {α : Type} {f : Elab.St → E α} {s : Elab.St} :
    StateT.bind (get : E Elab.St) f s = f s s := rfl

/-- A check of the elaborator that succeeds does not fail. -/
theorem ite_err_bind' {α β : Type} {c : Prop} [Decidable c] {msg : String} {a : E β}
    {f : α → E β} {s : Elab.St} {x : β × Elab.St}
    (h : (if c then StateT.bind (err msg : E α) f else a) s = .ok x) : a s = .ok x := by
  split at h
  · exact absurd h err_bind_ok
  · exact h

theorem tuple_names {α β γ : Type} {a a' : α} {L : β} {r r' : γ} (h1 : a = a') (h2 : r = r') :
    (a, L, r) = (a', L, r') := by rw [h1, h2]

/-- The structure and union types of the surface semantics `σ` agree
with the elaborator's state `s`, for the data model `dm`, inside the
member lists of the definitions of the types `P`, each a kind and a core
tag, which are not complete yet (§6.7.2.1p8): they are the elaborator's
types (`tenv`) and the core program's (`defineAll` of the composites),
with the layout `StructLayout` says, of members of complete types
(§6.7.2.1p3) of positive sizes; their flexible array members are the
elaborator's (`FlexAg`, §6.7.2.1p18); their
bit-fields are the elaborator's (§6.7.2.1p9, p11); the `const` members
are those of `σ` (§6.7.3), but that the elaborator records those of the
pending types as it reads them; and there are as many types declared in
blocks or without a tag as the elaborator counts. -/
structure TyAgP (dm : DataModel) (P : List (CompositeKind × String)) (σ : PEnv)
    (s : Elab.St) : Prop where
  tenv : s.tenv = σ.tags
  flex : FlexAg σ s
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  bits : s.bitFields = σ.bits
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  bitsIn : ∀ k tag, (σ.bits.lookup (k, tag)).isSome = true → (σ.tags.find? k tag).isSome = true
  quals : ∀ k tag f, tag ∉ P.map (·.2) →
    (s.memberQuals.lookup (k, tag, f)).getD (false, false) =
      ((σ.cq k tag f).const, (σ.cq k tag f).volatile)
  lay : ∀ tag ci, σ.tags.find? .struct tag = some ci → StructLayout dm σ.tags ci
  complete : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, (sizeAlign dm σ.tags m.ty).isSome = true
  comps : defineAll dm s.composites.toList [] = some σ.tags
  impl : ∀ d ∈ s.composites.toList, implTag d.tag = false
  cnt : s.tagCount = σ.ntag
  qdef : ∀ k tg f, σ.cq k tg f ≠ {} → (σ.tags.find? k tg).isSome = true

/-- `TyAgP` reads only the types of `σ`. -/
theorem TyAgP.congr {dm : DataModel} {P : List (CompositeKind × String)} {σ σ' : PEnv}
    {s s' : Elab.St} (h : TyAgP dm P σ s) (ht : σ'.tags = σ.tags) (hcq : σ'.cq = σ.cq)
    (hb : σ'.bits = σ.bits) (hn : σ'.ntag = σ.ntag) (hst : s'.tenv = s.tenv) (hf : s'.flex = s.flex)
    (hbf : s'.bitFields = s.bitFields) (hq : s'.memberQuals = s.memberQuals)
    (hco : s'.composites = s.composites) (hcn : s'.tagCount = s.tagCount)
    (hfl : σ'.flex = σ.flex := by rfl) : TyAgP dm P σ' s' :=
  ⟨by rw [hst, ht]; exact h.tenv, h.flex.congr hf hfl ht hb, by rw [ht]; exact h.pos,
    by rw [hbf, hb]; exact h.bits, by rw [ht, hb]; exact h.bitsOk, by rw [ht, hb]; exact h.bitsIn,
    by rw [hq, hcq]; exact h.quals, by rw [ht]; exact h.lay, by rw [ht]; exact h.complete,
    by rw [hco, ht]; exact h.comps, by rw [hco]; exact h.impl, by rw [hcn, hn]; exact h.cnt,
    by rw [hcq, ht]; exact h.qdef⟩

/-- The elaborator records the `const` members of a pending type: `TyAgP` stays. -/
theorem TyAgP.mq {dm : DataModel} {P : List (CompositeKind × String)} {σ : PEnv}
    {s : Elab.St} (h : TyAgP dm P σ s)
    {l : List ((CompositeKind × String × String) × Bool × Bool)}
    (hl : ∀ e ∈ l, e.1.2.1 ∈ P.map (·.2)) :
    TyAgP dm P σ { s with memberQuals := l ++ s.memberQuals } := by
  have key : ∀ k tg f, tg ∉ P.map (·.2) → (l ++ s.memberQuals).lookup (k, tg, f) =
      s.memberQuals.lookup (k, tg, f) := by
    intro k tg f htg
    rw [lookup_append']
    have : l.lookup (k, tg, f) = none := by
      cases e : l.lookup (k, tg, f) with
      | none => rfl
      | some v =>
        exfalso
        obtain ⟨e', he', hk⟩ : ∃ e' ∈ l, e'.1 = (k, tg, f) := by
          clear hl
          induction l with
          | nil => simp at e
          | cons a l ih =>
            obtain ⟨ka, va⟩ := a
            simp only [List.lookup_cons] at e
            split at e
            · rename_i hb
              exact ⟨(ka, va), List.mem_cons_self, by simp at hb; exact hb.symm⟩
            · obtain ⟨e', h1, h2⟩ := ih e
              exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩
        have := hl e' he'
        rw [hk] at this
        exact htg this
    rw [this]; rfl
  exact ⟨h.tenv, h.flex, h.pos, h.bits, h.bitsOk, h.bitsIn,
    fun k tg f htg => by simp only; rw [key k tg f htg]; exact h.quals k tg f htg, h.lay,
    h.complete, h.comps, h.impl, h.cnt, h.qdef⟩

set_option maxHeartbeats 1000000 in
/-- **The member list of a definition ends** (§6.7.2.1p8): the
elaborator defines the type the surface semantics has (`PEnv.defCore`),
of the same core tag and the same layout, and `TyAgP` holds without it
pending. -/
theorem TyAgP.close {dm : DataModel} (hs : PSane dm) {P : List (CompositeKind × String)}
    {K : CompositeKind} {c : String} {σL : PEnv} {sL s' : Elab.St} {ms : List LMem}
    (h : TyAgP dm ((K, c) :: P) σL sL)
    {p : LPack}
    (hq : ∀ k' f, (sL.memberQuals.lookup (k', c, f)).getD (false, false) =
      if k' = K then
        ((((plainsOf ms).lookup f).map (·.2.const)).getD false || p.cqs.contains f,
          (((plainsOf ms).lookup f).map (·.2.volatile)).getD false || (volBits ms).contains f)
      else (false, false))
    (hcq : ∀ k' f, σL.cq k' c f = {}) (hfc : ∀ k', σL.tags.find? k' c = none)
    (himpl : implTag c = false) (hms : ∀ m ∈ ms, lmemOk dm σL.tags m = true)
    (hnd : (ms.filterMap LMem.name?).Nodup)
    (hp : lpack dm σL.tags (K == .union) {} ms = some p) {E : TypeEnv}
    (hE : TypeEnv.define dm σL.tags { kind := K, tag := c, members := p.final, align := p.align } =
      some E)
    (ht : s'.tenv = E)
    (hco : s'.composites =
      sL.composites.push { kind := K, tag := c, members := p.final, align := p.align })
    (hbf : s'.bitFields = if p.bfs.isEmpty then sL.bitFields else ((K, c), p.bfs) :: sL.bitFields)
    (hmq : s'.memberQuals = sL.memberQuals) (hfl : s'.flex = flexEntry dm σL.tags K c p ++ sL.flex)
    (hcnt : s'.tagCount = sL.tagCount) :
    TyAgP dm P { σL with
        tags := E
        cq := fun k' tg f =>
          if k' = K ∧ tg = c then Qual.or ((((plainsOf ms).lookup f).map (·.2)).getD {}) { const := p.cqs.contains f, volatile := (volBits ms).contains f }
          else σL.cq k' tg f
        bits := if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits
        flex := flexEntry dm σL.tags K c p ++ σL.flex } s' := by
  have hFO := h.flex.2.define (u := K == .union) hfc (fun k' => by
      cases e : σL.bits.lookup (k', c) with
      | none => rfl
      | some _ =>
        have := h.bitsIn k' c (by simp [e])
        rw [hfc k'] at this
        cases this) hms hnd hp hE σL.stags
    (fun k' tg f => if k' = K ∧ tg = c then
        Qual.or ((((plainsOf ms).lookup f).map (·.2)).getD {}) { const := p.cqs.contains f, volatile := (volBits ms).contains f }
      else σL.cq k' tg f)
  have hx : TExt σL.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = p.final := by rw [hci]
  simp only at hlay
  have hinv := (lpack_inv ms {} p hp (fun _ h => h)
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩).final
  -- the members have complete types, of positive sizes
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σL.tags m.ty = some (szOf dm σL.tags m.ty, a) ∧
      0 < szOf dm σL.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    rcases hinv m hm' with ⟨c, _, hc⟩ | ⟨-, len, hlen, e⟩ | ⟨⟨_, _, hc⟩, -⟩
    · have := hms _ hc
      simp only [lmemOk, Bool.and_eq_true] at this
      exact memTy_size hs σL.tags h.pos _ this.1.1.1
    · rw [e]
      exact objTy_size hs σL.tags h.pos _ (by simp [objTy]; omega)
    · have := hms _ hc
      simp only [lmemOk] at this
      split at this
      · exact objTy_size hs σL.tags h.pos _ (Bool.and_eq_true_iff.1 this).1
      · cases this
  have hszE : ∀ m ∈ ci.decl.members, szE dm (ci :: σL.tags) m.ty = szE dm σL.tags m.ty := by
    intro m hm'
    obtain ⟨a, ha, -⟩ := hsz m hm'
    simp [szE, ha, sizeAlign_ext hx _ ha]
  have hpos' : 0 < ci.size := by
    obtain ⟨m0, ms0, hm0⟩ : ∃ m0 ms0, ci.decl.members = m0 :: ms0 := by
      rw [hcm]
      cases hfm : p.final with
      | nil => exact absurd hfm hne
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
  have hkind : ci.decl.kind = K := by rw [hci]
  have htag : ci.decl.tag = c := by rw [hci]
  have hbk : ∀ k' tg, (k', tg) ≠ (K, c) →
      ((if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits).lookup
        (k', tg)) = σL.bits.lookup (k', tg) := by
    intro k' tg hne'
    split
    · rfl
    · have : ((k', tg) == (K, c)) = false := by simpa using hne'
      simp [List.lookup_cons, this]
  have hbnone : ∀ k', σL.bits.lookup (k', c) = none := by
    intro k'
    cases e : σL.bits.lookup (k', c) with
    | none => rfl
    | some _ =>
      have := h.bitsIn k' c (by simp [e])
      rw [hfc k'] at this
      cases this
  have hndp : ((plainsOf ms).map (·.1)).Nodup := plainsOf_nodup ms hnd
  refine ⟨ht, ⟨by rw [hfl, h.flex.1], hFO⟩, fun c' hc => ?_, ?_,
    fun k' tg c' hc b hb m hm' => ?_, fun k' tg hb => ?_, fun k' tg f htg => ?_,
    fun tg c' hc => ?_, fun c' hc m hm' => ?_, ?_, fun d hd' => ?_, by rw [hcnt]; exact h.cnt,
    fun k' tg f hq' => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c' hc
  · rw [hbf, h.bits]
  · simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · rename_i hkt
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, hci] at hkt
      obtain ⟨rfl, rfl⟩ := hkt
      have hb' : b ∈ p.bfs := by
        simp only at hb
        by_cases hbe : p.bfs.isEmpty = true
        · simp only [hbe, ↓reduceIte, hbnone, Option.getD_none] at hb
          cases hb
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true,
            Option.getD_some] at hb
          exact hb
      obtain ⟨kb, wb, qb, nb, hbm⟩ := (lpack_inv ms {} p hp (fun _ h => h)
        ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩).2 b hb'
      have hbr : isRunMember b.name = false ∧ b.name.startsWith "." = false := by
        have := hms _ hbm
        simp only [lmemOk, Bool.and_eq_true, Option.all_some, Bool.not_eq_true',
          decide_eq_true_eq] at this
        exact ⟨this.2.1.2, this.2.2⟩
      rw [hcm] at hm'
      rcases hinv m hm' with ⟨c, _, hc⟩ | ⟨hr, -⟩ | ⟨-, hd⟩
      · intro e
        have := nodup_filterMap_eq LMem.name? ms hnd _ hc _ hbm m.name rfl (by simp [LMem.name?, e])
        cases this
      · intro e
        rw [e, hbr.1] at hr
        cases hr
      · intro e
        rw [e, hbr.2] at hd
        cases hd
    · rename_i hkt
      have hne' : (k', tg) ≠ (K, c) := by
        intro e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [hci] at hkt
      simp only [hbk k' tg hne'] at hb
      exact h.bitsOk k' tg c' hc b hb m hm'
  · simp only at hb
    by_cases e : k' = K ∧ tg = c
    · obtain ⟨rfl, rfl⟩ := e
      simp [TypeEnv.find?, hkind, htag]
    · have hne' : (k', tg) ≠ (K, c) := by
        intro e'; simp only [Prod.mk.injEq] at e'; exact e e'
      rw [hbk k' tg hne'] at hb
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.bitsIn k' tg hb)
      rw [hx k' tg ci' hci']; rfl
  · rw [hmq]
    simp only
    by_cases hkt : tg = c
    · subst hkt
      rw [hq k' f]
      by_cases hk : k' = K
      · simp only [hk, and_self, ↓reduceIte, Qual.or_const, Qual.or_volatile, Bool.or_false]
        cases (plainsOf ms).lookup f <;> rfl
      · simp [hk, hcq k' f]
    · have : ¬(k' = K ∧ tg = c) := fun h' => hkt h'.2
      simp only [this, ↓reduceIte]
      refine h.quals k' tg f ?_
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hkt, htg⟩
  · simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · rename_i hm'
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hm'
      rcases hlay with ⟨-, e, hso, -⟩ | ⟨hu, -⟩
      · rw [← hcm] at hso
        obtain ⟨h1, -, -, h4⟩ := structOffsets_lay _ _ _ _ _ _ hso
        refine ⟨h1, by rw [hcm]; exact hnd0, fun i j a b ha hb hij => ?_⟩
        have hma : a.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
        have := h4 i j a b ha hb hij
        rw [← hszE a.1 hma] at this
        exact this
      · rw [hm'.1] at hkind
        rw [← hkind] at hu
        cases hu
    · exact (h.lay tg c' hc).ext (fun m hm => h.complete c' (List.mem_of_find?_eq_some hc) m hm) hx
  · rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨a, ha, -⟩ := hsz m hm'
      simp [sizeAlign_ext hx _ ha]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h.complete c' hc m hm')
      simp [sizeAlign_ext hx _ hr]
  · rw [hco]
    simp only [Array.toList_push, defineAll_append, h.comps, Option.bind_some]
    exact hE
  · rw [hco] at hd'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact h.impl d hd'
    · exact himpl
  · simp only at hq'
    by_cases hkt : k' = K ∧ tg = c
    · obtain ⟨rfl, rfl⟩ := hkt
      simp [TypeEnv.find?, hkind, htag]
    · simp only [hkt, ↓reduceIte] at hq'
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.qdef k' tg f hq')
      rw [hx k' tg ci' hci']; rfl

end safecc.Front.Sem
