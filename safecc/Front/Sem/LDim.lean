-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt

/-!
# The leaves of initializer lists, and arrays of unknown size

Facts of the surface semantics of initializer lists (`lobj`, `llist`,
`litems`, §6.7.9p17–p20) that the size of an array of unknown size,
which its initializer completes (`ldim`, §6.7.9p22), rests on: the
leaves of a subobject are inside it (`lpaths`); a subobject that takes
an initializer has leaves (`lnonempty`); whether the expressions of the
leaves may initialize their scalars does not change the leaves
(`lok_scal`); and an array with more elements than the list needs has
the same leaves (`litems_more`).
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel}

/-! ## Where the leaves are -/

theorem lsub_path {E : TypeEnv} {t : CType} {off : Nat} {path : List LStep} {i : Nat}
    {o : Nat} {t' : CType} {p' : List LStep} (h : lsub dm E t off path i = some (o, t', p')) :
    ∃ st, p' = path ++ [st] := by
  unfold lsub at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.2.2.symm⟩
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.2.2.symm⟩
      · cases h
    · cases h
  · cases h

/-- The members of a structure or union as the source declares them
(`lflds`): each a member of the core type, or a bit-field in a member
that holds bit-fields. -/
theorem lflds_mem {E : TypeEnv} {B : LBits} {k : CompositeKind} {tag : String}
    {fs : List LFld} (h : lflds E B k tag = some fs) {f : LFld} (hf : f ∈ fs) :
    ∃ ci j m o, E.find? k tag = some ci ∧ ci.decl.members[j]? = some m ∧
      ci.offsets[j]? = some o ∧
      ((Elab.isRunMember m.name = false ∧ f = .plain j o m) ∨
        (∃ b, Elab.isRunMember m.name = true ∧ b ∈ (B.lookup (k, tag)).getD [] ∧
          b.run = m.name ∧ f = .bits j o b)) := by
  unfold lflds at h
  split at h
  · cases h
  rename_i ci hci
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨⟨j, m, o⟩, hx, hf⟩ := List.mem_flatMap.1 hf
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hx
  rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some] at hi'
  obtain ⟨h1, h2, h3⟩ := hi'
  have hj : j = i' := by
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 h1
    simpa using he.symm
  subst hj
  refine ⟨ci, j, m, o, hci, h2, h3, ?_⟩
  split at hf
  · rename_i hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hb, hbr⟩ := List.mem_filter.1 hb
    exact .inr ⟨b, hr, hb, by simpa using hbr, rfl⟩
  · rename_i hr
    simp only [List.mem_singleton] at hf
    exact .inl ⟨by simpa using hr, hf⟩

theorem lfsub_path {E : TypeEnv} {B : LBits} {t : CType} {off : Nat} {path : List LStep} {i : Nat}
    {o : Nat} {t' : CType} {p' : List LStep} {bf : Option (Nat × Nat)} {j : Nat}
    (h : lfsub dm E B t off path i = some (o, t', p', bf, j)) : ∃ st, p' = path ++ [st] := by
  unfold lfsub at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.2.2.1.symm⟩
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.2.2.1.symm⟩
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨_, h.2.2.1.symm⟩
        · cases h
      · cases h
    · cases h
  · cases h

@[simp] theorem lbits_none (ls : List LLeaf) : lbits none ls = ls := rfl

theorem lbits_path (bf : Option (Nat × Nat)) (ls : List LLeaf) :
    (lbits bf ls).map (·.path) = ls.map (·.path) := by
  cases bf <;> simp [lbits, Function.comp_def]

theorem lbits_ne {bf : Option (Nat × Nat)} {ls : List LLeaf} (h : ls ≠ []) : lbits bf ls ≠ [] := by
  cases bf <;> simpa [lbits] using h

theorem mem_lbits {bf : Option (Nat × Nat)} {ls : List LLeaf} {l : LLeaf} (h : l ∈ lbits bf ls) :
    ∃ l' ∈ ls, l.path = l'.path ∧ l.off = l'.off ∧ l.pk = l'.pk ∧ l.ty = l'.ty ∧ l.e = l'.e ∧
      l.cv = l'.cv ∧ (bf.isNone → l = l') := by
  cases bf with
  | none => exact ⟨l, h, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | some b =>
    obtain ⟨l', h', rfl⟩ := List.mem_map.1 h
    exact ⟨l', h', rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

/-- The leaves of the initializer of a subobject are in it: the steps to
them start with the steps to it. -/
def Below (path : List LStep) (ls : List LLeaf) : Prop := ∀ l ∈ ls, ∃ suf, l.path = path ++ suf

theorem Below.nil {path : List LStep} : Below path [] := by simp [Below]

theorem Below.append {path : List LStep} {a b : List LLeaf} (ha : Below path a)
    (hb : Below path b) : Below path (a ++ b) := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact ha l h
  · exact hb l h

theorem Below.sub {path : List LStep} {st : LStep} {a : List LLeaf}
    (ha : Below (path ++ [st]) a) : Below path a := by
  intro l hl
  obtain ⟨suf, h⟩ := ha l hl
  exact ⟨st :: suf, by simp [h]⟩

theorem Below.mark {t : CType} {off j : Nat} {path : List LStep} :
    Below path (lmark t off path j) := by
  unfold lmark
  split
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst hl
    exact ⟨[], by simp⟩
  · exact Below.nil

theorem Below.chars {E : TypeEnv} {k : IntKind} {len off : Nat} {path : List LStep}
    {x : Ast.Expr} {vs : List Nat} {ls : List LLeaf}
    (h : lchars dm E k len off path x vs = some ls) : Below path ls := by
  unfold lchars at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    intro l hl
    obtain ⟨⟨i, v⟩, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, rfl⟩

/-- The processing of one item by `litems`: the leaves of a subobject,
then of the rest. -/
theorem Below.bitsOf {path : List LStep} {ls : List LLeaf} (h : Below path ls)
    (bf : Option (Nat × Nat)) : Below path (lbits bf ls) := by
  intro l hl
  obtain ⟨l', hl', hp, -⟩ := mem_lbits hl
  rw [hp]; exact h l' hl'

theorem Below.step {E : TypeEnv} {B : LBits} {t : CType} {off idx : Nat} {path : List LStep}
    {o : Nat} {t' : CType} {p' : List LStep} {bf : Option (Nat × Nat)} {j : Nat}
    (hs : lfsub dm E B t off path idx = some (o, t', p', bf, j))
    {ls : List LLeaf} (h1 : Below p' ls) {r : Option (List LLeaf × List Ast.InitItem)}
    (h2 : ∀ a b, r = some (a, b) → Below path a) {ls' : List LLeaf} {rest : List Ast.InitItem}
    (h : r.map (fun r => (lmark t off path j ++ lbits bf ls ++ r.1, r.2)) = some (ls', rest)) :
    Below path ls' := by
  obtain ⟨⟨a, b⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨st, rfl⟩ := lfsub_path hs
  exact (Below.mark.append (h1.bitsOf bf).sub).append (h2 a b hr)

theorem lpaths {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} : ∀ n : Nat,
    (∀ t off path i ls, lobj dm ec E B ok n t off path i = some ls → Below path ls) ∧
    (∀ t off path items b f ls r, llist dm ec E B ok n t off path items b f = some (ls, r) →
      Below path ls) ∧
    (∀ t off path items b f idx count ls r,
      litems dm ec E B ok n t off path items b f idx count = some (ls, r) → Below path ls)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [lobj] at h, fun _ _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lpaths (ec := ec) (E := E) (B := B) (ok := ok) n
    refine ⟨fun t off path i ls h => ?_, fun t off path items b f ls r h => ?_,
      fun t off path items b f idx count ls r h => ?_⟩
    · simp only [lobj] at h
      split at h
      · split at h
        · exact Below.chars h
        · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · rename_i hl
              simp only [Option.some.injEq] at h
              subst h
              exact ihL _ _ _ _ _ _ _ _ hl
            · cases h
        · split at h
          · cases h
          · split at h
            · rename_i hl
              simp only [Option.some.injEq] at h
              subst h
              exact ihL _ _ _ _ _ _ _ _ hl
            · cases h
        · cases h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            intro l hl
            simp only [List.mem_singleton] at hl
            subst hl
            exact ⟨[], by simp⟩
          · cases h
        · exact ihO _ _ _ _ _ h
        · cases h
    · simp only [llist] at h
      split at h
      · exact ihI _ _ _ _ _ _ _ _ _ _ h
      · cases h
    · rcases items with _ | ⟨⟨desig, i⟩, rest⟩
      · simp only [litems, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact Below.nil
      simp only [litems] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact Below.nil
      split at h
      · cases h
      rename_i j d' _
      split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact Below.nil
      split at h
      · cases h
      rename_i soff sty spath bf jj hsub
      split at h
      · split at h
        · rename_i ls1 r1 hl
          exact Below.step hsub (ihL _ _ _ _ _ _ _ _ hl)
            (fun a b hr => ihI _ _ _ _ _ _ _ _ _ _ hr) h
        · cases h
      split at h
      · split at h
        · rename_i ls1 r1 hl
          split at h
          · cases h
          exact Below.step hsub (ihL _ _ _ _ _ _ _ _ hl)
            (fun a b hr => ihI _ _ _ _ _ _ _ _ _ _ hr) h
        · cases h
      · split at h
        · rename_i ls1 hl
          exact Below.step hsub (ihO _ _ _ _ _ hl)
            (fun a b hr => ihI _ _ _ _ _ _ _ _ _ _ hr) h
        · cases h

/-! ## A subobject that takes an initializer has leaves -/

theorem laggOk_lsub {E : TypeEnv} {N : Nat} {t : CType} {off : Nat} {path : List LStep} {j : Nat}
    {o : Nat} {t' : CType} {p' : List LStep} (hag : laggOk dm E (N + 1) t = true)
    (h : lsub dm E t off path j = some (o, t', p')) : laggOk dm E N t' = true := by
  unfold lsub at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [laggOk, Bool.and_eq_true] at hag
    exact hag.2
  · rename_i k tag
    split at h
    · rename_i ci hci
      split at h
      · rename_i m o' hm ho
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [laggOk, hci, Bool.and_eq_true, List.all_eq_true] at hag
        exact hag.1.2 m (List.mem_of_getElem? hm)
      · cases h
    · cases h
  · cases h

/-- A type of `laggOk` with fuel has the fuel. -/
theorem laggOk_pos {E : TypeEnv} {N : Nat} {t : CType} (h : laggOk dm E N t = true) : N ≠ 0 := by
  rintro rfl; simp [laggOk] at h

theorem laggOk_lfsub {E : TypeEnv} {B : LBits} {N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {i : Nat} {o : Nat} {t' : CType} {p' : List LStep}
    {bf : Option (Nat × Nat)} {j : Nat} (hag : laggOk dm E (N + 1) t = true)
    (h : lfsub dm E B t off path i = some (o, t', p', bf, j)) : laggOk dm E N t' = true := by
  unfold lfsub at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [laggOk, Bool.and_eq_true] at hag
    exact hag.2
  · rename_i k tag
    split at h
    · rename_i fs hfs
      have hmem : ∀ f, fs[i]? = some f → ∃ ci j m o, E.find? k tag = some ci ∧
          ci.decl.members[j]? = some m ∧ laggOk dm E N m.ty = true ∧
          ((Elab.isRunMember m.name = false ∧ f = .plain j o m) ∨ ∃ b, f = .bits j o b) := by
        intro f hf
        obtain ⟨ci, j, m, o, hci, hm, -, hk⟩ := lflds_mem hfs (List.mem_of_getElem? hf)
        simp only [laggOk, hci, Bool.and_eq_true, List.all_eq_true] at hag
        refine ⟨ci, j, m, o, hci, hm, hag.1.2 m (List.mem_of_getElem? hm), ?_⟩
        rcases hk with h | ⟨b, -, -, -, rfl⟩
        · exact .inl h
        · exact .inr ⟨b, rfl⟩
      split at h
      · rename_i j0 o0 m0 hf
        obtain ⟨ci, j, m, o, -, -, hm, hk⟩ := hmem _ hf
        rcases hk with ⟨-, he⟩ | ⟨b, he⟩ <;> cases he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact hm
      · rename_i j0 o0 b0 hf
        split at h
        · obtain ⟨ci, j, m, o, -, -, hm, -⟩ := hmem _ hf
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := laggOk_pos hm; omega⟩
          rfl
        · cases h
      · cases h
    · cases h
  · cases h

theorem lchars_ne {E : TypeEnv} {k : IntKind} {len off : Nat} {path : List LStep}
    {x : Ast.Expr} {vs : List Nat} {ls : List LLeaf} (hlen : len ≠ 0)
    (h : lchars dm E k len off path x vs = some ls) : ls ≠ [] := by
  unfold lchars at h
  split at h
  · cases h
  · rename_i hl
    simp only [Option.some.injEq] at h
    subst h
    simp only [ne_eq, List.map_eq_nil_iff, List.zip_eq_nil_iff, List.range_eq_nil]
    split
    · simp
    · rename_i h2
      have : vs ≠ [] := by
        intro hv; subst hv; simp at h2; omega
      simp [this]

/-- What `litems` gives when it gives no leaves: it took no item, and
the first, if any, has no designation for this list (§6.7.9p17, p20). -/
def NoTake (items rest : List Ast.InitItem) (b f : Bool) : Prop :=
  rest = items ∧ ∀ d i r, items = .mk d i :: r → d ≠ [] → (b || f) = false

theorem lnonempty {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} : ∀ n : Nat,
    (∀ N t off path i ls, laggOk dm E N t = true →
      lobj dm ec E B ok n t off path i = some ls → ls ≠ []) ∧
    (∀ N t off path items b f ls r, laggOk dm E (N + 1) t = true →
      llist dm ec E B ok n t off path items b f = some (ls, r) → ls = [] → NoTake items r b f) ∧
    (∀ N t off path items b f idx count ls r, laggOk dm E (N + 1) t = true →
      litems dm ec E B ok n t off path items b f idx count = some (ls, r) → ls = [] →
        NoTake items r b f)
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [lobj] at h,
      fun _ _ _ _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lnonempty (ec := ec) (E := E) (B := B) (ok := ok) n
    refine ⟨fun N t off path i ls hag h => ?_, fun N t off path items b f ls r hag h => ?_,
      fun N t off path items b f idx count ls r hag h => ?_⟩
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
        cases N with
        | zero => simp [laggOk] at hag
        | succ N => exact ⟨N, rfl⟩
      simp only [lobj] at h
      split at h
      · rename_i k len x k' vs hso
        split at h
        · refine lchars_ne ?_ h
          unfold lstrOf at hso
          split at hso
          all_goals first
            | (cases hso; done)
            | (obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 hso
               simp only [Prod.mk.injEq] at he
               obtain ⟨rfl, rfl, -⟩ := he
               simp only [laggOk, Bool.and_eq_true, bne_iff_ne] at hag
               exact hag.1.1)
        · cases h
      · split at h
        · split at h
          · cases h
          · rename_i hne
            split at h
            · rename_i hl
              simp only [Option.some.injEq] at h
              subst h
              intro h0
              obtain ⟨rfl, -⟩ := ihL _ _ _ _ _ _ _ _ _ hag hl h0
              simp at hne
            · cases h
        · split at h
          · cases h
          · rename_i hne
            split at h
            · rename_i hl
              simp only [Option.some.injEq] at h
              subst h
              intro h0
              obtain ⟨rfl, -⟩ := ihL _ _ _ _ _ _ _ _ _ hag hl h0
              simp at hne
            · cases h
        · cases h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            simp
          · cases h
        · exact ihO _ _ _ _ _ _ hag h
        · cases h
    · simp only [llist] at h
      split at h
      · exact ihI _ _ _ _ _ _ _ _ _ _ _ hag h
      · cases h
    · rcases items with _ | ⟨⟨desig, i⟩, rest⟩
      · simp only [litems, Option.some.injEq, Prod.mk.injEq] at h
        intro _
        exact ⟨h.2.symm, by simp⟩
      simp only [litems] at h
      split at h
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        intro _
        refine ⟨h.2.symm, fun d i' r he hd => ?_⟩
        simp only [List.cons.injEq, Ast.InitItem.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
        exact hb.2
      split at h
      · cases h
      rename_i j d' _
      split at h
      · split at h
        · cases h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          intro _
          refine ⟨h.2.symm, fun d i' r he hd => ?_⟩
          simp only [List.cons.injEq, Ast.InitItem.mk.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
          exact (hc (.inl hd)).elim
      split at h
      · cases h
      rename_i soff sty spath bf jj hsub
      have hagS := laggOk_lfsub hag hsub
      have done : ∀ (ls1 : List LLeaf) (r1 : Option (List LLeaf × List Ast.InitItem)),
          ls1 ≠ [] → r1.map (fun r => (lmark t off path jj ++ lbits bf ls1 ++ r.1, r.2)) =
            some (ls, r) → ls = [] → NoTake (.mk desig i :: rest) r b f := by
        intro ls1 r1 hne hm h0
        obtain ⟨⟨a, c⟩, -, he⟩ := Option.map_eq_some_iff.1 hm
        simp only [Prod.mk.injEq] at he
        rw [← he.1] at h0
        simp only [List.append_eq_nil_iff] at h0
        exact absurd h0.1.2 (lbits_ne hne)
      split at h
      · rename_i hd'
        split at h
        · rename_i ls1 r1 hl
          refine done ls1 _ (fun h0 => ?_) h
          obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
            cases N with
            | zero => simp [laggOk] at hagS
            | succ N => exact ⟨N, rfl⟩
          obtain ⟨-, h2⟩ := ihL _ _ _ _ _ _ _ _ _ hagS hl h0
          exact absurd (h2 _ _ _ rfl (by simpa using hd')) (by simp)
        · cases h
      split at h
      · split at h
        · rename_i ls1 r1 hl
          split at h
          · cases h
          rename_i hlen
          refine done ls1 _ (fun h0 => ?_) h
          obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
            cases N with
            | zero => simp [laggOk] at hagS
            | succ N => exact ⟨N, rfl⟩
          obtain ⟨rfl, -⟩ := ihL _ _ _ _ _ _ _ _ _ hagS hl h0
          simp at hlen
        · cases h
      · split at h
        · rename_i ls1 hl
          exact done ls1 _ (ihO _ _ _ _ _ _ hagS hl) h
        · cases h

/-! ## The leaves do not depend on the expressions -/

/-- An expression for a structure or union that initializes it as a whole
is its leaf (§6.7.9p13). -/
theorem lobj_comp {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool}
    {n off : Nat} {k : CompositeKind} {tag : String} {path : List LStep} {x : Ast.Expr} {ls : List LLeaf}
    (h : lobj dm ec E B ok n (.composite k tag) off path (.expr x) = some ls) :
    ls = [⟨off, .composite k tag, path, x, none, none, none⟩] := by
  cases n with
  | zero => simp [lobj] at h
  | succ n =>
    simp only [lobj, lstrOf] at h
    split at h
    · simp only [Option.some.injEq] at h; exact h.symm
    · cases h

/-- A leaf that is a mark or initializes a scalar, not a structure or union
as a whole (§6.7.9p13). -/
def LScal (l : LLeaf) : Prop := (l.pk.isSome || scalarTy l.ty) = true

theorem LScal.unbits {bf : Option (Nat × Nat)} {ls : List LLeaf} (h : ∀ l ∈ lbits bf ls, LScal l) :
    ∀ l ∈ ls, LScal l := by
  intro l hl
  cases bf with
  | none => exact h l hl
  | some b => exact h { l with bf := some b } (List.mem_map_of_mem (f := fun l => { l with bf := some b }) hl)

/-- The leaves of a list that initializes scalars only are those it has
whatever its expressions are, each taken for a scalar: they do not depend
on whether its expressions may initialize their scalars. -/
theorem lok_scal {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} :
    ∀ n : Nat,
    (∀ t off path i ls, lobj dm ec E B ok n t off path i = some ls → (∀ l ∈ ls, LScal l) →
      lobj dm ec E B (fun t _ => scalarTy t) n t off path i = some ls) ∧
    (∀ t off path items b f r, llist dm ec E B ok n t off path items b f = some r →
      (∀ l ∈ r.1, LScal l) →
      llist dm ec E B (fun t _ => scalarTy t) n t off path items b f = some r) ∧
    (∀ t off path items b f idx count r, litems dm ec E B ok n t off path items b f idx count = some r →
      (∀ l ∈ r.1, LScal l) →
      litems dm ec E B (fun t _ => scalarTy t) n t off path items b f idx count = some r)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [lobj] at h, fun _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lok_scal (ec := ec) (E := E) (B := B) (ok := ok) n
    refine ⟨fun t off path i ls h hP => ?_, fun t off path items b f r h hP => ?_,
      fun t off path items b f idx count r h hP => ?_⟩
    · simp only [lobj] at h ⊢
      split at h
      · exact h
      try dsimp only at h ⊢
      split at h
      · split at h
        · cases h
        rename_i hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hl
          simp only [Option.some.injEq] at h
          subst h
          rw [ihL _ _ _ _ _ _ _ hl hP]
        · cases h
      · split at h
        · cases h
        rename_i hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hl
          simp only [Option.some.injEq] at h
          subst h
          rw [ihL _ _ _ _ _ _ _ hl hP]
        · cases h
      · cases h
      · rename_i x h1
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hs : scalarTy t = true := by simpa [LScal] using hP _ (List.mem_singleton_self _)
          cases t <;> first | (cases hs; done) | rfl | exact ite_eq_left hs
        · cases h
      · exact ihO _ _ _ _ _ h hP
      · cases h
    · simp only [llist] at h ⊢
      split at h
      · exact ihI _ _ _ _ _ _ _ _ _ h hP
      · cases h
    · rcases items with _ | ⟨⟨desig, i⟩, rest⟩
      · simpa [litems] using h
      simp only [litems] at h ⊢
      split at h
      · rename_i hb; simp only [hb, ↓reduceIte]; exact h
      rename_i hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      split at h
      · cases h
      rename_i j d' hd
      try rw [hd]
      try dsimp only at h ⊢
      split at h
      · rename_i hf; simp only [hf, ↓reduceIte]; exact h
      rename_i hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split at h
      · cases h
      rename_i soff sty spath bf jj hsub
      try rw [hsub]
      try dsimp only at h ⊢
      -- the leaves of the parts
      have hP1 : ∀ {ls1 a : List LLeaf} {c : List Ast.InitItem},
          (lmark t off path jj ++ lbits bf ls1 ++ a, c) = r →
          (∀ l ∈ ls1, LScal l) ∧ ∀ l ∈ a, LScal l := by
        rintro ls1 a c rfl
        exact ⟨LScal.unbits fun l hl => hP l (List.mem_append_left _ (List.mem_append_right _ hl)),
          fun l hl => hP l (List.mem_append_right _ hl)⟩
      split at h
      · rename_i hd'
        simp only [hd', ↓reduceIte]
        split at h
        · rename_i ls1 r1 hl
          obtain ⟨⟨a, c⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨p1, p2⟩ := hP1 he
          rw [ihL _ _ _ _ _ _ _ hl p1]
          dsimp only
          rw [ihI _ _ _ _ _ _ _ _ _ hr p2]
          exact Option.map_eq_some_iff.2 ⟨_, rfl, he⟩
        · cases h
      rename_i hd'
      simp only [hd', Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hel
        have hel' : lelide (fun t _ => scalarTy t) i sty = true := by
          revert hel; unfold lelide; split <;> simp_all [scalarTy]
        simp only [hel', ↓reduceIte]
        split at h
        · rename_i ls1 r1 hl
          split at h
          · cases h
          rename_i hlen
          obtain ⟨⟨a, c⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨p1, p2⟩ := hP1 he
          rw [ihL _ _ _ _ _ _ _ hl p1]
          dsimp only
          simp only [hlen, ↓reduceIte]
          rw [ihI _ _ _ _ _ _ _ _ _ hr p2]
          exact Option.map_eq_some_iff.2 ⟨_, rfl, he⟩
        · cases h
      · rename_i hel
        split at h
        · rename_i ls1 hl
          obtain ⟨⟨a, c⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨p1, p2⟩ := hP1 he
          have hel' : lelide (fun t _ => scalarTy t) i sty = false := by
            cases i with
            | list => rfl
            | expr x =>
              cases sty with
              | composite k tag =>
                have := p1 _ (lobj_comp hl ▸ List.mem_singleton_self _)
                simp [LScal, scalarTy] at this
              | array e l => cases hx : lstr x <;> simp_all [lelide]
              | _ => rfl
          simp only [hel', Bool.false_eq_true, ↓reduceIte]
          rw [ihO _ _ _ _ _ hl p1]
          dsimp only
          rw [ihI _ _ _ _ _ _ _ _ _ hr p2]
          exact Option.map_eq_some_iff.2 ⟨_, rfl, he⟩
        · cases h

/-! ## More elements than the list needs -/

/-- A list with its own braces for an array takes the same items, with
the same leaves, if the array has more elements: no item is past its
end (§6.7.9p2). -/
theorem litems_more {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {e : CType} : ∀ (n : Nat)
    (off : Nat) (path : List LStep) (items : List Ast.InitItem) (first : Bool) (idx L1 L2 : Nat)
    (r : List LLeaf × List Ast.InitItem), L1 ≤ L2 →
    litems dm ec E B ok n (.array e L1) off path items true first idx L1 = some r →
    litems dm ec E B ok n (.array e L2) off path items true first idx L2 = some r
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [litems] at h
  | n + 1, off, path, items, first, idx, L1, L2, r, hle, h => by
    rcases items with _ | ⟨⟨desig, i⟩, rest⟩
    · simpa [litems] using h
    simp only [litems, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte] at h ⊢
    rcases hd : ldesig dm ec E B (.array e L1) idx desig with _ | ⟨j, d'⟩
    · rw [hd] at h; cases h
    have hd2 : ldesig dm ec E B (.array e L2) idx desig = some (j, d') := by
      rw [← hd]
      rcases desig with _ | ⟨d0, ds⟩
      · rfl
      · cases d0 with
        | index x => simp only [ldesig]; cases caseVal dm ec x <;> rfl
        | field f => rfl
    rw [hd] at h
    rw [hd2]
    dsimp only at h ⊢
    simp only [lfull, Bool.or_true, ↓reduceIte] at h ⊢
    by_cases hf : L1 ≤ j
    · simp only [hf, decide_true, ↓reduceIte] at h
      cases h
    have hf2 : ¬ L2 ≤ j := by omega
    simp only [hf, hf2, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [lfsub, lmark, lbits_none] at h ⊢
    have fin : ∀ (q : Option (List LLeaf × List Ast.InitItem)) (ls1 : List LLeaf)
        (rest' : List Ast.InitItem),
        q = litems dm ec E B ok n (.array e L1) off path rest' true false (j + 1) L1 →
        Option.map (fun r => ([] ++ ls1 ++ r.fst, r.snd)) q = some r →
        Option.map (fun r => ([] ++ ls1 ++ r.fst, r.snd))
          (litems dm ec E B ok n (.array e L2) off path rest' true false (j + 1) L2) = some r := by
      rintro q ls1 rest' rfl h
      obtain ⟨⟨a, c⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      rw [litems_more n off path _ false (j + 1) L1 L2 _ hle hr]
      exact Option.map_eq_some_iff.2 ⟨_, rfl, he⟩
    split at h
    · rename_i hd'
      simp only [hd', ↓reduceIte]
      split at h
      · rename_i ls1 r1 hl
        try rw [hl]
        try dsimp only at h ⊢
        exact fin _ _ _ rfl h
      · cases h
    rename_i hd'
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    split at h
    · rename_i hel
      simp only [hel, ↓reduceIte]
      split at h
      · rename_i ls1 r1 hl
        try rw [hl]
        try dsimp only at h ⊢
        split at h
        · cases h
        rename_i hlen
        simp only [hlen, ↓reduceIte]
        exact fin _ _ _ rfl h
      · cases h
    · rename_i hel
      simp only [hel, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i ls1 hl
        try rw [hl]
        try dsimp only at h ⊢
        exact fin _ _ _ rfl h
      · cases h

/-! ## The span of the leaves -/

@[simp] theorem lspan_nil (k : Nat) : lspan k [] = 0 := rfl

theorem lspan_append (k : Nat) (a b : List LLeaf) :
    lspan k (a ++ b) = max (lspan k a) (lspan k b) := by
  induction a with
  | nil => simp
  | cons l a ih =>
    simp only [List.cons_append, lspan, List.foldr_cons] at ih ⊢
    rw [ih]; omega

/-- The leaves of element `j` of an array, which are some, span the
elements up to it. -/
theorem lspan_elem {path : List LStep} {e : CType} {j : Nat} {ls : List LLeaf}
    (hb : Below (path ++ [.elem e j]) ls) (hne : ls ≠ []) : lspan path.length ls = j + 1 := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons l ls ih =>
    have h1 : lidx path.length l = j + 1 := by
      obtain ⟨suf, h⟩ := hb l (List.mem_cons_self ..)
      simp [lidx, h]
    simp only [lspan, List.foldr_cons] at ih ⊢
    rw [h1]
    cases ls with
    | nil => simp
    | cons l' ls' =>
      rw [ih (fun l hl => hb l (List.mem_cons_of_mem _ hl)) (by simp)]
      omega

/-- One item for element `j` of an array, with leaves, then the rest. -/
theorem lspan_step {E : TypeEnv} {B : LBits} {e : CType} {L : Nat} {off j : Nat} {path : List LStep}
    {soff : Nat} {sty : CType} {spath : List LStep} {bf : Option (Nat × Nat)} {jj : Nat}
    (hs : lfsub dm E B (.array e L) off path j = some (soff, sty, spath, bf, jj)) {ls1 ls2 : List LLeaf}
    (hb : Below spath ls1) (hne : ls1 ≠ []) :
    lspan path.length (lmark (.array e L) off path jj ++ lbits bf ls1 ++ ls2) =
      max (j + 1) (lspan path.length ls2) := by
  simp only [lfsub, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨-, -, rfl, rfl, rfl⟩ := hs
  simp only [lmark, lbits_none, List.nil_append, lspan_append, lspan_elem hb hne]

/-- The characters of a string literal span the elements they initialize
(§6.7.9p14). -/
theorem lspan_chars {E : TypeEnv} {k : IntKind} {len off : Nat} {path : List LStep}
    {x : Ast.Expr} {vs : List Nat} {ls : List LLeaf}
    (h : lchars dm E k len off path x vs = some ls) :
    lspan path.length ls = (if vs.length < len then vs ++ [0] else vs).length := by
  unfold lchars at h
  split at h
  · cases h
  simp only [Option.some.injEq] at h
  subst h
  generalize (if vs.length < len then vs ++ [0] else vs) = l
  rw [List.range_eq_range']
  suffices ∀ st : Nat, lspan path.length (((List.range' st l.length).zip l).map fun (p : Nat × Nat) =>
      ({ off := off + p.1 * szOf dm E (.int k), ty := .int k, path := path ++ [.elem (.int k) p.1],
         e := x, cv := some (p.2 : Int), pk := none } : LLeaf)) = if l = [] then 0 else st + l.length by
    rw [this 0]; split <;> simp_all
  intro st
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons]
    simp only [lspan, List.foldr_cons] at ih ⊢
    rw [ih (st + 1)]
    simp only [lidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, reduceCtorEq, ↓reduceIte]
    split
    · rename_i hl; subst hl; simp
    · omega

theorem lstrOf_len {e : CType} {L1 L2 : Nat} {i : Ast.Init}
    (h : lstrOf (.array e L1) i = none) : lstrOf (.array e L2) i = none := by
  unfold lstrOf at h ⊢
  split
  · rename_i heq; cases heq; simpa using h
  · rename_i heq; cases heq; simpa using h
  · rfl

/-- `litems_more`, for the list that initializes an array. -/
theorem lobj_more {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {e : CType} {n off : Nat}
    {path : List LStep} {items : List Ast.InitItem} {b : Bool} {L1 L2 : Nat} {ls : List LLeaf}
    (hle : L1 ≤ L2) (hso : lstrOf (.array e L1) (.list items b) = none)
    (h : lobj dm ec E B ok n (.array e L1) off path (.list items b) = some ls) :
    lobj dm ec E B ok n (.array e L2) off path (.list items b) = some ls := by
  cases n with
  | zero => simp [lobj] at h
  | succ n =>
  simp only [lobj, hso, lstrOf_len (L2 := L2) hso] at h ⊢
  split at h
  · cases h
  rename_i hne
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases n with
  | zero => simp [llist] at h
  | succ n =>
  simp only [llist, lcount] at h ⊢
  split at h
  · rename_i ls' hl
    rw [litems_more n off path items true 0 L1 L2 _ hle hl]
    exact h
  · cases h

/-- A string literal of the surface semantics (`lstrOf`). -/
theorem lstrOf_some {t : CType} {i : Ast.Init} {k : IntKind} {len : Nat} {x : Ast.Expr}
    {k' : IntKind} {vs : List Nat} (h : lstrOf t i = some (k, len, x, k', vs)) :
    t = .array (.int k) len ∧ (i = .expr x ∨ ∃ b, i = .list [.mk [] (.expr x)] b) ∧
      lstr x = some (k', vs) := by
  unfold lstrOf at h
  split at h
  · rename_i k0 len0 x0
    obtain ⟨⟨k1, vs1⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, .inl rfl, h1⟩
  · rename_i k0 len0 x0 b
    obtain ⟨⟨k1, vs1⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, .inr ⟨b, rfl⟩, h1⟩
  · cases h

/-- The size `ldim` gives an array of unknown size is the number of
elements up to the last its initializer initializes (§6.7.9p22), when
the initializer is one for the array of that size (`lwholeOk`). -/
theorem ldim_span {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {e : CType} {N : Nat}
    {items : List Ast.InitItem} {b : Bool} {sls : List LLeaf} (hN0 : N ≠ 0) (hNl : N < lmax dm)
    (hsl : lobj dm ec E B ok lfuel (.array e N) 0 [] (.list items b) = some sls)
    (hw : lwholeOk (.array e N) sls = true)
    (hN : ldim dm ec E B (.array e 0) (some (.list items b)) = .array e N) :
    lspan 0 sls = N ∧ ∀ k len x k' vs, lstrOf (.array e N) (.list items b) = some (k, len, x, k', vs) →
      vs.length < N := by
  simp only [ldim] at hN
  rcases hsl0 : lobj dm ec E B (fun t _ => scalarTy t) lfuel (.array e (lmax dm)) 0 [] (.list items b)
    with _ | sls0
  · rw [hsl0] at hN; cases hN; exact absurd rfl hN0
  rw [hsl0] at hN
  injection hN with _ hN
  rcases hso : lstrOf (.array e N) (.list items b) with _ | ⟨k, len, x, k', vs⟩
  · simp only [lwholeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw.2 with hsc | hsp
    rotate_left
    · exact ⟨hsp, fun _ _ _ _ _ h => by simp_all⟩
    have h1 := (lok_scal lfuel).1 _ _ _ _ _ hsl (by
      simpa [List.all_eq_true, LScal] using hsc)
    rw [lobj_more (Nat.le_of_lt hNl) hso h1] at hsl0
    cases hsl0
    exact ⟨hN, fun _ _ _ _ _ h => by simp_all⟩
  · obtain ⟨he, hi, hx⟩ := lstrOf_some hso
    injection he with he1 he2
    subst he1 he2
    rcases hi with hi | ⟨b', hi⟩
    · cases hi
    injection hi with hi1 hi2
    subst hi1 hi2
    simp only [lfuel, lobj, hso] at hsl
    simp only [lfuel, lobj, lstrOf, hx, Option.map_some] at hsl0
    split at hsl
    · rename_i hfit
      simp only [hfit, ↓reduceIte] at hsl0
      have hle : vs.length ≤ N := by
        unfold lchars at hsl; split at hsl
        · cases hsl
        · omega
      have h1 := lspan_chars hsl0
      have h2 := lspan_chars hsl
      simp only [List.length_nil] at h1 h2
      rw [h2]
      rw [h1, ite_eq_left (by omega)] at hN
      simp only [List.length_append, List.length_singleton] at hN
      refine ⟨?_, fun _ _ _ _ vs' h => ?_⟩
      · split
        · simp only [List.length_append, List.length_singleton]; omega
        · omega
      · try rw [hso] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, -, -, rfl⟩ := h
        omega
    · cases hsl

/-- `ldim` keeps a type that is not an array of unknown size (§6.7.6.2p4). -/
theorem ldim_ne {ec : String → Option Int} {E : TypeEnv} {B : LBits} {t : CType} (i : Option Ast.Init) (h : ∀ e, t ≠ .array e 0) :
    ldim dm ec E B t i = t := by
  cases i with
  | none => rfl
  | some i =>
    cases t with
    | array e n =>
      cases n with
      | zero => exact absurd rfl (h e)
      | succ n => rfl
    | _ => rfl

/-- An array of the fragment has elements, fewer than `lmax`. -/
theorem laggOk_arr {E : TypeEnv} {M N : Nat} {e : CType}
    (h : laggOk dm E (M + 1) (.array e N) = true) : N ≠ 0 ∧ N < lmax dm := by
  simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hN0, hNm⟩, -⟩ := h
  exact ⟨hN0, by simp only [lmax]; omega⟩

/-- `ldim` keeps the declared type, or completes an array of unknown
size (§6.7.6.2p4, §6.7.9p22). -/
theorem ldim_cases (ec : String → Option Int) (E : TypeEnv) (B : LBits) (t : CType) (i : Option Ast.Init) :
    ldim dm ec E B t i = t ∨ ∃ e N, t = .array e 0 ∧ ldim dm ec E B t i = .array e N := by
  by_cases ht : ∀ e, t ≠ .array e 0
  · exact .inl (ldim_ne i ht)
  · obtain ⟨e, rfl⟩ : ∃ e, t = .array e 0 :=
      Classical.byContradiction fun hc' => ht fun e he => hc' ⟨e, he⟩
    right
    cases i with
    | none => exact ⟨e, 0, rfl, rfl⟩
    | some i =>
      simp only [ldim]
      split
      · exact ⟨e, _, rfl, rfl⟩
      · exact ⟨e, _, rfl, rfl⟩

/-- An expression initializes no array (§6.7.9p16): the type `ldim` gives
for a declaration with an expression of the fragment as its initializer
is the declared type. -/
theorem ldim_expr {σ : PEnv} {ec : String → Option Int} {t T : CType} {e : Ast.Expr}
    (hT : ldim dm ec σ.tags σ.bits t (some (.expr e)) = T) (hio : linitOk dm σ T e = true) : T = t := by
  by_cases ht : ∀ e', t ≠ .array e' 0
  · rw [← hT]; exact ldim_ne _ ht
  · exfalso
    obtain ⟨e', rfl⟩ : ∃ e', t = .array e' 0 :=
      Classical.byContradiction fun hc' => ht fun e' he => hc' ⟨e', he⟩
    have : ∃ N, T = .array e' N := by
      subst hT; simp only [ldim]; split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨N, rfl⟩ := this
    simp only [linitOk] at hio
    split at hio <;> simp_all

end safecc.Front.Sem
