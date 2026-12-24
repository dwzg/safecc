-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LDim

/-!
# The initializer list of a compound literal

A compound literal initializes its object (`linitF`, §6.5.2.5p4) with
what the semantics knows of the expressions of its list, two tables
(`qtyTab`, `qrunTab`). Here that is shown to be the initialization of an
object that a declaration declares (`linitI`, `linitIOk`): the tables
have the classification and the value of each expression of the list
(`tabE_map`), and the leaves of the list ask for no other (`lobj_congr`,
`lobj_mem`).
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel}

/-- The expressions of an initializer list, those of the lists in it too
(§6.7.9), without the constant expressions of designators. -/
def itemExprs : List Ast.InitItem → List Ast.Expr
  | [] => []
  | .mk _ (.expr e) :: rest => e :: itemExprs rest
  | .mk _ (.list items _) :: rest => itemExprs items ++ itemExprs rest

/-- The expressions of an initializer. -/
def initExprs : Ast.Init → List Ast.Expr
  | .expr e => [e]
  | .list items _ => itemExprs items

theorem itemExprs_cons {ds : List Ast.Designator} {i : Ast.Init} {rest : List Ast.InitItem} :
    itemExprs (.mk ds i :: rest) = initExprs i ++ itemExprs rest := by
  cases i <;> simp [itemExprs, initExprs]

theorem tabE_map {α : Type} (d : α) (g : Ast.Expr → α) {e : Ast.Expr} :
    ∀ {L : List Ast.Expr}, e ∈ L → tabE d (L.map fun e => (e, g e)) e = g e
  | x :: L, h => by
    simp only [List.map_cons, tabE]
    split
    · rename_i hx; rw [Ast.eqE_iff.1 hx]
    · rename_i hx
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd (Ast.eqE_refl _) hx
      · exact tabE_map d g h

theorem qtyTab_eq (σ : PEnv) : ∀ items : List Ast.InitItem,
    qtyTab dm σ items = (itemExprs items).map fun e => (e, qty dm σ e)
  | [] => by simp [qtyTab, itemExprs]
  | .mk _ (.expr e) :: rest => by simp [qtyTab, itemExprs, qtyTab_eq σ rest]
  | .mk _ (.list items _) :: rest => by
    simp [qtyTab, itemExprs, qtyTab_eq σ items, qtyTab_eq σ rest]

theorem qrunTab_eq (σ : PEnv) : ∀ items : List Ast.InitItem,
    qrunTab dm σ items = (itemExprs items).map fun e => (e, fun m => qval dm σ m e)
  | [] => by simp [qrunTab, itemExprs]
  | .mk _ (.expr e) :: rest => by simp [qrunTab, itemExprs, qrunTab_eq σ rest, qval]
  | .mk _ (.list items _) :: rest => by
    simp [qrunTab, itemExprs, qrunTab_eq σ items, qrunTab_eq σ rest]

/-- The leaves that give values, but for the characters of string
literals, are of expressions in `L`. -/
def LeavesIn (L : List Ast.Expr) (ls : List LLeaf) : Prop := ∀ l ∈ ls, l.pk = none → l.e ∈ L

theorem LeavesIn.nil {L : List Ast.Expr} : LeavesIn L [] := fun _ h => by cases h

theorem LeavesIn.mono {L L' : List Ast.Expr} {ls : List LLeaf} (h : LeavesIn L ls)
    (hs : ∀ x ∈ L, x ∈ L') : LeavesIn L' ls := fun l hl hp => hs _ (h l hl hp)

theorem LeavesIn.lover {dm : DataModel} {E : TypeEnv} {L : List Ast.Expr} {ls : List LLeaf}
    (h : LeavesIn L ls) : LeavesIn L (lover dm E ls) := fun l hl hp => h l (lover_sub hl) hp

theorem LeavesIn.append {L : List Ast.Expr} {a b : List LLeaf} (ha : LeavesIn L a)
    (hb : LeavesIn L b) : LeavesIn L (a ++ b) := fun l hl =>
  (List.mem_append.1 hl).elim (ha l) (hb l)

theorem LeavesIn.lmark {L : List Ast.Expr} {t : CType} {off j : Nat} {path : List LStep} :
    LeavesIn L (lmark t off path j) := by
  unfold Sem.lmark
  split
  · intro l hl hp
    simp only [List.mem_singleton] at hl
    subst hl; cases hp
  · exact LeavesIn.nil

theorem LeavesIn.bits {L : List Ast.Expr} {bf : Option (Nat × Nat)} {ls : List LLeaf}
    (h : LeavesIn L ls) : LeavesIn L (lbits bf ls) := by
  intro l hl hp
  cases bf with
  | none => exact h l hl hp
  | some b =>
    simp only [lbits, List.mem_map] at hl
    obtain ⟨l0, h0, rfl⟩ := hl
    exact h l0 h0 hp

theorem LeavesIn.chars {E : TypeEnv} {k : IntKind} {len off : Nat} {path : List LStep}
    {x : Ast.Expr} {vs : List Nat} {ls : List LLeaf} (h : lchars dm E k len off path x vs = some ls) :
    LeavesIn [x] ls := by
  unfold lchars at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    intro l hl _
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hl
    simp

section
variable {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok ok' : CType → Ast.Expr → Bool}

/-- One step of `litems`: the leaves of a subobject, then of the rest. -/
theorem leavesIn_step {L Lr : List Ast.Expr} {t : CType} {off j : Nat} {path : List LStep}
    {bf : Option (Nat × Nat)} {a : List LLeaf} {o : Option (List LLeaf × List Ast.InitItem)}
    {ls : List LLeaf} {r : List Ast.InitItem} (ha : LeavesIn L a) (hr : ∀ x ∈ Lr, x ∈ L)
    (ho : ∀ b r, o = some (b, r) → LeavesIn Lr b ∧ ∀ x ∈ itemExprs r, x ∈ Lr)
    (h : o.map (fun r => (lmark t off path j ++ lbits bf a ++ r.1, r.2)) = some (ls, r)) :
    LeavesIn L ls ∧ ∀ x ∈ itemExprs r, x ∈ L := by
  obtain ⟨⟨b, r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨h3, h4⟩ := ho _ _ h1
  exact ⟨(LeavesIn.lmark.append ha.bits).append (h3.mono hr), fun x hx => hr x (h4 x hx)⟩

/-- The leaves of an initializer are of its expressions, and what a list
without braces leaves over is of the initializers it had. -/
theorem lobj_mem : ∀ n : Nat,
    (∀ t off path i ls, lobj dm ec E B ok n t off path i = some ls → LeavesIn (initExprs i) ls) ∧
    (∀ t off path items b f ls r, llist dm ec E B ok n t off path items b f = some (ls, r) →
      LeavesIn (itemExprs items) ls ∧ ∀ x ∈ itemExprs r, x ∈ itemExprs items) ∧
    (∀ t off path items b f idx count ls r,
      litems dm ec E B ok n t off path items b f idx count = some (ls, r) →
      LeavesIn (itemExprs items) ls ∧ ∀ x ∈ itemExprs r, x ∈ itemExprs items)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [lobj] at h, fun _ _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lobj_mem n
    refine ⟨fun t off path i ls h => ?_, fun t off path items b f ls r h => ?_,
      fun t off path items b f idx count ls r h => ?_⟩
    · simp only [lobj] at h
      split at h
      · rename_i hso
        obtain ⟨-, hi, -⟩ := lstrOf_some hso
        split at h
        · refine (LeavesIn.chars h).mono fun x hx => ?_
          rcases hi with rfl | ⟨b, rfl⟩ <;> simpa [initExprs, itemExprs] using hx
        · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · rename_i hl
              simp only [Option.some.injEq] at h
              subst h
              exact (ihL _ _ _ _ _ _ _ _ hl).1
            · cases h
        · split at h
          · cases h
          · split at h
            · rename_i hl
              simp only [Option.some.injEq] at h
              subst h
              exact (ihL _ _ _ _ _ _ _ _ hl).1
            · cases h
        · cases h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            intro l hl _
            simp only [List.mem_singleton] at hl
            subst hl
            simp [initExprs]
          · cases h
        · refine (ihO _ _ _ _ _ h).mono fun x hx => ?_
          simpa [initExprs, itemExprs_cons, itemExprs] using hx
        · cases h
    · simp only [llist] at h
      split at h
      · exact ihI _ _ _ _ _ _ _ _ _ _ h
      · cases h
    · rcases items with _ | ⟨⟨desig, i⟩, rest⟩
      · simp only [litems, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2]; exact ⟨LeavesIn.nil, fun x hx => hx⟩
      simp only [litems] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2]; exact ⟨LeavesIn.nil, fun x hx => hx⟩
      split at h
      · cases h
      rename_i j d' _
      split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, ← h.2]; exact ⟨LeavesIn.nil, fun x hx => hx⟩
      split at h
      · cases h
      split at h
      · split at h
        · rename_i ls1 r1 hl
          obtain ⟨h1, h2⟩ := ihL _ _ _ _ _ _ _ _ hl
          simp only [itemExprs_cons] at h1 h2 ⊢
          exact leavesIn_step h1 h2 (fun a b hr => ihI _ _ _ _ _ _ _ _ _ _ hr) h
        · cases h
      split at h
      · split at h
        · rename_i ls1 r1 hl
          split at h
          · cases h
          obtain ⟨h1, h2⟩ := ihL _ _ _ _ _ _ _ _ hl
          simp only [itemExprs_cons] at h1 h2 ⊢
          exact leavesIn_step h1 h2 (fun a b hr => ihI _ _ _ _ _ _ _ _ _ _ hr) h
        · cases h
      · split at h
        · rename_i ls1 hl
          simp only [itemExprs_cons]
          exact leavesIn_step ((ihO _ _ _ _ _ hl).mono fun x hx => List.mem_append_left _ hx)
            (fun x hx => List.mem_append_right _ hx) (fun a b hr => ihI _ _ _ _ _ _ _ _ _ _ hr) h
        · cases h

theorem lelide_congr {i : Ast.Init} (t : CType) (h : ∀ t, ∀ x ∈ initExprs i, ok' t x = ok t x) :
    lelide ok' i t = lelide ok i t := by
  unfold lelide
  split
  · rfl
  · rw [h _ _ (by simp [initExprs])]
  · rfl

/-- The leaves of an initializer depend on what may initialize a subobject
only for its expressions. -/
theorem lobj_congr : ∀ n : Nat,
    (∀ t off path i, (∀ t, ∀ x ∈ initExprs i, ok' t x = ok t x) →
      lobj dm ec E B ok' n t off path i = lobj dm ec E B ok n t off path i) ∧
    (∀ t off path items b f, (∀ t, ∀ x ∈ itemExprs items, ok' t x = ok t x) →
      llist dm ec E B ok' n t off path items b f = llist dm ec E B ok n t off path items b f) ∧
    (∀ t off path items b f idx count, (∀ t, ∀ x ∈ itemExprs items, ok' t x = ok t x) →
      litems dm ec E B ok' n t off path items b f idx count =
        litems dm ec E B ok n t off path items b f idx count)
  | 0 => ⟨fun _ _ _ _ _ => by simp [lobj], fun _ _ _ _ _ _ _ => by simp [llist],
      fun _ _ _ _ _ _ _ _ _ => by simp [litems]⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lobj_congr n
    refine ⟨fun t off path i h => ?_, fun t off path items b f h => ?_,
      fun t off path items b f idx count h => ?_⟩
    · simp only [lobj]
      split
      · rfl
      · split
        · rw [ihL _ _ _ _ _ _ (by simpa [initExprs] using h)]
        · rw [ihL _ _ _ _ _ _ (by simpa [initExprs] using h)]
        · rfl
        · rw [h _ _ (by simp [initExprs])]
        · exact ihO _ _ _ _ (by simpa [initExprs, itemExprs_cons, itemExprs] using h)
        · rfl
    · simp only [llist]
      split
      · exact ihI _ _ _ _ _ _ _ _ h
      · rfl
    · rcases items with _ | ⟨⟨desig, i⟩, rest⟩
      · simp [litems]
      have hc : ∀ ds, ∀ t, ∀ x ∈ itemExprs (.mk ds i :: rest), ok' t x = ok t x := by
        intro ds; simpa only [itemExprs_cons] using h
      have hi : ∀ t, ∀ x ∈ initExprs i, ok' t x = ok t x := fun t x hx =>
        h t x (by rw [itemExprs_cons]; exact List.mem_append_left _ hx)
      have hr : ∀ t, ∀ x ∈ itemExprs rest, ok' t x = ok t x := fun t x hx =>
        h t x (by rw [itemExprs_cons]; exact List.mem_append_right _ hx)
      simp only [litems]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rw [ihL _ _ _ _ _ _ (hc _)]
        split
        · rename_i ls1 r1 hl
          rw [ihI _ _ _ _ _ _ _ _ fun t x hx => hc _ t x (((lobj_mem n).2.1 _ _ _ _ _ _ _ _ hl).2 x hx)]
        · rfl
      rw [lelide_congr _ hi]
      split
      · rw [ihL _ _ _ _ _ _ (hc _)]
        split
        · rename_i ls1 r1 hl
          rw [ihI _ _ _ _ _ _ _ _ fun t x hx => hc _ t x (((lobj_mem n).2.1 _ _ _ _ _ _ _ _ hl).2 x hx)]
        · rfl
      · rw [ihO _ _ _ _ hi, ihI _ _ _ _ _ _ _ _ hr]

/-- With more fuel an initializer has the same leaves. -/
theorem lobj_mono : ∀ n : Nat,
    (∀ t off path i ls, lobj dm ec E B ok n t off path i = some ls →
      lobj dm ec E B ok (n + 1) t off path i = some ls) ∧
    (∀ t off path items b f r, llist dm ec E B ok n t off path items b f = some r →
      llist dm ec E B ok (n + 1) t off path items b f = some r) ∧
    (∀ t off path items b f idx count r,
      litems dm ec E B ok n t off path items b f idx count = some r →
      litems dm ec E B ok (n + 1) t off path items b f idx count = some r)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [lobj] at h, fun _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lobj_mono n
    refine ⟨fun t off path i ls h => ?_, fun t off path items b f r h => ?_,
      fun t off path items b f idx count r h => ?_⟩
    · rw [lobj.eq_def] at h ⊢
      dsimp only at h ⊢
      split at h
      · exact h
      · split at h
        · split at h
          · cases h
          split at h
          · rename_i he _ _ hl
            simp only [he, Bool.false_eq_true, ↓reduceIte, ihL _ _ _ _ _ _ _ hl]
            exact h
          · cases h
        · split at h
          · cases h
          split at h
          · rename_i he _ _ hl
            simp only [he, Bool.false_eq_true, ↓reduceIte, ihL _ _ _ _ _ _ _ hl]
            exact h
          · cases h
        · cases h
        · exact h
        · exact ihO _ _ _ _ _ h
        · cases h
    · rw [llist.eq_def] at h ⊢
      dsimp only at h ⊢
      split at h
      · exact ihI _ _ _ _ _ _ _ _ _ h
      · cases h
    · rcases items with _ | ⟨⟨desig, i⟩, rest⟩
      · simpa [litems] using h
      have step : ∀ {a : List LLeaf} {items b f idx r},
          (litems dm ec E B ok n t off path items b f idx count).map
            (fun r => (a ++ r.1, r.2)) = some r →
          (litems dm ec E B ok (n + 1) t off path items b f idx count).map
            (fun r => (a ++ r.1, r.2)) = some r := by
        intro a items b f idx r h
        obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.1 h
        rw [ihI _ _ _ _ _ _ _ _ _ h1]; simpa using h2
      rw [litems.eq_def] at h ⊢
      dsimp only at h ⊢
      split at h
      · rename_i hc; simp only [hc, ↓reduceIte]; exact h
      rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split at h
      · cases h
      split at h
      · rename_i hf; simp only [hf, ↓reduceIte]; exact h
      rename_i hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split at h
      · cases h
      split at h
      · rename_i hd
        simp only [hd, ↓reduceIte]
        split at h
        · rename_i hl
          rw [ihL _ _ _ _ _ _ _ hl]
          exact step h
        · cases h
      rename_i hd
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i he
        simp only [he, ↓reduceIte]
        split at h
        · rename_i hl
          rw [ihL _ _ _ _ _ _ _ hl]
          split at h
          · cases h
          rename_i hlen
          simp only [hlen, ↓reduceIte]
          exact step h
        · cases h
      · rename_i he
        simp only [he, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hl
          rw [ihO _ _ _ _ _ hl]
          exact step h
        · cases h

theorem lobj_mono_le {n m : Nat} (h : n ≤ m) {t : CType} {off : Nat} {path : List LStep}
    {i : Ast.Init} {ls : List LLeaf} (hl : lobj dm ec E B ok n t off path i = some ls) :
    lobj dm ec E B ok m t off path i = some ls := by
  induction h with
  | refl => exact hl
  | step _ ih => exact (lobj_mono _).1 _ _ _ _ _ ih

end

/-! ## The initialization of the object of a compound literal -/

section
variable {σ : PEnv} {Q : Ast.Expr → Option Cl} {V : Ast.Expr → Mem → Except Err (SV × Mem × BFoot)}

theorem linitOkQ_eq {t : CType} {e : Ast.Expr} (h : Q e = qty dm σ e) :
    linitOkQ dm σ Q t e = linitOk dm σ t e := by
  simp only [linitOkQ, linitOk, h]
  rfl

theorem lokQ_eq {t : CType} {e : Ast.Expr} (h : Q e = qty dm σ e) :
    lokQ dm σ Q t e = lok dm σ t e := by
  simp only [lokQ, lok, linitOkQ_eq h]

/-- An initializer of a compound literal is of the fragment where it is
as that of a declaration. -/
theorem linitIOkQ_eq {t : CType} {i : Ast.Init} (h : ∀ x ∈ initExprs i, Q x = qty dm σ x) :
    linitIOkQ dm σ Q t i = linitIOk dm σ t i := by
  cases i with
  | expr e =>
    have he := h e (by simp [initExprs])
    simp only [linitIOkQ, linitIOk, linitOkQ_eq he, he]
  | list items b =>
    simp only [linitIOkQ, linitIOk]
    rw [(lobj_congr (ok := lok dm σ) lfuel).1 _ _ _ _ fun t x hx => lokQ_eq (h x hx)]
    rcases hl : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with _ | ls0
    · rfl
    · have e : (ls0.all fun l => l.pk.isSome || aggFree σ (Q l.e)) =
          ls0.all fun l => l.pk.isSome || aggFree σ (qty dm σ l.e) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun l => imp_congr_right fun hm => ?_
        rcases hp : l.pk with _ | j
        · rw [h _ ((lobj_mem lfuel).1 _ _ _ _ _ hl l hm hp)]
        · simp
      simp only [e]
      rfl

theorem lstoreF_ok {m m' : Mem} {f : BFoot} {t : CType}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h : lstoreF dm σ m t r1 r2 = .ok (m', f)) :
    lstore dm σ m t r1 r2 = .ok m' := by
  unfold lstoreF at h
  unfold lstore
  revert h
  generalize qstore dm σ t false r1 r2 _ m = o
  cases o with
  | error _ => intro h; cases h
  | ok r => intro h; cases h; rfl

/-- A sequence point before the store takes nothing from it. -/
theorem lstore_settled {m m' : Mem} {t : CType} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h : lstore dm σ m t r1 r2 = .ok m') : lstore dm σ m t r1 (settled r2) = .ok m' := by
  unfold lstore qstore at h ⊢
  cases h1 : r1 m with
  | error e => simp only [h1, bind, Except.bind] at h; cases h
  | ok x =>
  obtain ⟨p, m1, f1⟩ := x
  cases h2 : r2 m1 with
  | error e => simp only [h1, h2, bind, Except.bind] at h; cases h
  | ok y =>
  obtain ⟨v, m2, f2⟩ := y
  simp only [h1, h2, settled, bind, Except.bind, pure, Except.pure] at h ⊢
  split at h
  · cases h
  rename_i hc
  have hc' : (f1.clash f2.settle || hits [(p.toPtr, szOf dm σ.tags t)] (f1.pend ++ f2.settle.pend) ||
      (false && hits [(p.toPtr, szOf dm σ.tags t)] f2.settle.wr)) = false := by
    simp only [BFoot.clash, BFoot.settle, hits, List.any_cons, List.any_nil, List.any_append, List.append_nil,
      Bool.false_and, Bool.or_false, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨hc.1, hc.2.1⟩
  simp only [hc', Bool.false_eq_true, ↓reduceIte]
  revert h
  generalize lift _ = o
  cases o with
  | error e => intro h; cases h
  | ok z => intro h; exact h

theorem lleavesF_ok {L : List Ast.Expr} (hQ : ∀ x ∈ L, Q x = qty dm σ x)
    (hV : ∀ x ∈ L, V x = fun m => qval dm σ m x) {p : Pointer} :
    ∀ {ls : List LLeaf} {m m' : Mem} {f : BFoot}, LeavesIn L ls →
      lleavesF dm σ Q V p ls m = .ok (m', f) → lleaves dm σ p ls m = .ok m'
  | [], _, _, _, _, h => by cases h; rfl
  | l :: ls, m, m', f, hin, h => by
    have hin' : LeavesIn L ls := fun l' h' => hin l' (List.mem_cons_of_mem _ h')
    simp only [lleavesF] at h
    simp only [lleaves]
    rcases hp : l.pk with _ | j <;> simp only [hp] at h ⊢
    · have hl := hin l List.mem_cons_self hp
      have hv : lvalV V l = lval dm σ l := by
        funext m0; simp only [lvalV, lval, hV _ hl]; rfl
      rcases hb : l.bf with _ | ⟨bit, w⟩ <;> simp only [hb] at h ⊢
      · rw [hQ _ hl, hv] at h
        simp only [bind, Except.bind] at h ⊢
        split at h
        · cases h
        rename_i v hv1
        rw [lstoreF_ok hv1]
        split at h
        · cases h
        rename_i v2 hv2
        cases h
        exact lleavesF_ok hQ hV hin' hv2
      · rw [hQ _ hl, hv] at h
        split at h
        · rename_i hk hs
          simp only [bind, Except.bind] at h ⊢
          split at h
          · cases h
          rename_i v hv1
          split at h
          · cases h
          rename_i v2 hv2
          cases h
          rw [hk, hs]; simp only [hv1]
          exact lleavesF_ok hQ hV hin' hv2
        · rename_i hn
          cases h
          split
          · rename_i h1 h2; exact absurd h2 (hn _ _ h1)
          · rfl
    · exact lleavesF_ok hQ hV hin' h

/-- **The initialization of the object of a compound literal** changes the
memory as that of an object that a declaration with the same initializer
declares (§6.5.2.5p4, §6.7.9). -/
theorem linitF_ok {t : CType} {p : Pointer} {i : Ast.Init} {m m' : Mem} {f : BFoot}
    (hQ : ∀ x ∈ initExprs i, Q x = qty dm σ x)
    (hV : ∀ x ∈ initExprs i, V x = fun m => qval dm σ m x)
    (h : linitF dm σ Q V m t p i = .ok (m', f)) : linitI dm σ m t p i = .ok m' := by
  cases i with
  | expr e =>
    have he : e ∈ initExprs (.expr e) := by simp [initExprs]
    simp only [linitF, hQ e he, hV e he] at h
    exact lstore_settled (lstoreF_ok h)
  | list items b =>
    simp only [linitF] at h
    rw [(lobj_congr (ok := lok dm σ) lfuel).1 _ _ _ _ fun t x hx => lokQ_eq (hQ x hx)] at h
    simp only [linitI]
    split at h
    · rename_i ls hls
      simp only [hls, bind, Except.bind] at h ⊢
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rename_i v hv
      cases h
      exact lleavesF_ok hQ hV ((lobj_mem lfuel).1 _ _ _ _ _ hls).lover hv
    · rename_i hls
      cases h; simp only [hls]
end

end safecc.Front.Sem
