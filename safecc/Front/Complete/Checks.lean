-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.OneTree
import safecc.Front.ScopeCheck
import safecc.Front.Taken

/-!
# The checks at the end of `parse` pass what is right

`parse` checks its result with `Tree.check`, `Scoping.right` and `taken`. The other direction of
`Scoping.right_sound`: a tree that obeys the rules of `Scoped` passes (`walk_complete`). And in a tree that is taken,
`atomicParen` is a matter of the tokens (`atomics_tokens`).
-/

namespace safecc.Front.Scoping

open safecc.Front

theorem wf_kids {x : NT} {ts : List Tree} (h : (Tree.node x ts).wf = true) : Tree.wfList ts = true := by
  obtain ⟨_, _, _, h⟩ := wf_node h; exact h

/-- A declaration with specifiers is no static assertion. -/
theorem declaration_plain {x : NT} (hx : x = .declaration ∨ x = .structDeclaration) {ss : Tree} {ds : List Tree}
    (h : oneType ss = true) (hw : ss.wf = true) : plain x (ss :: ds) = false := by
  cases hp : plain x (ss :: ds) with
  | false => rfl
  | true =>
    have : ∃ us, ss = .node .staticAssertDeclaration us := by
      have : (match ss :: ds with
          | [.node .staticAssertDeclaration _] => true
          | _ => false) = true := by rcases hx with rfl | rfl <;> exact hp
      split at this
      · rename_i e; cases e; exact ⟨_, rfl⟩
      · cases this
    obtain ⟨us, rfl⟩ := this
    rw [static_type rfl hw] at h; cases h

theorem scoped_plain {x : NT} {us : List Tree} {Γ Γ' : Names} (hw : Tree.wfList us = true) (hp : plain x us = true)
    (h : Scoped Γ (.node x us) Γ') : ScopedList Γ us Γ' := by
  cases h with
  | plain _ h => exact h
  | declaration ho => rw [declaration_plain (.inl rfl) ho (wfList_cons hw).1] at hp; cases hp
  | members ho => rw [declaration_plain (.inr rfl) ho (wfList_cons hw).1] at hp; cases hp
  | _ => cases hp

mutual
theorem walk_complete (t : Tree) {e : Env} {Γ Γ' : Names} (hw : t.wf = true) (hr : e.For Γ) (h : Scoped Γ t Γ') :
    ∃ e', walk t e = some e' ∧ e'.For Γ' := by
  cases h with
  | leaf => exact ⟨e, by rw [walk], hr⟩
  | @plain _ _ x ts hp h =>
    obtain ⟨e₁, h1, h2⟩ := spine_complete ts (fs := []) (wf_kids hw) hr h
    exact ⟨e₁, by unfold walk; rw [ite_eq_left hp, h1]; rfl, h2⟩
  | typedefName ht =>
    refine ⟨e, ?_, hr⟩
    unfold walk
    show (if e.typedef _ then some e else none) = _
    rw [hr.typedef, ht]; rfl
  | name ht =>
    refine ⟨e, ?_, hr⟩
    unfold walk
    show (if e.typedef _ then none else some e) = _
    rw [hr.typedef, ht]; rfl
  | @identifiers _ _ ts ha h =>
    obtain ⟨e₁, h1, h2⟩ := walkList_complete ts (wf_kids hw) hr h
    refine ⟨e₁, ?_, h2⟩
    unfold walk
    show (if _ then walkList ts e else none) = _
    rw [ite_eq_left, h1]
    rw [List.all_eq_true]
    intro u hu
    split
    · rw [hr.typedef, ha _ hu]; rfl
    · rfl
  | @enumerator _ _ x val h =>
    obtain ⟨e₁, h1, h2⟩ := walkList_complete val (wfList_cons (wf_kids hw)).2 hr h
    refine ⟨_, ?_, h2.declare x false⟩
    unfold walk
    show (walkList val e).map _ = _
    rw [h1]; rfl
  | @declaration _ _ _ ss ds ho h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete ss (wfList_cons (wf_kids hw)).1 hr h
    obtain ⟨e₂, h3, h4⟩ := initsSpine_complete ds (fs := []) (wfList_cons (wf_kids hw)).2 h2 h'
    refine ⟨e₂, ?_, h4⟩
    unfold walk
    rw [ite_eq_right (by rw [declaration_plain (.inl rfl) ho (wfList_cons (wf_kids hw)).1]; simp)]
    show (if oneType ss then (walk ss e).bind _ else none) = _
    rw [ho, h1]; exact h3
  | @members _ _ ss ds ho h =>
    cases h with
    | cons h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete ss (wfList_cons (wf_kids hw)).1 hr h
    obtain ⟨e₂, h3, h4⟩ := walkList_complete ds (wfList_cons (wf_kids hw)).2 h2 h'
    refine ⟨e₂, ?_, h4⟩
    unfold walk
    rw [ite_eq_right (by rw [declaration_plain (.inr rfl) ho (wfList_cons (wf_kids hw)).1]; simp)]
    show (if oneType ss then (walk ss e).bind _ else none) = _
    rw [ho, h1]; exact h3
  | @typeName _ _ ss ds ho h =>
    cases h with
    | cons h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete ss (wfList_cons (wf_kids hw)).1 hr h
    obtain ⟨e₂, h3, h4⟩ := walkList_complete ds (wfList_cons (wf_kids hw)).2 h2 h'
    refine ⟨e₂, ?_, h4⟩
    unfold walk
    show (if oneType ss then (walk ss e).bind _ else none) = _
    rw [ho, h1]; exact h3
  | @parameter _ _ _ ss d x ho h hn hb h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete ss (wfList_cons (wf_kids hw)).1 hr h
    obtain ⟨e₂, h3, h4⟩ := walk_complete d (wfList_cons (wfList_cons (wf_kids hw)).2).1 h2 h'
    refine ⟨_, ?_, h4.declare x false⟩
    unfold walk
    show (if oneType ss then (walk ss e).bind (param [d]) else none) = _
    rw [ho, h1]
    show param [d] e₁ = _
    rw [param, hn]
    show (if (_ && !(behindParen false d && e₁.typedef x)) = true then _ else _) = _
    rw [ite_eq_left, h3]
    · rfl
    · rw [h2.typedef]
      cases ht : Names.typedef _ x with
      | false => simp
      | true => simp [hb ht]
  | @unnamed _ _ ss ds ho hn h =>
    cases h with
    | cons h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete ss (wfList_cons (wf_kids hw)).1 hr h
    cases ds with
    | nil =>
      cases h'
      refine ⟨e₁, ?_, h2⟩
      unfold walk
      show (if oneType ss then (walk ss e).bind (param []) else none) = _
      rw [ho, h1]
      show param [] e₁ = _
      rw [param]
    | cons d ds =>
      cases h' with
      | cons h3 h4 =>
      obtain ⟨e₂, h5, h6⟩ := walk_complete d (wfList_cons (wfList_cons (wf_kids hw)).2).1 h2 h3
      obtain ⟨e₃, h7, h8⟩ := walkList_complete ds (wfList_cons (wfList_cons (wf_kids hw)).2).2 h6 h4
      refine ⟨e₃, ?_, h8⟩
      unfold walk
      show (if oneType ss then (walk ss e).bind (param (d :: ds)) else none) = _
      rw [ho, h1]
      show param (d :: ds) e₁ = _
      rw [param, hn d (by simp)]
      show (if _ then (walk d e₁).bind _ else none) = _
      rw [ite_eq_left, h5]
      · exact h7
      · rw [List.all_eq_true]; intro t ht; rw [hn t (by simp [ht])]; rfl
  | @parameters _ _ ts h =>
    obtain ⟨e₁, h1, h2⟩ := walkList_complete ts (wf_kids hw) (hr.into []) h
    refine ⟨e, ?_, hr⟩
    unfold walk
    show (walkList ts (e.into [])).map _ = _
    rw [h1]; rfl
  | @compound _ _ ts h =>
    obtain ⟨e₁, h1, h2⟩ := walkList_complete ts (wf_kids hw) (hr.into []) h
    refine ⟨e, ?_, hr⟩
    unfold walk
    show (walkList ts (e.into [])).map _ = _
    rw [h1]; rfl
  | @selection _ _ ts hd h =>
    obtain ⟨e₁, h1, h2⟩ := parts_complete ts (wf_kids hw) (hr.into []) h
    refine ⟨e, ?_, hr⟩
    unfold walk
    show (if dangling ts then none else (parts ts (e.into [])).map _) = _
    rw [hd, h1]; rfl
  | @iteration _ _ ts h =>
    obtain ⟨e₁, h1, h2⟩ := parts_complete ts (wf_kids hw) (hr.into []) h
    refine ⟨e, ?_, hr⟩
    unfold walk
    show (parts ts (e.into [])).map _ = _
    rw [h1]; rfl
  | @function _ _ _ _ ps ss d x body ho h h' hn hp hb =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete ss (wfList_cons (wf_kids hw)).1 hr h
    obtain ⟨e₂, h3, h4⟩ := walk_complete d (wfList_cons (wfList_cons (wf_kids hw)).2).1 h2 h'
    have h5 := params_complete d (wfList_cons (wfList_cons (wf_kids hw)).2).1 h2 hp
    obtain ⟨e₃, h6, h7⟩ := walkList_complete body (wfList_cons (wfList_cons (wf_kids hw)).2).2 ((h4.declare x false).into ps) hb
    refine ⟨_, ?_, h4.declare x false⟩
    unfold walk
    show (if oneType ss then (walk ss e).bind (fun e₁ => (walk d e₁).bind fun e₂ => (params d e₁).bind fun s => _) else none) = _
    rw [ho, h1]
    show (walk d e₁).bind _ = _
    rw [h3]
    show (params d e₁).bind _ = _
    rw [h5, hn]
    show (walkList body _).map _ = _
    rw [h6]; rfl
termination_by sizeOf t

theorem walkList_complete (ts : List Tree) {e : Env} {Γ Γ' : Names} (hw : Tree.wfList ts = true) (hr : e.For Γ) (h : ScopedList Γ ts Γ') :
    ∃ e', walkList ts e = some e' ∧ e'.For Γ' := by
  cases h with
  | nil => exact ⟨e, by rw [walkList], hr⟩
  | @cons _ _ _ t ts h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete t (wfList_cons hw).1 hr h
    obtain ⟨e₂, h3, h4⟩ := walkList_complete ts (wfList_cons hw).2 h2 h'
    exact ⟨e₂, by rw [walkList, h1]; exact h3, h4⟩
termination_by sizeOf ts

theorem spine_complete (ts : List Tree) {fs : List (Env → Option Env)} {e : Env} {Γ Γ' : Names} (hw : Tree.wfList ts = true) (hr : e.For Γ)
    (h : ScopedList Γ ts Γ') : ∃ e₁, spine ts fs e = steps fs e₁ ∧ e₁.For Γ' := by
  cases h with
  | nil => exact ⟨e, by rw [spine], hr⟩
  | @cons _ _ _ t ts h h' =>
    cases t with
    | leaf t =>
      cases h
      obtain ⟨e₁, h1, h2⟩ := walkList_complete ts (wfList_cons hw).2 hr h'
      exact ⟨e₁, by rw [spine, h1]; rfl, h2⟩
    | node x us =>
      by_cases hp : plain x us = true
      · have h3 : ScopedList _ us _ := scoped_plain (wf_kids (wfList_cons hw).1) hp h
        obtain ⟨e₁, h1, h2⟩ := spine_complete us (fs := walkList ts :: fs) (wf_kids (wfList_cons hw).1) hr h3
        obtain ⟨e₂, h4, h5⟩ := walkList_complete ts (wfList_cons hw).2 h2 h'
        exact ⟨e₂, by rw [spine, ite_eq_left hp, h1, steps, h4], h5⟩
      · obtain ⟨e₁, h1, h2⟩ := walk_complete (.node x us) (wfList_cons hw).1 hr h
        obtain ⟨e₂, h4, h5⟩ := walkList_complete ts (wfList_cons hw).2 h2 h'
        refine ⟨e₂, ?_, h5⟩
        rw [spine, ite_eq_right hp, h1]
        show (walkList ts e₁).bind _ = _
        rw [h4]; rfl
termination_by sizeOf ts

theorem parts_complete (ts : List Tree) {e : Env} {Γ Γ' : Names} (hw : Tree.wfList ts = true) (hr : e.For Γ) (h : Parts Γ ts Γ') :
    ∃ e', parts ts e = some e' ∧ e'.For Γ' := by
  cases h with
  | nil => exact ⟨e, by rw [parts], hr⟩
  | @block _ _ _ t ts hs h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete t (wfList_cons hw).1 (hr.into []) h
    obtain ⟨e₂, h3, h4⟩ := parts_complete ts (wfList_cons hw).2 hr h'
    exact ⟨e₂, by rw [parts, ite_eq_left hs, h1]; exact h3, h4⟩
  | @part _ _ _ t ts hs h h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete t (wfList_cons hw).1 hr h
    obtain ⟨e₂, h3, h4⟩ := parts_complete ts (wfList_cons hw).2 h2 h'
    exact ⟨e₂, by rw [parts, ite_eq_right (by simp [hs]), h1]; exact h3, h4⟩
termination_by sizeOf ts

theorem inits_complete {td : Bool} (t : Tree) {e : Env} {Γ Γ' : Names} (hw : t.wf = true) (hr : e.For Γ) (h : Inits td Γ t Γ') :
    ∃ e', inits td t e = some e' ∧ e'.For Γ' := by
  cases h with
  | leaf => exact ⟨e, by rw [inits], hr⟩
  | @list _ _ _ ts h =>
    obtain ⟨e₁, h1, h2⟩ := initsSpine_complete ts (fs := []) (wf_kids hw) hr h
    exact ⟨e₁, by rw [inits, h1]; rfl, h2⟩
  | @declarator _ _ _ _ d x val h hn h' =>
    obtain ⟨e₁, h1, h2⟩ := walk_complete d (wfList_cons (wf_kids hw)).1 hr h
    obtain ⟨e₂, h3, h4⟩ := walkList_complete val (wfList_cons (wf_kids hw)).2 (h2.declare x td) h'
    refine ⟨e₂, ?_, h4⟩
    rw [inits, h1, hn]; exact h3
termination_by sizeOf t

theorem initsList_complete {td : Bool} (ts : List Tree) {e : Env} {Γ Γ' : Names}
    (hw : Tree.wfList ts = true) (hr : e.For Γ) (h : InitsList td Γ ts Γ') :
    ∃ e', initsList td ts e = some e' ∧ e'.For Γ' := by
  cases h with
  | nil => exact ⟨e, by rw [initsList], hr⟩
  | @cons _ _ _ _ t ts h h' =>
    obtain ⟨e₁, h1, h2⟩ := inits_complete t (wfList_cons hw).1 hr h
    obtain ⟨e₂, h3, h4⟩ := initsList_complete ts (wfList_cons hw).2 h2 h'
    exact ⟨e₂, by rw [initsList, h1]; exact h3, h4⟩
termination_by sizeOf ts

theorem initsSpine_complete {td : Bool} (ts : List Tree) {fs : List (Env → Option Env)} {e : Env} {Γ Γ' : Names}
    (hw : Tree.wfList ts = true) (hr : e.For Γ) (h : InitsList td Γ ts Γ') : ∃ e₁, initsSpine td ts fs e = steps fs e₁ ∧ e₁.For Γ' := by
  cases h with
  | nil => exact ⟨e, by rw [initsSpine], hr⟩
  | @cons _ _ _ _ t ts h h' =>
    by_cases ht : ∃ us, t = .node .initDeclaratorList us
    · obtain ⟨us, rfl⟩ := ht
      cases h with
      | list h =>
      obtain ⟨e₁, h1, h2⟩ := initsSpine_complete us (fs := initsList td ts :: fs) (wf_kids (wfList_cons hw).1) hr h
      obtain ⟨e₂, h4, h5⟩ := initsList_complete ts (wfList_cons hw).2 h2 h'
      exact ⟨e₂, by rw [initsSpine, h1, steps, h4], h5⟩
    · obtain ⟨e₁, h1, h2⟩ := inits_complete t (wfList_cons hw).1 hr h
      obtain ⟨e₂, h4, h5⟩ := initsList_complete ts (wfList_cons hw).2 h2 h'
      refine ⟨e₂, ?_, h5⟩
      rw [initsSpine]
      · rw [h1]
        show (initsList td ts e₁).bind _ = _
        rw [h4]; rfl
      · exact fun us he => ht ⟨us, he⟩
termination_by sizeOf ts

theorem params_complete (t : Tree) {e : Env} {Γ : Names} {s : Scope} (hw : t.wf = true) (hr : e.For Γ) (h : Params Γ t s) :
    params t e = some s := by
  cases h with
  | leaf => rw [params]
  | @here _ _ d l r ts hn h =>
    have hk := (wfList_cons (wfList_cons (wfList_cons (wf_kids hw)).2).2).1
    obtain ⟨e₁, h1, h2⟩ := walkList_complete ts (wf_kids hk) (hr.into []) h
    cases d with
    | leaf => cases hn
    | node y us =>
      rw [params] <;> try (intros; simp_all; done)
      rw [ite_eq_left hn]
      show (walkList ts (e.into [])).map _ = _
      rw [h1, ← h2.top]; rfl
  | @none _ d ts hn hne =>
    cases d with
    | leaf => cases hn
    | node y us =>
      rw [params] <;> try (intros; simp_all; done)
  | @outer _ _ d ts hn hp h =>
    have := params_complete d (wfList_cons (wf_kids hw)).1 hr h
    unfold params
    split
    · rename_i e; cases e
    · rename_i e; cases e
    · rename_i e; cases e
    · rename_i e; cases e; cases hp
    · rename_i e; cases e
      rw [ite_eq_right (by simp [hn]), ite_eq_right (by simp [hp])]; exact this
    · rename_i hne e; cases e; exact absurd rfl (hne _ _ rfl)
  | @paren _ _ d r h => rw [params]; exact params_complete d (wfList_cons (wfList_cons (wf_kids hw)).2).1 hr h
  | @declarator _ _ d h => rw [params]; exact params_complete d (wfList_cons (wf_kids hw)).1 hr h
  | @pointer _ _ p d h => rw [params]; exact params_complete d (wfList_cons (wfList_cons (wf_kids hw)).2).1 hr h
termination_by sizeOf t
end

/-! ## `_Atomic` before a parenthesis -/

/-- No `_Atomic` stands directly before a `(` (§6.7.2.4p4). -/
def noAtomic : List Token → Bool
  | .kw "_Atomic" :: .punct "(" :: _ => false
  | _ :: r => noAtomic r
  | [] => true

/-- A token with whether it is `_Atomic`. -/
def mark (t : Token) : Token × Bool := (t, t == .kw "_Atomic")

theorem marked_tokens (l : List Token) : markedParen (l.map mark) = !noAtomic l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t = .kw "_Atomic"
    · subst h
      cases l with
      | nil => rfl
      | cons t l =>
        by_cases h' : t = .punct "("
        · subst h'; rfl
        · have h1 : noAtomic (.kw "_Atomic" :: t :: l) = noAtomic (t :: l) := by
            rw [noAtomic]; intro r _ e; exact h' (List.cons.inj e).1
          rw [h1, ← ih, List.map_cons, List.map_cons, markedParen]
          intros; simp_all [mark]
    · have h1 : noAtomic (t :: l) = noAtomic l := by
        rw [noAtomic]; intro r e; exact absurd e h
      have h2 : mark t = (t, false) := by unfold mark; rw [show (t == .kw "_Atomic") = false by simpa using h]
      rw [h1, ← ih, List.map_cons, h2, markedParen]
      simp

theorem atomic_prods {x : NT} {ss : List Sym} (h : ss ∈ prods x) (ha : .t (.kw "_Atomic") ∈ ss) :
    x = .atomicTypeSpecifier ∨ x = .typeQualifier ∧ ss = [.t (.kw "_Atomic")] := by
  have : (nts.all fun x => (prods x).all fun ss => !ss.contains (.t (.kw "_Atomic")) || decide (x = .atomicTypeSpecifier) ||
      decide (x = .typeQualifier ∧ ss = [.t (.kw "_Atomic")])) = true := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 this x (mem_nts x)) ss h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this with (h1 | h1) | h1
  · rw [List.contains_iff_mem.2 ha] at h1; cases h1
  · exact .inl h1
  · exact .inr h1

mutual
/-- In a tree that is taken, each `_Atomic` is a type qualifier. -/
theorem atomics_tokens (t : Tree) (x : NT) (hr : t.root (.n x) = true) (hw : t.wf = true) (ht : taken t = true)
    (acc : List (Token × Bool)) : atomics t acc = t.yield.map mark ++ acc := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, h1, h2, h3⟩ := wf_node hw
  simp only [taken, Bool.and_eq_true, Bool.not_eq_true'] at ht
  unfold atomics
  split
  · rename_i e; cases e
  · rename_i e; cases e; simp [yield_node, yields_cons, yields_nil, yield_leaf, mark]
  · rename_i hne e; cases e
    rw [yield_node]
    refine atomicsList_tokens ts ss h2 h3 ht.2 (fun h => ?_) _
    rcases atomic_prods h1 h with rfl | ⟨rfl, rfl⟩
    · exact absurd ht.1 (by simp [refused])
    · obtain ⟨u, us, rfl, h4, h5⟩ := roots_cons h2
      cases roots_nil h5
      obtain ⟨k, rfl, hk⟩ := root_t h4
      cases k <;> simp [Term.matches] at hk
      subst hk
      exact hne rfl rfl
termination_by sizeOf t

theorem atomicsList_tokens (ts : List Tree) (ss : List Sym) (hr : Tree.roots ss ts = true) (hw : Tree.wfList ts = true)
    (ht : takenList ts = true) (ha : .t (.kw "_Atomic") ∉ ss) (acc : List (Token × Bool)) :
    atomicsList ts acc = (yields ts).map mark ++ acc := by
  cases ts with
  | nil => simp [atomicsList, yields_nil]
  | cons t ts =>
    cases ss with
    | nil => cases roots_nil hr
    | cons s ss =>
      simp only [Tree.roots, Bool.and_eq_true] at hr
      obtain ⟨h1, h2⟩ := wfList_cons hw
      simp only [takenList, Bool.and_eq_true] at ht
      rw [atomicsList, atomicsList_tokens ts ss hr.2 h2 ht.2 (fun h => ha (List.mem_cons_of_mem _ h)), yields_cons,
        List.map_append, List.append_assoc]
      cases s with
      | n x => exact atomics_tokens t x hr.1 h1 ht.1 _
      | t c =>
        obtain ⟨k, rfl, hk⟩ := root_t hr.1
        rw [atomics, yield_leaf]
        have : k ≠ .kw "_Atomic" := by
          rintro rfl
          cases c <;> simp [Term.matches] at hk
          subst hk; exact ha (by simp)
        simp [mark, this]
termination_by sizeOf ts
end

/-- So `atomicParen` is a matter of the tokens. -/
theorem atomicParen_tokens {t : Tree} {x : NT} (hr : t.root (.n x) = true) (hw : t.wf = true) (ht : taken t = true) :
    atomicParen t = !noAtomic t.yield := by
  unfold atomicParen
  rw [atomics_tokens t x hr hw ht, List.append_nil, marked_tokens]

/-- A tree that the standard means passes the check. -/
theorem right_complete {t : Tree} {Γ : Names} (hw : t.wf = true) (h : Scoped initial t Γ) (ha : atomicParen t = false) :
    right t = true := by
  obtain ⟨e, h1, -⟩ := walk_complete t hw initial_for h
  unfold right; rw [h1, ha]; rfl

end safecc.Front.Scoping
