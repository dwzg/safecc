-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import safecc.Front.Scoping

/-!
# A check of the rules of scopes

`right t` decides whether the rules of `safecc.Front.Scoping` hold of a derivation tree `t` of a
translation unit; `right_sound` is the direction that the parser needs. `parse` runs it on its result.

Each function gives what holds behind a tree, or nothing if a rule is broken. The tree of a long list
is as deep as the list is long, by its first children (`translation-unit: translation-unit
external-declaration`). `spine` goes down them in a loop, and keeps what is to do for the others, so the
stack does not grow with the length of a list. An `Env` stands for the scopes: it has the visible
declaration of each identifier in a tree, since a program can declare many at file scope.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- The identifiers that are visible, each a typedef name or not, and what is declared in the innermost
scope. -/
structure Env where
  names : Std.TreeMap String Bool
  top : Scope

/-- Whether `x` is a typedef name. -/
def Env.typedef (e : Env) (x : String) : Bool := e.names.getD x false

/-- `x` is declared in the innermost scope. -/
def Env.declare (x : String) (td : Bool) (e : Env) : Env :=
  { names := e.names.insert x td, top := (x, td) :: e.top }

/-- A new scope in which `s` is declared. -/
def Env.into (s : Scope) (e : Env) : Env :=
  { names := s.foldr (fun p m => m.insert p.1 p.2) e.names, top := s }

/-- One step after the other. -/
def steps : List (Env → Option Env) → Env → Option Env
  | [], e => some e
  | f :: fs, e =>
    match f e with
    | some e₁ => steps fs e₁
    | none => none

mutual
/-- What holds behind a tree. -/
def walk : Tree → Env → Option Env
  | .leaf _, e => some e
  | .node x ts, e =>
    if plain x ts then spine ts [] e
    else match x, ts with
      | .typedefName, [.leaf (.ident y)] => if e.typedef y then some e else none
      | .primaryExpression, [.leaf (.ident y)] => if e.typedef y then none else some e
      | .identifierList, ts =>
        if ts.all fun | .leaf (.ident y) => !e.typedef y | _ => true then walkList ts e else none
      | .enumerator, .node .enumerationConstant [.leaf (.ident y)] :: val =>
        (walkList val e).map (·.declare y false)
      | .declaration, ss :: ds =>
        if oneType ss then (walk ss e).bind (initsSpine (hasTypedef ss) ds []) else none
      | .structDeclaration, ss :: ds =>
        if oneType ss then (walk ss e).bind (walkList ds) else none
      | .typeName, ss :: ds =>
        if oneType ss then (walk ss e).bind (walkList ds) else none
      | .parameterDeclaration, ss :: ds =>
        if oneType ss then (walk ss e).bind (param ds) else none
      | .parameterTypeList, ts => (walkList ts (e.into [])).map fun _ => e
      | .compoundStatement, ts => (walkList ts (e.into [])).map fun _ => e
      | .selectionStatement, ts =>
        if dangling ts then none else (parts ts (e.into [])).map fun _ => e
      | .iterationStatement, ts => (parts ts (e.into [])).map fun _ => e
      | .functionDefinition, ss :: d :: body =>
        if oneType ss then
          (walk ss e).bind fun e₁ => (walk d e₁).bind fun e₂ => (params d e₁).bind fun s =>
            match nameOf d with
            | some y => (walkList body ((e₂.declare y false).into s)).map fun _ => e₂.declare y false
            | none => none
        else none
      | _, _ => none

/-- The same for trees from left to right. -/
def walkList : List Tree → Env → Option Env
  | [], e => some e
  | t :: ts, e => (walk t e).bind (walkList ts)

/-- What holds behind the trees and the steps after them. -/
def spine : List Tree → List (Env → Option Env) → Env → Option Env
  | [], fs, e => steps fs e
  | .leaf _ :: ts, fs, e => (walkList ts e).bind (steps fs)
  | .node x us :: ts, fs, e =>
    if plain x us then spine us (walkList ts :: fs) e
    else (walk (.node x us) e).bind fun e₁ => (walkList ts e₁).bind (steps fs)

/-- For what stands behind the specifiers of a parameter. -/
def param : List Tree → Env → Option Env
  | [], e => some e
  | d :: ds, e =>
    match nameOf d with
    | some y =>
      if ds.isEmpty && !(behindParen false d && e.typedef y) then
        (walk d e).map (·.declare y false)
      else none
    | none => if ds.all fun t => (nameOf t).isNone then (walk d e).bind (walkList ds) else none

/-- For the parts of a selection or iteration statement (`Parts`). -/
def parts : List Tree → Env → Option Env
  | [], e => some e
  | t :: ts, e =>
    if isStmt t then (walk t (e.into [])).bind fun _ => parts ts e
    else (walk t e).bind (parts ts)

/-- For the declarators of a declaration (`Inits`). -/
def inits (td : Bool) : Tree → Env → Option Env
  | .leaf _, e => some e
  | .node .initDeclaratorList ts, e => initsSpine td ts [] e
  | .node .initDeclarator (d :: val), e =>
    (walk d e).bind fun e₁ =>
      match nameOf d with
      | some y => walkList val (e₁.declare y td)
      | none => none
  | .node _ _, _ => none

/-- The same for trees from left to right. -/
def initsList (td : Bool) : List Tree → Env → Option Env
  | [], e => some e
  | t :: ts, e => (inits td t e).bind (initsList td ts)

/-- The same for the steps after them, too. -/
def initsSpine (td : Bool) : List Tree → List (Env → Option Env) → Env → Option Env
  | [], fs, e => steps fs e
  | .node .initDeclaratorList us :: ts, fs, e => initsSpine td us (initsList td ts :: fs) e
  | t :: ts, fs, e => (inits td t e).bind fun e₁ => (initsList td ts e₁).bind (steps fs)

/-- For the declarator of a function definition: the scope of its parameter type list (`Params`). -/
def params : Tree → Env → Option Scope
  | .leaf _, _ => some []
  | .node .declarator [d], e => params d e
  | .node .declarator [_, d], e => params d e
  | .node .directDeclarator [.leaf (.punct "("), d, _], e => params d e
  | .node .directDeclarator (d :: ts), e =>
    if isName d then
      match ts with
      | [_, .node .parameterTypeList us, _] => (walkList us (e.into [])).map (·.top)
      | _ => some []
    else if isParen d then none
    else params d e
  | .node _ _, _ => none
end

/-- What is declared before a translation unit begins. -/
def Env.initial : Env := Env.into (Scoping.initial.headD []) { names := {}, top := [] }

/-- Whether the rules hold of the tree of a translation unit. -/
def right (t : Tree) : Bool := (walk t .initial).isSome && !atomicParen t

/-! ## The check is sound -/

/-- `e` stands for the scopes `Γ`. -/
structure Env.For (e : Env) (Γ : Names) : Prop where
  typedef : ∀ x, e.typedef x = Γ.typedef x
  top : e.top = Γ.headD []

theorem typedef_cons (s : Scope) (Γ : Names) (x : String) :
    Names.typedef (s :: Γ) x = (s.lookup x).getD (Names.typedef Γ x) := by
  unfold Names.typedef
  rw [List.findSome?_cons]
  cases s.lookup x <;> rfl

theorem Env.For.into {e : Env} {Γ : Names} (h : e.For Γ) (s : Scope) : (e.into s).For (s :: Γ) := by
  refine ⟨fun x => ?_, rfl⟩
  rw [typedef_cons, ← h.typedef]
  unfold Env.typedef Env.into
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨y, td⟩ := p
    simp only [List.foldr_cons, Std.TreeMap.getD_insert, List.lookup_cons]
    by_cases hx : y = x
    · subst hx; simp
    · have h1 : ¬ compare y x = .eq := fun h => hx (Std.LawfulEqCmp.eq_of_compare h)
      have h2 : (x == y) = false := by simpa using fun h => hx h.symm
      rw [ite_eq_right h1, h2]
      exact ih

theorem Env.For.declare {e : Env} {Γ : Names} (h : e.For Γ) (x : String) (td : Bool) :
    (e.declare x td).For (Γ.declare x td) := by
  have h3 : ∀ y, (e.declare x td).typedef y = if x = y then td else e.typedef y := by
    intro y
    unfold Env.typedef Env.declare
    simp only [Std.TreeMap.getD_insert]
    by_cases hx : x = y
    · subst hx; simp
    · have h1 : ¬ compare x y = .eq := fun h => hx (Std.LawfulEqCmp.eq_of_compare h)
      rw [ite_eq_right h1, ite_eq_right hx]
  cases Γ with
  | nil =>
    refine ⟨fun y => ?_, by simp [Env.declare, Names.declare, h.top]⟩
    rw [h3, h.typedef, Names.declare, typedef_cons, List.lookup_cons]
    by_cases hx : x = y
    · subst hx; simp
    · have h2 : (y == x) = false := by simpa using fun h => hx h.symm
      simp [h2, hx, List.lookup]
  | cons s Γ =>
    refine ⟨fun y => ?_, by simp [Env.declare, Names.declare, h.top]⟩
    rw [h3, h.typedef, Names.declare, typedef_cons, typedef_cons, List.lookup_cons]
    by_cases hx : x = y
    · subst hx; simp
    · have h2 : (y == x) = false := by simpa using fun h => hx h.symm
      simp [h2, hx]

mutual
theorem walk_sound (t : Tree) {e e' : Env} {Γ : Names} (hr : e.For Γ) (h : walk t e = some e') :
    ∃ Γ', Scoped Γ t Γ' ∧ e'.For Γ' := by
  cases t with
  | leaf t => rw [walk] at h; cases h; exact ⟨_, .leaf, hr⟩
  | node x ts =>
    unfold walk at h
    split at h
    · rename_i hp
      obtain ⟨Γ₁, e₁, h1, h2, h3⟩ := spine_sound ts hr h
      cases h3; exact ⟨_, .plain hp h1, h2⟩
    · split at h
      · split at h
        · rename_i ht
          cases h; exact ⟨_, .typedefName (hr.typedef _ ▸ ht), hr⟩
        · cases h
      · split at h
        · cases h
        · rename_i ht
          cases h; exact ⟨_, .name (hr.typedef _ ▸ Bool.eq_false_iff.2 ht), hr⟩
      · split at h
        · rename_i ha
          obtain ⟨Γ₁, h1, h2⟩ := walkList_sound _ hr h
          refine ⟨_, .identifiers (fun x hx => ?_) h1, h2⟩
          have := List.all_eq_true.1 ha _ hx
          rw [← hr.typedef]
          simpa using this
        · cases h
      · obtain ⟨e₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨Γ₁, h2, h3⟩ := walkList_sound _ hr h1
        exact ⟨_, .enumerator h2, h3.declare _ _⟩
      · split at h
        · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨Γ₁, h3, h4⟩ := walk_sound _ hr h1
          obtain ⟨Γ₂, e₂, h5, h6, h7⟩ := initsSpine_sound _ h4 h2
          cases h7; exact ⟨_, .declaration ‹_› h3 h5, h6⟩
        · cases h
      · split at h
        · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨Γ₁, h3, h4⟩ := walk_sound _ hr h1
          obtain ⟨Γ₂, h5, h6⟩ := walkList_sound _ h4 h2
          exact ⟨_, .members ‹_› (.cons h3 h5), h6⟩
        · cases h
      · split at h
        · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨Γ₁, h3, h4⟩ := walk_sound _ hr h1
          obtain ⟨Γ₂, h5, h6⟩ := walkList_sound _ h4 h2
          exact ⟨_, .typeName ‹_› (.cons h3 h5), h6⟩
        · cases h
      · split at h
        · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨Γ₁, h3, h4⟩ := walk_sound _ hr h1
          exact param_sound _ ‹_› h3 h4 h2
        · cases h
      · obtain ⟨e₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨Γ₁, h2, -⟩ := walkList_sound _ (hr.into []) h1
        exact ⟨_, .parameters h2, hr⟩
      · obtain ⟨e₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨Γ₁, h2, -⟩ := walkList_sound _ (hr.into []) h1
        exact ⟨_, .compound h2, hr⟩
      · split at h
        · cases h
        · obtain ⟨e₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨Γ₁, h2, -⟩ := parts_sound _ (hr.into []) h1
          exact ⟨_, .selection (Bool.eq_false_iff.2 ‹_›) h2, hr⟩
      · obtain ⟨e₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨Γ₁, h2, -⟩ := parts_sound _ (hr.into []) h1
        exact ⟨_, .iteration h2, hr⟩
      · split at h
        · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨e₂, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
          obtain ⟨s, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
          split at h6
          · obtain ⟨e₃, h7, rfl⟩ := Option.map_eq_some_iff.1 h6
            obtain ⟨Γ₁, i1, i2⟩ := walk_sound _ hr h1
            obtain ⟨Γ₂, i3, i4⟩ := walk_sound _ i2 h3
            obtain ⟨Γ₃, i5, -⟩ := walkList_sound _ ((i4.declare _ _).into s) h7
            exact ⟨_, .function ‹_› i1 i3 ‹_› (params_sound _ i2 h5) i5, i4.declare _ _⟩
          · cases h6
        · cases h
      · cases h
termination_by sizeOf t

theorem walkList_sound (ts : List Tree) {e e' : Env} {Γ : Names} (hr : e.For Γ)
    (h : walkList ts e = some e') : ∃ Γ', ScopedList Γ ts Γ' ∧ e'.For Γ' := by
  cases ts with
  | nil => rw [walkList] at h; cases h; exact ⟨_, .nil, hr⟩
  | cons t ts =>
    rw [walkList] at h
    obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Γ₁, h3, h4⟩ := walk_sound t hr h1
    obtain ⟨Γ₂, h5, h6⟩ := walkList_sound ts h4 h2
    exact ⟨_, .cons h3 h5, h6⟩
termination_by sizeOf ts

theorem spine_sound (ts : List Tree) {fs : List (Env → Option Env)} {e e' : Env} {Γ : Names}
    (hr : e.For Γ) (h : spine ts fs e = some e') :
    ∃ Γ₁ e₁, ScopedList Γ ts Γ₁ ∧ e₁.For Γ₁ ∧ steps fs e₁ = some e' := by
  cases ts with
  | nil => rw [spine] at h; exact ⟨_, _, .nil, hr, h⟩
  | cons t ts =>
    cases t with
    | leaf t =>
      rw [spine] at h
      obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨Γ₁, h3, h4⟩ := walkList_sound ts hr h1
      exact ⟨_, _, .cons .leaf h3, h4, h2⟩
    | node x us =>
      rw [spine] at h
      split at h
      · obtain ⟨Γ₁, e₁, h1, h2, h3⟩ := spine_sound us hr h
        rw [steps] at h3
        split at h3
        · obtain ⟨Γ₂, h4, h5⟩ := walkList_sound ts h2 ‹_›
          exact ⟨_, _, .cons (.plain ‹_› h1) h4, h5, h3⟩
        · cases h3
      · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨e₂, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨Γ₁, h5, h6⟩ := walk_sound _ hr h1
        obtain ⟨Γ₂, h7, h8⟩ := walkList_sound ts h6 h3
        exact ⟨_, _, .cons h5 h7, h8, h4⟩
termination_by sizeOf ts

theorem param_sound (ds : List Tree) {e₁ e' : Env} {Γ Γ₁ : Names} {ss : Tree} (ho : oneType ss = true)
    (hs : Scoped Γ ss Γ₁) (hr : e₁.For Γ₁) (h : param ds e₁ = some e') :
    ∃ Γ', Scoped Γ (.node .parameterDeclaration (ss :: ds)) Γ' ∧ e'.For Γ' := by
  cases ds with
  | nil => rw [param] at h; cases h; exact ⟨_, .unnamed ho (by simp) (.cons hs .nil), hr⟩
  | cons d ds =>
    rw [param] at h
    split at h
    · split at h
      · rename_i y hy hc
        simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', Bool.and_eq_false_iff] at hc
        obtain ⟨rfl, hc⟩ := hc
        obtain ⟨e₂, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨Γ₂, h2, h3⟩ := walk_sound d hr h1
        refine ⟨_, .parameter ho hs hy (fun ht => ?_) h2, h3.declare _ _⟩
        rcases hc with hc | hc
        · exact hc
        · rw [hr.typedef, ht] at hc; cases hc
      · cases h
    · split at h
      · rename_i hn ha
        obtain ⟨e₂, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨Γ₂, h3, h4⟩ := walk_sound d hr h1
        obtain ⟨Γ₃, h5, h6⟩ := walkList_sound ds h4 h2
        refine ⟨_, .unnamed ho (fun t ht => ?_) (.cons hs (.cons h3 h5)), h6⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hn
        · simpa using List.all_eq_true.1 ha t ht
      · cases h
termination_by sizeOf ds

theorem parts_sound (ts : List Tree) {e e' : Env} {Γ : Names} (hr : e.For Γ)
    (h : parts ts e = some e') : ∃ Γ', Parts Γ ts Γ' ∧ e'.For Γ' := by
  cases ts with
  | nil => rw [parts] at h; cases h; exact ⟨_, .nil, hr⟩
  | cons t ts =>
    rw [parts] at h
    split at h <;> obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    · obtain ⟨Γ₁, h3, -⟩ := walk_sound t (hr.into []) h1
      obtain ⟨Γ₂, h4, h5⟩ := parts_sound ts hr h2
      exact ⟨_, .block ‹_› h3 h4, h5⟩
    · obtain ⟨Γ₁, h3, h4⟩ := walk_sound t hr h1
      obtain ⟨Γ₂, h5, h6⟩ := parts_sound ts h4 h2
      exact ⟨_, .part (Bool.eq_false_iff.2 ‹_›) h3 h5, h6⟩
termination_by sizeOf ts

theorem inits_sound {td : Bool} (t : Tree) {e e' : Env} {Γ : Names} (hr : e.For Γ)
    (h : inits td t e = some e') : ∃ Γ', Inits td Γ t Γ' ∧ e'.For Γ' := by
  cases t with
  | leaf t => rw [inits] at h; cases h; exact ⟨_, .leaf, hr⟩
  | node x ts =>
    unfold inits at h
    split at h
    · cases ‹Tree.node x ts = _›
    · cases ‹Tree.node x ts = _›
      obtain ⟨Γ₁, e₁, h1, h2, h3⟩ := initsSpine_sound ts hr h
      cases h3; exact ⟨_, .list h1, h2⟩
    · rename_i he
      cases he
      obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨Γ₁, h3, h4⟩ := walk_sound _ hr h1
      split at h2
      · obtain ⟨Γ₂, h5, h6⟩ := walkList_sound _ (h4.declare _ td) h2
        exact ⟨_, .declarator h3 ‹_› h5, h6⟩
      · cases h2
    · cases h
termination_by sizeOf t

theorem initsList_sound {td : Bool} (ts : List Tree) {e e' : Env} {Γ : Names} (hr : e.For Γ)
    (h : initsList td ts e = some e') : ∃ Γ', InitsList td Γ ts Γ' ∧ e'.For Γ' := by
  cases ts with
  | nil => rw [initsList] at h; cases h; exact ⟨_, .nil, hr⟩
  | cons t ts =>
    rw [initsList] at h
    obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Γ₁, h3, h4⟩ := inits_sound t hr h1
    obtain ⟨Γ₂, h5, h6⟩ := initsList_sound ts h4 h2
    exact ⟨_, .cons h3 h5, h6⟩
termination_by sizeOf ts

theorem initsSpine_sound {td : Bool} (ts : List Tree) {fs : List (Env → Option Env)} {e e' : Env}
    {Γ : Names} (hr : e.For Γ) (h : initsSpine td ts fs e = some e') :
    ∃ Γ₁ e₁, InitsList td Γ ts Γ₁ ∧ e₁.For Γ₁ ∧ steps fs e₁ = some e' := by
  cases ts with
  | nil => rw [initsSpine] at h; exact ⟨_, _, .nil, hr, h⟩
  | cons t ts =>
    by_cases ht : ∃ us, t = .node .initDeclaratorList us
    · obtain ⟨us, rfl⟩ := ht
      rw [initsSpine] at h
      obtain ⟨Γ₁, e₁, h1, h2, h3⟩ := initsSpine_sound us hr h
      rw [steps] at h3
      split at h3
      · obtain ⟨Γ₂, h4, h5⟩ := initsList_sound ts h2 ‹_›
        exact ⟨_, _, .cons (.list h1) h4, h5, h3⟩
      · cases h3
    · rw [initsSpine] at h
      · obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨e₂, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨Γ₁, h5, h6⟩ := inits_sound t hr h1
        obtain ⟨Γ₂, h7, h8⟩ := initsList_sound ts h6 h3
        exact ⟨_, _, .cons h5 h7, h8, h4⟩
      · exact fun us he => ht ⟨us, he⟩
termination_by sizeOf ts

theorem params_sound (t : Tree) {e : Env} {Γ : Names} {s : Scope} (hr : e.For Γ)
    (h : params t e = some s) : Params Γ t s := by
  cases t with
  | leaf t => rw [params] at h; cases h; exact .leaf
  | node x ts =>
    unfold params at h
    split at h
    · cases ‹Tree.node x ts = _›
    · rename_i he; cases he; exact .declarator (params_sound _ hr h)
    · rename_i he; cases he; exact .pointer (params_sound _ hr h)
    · rename_i he; cases he; exact .paren (params_sound _ hr h)
    · rename_i he; cases he
      split at h
      · split at h
        · obtain ⟨e₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨Γ₁, h2, h3⟩ := walkList_sound _ (hr.into []) h1
          rw [h3.top]
          exact .here ‹_› h2
        · rename_i hn _ hne
          cases h
          exact .none hn (fun l r us he => hne _ _ _ he)
      · split at h
        · cases h
        · exact .outer (Bool.eq_false_iff.2 ‹_›) (Bool.eq_false_iff.2 ‹_›) (params_sound _ hr h)
    · cases h
termination_by sizeOf t
end

theorem initial_for : Env.initial.For initial := by
  have h : Env.For { names := {}, top := [] } [] := ⟨fun x => by simp [Env.typedef, Names.typedef], rfl⟩
  exact h.into _

/-- A tree that passes the check is one that the standard means. -/
theorem right_sound {t : Tree} (h : right t = true) : (∃ Γ, Scoped initial t Γ) ∧ atomicParen t = false := by
  simp only [right, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨e, h1⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨Γ, h2, -⟩ := walk_sound t initial_for h1
  exact ⟨⟨Γ, h2⟩, h.2⟩

end safecc.Front.Scoping
