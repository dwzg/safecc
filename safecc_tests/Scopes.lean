-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import safecc.Front.Parse
import safecc.Front.Scope.OneTree

/-!
# Goals for the rules of scopes

Which derivation the standard means where the grammar has several (`safecc.Front.Scoping`), stated from its
examples and from its text and proved by the rules, without the check that `parse` runs. gcc and clang
take each program in the same way (`-std=c17 -pedantic-errors`).

A tree is written as a program: `tree% s` is the one that the parser builds for `s`. To have another
derivation of the same tokens, `tree% s with "U" => "T"` puts one identifier or keyword in place of another in it:
`__builtin_va_list` (here `VA`) is a typedef name from the start, and a name that is not declared is
none. Three more changes: `VA` itself may be written in a program, `"{" => ""` takes the braces off a statement
that is a block of one statement, and `"A" => "enum A"` derives the use of `A` as that of an enumeration
constant. The statements have the trees themselves, and that they are derivations of the program is proved,
so nothing depends on the parser.
-/

namespace ScopeTests

open safecc safecc.Front safecc.Front.Ast safecc.Front.Scoping
open Lean Elab Meta Term Tactic

/-- The tokens of a program (phases 1 to 7). -/
def toksOf (s : String) : Except String (List LTok) := do
  match Id.run (preprocess .rv64 (fun _ => none) "t.c" (s ++ "\n")) with
  | .ok pp => return (← tokens Target.rv64.dataModel pp.toList).toList
  | .error e => throw e

/-- A tree with identifiers renamed. -/
partial def rename (f : String → String) : Tree → Tree
  | .leaf (.ident x) => .leaf (.ident (if f x == "enum " ++ x then x else f x))
  | .leaf (.kw k) => .leaf (.kw (f k))
  | .leaf t => .leaf t
  | .node .primaryExpression [.leaf (.ident x)] =>
    if f x == "enum " ++ x then
      .node .primaryExpression [.node .constant [.node .enumerationConstant [.leaf (.ident x)]]]
    else .node .primaryExpression [.leaf (.ident (f x))]
  | .node .statement [.node .compoundStatement [l, .node .blockItemList [.node .blockItem [s]], r]] =>
    if f "{" == "" then rename f s
    else .node .statement [.node .compoundStatement [l, rename f (.node .blockItemList [.node .blockItem [s]]), r]]
  | .node x ts => .node x (ts.map (rename f))

/-- The tree of `s`, with the changes `m`. Without the check of the scopes. -/
def treeOf (s : String) (m : List (String × String)) : Except String Tree := do
  let s := s.replace "VA" "__builtin_va_list"
  let tu ← Parse.parseRaw (← toksOf s)
  return rename (fun x => (m.lookup (x.replace "__builtin_va_list" "VA")).getD x) (TransUnit.tree tu)

deriving instance ToExpr for safecc.C.IntKind
deriving instance ToExpr for Token
deriving instance ToExpr for NT

partial def treeExpr : Tree → Lean.Expr
  | .leaf t => mkApp (mkConst ``Tree.leaf) (toExpr t)
  | .node x ts => mkApp2 (mkConst ``Tree.node) (toExpr x)
      (ts.foldr (fun t l => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Tree) (treeExpr t) l)
        (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Tree)))

syntax (name := treeStx) "tree% " str ("with " (str " => " str),+)? : term

@[term_elab treeStx] def elabTree : TermElab := fun stx _ => do
  let `(tree% $s $[with $[$a => $b],*]?) := stx | throwUnsupportedSyntax
  let m : List (String × String) := match a, b with
    | some a, some b => (a.zip b).toList.map fun (x, y) => (x.getString, y.getString)
    | _, _ => []
  match treeOf s.getString m with
  | .ok t => return treeExpr t
  | .error e => throwError e

/-- The goal `b = true` for a closed term that the kernel evaluates to `true`. -/
elab "by_kernel" : tactic => do
  (← getMainGoal).assign (← mkEqRefl (mkConst ``true))

/-- Whether a proposition is one of the relations. -/
def isRule (e : Lean.Expr) : Bool :=
  [``Scoped, ``ScopedList, ``Parts, ``Inits, ``InitsList, ``Params].any e.getAppFn.isConstOf

theorem all_nil {p : Tree → Prop} : ∀ t ∈ ([] : List Tree), p t := by simp
theorem all_cons {p : Tree → Prop} {a : Tree} {l : List Tree} (h : p a) (hl : ∀ t ∈ l, p t) :
    ∀ t ∈ a :: l, p t := by simpa using ⟨h, hl⟩
theorem ids_nil {p : String → Prop} : ∀ x, Tree.leaf (.ident x) ∈ ([] : List Tree) → p x := by simp
theorem ids_cons {p : String → Prop} {a : Tree} {l : List Tree} (h : ∀ x, a = .leaf (.ident x) → p x)
    (hl : ∀ x, Tree.leaf (.ident x) ∈ l → p x) : ∀ x, Tree.leaf (.ident x) ∈ a :: l → p x := by
  intro x hx
  rcases List.mem_cons.1 hx with hx | hx
  · exact h x hx.symm
  · exact hl x hx

/-- Goes through the cases of the hypotheses that are one of the relations, from left to right, and of
the equations between closed terms. Nothing is left where one of these is false; `k` gets what is left
in the end. -/
partial def cased (k : MVarId → MetaM Unit) (g : MVarId) : MetaM Unit := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && !(t.getArg! 1).hasFVar then
      let l ← whnf (t.getArg! 1)
      let r ← whnf (t.getArg! 2)
      if (t.getArg! 0).isConstOf ``Bool then
        if l != r then
          g.assign (← mkAppOptM ``Bool.noConfusion #[← g.getType, none, none, d.toExpr])
          return
      else if r.hasFVar then
        let (f, g) ← (← g.assert d.userName (← mkEq (← reduce l) r) d.toExpr).intro1
        for s in ← (← g.clear d.fvarId).cases f do cased k s.mvarId
        return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if isRule (← instantiateMVars d.type) then
      for s in ← g.cases d.fvarId do cased k s.mvarId
      return
  k g

/-- Proves one of the relations by its rules: the first whose conditions hold, for each part of the
tree from left to right. -/
partial def prove (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``Eq 3 then g.refl
  else if isRule t then
    let .inductInfo info ← getConstInfo t.getAppFn.constName! | throwError "no rules"
    let s ← saveState
    let mut msg := m!""
    for c in info.ctors do
      try
        let (as, _, ty) ← forallMetaTelescope (← inferType (mkConst c))
        unless ← isDefEq ty t do throwError "for another node"
        -- the conditions on the node first
        for sweep in [false, true] do
          for a in as do
            unless ← a.mvarId!.isAssigned do
              let ty ← instantiateMVars (← a.mvarId!.getType)
              if ← isProp ty then
                if sweep || (ty.isAppOf ``Eq && !ty.hasExprMVar) then prove a.mvarId!
        g.assign (mkAppN (mkConst c) as)
        return
      catch e => msg := m!"{msg}\n{c}: {e.toMessageData}"; s.restore
    throwError msg
  else
    let s ← saveState
    for l in [``all_nil, ``all_cons, ``ids_nil, ``ids_cons] do
      try
        for g in ← g.applyConst l do prove g
        return
      catch _ => s.restore
    let (_, g) ← g.intros
    let g ← if (← g.getType).isAppOf ``Ne then pure (← g.intro1).2 else pure g
    cased (fun g => g.refl) g

elab "by_rules" : tactic => do
  let g ← getMainGoal
  prove (← g.change (← g.withContext (do reduce (← instantiateMVars (← g.getType)))))

/-! The other way: a rule is broken in one part of a tree, and the parts before it have one meaning. -/

def No (Γ : Names) (t : Tree) : Prop := ∀ Γ', ¬ Scoped Γ t Γ'
def NoList (Γ : Names) (ts : List Tree) : Prop := ∀ Γ', ¬ ScopedList Γ ts Γ'
def NoParts (Γ : Names) (ts : List Tree) : Prop := ∀ Γ', ¬ Parts Γ ts Γ'
def NoInits (td : Bool) (Γ : Names) (t : Tree) : Prop := ∀ Γ', ¬ Inits td Γ t Γ'
def NoInitsList (td : Bool) (Γ : Names) (ts : List Tree) : Prop := ∀ Γ', ¬ InitsList td Γ ts Γ'

section
variable {Γ Γ₁ Γ₂ : Names} {t ss d : Tree} {ts ds : List Tree} {x : String} {td : Bool}

theorem NoList.head (h : No Γ t) : NoList Γ (t :: ts) := by
  intro _ h'; cases h' with | cons h1 => exact h _ h1
theorem NoList.tail (h1 : Scoped Γ t Γ₁) (h : NoList Γ₁ ts) : NoList Γ (t :: ts) := by
  intro _ h'; cases h' with | cons h1' h2 => cases h1.unique h1'; exact h _ h2
theorem NoParts.head (hs : isStmt t = true) (h : No ([] :: Γ) t) : NoParts Γ (t :: ts) := by
  intro _ h'
  cases h' with | block _ h1 => exact h _ h1 | part hs' => rw [hs] at hs'; cases hs'
theorem NoParts.tail (hs : isStmt t = true) (h : NoParts Γ ts) : NoParts Γ (t :: ts) := by
  intro _ h'
  cases h' with | block _ _ h2 => exact h _ h2 | part hs' => rw [hs] at hs'; cases hs'
theorem NoParts.head' (hs : isStmt t = false) (h : No Γ t) : NoParts Γ (t :: ts) := by
  intro _ h'
  cases h' with | part _ h1 => exact h _ h1 | block hs' => rw [hs] at hs'; cases hs'
theorem NoParts.tail' (hs : isStmt t = false) (h1 : Scoped Γ t Γ₁) (h : NoParts Γ₁ ts) :
    NoParts Γ (t :: ts) := by
  intro _ h'
  cases h' with
  | part _ h1' h2 => cases h1.unique h1'; exact h _ h2
  | block hs' => rw [hs] at hs'; cases hs'
theorem NoInitsList.head (h : NoInits td Γ t) : NoInitsList td Γ (t :: ts) := by
  intro _ h'; cases h' with | cons h1 => exact h _ h1
theorem NoInitsList.tail (h1 : Inits td Γ t Γ₁) (h : NoInitsList td Γ₁ ts) :
    NoInitsList td Γ (t :: ts) := by
  intro _ h'; cases h' with | cons h1' h2 => cases h1.unique h1'; exact h _ h2
theorem NoInits.list (h : NoInitsList td Γ ts) : NoInits td Γ (.node .initDeclaratorList ts) := by
  intro _ h'; cases h' with | list h' => exact h _ h'
theorem NoInits.declarator (h : No Γ d) : NoInits td Γ (.node .initDeclarator (d :: ts)) := by
  intro _ h'; cases h' with | declarator h1 => exact h _ h1
theorem NoInits.init (hn : nameOf d = some x) (h1 : Scoped Γ d Γ₁)
    (h : NoList (Γ₁.declare x td) ts) : NoInits td Γ (.node .initDeclarator (d :: ts)) := by
  intro _ h'
  cases h' with | declarator h1' hn' h2 => cases h1.unique h1'; cases hn.symm.trans hn'; exact h _ h2

theorem No.typedefName (h : Γ.typedef x = false) : No Γ (.node .typedefName [.leaf (.ident x)]) := by
  intro _ h'
  cases h' with | typedefName h' => rw [h] at h'; cases h' | plain hp => cases hp
theorem No.name (h : Γ.typedef x = true) : No Γ (.node .primaryExpression [.leaf (.ident x)]) := by
  intro _ h'
  cases h' with | name h' => rw [h] at h'; cases h' | plain hp => cases hp
theorem No.constant : No Γ (.node .constant [.node .enumerationConstant ts]) := by
  intro _ h'; cases h' with | plain hp => cases hp
theorem No.identifier (h : Γ.typedef x = true) : No Γ (.node .identifierList [.leaf (.ident x)]) := by
  intro _ h'
  cases h' with | identifiers h' => rw [h' x (by simp)] at h; cases h | plain hp => cases hp
theorem No.enumerator (h : NoList Γ ts) :
    No Γ (.node .enumerator (.node .enumerationConstant [.leaf (.ident x)] :: ts)) := by
  intro _ h'; cases h' with | enumerator h' => exact h _ h' | plain hp => cases hp
theorem No.types {n : NT}
    (hn : [NT.declaration, .structDeclaration, .typeName, .parameterDeclaration].contains n = true)
    (hp : plain n (ss :: ds) = false) (h : oneType ss = false) : No Γ (.node n (ss :: ds)) := by
  intro _ h'
  cases h' with
  | declaration h' | members h' | typeName h' | parameter h' | unnamed h' => rw [h] at h'; cases h'
  | plain hp' => rw [hp] at hp'; cases hp'
  | _ => cases hn
theorem No.specs {n : NT} (hn : [NT.declaration, .parameterDeclaration, .functionDefinition].contains n = true)
    (hp : plain n (ss :: ds) = false) (h : No Γ ss) : No Γ (.node n (ss :: ds)) := by
  intro _ h'
  cases h' with
  | declaration _ h' | parameter _ h' | function _ h' => exact h _ h'
  | unnamed _ _ h' => cases h' with | cons h' => exact h _ h'
  | plain hp' => rw [hp] at hp'; cases hp'
  | _ => cases hn
theorem No.member (hp : plain .structDeclaration (ss :: ds) = false) (h : NoList Γ (ss :: ds)) :
    No Γ (.node .structDeclaration (ss :: ds)) := by
  intro _ h'
  cases h' with | members _ h' => exact h _ h' | plain hp' => rw [hp] at hp'; cases hp'
theorem No.inits (h1 : Scoped Γ ss Γ₁) (h : NoInitsList (hasTypedef ss) Γ₁ ds)
    (hp : plain .declaration (ss :: ds) = false) : No Γ (.node .declaration (ss :: ds)) := by
  intro _ h'
  cases h' with
  | declaration _ h1' h2 => cases h1.unique h1'; exact h _ h2
  | plain hp' => rw [hp] at hp'; cases hp'
theorem No.typeName (h : NoList Γ (ss :: ds)) : No Γ (.node .typeName (ss :: ds)) := by
  intro _ h'; cases h' with | typeName _ h' => exact h _ h' | plain hp => cases hp
theorem No.paren (h1 : Scoped Γ ss Γ₁) (hn : nameOf d = some x) (ht : Γ₁.typedef x = true)
    (hb : behindParen false d = true) : No Γ (.node .parameterDeclaration [ss, d]) := by
  intro _ h'
  cases h' with
  | parameter _ h1' hn' hb' =>
    cases h1.unique h1'; cases hn.symm.trans hn'; rw [hb' ht] at hb; cases hb
  | unnamed _ hn' => rw [hn' d (by simp)] at hn; cases hn
  | plain hp => cases hp
theorem No.parameter (h1 : Scoped Γ ss Γ₁) (h : No Γ₁ d) :
    No Γ (.node .parameterDeclaration [ss, d]) := by
  intro _ h'
  cases h' with
  | parameter _ h1' _ _ h2 => cases h1.unique h1'; exact h _ h2
  | unnamed _ _ h2 => cases h2 with | cons h1' h2 => cases h1.unique h1'; cases h2 with | cons h2 => exact h _ h2
  | plain hp => cases hp
theorem No.parameters (h : NoList ([] :: Γ) ts) : No Γ (.node .parameterTypeList ts) := by
  intro _ h'; cases h' with | parameters h' => exact h _ h' | plain hp => cases hp
theorem No.compound (h : NoList ([] :: Γ) ts) : No Γ (.node .compoundStatement ts) := by
  intro _ h'; cases h' with | compound h' => exact h _ h' | plain hp => cases hp
theorem No.dangling (h : dangling ts = true) : No Γ (.node .selectionStatement ts) := by
  intro _ h'; cases h' with | selection h' => rw [h] at h'; cases h' | plain hp => cases hp
theorem No.selection (h : NoParts ([] :: Γ) ts) : No Γ (.node .selectionStatement ts) := by
  intro _ h'; cases h' with | selection _ h' => exact h _ h' | plain hp => cases hp
theorem No.iteration (h : NoParts ([] :: Γ) ts) : No Γ (.node .iterationStatement ts) := by
  intro _ h'; cases h' with | iteration h' => exact h _ h' | plain hp => cases hp
theorem No.function (h1 : Scoped Γ ss Γ₁) (h : No Γ₁ d) :
    No Γ (.node .functionDefinition (ss :: d :: ts)) := by
  intro _ h'
  cases h' with
  | function _ h1' h2 => cases h1.unique h1'; exact h _ h2
  | plain hp => cases hp
theorem No.body {ps : Scope} (h1 : Scoped Γ ss Γ₁) (h2 : Scoped Γ₁ d Γ₂) (hn : nameOf d = some x)
    (hs : Params Γ₁ d ps) (h : NoList (ps :: Γ₂.declare x false) ts) :
    No Γ (.node .functionDefinition (ss :: d :: ts)) := by
  intro _ h'
  cases h' with
  | function _ h1' h2' hn' hs' h' =>
    cases h1.unique h1'; cases h2.unique h2'; cases hn.symm.trans hn'; cases hs.unique hs'; exact h _ h'
  | plain hp => cases hp
theorem No.plain {n : NT} (hp : plain n ts = true) (hn : (n == .declaration) = false) (h : NoList Γ ts) :
    No Γ (.node n ts) := by
  intro _ h'
  cases h' with
  | plain _ h' | members _ h' => exact h _ h'
  | declaration => cases hn
  | _ => cases hp
end

/-- Proves that a rule is broken: in the first part of the tree where one is. -/
partial def refute (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let c := t.getAppFn.constName?.getD .anonymous
  if isRule t then prove g
  else if t.isAppOfArity ``Eq 3 then g.refl
  else
    let ls := match c with
      | ``NoList => [``NoList.tail, ``NoList.head]
      | ``NoParts => [``NoParts.tail', ``NoParts.head', ``NoParts.tail, ``NoParts.head]
      | ``NoInitsList => [``NoInitsList.tail, ``NoInitsList.head]
      | ``NoInits => [``NoInits.list, ``NoInits.init, ``NoInits.declarator]
      | ``No => [``No.plain, ``No.typedefName, ``No.name, ``No.constant, ``No.identifier, ``No.enumerator,
          ``No.types, ``No.specs, ``No.member, ``No.inits, ``No.typeName, ``No.paren, ``No.parameter,
          ``No.parameters, ``No.compound, ``No.dangling, ``No.selection, ``No.iteration, ``No.function,
          ``No.body]
      | _ => []
    let s ← saveState
    for l in ls do
      try
        let (as, _, ty) ← forallMetaTelescope (← inferType (mkConst l))
        unless ← isDefEq ty t do throwError "for another node"
        for sweep in [false, true] do
          for a in as do
            unless ← a.mvarId!.isAssigned do
              let ty ← instantiateMVars (← a.mvarId!.getType)
              if ← isProp ty then
                if sweep || (ty.isAppOf ``Eq && !ty.hasExprMVar) then refute a.mvarId!
        g.assign (mkAppN (mkConst l) as)
        return
      catch _ => s.restore
    throwError "no rule is broken in{indentExpr t}"

/-- For `No Γ t`. -/
elab "no_rule" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    refute (← g.change (mkApp2 t.appFn!.appFn! (← reduce t.appFn!.appArg!) (← reduce t.appArg!)))

/-- The standard means the tree `t` for the program `src`. -/
def Means (src : String) (t : Tree) : Prop := ∃ ts, toksOf src = .ok ts ∧ Right (ts.map (·.tok)) t

/-- The tree `t` is a derivation of the program `src`, and not the one that the standard means. -/
def NotMeant (src : String) (t : Tree) : Prop :=
  ∃ ts, toksOf src = .ok ts ∧ Derives (.n .translationUnit) (ts.map (·.tok)) t ∧ ¬ Right (ts.map (·.tok)) t

/-- Whether `t` is a derivation tree for `src`. -/
def derives (src : String) (t : Tree) : Bool :=
  match toksOf src with
  | .ok ts => t.check (.n .translationUnit) && t.yield == ts.map (·.tok)
  | .error _ => false

theorem derives_ok {src : String} {t : Tree} (h : derives src t = true) :
    ∃ ts, toksOf src = .ok ts ∧ Derives (.n .translationUnit) (ts.map (·.tok)) t := by
  unfold derives at h
  split at h
  · rename_i ts he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨ts, he, h.2 ▸ Tree.check_sound _ _ h.1⟩
  · cases h

theorem means {src : String} {t : Tree} {Γ : Names} (h : derives src t = true) (hs : Scoped initial t Γ)
    (ha : atomicParen t = false := by rfl) : Means src t := by
  obtain ⟨ts, h1, h2⟩ := derives_ok h
  exact ⟨ts, h1, h2, ⟨Γ, hs⟩, ha⟩

theorem notMeant {src : String} {t : Tree} (h : derives src t = true) (hs : No initial t) :
    NotMeant src t := by
  obtain ⟨ts, h1, h2⟩ := derives_ok h
  exact ⟨ts, h1, h2, fun hr => hs _ hr.2.1.choose_spec⟩

/-- Where the tree that obeys the other rules has a qualifier `_Atomic` before a parenthesis, the program has no
derivation. -/
theorem noMeaning {src : String} {t : Tree} {Γ : Names} (h : derives src t = true) (hs : Scoped initial t Γ)
    (ha : atomicParen t = true) (t' : Tree) : ¬ Means src t' := by
  rintro ⟨ts', h1, h2, ⟨Γ', h3⟩, h4⟩
  obtain ⟨ts, h5, h6⟩ := derives_ok h
  cases h1.symm.trans h5
  cases scoped_unique h6 hs h2 h3
  rw [ha] at h4; cases h4

macro "goal" : tactic => `(tactic| exact ⟨means (by by_kernel) (by by_rules),
  notMeant (by by_kernel) (by no_rule)⟩)

/-! ## Typedef names (§6.7.8p3) -/

-- a declaration of `x`, and a multiplication
example :
    Means "typedef int T; int x; void f(void) { T * x; }"
      (tree% "typedef int T; int x; void f(void) { T * x; }") ∧
    NotMeant "typedef int T; int x; void f(void) { T * x; }"
      (tree% "typedef int T; int x; void f(void) { U * x; }" with "U" => "T") := by goal
example :
    Means "int T, x; void f(void) { T * x; }" (tree% "int T, x; void f(void) { T * x; }") ∧
    NotMeant "int T, x; void f(void) { T * x; }"
      (tree% "int T, x; void f(void) { VA * x; }" with "VA" => "T") := by goal

-- a cast, and a call
example :
    Means "typedef int T; int x = (T)(1);" (tree% "typedef int T; int x = (T)(1);") ∧
    NotMeant "typedef int T; int x = (T)(1);" (tree% "typedef int T; int x = (U)(1);" with "U" => "T") := by
  goal

-- the examples of §6.7.8p6. `t (t)` is a function of `t` without a name (§6.7.6.3p11)
example :
    Means "typedef signed int t; typedef int plain;
        struct tag { unsigned t:4; const t:5; plain r:5; };
        void g(void) { t f(t (t)); long t; }"
      (tree% "typedef signed int t; typedef int plain;
        struct tag { unsigned t:4; const t:5; plain r:5; };
        void g(void) { t f(t (t)); long t; }") ∧
    NotMeant "typedef signed int t; typedef int plain;
        struct tag { unsigned t:4; const t:5; plain r:5; };
        void g(void) { t f(t (t)); long t; }"
      (tree% "typedef signed int t; typedef int plain;
        struct tag { unsigned t:4; const t:5; plain r:5; };
        void g(void) { t f(t (U)); long t; }" with "U" => "t") := by goal

/-! ## Scopes (§6.2.1) -/

-- p4: an inner declaration hides the outer one, to the end of its block
example :
    Means "typedef int T; int x; void f(void) { { int T = 2; T * x; } T * x; }"
      (tree% "typedef int T; int x; void f(void) { { int T = 2; T * x; } T * x; }") ∧
    NotMeant "typedef int T; int x; void f(void) { { int T = 2; T * x; } T * x; }"
      (tree% "typedef int T; int x; void f(void) { { int T = 2; VA * x; } T * x; }" with "VA" => "T") := by goal
example : NotMeant "typedef int T; int x; void f(void) { { int T = 2; T * x; } T * x; }"
    (tree% "typedef int T; int x; void f(void) { { int T = 2; T * x; } U * x; }" with "U" => "T") :=
  notMeant (by by_kernel) (by no_rule)

-- p7: from the end of the declarator, before the initializer
example :
    Means "typedef int T; void f(void) { T T = sizeof(T); }"
      (tree% "typedef int T; void f(void) { T T = sizeof(T); }") ∧
    NotMeant "typedef int T; void f(void) { T T = sizeof(T); }"
      (tree% "typedef int T; void f(void) { T T = sizeof(VA); }" with "VA" => "T") := by goal
example :
    Means "typedef int T, F(T); void f(void) { int (*T)(T x), y = sizeof(T); }"
      (tree% "typedef int T, F(T); void f(void) { int (*T)(T x), y = sizeof(T); }") ∧
    NotMeant "typedef int T, F(T); void f(void) { int (*T)(T x), y = sizeof(T); }"
      (tree% "typedef int T, F(T); void f(void) { int (*T)(T x), y = sizeof(VA); }" with "VA" => "T") := by goal

-- p7: an enumeration constant from the end of its enumerator
example :
    Means "typedef int T; void f(void) { enum { T = sizeof(T), A = sizeof(T) }; }"
      (tree% "typedef int T; void f(void) { enum { T = sizeof(T), A = sizeof(T) }; }") ∧
    NotMeant "typedef int T; void f(void) { enum { T = sizeof(T), A = sizeof(T) }; }"
      (tree% "typedef int T; void f(void) { enum { T = sizeof(U), A = sizeof(T) }; }" with "U" => "T") := by
  goal
example : NotMeant "typedef int T; void f(void) { enum { T = sizeof(T), A = sizeof(T) }; }"
    (tree% "typedef int T; void f(void) { enum { T = sizeof(T), A = sizeof(VA) }; }" with "VA" => "T") :=
  notMeant (by by_kernel) (by no_rule)

-- p4: what the parameter type list of a definition declares is in scope in the body, enumeration constants
-- too, and not in the rest of the declarator
example :
    Means "typedef int T; int x; int (*f(enum { T } e))(T x) { T * x; return 0; }"
      (tree% "typedef int T; int x; int (*f(enum { T } e))(T x) { T * x; return 0; }") ∧
    NotMeant "typedef int T; int x; int (*f(enum { T } e))(T x) { T * x; return 0; }"
      (tree% "typedef int T; int x; int (*f(enum { T } e))(T x) { VA * x; return 0; }" with "VA" => "T") := by
  goal
example :
    Means "typedef int T; int x; void f(int T) { T * x; } void g(int T); void h(void) { T * x; }"
      (tree% "typedef int T; int x; void f(int T) { T * x; } void g(int T); void h(void) { T * x; }") ∧
    NotMeant "typedef int T; int x; void f(int T) { T * x; } void g(int T); void h(void) { T * x; }"
      (tree% "typedef int T; int x; void f(int T) { T * x; } void g(int T); void h(void) { U * x; }"
        with "U" => "T") := by goal
-- those of another parameter type list are not
example :
    Means "typedef int T; int x; int (*f(void))(enum { T } e) { T * x; return 0; }"
      (tree% "typedef int T; int x; int (*f(void))(enum { T } e) { T * x; return 0; }") ∧
    NotMeant "typedef int T; int x; int (*f(void))(enum { T } e) { T * x; return 0; }"
      (tree% "typedef int T; int x; int (*f(void))(enum { T } e) { U * x; return 0; }" with "U" => "T") := by
  goal
-- a parameter in those behind it
example :
    Means "typedef int T; void f(int T, int a[sizeof(T)]);"
      (tree% "typedef int T; void f(int T, int a[sizeof(T)]);") ∧
    NotMeant "typedef int T; void f(int T, int a[sizeof(T)]);"
      (tree% "typedef int T; void f(int T, int a[sizeof(VA)]);" with "VA" => "T") := by goal
-- the declarations of the parameters of an identifier list (§6.9.1p6)
example :
    Means "typedef int T; int x; void f(a, b) T a; int b; { T * x; { int T = a; T * b; } }"
      (tree% "typedef int T; int x; void f(a, b) T a; int b; { T * x; { int T = a; T * b; } }") ∧
    NotMeant "typedef int T; int x; void f(a, b) T a; int b; { T * x; { int T = a; T * b; } }"
      (tree% "typedef int T; int x; void f(a, b) T a; int b; { T * x; { int T = a; VA * b; } }"
        with "VA" => "T") := by goal

-- §6.8.4p3, §6.8.5p5: a selection or iteration statement is a block, and so is each substatement
example :
    Means "typedef int T; int x; void f(void) { while (sizeof(enum { T }) < 4) T * x; T * x; }"
      (tree% "typedef int T; int x; void f(void) { while (sizeof(enum { T }) < 4) T * x; T * x; }") ∧
    NotMeant "typedef int T; int x; void f(void) { while (sizeof(enum { T }) < 4) T * x; T * x; }"
      (tree% "typedef int T; int x; void f(void) { while (sizeof(enum { T }) < 4) T * x; U * x; }"
        with "U" => "T") := by goal
example :
    Means "typedef int T; int x; void f(void) { if (x) sizeof(enum { T }); else { T * x; } }"
      (tree% "typedef int T; int x; void f(void) { if (x) sizeof(enum { T }); else { T * x; } }") ∧
    NotMeant "typedef int T; int x; void f(void) { if (x) sizeof(enum { T }); else { T * x; } }"
      (tree% "typedef int T; int x; void f(void) { if (x) sizeof(enum { T }); else { U * x; } }"
        with "U" => "T") := by goal
example :
    Means "typedef int T; int x; void f(void) { do sizeof(enum { T }); while (sizeof(T) < 4); }"
      (tree% "typedef int T; int x; void f(void) { do sizeof(enum { T }); while (sizeof(T) < 4); }") ∧
    NotMeant "typedef int T; int x; void f(void) { do sizeof(enum { T }); while (sizeof(T) < 4); }"
      (tree% "typedef int T; int x; void f(void) { do sizeof(enum { T }); while (sizeof(U) < 4); }"
        with "U" => "T") := by goal
example :
    Means "typedef int T; int x; void f(void) { for (int T = 0; T < 1; T++) T * x; T * x; }"
      (tree% "typedef int T; int x; void f(void) { for (int T = 0; T < 1; T++) T * x; T * x; }") ∧
    NotMeant "typedef int T; int x; void f(void) { for (int T = 0; T < 1; T++) T * x; T * x; }"
      (tree% "typedef int T; int x; void f(void) { for (int T = 0; T < 1; T++) T * x; U * x; }"
        with "U" => "T") := by goal
-- another statement is none
example :
    Means "typedef int T; int x; void f(void) { sizeof(enum { T }); T * x; }"
      (tree% "typedef int T; int x; void f(void) { sizeof(enum { T }); T * x; }") ∧
    NotMeant "typedef int T; int x; void f(void) { sizeof(enum { T }); T * x; }"
      (tree% "typedef int T; int x; void f(void) { sizeof(enum { T }); VA * x; }" with "VA" => "T") := by goal

-- §6.2.3p1: tags, members and labels have name spaces of their own
example :
    Means "typedef int T; int x; void f(void) { struct T { int T; }; T: ; T * x; }"
      (tree% "typedef int T; int x; void f(void) { struct T { int T; }; T: ; T * x; }") ∧
    NotMeant "typedef int T; int x; void f(void) { struct T { int T; }; T: ; T * x; }"
      (tree% "typedef int T; int x; void f(void) { struct T { int T; }; T: ; U * x; }" with "U" => "T") := by
  goal

/-! ## Parameters (§6.7.6.3p11) -/

-- a typedef name directly behind a parenthesis begins a parameter type list
example :
    Means "typedef int T; int f(int (T));" (tree% "typedef int T; int f(int (T));") ∧
    NotMeant "typedef int T; int f(int (T));"
      (tree% "typedef int T; int f(int (U));" with "U" => "T") := by goal
example :
    Means "typedef int T; int f(int (T[3]));" (tree% "typedef int T; int f(int (T[3]));") ∧
    NotMeant "typedef int T; int f(int (T[3]));"
      (tree% "typedef int T; int f(int (U[3]));" with "U" => "T") := by goal
example :
    Means "typedef int T; int f(int ((T)), int (*(T)));" (tree% "typedef int T; int f(int ((T)), int (*(T)));") ∧
    NotMeant "typedef int T; int f(int ((T)), int (*(T)));"
      (tree% "typedef int T; int f(int ((T)), int (*(U)));" with "U" => "T") := by goal
-- the same from the rules alone: `( T )` is no declarator behind `int`
example : ∀ Γ', ¬ Scoped [[("T", true)]] (.node .parameterDeclaration
    [.node .declarationSpecifiers [.node .typeSpecifier [.leaf (.kw "int")]],
      .node .declarator [.node .directDeclarator [.leaf (.punct "("),
        .node .declarator [.node .directDeclarator [.leaf (.ident "T")]], .leaf (.punct ")")]]]) Γ' := by
  intro _ h
  cases h with
  | plain hp => cases hp
  | unnamed _ hn => cases hn _ (List.mem_cons_self ..)
  | parameter _ h1 hn hb =>
    cases hn
    cases h1 with
    | plain _ h1 =>
      cases h1 with
      | cons h1 h2 =>
        cases h2
        cases h1 with
        | plain _ h1 =>
          cases h1 with
          | cons h1 h2 => cases h1; cases h2; exact absurd (hb rfl) (by decide)
-- a parameter with the name `T`, and one without a name
example : Means "typedef int T; int f(int T);" (tree% "typedef int T; int f(int T);") ∧
    Means "typedef int T; int f(int (*T));" (tree% "typedef int T; int f(int (*T));") ∧
    Means "typedef int T; int f(int (*)(T));" (tree% "typedef int T; int f(int (*)(T));") :=
  ⟨means (by by_kernel) (by by_rules), means (by by_kernel) (by by_rules), means (by by_kernel) (by by_rules)⟩
-- outside a parameter list, and where `T` is no typedef name, the parentheses are those of the name
example :
    Means "typedef int T; void f(void) { int (T); T = 1; }"
      (tree% "typedef int T; void f(void) { int (T); T = 1; }") ∧
    Means "int f(int (T));" (tree% "int f(int (T));") :=
  ⟨means (by by_kernel) (by by_rules), means (by by_kernel) (by by_rules)⟩
-- a parameter type list, and no identifier list
example : Means "typedef int T; int f(T);" (tree% "typedef int T; int f(T);") :=
  means (by by_kernel) (by by_rules)

/-! ## Specifiers (§6.7.2p2) -/

section

/-- The names behind `typedef int T;`. -/
def Γ : Names := [[("T", true)]]

/-- The parts of these trees. -/
abbrev ty (s : String) : Tree := .node .typeSpecifier [.leaf (.kw s)]
abbrev qu (s : String) : Tree := .node .typeQualifier [.leaf (.kw s)]
abbrev T : Tree := .leaf (.ident "T")
abbrev tn : Tree := .node .typeSpecifier [.node .typedefName [T]]
abbrev declT : Tree := .node .declarator [.node .directDeclarator [T]]
abbrev p (s : String) : Tree := .leaf (.punct s)
abbrev specs (a b : Tree) : Tree := .node .declarationSpecifiers [a, .node .declarationSpecifiers [b]]
abbrev members (a b : Tree) : Tree := .node .specifierQualifierList [a, .node .specifierQualifierList [b]]

-- `unsigned T;` declares `T`, and `const T;` declares nothing
example : ∃ Γ', Scoped Γ (.node .declaration [.node .declarationSpecifiers [ty "unsigned"],
    .node .initDeclaratorList [.node .initDeclarator [declT]], p ";"]) Γ' := by
  apply Exists.intro; by_rules
example : No Γ (.node .declaration [specs (ty "unsigned") tn, p ";"]) := by no_rule
example : ∃ Γ', Scoped Γ (.node .declaration [specs (qu "const") tn, p ";"]) Γ' := by
  apply Exists.intro; by_rules
example : No Γ (.node .declaration [.node .declarationSpecifiers [qu "const"],
    .node .initDeclaratorList [.node .initDeclarator [declT]], p ";"]) := by no_rule
-- the same for a member (§6.7.8p6), a parameter and a type name. With no width, which has no part in it
example : No Γ (.node .structDeclaration [members (ty "unsigned") tn, p ";"]) := by no_rule
example : No Γ (.node .structDeclaration [.node .specifierQualifierList [qu "const"],
    .node .structDeclaratorList [.node .structDeclarator [declT]], p ";"]) := by no_rule
example : No Γ (.node .parameterDeclaration [specs (ty "int") tn]) := by no_rule
example : No Γ (.node .typeName [members tn (ty "int")]) := by no_rule
-- `int _Atomic (T);` with an atomic type specifier: no other one may stand beside it, as beside a typedef name
example : No Γ (.node .declaration [specs (ty "int") (.node .typeSpecifier [.node .atomicTypeSpecifier
    [.leaf (.kw "_Atomic"), p "(", .node .typeName [.node .specifierQualifierList [tn]], p ")"]]), p ";"]) := by
  no_rule
-- a typedef name in an identifier list (§6.9.1p6)
example : No Γ (.node .identifierList [T]) := by no_rule
end

/-! ## Statements (§6.8.4.1p3) -/

-- `else` belongs to the nearest `if`, also through another statement
example :
    Means "int a, b; void f(void) { if (a) if (b) a; else b; }"
      (tree% "int a, b; void f(void) { if (a) if (b) a; else b; }") ∧
    NotMeant "int a, b; void f(void) { if (a) if (b) a; else b; }"
      (tree% "int a, b; void f(void) { if (a) { if (b) a; } else b; }" with "{" => "") := by goal
example :
    Means "int a, b; void f(void) { if (a) while (b) l: if (b) a; else b; }"
      (tree% "int a, b; void f(void) { if (a) while (b) l: if (b) a; else b; }") ∧
    NotMeant "int a, b; void f(void) { if (a) while (b) l: if (b) a; else b; }"
      (tree% "int a, b; void f(void) { if (a) { while (b) l: if (b) a; } else b; }" with "{" => "") := by goal
-- from the rules alone: this `if` is no first substatement of one with `else`
example : ∀ Γ Γ' e s, ¬ Scoped Γ (.node .selectionStatement [.leaf (.kw "if"), .leaf (.punct "("), e,
    .leaf (.punct ")"), .node .statement [.node .selectionStatement [.leaf (.kw "if"), .leaf (.punct "("), e,
      .leaf (.punct ")"), s]], .leaf (.kw "else"), s]) Γ' := by
  intro Γ Γ' e s h
  cases h with
  | plain hp => cases hp
  | selection h => exact absurd (h.symm.trans (by simp [dangling, openIf, openIfLast])) (by decide : ¬ false = true)
example : Means "int a, b; void f(void) { if (a) do if (b) a; while (b); else b; }"
    (tree% "int a, b; void f(void) { if (a) do if (b) a; while (b); else b; }") :=
  means (by by_kernel) (by by_rules)

/-! ## `_Atomic` before a parenthesis (§6.7.2.4p4)

The derivation with a qualifier is not meant, and there is no other one, though gcc and clang take both
programs. -/

example (t : Tree) : ¬ Means "int _Atomic (x);" t :=
  noMeaning (t := tree% "int const (x);" with "const" => "_Atomic") (by by_kernel) (by by_rules) (by rfl) t
example (t : Tree) : ¬ Means "int *_Atomic (x);" t :=
  noMeaning (t := tree% "int *const (x);" with "const" => "_Atomic") (by by_kernel) (by by_rules) (by rfl) t
-- without the parenthesis, or with another qualifier before it, it is one
example : Means "int *_Atomic x, *_Atomic const (y); int _Atomic z;"
    (tree% "int *_Atomic x, *_Atomic const (y); int _Atomic z;") :=
  means (by by_kernel) (by by_rules)

/-! ## Enumeration constants

Of the two derivations of a use, which mean the same, `Scoped` has one. -/

example :
    Means "enum { A }; int x = A;" (tree% "enum { A }; int x = A;") ∧
    NotMeant "enum { A }; int x = A;" (tree% "enum { A }; int x = A;" with "A" => "enum A") := by goal

/-- There is no other one (`right_unique`). -/
theorem Means.only {src : String} {t t' : Tree} (h : Means src t) (h' : Means src t') : t = t' := by
  obtain ⟨ts, h1, h2⟩ := h
  obtain ⟨ts', h3, h4⟩ := h'
  cases h1.symm.trans h3
  exact right_unique h2 h4

end ScopeTests
