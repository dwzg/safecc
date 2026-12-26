-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.ScopeUnique

/-!
# Which tokens can begin a tree, and which can go on with it

For the proof that a program has one derivation (`safecc.Front.Scope.OneTree`): where two derivations of
the same tokens differ first, the next token tells them apart. Two tables on the nonterminals say how:

* `first x`: what a tree of `x` can begin with;
* `cont x`: what can stand behind a tree of `x` and be a part of a longer one.

`tables_ok` checks them against the productions (`prods`). A look at the next token has to know whether
an identifier is a typedef name, and in three cases one more token: `(` before a type, `,` before `}` or
`...`, and `*` before `]` (`Look`).
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- What a parser sees of the tokens that follow. -/
inductive Look where
  | none | kw (s : String) | punct (s : String) | typedefName | name | int | float | char | string
  /-- `(` before the first token of a type. -/
  | parenType
  /-- `,` before `}` or `...`: it ends a list. -/
  | commaEnd
  /-- `*` before `]`: an array of variable length without its size. -/
  | starEnd
  deriving DecidableEq, Repr

/-- One token. -/
def look (Γ : Names) : Token → Look
  | .kw s => .kw s
  | .punct s => .punct s
  | .ident x => if Γ.typedef x then .typedefName else .name
  | .int .. => .int
  | .float _ => .float
  | .char .. => .char
  | .str .. => .string

/-- The keywords that begin a type specifier, qualifier, alignment specifier, or another specifier. -/
def typeKws : List Look :=
  ["void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool",
    "_Complex", "_Atomic", "struct", "union", "enum", "const", "restrict", "volatile", "__counted_by",
    "_Alignas"].map .kw
def otherKws : List Look :=
  ["typedef", "extern", "static", "_Thread_local", "auto", "register", "inline", "_Noreturn"].map .kw

/-- Whether a specifier begins with this. -/
def beginsType (l : Look) : Bool := (.typedefName :: typeKws ++ otherKws).contains l

/-- Whether the next token begins a type. -/
def typeNext (Γ : Names) : List Token → Bool
  | t :: _ => beginsType (look Γ t)
  | [] => false

/-- Whether the next token is one of these punctuators. -/
def punctNext (l : List String) : List Token → Bool
  | .punct s :: _ => l.contains s
  | _ => false

/-- The next tokens. -/
def looks (Γ : Names) : List Token → Look
  | [] => .none
  | t :: r =>
    if t = .punct "(" ∧ typeNext Γ r = true then .parenType
    else if t = .punct "," ∧ punctNext ["}", "..."] r = true then .commaEnd
    else if t = .punct "*" ∧ punctNext ["]"] r = true then .starEnd
    else look Γ t

/-- What does not depend on the names. -/
def raw : Look → Look
  | .parenType => .punct "("
  | .starEnd => .punct "*"
  | .typedefName => .name
  | l => l

/-! ## The tables -/

/-- An expression, from `unary-expression` on. -/
def exprStart : List Look :=
  [.name, .int, .float, .char, .string, .parenType, .kw "_Generic", .kw "sizeof", .kw "_Alignof"] ++
    ["(", "++", "--", "&", "*", "+", "-", "~", "!"].map .punct

def specStart : List Look := .typedefName :: typeKws
def declStart : List Look := .typedefName :: typeKws ++ otherKws
def qualStart : List Look := ["const", "restrict", "volatile", "_Atomic", "__counted_by"].map .kw
def dclStart : List Look := [.typedefName, .name, .parenType, .starEnd, .punct "(", .punct "*"]
def stmtStart : List Look :=
  ["case", "default", "if", "switch", "while", "do", "for", "goto", "continue", "break", "return"].map .kw ++
    [.punct "{", .punct ";"] ++ exprStart

/-- What a tree can begin with. -/
def first : NT → List Look
  | .constant => [.int, .float, .char]
  | .enumerationConstant | .enumerator | .enumeratorList => [.typedefName, .name]
  | .primaryExpression => [.name, .int, .float, .char, .string, .punct "(", .kw "_Generic"]
  | .genericSelection => [.kw "_Generic"]
  | .genericAssocList | .genericAssociation => .kw "default" :: specStart
  | .postfixExpression => [.name, .int, .float, .char, .string, .punct "(", .kw "_Generic", .parenType]
  | .argumentExpressionList | .unaryExpression | .castExpression | .multiplicativeExpression
  | .additiveExpression | .shiftExpression | .relationalExpression | .equalityExpression
  | .andExpression | .exclusiveOrExpression | .inclusiveOrExpression | .logicalAndExpression
  | .logicalOrExpression | .conditionalExpression | .assignmentExpression | .expression
  | .constantExpression => exprStart
  | .unaryOperator => .starEnd :: ["&", "*", "+", "-", "~", "!"].map .punct
  | .assignmentOperator =>
    ["=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|="].map .punct
  | .declaration | .externalDeclaration | .translationUnit | .declarationList =>
    .kw "_Static_assert" :: declStart
  | .declarationSpecifiers | .parameterTypeList | .parameterList | .parameterDeclaration
  | .functionDefinition => declStart
  | .initDeclaratorList | .initDeclarator | .declarator => dclStart
  | .storageClassSpecifier => ["typedef", "extern", "static", "_Thread_local", "auto", "register"].map .kw
  | .typeSpecifier => .typedefName :: ["void", "char", "short", "int", "long", "float", "double", "signed",
      "unsigned", "_Bool", "_Complex", "_Atomic", "struct", "union", "enum"].map .kw
  | .structOrUnionSpecifier | .structOrUnion => [.kw "struct", .kw "union"]
  | .structDeclarationList | .structDeclaration => .kw "_Static_assert" :: specStart
  | .specifierQualifierList | .typeName => specStart
  | .structDeclaratorList | .structDeclarator => .punct ":" :: dclStart
  | .enumSpecifier => [.kw "enum"]
  | .atomicTypeSpecifier => [.kw "_Atomic"]
  | .typeQualifier | .typeQualifierList => qualStart
  | .functionSpecifier => [.kw "inline", .kw "_Noreturn"]
  | .alignmentSpecifier => [.kw "_Alignas"]
  | .directDeclarator => [.typedefName, .name, .parenType, .punct "("]
  | .pointer => [.punct "*", .starEnd]
  | .identifierList => [.name]
  | .abstractDeclarator => [.punct "*", .starEnd, .punct "(", .punct "[", .parenType]
  | .directAbstractDeclarator => [.punct "(", .punct "[", .parenType]
  | .typedefName => [.typedefName]
  | .initializer => .punct "{" :: exprStart
  | .initializerList => .punct "[" :: .punct "." :: .punct "{" :: exprStart
  | .designation | .designatorList | .designator => [.punct "[", .punct "."]
  | .staticAssertDeclaration => [.kw "_Static_assert"]
  | .statement => .typedefName :: stmtStart
  | .labeledStatement => [.typedefName, .name, .kw "case", .kw "default"]
  | .compoundStatement => [.punct "{"]
  | .blockItemList | .blockItem => .kw "_Static_assert" :: declStart ++ stmtStart
  | .expressionStatement => .punct ";" :: exprStart
  | .selectionStatement => [.kw "if", .kw "switch"]
  | .iterationStatement => [.kw "while", .kw "do", .kw "for"]
  | .jumpStatement => ["goto", "continue", "break", "return"].map .kw

def postCont : List Look := ["[", "(", ".", "->", "++", "--"].map .punct
/-- With `{`, which makes a compound literal of a type name in parentheses. -/
def unaryCont : List Look := .punct "{" :: postCont
def mulCont : List Look := ["*", "/", "%"].map .punct ++ unaryCont
def addCont : List Look := ["+", "-"].map .punct ++ mulCont
def shiftCont : List Look := ["<<", ">>"].map .punct ++ addCont
def relCont : List Look := ["<", ">", "<=", ">="].map .punct ++ shiftCont
def eqCont : List Look := ["==", "!="].map .punct ++ relCont
def andCont : List Look := .punct "&" :: eqCont
def xorCont : List Look := .punct "^" :: andCont
def orCont : List Look := .punct "|" :: xorCont
def landCont : List Look := .punct "&&" :: orCont
def lorCont : List Look := .punct "||" :: landCont
def condCont : List Look := .punct "?" :: lorCont
/-- With the assignment operators, which make a left operand of a unary expression. -/
def assignCont : List Look := first .assignmentOperator ++ condCont
def dclCont : List Look := [.punct "[", .punct "("]
def absCont : List Look := [.name, .punct "*", .punct "[", .punct "("] ++ qualStart
def specCont : List Look := .punct "{" :: typeKws
def declCont : List Look := .punct "{" :: typeKws ++ otherKws

/-- What can go on with a tree. -/
def cont : NT → List Look
  | .constant | .enumerationConstant | .primaryExpression | .genericSelection | .unaryOperator
  | .assignmentOperator | .declaration | .storageClassSpecifier | .structOrUnion | .structDeclaration
  | .atomicTypeSpecifier | .typeQualifier | .functionSpecifier | .alignmentSpecifier | .typedefName
  | .designation | .designator | .staticAssertDeclaration | .compoundStatement
  | .expressionStatement | .jumpStatement | .externalDeclaration | .functionDefinition => []
  | .genericAssociation | .assignmentExpression | .initializer => assignCont
  | .genericAssocList | .argumentExpressionList | .expression | .initializerList => .punct "," :: assignCont
  | .postfixExpression => postCont
  | .unaryExpression | .castExpression => unaryCont
  | .multiplicativeExpression => mulCont
  | .additiveExpression => addCont
  | .shiftExpression => shiftCont
  | .relationalExpression => relCont
  | .equalityExpression => eqCont
  | .andExpression => andCont
  | .exclusiveOrExpression => xorCont
  | .inclusiveOrExpression => orCont
  | .logicalAndExpression => landCont
  | .logicalOrExpression => lorCont
  | .conditionalExpression | .constantExpression => condCont
  | .declarationSpecifiers => declCont
  | .initDeclaratorList => .punct "," :: assignCont
  | .initDeclarator => assignCont
  | .typeSpecifier | .structOrUnionSpecifier | .enumSpecifier => [.punct "{"]
  | .structDeclarationList => .kw "_Static_assert" :: .name :: typeKws
  | .specifierQualifierList => specCont
  | .structDeclaratorList => .punct "," :: .punct ":" :: condCont
  | .structDeclarator => .punct ":" :: condCont
  | .enumeratorList => .punct "," :: .punct "=" :: condCont
  | .enumerator => .punct "=" :: condCont
  | .declarator | .directDeclarator | .directAbstractDeclarator => dclCont
  | .pointer => .punct "*" :: qualStart
  | .typeQualifierList => qualStart
  | .parameterTypeList => .commaEnd :: .punct "," :: absCont ++ declCont
  | .parameterList => .punct "," :: absCont ++ declCont
  | .parameterDeclaration => absCont ++ declCont
  | .identifierList => [.punct ","]
  | .typeName => absCont ++ specCont
  | .abstractDeclarator => absCont
  | .designatorList => [.punct "[", .punct "."]
  | .statement | .labeledStatement | .selectionStatement | .iterationStatement | .blockItem => [.kw "else"]
  | .blockItemList => .kw "else" :: .kw "_Static_assert" :: typeKws ++ otherKws ++ stmtStart
  | .translationUnit | .declarationList => .kw "_Static_assert" :: .name :: typeKws ++ otherKws

/-! ## The check of the tables -/

/-- The first tokens of a terminal. -/
def looksOf : Term → List Look
  | .kw s => [.kw s]
  | .punct s => [.punct s]
  | .ident => [.typedefName, .name]
  | .intConst => [.int]
  | .floatConst => [.float]
  | .charConst => [.char]
  | .string => [.string]

def firstS : Sym → List Look
  | .n x => first x
  | .t c => looksOf c

/-- A look at a token `p` before one that is `m`. -/
def pair (p m : Look) : Look :=
  if p = .punct "(" ∧ beginsType m = true then .parenType
  else if p = .punct "," ∧ (m = .punct "}" ∨ m = .punct "...") then .commaEnd
  else if p = .punct "*" ∧ m = .punct "]" then .starEnd
  else p

/-- What the symbols of a production can begin with. -/
def firstSeq : List Sym → List Look
  | [] => []
  | [.t c] => looksOf c ++ [.parenType, .commaEnd, .starEnd].filter fun l =>
      c = .punct "(" && l == .parenType || c = .punct "," && l == .commaEnd || c = .punct "*" && l == .starEnd
  | .t c :: s :: _ => (looksOf c).flatMap fun p => (firstS s).map (pair p)
  -- one token
  | .n .unaryOperator :: s :: _ =>
    (["&", "*", "+", "-", "~", "!"].map Look.punct).flatMap fun p => (firstS s).map (pair p)
  | .n y :: _ => first y

/-- The nonterminals of statements, whose trees are told from longer ones by `openIf`. -/
def fam : NT → Bool
  | .statement | .labeledStatement | .selectionStatement | .iterationStatement => true
  | _ => false

def disj (a b : List Look) : Bool := a.all (!b.contains ·)
def sub (a b : List Look) : Bool := a.all b.contains
def rawSeq (ss : List Sym) : List Look := (firstSeq ss).map raw

/-- The lists of specifiers, for which the tables are not enough: a typedef name goes on with one only if
it has no type specifier. -/
def isSpecs : Sym → Bool
  | .n .declarationSpecifiers | .n .specifierQualifierList => true
  | _ => false

/-- Whether the end of a tree of `s` shows before the symbols `r` of the same production, or at its end,
where nothing of `N` follows. -/
def endOk (N : List Look) (s : Sym) (r : List Sym) : Bool :=
  match s with
  | .t _ => true
  | .n y => !isSpecs (.n y) && match r with
    | [] => fam y || sub (cont y) N
    | _ => disj (rawSeq r) (cont y)

/-- Whether the next tokens tell two productions apart where they differ, if nothing of `N` follows
them. -/
def seqOk (N : List Look) : List Sym → List Sym → Bool
  | [], [] => true
  | [], s :: r | s :: r, [] => sub (rawSeq (s :: r)) N
  | s :: r, s' :: r' =>
    if s = s' then endOk N s r && endOk N s r' && seqOk N r r'
    else disj (firstSeq (s :: r)) (firstSeq (s' :: r'))

/-- What the productions of `x` begin with, by the rules for identifiers in `Scoped`. -/
def firstOf (x : NT) (ss : List Sym) : List Look :=
  match x, ss with
  | .typedefName, _ => [.typedefName]
  | .primaryExpression, [.t .ident] => [.name]
  | .identifierList, .t .ident :: _ => [.name]
  | .constant, [.n _] => []
  | _, _ => firstSeq ss

/-- All nonterminals. -/
def nts : List NT := (List.range 81).map NT.ofNat

theorem mem_nts (x : NT) : x ∈ nts := by cases x <;> decide

theorem first_closed (x : NT) {ss : List Sym} (h : ss ∈ prods x) {l : Look} (hl : l ∈ firstOf x ss) :
    l ∈ first x := by
  have h1 : (nts.all fun x => (prods x).all fun ss => sub (firstOf x ss) (first x)) = true := by
    decide +kernel
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 x (mem_nts x)) ss h
  exact List.contains_iff_mem.1 (List.all_eq_true.1 h2 l hl)

/-! ## The first token of a tree -/

/-- The tokens of trees. -/
def yields (ts : List Tree) : List Token := Tree.yieldAccList ts []

theorem yield_leaf (t : Token) : (Tree.leaf t).yield = [t] := by simp [Tree.yield, Tree.yieldAcc]
theorem yield_node (x : NT) (ts : List Tree) : (Tree.node x ts).yield = yields ts := by
  simp [Tree.yield, Tree.yieldAcc, yields]
theorem yields_nil : yields [] = [] := by simp [yields, Tree.yieldAccList]
theorem yields_cons (t : Tree) (ts : List Tree) : yields (t :: ts) = t.yield ++ yields ts := by
  simp only [yields, Tree.yieldAccList]; rw [Tree.yieldAcc_eq]

/-- What a look at two tokens comes from. -/
def base : Look → Look
  | .parenType => .punct "("
  | .commaEnd => .punct ","
  | .starEnd => .punct "*"
  | l => l

theorem looks_cons (Γ : Names) (t : Token) (r : List Token) : looks Γ (t :: r) =
    if t = .punct "(" ∧ typeNext Γ r = true then .parenType
    else if t = .punct "," ∧ punctNext ["}", "..."] r = true then .commaEnd
    else if t = .punct "*" ∧ punctNext ["]"] r = true then .starEnd
    else look Γ t := rfl

theorem base_look (Γ : Names) (t : Token) : base (look Γ t) = look Γ t := by
  unfold look; split <;> first | rfl | (split <;> rfl)

theorem base_looks (Γ : Names) (t : Token) (r : List Token) : base (looks Γ (t :: r)) = look Γ t := by
  rw [looks_cons]
  split
  · rename_i h; rw [h.1]; rfl
  · split
    · rename_i h; rw [h.1]; rfl
    · split
      · rename_i h; rw [h.1]; rfl
      · exact base_look Γ t

theorem beginsType_base (l : Look) : beginsType (base l) = beginsType l := by cases l <;> rfl

theorem look_punct {Γ : Names} {t : Token} {s : String} (h : look Γ t = .punct s) : t = .punct s := by
  unfold look at h
  split at h <;> first | (cases h; rfl) | cases h | (split at h <;> cases h)

theorem base_punct {l : Look} {s : String} (h : base l = .punct s) (h1 : s ≠ "(") (h2 : s ≠ ",") (h3 : s ≠ "*") :
    l = .punct s := by
  cases l <;> simp_all [base]

theorem pair_ok {Γ : Names} {k k' : Token} {m : Look} (h : base m = look Γ k') (r : List Token) :
    looks Γ (k :: k' :: r) = pair (look Γ k) m := by
  have h1 : ∀ s, look Γ k = .punct s ↔ k = .punct s :=
    fun s => ⟨look_punct, fun h => by rw [h]; rfl⟩
  have h2 : typeNext Γ (k' :: r) = beginsType m := by simp only [typeNext]; rw [← h, beginsType_base]
  have h3 : ∀ s, s ≠ "(" → s ≠ "," → s ≠ "*" → (k' = .punct s ↔ m = .punct s) := by
    intro s a b c; constructor
    · intro hk; subst hk; exact base_punct h a b c
    · intro hk; subst hk; exact look_punct (h.symm.trans (by simp [base]))
  have h4 : punctNext ["}", "..."] (k' :: r) = true ↔ m = .punct "}" ∨ m = .punct "..." := by
    rw [← h3 "}" (by decide) (by decide) (by decide), ← h3 "..." (by decide) (by decide) (by decide)]
    unfold punctNext; split <;> simp_all
  have h5 : punctNext ["]"] (k' :: r) = true ↔ m = .punct "]" := by
    rw [← h3 "]" (by decide) (by decide) (by decide)]
    unfold punctNext; split <;> simp_all
  rw [looks_cons]; unfold pair
  simp only [h1, h2, h4, h5]

/-- `S` from one tree to the next. -/
inductive Kids (S : Names → Tree → Names → Prop) : Names → List Tree → Names → Prop
  | nil {Γ : Names} : Kids S Γ [] Γ
  | cons {Γ Γ₁ Γ' : Names} {t : Tree} {ts : List Tree} : S Γ t Γ₁ → Kids S Γ₁ ts Γ' → Kids S Γ (t :: ts) Γ'

theorem ScopedList.kids {Γ Γ' : Names} {ts : List Tree} (h : ScopedList Γ ts Γ') : Kids Scoped Γ ts Γ' := by
  induction ts generalizing Γ with
  | nil => cases h; exact .nil
  | cons t ts ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

theorem root_t {c : Term} {t : Tree} (h : t.root (.t c) = true) : ∃ k, t = .leaf k ∧ c.matches k = true := by
  cases t with
  | leaf k => exact ⟨k, rfl, h⟩
  | node => cases h

theorem root_n {x : NT} {t : Tree} (h : t.root (.n x) = true) : ∃ ts, t = .node x ts := by
  cases t with
  | leaf k => cases h
  | node y ts => simp only [Tree.root, beq_iff_eq] at h; exact ⟨ts, h ▸ rfl⟩

theorem wf_node {x : NT} {ts : List Tree} (h : (Tree.node x ts).wf = true) :
    ∃ ss ∈ prods x, Tree.roots ss ts = true ∧ Tree.wfList ts = true := by
  simp only [Tree.wf, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨ss, h1, h2⟩, h3⟩ := h
  exact ⟨ss, h1, h2, h3⟩

theorem roots_cons {s : Sym} {ss : List Sym} {ts : List Tree} (h : Tree.roots (s :: ss) ts = true) :
    ∃ t ts', ts = t :: ts' ∧ t.root s = true ∧ Tree.roots ss ts' = true := by
  cases ts with
  | nil => simp [Tree.roots] at h
  | cons t ts => simp only [Tree.roots, Bool.and_eq_true] at h; exact ⟨t, ts, rfl, h⟩

theorem roots_nil {ts : List Tree} (h : Tree.roots [] ts = true) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons => simp [Tree.roots] at h

theorem wfList_cons {t : Tree} {ts : List Tree} (h : Tree.wfList (t :: ts) = true) :
    t.wf = true ∧ Tree.wfList ts = true := by simpa [Tree.wfList] using h

theorem look_term {c : Term} {k : Token} (h : c.matches k = true) (Γ : Names) : look Γ k ∈ looksOf c := by
  cases c <;> cases k <;> simp_all [Term.matches, look, looksOf]

theorem none_first (x : NT) : .none ∉ first x := by cases x <;> decide

/-- The first token of the trees of a sequence of symbols, if that of each tree is known. -/
theorem looks_seq {S : Names → Tree → Names → Prop} {ss : List Sym} {ts : List Tree} {Γ Γ' : Names}
    (hl : ∀ Γ t Γ', S Γ (.leaf t) Γ' → Γ' = Γ)
    (hu : ∀ Γ t Γ', S Γ (.node .unaryOperator [.leaf t]) Γ' → Γ' = Γ)
    (hf : ∀ t ∈ ts, ∀ x Γ Γ' r, t.root (.n x) = true → t.wf = true → S Γ t Γ' →
      looks Γ (t.yield ++ r) ∈ first x)
    (hr : Tree.roots ss ts = true) (hw : Tree.wfList ts = true) (hk : Kids S Γ ts Γ') (hne : ss ≠ [])
    (r : List Token) : looks Γ (yields ts ++ r) ∈ firstSeq ss := by
  -- the first token of one tree
  have one : ∀ t ∈ ts, ∀ s Γ Γ' r, t.root s = true → t.wf = true → S Γ t Γ' →
      ∃ k r', t.yield ++ r = k :: r' ∧ ∃ m ∈ firstS s, base m = look Γ k := by
    intro t ht s Γ Γ' r h1 h2 h3
    cases s with
    | t c =>
      obtain ⟨k, rfl, h4⟩ := root_t h1
      refine ⟨k, r, by rw [yield_leaf]; rfl, look Γ k, look_term h4 Γ, ?_⟩
      unfold look; split <;> first | rfl | (split <;> rfl)
    | n x =>
      have h4 := hf t ht x Γ Γ' r h1 h2 h3
      cases h5 : t.yield ++ r with
      | nil =>
        rw [h5] at h4
        exact absurd h4 (none_first x)
      | cons k r' => rw [h5] at h4; exact ⟨k, r', rfl, _, h4, base_looks Γ k r'⟩
  match ss, hne with
  | s :: ss, _ =>
    obtain ⟨t, ts, rfl, h1, h2⟩ := roots_cons hr
    obtain ⟨h3, h4⟩ := wfList_cons hw
    cases hk with
    | @cons _ Γ₁ _ _ _ hs hk =>
      rw [yields_cons, List.append_assoc]
      cases s with
      | t c =>
        obtain ⟨k, rfl, h5⟩ := root_t h1
        cases hl _ _ _ hs
        rw [yield_leaf]
        have h6 := look_term h5 Γ
        cases ss with
        | nil =>
          rw [firstSeq]
          show looks Γ (k :: (yields ts ++ r)) ∈ _
          rw [looks_cons]
          have h7 : ∀ s, k = .punct s → c = .punct s := by
            intro s hk; subst hk; cases c <;> simp_all [Term.matches]
          split
          · rename_i h; rw [h7 _ h.1]; simp
          · split
            · rename_i h; rw [h7 _ h.1]; simp
            · split
              · rename_i h; rw [h7 _ h.1]; simp
              · exact List.mem_append_left _ h6
        | cons s' ss =>
          obtain ⟨t', ts, rfl, h7, h8⟩ := roots_cons h2
          obtain ⟨h9, h10⟩ := wfList_cons h4
          cases hk with
          | cons hs' hk =>
            rw [yields_cons, List.append_assoc]
            obtain ⟨k', r', h11, m, h12, h13⟩ := one t' (by simp) s' Γ _ (yields ts ++ r) h7 h9 hs'
            rw [h11]
            show looks Γ (k :: k' :: r') ∈ _
            rw [pair_ok h13, firstSeq]
            exact List.mem_flatMap.2 ⟨_, h6, List.mem_map.2 ⟨m, h12, rfl⟩⟩
      | n y =>
        have h5 := hf t (by simp) y Γ _ (yields ts ++ r) h1 h3 hs
        by_cases hy : y = .unaryOperator ∧ ss ≠ []
        · obtain ⟨rfl, hne'⟩ := hy
          match ss, hne' with
          | s' :: ss, _ =>
            obtain ⟨t', ts, rfl, h7, h8⟩ := roots_cons h2
            obtain ⟨h9, h10⟩ := wfList_cons h4
            cases hk with
            | cons hs' hk =>
              rw [yields_cons, List.append_assoc]
              obtain ⟨us, rfl⟩ := root_n h1
              obtain ⟨ss', h11, h12, -⟩ := wf_node h3
              have h13 : ∃ s ∈ ["&", "*", "+", "-", "~", "!"], ss' = [.t (.punct s)] := by
                simpa [prods, rules, Rule.oneOfP, Rule.P, alternatives, eq_comm] using h11
              obtain ⟨s, hs1, rfl⟩ := h13
              obtain ⟨u, us, rfl, h14, h15⟩ := roots_cons h12
              cases roots_nil h15
              obtain ⟨k, rfl, h16⟩ := root_t h14
              have hk1 : k = .punct s := by cases k <;> simp_all [Term.matches]
              subst hk1
              cases hu _ _ _ hs
              obtain ⟨k', r', h17, m, h18, h19⟩ := one t' (by simp) s' _ _ (yields ts ++ r) h7 h9 hs'
              rw [yield_node, yields_cons, yields_nil, yield_leaf, h17]
              show looks Γ (.punct s :: k' :: r') ∈ _
              rw [pair_ok h19]
              exact List.mem_flatMap.2 ⟨.punct s, List.mem_map.2 ⟨s, hs1, rfl⟩, List.mem_map.2 ⟨m, h18, rfl⟩⟩
        · have : firstSeq (.n y :: ss) = first y := by
            unfold firstSeq; split <;> simp_all
          rw [this]; exact h5

theorem looks_scope (Γ : Names) (r : List Token) : looks ([] :: Γ) r = looks Γ r := by
  have h : look ([] :: Γ) = look Γ := by
    funext t; unfold look; split <;> first | rfl | simp [Names.typedef, List.lookup]
  cases r with
  | nil => rfl
  | cons t r => rw [looks_cons, looks_cons, h]; unfold typeNext; rw [h]

theorem leaf_scoped {Γ Γ' : Names} {t : Token} (h : Scoped Γ (.leaf t) Γ') : Γ' = Γ := by cases h; rfl

theorem operator_scoped {Γ Γ' : Names} {t : Token}
    (h : Scoped Γ (.node .unaryOperator [.leaf t]) Γ') : Γ' = Γ := by
  cases h with | plain _ h => cases h with | cons h1 h2 => cases h1; cases h2; rfl

theorem firstOf_plain {x : NT} {ss : List Sym} {ts : List Tree} (h : ss ∈ prods x)
    (hr : Tree.roots ss ts = true) (hp : plain x ts = true) : firstOf x ss = firstSeq ss := by
  unfold firstOf
  split
  · cases hp
  · obtain ⟨t, ts, rfl, h1, h2⟩ := roots_cons hr
    cases roots_nil h2
    obtain ⟨k, rfl, h3⟩ := root_t h1
    cases k <;> simp_all [Term.matches, plain]
  · cases hp
  · rename_i y
    have : y = .enumerationConstant := by
      simpa [prods, rules, Rule.T, Rule.N, alternatives] using h
    subst this
    obtain ⟨t, ts, rfl, h1, h2⟩ := roots_cons hr
    cases roots_nil h2
    obtain ⟨us, rfl⟩ := root_n h1
    cases hp
  · rfl

/-- What a tree begins with. -/
theorem first_ok (t : Tree) {x : NT} {Γ Γ' : Names} (hr : t.root (.n x) = true) (hw : t.wf = true)
    (h : Scoped Γ t Γ') (r : List Token) : looks Γ (t.yield ++ r) ∈ first x := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, h1, h2, h3⟩ := wf_node hw
  have hf : ∀ t ∈ ts, ∀ x Γ Γ' r, t.root (.n x) = true → t.wf = true → Scoped Γ t Γ' →
      looks Γ (t.yield ++ r) ∈ first x := fun t ht x Γ Γ' r a b c => first_ok t a b c r
  have hs : ss ≠ [] := by
    rintro rfl; revert h1
    have : (nts.all fun x => !(prods x).contains []) = true := by decide +kernel
    simpa using List.all_eq_true.1 this x (mem_nts x)
  rw [yield_node]
  -- the parts one after the other, behind `Γ` or in a scope behind it
  have go : ∀ {Δ Γ₂}, (∀ r, looks Δ r = looks Γ r) → ScopedList Δ ts Γ₂ → firstOf x ss = firstSeq ss →
      looks Γ (yields ts ++ r) ∈ first x := by
    intro Δ Γ₂ hd hl he
    refine first_closed x h1 ?_
    rw [he, ← hd]
    exact looks_seq (fun _ _ _ => leaf_scoped) (fun _ _ _ => operator_scoped) hf h2 h3 hl.kids hs r
  -- the first part
  have head : ∀ {t ts' Γ₂ y ss'}, ts = t :: ts' → ss = .n y :: ss' → Scoped Γ t Γ₂ →
      firstOf x (.n y :: ss') = first y → looks Γ (yields ts ++ r) ∈ first x := by
    intro t ts' Γ₂ y ss' e e' h' he
    subst e e'
    simp only [Tree.roots, Bool.and_eq_true] at h2
    refine first_closed x h1 ?_
    rw [he, yields_cons, List.append_assoc]
    exact hf t (by simp) y Γ _ _ h2.1 (wfList_cons h3).1 h'
  have keyword : (x = .selectionStatement ∨ x = .iterationStatement) →
      looks Γ (yields ts ++ r) ∈ first x := by
    intro hx
    have h4 : ∃ s ss', ss = .t (.kw s) :: ss' ∧ .kw s ∈ first x := by
      have : ([NT.selectionStatement, .iterationStatement].all fun x => (prods x).all fun ss => match ss with
          | .t (.kw s) :: _ => (first x).contains (.kw s)
          | _ => false) = true := by decide +kernel
      have := List.all_eq_true.1 (List.all_eq_true.1 this x (by simpa using hx)) ss h1
      split at this
      · exact ⟨_, _, rfl, List.contains_iff_mem.1 this⟩
      · cases this
    obtain ⟨s, ss', rfl, h5⟩ := h4
    obtain ⟨t, ts, rfl, h6, -⟩ := roots_cons h2
    obtain ⟨k, rfl, h7⟩ := root_t h6
    cases k <;> simp [Term.matches] at h7
    subst h7
    simpa [yields_cons, yield_leaf, looks_cons, look] using h5
  cases h with
  | plain hp hl => exact go (fun _ => rfl) hl (firstOf_plain h1 h2 hp)
  | typedefName ht =>
    simp [yields_cons, yields_nil, yield_leaf, looks_cons, look, ht, first]
  | name ht =>
    simp [yields_cons, yields_nil, yield_leaf, looks_cons, look, ht, first]
  | identifiers ha hl =>
    by_cases hi : ∃ ss', ss = .t .ident :: ss'
    · obtain ⟨ss', rfl⟩ := hi
      obtain ⟨t, ts, rfl, h4, h5⟩ := roots_cons h2
      obtain ⟨k, rfl, h6⟩ := root_t h4
      cases k <;> simp [Term.matches] at h6
      rename_i z
      have := ha z (by simp)
      simp [yields_cons, yield_leaf, looks_cons, look, this, first]
    · refine go (fun _ => rfl) hl ?_
      unfold firstOf; split <;> simp_all
  | enumerator =>
    simp only [yields_cons, yields_nil, yield_leaf, yield_node, looks_cons, look, first,
      List.append_nil, List.cons_append, List.nil_append]
    simp only [reduceCtorEq, false_and, ite_false]
    split <;> simp
  | declaration _ h4 _ =>
    simp only [prods, rules, Rule.N, Rule.O, Rule.P, alternatives, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> exact head rfl rfl h4 rfl
  | members => exact go (fun _ => rfl) ‹_› (by rfl)
  | typeName => exact go (fun _ => rfl) ‹_› (by rfl)
  | parameter _ h4 =>
    simp only [prods, rules, Rule.N, Rule.O, alternatives, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;> exact head rfl rfl h4 rfl
  | unnamed => exact go (fun _ => rfl) ‹_› (by rfl)
  | parameters => exact go (looks_scope Γ) ‹_› (by rfl)
  | compound => exact go (looks_scope Γ) ‹_› (by rfl)
  | function _ h4 =>
    simp only [prods, rules, Rule.N, Rule.O, alternatives, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> exact head rfl rfl h4 rfl
  | selection => exact keyword (by simp)
  | iteration => exact keyword (by simp)
termination_by sizeOf t

/-- The same for the declarators of a declaration. -/
theorem first_inits {td : Bool} (t : Tree) {x : NT} {Γ Γ' : Names} (hr : t.root (.n x) = true)
    (hw : t.wf = true) (h : Inits td Γ t Γ') (r : List Token) : looks Γ (t.yield ++ r) ∈ first x := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, h1, h2, h3⟩ := wf_node hw
  rw [yield_node]
  cases h with
  | list h =>
    simp only [prods, rules, Rule.N, Rule.P, alternatives, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;>
    · obtain ⟨t, ts, rfl, h4, -⟩ := roots_cons h2
      cases h with
      | cons h5 _ =>
        rw [yields_cons, List.append_assoc]
        exact first_inits t h4 (wfList_cons h3).1 h5 _
  | declarator h _ _ =>
    simp only [prods, rules, Rule.N, Rule.P, alternatives, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;>
    · simp only [Tree.roots, Bool.and_eq_true] at h2
      rw [yields_cons, List.append_assoc]
      exact first_ok _ h2.1 (wfList_cons h3).1 h _
termination_by sizeOf t

end safecc.Front.Scoping
