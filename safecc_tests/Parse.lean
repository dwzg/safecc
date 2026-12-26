-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Parse

/-!
# Parsing

The parser (`safecc.Front.parse`) on small translation units: the
derivations it finds, shown without their chain productions
(`Tree.render`); how typedef names are told from other identifiers
(C17 §6.7.8p3, §6.7.2p2, §6.7.6.3p11, §6.2.1); and the syntax errors it
reports. Every accepted input here has passed the checks of
`safecc.Front.parse`, so its tree is a derivation of its tokens, the one that
the standard means (`safecc_tests/Scopes.lean` has goals for the rules).
`scripts/difftest-run.sh` parses `tests/Parse` and the corpus.

The grammar table is checked for what a slip of the pen would break: every
nonterminal has productions, and every nonterminal but the start symbol
is used.
-/

namespace ParseTests

open safecc safecc.Front

/-- Parse a source text: the derivation of each external declaration. -/
def parseSrc (src : String) : Except String (List String) :=
  (Id.run (parseFile Target.rv64 (fun _ => (none : Option String)) "main.c" (src ++ "\n"))).map
    fun tu => tu.map (·.tree.render)

def ok (src : String) : Bool := (parseSrc src).toOption.isSome

/-- The derivation of the one external declaration. -/
def one (src : String) : Option String :=
  match parseSrc src with
  | .ok [s] => some s
  | _ => none

/-- The derivation of the expression `e`, in `int x = e;`. -/
def ex (e : String) : Option String :=
  (one s!"int x = {e};").map fun s =>
    let l := ((s.splitOn "(init-declarator (direct-declarator x) = ").getD 1 "").toList
    String.ofList (l.take (l.length - 4))

/-! ## The grammar table -/

def allNT : List NT :=
  [.constant, .enumerationConstant, .primaryExpression, .genericSelection, .genericAssocList,
   .genericAssociation, .postfixExpression, .argumentExpressionList, .unaryExpression,
   .unaryOperator, .castExpression, .multiplicativeExpression, .additiveExpression,
   .shiftExpression, .relationalExpression, .equalityExpression, .andExpression,
   .exclusiveOrExpression, .inclusiveOrExpression, .logicalAndExpression, .logicalOrExpression,
   .conditionalExpression, .assignmentExpression, .assignmentOperator, .expression,
   .constantExpression, .declaration, .declarationSpecifiers, .initDeclaratorList,
   .initDeclarator, .storageClassSpecifier, .typeSpecifier, .structOrUnionSpecifier,
   .structOrUnion, .structDeclarationList, .structDeclaration, .specifierQualifierList,
   .structDeclaratorList, .structDeclarator, .enumSpecifier, .enumeratorList, .enumerator,
   .atomicTypeSpecifier, .typeQualifier, .functionSpecifier, .alignmentSpecifier, .declarator,
   .directDeclarator, .pointer, .typeQualifierList, .parameterTypeList, .parameterList,
   .parameterDeclaration, .identifierList, .typeName, .abstractDeclarator,
   .directAbstractDeclarator, .typedefName, .initializer, .initializerList, .designation,
   .designatorList, .designator, .staticAssertDeclaration, .statement, .labeledStatement,
   .compoundStatement, .blockItemList, .blockItem, .expressionStatement, .selectionStatement,
   .iterationStatement, .jumpStatement, .translationUnit, .externalDeclaration,
   .functionDefinition, .declarationList]

/-- The nonterminals on the right-hand sides of `x`. -/
def usedBy (x : NT) : List NT :=
  (prods x).flatten.filterMap fun | .n y => some y | .t _ => none

#guard allNT.length = 77
#guard allNT.all fun x => !(prods x).isEmpty && (prods x).all (!·.isEmpty)
#guard allNT.all fun x => x == .translationUnit || allNT.any fun y => (usedBy y).contains x
-- every keyword of §6.4.1 is a terminal of some production, but `_Imaginary`
-- (which only §6.7.2 names, without a production)
#guard keywords.all fun k => k == "_Imaginary" ||
  allNT.any fun x => (prods x).flatten.contains (.t (.kw k))
-- the optional symbols give all their alternatives (§6.1p1)
#guard (prods .iterationStatement).length = 1 + 1 + 8 + 4
#guard (prods .directAbstractDeclarator).length = 1 + 8 + 4 + 2 + 2 + 4
#guard NT.name .directAbstractDeclarator = "direct-abstract-declarator"

/-! ## Expressions (§6.5) -/

#guard ex "a + b * c" =
  some "(additive-expression (primary-expression a) + (multiplicative-expression \
    (primary-expression b) * (primary-expression c)))"
-- operators of a level associate to the left
#guard ex "a - b - c" =
  some "(additive-expression (additive-expression (primary-expression a) - \
    (primary-expression b)) - (primary-expression c))"
#guard ex "a = b = c" =
  some "(assignment-expression (primary-expression a) (assignment-operator =) \
    (assignment-expression (primary-expression b) (assignment-operator =) \
    (primary-expression c)))"
#guard ex "a ? b : c ? d : e" =
  some "(conditional-expression (primary-expression a) ? (primary-expression b) : \
    (conditional-expression (primary-expression c) ? (primary-expression d) : \
    (primary-expression e)))"
#guard ex "a || b && c | d ^ e & f == g < h << i" =
  some "(logical-or-expression (primary-expression a) || (logical-and-expression \
    (primary-expression b) && (inclusive-or-expression (primary-expression c) | \
    (exclusive-or-expression (primary-expression d) ^ (and-expression (primary-expression e) & \
    (equality-expression (primary-expression f) == (relational-expression \
    (primary-expression g) < (shift-expression (primary-expression h) << \
    (primary-expression i)))))))))"
#guard ex "-a++" =
  some "(unary-expression (unary-operator -) (postfix-expression (primary-expression a) ++))"
#guard ex "*p++ + f(a, b)[1].x->y" =
  some "(additive-expression (unary-expression (unary-operator *) (postfix-expression \
    (primary-expression p) ++)) + (postfix-expression (postfix-expression (postfix-expression \
    (postfix-expression (primary-expression f) ( (argument-expression-list \
    (primary-expression a) , (primary-expression b)) )) [ (constant 1) ]) . x) -> y))"
#guard ex "(a, b)" =
  some "(primary-expression ( (expression (primary-expression a) , (primary-expression b)) ))"
#guard ex "sizeof a + sizeof(int) + sizeof (a)" =
  some "(additive-expression (additive-expression (unary-expression sizeof \
    (primary-expression a)) + (unary-expression sizeof ( (type-specifier int) ))) + \
    (unary-expression sizeof (primary-expression ( (primary-expression a) ))))"
-- a cast binds tighter than a binary operator, and applies to a cast expression
#guard ex "(int)a * b" =
  some "(multiplicative-expression (cast-expression ( (type-specifier int) ) \
    (primary-expression a)) * (primary-expression b))"
#guard ex "(int)-a" =
  some "(cast-expression ( (type-specifier int) ) (unary-expression (unary-operator -) \
    (primary-expression a)))"
-- a compound literal is a postfix expression (§6.5.2.5); `sizeof` takes it whole
#guard ex "(int){1}" = some "(postfix-expression ( (type-specifier int) ) { (constant 1) })"
#guard ex "sizeof (int){1}" =
  some "(unary-expression sizeof (postfix-expression ( (type-specifier int) ) { (constant 1) }))"
#guard (ex "\"a\" \"b\"").isSome
-- the left operand of an assignment is a unary expression (§6.5.16)
#guard !ok "int x = a + b = c;"
#guard !ok "int x = a ? b : c = d;"
#guard ok "int x = a ? b : (c = d);"
#guard ok "int x = *p = c;"
#guard !ok "int x = (int)a = c;"
-- a cast is no unary expression (§6.5.3)
#guard !ok "int x = ++(int)a;"
#guard !ok "int x = sizeof(int)a;"
#guard !ok "int x = a +;"
#guard !ok "int x = (a;"
#guard !ok "int x = a b;"
#guard !ok "int x = f(a,);"
#guard !ok "int x = a.1;"
#guard ex "_Generic(a, int: 1, default: b = 2)" =
  some "(generic-selection _Generic ( (primary-expression a) , (generic-assoc-list \
    (generic-association (type-specifier int) : (constant 1)) , (generic-association default : \
    (assignment-expression (primary-expression b) (assignment-operator =) (constant 2)))) ))"
#guard ok "int x = _Generic(a, int: 1);"
#guard ok "int x = _Generic(a, const char *: 1, struct s { int m; }: 2)[0];"
#guard !ok "int x = _Generic(a);"
#guard !ok "int x = _Generic(a, int: 1,);"
#guard !ok "int x = _Generic(a, b, int: 1);"
#guard !ok "int x = _Generic(int, int: 1);"
#guard !ok "int x = _Generic(a, 1: 1);"

/-! ## Declarations (§6.7) -/

#guard one "int *a[3];" =
  some "(declaration (type-specifier int) (declarator (pointer *) (direct-declarator \
    (direct-declarator a) [ (constant 3) ])) ;)"
#guard one "int (*a)[3];" =
  some "(declaration (type-specifier int) (direct-declarator (direct-declarator ( (declarator \
    (pointer *) (direct-declarator a)) )) [ (constant 3) ]) ;)"
#guard one "static const unsigned long x, *const volatile y;" =
  some "(declaration (declaration-specifiers (storage-class-specifier static) \
    (declaration-specifiers (type-qualifier const) (declaration-specifiers \
    (type-specifier unsigned) (type-specifier long)))) (init-declarator-list \
    (direct-declarator x) , (declarator (pointer * (type-qualifier-list (type-qualifier const) \
    (type-qualifier volatile))) (direct-declarator y))) ;)"
#guard one "int f(void), g(int, char *, ...), h();" =
  some "(declaration (type-specifier int) (init-declarator-list (init-declarator-list \
    (direct-declarator (direct-declarator f) ( (type-specifier void) )) , (direct-declarator \
    (direct-declarator g) ( (parameter-type-list (parameter-list (type-specifier int) , \
    (parameter-declaration (type-specifier char) (pointer *))) , ...) ))) , (direct-declarator \
    (direct-declarator h) ( ))) ;)"
#guard one "struct s { int a : 3, : 0; struct s *n; } v;" =
  some "(declaration (struct-or-union-specifier (struct-or-union struct) s { \
    (struct-declaration-list (struct-declaration (type-specifier int) (struct-declarator-list \
    (struct-declarator (direct-declarator a) : (constant 3)) , (struct-declarator : \
    (constant 0))) ;) (struct-declaration (struct-or-union-specifier (struct-or-union struct) s) \
    (declarator (pointer *) (direct-declarator n)) ;)) }) (direct-declarator v) ;)"
#guard one "enum e { A, B = 2, };" =
  some "(declaration (enum-specifier enum e { (enumerator-list (enumeration-constant A) , \
    (enumerator (enumeration-constant B) = (constant 2))) , }) ;)"
#guard one "int a[2] = { [0] = 1, 2, };" =
  some "(declaration (type-specifier int) (init-declarator (direct-declarator \
    (direct-declarator a) [ (constant 2) ]) = (initializer { (initializer-list \
    (initializer-list (designation (designator [ (constant 0) ]) =) (constant 1)) , \
    (constant 2)) , })) ;)"
#guard one "_Static_assert(1, \"m\");" =
  some "(static_assert-declaration _Static_assert ( (constant 1) , string literal ) ;)"
#guard one "_Alignas(8) int x; " =
  some "(declaration (declaration-specifiers (alignment-specifier _Alignas ( (constant 8) )) \
    (type-specifier int)) (direct-declarator x) ;)"
#guard ok "_Alignas(long) char c; struct s { _Alignas(16) char d; };"
#guard ok "int;"
#guard ok "struct s;"
#guard ok "int x[];"
#guard ok "extern int x[const 3];" -- the syntax allows it outside parameters; a constraint forbids it
#guard !ok "int x"
#guard !ok "int = 3;"
#guard !ok "int x,;"
#guard !ok "struct { } x;"
#guard !ok "struct;"
#guard !ok "enum e { };"
#guard !ok "enum e { A, , B };"
#guard !ok "int a[2] = { };"
#guard !ok "int a[2] = { , };"
#guard !ok "int a[2] = { [0] 1 };"
#guard !ok "x;"                      -- implicit int went with C99
-- §6.9.1: an identifier list is followed by the declarations of the
-- parameters and the body
#guard ok "int f(a, b) int a; char b; { return a + b; }"
#guard ok "int f(a) register int a; { return a; } int g() { return f(1); }"
#guard ok "int (*f(a, b))(int) int a, b; { return 0; }"
#guard !ok "int f(a, int b) int a; { return a; }"
#guard !ok "int f(a,) int a; { return a; }"
#guard !ok "void g(int x) int x; { }"
-- §6.7.6.2p1: static and type qualifiers in an array declarator (the
-- elaborator checks that it is a parameter's)
#guard ok "int a[static 3];"
#guard ok "int f(int a[static 3], int b[const restrict], int c[volatile static 2], int [const]);"
#guard !ok "int f(int a[static]);"
#guard !ok "int f(int a[static const static 2]);"
#guard !ok "int a[*];"
-- §6.7.2.4p4: `_Atomic` before `(` is no qualifier
#guard !ok "int *_Atomic (p);"
#guard !ok "int f(int a[_Atomic (3)]);"
#guard ok "int *_Atomic p, *_Atomic const (q);"
-- §6.7.6p6: as many parentheses around the identifier as there are
#guard ok "int (((f)))(int T) { return T; }"
#guard ok "typedef int T; int ((((f))))(int T) { return T; } T x;"
#guard ok "int (((f)))(a, b) int a, b; { return a + b; }"
-- the body has the parameters of `f`, and not those of the member `g`
#guard ok "typedef int T; int (*f(int a))[sizeof(struct { int g(int T); })] { T b = a; return 0; }"
-- an identifier list without a definition has a derivation; the elaborator rejects it (§6.7.6.3p3)
#guard ok "int f(a), g(a, b), x;"
#guard ok "int f(a) int a; { return a; } int g(b) { return 0; } int h(c);"
#guard !ok "_Atomic(int) x;"
#guard !ok "int x = sizeof(static int);"
#guard !ok "struct s { static int x; };"
#guard !ok "int f(int) int x; { }"
#guard !ok ""
#guard !ok ";"

/-! ## Typedef names (§6.7.8) -/

-- `T * x;` declares `x` when `T` is a typedef name, and multiplies when not
#guard (parseSrc "typedef int T; void f(void) { T * x; }").toOption.bind (·[1]?) =
  some "(function-definition (type-specifier void) (direct-declarator (direct-declarator f) ( \
    (type-specifier void) )) (compound-statement { (declaration (typedef-name T) (declarator \
    (pointer *) (direct-declarator x)) ;) }))"
#guard (parseSrc "int T, x; void f(void) { T * x; }").toOption.bind (·[1]?) =
  some "(function-definition (type-specifier void) (direct-declarator (direct-declarator f) ( \
    (type-specifier void) )) (compound-statement { (expression-statement \
    (multiplicative-expression (primary-expression T) * (primary-expression x)) ;) }))"
-- `(T)(x)` is a cast or a call
#guard (ex "(T)(x)").map (·.startsWith "(postfix-expression (primary-expression ( (primary-expression T) )) (") = some true
#guard (parseSrc "typedef int T; int x = (T)(1);").toOption.bind (·[1]?) =
  some "(declaration (type-specifier int) (init-declarator (direct-declarator x) = \
    (cast-expression ( (typedef-name T) ) (primary-expression ( (constant 1) )))) ;)"
-- an inner declaration hides the typedef name to the end of its block (§6.2.1p4)
#guard ok "typedef int T; void f(void) { { int T; T = 1; } T x; }"
#guard !ok "typedef int T; void f(void) { int T; T x; }"
#guard !ok "typedef int T; void f(void) { T = 1; }"
-- the scope starts at the end of the declarator (§6.2.1p7)
#guard ok "typedef int T; void f(void) { T T; T = 1; }"
#guard ok "typedef int T; void f(void) { int T = sizeof(T); }"
#guard !ok "typedef int T; void f(void) { T T, U = (T)1; }"
-- after a type specifier, an identifier is a declarator (§6.7.2p2)
#guard ok "typedef int T; unsigned T; "
#guard ok "typedef int T; struct s { int T; T x; };"
#guard ok "typedef int T; typedef T T2; T2 x; const T y; T const z;"
-- a typedef name in its own declaration, later a type
#guard ok "typedef struct s { struct s *n; } s; s v; typedef int (*fn)(s); fn g;"
-- parameters: a name that can be a typedef name is one (§6.7.6.3p11)
#guard (parseSrc "typedef int T; int f(int (T));").toOption.bind (·[1]?) =
  some "(declaration (type-specifier int) (direct-declarator (direct-declarator f) ( \
    (parameter-declaration (type-specifier int) (direct-abstract-declarator ( \
    (typedef-name T) ))) )) ;)"
#guard (parseSrc "int f(int (x));").toOption.bind (·[0]?) =
  some "(declaration (type-specifier int) (direct-declarator (direct-declarator f) ( \
    (parameter-declaration (type-specifier int) (direct-declarator ( (direct-declarator x) ))) \
    )) ;)"
-- a parameter hides a typedef name in the prototype and in the function's body
#guard ok "typedef int T; int f(int T, int a[T]);"
#guard ok "typedef int T; int f(int T) { return T * 2; } T x;"
#guard !ok "typedef int T; int f(int T) { T y; return 0; }"
#guard ok "typedef int T; int (*f(int T))(T x);"
-- enumeration constants hide typedef names, too (§6.2.1p7)
#guard ok "typedef int T; void f(void) { enum { T = 1 }; int x = T * 2; }"
#guard ok "typedef int T; void f(void) { int x = (int)(enum { T })1; x = (int)T; }"
#guard ok "typedef int T, U; int x = sizeof(enum { T = 1, U = T + 1 }) + U;"
-- those of the parameter list of a definition also in its body (§6.2.1p4): `T * x` multiplies
#guard (parseSrc "typedef int T; int f(enum { T } e) { T * x; }").toOption.bind (·[1]?) =
  some "(function-definition (type-specifier int) (direct-declarator (direct-declarator f) ( \
    (parameter-declaration (enum-specifier enum { (enumeration-constant T) }) \
    (direct-declarator e)) )) (compound-statement { (expression-statement \
    (multiplicative-expression (primary-expression T) * (primary-expression x)) ;) }))"
#guard !ok "typedef int T; int f(enum { T } e) { T x; }"
#guard ok "typedef int T; int f(enum { T } e) { return 0; } T x;"
#guard ok "typedef int T; int f(enum { T } e, int a[T]); T x;"
#guard ok "typedef int T; int ((f))(int a[sizeof(enum { T })]) { return T + 1; }"
-- and not in the rest of the declarator, nor those of another list of it
#guard ok "typedef int T; int (*f(enum { T } e))(T x) { return T + 1; }"
#guard ok "typedef int T; int (*f(int e))(enum { T } x) { T y; }"
#guard ok "typedef int T; int (*f())(int g(enum { T } e)) { T y; }"
#guard ok "typedef int T; int f(int g(enum { T } e), T x) { T y; }"
#guard ok "typedef int T; int g(enum { T } e); int f(e) int e; { T y; }"
-- a selection or iteration statement and each substatement is a block (§6.8.4p3, §6.8.5p5)
#guard ok "typedef int T; void f(void) { while (sizeof(enum { T }) == 4) T + 1; T x; }"
#guard ok "typedef int T; void f(void) { if (sizeof(enum { T })) T + 1; else T + 1; T x; }"
#guard ok "typedef int T; void f(void) { if (1) sizeof(enum { T }); else { T x; } T y; }"
#guard ok "typedef int T; void f(void) { switch (sizeof(enum { T })) T + 1; T x; }"
#guard ok "typedef int T; void f(void) { do sizeof(enum { T }); while ((T)1 + sizeof(enum { T })); T x; }"
#guard ok "typedef int T; void f(void) { for (sizeof(enum { T }); T; T) T + 1; T x; }"
#guard ok "typedef int T; void f(void) { for (int T; ; ) if (1) ; T x; }"
-- other statements are none
#guard !ok "typedef int T; void f(void) { sizeof(enum { T }); T x; }"
#guard !ok "typedef int T; void f(void) { l: sizeof(enum { T }); T x; }"
-- a block of a `for` statement (§6.8.5p5)
#guard ok "typedef int T; void f(void) { for (int T = 0; T < 1; T++) ; T x; }"
-- labels have their own name space (§6.2.3)
#guard ok "typedef int T; void f(void) { T: ; goto T; }"
-- and members and tags each (§6.2.3p1)
#guard ok "typedef int T; struct T { T T; unsigned U; } s; T x; int f(void) { T y = s.T; return y; }"
#guard ok "typedef int T; void f(void) { struct { T T; } s = { .T = 1 }; T: s.T = 2; T x; goto T; }"
-- one type specifier at least, and none beside a typedef name (§6.7.2p2)
#guard !ok "const x;"
#guard !ok "static f(void) { return 0; }"
#guard !ok "int f(const x);"
#guard !ok "struct s { const : 3; };"
#guard !ok "typedef int T; T unsigned x;"
#guard !ok "typedef int T; T struct s x;"
#guard ok "typedef int T; T const static x; unsigned const long y;"
-- no typedef name in an identifier list (§6.9.1p6)
#guard !ok "typedef int T; int f(a, T) int a, T; { return a; }"
-- the examples of §6.7.8p6
#guard ok "typedef signed int t; typedef int plain; struct tag { unsigned t:4; const t:5; plain r:5; }; \
  void g(void) { t f(t (t)); long t; t = 1; }"
#guard ok "void f(__builtin_va_list ap);"

/-! ## Statements and external definitions (§6.8, §6.9) -/

#guard one "void f(void) { if (a) if (b) c; else d; }" =
  some "(function-definition (type-specifier void) (direct-declarator (direct-declarator f) ( \
    (type-specifier void) )) (compound-statement { (selection-statement if ( \
    (primary-expression a) ) (selection-statement if ( (primary-expression b) ) \
    (expression-statement (primary-expression c) ;) else (expression-statement \
    (primary-expression d) ;))) }))"
#guard one "int f(void) { for (;;) { } l: return 0; }" =
  some "(function-definition (type-specifier int) (direct-declarator (direct-declarator f) ( \
    (type-specifier void) )) (compound-statement { (block-item-list (iteration-statement for ( \
    ; ; ) (compound-statement { })) (labeled-statement l : (jump-statement return \
    (constant 0) ;))) }))"
#guard ok "void f(void) { switch (x) { case 1: case 2: y; break; default: ; } }"
#guard ok "void f(void) { do x; while (y); while (x) ; for (x; y; z) ; for (int i; ; ) ; }"
#guard ok "void f(void) { goto l; l: continue; break; return; }"
#guard !ok "void f(void) { if a b; }"
#guard !ok "void f(void) { l: }"                  -- a label needs a statement (§6.8.1)
#guard !ok "void f(void) { case: ; }"
#guard !ok "void f(void) { do x while (y); }"
#guard !ok "void f(void) { for (x; y) ; }"
#guard !ok "void f(void) { else ; }"
#guard !ok "void f(void) { int x }"
#guard !ok "void f(void) { "
#guard !ok "void f(void) { } }"
#guard !ok "void f(void) { void g(void) { } }"   -- no nested function definitions
#guard !ok "void f(void) { return 1 }"

-- `__counted_by ( identifier )` among the qualifiers of a `*`
#guard ok "int f(int *__counted_by(n) p, int n);"
#guard ok "int f(const int *const __counted_by(n) restrict p, unsigned n) { return p[0]; }"
#guard ok "int f(int *__counted_by(n), int n);"
#guard !ok "int f(int *__counted_by(n + 1) p, int n);"
#guard !ok "int f(int *__counted_by p, int n);"
#guard !ok "int f(int *__counted_by() p, int n);"
#guard !ok "int f(int __counted_by(n) p, int n);"
#guard !ok "int __counted_by;"

/-! ## Soundness -/

open Ast in
/-- What `parse_sound` says of a result: its tree derives the tokens. -/
example (ts : List LTok) (tu : TransUnit) (h : parse ts = .ok tu) :
    Scoping.Right (ts.map (·.tok)) (TransUnit.tree tu) := parse_sound h

end ParseTests
