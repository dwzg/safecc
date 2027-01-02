# The front end: from a source file to the core language

Status: done; what the theorems leave out is in [08-open-work.md](08-open-work.md)
(begun 2026-12-12). This note fixes the stages of the front end,
from a source file to the core language (`safecc.C.Syntax`) that the
semantics and the compiler take, and what is proved about each.
Clean-room rule: the front end is designed from the C17 standard and the
papers in `docs/provenance.md`.

## Stages

The front end follows the translation phases of C17 §5.1.1.2p1.

1. **Phases 1 to 3: lexing** (`safecc.Front.Lex`). Done.
   - *Phase 1.* Trigraphs are replaced (§5.2.1.1).
   - *Phase 2.* Line splices are deleted.
   - *Phase 3.* The text becomes preprocessing tokens, white space,
     comments and new-lines.
   - Each class of preprocessing token is a regular expression
     transcribed from the grammar of §6.4. The lexer finds the longest
     prefix that is a preprocessing token (§6.4p4), with a matcher based
     on the derivatives of regular expressions (`safecc.Front.Regex`).
   - *What is proved.*
     - The matcher is correct (`accepts_iff`).
     - The longest-prefix search is correct (`longestPrefix_some`).
     - A successful lex meets the declarative specification `Lexes`
       (`lex_sound`): the items' spellings are the text, each token is in
       its class, and no longer prefix is a preprocessing token.
   - *Tested.* `scripts/difftest-run.sh` checks the tokens against
     clang's, on the corpus and on `tests/Lex`.
   - *Implementation-defined choices.*
     - Source characters are Unicode scalar values, read as UTF-8.
     - A carriage return before a new-line ends a line.
     - Identifiers take no characters beyond those of §6.4.2.1 and
       universal character names.
   - *Errors.* A source file that does not end in a new-line, an unmatched
     quote (§6.4p3) and an unterminated comment are reported.
2. **Phase 4: preprocessing** (`safecc.Front.Preprocess`). Done, tested and
   proved: the tokens are those that §6.10 gives (`preprocess_sound`, against the
   specification `safecc/Front/PP/ExecSpec.lean`), and no others (`phase4_unique`).
   See `14-preprocessor.md`.
   - *Directives.* `#define` and `#undef` (object-like and function-like
     macros, `#` and `##`); `#if`, `#ifdef`, `#ifndef`, `#elif`, `#else`
     and `#endif`, with the constant expressions of §6.10.1
     (`safecc.Front.PPExpr`, in `intmax_t` and `uintmax_t`; overflow and
     division by zero are errors); `#include`; `#line`, `#error`,
     `#pragma` (ignored) and the null directive. Any other directive is
     an error.
   - *Macro replacement* follows §6.10.3. A mark in the text shows where
     the replacement of a macro ends; its name is not replaced before that,
     and one that was found there stays as it is (§6.10.3.4p2). It is
     proved to be what §6.10.3 says: `expandAll_sound`, against the
     specification `safecc/Front/PP/Spec.lean`, which gives at most one result
     (`repl_unique`). See `14-preprocessor.md`. The arity of a call is checked as C17 states it: a
     variadic macro needs more arguments than named parameters.
   - *Predefined macros* (§6.10.8): `__STDC__`, `__STDC_HOSTED__` (0),
     `__STDC_VERSION__` (`201710L`), `__LINE__`, `__FILE__`, `__DATE__`
     and `__TIME__` (fixed, so builds are reproducible),
     `__STDC_UTF_16__`, `__STDC_UTF_32__`, the `__STDC_NO_*__` macros
     for atomics, complex, threads and VLAs, `__riscv` and
     `__riscv_xlen`, `__safecc__`, and of what gcc and clang define
     `__CHAR_BIT__`, `__SIZEOF_SHORT__` to `__SIZEOF_POINTER__`,
     `__BYTE_ORDER__` with its two values, and `__LP64__` and `_LP64` on RV64.
   - *Headers.* The freestanding headers of §4p6 (`<float.h>`,
     `<iso646.h>`, `<limits.h>`, `<stdalign.h>`, `<stdarg.h>`,
     `<stdbool.h>`, `<stddef.h>`, `<stdint.h>`, `<stdnoreturn.h>`) are
     built in (`safecc.Front.Headers`). They are generated from the
     target's data model, so they agree with the J.3 profile. A quoted
     `#include` is looked up first next to the including file.
     `<safecc.h>` is built in too: it is for what safecc adds to the
     language, the keyword `__counted_by` of the safe profile
     (`07-safe-profile.md`), and for safecc it declares nothing;
     `include/safecc.h` makes the keyword a macro that expands to
     nothing for another compiler.
   - *Header names* (§6.4.7) are read from the characters
     after `#include`, or from the replacement of the tokens (§6.10.2p4).
   - *Rejected beyond the constraints:* what is undefined, also where gcc or clang
     take it: a header name with `\`, `'`, `//` or `/*` (§6.4.7p3), `#pragma STDC` with
     another form than the three of §6.10.6p2. `14-preprocessor.md` has the list.
   - *Taken beyond the standard:* a quote without its partner in a skipped group,
     as in `don't` (undefined, §6.4p3).
   - *Limits.* 200 nested includes and 4,000 nested groups (§5.2.4.1p1).
   - *Tested.* `safecc -E FILE` prints the result. `scripts/difftest-run.sh`
     checks that its tokens are clang's on `tests/Preprocess`, which has
     the examples of §6.10.3.5, and `scripts/difftest-random.sh` that they are
     the host compiler's on random texts (`tests/Random/gen_macros.py`). Unit
     tests are in
     `safecc_tests/Preprocess.lean`.
   - *Pragmas.* Every `#pragma` is ignored, and the `_Pragma` operator
     (§6.10.9) is removed with its operand after macro replacement. The
     `STDC` pragmas ask for what is the case: no contraction of
     floating expressions, no access to the floating-point environment.
   - *Not done.*
     - Speed: the lexer runs on derivatives without caching, about
       0.6 MB of text a second.
   - *Conditions.* The expression is parsed by the grammar of §6.5 and
     evaluated with the arithmetic of the program; `condValue_sound` proves the
     value to be that of §6.10.1p4.
   - *Trusted.* The headers, the predefined macros and the reserved names are in
     the specification as the functions that the preprocessor uses.
   - *What is rejected has no meaning* (`preprocess_complete`, `preprocess_iff`), but for
     three limits with a message each (`limits`): 200 levels of `#include`, 4,000 of
     groups that are processed, and 100,000,000 steps for each text whose macros are
     replaced. The fuel of an `#if` expression is proved enough.
3. **Phases 5 to 7: tokens** (`safecc.Front.Token`). Done, specified
   (`safecc.Front.TokenSpec`) and proved (`tokens_iff`).
   - *Phase 5.* The characters and escape sequences of character
     constants and string literals become values (§6.4.4.4, §6.4.5). A
     universal character name is checked against §6.4.3p2, a numeric
     escape against the range of its element type (§6.4.4.4p9).
   - *Phase 6.* Adjacent string literals are concatenated (§6.4.5p5),
     after phase 5, so `"\x12" "3"` has two elements. Each is encoded
     with the prefix that one of them has, also one that stands before
     it: `"é" L"b"` has two elements of type `wchar_t`.
   - *Phase 7.* Preprocessing tokens become tokens (`Token`): keywords
     (§6.4.1), identifiers, integer constants with the type of §6.4.4.1p5
     for the target's data model, character constants with their value
     and type, string literals with their elements, and punctuators
     (digraphs as their equivalents, §6.4.6p3). Floating constants are
     recognised (§6.4.4.2) and kept as spelled; the elaborator gives
     them their value (stage 8). A
     pp-number that is no constant, an integer constant too large for
     its types (§6.4.4p2) and a stray character are errors (§6.4p2).
   - *Implementation-defined choices* (J.3.4).
     - The execution character set is Unicode: UTF-8 in character
       strings, UTF-16 in `char16_t` strings, code points in `wchar_t`
       and `char32_t` strings. The types are those of Linux on RISC-V:
       `wchar_t` is `int`, `char16_t` is `unsigned short`, and `char32_t`
       is `unsigned int`. (gcc for bare machines takes `unsigned long` for
       `char32_t` on RV32.)
     - An integer character constant of several characters, or of a
       character that is not one byte (it stands for its UTF-8 bytes),
       has the value of its bytes as the digits of a number in base 256,
       in the 32 bits of an `int`: `'ab'` is `0x6162`, as in gcc and
       clang. A wide one has the value of its last character.
     - String literals with different prefixes are not concatenated.
   - *Tested.* `safecc --tokens FILE` prints the tokens. Unit tests are
     in `safecc_tests/Token.lean`.
4. **Parsing** (`safecc.Front.Grammar`, `safecc.Front.Ast`,
   `safecc.Front.Parse`). Done, proved sound.
   - *The grammar.* `Grammar.rules` is a table of the productions of
     Annex A.2, all of them, one line for each as the standard writes
     them; an optional symbol (§6.1p1) is an item of its own kind.
     `Derives s ts t` says that the symbol `s` derives the tokens `ts`
     with derivation tree `t`.
   - *The syntax tree* (`Ast`) is what the elaborator will read:
     expressions, declarations, statements, as written. Each syntax tree
     stands for one derivation tree (the functions named `tree`), so it
     keeps the parentheses, the order of the specifiers and the
     trailing commas.
   - *The parser* is a recursive descent parser on fuel; binary
     operators are read by their levels.
   - *Typedef names.* A typedef name is told from an identifier by the
     scope of its declaration (§6.7.8p3), so the parser keeps the
     scopes of the ordinary identifiers: file scope, blocks (also those
     of selection and iteration statements, §6.8.4p3, §6.8.5p5),
     function prototypes, and the parameter list of a definition, with
     the enumeration constants in it, in its body (§6.2.1p4). A
     declarator's identifier is in scope from the end of the declarator
     (§6.2.1p7). In declaration specifiers an identifier is a typedef
     name only if no type specifier came before (§6.7.2p2), and in a
     parameter declaration an identifier that can be a typedef name is
     one (§6.7.6.3p11).
   - *What is proved.* `parse_sound`: if `parse` returns a syntax tree,
     its tree is a derivation of the tokens from `translation-unit`, and
     the one that the standard means (`Scoping.Right`).
     - The proof is by checking each result: `parse` runs the parser,
       builds the derivation tree and checks it against the table
       (`Tree.check`, which looks at each node once), and compares its
       leaves with the tokens. `Tree.check_sound` proves that a tree
       that passes is a derivation. `Scoping.right` checks the rules on
       scopes, typedef names, specifiers and `else` in the same way.
     - So the theorem does not depend on how the parser is written, and
       stays true when the parser changes. A parser bug shows as an
       internal error on that input, not as a wrong tree. What it costs:
       two more passes over the tree, 0.5 s of 1.3 s of `parse` for
       99,000 lines with 11,000 functions. The compiled check looks the
       productions up in a table (`prods_eq_fast`, `@[csimp]`), and the
       parser and the check keep the names in a tree (`Scoping.Env`).
     - The grammar is ambiguous, above all where `typedef-name` is an
       identifier. `safecc/Front/Scoping.lean` has the rules that choose
       a derivation, and `15-tokens-and-names.md` says how to read them.
       They leave only one (`right_unique`).
     - The other direction, `parse_complete`: what has a derivation that
       the standard means is accepted, but for the forms that
       `Scoping.taken` names. So `parse` succeeds if and only if there is
       such a derivation (`parse_iff`), and its fuel is enough for any
       input. This proof is about the functions of the parser
       (`safecc/Front/Complete`), and a change of them changes it.
   - *Not accepted* (`safecc.Front.Taken`): `_Atomic ( type-name )` (§6.7.2.4;
     `__STDC_NO_ATOMICS__` is defined), `*` in array declarators
     (§6.7.6.2; `__STDC_NO_VLA__` is defined), three constraints or
     reserved names that the parser checks itself, and `__counted_by` among
     the specifiers.
   - *Depth.* The compiled parser is recursive: 100,000 nested parentheses
     are parsed. It can run out of stack on deeper ones, which the theorems
     do not speak of.
   - *Headers.* `offsetof` is now `((size_t)&((type *)0)->member)`,
     which is in the grammar; the elaborator has to take it as an
     integer constant expression (§6.6p10).
5. **Elaboration** (`safecc.Front.Elab`). Done for the language below,
   tested, not proved.
   - *What it does.* The syntax tree becomes a program of the core
     language. Every conversion the standard performs implicitly is
     written out (03-semantics, decision 1): lvalue conversion and the
     conversions of arrays and function designators (§6.3.2.1), the
     integer promotions (§6.3.1.1), the usual arithmetic conversions
     (§6.3.1.8), and conversion as if by assignment (§6.5.16.1) of
     operands, arguments, results and initializers. Constant expressions
     (§6.6) are evaluated with the operations of the semantics; an
     expression whose evaluation would be undefined is not constant. The
     constraints of clause 6 are checked: a violation is an error that
     names the clause.
   - *Scopes and names* (§6.2.1, §6.2.3). The core language has one name
     for each object of a function and no scopes for tags, so an object
     or tag of an inner scope gets a name of its own when its source name
     is taken. An object of a block with static storage duration and the
     array of a string literal become objects of the program, under
     names that are no identifiers (`f.x.1`, `.str.1`).
   - *Initializers* (§6.7.9). An initializer is read as a list of leaves,
     a subobject and its value, in the order of the list: designators,
     elided braces, string literals for arrays, arrays of unknown size.
     For static storage duration the leaves are constants and become the
     `InitItem`s of a global, which start-up applies to zeroed bytes. For
     an automatic object they become assignments at the declaration,
     after assignments of zero to the scalars the list leaves out. An
     initializer for another member of a union overrides what was listed
     for the union before.
   - *Scopes* (§6.2.1p4, p7). A selection or an iteration statement is a
     block, and so is each of its substatements (§6.8.4p3, §6.8.5p5,
     `oneBlock`): the tags, the enumeration constants and the unnamed
     objects of its expressions end with it. What the parameter list of a
     function definition declares has the scope of the body
     (`DeclInfo.scope`), also in a definition with an identifier list,
     where clang ends it before the body; elsewhere it ends with the
     declarator. A parameter is in scope from the end of its declarator
     on, in the rest of the list too (`bindParam`), so the `n` of
     `int f(int n, int a[n])` is the parameter, and the array one of
     variable length, which is not supported. In the proved fragment no
     type name defines a type (`ltyName_defines`) and no parameter list
     does; the semantics hides the names of the parameters in the rest of
     the list (`hideId`, `lparamL`).
   - *Declarations at file scope* (§6.9). Tentative definitions become
     zero-initialised objects; a function or object that is used has to
     be defined in the program.
   - *Translation units* (§5.1.1.1, phase 8 of §5.1.1.2;
     `safecc.Front.Elab.Link`). A program is the files the driver is
     given, each a translation unit. Each is preprocessed and parsed
     alone and elaborated with its own file scope; then the units are
     put together into one core program.
     - *Linkage* (§6.2.2). An identifier with external linkage keeps its
       name in the core program and is one object or function for all
       units. One with internal linkage is an object or function of its
       unit: in a program of several units its core name tells the unit
       (`x.u1`; no identifier of the source has such a name). `extern`,
       and a function declared without a storage-class specifier, take
       the linkage of a declaration that is visible (§6.2.2p4, p5). A
       unit that has an identifier with both linkages (§6.2.2p7,
       undefined) is rejected.
     - *Types.* A structure or union type that two units declare is two
       types, which are compatible if the tags are the same and, when
       both are complete, the members correspond (§6.2.7p1). The core
       program has one type for them: `mergeTags` starts from the types
       with the same kind and tag (or none) and tells apart those whose
       members, bit-fields, alignments or qualifiers differ, until
       nothing changes, so types that refer to each other are handled;
       a type that a unit leaves incomplete goes with the complete type
       of that tag. The tags are then renamed in the whole program.
       Where the standard asks for less than equal members (member
       types that are compatible and not the same; the members of a
       union in another order; an incomplete type whose tag two other
       units complete differently), the types stay two.
     - *Declarations in two units* (§6.2.7p2). The types that the units
       give an object or function have to be compatible after that.
       Otherwise the program is undefined, and it is rejected; the
       message names both files. gcc and clang do not look.
     - *Definitions* (§6.9p5, §6.9.2p2). A tentative definition is a
       definition of its unit; an object or function with external
       linkage has at most one definition in the program, and one if it
       is used.
     - *Inline functions* (§6.7.4). If every declaration of a function
       with external linkage at file scope in a unit has `inline`
       without `extern`, the definition of the unit is an inline
       definition, which is no external definition (§6.7.4p7). Whether
       a call uses it or the external definition is unspecified: every
       call uses the external definition, and inline definitions are
       not part of the core program. So a function that is used and has
       inline definitions only is rejected (§6.9p5, undefined; gcc and
       clang at `-O0` fail to link it). The constraints of §6.7.4p3 on
       an inline definition with external linkage are checked (no
       modifiable object with static storage duration, no reference to
       an identifier with internal linkage), and a function declared
       with `inline` has to be defined in the unit (§6.7.4p7). Function
       specifiers are for functions (§6.7.4p2) and not for `main`
       (§6.7.4p4).
   - *`main`* (§5.1.2.2.1) is `int main(void)` or
     `int main(int argc, char *argv[])`. The second is called by a
     function the elaborator adds as the entry point, with `argc` 0 and
     an `argv` whose one element is a null pointer: the program gets no
     arguments.
   - *Storage duration.* There is one thread, so an object declared with
     `_Thread_local` (§6.7.1, §6.2.4p4) is an object with static storage
     duration; the constraints of §6.7.1p2 to p4 are checked.
   - *Alignment specifiers* (§6.7.5). The alignments are the powers of
     two up to 16, the alignment of `max_align_t`. A member with a
     stricter alignment than its type comes after padding, a member of
     the core type that the source cannot name, and the type gets that
     least alignment (`CompositeDef.align`). Of several declarations of an
     object, in the proved fragment each definition has a specifier and
     every one that has one asks for the same alignment (`lalObj`,
     §6.7.5p7). An object with a stricter
     alignment than its type is, in the core program, a structure with
     that least alignment and the object as its one member: the object
     is at its start, so the lvalue that names the one names the other.
     For an automatic object the elaborator defines that structure before
     the declaration (`padType`), and the surface semantics has the same one
     (`PEnv.padTy`, `lalignD`, since 2026-12-30): the block allocates it, and the
     declaration does what it does without the specifiers. So neither the
     semantics nor the interpreter sees a pointer that leaves the object
     for its padding (up to 15 bytes) as undefined. Outside the proved
     fragment stay an array whose size its initializer gives, specifiers
     that define a structure type besides, and the declaration of a `for`
     statement.
   - *Flexible array members* (§6.7.2.1p18). The core type has no such
     member: its alignment is a least alignment of the type, and the
     member expression is the lvalue of an array of unknown size at the
     offset after the other members. The elements are part of whatever
     object the structure lies in (a union with room for them, an array
     of characters); the interpreter checks accesses against that
     object. The constraints of §6.7.2.1p3 and p18 are checked.
   - *`restrict`* (§6.7.3p8) changes nothing: a translator may ignore it
     (§6.7.3.1p6). On a type that the specifiers give without a typedef
     name, which is no pointer type, the parser rejects it (§6.7.3p2).
     Open: a typedef name of a type that is no pointer type, and a pointer
     to a function, are accepted.
   - *Array parameters* (§6.7.6.3p7). The type qualifiers in the
     outermost array declarator of a parameter qualify the pointer it
     becomes; `static` there is a promise of elements, which is not
     checked.
   - *Volatile objects* (§6.7.3p7). An access is a `vload` or `vstore`
     of the core language; `op=`, `++` and `--` read once and write once.
     Where the lvalue has neither a side effect nor a volatile access
     (`effectFree`; a call, as for the conversion of a floating value to
     an integer, counts as one), it is evaluated for the read and for the write
     (`volatileOnce`): the right operand is evaluated before the read
     (§6.5.16.2p3) and kept in the elaborator's object `.scratch` unless
     it has no effect either, and the value of a postfix operator is
     computed back from the value stored, but for `_Bool`. Any other
     lvalue is evaluated once, before the right operand, and its address is
     kept in the object of the unit or of the function for it
     (`volatilePlace`, `placeNm`). Where there is no such object, for
     the postfix operators on a `_Bool` and in the safe profile, the lvalue,
     the right operand and the old value are kept in temporaries.
     What an access is, is implementation-defined, and the core
     language has volatile accesses of integers and pointers only:
     - a `float` or `double` is accessed as the integer of its encoding
       (stage 8), a `long double` as the two halves of its encoding,
       the low one first;
     - a pointer is accessed once. The value keeps its provenance, and the
       access in the trace has the address as a number. At an address of a
       device the access is undefined in the semantics: volatile pointers are
       for objects in memory;
     - a structure or union as a whole (initialized, assigned, passed,
       returned) is read and written by its bytes, which is no access to
       its volatile members, and none to the object if it is volatile
       itself. The observable accesses are those through the members;
     - an integer of 64 bits on RV32 is accessed as two words, the low
       one first (stage 7).
   - *Members of structure values* (§6.5.2.3p3). The value of a call, an
     assignment, `?:` or a comma is no lvalue; it is kept in a temporary
     object of the block (§6.2.4p8), and the member is read from there.
     Outside the safe profile a member that is no array or `volatile`
     member is read at once from the object the value is that of, where the
     expression has one (`Elab.valAddr`): not that of a call, but
     `Ast.nameUnit` assigns the value of a call to an object before. A
     bit-field is read there too, where that object is one that may be
     named more than once (`Elab.lvRead`), as its bytes are read one by one.
     The surface semantics gives these members a meaning
     (`Sem.rvMem`, `Sem.rvBit`), but not an array member: it would need the
     lifetime of the temporary object (§6.2.4p8), which ends with the full
     expression. An element of such a member that is only read needs less:
     for the value of a call `Ast.nameUnit` writes `f(x).a[i]` as
     `(*(t = f(x), &t)).a[i]` (`Ast.derefKept`, `keptDims`). It is left
     to the elaborator where the element is modified, its address is taken or
     the array is used as a pointer; and so are `(t = u).a[i]` and
     `(c ? t : u).a[i]`, which need a copy whose type the rewriting does not
     know. The type of the object for the value of a call comes from the
     declarations in scope (`Ast.Rets`): of a function, or of an object,
     member or element that points to one. Nor has the semantics a meaning
     for a member of the value of an assignment to an lvalue
     such as `*p`, whose member the elaborator reads from an object of its own.
   - *Compound literals* (§6.5.2.5). Outside a function the literal is
     an object of the program with a constant initializer: `Ast.statUnit`
     declares it at file scope before the declaration that has the
     literal, `static T x = { ... };`, and puts its name
     (`Elab.statLitName`) in the place of the literal, so that the surface
     semantics needs no more to give it a meaning. Left to the elaborator is
     the literal of a declaration that defines a type. In a function
     it is an object of the innermost enclosing block that the
     initializer's assignments fill each time the literal is evaluated.
     `Ast.nameUnit` (`safecc.Front.NameLits`) declares that object in the
     block, under a name (`Elab.litName`) that the literal's type name
     gets; the declaration only gives the object its type. The few
     literals it leaves out (see there) the elaborator allocates where it
     meets them.
   - *Generic selections* (§6.5.1.1). The association is chosen by the
     type of the controlling expression after lvalue conversion; the
     controlling expression and the other associations are checked and
     then dropped, with what they would have added to the program.
   - *Anonymous structures and unions* (§6.7.2.1p13) are members the
     core type names `.i`; a member name is looked up through them, in
     expressions and in designators.
   - *Declarations that are written in another way* (`safecc.Front.Rewrite`,
     steps of `Ast.unitDecls`). The elaborator and the surface semantics
     both read the unit after these steps, so they need no case of their
     own, and no theorem says that a step keeps the meaning: like the rest
     of `unitDecls`, each is part of what the surface semantics says a
     program means. A step is done only where conditions on the syntax hold
     that are there to make it safe, of the constraints too; elsewhere the
     elaborator compiles the declaration as it is, outside the proved fragment.
     What is proved is on which programs they matter: a unit without any of
     these constructs, nor a compound literal at file scope (`Ast.plainUnit`),
     has the declarations that the older steps give (`Ast.unitDecls_plain`).
     The tests are `tests/Random/gen_decls.py`, for valid programs,
     `tests/Run/rewrite_*.c`, and `tests/Run/reject/rewrite_*.c`, invalid
     programs that a step would make valid but for a condition.
     - `orderUnit`: a storage-class specifier behind another specifier, `const static int k;`
       or `struct s {...} static g;`, goes first (§6.7.2p2; obsolescent by §6.11.5).
     - `parenUnit`: a declarator in parentheses is written without them where nothing changes how it binds
       (§6.7.6p6): `int (max)(int a, int b)`, `int (*p)`, not `int (*p)[3]`.
     - `threadUnit`: `_Thread_local` is left out (§6.2.4p4: safecc has one
       thread), if all constraints hold that are on the specifier: §6.7.1p2 to
       p4, and that no initializer of an object with static or thread storage
       duration names such an object, whose address is no address constant
       (§6.6p9, §6.7.9p4; until 2026-12-25 safecc took `_Thread_local int t;
       int *p = &t;`). Where they do not hold the elaborator reports it, and
       `threadMixed` compares the units of a program.
     - `hoistUnit`: declarations with `extern` and of functions in a block
       go to file scope (§6.2.2p4, p5), if all declarations of the identifier
       write the same type, so that none completes the type of another
       (§6.2.7p4), and all identifiers and tags in it mean the same there. In
       the function, all that names it has to be in the scope of such a
       declaration, of any block (`linkScope`).
     - `idleUnit`: a function that the unit declares with a parameter type list and
       neither defines nor refers to, as a header has many, becomes a typedef of the same
       declarator, `int f(int a);` as `typedef int f:idle(int a);`. A typedef has to meet
       the same constraints, so an error in the declaration is still reported. Not
       where two declarations write the type in different ways. What refers
       to the function is decided on the syntax tree with the scopes of parameters
       and blocks (`ExtDecl.harmless`). A reference that this missed could only make the
       elaborator reject the program, which it does anyway for a function that is used
       and not defined.
     - `laterUnit`: a pointer at file scope to a structure that is completed
       later, `static struct node *head; struct node {...};`, is declared behind the
       structure, if nothing in between names it. `struct node;` stays in its place. An
       object of the structure type itself does not move: with internal linkage
       its type has to be complete where it is declared (§6.9.2p3).
     - `dimUnit`: an array at file scope that is declared without a size, used, and completed
       later, `extern int t[]; ... t[1] ... int t[2];`, gets the size in its first
       declaration (§6.2.5p22), and a tentative definition `int t[];` that nothing
       completes gets one element (§6.9.2p5). Not where an operand of `sizeof` or `&` names the array before it
       is complete, for only there does the size matter (§6.3.2.1p3), nor
       where the size names something or an initializer list does not show it.
     - `defUnit`: a function that is declared with a prototype and then defined with an
       identifier list, `void f(short *); void f(p) short *p; {...}`, is defined with its
       parameters. Not where the type of one is not its own promotion, for which the
       two are compatible only if the prototype has the promoted type (§6.7.6.3p15).
     - `lateUnit`: a function that is declared as `int f();`, called, and given a prototype
       later gets it in the first declaration too, and the calls in between go through the
       type that it has there, `((int (*)())f)(40, 2)` (§6.7.6.3p14, §6.5.2.2p6, §6.3.2.3p8).
       Not where it is more than called before, where the types of its parameters are not
       their own promotions or name something that is declared later, nor where a function
       with such a call declares a name of the return type again. The elaborator keeps the
       call direct (`namesFn`), so that the safe profile and its bound take it.
     - `typeUnit`: a type name with a function or array declarator in a cast, `sizeof`,
       `_Alignof` or `_Generic`, as in `((void (*)(void))p)()`, gets a typedef name
       (§6.7.8p3), declared before the function. What the type names, an
       enumeration constant in the size of an array too, has to be
       declared at file scope before, and not again in the function.
     - `oldUnit`: a definition with an identifier list gets a prototype, and
       its calls a mark (`Ast.oldCallee`), if the unit has no other use of the
       function (§6.9.1p6). With the mark the types of the arguments have to
       be right before a conversion (`Elab.oldFits`, §6.5.2.2p6), or be the
       signed and the unsigned type of one rank (`Elab.oldSign`), where a value that one of
       them does not have makes the call undefined. A function
       that another unit can call has to have parameters whose types are
       their own promotions; in a program of one unit there is none.
     - `storeUnit`: `register` of a scalar object whose address no `&` can
       take (`&(*p)->next` does not take that of `p`), `auto`, and
       `extern` for a function, say nothing and are left out (§6.7.1); a
       type that a typedef or a qualified object in a block defines is declared before it,
       and the declarations of the other declarators name it by its new tag (`Ast.anonAs`).
     - `packUnit`: the last parameters of scalar type of a function
       that is `static`, or in a program of one unit, and that is only called, but for those that an operand of `&` names, are
       the members of a structure, the last
       parameter, and the arguments a compound literal (§6.9.1p9,
       §6.5.2.2p7), so that eight are left, or seven before an ellipsis. A function that another unit can call, or whose name is
       used for a pointer, keeps the block of arguments described below.
     - `protoUnit`: a type of a parameter in a prototype that takes more than
       pointer declarators or an array gets a typedef name (§6.7.8p3), as
       `int (*cmp)(const void *, const void *)`.
   - *Declarations in a block with `extern`* (§6.2.2p4) name the object
     of the program; the objects of the function are kept clear of its
     name. Where `hoistUnit` leaves one, as it does if an inner declaration
     hides the identifier or changes what a name in the type means, the
     surface semantics has a rule for it (`lextItem`, since 2026-12-30): the
     identifier denotes the object that a declaration at file scope before the
     function declares (`PEnv.file`). The declaration has to write the same
     complete type; outside stay an array whose size only one of the two
     says, a function, and an object that is declared at file scope only after
     the function.
   - *Bit-fields* (§6.7.2.1) are not in the core language. The
     bit-fields that follow each other become one member of the core
     type, an array of `unsigned char`; reading a bit-field loads the
     bytes it lies in and shifts and masks, writing one stores them, a
     byte it shares after loading it for the bits that stay.
     - *Layout* (§6.7.2.1p11, implementation-defined) is that of the
       psABI: from the least significant bit on, each bit-field inside a
       unit of its declared type, a width of 0 ends the unit, and the
       structure is aligned as the declared types of its named
       bit-fields (`CompositeDef.align`). `tests/Layout` has it for
       random structures; clang for RISC-V checks the same assertions.
     - *Types* (§6.7.2.1p5, implementation-defined): every integer type
       is allowed; plain `int` is signed. A bit-field has a type of its
       width (§6.7.2.1p10). Up to the width of `int` that has a lower rank
       than `int` (§6.3.1.1p1), whatever the declared type, so its value is
       promoted (§6.3.1.1p2): to `int` if that has all its values, else to
       `unsigned int`. So `x.f - 5 < 0` holds for an `unsigned long long f : 3`
       that is 1, as with gcc and clang. The values of `x.f = 1`, `++x.f`,
       `x.f++`, `(0, x.f)` and `c ? x.f : x.g` are promoted in the same way,
       as in gcc; clang leaves out `x.f++`. (Until 2026-12-25 the value had
       the declared type.) *Our choice* (§6.7.2.1p5, §J.3.9): the value
       of a wider bit-field has the declared type, as in clang; gcc
       gives it a type of its own width, so that `x.f << 1` is reduced
       modulo 2^33 for an `unsigned long long f : 33` there and not here.
       On RV32 a `long f : 32` is as wide as `int` and has the type `int`
       in expressions, as in clang; gcc leaves it `long`, which has the
       same values. `_Generic` of a bit-field itself, which is not
       promoted, sees the declared type, as in clang.
     - A generic selection (§6.5.1.1) means the expression of the
       association that it takes (`genIx`): the one whose type name names
       the type of the controlling expression, converted as a value is,
       or else the one with `default`. It is an lvalue or a function
       designator if that expression is one (§6.5.1.1p4), so the usual
       `_Generic((x), int: f, double: g)(x)` is a call through it. Every
       expression has to be of the fragment, as the elaborator elaborates
       all of them and drops the others (`genValue`; `elab_generic`). The
       type names are those of casts, and the types are compared with
       `compatible`, which the core language and the elaborator use too:
       `int (*)[]` fits a pointer to an array of any size. Outside: a bit-field as the
       controlling expression or as the one that is taken, `(void *)0`
       and structure values as the latter (`genVal`), type names with
       array or function declarators.
       In an integer constant expression (§6.6p6) of a static assertion, an
       enumerator or the size of an array, a generic selection has the
       value of the association that it takes (`genScope`; `SzScope.genScope`).
       There the controlling expression is a constant or an lvalue such as
       `sizeof` takes (`genCtlTy`), and the expressions of all associations
       are constant. Outside: other controlling expressions there, as
       `(T)0` for a `T` that is no integer type, `&x`, `x + 1` or a volatile
       object; selections in `case` labels, the widths of bit-fields, the
       sizes of member arrays and static initializers; and more than four
       nested in each other (`genDepth`).
     - *Indeterminate bytes.* The core language makes loading a byte
       without a value undefined, and a store to a bit-field loads the
       bytes it shares. So an automatic object without an initializer
       gets zeros in the bytes of its bit-fields where it is declared:
       reading a bit-field that was never written gives 0 and is not
       reported. Open: an object whose declaration a `goto` or `switch`
       jumped over has no such zeros, and the interpreter reports a
       store to its bit-fields as a read of an indeterminate value,
       though the program is defined; and an automatic array without an
       initializer is limited to 4096 bytes of bit-fields.
     - Bit-fields of more than 32 bits use 64-bit arithmetic (on RV32
       that of stage 7).
     - *Volatile bit-fields* (§6.7.3p7, implementation-defined). An
       access is one access of the unit of the declared type that holds the
       bit-field, or of the widest narrower one if another member lies in
       that (`Elab.bitUnit`; docs/planning/10-volatile.md has the rule). A
       simple assignment evaluates its right operand, reads the unit, unless the
       bit-field fills it, and then writes it. In a program that
       can access a bit-field so (`Ast.needsUnits`), the run of bit-fields in
       the core type has the padding of the units too (`Elab.runLen`), and
       ends at a `: 0`.
   - *Arguments* (§6.5.2.2, §6.7.6.3p9, §7.16; `Conv.lean`, "Passing
     arguments"). The core language and the back end pass at most eight
     arguments, in registers. The elaborator gives a function with more
     parameters, or with a variable number of arguments, seven of them
     and one more: a pointer to a *block*, an array of 8-byte slots that
     is an object of the caller (of the block the call is in). The
     caller stores the other arguments there, each in the slots its size
     needs, the arguments after the named ones after their default
     argument promotions (§6.5.2.2p7); the function copies the named
     ones into objects of its own at its start. An argument whose type
     is aligned to 16 bytes (`long double`, and a structure or union
     with a member of it) starts at an even slot, and a block with such
     an argument is aligned to 16 bytes.
     - `<stdarg.h>`: `va_list` is a pointer to a slot. `va_start`
       assigns the address of the first slot after the named
       parameters, which the elaborator knows as `__safecc_va_start`;
       `va_arg` steps over the slots of its type and reads the argument
       there, after stepping to a slot at an address that is a multiple
       of 16 for a type that is aligned so; `va_copy` is an assignment;
       `va_end` does nothing.
     - A function with an ellipsis and at most seven named parameters has
       a parameter `.args` for the address of the block, of a type
       (`argsTy`) that is the last parameter of its function type and
       of no type of the source. In a call that names it, `Ast.nameUnit`
       puts the arguments after the named ones together as one
       (`Ast.Expr.trailing`), and declares the block, one slot for each,
       like the object of a compound literal; where one needs more than a
       slot, and in other calls, the elaborator allocates the block. All
       arguments are evaluated from left to right. The surface semantics
       has these calls (docs/planning/12-variadic.md).
     - In other functions with a block, the pointer to it points to a
       structure without content
       whose tag gives the types of the parameters in the block, without
       the sizes of arrays that are pointed to (`loose`: compatible types
       give the same tag, and so do types that differ in such a size
       only). So other functions whose types are not compatible keep different types in
       the core language, and the interpreter reports a call through a
       pointer of the wrong type (§6.5.2.2p9) as before.
     - This is not the calling convention of the psABI: it cannot be
       seen while safecc compiles every translation unit of a program
       in one run and nothing is linked to it that safecc did not
       compile. It has to change with separate compilation (phase 6).
     - The interpreter reports `va_arg` without a next argument (the
       block ends, or there is none) and with a type larger than the
       argument's (bytes without a value). Open: it does not report
       `va_arg` with a smaller type than the argument's (it gives the
       low bytes), a second argument of `va_start` that is not the last
       parameter (§7.16.1.4p4), or a `va_list` used after its function
       returned while the block of the caller still lives.
   - *Functions without a prototype* (§6.7.6.3p14, §6.5.2.2p6,
     §6.9.1p6; obsolescent, §6.11.6 and §6.11.7). The parser keeps an
     identifier list as parameters without specifiers, and a definition
     has its declaration list.
     - The type `r f()` says nothing about the parameters. In the
       elaborator it is the core type of a function with a variable
       number of arguments and no parameter, which no prototype gives;
       the core program has it in pointer types only.
     - A call through such a type passes every argument after the
       default argument promotions, and its core call has the type those
       arguments give. If the function is defined otherwise the call is
       undefined, and the interpreter reports it (`callMismatch`).
     - A definition with an identifier list (`()` is an empty one) is a
       core function whose parameters have the promoted types; a
       parameter of another type (`char`, `short`, `float`) is an object
       of the body that gets the converted value.
     - Compatibility with a prototype (§6.7.6.3p15) is checked: no
       ellipsis, parameters that are their own promotions, or the
       promoted types of the definition's parameters.
   - *Not supported, as the standard allows:* complex types
     (`__STDC_NO_COMPLEX__`; no freestanding implementation needs them,
     §4p6), variable length arrays (`__STDC_NO_VLA__`), `_Atomic`
     (`__STDC_NO_ATOMICS__`), alignments stricter than 16 (extended
     alignments, §6.2.8p3). An enumerated type is `int` (§6.7.2.2p4);
     gcc takes `unsigned int` for one without a negative value.
   - *What is proved.* A semantics of the surface language is written
     from the standard, fragment by fragment (`safecc.Front.Sem`), and
     the elaborator is proved against it. The first fragment is the
     integer expressions without side effects: integer and character
     constants with their types, enumeration constants, objects of
     integer type that are not volatile, parentheses, the unary
     operators `+ - ~ !`, every binary operator but assignment, `?:`
     and the comma operator. `ty` gives the type of such an expression
     and `val` its value in a memory, or its undefined behaviour, with
     the conversions of §6.3.1.1 and §6.3.1.8 and the evaluation of
     only the operands §6.5.13 to §6.5.15 say. The theorem `elab_int`:
     where the scopes of the elaborator agree with the identifiers of
     the semantics (`Agrees`), the core expression it gives for such an
     expression has the type `ty` gives and evaluates, in the
     interpreter of the core semantics, in any memory, to the value
     `val` gives, or stops with the same undefined behaviour; the
     scopes are unchanged. It holds for any data model whose types have
     a byte at least and whose promotions keep values (`Sane`), which
     both targets' have (`sane_lp64`, `sane_ilp32`).
     The memory is any in which the objects of character type in scope
     hold numbers (`Plain`), and no byte of a pointer or copy of an
     indeterminate byte, which a value would carry (`03-semantics.md`,
     "Values that carry a byte"). It is so for the second, third and fourth
     fragments too, whose evaluations and executions keep it (`run_plain`,
     `Exec.plain`). From pointers on there are such values.
     The second fragment is the assignments to an object of integer type
     that is named by an identifier, `=` and the compound assignments,
     whose right operand is of the first fragment, and `++` and `--` on
     such an object. `exec` gives the value of such an expression and
     the memory after its side effect (§6.5.16.1p2, §6.5.16.2p3,
     §6.5.2.4p2, §6.5.3.1p2): the value of `E1 = E2` is the object read
     back after the store (§6.5.16p3). The theorem `elab_assign` relates
     the core expression the elaborator gives to `exec` as `elab_int`
     does to `val`, the memory after it included.
     The fourth fragment contains the first two: integer expressions
     whose operands may be assignments, compound assignments, and
     increments and decrements of integer objects (`safecc.Front.Sem.Effect`).
     `run` evaluates operands from left to right, the order the core
     semantics fixes (`03-semantics.md`, decision 3), and records the
     objects each evaluation reads and modifies, and the modifications
     no sequence point has yet ordered (`Foot`). Where the standard
     leaves the behaviour undefined because a side effect is unsequenced
     relative to another access to the object (§6.5p2), `run` fails with
     `unseq`: two unsequenced operands (§6.5p3) that clash, an
     assignment whose right operand leaves a modification of the object
     pending (§6.5.16p3), a compound assignment whose right operand
     modifies the object. The sequence points of `&&`, `||`, `?:` and
     `,` settle the side effects of their first operand. The theorem
     `elab_eff` states that the core expression the elaborator gives has
     the value, memory and undefined behaviour `run` gives, wherever
     `run` does not fail with `unseq`; where it does, the behaviour is
     undefined and nothing is claimed. The order `run` fixes is no
     choice of meaning (`safecc.Front.Sem.Order`): `runO` evaluates as
     `run` does, except that an oracle chooses, at each operator whose
     operands are unsequenced (§6.5p3) and between the left operand's
     value computation and the right operand of a compound assignment,
     which comes first. (`run` reads the object after the right operand.) The theorem `run_order` states that where `run`
     gives a value, every oracle gives the same value, memory and
     accesses, and where one oracle gives a value, `run` gives it: an
     expression that is undefined left to right gives a value in no
     order. It assumes the objects of distinct identifiers are the same
     object or do not overlap (`Sep`), and rests on two frame lemmas:
     an evaluation leaves the objects it does not modify as they were,
     and commutes with a store to an object it neither reads nor
     modifies. The orders covered are the choices of which operand of
     an operator goes first; interleavings of the evaluations of two
     operands below that are not.
     The third fragment is the statements without declarations built
     from expressions of the fourth: expression and null statements
     (§6.8.3), `if` with and without `else` (§6.8.4.1), `while`, `do`
     and `for` without a declaration (§6.8.5.1–§6.8.5.3), `break` and
     `continue` (§6.8.6.2, §6.8.6.3) and
     compound statements (§6.8.2, §6.8p3). Their semantics is the
     relation `Exec` (`safecc.Front.Sem.Stmt`) between a memory, a
     statement and how its execution ends: normally, by `break` or by
     `continue`, with the memory then, with undefined behaviour, or with
     unsequenced accesses in one of its full expressions; a loop that
     runs forever is related to nothing. A controlling expression is
     evaluated with its side effects, and the memory after it is the
     memory the selected statement or the loop body starts from; the
     end of a full expression is a sequence point (§6.8p4), so `run`
     starts every full expression with nothing pending. The theorem
     `elab_stmt` states that the core statement the elaborator gives
     refines `Exec`: every result of `Exec` other than unsequenced
     accesses, the core statement gives for some fuel of the core
     interpreter; and wherever it does not run out of fuel, `Exec`
     relates the statement to a result that is the core's or
     unsequenced accesses, whose behaviour is undefined and which the
     core may complete in any way. `elab_stmt_diverges` states that
     the core statement runs out of every fuel where the statement
     runs forever. The
     proof rests on the core interpreter's results being stable under
     more fuel (`safecc.C.InterpMono`).
     The fifth fragment adds pointers and arrays to the first
     (`safecc.Front.Sem.Ptr`): expressions without side effects whose
     objects have integer types, pointer types that are not
     `volatile`-qualified and array types of a known length, built from
     them. `pty` classifies such an expression as an lvalue of an
     object type or a value (§6.3.2.1p1); `ev` gives the pointer to the
     object an lvalue designates, or the value, and `pval` converts an
     lvalue to the value its object holds, or an array to a pointer to
     its first element (§6.3.2.1p2, p3). `&E` and `*E` are §6.5.3.2p3,
     p4; `E1[E2]` is `*((E1)+(E2))` (§6.5.2.1p2), with either operand
     the pointer; `p + n` and `p - n` move by elements within the array
     object or one past it (§6.5.6p8), and `p - q` is the difference of
     the subscripts (§6.5.6p9); pointers into the same object compare
     by address (§6.5.8p5), and pointers are equal where they point to
     the same place (§6.5.9p6). The objects and pointers are those of
     the memory model of the core semantics. As GCC and Clang, the
     implementation takes the distance in bytes of `p - q` to be a
     value of `ptrdiff_t`. The theorem `elab_ptr`
     (`safecc.Front.Sem.ElabPtr`) states that, without the checks of
     the safe profile, an lvalue the elaborator gives evaluates in the
     core interpreter to the pointer `ev` gives, and a value to the
     value `pval` gives, in every memory whose objects are no larger
     than the largest value of `ptrdiff_t` (`Small`, a limit GCC and
     Clang have too). It is a refinement: where `pval` gives undefined
     behaviour nothing is claimed, because the core program computes
     `p - n` as `p + (-n)` in `ptrdiff_t`, which is defined for some
     `n` too large for `p - n` to be. It holds for a data model whose
     `ptrdiff_t` is signed and no wider than `long` (`PSane`), which
     both targets' are (`psane_lp64`, `psane_ilp32`).
     The fragment also has structures and unions: complete structure
     and union types are object types, `E.f` and `E->f` designate the
     member at its offset (§6.5.2.3p3, p4), `const` where `E` or the
     member's declaration is, and the value of a structure or union is
     its bytes (§6.2.6.1p4). The layout is the implementation's
     (§6.7.2.1p15–p17): the surface semantics takes the core
     semantics' `TypeEnv`, and `elab_ptr` assumes that the elaborator
     and the core program have that one, without flexible array
     members, anonymous members or `volatile` members, and with the
     elaborator's bit-fields (`PAgrees`: `bits`, `bitsOk`).
     A flexible array member (§6.7.2.1p18, `PEnv.flexOf?`) is an lvalue
     whose type is an array of unknown size (`flexTy`), which `sizeof` and
     `&` do not take. Its first element is found from the address of the
     structure, as in an array of characters (`flexAddr`), so that the
     object that is accessed bounds the elements, as p18 has it.
     A pointer to an array of unknown size, `int (*p)[]` (§6.7.6.2p4,
     `opTy`), may point to an array of any size, as the types are
     compatible (§6.7.6.2p6): so it takes such a pointer by assignment,
     as an argument and by `return` (`ptrAsg`), and `*p` is an lvalue of
     the array. A function is called through any type compatible with
     its own (`sigFits`, §6.5.2.2p9). That relation is not transitive,
     so `CallOk` speaks of the type of the definition and not of the type
     of one call. Outside of the fragment, though the compiler has them:
     comparisons and differences of pointers to types that are compatible
     and not the same, `?:` on them, and declarations of one function
     with such types. The conversion of a misaligned pointer to such a
     type is not found undefined (§6.3.2.3p7), as for a pointer to an
     incomplete structure: the type has no size and so no alignment
     here (`sizeAlign`). An access through it is checked.
     Bit-fields have a surface semantics of their own
     (`safecc.Front.Sem.BitField`): where a
     bit-field of any integer type lies (`BitF`:
     the psABI's layout, its bits from bit `bit` of the bytes from an
     offset, least significant first), its value from those bytes
     (`bfRead`: two's complement for a signed type, promoted as §6.3.1.1p2
     says, `bfKind`), the bits a stored value leaves (`bfBits`, modulo
     `2 ^ w`) and the bytes it changes (`bfByte`: the other bits keep
     their values). `safecc.Front.Sem.ElabBit` proves that the
     elaborator's core code computes these: the read of a bit-field
     that is not `volatile` (`REv.bitRead`), the bits it stores
     (`REv.bitsShifted`), the new value of each byte (`REv.bitByte`)
     and the value of the assignment (`REv.bitStored`). The bytes are put
     together in an `unsigned int`, or for a bit-field that needs more in
     an `unsigned long long int` (`Elab.bitWork`); the proofs are for a kind
     with what both have (`WorkK`).
     A structure type with bit-fields is of the fragments
     (`PEnv.defCore`): its member declarations are `LMem`s, ordinary
     members and bit-fields, and its layout is `lpack`, the psABI's (§6.7.2.1p11,
     implementation-defined): bit-fields that follow each other become
     one member of the core type, an array of `unsigned char` named
     `.bfN`, and each named one a `BitField` of `PEnv.bits`.
     `ldefine_elab` proves that the elaborator gives that layout, those
     bit-fields and that alignment, and `FileTags`/`PAgrees` carry
     `s.bitFields = σ.bits` and that no bit-field has the name of a
     member of the core type (`bitsOk`): the elaborator selects an
     ordinary member as before (`selectMember_agree`), and none called
     `.bfN`, which no member of the source is. A program may declare
     such structures, objects of them with static storage duration or
     with an initializer that is an expression, and use their ordinary
     members. At file scope a member declaration may define a
     structure or union type, with a tag or without one
     (`ldefine`/`lfields`, §6.2.1p4, §6.7.2.3p6): the inner type is
     defined first, its tag in scope at file scope from there on (a type
     without a tag gets a numbered core tag, `Elab.blockTag`, and
     `anonTag` names it until the type around it is complete). The
     names of the types whose member lists are still open are in scope
     (`PEnv.openTag`, §6.2.1p7) for types that are not complete yet
     (§6.7.2.1p8), so no member has such a type; `ldefine_elab` proves
     the elaborator agrees, by induction on the nesting (`FileTagsP`,
     whose list `P` has the kind and core tag of each pending type).
     Not yet of the fragments: structure types with
     bit-fields defined in a block (`lmember` of `ltagItem` takes no
     width; block-scope types have no `PEnv.bits`); unions with bit-fields;
     initializer lists for them (`laggOk`);
     and bit-fields in expressions other than those below.
     An automatic object of them without an initializer has zeros in the
     bytes of its bit-fields in the surface semantics too (`lundefB`,
     `bitZero_run`): so a bit-field that never got a value is not reported
     there either (`tests/Surface/apart/bitfields_unset.c`).
     Bit-fields in expressions (`elab_peff`, ElabBitBase.lean), first a
     read `E.f` or `E->f` where `E` is an identifier, a parenthesized
     one or a `.` member chain of one (`bfBase`), and a simple
     assignment `E.f = e` to a bit-field that is not `const`, of an
     integer `e` (more lvalues: see below). The surface semantics finds the bit-field with
     `bfOf` (`PEnv.bits`), reads its bytes (`bfRead`, §6.3.2.1p2) and
     stores them (`qbfStore`, `bfStoreBytes`, §6.5.16.1p2); both
     accesses touch the bytes of the storage unit, a memory location
     (§3.14), which the unsequenced check sees as the core's footprint
     does. `&` of a bit-field stays an error (§6.5.3.2p1): `qty` makes
     the member an rvalue. `elab_peff` now concludes `QResB`, `QRes` or
     `BfRes` (a bit-field lvalue whose `rval` is the read); the
     end-to-end theorems are unchanged.
     The elaborator's temporaries were the obstacle. `tempVar` adds an
     object to the innermost block (`St.blocks`), which the core
     program allocates with the others (`allocObjects`): a separate
     allocation that the surface semantics does not have, written by
     the core code only. Every refinement relation here (`QR`, `REv`,
     `CallOk`, `RunP`, the end-to-end `elabUnit_runStatic`) compares
     memories for equality, and a block's objects are those of its
     declarations (`agreeL_blockD`, `PKeeps.blocks`). Two designs were
     weighed: (a) a memory relation up to hidden objects, used
     everywhere the proofs compare memories; (b) a surface semantics
     that allocates them too (an oracle per block, as `frame` is per
     function) with an invariant that no pointer to them escapes.
     Design (a) changes about 220 uses of `QR`/`REv`, and every lemma
     about loads and stores would have to carry the relation. Design
     (b) per occurrence would make every statement rule mirror the
     elaborator's numbering of temporaries. The one taken is (b) in its
     smallest form: the value temporary of a bit-field store is now one
     object of the elaborator, `.scratch` (`Elab.scratchVar`, an
     `unsigned long long`). It was static at first, the first object of every program; since 2026-12-27
     it is an automatic object that `Ast.keepUnit` declares in each function that may need it
     (16-implementation-objects.md). Its value is live
     only between the store of the new value and the stores of the
     bytes, where no source expression is evaluated, so one object
     serves every store of a function. The surface semantics knows it as an object of
     `σ.ids` (`scratchPtr`), so `PAgrees.obj` relates it as any other
     object with no new invariant, and `qbfStore` writes the
     same value to it, so the memories stay equal. The program cannot
     name it (its name is no identifier), and a store through the
     lvalue to its allocation is undefined in the surface semantics
     (`invalidDeref`, a different provenance), which is what the
     proof of the byte stores needs. Since `Small` does not carry
     `Mem.WF`, the surface semantics reads back the object and each
     byte after it writes them, as the core's assignment does.
     Its declaration is one of the rewritten unit (`Ast.unitDecls`), which both the elaborator and the semantics
     read, so nothing at file scope mentions it, and the
     end-to-end theorems cover bit-field stores
     (`struct S { int a : 3; } g; int main(void) { g.a = 1; return
     g.a; }`). It costs every program 8 bytes of `.bss`. `elabUnit_run`
     now takes the units whose only object is that one, at the pointer
     the start-up gives it (`ctx.globals`): with `ptrs` arbitrary the
     surface would store the bits through an object the core program
     does not have.
     Compound assignment `E.f op= y` and prefix `++`/`--` on such a
     bit-field are of the fragment too (`qbfUpd`, §6.5.16.2p3,
     §6.5.3.1p2): the value of the bit-field, promoted, and `y`,
     converted by the usual arithmetic conversions (each promoted for a
     shift), unsequenced, then stored as by simple assignment
     (`qbfStore`). The elaborator evaluates `y` first and keeps it in the
     scratch object (`qbfUpdR`, §6.5.16.2p3), then lowers them as the
     simple assignment, with the read of the bit-field in the new value
     (`assignOpEV_bit`, `QR.bfUpd`), through the same scratch object.
     Postfix `++` and `--` keep the value read in the scratch object and
     compute the new value from it for each byte (`qbfPost`).
     *The structure is determined once* (§6.5.16p3, §6.5.16.2p3). The bytes
     of a bit-field are read and stored one after the other, and a store
     may change what its lvalue reads: in `v[v[0].f].f = 257` the first
     byte stored changes the index. Until 2026-12-23 the elaborator
     evaluated an lvalue without effects again for each byte, on the ground
     that §6.5p7 kept the bit-field apart from the objects that the lvalue
     reads. That is wrong for an index that is a bit-field and for a member
     of a union, and the second byte went to another element. No theorem
     showed it: the fragment had these lvalues only where the program names
     the structure, or a pointer to it, and the semantics called a clash
     with the pointer undefined. Now the elaborator evaluates the lvalue
     once, after the right operand, and keeps its address in a second
     object of its own, `.place` (`Elab.bitPlace`), unless it is at a fixed
     address (`fixedLv`). `Ast.valueDecls` declares it, a `void *`,
     in a function that has an assignment to a member of a structure that is
     not an object the program names, or a compound
     assignment for which it is needed (`09-floats.md`). The surface
     semantics does the same (`qbfPlaced`): it evaluates the lvalue once,
     and an access of it that the store changes is no error. The proof
     needs of the object only that it keeps the address while the bytes
     are stored (`placed_quiet`, `QR.place`).
     The safe profile does the same (`07-safe-profile.md`, stage 33). Since then
     `.place` also keeps the address of an lvalue with side effects, as in
     `v[i++].f = 1` (`formWay`), which was kept in a
     temporary object before.
     So the fragment has assignments to, and reads of, every bit-field that
     is not `volatile`: `dev->ctrl.mode = 2`, `tab[i].flags.f |= 1`,
     `p->q->f++`, and where the lvalue has side effects `a[i++].f = 1`,
     `sel(i)->f += 2` (`bfLhs`). There the address has to be kept while the
     right operand is evaluated, or the right operand's value while the
     lvalue is, and a call in between may use the same objects. The order
     is chosen by the form of the operands (`bfWay`, unspecified in
     §6.5.16p3): the right operand first where the lvalue has steps only
     (`stepS`: `i++`, `x = e` and the like on identifiers of no floating
     type, which use neither object), else the lvalue first. There `.place`
     keeps the address if the right operand leaves it as it is (`calmE`),
     and otherwise an automatic object of the function, one for each level
     of such assignments, does (`Ast.keepUnit`, `Elab.placeNm`,
     `Sem.keepD`; `09-floats.md`).
     The right operand may have a floating type (`s.f = 3.7`, `s.f *= 1.5`):
     the value is converted to the declared type (`bfRhs`), and for `op=` it is
     kept as for an object of a floating type (`stashPtr`), and the new value is
     computed in the common real type from the bit-field, taken as a value of
     its declared type (`qbfNewF`, `qbfUpdF`; proofs in ElabBitFlt.lean).
     *Here more is defined than the standard may define.* The floating value
     is converted to the declared type and the number then reduced to the
     width, as an integer is. By §6.7.2.1p10 the bit-field has a type of its
     width; if the value is converted to that, one whose integral part does
     not fit is undefined (§6.3.1.4p1), as `f = 2.75` for an `unsigned f : 1`.
     We give 0 for it, and gcc 1 where it folds the constant; a program that
     relies on either is not portable, and neither the surface semantics nor
     the safe profile reports it. A value that the declared type does not have
     is undefined here too, and reported.
     Not yet: `volatile` bit-fields, and the other temporaries (those of
     `volatileOpEV` and `volatileUpdate` for `volatile` objects
     but the integers `volatileOnce` and `volatilePlace` take,
     `fpAssignOp`, calls with more than eight arguments, compound
     literals). Those whose live range has no evaluation of
     source code in it can share the scratch object in the same way.
     The sixth fragment (`safecc.Front.Sem.PAssign`) is the simple
     assignment `E1 = E2` whose operands are expressions of the fifth
     and whose left operand designates an object of integer or pointer
     type that is not `const`, or of a structure or union type without
     a `const` member at any depth (`constFree`): a named object, an
     element, a member or the object a pointer points to (§6.5.16p2,
     §6.3.2.1p1). The right operand's value is converted to the left
     operand's type (§6.5.16.1p2), a pointer being assigned a pointer of
     the same type and a structure or union one of its type, whose bytes
     are copied (§6.5.16.1p1), and stored as the bytes of its representation; the value of the
     expression is what the object holds after the assignment
     (§6.5.16p3). A compound assignment to such an integer object is
     `E1 = E1 op (E2)` with `E1` evaluated once (§6.5.16.2p3), and
     `++`, `--` are `+= 1`, `-= 1` with the new or the old value
     (§6.5.3.1p2, §6.5.2.4p2): the `update` of the second fragment, on
     the object the lvalue designates. On a pointer object, `+=`, `-=`,
     `++` and `--` move the pointer by elements (§6.5.16.2p3,
     §6.5.6p8; `pupdate`); as for `p - n`, the core program negates
     the integer in `ptrdiff_t`, so this too is a refinement. The
     theorem `elab_pasg`
     (`safecc.Front.Sem.ElabPAssign`) states that the core expression
     the elaborator gives yields that value and that memory, under the
     hypotheses of `elab_ptr`.
     The seventh fragment (`safecc.Front.Sem.PEff`) joins the fifth and
     the sixth: the operands of its operators and assignments may be
     assignments, compound assignments, increments and decrements, so
     `*p++ = a[i]--` is one of its expressions. `qrun` evaluates the
     operands one after the other, as the fourth fragment does (from
     left to right, but for `n + p` and `n[p]`, which start from the
     pointer as the elaborator does), and records the bytes an
     evaluation reads, modifies and leaves pending (`BFoot`): an object
     is no longer an identifier but the bytes an lvalue designates, and
     two lvalues may designate overlapping bytes (`p[0]` and `a[1]`, two
     members of a union). The unsequenced accesses of §6.5p2 are those
     whose bytes overlap. The theorem `elab_peff`
     (`safecc.Front.Sem.ElabPEff`) states that the core expression the
     elaborator gives yields the value and the memory `qrun` gives,
     under the hypotheses of `elab_ptr`. It is a refinement: the checks
     of the accesses only add evaluations the surface semantics
     rejects. Each operand is evaluated in the memory the operands
     before it have left, and the memories stay small because a store
     keeps the sizes of the allocations.
     Where the implementation keeps a value or an address in an object of
     its own while something else is evaluated (`.scratch`, `.place`), the
     semantics stores it there too, but never computes with what it reads
     back: it has the value from the evaluation, and checks that the
     object still holds it (`qstashed`, `placed`, `keptF`). If it does
     not, the evaluation fails with an error of its own,
     `Err.clobbered`, which is no undefined behaviour of the program
     but a mistake of the semantics or of the implementation;
     `--run-surface` reports it with status 125, and
     `difftest-random.sh` and `difftest-surface.sh` fail on it whatever
     the program was expected to do.
     The fragment has casts (§6.5.4) to a type name of the fragment
     (`ltyName`: specifiers that `lbase` reads and pointer declarators
     whose qualifiers are `const`, §6.7.7), whose qualifiers do not
     matter (§6.5.4p5): an integer to an integer type, converted as
     §6.3.1.3 says with the implementation's result where p3 leaves it
     to it (`convert`, as the core has it); a pointer to an object type
     of the fragment to another, the same pointer, undefined where it is
     not correctly aligned for the type it points to (`pconv`,
     §6.3.2.3p7, the check the core's conversion makes); and the integer
     constant `0` to such a pointer type, the null pointer (§6.3.2.3p3).
     Casts to `void`, and between integers and pointers otherwise
     (§6.3.2.3p5, p6), are outside the fragment; so are casts in the
     fifth fragment (`pty`), which the seventh contains. The elaborator
     reads the type name as `ltyName` does (`elabTypeName_ltyName`,
     `safecc.Front.Sem.ElabTyName`), and the cast case of `elab_peff`
     proves it.
     The eighth fragment (`safecc.Front.Sem.PStmt`) has the statements
     of the third over the expressions of the seventh: `Exec` takes the
     evaluation of an expression statement and of a controlling
     expression as parameters, and here they are `peff` and `pcval`. A
     controlling expression may be a pointer, which compares unequal to
     0 unless it is a null pointer (§6.8.4.1p2, §6.3.2.3p3). The
     theorem `elab_pstmt` (`safecc.Front.Sem.ElabPStmt`) states that
     every execution of such a statement that completes from a small
     memory, normally or by `break` or `continue`, the core statement
     the elaborator gives completes in the same way with the same
     memory. It is the forward half of `elab_stmt`, since `elab_peff`
     is a refinement for the results the surface semantics gives: of
     executions with undefined behaviour and of executions that run
     forever it says nothing yet.
     An expression evaluated for its side effects (`peff`) may be a cast
     to `void` or a call of a function that returns `void`, in
     parentheses or not, a comma operator with two such operands, and a
     conditional operator whose second and third operands have the type
     `void` (`voidE`), as `assert` is written. Where a value is used, the
     right operand of a comma and the operands of `?:` still need one.
     In an expression evaluated for its side effects the value of either
     operand of the comma, and of the second and third of `?:`, is
     discarded, so a function called there may end without one
     (§6.9.1p12). But where `?:` converts one of these two operands to the
     type of the result (`condConv`), as it does for a function that
     returns `char`, the conversion uses the value, in the semantics and in
     the core. And in a comma whose value is used, as `x = (c ? f() : g(),
     1)`, only a call that is the left operand itself has its value
     discarded; a `?:` there still needs one. That defines too little.
     The ninth fragment (`safecc.Front.Sem.LStmt`) adds `switch`, its
     `case` and `default` labels, and ordinary labels. Its semantics
     (`LExec`) relates a statement and where its execution starts, at
     its beginning or at a label inside it, to how the execution ends:
     a `switch` converts its value to the promoted type and starts its
     body at the matching `case` label, or else at `default`, or skips
     it (§6.8.4.2p4, p5); a block starts at the item with the label; a
     loop starts its body at the label and goes on as after its body.
     The `case` labels of a nested `switch` are its own (§6.8.4.2p3).
     The theorem `elab_lstmt` (`safecc.Front.Sem.ElabLStmt`) states what
     `elab_pstmt` states for these statements. On the way it proves
     that the core statement has the labels the statement has, so the
     core interpreter's search for a label (`Stmt.hasLabel`) takes the
     same path, and that its `case` constants are in the range of the
     promoted type, as `switchTarget` checks.
     The fragment has `goto` and `return` too. How an execution ends
     (`LRes`) may be a jump out of the statement; that of a `return`
     with an expression carries its value, converted as if by
     assignment to the return type of the function (`PEnv.ret`,
     §6.8.6.4p3): an integer to an integer type, or a pointer,
     structure or union of the return type.
     A `goto` ends the statements around it up to the smallest one that
     contains its label, which runs again from the label (`LRun`,
     §6.8.6.1p2). The core interpreter runs again the smallest `seq`,
     `ite` or labeled statement that contains the label
     (`Stmt.catches`); the proof shows it is the same statement, since
     a `goto` that leaves a statement has its label outside it
     (`LRun.esc`): loops, blocks and `switch` statements never catch a
     `goto` in either semantics.
     The fragment has declarations in blocks too: of objects of
     integer or pointer type, of a structure or union type that a tag
     in scope declares (`lbase`, `suSpecs`, §6.7.2.3p7), or arrays of
     them, whose sizes are integer
     constants (`ldirect`, §6.7.6.2p1, p3), with `const` qualifiers,
     without an initializer or, for an integer, a pointer, a structure
     or a union, with an expression, which may be enclosed in braces
     if it initializes a scalar (`ldecl`, `unbrace`, §6.7.9p11, p13),
     or, for an array of integers or pointers or a structure whose
     members are integers or pointers, with a list of at most as many
     expressions as it has elements or members, without designators,
     each of which may be in braces (`listExprs`, §6.7.9p2, p17). A block allocates its
     objects as it is entered, from its beginning or by a jump to a
     label in it, and ends their lifetimes as it ends (`lalloc`,
     `lkill`, §6.2.4p6); an object without an initializer is
     indeterminate each time its declaration is reached (`lundef`), one
     with an initializer gets the value of the expression, converted as
     for simple assignment (`linit`, §6.7.9p11); a list stores zero in
     the elements or members it leaves out (§6.7.9p10, p21) and then
     its expressions in the first elements or members, in order
     (`linitI`, `lmzeros`, `lminits`, §6.7.9p17, p19). The members of a
     structure have distinct names and lie one after the other without
     overlap (`StructLayout`, §6.7.2.1p15), as the layout of the core
     semantics has them; the proof assumes this of the structure types,
     as it assumes their sizes. The standard leaves the evaluations of the expressions of a
     list indeterminately sequenced (§6.7.9p23); the semantics takes the
     order the elaborator gives (`autoStores`), which is one of those
     the standard allows; the identifier denotes
     the object from its declarator on, in its initializer too, and in
     the block items after its declaration (§6.2.1p4, p7). A `for`
     statement whose first clause declares such an object runs as the
     block it is equivalent to, the declaration and then the loop
     (`forBlock`, §6.8.5.3p1). The type specifiers name an
     integer type in any order (§6.7.2p2). The proof
     (`safecc.Front.Sem.ElabDecl`) shows that the elaborator gives each
     object a core name no object in scope and no object of the program
     has, so the core environment of the block agrees with the
     identifiers in scope, and that the core interpreter allocates the
     objects of a block as the semantics does.
     The expressions of the fragment may call functions. An identifier
     may denote a function with a prototype (`PDen.fn`), and the
     environment gives the meaning of a call of each (`PEnv.call`): from
     the values of the arguments and the memory, the value of the call
     and the memory after it. A call of such a function that returns an
     integer or a pointer, with as many arguments as parameters, each an
     integer for an integer parameter or a pointer of the parameter's
     type (`qtyArgs`, §6.5.2.2p2, p7), evaluates its arguments, which
     are unsequenced (`qargsCons`, §6.5p2, §6.5.2.2p10), converts each
     as by assignment to the type of its parameter (`argConv`), and
     then, after the sequence point before the call, calls the function
     (`qcall`, §6.5.2.2p10). The accesses of the body are not among
     those the checks of §6.5p2 compare, since the body is
     indeterminately sequenced with the other evaluations of the caller.
     The proof (`safecc.Front.Sem.ElabCall`, and the call case of
     `elab_peff`) assumes of each function in scope that the elaborator
     binds it to a core function whose arguments the psABI passes in
     registers (at most eight, not variadic), and that the core call of
     that function computes its meaning (`CallOk`, a field of
     `PAgrees`). A call needs as much fuel as its run takes, so the
     relations of the fragment (`QR`, `QL`, `RunP`) ask for enough fuel
     for each run, not one bound for all memories.
     A function definition of the fragment (`LFun`, read from the
     syntax by `lfunDecl`, with the checks of `lfunOk`) has a prototype
     of at most eight parameters of integer or pointer type and returns
     such a type. A call of it (`LCall`) takes the room of its frame,
     which fails when the frames of the calls in progress would not fit
     (§5.2.4.1), allocates the parameters and stores the arguments in
     them (§6.9.1p10, §6.5.2.2p4), runs the body to a `return`, whose
     value converted to the return type is the value of the call
     (§6.8.6.4p3), and ends the lifetimes of the parameters. What the
     calls in expressions mean (`PEnv.call`) is defined by the depth of
     calls (`Justified`): at depth 0 no call returns, and at depth
     `d + 1` a call returns only what the body of its function returns
     with the calls in it meaning what a meaning at depth `d` says; any
     meaning may make a call fail. An execution that completes makes
     calls to a finite depth, so the results of a program are those at
     some depth, and a function that calls itself without end returns
     at none. The proof (`safecc.Front.Sem.ElabFun`,
     `safecc.Front.Sem.ElabFunDef`) shows that the core calls compute
     every such meaning, by induction on the depth: the elaborator gives
     a core function whose body agrees with the body (`elabFun_ok`, from
     `elab_lstmt`), and such a core function computes the call
     (`lcall_core`). The memory invariant says that the functions are
     where the core program has them (`FunsAt`), which the theorems
     assume of the memory an execution starts from.
     A translation unit of such function definitions (`lunit`), each in
     the scope of those before it and of itself, and of declarations of
     functions with prototypes that are not definitions (forward calls
     and mutual recursion: each declared function is defined in the
     unit, with the same type, §6.2.2p5, §6.2.7p2;
     `safecc.Front.Sem.ElabProto`), with `int main(void)` or `int
     main(int argc, char **argv)` (called with `argc` 0 and `argv`
     pointing to an array of one null pointer the environment provides,
     §5.1.2.2.1p2), means what its core program computes (`elabUnit_run`,
     `safecc.Front.Sem.ElabRun`): what `main` returns at some depth of
     calls (`LProg.Returns`), the core program returns from `main` and
     exits with (§5.1.2.2.3), when its start-up succeeds; the start-up
     gives the memory the invariant asks for (`startProgram_funs`).
   - *What is trusted.* For the rest the elaborator defines the meaning
     of the surface syntax, clause by clause. It is reviewed against
     the standard and tested: unit tests
     (`safecc_tests/Elab.lean`, `safecc_tests/Link.lean`), and the
     programs of `tests/Run` and, with several translation units,
     `tests/Link`, on which the interpreter of the semantics, gcc and
     clang natively, and the executables under QEMU on RV64 and RV32
     have to agree;
     `tests/Run/ub` (undefined behaviour the interpreter has to report),
     `tests/Run/reject` (constraint violations that safecc, gcc and
     clang all have to reject), and `tests/Exec` (programs too long for
     the interpreter: gcc and clang natively and the executables under
     QEMU have to agree). `tests/Link/reject` has programs of several
     units that safecc, gcc and clang reject, and `tests/Link/undefined`
     programs whose units do not agree on a type, which safecc rejects.
   - *Messages* name the line of the block item or external declaration
     and the function. Syntax trees carry the line there and nowhere
     else: there is no column, and an error in a statement of several
     lines is reported at its first line.
   - *Open.* Diagnostics are missing in places: for example the use of
     an array that is declared with `register` (§6.3.2.1p3, undefined
     behaviour) is accepted, and enumerated types of two translation
     units are not compared (they are `int`).
6. **The compiler as one function** (`safecc.Compiler.compile`). Done.
   - `compile` runs passes 1 to 10 on a core program and gives the ELF
     executable, laid out as the differential tests did before. Its
     theorem `compile_correct` is `toRv_elf_exit_correct` with every
     side condition about the layout discharged by `compile`'s own
     checks: for a program that does not fail on the platform `compile`
     reports, the process a loader makes from the file calls `exit`
     exactly when the program terminates, with its exit status.
   - The driver: `safecc FILE... -o OUT` (elaborate the files, each a
     translation unit, `compile`, write the file) and
     `safecc --run FILE...` (elaborate, run the interpreter; the
     exit status is `main`'s, and undefined behaviour is reported with
     its clause).
   - *Speed.* The kind analysis for struct values (pass 8) visits the
     nodes from a worklist; its result is checked, so its order is free.
     The linker's offsets of nodes are computed once in the compiled
     compiler, by an equation proved for the definition the proofs use
     (`Emit.code_eq_codeFast`, `@[csimp]`). A function of 18000
     instructions compiles in half a second (2026-12-12; a minute
     before). The register allocator's liveness (pass 5) is solved from
     a worklist too, and the staging of calls (pass 6) computes what
     depends on the function alone once (`CallConv.trBody_eq_trBodyFast`,
     `@[csimp]`): a generated program of 1300 lines with functions of
     many hundred temporaries compiles in three seconds (2026-12-13;
     minutes before), to the same code.
     A string literal with many octal or hexadecimal escape sequences did not
     end until 2026-12-27: the digits after the first one can belong to the
     sequence or be characters, and the derivatives of the regular expression
     kept each possibility. The compiled lexer reads literals with an
     expression without that choice (`classify_eq_fast`,
     `tokenLength_eq_fast`; `scripts/token-time.py`).
     Since 2026-12-24 the time grows about linearly with the size of the
     program: one of 50000 lines compiles in 15 to 40 seconds, and
     `tests/Heldout/lisp.c`, which has arrays of 200 KB, in a tenth of a
     second (a minute before). What was quadratic, or worse, has a second
     definition for the compiled compiler, proved equal to the one the
     proofs use (`@[csimp]`): the bytes of the executable's data
     (`Emit.elfImageFast`), start-up (`safecc.C.startupFast`, and
     `startupStack` for the addresses of the compiled program), the names of
     objects in nested blocks (`Elab.localNameFast`), the leaves and items
     of initialisers (`Elab.initObjectR`, `staticItemsFast`), named labels
     (`CfgGen.trStmtFast`), the sizes of structures, frames and the
     addresses of functions and objects, which now come from tables
     (`safecc/Fast.lean`), and analyses that ran twice, to check a result
     and to use it. `scripts/compile-time.sh` prints a table of times.
     Open: the elaborator keeps the names of a scope in a list, so the
     time is quadratic in their number: twenty thousand objects at file
     scope take a minute.
   - *Open: speed.* The interpreter's memory keeps every allocation in a
     list, so a run is quadratic in the number of calls (20000 calls
     take most of a minute). A struct value that is live across calls is
     copied byte by byte around each of them.

7. **64-bit integers on RV32** (`safecc.Front.Wide`). Done, tested, not
   proved.
   - *Why here.* The compiler keeps an integer in one register and
     refuses a program that computes with a wider one
     (`Select.supported`). Pairs of registers in the proved passes would
     change the relation between values of pass 4 and every proof after
     it. Instead `Wide.lower` rewrites the core program into one without
     such integers before the compiler sees it; `compile` and its
     theorem are unchanged.
   - *The type.* `long long` and `unsigned long long` become
     `struct __safecc_ll { unsigned lo, hi; }`, aligned to 8 bytes as
     the psABI aligns `long long` on ILP32 (`CompositeDef.align`). The
     structure has the representation of the integer (little-endian,
     §6.2.6.1), so objects, initializers, unions and accesses through
     other types are unchanged.
   - *The operations* are calls of functions on that structure: the
     arithmetic and bitwise operators, shifts, comparisons, and the
     conversions from and to the other scalar types. They are written in
     C with `unsigned` arithmetic only (multiplication from 16-bit
     halves; division one bit of the quotient at a time, on words that
     stay in registers, or one division of the machine when both operands
     fit a word) and elaborated like
     any source. Only those a program uses are added to it. They are in
     the safe profile: they pass the address of an assigned object
     only, which is why the functions for division assign the object
     the remainder goes to before they pass its address.
   - *Compound assignment* is written out in the order of the core
     semantics (address, right operand, old value, store); a right
     operand that is not made of names, constants and arithmetic is kept
     in a temporary. Where
     evaluating the left operand changes nothing (`Wide.simpleLv`: names,
     members, elements, objects pointers point to, with integer
     arithmetic in the indices) it is evaluated twice, with the values
     that it loads in temporaries if the right operand may change them
     (`Wide.holdLv`; not for a pointer); otherwise a temporary holds its
     address. The
     first form keeps such programs in the safe profile
     (`07-safe-profile.md`), which has no objects of pointer type other
     than parameters. A *`switch`* becomes
     one on the number of the `case` label whose constant the value
     equals. A wide count of a shift and a wide integer added to a
     pointer are narrowed.
   - *Undefined behaviour.* Where the core program has undefined
     behaviour (signed overflow, division by zero, a shift by too much)
     the lowered program has some behaviour. The interpreter runs the
     core program (`safecc --run`), so it reports as before;
     `safecc --run-lowered` runs the program the compiler takes.
   - *With run-time checks* (`Wide.lower` with `checked`,
     `Wide.checks`; `safecc --checked`). The operators that are
     undefined on some operands become calls of functions that test the
     operands first and divide by zero where the test fails: signed
     addition, subtraction, multiplication and negation (§6.5p5),
     division and remainder (§6.5.5p5, §6.5.5p6), and the shifts
     (§6.5.7p3, §6.5.7p4), also a shift of an integer in a register by
     a wide count. So the lowered program has undefined arithmetic where
     the core program has, and the compiler with run-time checks ends
     it with the trap status. Tested: `tests/Run/trap`,
     `safecc_tests/Checked.lean` (the lowered program in the checked
     semantics against the interpreter on the core program, on operands
     at the ends of the ranges), every program of `tests/Run` with
     checks, and the functions compiled by gcc against its overflow
     built-ins on 3 000 000 pairs of operands (2026-12-13).
   - *What is trusted.* The lowering and its functions are part of the
     unproved front end: `compile_correct` is about the lowered program.
     Tested: `safecc_tests/Wide.lean` (the lowered program in the
     interpreter against the core program), `tests/Run` (the RV32
     executables against the interpreter, gcc and clang; `wide_ops.c`
     has every operator on pairs of values around the word boundaries),
     and all operators on 100 × 100 values against gcc once
     (2026-12-12).
   - *To prove.* A simulation from the core program to the lowered one,
     for programs without undefined behaviour: the functions against
     `DataModel.arith`, and the translation of expressions.
   - *Volatile objects of 64 bits* are accessed as two words, the low
     one first (§6.7.3p7, implementation-defined). The semantics says the
     same (`Interp.accessEvents`), and it is proved (`Wide.vld_call`, `Wide.vst_call`).
   - *Open: speed.* Every operation and every constant is a call that
     passes structures.

8. **Floating point** (`safecc.C.Ieee`, `safecc.Front.Elab.Fp`,
   `Conv.lean` "Floating types"). Done for `float`, `double` and
   `long double`; the functions for the arithmetic are proved, the
   elaboration into calls of them is tested.
   - *Why here.* The core language, its semantics and the compiler have
     no floating types, and the targets are used without the F and D
     extensions (02-decisions, section 2). The elaborator keeps a value
     of type `float` or `double` as the integer of its IEC 60559 encoding
     (binary32 in an `unsigned int`, binary64 in an
     `unsigned long long`; §F.2), and writes every floating operation
     as a call of a function on such integers. Objects, initializers,
     unions and accesses through character types are as for the
     integer, which has the representation of the value. `compile` and
     its theorem are unchanged; on RV32 the 64-bit integers go through
     stage 7.
   - *`long double`* is IEC 60559 binary128, 16 bytes aligned to 16
     (RISC-V ELF psABI; an extended format in the sense of §F.2p1,
     and `__STDC_IEC_559__` is not defined). No integer type of the
     core language holds its encoding, so a value is a structure of two
     `unsigned long long`, the low and the high half, with the least
     alignment 16 (`Fp.ldDef`; the core program has that structure
     wherever the source has the type). The core language passes,
     returns and assigns structures, so objects, arguments, results
     and the conditional operator need nothing new. The operations
     are calls as for the other types; the functions reach the halves
     through a pointer to `unsigned long long`. A constant is the call
     that makes a value from its halves, which the elaborator
     evaluates like every call on constants: static initializers get
     the two halves as integers.
   - *The model* (`safecc.C.Ieee`) defines the operations on encodings
     with exact integer arithmetic: a finite number is `±m · 2^e`, and
     one function rounds such a number, with a sticky bit, to a format
     (to nearest, ties to even; subnormal numbers; overflow to an
     infinity). On it: `+ - * /`, the comparisons (a NaN is unordered),
     conversions between the formats and from and to integers, and the
     value of a decimal or hexadecimal constant, correctly rounded
     whatever its length (§6.4.4.2p3 allows less). A NaN that an
     operation produces is the canonical quiet NaN of RISC-V. No
     `Float` of Lean is used.
   - *The functions* (`Fp.helpers`) are C on unsigned integers,
     elaborated like any source; their core terms are added to the
     programs that use them, only those a program needs. They implement the model:
     unpack, operate on 64-bit significands (the product of two
     binary64 significands from 32-bit halves; division with 11 binary
     digits of the quotient a step, each by a division of 64-bit
     integers), round. The sum, the difference and the product of two
     `double`s that are normal numbers, with such a result, take a shorter
     way: the digits are put in place and rounded by looking at the last
     four (`add64`, `mul64`; `safecc.Front.Fp.Fast`, `round_pack`), which
     takes a third of the instructions. Those for `long double` do the same on
     significands of two words: addition with a carry, the 226-bit
     product of two 113-bit significands from four products of words,
     division one bit at a time.
   - *Constants.* A call whose arguments are constants is evaluated by
     the model in the elaborator. So arithmetic constant expressions
     (§6.6p8) work in static initializers, casts of floating constants
     to integer types are integer constant expressions (§6.6p6), and
     constant operands cost nothing at run time.
   - *Conversions and operators.* The usual arithmetic conversions
     with a floating operand (§6.3.1.8), conversion as if by assignment
     and by a cast (§6.3.1.4, §6.3.1.5), `!`, `&&`, `||`, `?:` and the
     controlling expressions (comparison with 0, so `-0.0` and NaN are
     as §6.3.1.2 and §6.5.3.3p5 say), unary `-` (the sign bit), `++`
     and `--`, compound assignment (also of an integer object with a
     floating operand, and of bit-fields), default argument promotion
     of `float` to `double` (§6.5.2.2p6). `FLT_EVAL_METHOD` is 0: every
     operation is evaluated in the format of its type. The constraints
     that ask for integer operands are checked as before
     (`tests/Run/reject/float_*.c`).
   - *What is trusted.* The model is the definition of the arithmetic;
     the functions and their use are part of the unproved front end.
     Tested (2026-12-12):
     - the model against the arithmetic of a machine (x86-64 with SSE2,
       through gcc and glibc's `strtod`) on 918,332 vectors: every
       operation on pairs of special values, values around the rounding
       boundaries and random values, and constants of up to 40 digits;
     - the functions, compiled natively with
       `-fsanitize=undefined`, on 838,332 of the same vectors;
     - `safecc_tests/Ieee.lean` (the model on known values) and
       `safecc_tests/Elab.lean`; `tests/Run/float_basic.c` in the
       interpreter, gcc, clang and the executables;
       `tests/Exec/float_ops.c` and `float_table.c` in gcc, clang and
       the executables on RV64 and RV32.

     For `long double` (2026-12-13) the machine's arithmetic is not
     binary128, so the oracle is gcc's `__float128` with libquadmath:
     - the model on 292,599 vectors of the same kinds (20,000 of them
       decimal constants of up to 40 digits, against `strtoflt128`),
       and the functions, compiled natively with
       `-fsanitize=undefined`, on 272,599 of them;
     - a program of some 6,000 operations, conversions and constants,
       compiled by safecc for RV64 and RV32 and by gcc with
       `__float128` for the type: the same hash of all results;
     - `tests/Exec/ldbl_table.c`: 237 pairs of operands with all
       operators and comparisons, and the conversions and constants,
       against results stored in the file, in the executables on RV64
       and RV32 (gcc and clang natively have another format there and
       compare nothing); `tests/Run/long_double.c`, with values that
       are exact in every format, in the interpreter, gcc, clang and
       the executables; `safecc_tests/Ieee.lean` and
       `safecc_tests/Elab.lean`.
   - *Not reported.* A conversion of a floating value to an integer
     type that cannot represent its integral part is undefined
     (§6.3.1.4p1); the functions give some value, and the interpreter
     does not report it (in a constant expression it is an error). A
     program compiled with run-time checks (`--checked`, `--safe`) ends
     there with status 134: the functions check the encoding against the limits of
     the type (`Elab.arithConvC`)
     ([07-safe-profile.md](07-safe-profile.md), stage 31).
     There are no floating-point exceptions and no rounding modes
     (`<fenv.h>` is not a freestanding header, and `__STDC_IEC_559__`
     is not defined).
   - *Not supported.* Complex types (`__STDC_NO_COMPLEX__`).
   - *Proved.* The functions compute the model's operations in the
     interpreter of the core language, for all arguments: those for
     `float` and `double` (`safecc.Front.Fp.Correct`, `fp_correct`) and
     those for `long double` (`safecc.Front.Fp.Correct128`,
     `fp_correct128`), and so in the programs of `elabProgram`
     (`fp_program`, `fp_program128`). Replacing the floating types by
     those of their encodings keeps what a program does
     (`safecc.Front.Fp.Map`, `runMain_core`), so the end-to-end theorem
     holds for the program that is compiled (`safecc.EndToEndProgram`).
     The surface semantics has the three types, with the model as
     their meaning: the theorems `elabProgram_compile_exit_fp` and
     `driver_compile_exit_fp` are for programs that compute with them
     ([09-floats.md](09-floats.md)). A program gets the functions as terms of the core
     language (`safecc.Front.Fp.Helpers`), which
     `scripts/fp-helpers.lean` writes from the C text and
     `safecc_tests/FpHelpers.lean` compares with its elaboration.
   - *To prove.* What the table at the end of
     [09-floats.md](09-floats.md) has as open.
   - *Open: speed.* Every operation is a call. In the interpreter a
     floating operation makes some 65 allocations, and its memory is
     quadratic in their number (stage 6): 400 operations take a minute
     and a half. So the programs of `tests/Run` with floating point are
     small, and the tables are in `tests/Exec`. The evaluator of the
     surface semantics does not have this problem any more
     ([09-floats.md](09-floats.md), "The storage, computed").

## Order of work

1. Phases 1 to 3. Done: `safecc.Front.Regex`, `safecc.Front.Lex`
   (`lex_sound`), the driver's `safecc --lex FILE`, unit tests in
   `safecc_tests/Lex.lean`, and the comparison with clang in
   `scripts/difftest-run.sh`.
2. Phase 4. Done: `safecc.Front.Preprocess`, `safecc -E FILE`, unit
   tests and the comparison with clang. Its proofs are open (above).
3. Phases 5 to 7 and the parser. Done: `safecc.Front.Token`,
   `safecc.Front.Grammar` (the table of Annex A.2 and `check_sound`),
   `safecc.Front.Ast`, `safecc.Front.Parse` (`parse_sound`), the
   driver's `safecc --tokens FILE` and `safecc --parse FILE`, unit tests
   and the corpus in `scripts/difftest-run.sh`.
4. The elaborator and the driver. Done: `safecc.Front.Elab`,
   `safecc.Compiler.compile` (`compile_correct`), `safecc FILE -o OUT`
   and `safecc --run FILE`, unit tests, and `tests/Run` in
   `scripts/difftest-run.sh`.
5. Lines in messages, compound literals, generic selections, anonymous
   structures and unions, declarations in a block with `extern`,
   bit-fields. Done.
6. Functions with a variable number of arguments and `<stdarg.h>`;
   more than eight parameters. Done.
7. 64-bit integers on RV32, by a lowering of the core program before
   the compiler (stage 7). Done.
8. `float` and `double`, by functions on the encodings (stage 8). Done.
9. Volatile objects that are not integers, `_Thread_local`, `_Alignas`,
   flexible array members, qualifiers and `static` in array parameters,
   character constants of several characters, `main` with parameters.
   Done.
10. Functions without a prototype and definitions with an identifier
    list. Done.
11. `long double` as binary128 (stage 8). Done.
12. Volatile bit-fields. Done.
13. The `_Pragma` operator; no address of an object declared with
    `register`. Done.
14. Programs of several translation units: linkage, compatible types
    of two units, inline definitions (`safecc.Front.Elab.Link`,
    `tests/Link`). Done.
15. The corpus of `tests/Difftest` from its C text: the programs as the
    core language printer writes them go through the front end, and
    give the expected outcome in the interpreter and as executables
    (`scripts/difftest-run.sh`). Done.
16. `__func__` (§6.4.2.2): in each function that mentions it, declared
    after the opening brace as the standard writes the declaration
    (`Ast.funcUnit`), by the rewriting of the unit that the elaborator and
    the surface semantics share, so that the proof for objects with static
    storage duration in blocks covers it. A program that declares it is
    rejected (§7.1.3p2). Done.
17. Next: the speed of the interpreter (its memory) and of the code
    for 64-bit integers on RV32; the proofs of stages 7 and 8.
