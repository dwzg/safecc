# Open work

What is supported but not proved, what the safe profile still leaves out, and
what is slow. The numbers of the items are fixed, since other notes refer to them;
they say nothing about the order of work.

- [Open items](#overview), and [those that are done](#done) but for what their
  text names
- [Known deviations of the compiler](#known-deviations-of-the-compiler)
- [Audit findings](#audit-findings-2026-12-21)
- [The plan for item 1](#the-plan-for-item-1-functions-and-the-program)

## Overview

| # | Item | State |
|---|------|-------|
| 1 | [The elaborator, proved](#1-the-elaborator-proved) | in progress |
| 2 | [Floating types in the core semantics](#2-floating-types-in-the-core-semantics) | in progress |
| 6 | [Pointer arithmetic in the safe profile](#6-pointer-arithmetic-in-the-safe-profile) | in progress |
| 7 | [The lowering of 64-bit integers on RV32, proved](#7-the-lowering-of-64-bit-integers-on-rv32-proved) | in progress |
| 9 | [Variable arguments in the safe profile](#9-variable-arguments-in-the-safe-profile) | open |
| 10 | [Assigned static pointers in the safe profile](#10-assigned-static-pointers-in-the-safe-profile) | open |
| 11 | [Union values and volatile objects in the safe profile](#11-union-values-and-volatile-objects-in-the-safe-profile) | open |
| 12 | [Pointers to one of several objects in the safe profile](#12-pointers-to-one-of-several-objects-in-the-safe-profile) | open |
| 13 | [`const` static pointers in the safe profile](#13-const-static-pointers-in-the-safe-profile) | open |
| 15 | [The time of the elaborator for many declarations](#15-the-time-of-the-elaborator-for-many-declarations) | designed |
| 18 | [The check for null at a call](#18-the-check-for-null-at-a-call) | open |
| 20 | [Members of structure values that need a copy](#20-members-of-structure-values-that-need-a-copy) | open |
| 21 | [The other uses of `volatile`](#21-the-other-uses-of-volatile) | open |
| 23 | [No place in the frame for objects in registers](#23-no-place-in-the-frame-for-objects-in-registers) | open |
| 24 | [The time of floating arithmetic](#24-the-time-of-floating-arithmetic) | begun |
| 25 | [The memory of static objects, byte by byte](#25-the-memory-of-static-objects-byte-by-byte) | begun: the file is small, the compilation is not |
| 28 | [More than eight parameters without a rewriting](#28-more-than-eight-parameters-without-a-rewriting) | open |
| 29 | [The torture tests of GCC outside the fragment](#29-the-torture-tests-of-gcc-outside-the-fragment) | open |

### Done

| # | Item | State |
|---|------|-------|
| 3 | [Floating types in the safe profile](#3-floating-types-in-the-safe-profile) | done, but for what is named there |
| 4 | [Pointers in objects, in the safe profile](#4-pointers-in-objects-in-the-safe-profile) | done, but for what is named there |
| 5 | [The front end before the tree, proved](#5-the-front-end-before-the-tree-proved) | done |
| 8 | [The Sail bridge on RV32](#8-the-sail-bridge-on-rv32) | done |
| 14 | [Type names with function and array declarators](#14-type-names-with-function-and-array-declarators) | done, but for what is named there |
| 16 | [Sources whose `main` does not return](#16-sources-whose-main-does-not-return) | done, but for what is named there |
| 17 | [Devices in the surface semantics](#17-devices-in-the-surface-semantics) | done, but for what is named there |
| 19 | [The implementation's objects, automatic](#19-the-implementations-objects-automatic) | done |
| 22 | [A 64-bit index cut to 32 bits by `--safe`](#22-a-64-bit-index-cut-to-32-bits-by---safe) | done |
| 26 | [Old-style function definitions](#26-old-style-function-definitions) | done, but for what is named there |
| 27 | [Pointers to functions made from integers](#27-pointers-to-functions-made-from-integers) | done, but for code outside the program |

## 1. The elaborator, proved

*State: in progress.*

The elaborator proved (`safecc.Front.Elab`): a semantics of the surface language written
from the standard, and the theorem that the core program the elaborator gives means the
same.

### Proved

In the order in which it was added:

- Integer expressions without side effects (`safecc.Front.Sem.ElabInt`, `elab_int`)
- Assignments, compound assignments, `++` and `--` on an integer object whose right
  operand has no side effect (`safecc.Front.Sem.ElabAssign`, `elab_assign`)
- Integer expressions whose operands have side effects, with the unsequenced accesses of
  §6.5p2 undefined (`safecc.Front.Sem.ElabEff`, `elab_eff`)
- Expression statements, `if`, `while`, `do`, `for`, `break`, `continue` and blocks of
  them over those expressions, as a refinement that leaves unsequenced accesses undefined,
  divergence included (`safecc.Front.Sem.ElabStmt`, `elab_stmt`)
- That every order of evaluation the standard allows at an operator gives what `run` gives
  (`safecc.Front.Sem.Order`, `run_order`)
- Pointers and arrays in expressions without side effects (`&`, `*`, subscripts, a pointer
  plus or minus an integer, the difference and the comparisons of pointers), and members
  of structures and unions (`.` and `->`, without bit-fields, flexible array members or
  anonymous members), as a refinement, without the checks of the safe profile
  (`safecc.Front.Sem.ElabPtr`, `elab_ptr`)
- A simple assignment to an integer, pointer, structure or union object any lvalue of that
  fragment designates, through a pointer, a subscript or a member, and compound
  assignment, `++` and `--` on such an integer object, and `+=`, `-=`, `++` and `--` on
  such a pointer object (`safecc.Front.Sem.ElabPAssign`, `elab_pasg`)
- The expressions of those two fragments whose operands are such assignments, such as
  `*p++ = a[i]--`, with the unsequenced accesses of §6.5p2 found by the bytes they touch
  (`safecc.Front.Sem.ElabPEff`, `elab_peff`)
- The statements of `elab_stmt` over those expressions, with controlling expressions of
  integer or pointer type, for the executions that complete (`safecc.Front.Sem.ElabPStmt`,
  `elab_pstmt`)
- `switch` with `case` and `default` labels whose constants are integer or character
  constants, labeled statements, `goto` and `return`, whose value is converted to the
  return type, with jumps into loop bodies (`safecc.Front.Sem.ElabLStmt`, `elab_lstmt`)
- Blocks that declare objects of integer, pointer, structure or union type or arrays of
  them, which the block allocates as it is entered and which are indeterminate where their
  declaration is reached, or initialized there with an expression as by simple assignment,
  in braces or not for a scalar, or, for an array or a structure of scalars, with a list
  of expressions for its first elements or members and zero for the others, also in the
  first clause of a `for` statement (`safecc.Front.Sem.ElabDecl`, `elab_lstmt`)
- Calls of functions with prototypes that return an integer or a pointer and take their
  arguments in registers, given what each function means (`safecc.Front.Sem.ElabCall`,
  `elab_peff`; step 1 of the plan below)
- Function definitions with a prototype of scalar parameters and return type, with what
  their calls mean defined by the depth of calls (`safecc.Front.Sem.Fun`,
  `safecc.Front.Sem.ElabFun`, `safecc.Front.Sem.ElabFunDef`; step 2)
- Translation units of such function definitions and of declarations of functions with
  prototypes that are not definitions, for forward calls and mutual recursion, with `int
  main(void)`, whose core program returns from `main` and exits with what `main` returns
  (`safecc.Front.Sem.ElabProg`, `elabUnit_run`; `safecc.Front.Sem.ElabProto`)
- Such translation units with objects of static storage duration of integer, pointer or
  structure type or arrays of them, with constant initializers, `const` or not
  (`safecc.Front.Sem.ElabRun`, `elabUnit_runStatic`; step 3)
- Casts between integer types, between object pointer types (undefined when misaligned, as
  the core checks), between integers and object pointers (implementation-defined as the
  core does it, with the provenance of exposed objects of TS 6010), of integer constant
  expressions with value `0` to a pointer type, and to `void` in expression statements and
  `for` clauses (`safecc.Front.Sem.ElabTyName`, `safecc.Front.Sem.ElabCast`, `elab_peff`)
- `int main(int argc, char **argv)` (also written `char *argv[]`), called with `argc` 0
  and `argv` pointing to a null pointer, and `main` reaching its `}` returning 0
- Parameters declared as arrays, adjusted to pointers (§6.7.6.3p7) (`elabUnit_run`,
  `elabUnit_runStatic`)
- Null pointer constants (integer constant expressions with value 0) converted implicitly
  in assignments, comparisons, arguments, initializers and returns, and `(void)x` as the
  left operand of a comma (`elab_peff`)
- Initializer lists of nested aggregates and unions, with elided braces, the designators
  `[k] =` and `.m =` (union members included) and string literals for arrays of
  characters, for objects of automatic and of static storage duration, structures and
  unions at file scope included (`safecc.Front.Sem.ElabInit`, `safecc.Front.Sem.ElabTag`,
  `elab_lstmt`, `elabUnit_runStatic`)
- `void` functions, with `return;` and reaching their `}`, called where the value is
  discarded, and functions of other types reaching their `}`, undefined only where the
  value is used (§6.9.1p12) (`elabUnit_run`, `elabUnit_runStatic`, `elab_peff`)
- `void *`, declared, cast, converted implicitly to and from object pointers in
  assignments and arguments (undefined when misaligned, as the core checks), compared with
  `==` and `!=`, and `(void *)0` as a null pointer constant
- The conditional operator on pointers (§6.5.15p6) (`elab_peff`)
- Arrays of unknown size completed by their initializer in blocks (§6.7.9p22)
  (`safecc.Front.Sem.ElabDim`, `elab_lstmt`)
- `void *` parameters and return types, and its implicit conversions in initializers and
  `return`
- Pointers as operands of `!`, `&&`, `||` and as the first operand of `?:` (`elab_peff`)
- Arrays of unknown size completed by their initializer at file scope
  (`elabUnit_runStatic`)
- Structure and union types defined at file scope anywhere, each function in the tag scope
  at its own position (`safecc.Front.Sem.TEnv`)
- The agreement of the surface integer constant expressions (`iceVal`) with the
  elaborator's folding, `elabICE` and `isNullConst` (`safecc.Front.Sem.ElabIce`)
- Array sizes, `[k]` designators, `case` labels and parameter array sizes given by integer
  constant expressions (`safecc.Front.Sem.ElabConst`)
- `(void *)ICE` beside a pointer in `?:`
- Pointers converted to pointers to more qualified types
- Prototype parameters declared as arrays
- Structure and union types defined and declared in blocks, shadowing outer tags
  (`safecc.Front.Sem.ElabTagBase`, `elab_lstmtT`)
- The reading and storing of bit-fields, as the elaborator's lowered core code computes
  them (`safecc.Front.Sem.BitField`, `safecc.Front.Sem.ElabBit`), not yet reachable from a
  fragment
- Structures with bit-fields laid out as the psABI says, and bit-field reads, and simple
  assignments to bit-fields in `elab_peff`, through one scratch object of the elaborator
  (`safecc.Front.Sem.ElabBitBase`)
- Several declarators in one declaration and members declared together, rewritten to one
  declarator each (`safecc.Front.Split`, `safecc.Front.Sem.LSplit`; `elabUnit_run'` and
  `elabUnit_runStatic'` keep the old statements)
- Objects declared more than once at file scope, with `extern`, the composite type and
  tentative arrays of unknown size (`safecc.Front.Sem.ElabObjDecl`)
- Enumeration constants declared without a tag at file and block scope
  (`safecc.Front.Sem.ElabEnum`)
- Bit-field stores at statement level, compound assignment and prefix `++` and `--` on
  bit-fields (the elaborator's object `.scratch` declared first in every unit)
- Structures and unions without a tag at file and block scope
- Enumeration constants in `case` labels, array sizes, designators and parameter array
  sizes
- Tagged enumerations at file and block scope and objects, parameters and returns of
  enumerated type (the surface reads `enum E` as `int` and leaves kind clashes to the
  elaborator)
- Typedef names at file and block scope in object declarations, casts, parameters, return
  types and members, `typedef struct {…} T` at file scope, and repeated file-scope
  typedefs
- Structure and union types, tagged or not, defined in member lists at file scope
- Anonymous structure and union members at file scope (member lookup through them,
  `PEnv.member?`)
- Bit-field stores, compound assignments and prefix and postfix `++`/`--` through `E->f`
  and `s.f` (the elaborator now re-evaluates an effect-free, non-volatile lvalue for each
  byte and keeps operands and old values in `.scratch` instead of block temporaries)
- Types defined in member lists and anonymous members at block scope
- `enum E {…} e;` at file scope
- `sizeof` and `_Alignof` in expressions, and in integer constant expressions on types
  without tags or typedef names
- `extern` objects at file scope that the unit never defines and never uses
- Structures with a flexible array member defined at file scope (layout, `sizeof`,
  objects, the §6.7.2.1p3 restrictions)
- Pointers to functions: designators as values and in constant initializers, objects,
  arrays, members, parameters, results and typedef names of such types, and calls through
  any expression of one, undefined where the function has another type (§6.5.2.2p9)
  (`callVia`, `derefFn`, `safecc.Front.Sem.ElabDeclr`)
- `const` and `register` parameters, `const`-qualified return types, `?:` on structures
  and unions, structure and union values in initializer lists, bit-fields of the narrow
  types, `const` bit-fields and anonymous members, and constant expressions as member
  array sizes and bit-field widths
- Objects with static storage duration declared in blocks, read by the semantics itself
  (`lstatItem`, `lfunStats`, `safecc.Front.Sem.ElabBStat`; the rewrite `Ast.hoistUnit` is
  gone)
- Compound literals of every type of the fragment in functions, several in an item and in
  every clause (`Ast.nameUnit`, `safecc.Front.Sem.ElabLit`, `elab_lit`)
- Tags declared before their definition, `typedef struct x x;`, enumerations defined with
  a declarator or in a member list, `static inline` functions, designators through
  anonymous members, and union initializers that override an earlier one
- Assignment of structures with arrays of arrays, `==` and `!=` on pointers to functions
  and `(void *)0` as one, `sizeof` of objects, tagged and typedef types in integer
  constant expressions, typedef names in member lists of blocks, pointers to arrays,
  `offsetof` in static initializers, and members of structure values that are no lvalues,
  but for the values of calls (`aggVal`)
- Alignment specifiers of members and of objects with static storage duration
  (`GlobalVar.align`)
- `offsetof` in static assertions, enumerators and array sizes (`offLv`)
- `offsetof` in expressions that are evaluated and in static initializers, of an element
  of an array too (`offCast`), and `!`, `&&`, `||` and `?:` on floating constants in
  static initializers (`CstV.truth`)
- `f(x).y` for scalar and structure members of the value of a direct call (`Ast.keepCall`)
- Parameters of typedef'd array types with any elements (`parElTy`)
- Volatile objects of integer type in ordinary memory, with their accesses as events
  ([10-volatile.md](10-volatile.md), steps 1 to 4)
- Functions with a variable number of arguments, their calls by name and `<stdarg.h>`
  ([12-variadic.md](12-variadic.md))
- All 40 held-out programs are inside now
- `__func__`, `restrict`, void operands of the comma and of `?:`, tags first named in a
  member, comparisons in constant initializers, compound assignment of floating types
  through `*p++`, bit-fields of any structure that an expression without side effects
  designates (`.place`)
- 39 of the 40 programs of tests/Heldout2 are inside

### Next

- A bit-field of a returned structure (`f(v).mode`), calls through pointers to such
  functions and their larger arguments, `offsetof` in `case` labels and array designators,
  `f(x).y` where the call is through a pointer or the member an array, steps 5 to 8 of
  `volatile`, a parameter `T (*g)(params)` in a declaration that is not a definition
  (`lprotoParam`), `&*f`, and `*f` in a constant initializer
- `extern` at block scope and repeated `extern` declarations of undefined objects
- Access to flexible array members and block-scope definitions of such structures
- Bit-fields and designators through anonymous members, anonymous members at block scope
- Bit-fields through volatile or side-effecting lvalues (`a[i++].bf`, `f()->bf`), which
  still use block temporaries
- The other temporaries (floating compound assignment, calls with more than 8 arguments,
  compound literals)
- Block-scope `typedef struct`, typedefs in block-scope members
- A tag declared in a block and defined later in a member list
- Untagged definitions with several declarators (`struct {…} x, y;`)
- The surface tracking identifiers declared in a block (it accepts `int x; int x;` there,
  which the elaborator rejects)
- Bit-fields in unions, in block-scope types and in initializer lists
- `sizeof` on tagged types and objects in constant expressions

The plan that led here is in [the last part of this note](#the-plan-for-item-1-functions-and-the-program).

## 2. Floating types in the core semantics

*State: in progress.*

Floating types in the core semantics, with the IEEE 754 model (`safecc.C.Ieee`) as their
meaning, and the proof that the functions the elaborator calls compute it.

Done for `float`, `double` and `long double` in one file without `--safe`
(`driver_compile_exit_fp`): values, objects, constants, operations, conversions, all
assignment operators, `++` and `--`; and every function the elaborator calls returns what
the model says (`fp_correct`, `fp_correct128`).

To do: compound assignment where both sides call a function, `E++` and `E--` on a volatile
`long double`, `sizeof` of an expression in a floating static initializer, bytes of
pointers in a `long double` ([09-floats.md](09-floats.md)).

## 3. Floating types in the safe profile

*State: done, but for what is named there.*

Floating types in the safe profile (after 2).

Done for `float`, `double` and `long double` on both targets (stages 31, 33 and 36 of
[07-safe-profile.md](07-safe-profile.md); `Safe.driver_compileBounded_fp`). For the whole profile,
the theorem from the source for the program with the inserted checks is done where a
comparison with the program without them succeeds (stage 32,
`Safe.driver_compileSafe_src`); to do: counts of character type read from an object, and
the theorem on RV32 after the lowering with checks (item 7).

## 4. Pointers in objects, in the safe profile

*State: done, but for what is named there.*

Pointers that are members, and arrays of pointers, in the safe profile (lists, trees,
tables of strings).

Done where they are null or point to objects of static storage duration or to functions of
the program: stage 38 of [07-safe-profile.md](07-safe-profile.md), which says what is left out.

## 5. The front end before the tree, proved

*State: done.*

The front end before the tree, proved.

Done for translation phases 1 to 4 ([14-preprocessor.md](14-preprocessor.md)): the whole
preprocessor meets a specification of §6.10 and has one result
(`Front.PP.preprocess_sound`, `phase4_unique`) and rejects nothing with a meaning, but for
three limits (`preprocess_iff`; 100,000,000 steps bound each text that is replaced, not a
file, for which `expand` would have to return the steps that are left), and
`Front.Sem.runFile_exit` starts from the text of the file. Also for phases 5 to 7
(`tokens_iff`), and for the parser in both directions: it gives the one derivation that
the standard means, and accepts what has one, but for six named forms (`parse_sound`,
`right_unique`, `parse_iff`; [15-tokens-and-names.md](15-tokens-and-names.md)). The headers and the
predefined macros are trusted.

## 6. Pointer arithmetic in the safe profile

*State: in progress.*

Pointer arithmetic and relational comparisons in the safe profile, and counted pointers
moved by a variable index.

Done for pointers that move through an array, also a counted one, `<` and the like in one
array, and `f(p + i, n - i)` (stage 35). Also `p - s`, `p--` and arrays filled through
such a pointer (stage 37).

To do: reversing a counted array in place, arrays behind another pointer, steps of
variable length. Next, from the count over the 80 held-out programs: the number of
elements of a pointer parameter where all callers pass the same constant, and arrays that
a function fills for its caller.

## 7. The lowering of 64-bit integers on RV32, proved

*State: in progress.*

The RV32 lowering of 64-bit integers proved (`safecc.Front.Wide`), and its run-time
checks.

Done for the compiler without run-time checks (`Wide.forTarget_room`,
`driver_compile_exit_room`, `driver_compile_exit_room_fp`; [11-wide.md](11-wide.md)), with
the memory of the added functions set aside and no hypothesis about the lowered program.
Volatile 64-bit objects since 2026-12-31 (`Wide.vld_call`, `Wide.vst_call`), but for
registers of devices.

To do: that `Wide.memNeed` always has a value. The lowering with run-time checks is proved
and in use, for traps, events and runs that do not end too (`Wide.lowered_behaves`,
`Safe.compileBounded_wide`), and the safe profile takes 64-bit integers on RV32 too, also
as an index and as the count of `__counted_by`.

## 8. The Sail bridge on RV32

*State: done.*

The Sail bridge on RV32.

Done (`bridge/rv32`, [13-bridge32.md](13-bridge32.md)), and joined with the front end for both
targets: `SailBridge.runSource_sail`, from the C source to the Sail model.

To do: Linux user mode, and programs that access devices: `runSource_sail` asks for a run
without such an access, as nothing ties what the model's devices answer to the input that
the source reads (`Layout.input`). The CLINT is there already, with what the program
writes to it (`ClintWrites`); its answers are missing.

## 9. Variable arguments in the safe profile

*State: open.*

Functions with a variable number of arguments in the safe profile.

## 10. Assigned static pointers in the safe profile

*State: open.*

Pointers of static storage duration that the program assigns, in the safe profile.

## 11. Union values and volatile objects in the safe profile

*State: open.*

Unions as values, and volatile objects that are not device registers, in the safe profile.

## 12. Pointers to one of several objects in the safe profile

*State: open.*

Pointers to objects of the function that may point to one of several, or are compared, in
the safe profile.

## 13. `const` static pointers in the safe profile

*State: open.*

`const` pointers of static storage duration, and returning one, in the safe profile.

## 14. Type names with function and array declarators

*State: done, but for what is named there.*

Type names with function and array declarators in casts, `sizeof`, `_Alignof` and generic
associations (`_Generic(f, int (*)(void): 1)`, `((void (*)(void))p)()`, §6.7.7) in the
proved fragment: `Ast.typeUnit` gives them a typedef name, for which the proofs existed,
so the reader of declarators did not have to move in front of the expressions.

Outside are types that name something the function declares itself, sizes that name
something (`sizeof(int[N])`), and such types in `case` labels.

## 15. The time of the elaborator for many declarations

*State: designed.*

The time of the elaborator for many declarations. It grows with the square of their
number: 2.1 s of CPU for 2,500 objects and functions in one file, 43 s for 10,000. The
design is in [15-tokens-and-names.md](15-tokens-and-names.md), section 3; it changes `Elab.St`, so it
waits until no other work touches `Elab` and `Sem`.

## 16. Sources whose `main` does not return

*State: done, but for what is named there.*

A theorem for sources whose `main` does not return (a control loop): the process never
fails, never terminates, and its accesses to devices are those of the source up to each
turn. `main` has no parameters; the loop is a `while`, `do` or `for` statement in its
body, in a block, an `if` or a labeled statement there, or in a function that an
expression statement calls by its name, `run();`, at any depth of calls (`StmtTurns`,
`LProg.CallTurns`).

Left: `main` with `argc` and `argv`, a loop reached from the body of another loop after
some turns of it, in a `switch`, after a `goto`, or through `(void)f()`, `return f();` or
a pointer to a function. Programs with 64-bit integers on RV32 are in it
(`Wide.forTarget_behaves`), and those with run-time checks (`Guard.loopAt_rel`).

## 17. Devices in the surface semantics

*State: done, but for what is named there.*

Devices in the surface semantics.

Done (3e326826, [10-volatile.md](10-volatile.md)). Arrays of registers and a second unit in a
run of bit-fields since 2026-12-27 (`Mem.move`).

Left: registers of 64 bits on RV32 (item 7); in the safe profile a register reached
through a parameter, and its bit-fields.

## 18. The check for null at a call

*State: open.*

The check for null at a call, in the back end. It stands before the arguments now, and by
§6.5.2.2p10 these come first. With it `t[i++]()` and a stored pointer passed for a
parameter would come into the safe profile ([07-safe-profile.md](07-safe-profile.md)).

## 19. The implementation's objects, automatic

*State: done.*

The objects of the implementation, automatic instead of static (§5.2.3;
[16-implementation-objects.md](16-implementation-objects.md)).

Done: each function has its own, so a handler that assigns to a bit-field changes none of
the function that it interrupts, and the elaborator rejects declarations of their names.
What the entry of a handler has to do is in the safety manual, section 4. To do, with an
entry: the buffers for structure values, which lie at fixed places from `gp`.

To prove: that `Err.clobbered` never occurs.

## 20. Members of structure values that need a copy

*State: open.*

Members of structure values that need a copy in the proved fragment: an element of an
array in the value of an assignment or of `?:` (`(t = u).a[i]`, `(c ? t : u).a[i]`), and
any member of the value of an assignment to an lvalue that is no name (`(*g() = u).m`).
The rewriting that names the objects for the values of calls (`safecc.Front.NameLits`)
works before types are known, and knows no type name for these. Also `f(x).m` in a block
that declares the tag of the type of `f(x)` again. And `struct {…} const x;`, with a
qualifier after an untagged structure. All of them are compiled and tested.

## 21. The other uses of `volatile`

*State: open.*

The other uses of `volatile` in the proved fragment ([10-volatile.md](10-volatile.md)): a
volatile `long double` that a declaration in a block initializes, or with `E++`, `E--` or
an lvalue with side effects, `op=` with a floating operand on a volatile bit-field, a
bit-field that the initializer list of a volatile object in a block sets, and a volatile
bit-field that crosses the boundary of every unit without another member. All of them are
compiled, and their accesses tested (`scripts/volatile-accesses.py`).

## 22. A 64-bit index cut to 32 bits by `--safe`

*State: done.*

A fault: `--safe` on RV32 cuts a 64-bit index to 32 bits before the check (`Front.Moves`,
`toDiff`): `p[i]` with `int p[static 2]` and `long long i` equal to 2^32+1 reads `p[1]`.
Found on 2026-12-27 by the comparison of targets. Such an index is checked in `long long`
now (`Moves.checkKind`; `tests/Run/safe/trap/static_long.c`), and `--safe` rejects a
program for which the comparison of `--profile` fails.

## 23. No place in the frame for objects in registers

*State: open.*

No place in the frame for an object that lives in a register. Registerisation
([04-compiler.md](04-compiler.md), pass 3) keeps the allocation, which is then never accessed,
so that the two memories stay related with the same objects. The implementation's objects
alone take about 3,500 bytes over all functions of the 220 test programs, 1.2 % of their
frames for objects on RV64; the program's own objects in registers come on top and are not
counted yet. The bound that `--bounded` gives gets smaller with them. It needs a pass that
drops an allocation without accesses, and a relation of memories with different objects
for it.

## 24. The time of floating arithmetic

*State: begun.*

The time of floating arithmetic, above all on RV32. `tests/Heldout3/33_sci_nbody.c`
(doubles, mostly `+ * /`) runs 8 s on RV64 and 198 s on RV32 under QEMU; gcc's code with
libgcc's functions takes 0.7 and 1.0 s (2026-12-27, a machine with other work). The
functions compute with 64-bit integers, and on RV32 each such operation is a call that the
lowering puts there.

Measured on 2026-12-29: on RV32 a `double` addition takes 3 µs, a multiplication 5 µs, and
a division took 15 µs. Such a call moves its operands and its result through memory: a
64-bit subtraction is about 80 instructions, of which 5 compute.

Done: the division of 64-bit integers works on words in registers without calls
(`Wide.Core.divu`, 8 times as fast, and since 2027-01-02 by estimates from the division of
the machine in place of bit by bit, 115 instructions in place of 1,250 for the quotients
in a division of `double`), and that of `float` and `double` takes 11 binary digits a step
(`Fp.Core.div`, 2.3 times as fast on RV32); the program above took 77 s on RV32 after that
in place of 104 s and 4.1 s on RV64 in place of 5.3 s, on a machine without other work. A
64-bit expression without side effects is computed on its two words without a call in
comparisons, conversions to 32 bits and conditions, and with one call where the integer
itself is asked for (`Wide.fastE`): 400,000 additions of doubles take 0.67 s in place of
1.19 s, multiplications 0.97 s in place of 1.86 s, and the program above 41 s.

Since then the code of all functions is simplified between instruction selection and
register allocation (pass 4b, `safecc.Compiler.Simplify`): the additions take 0.50 s, the
multiplications 0.88 s, and the program above 36 s and 3.9 s; the same program compiled by
gcc without optimisation takes 0.87 s and 0.60 s. Facts that hold on every path to a node
are kept there since, and results are written straight to their variable (pass 4c,
`safecc.Compiler.Coalesce`): the program executes 6 % and 8 % fewer instructions. The
addresses of variables go into the loads and stores that use them (pass 9b,
`safecc.Compiler.Fold`), another 9 % and 10 %. With the division
by estimates the program above takes 30.5 s on RV32, and with the short ways for sums and
products of normal numbers (`safecc.Front.Fp.Fast`) 18 s and 1.9 s: an addition takes about
180 instructions on RV64 in place of 640, and 760 on RV32 in place of 2,400. (Times under QEMU depend on where the
code lies, by a factor of up to 1.7 for this program; instructions are the better measure
of such changes.)

To do: short ways for the division, for `float` and for comparisons; the product of two
words on RV32, which goes through that of 64-bit integers; the call that makes the integer (`Wide.pairE`), which is a fifth of the
instructions of an addition now, products of 32-bit halves (`Wide.wordsE` has no `*`), and
the frames of the functions themselves.

## 25. The memory of static objects, byte by byte

*State: begun: the file is small, the compilation is not.*

The memory of the objects of static storage duration, made byte by byte. The compiler and
the start of the compiled program take it as lists of bytes: with `char a[4000000]` a
compilation takes 0.4 s and 355 MB, about 90 bytes for each byte of the object
(2026-12-28). It needs memory given by ranges. The executable has no bytes for the zeros
any more: `Emit.chop` cuts the memory at a page after each run of 64 pages of zeros or
more and leaves out the zeros at the end of each segment (`p_memsz` and `p_filesz`, System
V ABI), so that the file for this array has 4 kB instead of 4 MB; the segments hold the
memory wherever they are cut (`chop_byte`). Objects that do not fit below the top of the
layout are rejected at once (`Main.objectsFit`).

## 26. Old-style function definitions

*State: done, but for what is named there.*

Old-style function definitions in the proved fragment (`int f(a) int a; {...}`, §6.9.1p6).

Done where the unit uses the function in calls with the right number of arguments only:
`oldUnit` (`safecc.Front.Rewrite`) writes them with a prototype and marks the calls
(`Ast.oldCallee`), `qtyArgs` gives a marked call a type only if the promoted types agree
(`Elab.oldFits`, §6.5.2.2p6), and the elaborator gives another call the type of its
arguments, which the interpreter reports. A function that another unit can call has to
have parameters whose types are their own promotions; in a program of one unit there is no
such function (`solo`, since 2026-12-29).

Left: a pointer to a qualified character type for one to an unqualified type (compiled,
`tests/Run/old_style_bytes.c`; `argOk` asks for an assignment), an `int` for an `unsigned
int` in a call that has no mark (the interpreter reports a mismatch, though it is defined
for a value that both types have), calls with arguments of a function that the unit only
declares as `int f();`, and definitions with an identifier list after a prototype. In a
marked call an `int` for an `unsigned int`, or the reverse, is in the fragment since
2027-01-02 (`Elab.oldSign`, `tests/Run/old_style_sign.c`): a value that one of the types
does not have makes the call undefined (`argVal`), which the core finds by a shift by 0. A
function that gets a prototype after `int f();` and calls is in the fragment since
2027-01-01 (`lateUnit`, `tests/Run/late_prototype.c`), if it is only called before. Calls
through a pointer `T (*)()` are in the fragment since 2027-01-01, as is the type (`ldclD`,
`fnTy`, `callTy`, `qtyProm`, `tests/Run/no_prototype_pointer.c`,
`no_prototype_arguments.c`). A parameter declared as `int f()` and a function that returns
a pointer to a function without a prototype, `int (*f())()`, are in the fragment since
2027-01-01 (`lfnTy`, `lparam`, `tests/Run/no_prototype_nested.c`), as is `==` of pointers
to compatible types (`tests/Run/compatible_compare.c`; not `<`, `-` and `?:`). Functions
defined as `int f() {...}` have their own type in the semantics since 2027-01-01
(`PDen.fn`, `lvoidPars`, `lcompV`, `tests/Run/no_prototype_value.c`), and the rewriting
that wrote `(void)` for them is gone.

## 27. Pointers to functions made from integers

*State: done, but for code outside the program.*

Pointers to functions made from integers (`(int (*)(int))(uintptr_t)f`, `((void
(*)(void))0x80000000)()`, §6.3.2.3p5, p6), as boot loaders and tables of addresses have
them. A function whose address is converted to an integer is exposed, as an object is (TS
6010), and that address converted back designates it (`Mem.recoverProvenance`). A jump to
code that is not of the program has no meaning in the semantics (`notAFunction`): the
compiler makes the call, and the theorems say nothing about the program. To say something,
a platform would have to say what the other code does.

## 28. More than eight parameters without a rewriting

*State: open.*

Functions with more than eight parameters, proved without a rewriting. The core language
passes at most eight arguments, and `Ast.packUnit` puts the last parameters of a function
into a structure, if no other unit calls it, it is used only in calls, and the address of
these parameters is not taken. That step is argued in prose and is part of the trusted
base.

To do without it, the semantics of a call has to have the block in which the elaborator
passes the ninth and later arguments (`Elab.placeArgs`), as it has the object for the
arguments of `...` (`Ast.Expr.trailing`): the caller stores them converted to the types of
the parameters, and the function copies them to its objects. That touches `LCall`,
`lfunOk`, `fnTy`, `elabFun_ok` and everything on calls through pointers. It would bring in
6 programs of `tests/Run`, four of which test when `packUnit` does nothing, and take one
step out of the trusted base.

## 29. The torture tests of GCC outside the fragment

*State: open.*

The torture tests of GCC outside the proved fragment (`scripts/difftest-gcc-torture.py`,
`paper/data/gcctorture.tsv`): 6 of the 1,124 that run as expected on 2027-01-02, after 28
on 2027-01-01. `...` after more than seven parameters (`Ast.packUnit`) and arguments of
more than eight bytes for it (`Ast.Rets.wideSize`, `Elab.slotsFit`;
[12-variadic.md](12-variadic.md)) are done, 15 programs, and then `int` for `unsigned int` and
the reverse in calls of old-style functions (item 26), 5 programs, and string literals
with a prefix (`Elab.strName`, `tests/Run/wide_literals.c`), 2 programs.

Left: an old-style function called with a pointer to another type, `(void *)0` too, or
with `0` for a pointer, which is undefined (§6.5.2.2p6), 4 programs; and `f(1)` for `f()
{…}`, which is undefined where it is reached.

## Known deviations of the compiler

- A static object's initializer that is no constant expression is accepted
  where a later initializer for the same union overrides it (§6.7.9p4;
  clang accepts it too). Its value is not used, so no wrong code results;
  the surface semantics rejects the program.

## Audit findings (2026-12-21)

The reports are in [docs/audits](../audits/README.md). Each finding below was checked against
the code.

**Serious**

- **`elabUnit_runStatic` was vacuous.** Its conclusion `∃ m0, … ∀ v m',
  RunsFrom … m0 v m' → …` could be met by a memory whose frame counter
  was already past the room.
  - **Fixed** in b25a3cf. The theorem now holds for every memory that
    satisfies `InitMem`, which is defined from the source and has exactly
    one solution; the theorem proves that the solution exists.
  - Witnesses for concrete programs are in `safecc_tests/Witness.lean`.
  - The auditor's proof no longer type-checks against the new statement.
  - **Initialisation proved** in d64ad38. `linitObjs` could fail on that
    memory for units the elaborator, the start-up and `lunit` accepted,
    such as `int a[3]; int *p = a + 5;`, `(int*)0 + 1` and the misaligned
    `(int*)((char*)a + 1)`. The elaborator folded these address constants
    without bounds or alignment checks. It now rejects them (§6.5.6p8,
    §6.3.2.3p7), and `lunit` checks the same (`linitC`).
    `elabUnit_linitObjs` proves that the initialisation succeeds, and
    `elabUnit_compile_exit_init` and `Safe.elabUnit_compileBounded_init`
    have no initialisation hypothesis.
- **The back-end theorems start from the core program, not the C source,
  and the front end was missing from the trusted base.**
  - The source-to-ELF theorem `elabUnit_compile_exit` is proved, in
    0e2614f. `elabUnit_compile_exit_src` (61f93bb) states it from the
    memory `InitMem` defines from the source, for every device input.
  - The safety manual's table needs a row for the front end. Its "Sail
    model" row overstates the bridge, which covers RV64 on bare metal
    only.

- **The front end is proved in one direction only** (surface run ⇒ core
  run). The source-level safe-profile theorem `Safe.elabUnit_compileBounded`
  (9e78523) proves that the executable never faults and behaves as the
  checked core program, and that it exits with `v` when the surface run of
  `main` returns `v`. When the surface semantics has no returning run
  (undefined behaviour, or a run that does not end), nothing ties the
  executable to the source. In particular, it is not proved that an exit
  with 134 comes from behaviour the source semantics finds undefined.
  - Closing it needs a simulation from core back to surface for every
    construct the elaborator handles. It also needs a proof that every
    core fault and trap is undefined behaviour in the surface program.
    That is about the size of the forward front-end proofs.
  - The source-level safe theorems cover only the layout's own device
    input; `compileChecked_correct` has no every-input version yet.

**Moderate**

- `lunit` accepted constraint violations that only the elaborator
  rejected. **Fixed** in d2b01cf and 447057a (`lunitOk`, `lswOk`): it now
  rejects all of these itself:
  - jumps outside their statement (`case`, `break`, `continue`);
  - duplicate labels and duplicate `case` values;
  - `goto` to a missing label;
  - a `return` that does not match the function's type;
  - repeated declarations in one block, parameters included;
  - non-constant static initializers;
  - a wrong type for `main`.

  Still open:
  - enum tags are not tracked (`enum E` with no visible `E`, and clashes
    between tag kinds, §6.7.2.3);
  - repeated block typedefs are not checked to have the same type;
  - `int *p = s.arr;` at file scope is rejected, and an address-valued
    `?:` is accepted;
  - `static int *gr = &v.b[1];`, where `b` is an array member of a
    structure, passes the per-declaration check but `lunit` rejects it
    (`tests/Run/safe/static_pointer_objects.c` shows as
    `unit:twin-accepts` in `paper-fragment --why`); `&v.b` and `&b[1]`
    alone are accepted, so `lunitOk`'s address-constant check
    (`laddrLv`) is the likely cause. **Fixed** in 54595f3: `lconstK`
    takes an array-typed member, subscript or indirection of an address
    constant as an address constant (§6.6p9).
- The surface semantics is stricter than C17 in two places:
  - reading an uninitialized byte is undefined even through `unsigned
    char`;
  - unsequenced accesses to *different* bit-fields that share a byte are
    undefined. **Fixed:** an access to a bit-field has its bits (`Span.bits`).
- The surface semantics restates the elaborator's lowering in places: the
  `.scratch` bit-field stores, `litName`, and `splitUnit`, which is argued
  in prose and not proved.
- The surface evaluation order of `n + p` and `n[p]` evaluates the
  pointer first, as the elaborator does. `run_order` covers only the
  integer fragment without side effects.
- `compile_correct` fixed a single device-input function. **Fixed** in
  d3f3da4: `compile_correct_input`, `compile_timed`,
  `toRv_elf_exit_input` and `toRv_elf_exit_timed` cover every input, and
  inputs that change with time. The end-to-end theorems quantify over
  every input.
- `compile_correct`'s hypothesis that the program does not fail depends on
  the compiler's frame sizes and stack placement. The safe and bounded
  theorems do not have this dependence.
- On RV32 the theorems covered the program after `Front.Wide` lowering,
  which was not proved. **Fixed** for the compiler without run-time checks
  (`driver_compile_exit_room`, item 7).

- The machine model performed misaligned loads and stores byte by byte, and
  no theorem said that the code makes none (F9 of the back-end audit; hardware
  may trap instead). **Fixed**: `Compiled.cfg` is the machine that faults on
  them (`Rv.Config.strict`), so `compile_correct` and every theorem built on
  `compile` say that each load and store is aligned to its width, and the
  bridge no longer asks that the Sail model's memory permits misaligned
  accesses. `compileCfg` rejects a top of the objects or a room for frames
  that is no multiple of 16. The five locked `Pipeline.toRv_*` leave these
  addresses open and are about the machine that performs every access.

**Minor**

- A trap's status 134 cannot be told apart from `return 134`.
- Volatile accesses to ordinary memory are in the trace of the core
  program (and, for the fragment, equal to those of the source), not in that
  of the executable.
- Witnesses for concrete programs: `safecc_tests/EndToEnd.lean` and
  `safecc_tests/Witness.lean`.
- The surface semantics is looser than C17 in places that only strengthen
  the theorems:
  - bounds are checked per allocation;
  - there is no effective-type rule;
  - an automatic `const` object can be written through a cast.

## The plan for item 1: functions and the program

The statements of the fragment are a relation (`LRun`), and expressions
are functions of the memory (`qrun`). A call joins them: its value is
what the body of the function gives. The steps:

1. **Calls in expressions, given what each function means.** An
   identifier may denote a function (`PDen.fn`), and the environment has
   the meaning of each call (`PEnv.call`: from the values of the
   arguments and the memory, the value of the call and the memory after
   it). A call of a function with a prototype evaluates its arguments,
   unsequenced (§6.5p2, §6.5.2.2p10), converts each as by assignment to
   the type of its parameter (§6.5.2.2p7), and then, after a sequence
   point, calls the function (§6.5.2.2p10). The execution of the body is
   indeterminately sequenced with the other evaluations of the caller
   (§6.5.2.2p10), so its accesses are not part of the footprint the
   checks of §6.5p2 use. The elaborator is proved on such calls under
   the assumption that the core call of each function computes its
   meaning (`CallOk`, the field `fn` of `PAgrees`), for calls whose
   arguments the psABI passes in registers. *Done.*
2. **Function definitions.** The meaning of a function is what its body
   gives, with its parameters as objects that hold the arguments
   (§6.9.1p9–p11) and the value of its `return` statement (§6.8.6.4p3).
   Meanings are taken up to a depth of calls, so that a recursive
   function (§6.5.2.2p11) has a meaning at each depth from the one below.
   `CallOk` is proved for the core program by induction on that depth,
   from `elab_lstmt` for the bodies. *Done* as three theorems that step
   3 joins: `justified_callOk` (the induction on the depth: the meanings
   of the calls at depth `d + 1`, `Justified`, return only what the
   bodies return with the calls in them meaning what a meaning at depth
   `d` says), `lcall_core` (a core function whose body agrees with the
   body of a function computes each call of it that returns, `LCall`),
   and `elabFun_ok` (the elaborator gives such a core function for a
   definition of the fragment, `lfunDecl`, `lfunOk`). The memory
   invariant `Small` now says that the functions are where the core
   program has them (`FunsAt`), since a core call finds its function in
   the memory.
3. **The program.** Objects of static storage duration and their
   constant initializers (§6.7.9p4, p10), and the call of `main`
   (§5.1.2.2.1, §5.1.2.2.3): the theorem that the core program returns
   what the program returns. *Done* for translation units of function
   definitions (`lunit`) with `int main(void)`: `elabUnit_run` says that
   when the core program starts and `main` returns a value at some depth
   of calls (`LProg.Returns`), `runMain` returns it and `runProgram`
   exits with it, with enough fuel. It joins `elabUnit_funs` (the
   elaborator gives a core function for each definition, in order, and
   nothing else), `startProgram_funs` (the start-up gives each function
   its allocation, and the memory invariant) and `prog_main`. The unit
   may also declare functions with prototypes before it defines them
   (`lprotoDecl`, §6.7.6.3), as forward calls and mutual recursion need:
   a declaration of a new identifier is of a function the unit defines
   later with the same type, and a declaration or definition of an
   identifier declared before is of the same function of the same type
   (§6.2.2p5, §6.2.7p2); a function declared and not defined is outside
   the fragment if the unit uses it (`Ast.idleUnit` takes the others away). The elaborator's state then holds a declaration of each
   function, defined or not (`LinkSigs`, `UInv.decl`, `UInv.redecl`,
   `UInv.stepOld`). *Done* also with objects of static storage duration
   and their constant initializers (`elabUnit_runStatic`,
   `safecc.Front.Sem.ElabRun`). Their meaning (`safecc.Front.Sem.Fun`): the
   objects are at pointers `ptrs`, in a memory where each is an object
   of its own whose bytes are zero (`ZeroObjs`, §6.7.9p10); their
   initializers run as those of blocks do (`linitObjs`, `linitI`); the
   `const` ones are then in read-only storage (`lprotect`, §6.7.3p6:
   modifying them is undefined, and every store of the fragment fails
   on read-only storage, as the core's does); and then `main` runs
   (`LProg.RunsFrom`). The theorem says that the
   core program's layout is such a memory and that from it the core
   program returns what the program returns; the layout is the
   implementation's choice. It assumes the data model of a target
   (`size_t` is `unsigned long`, of the size of a pointer); the
   fragment leaves out functions whose identifiers start with `Fp.pre`,
   which the implementation reserves for its floating helpers (§7.1.3,
   `lunit_noFp`). Its parts: the start-up gives each object a
   zero-filled allocation and then stores the elaborator's constant
   items, and makes the `const` ones read-only (`startProgram_globalsRO`,
   `markRO_lprotect`, done); what the elaborator folds is
   what the core evaluates (`constVal_eval`, done; it found that the
   fold of `&p->m` at an integer address did not wrap as the core does,
   now fixed); the items make the memory the initializer makes
   (`staticInit_stores`), each store leaving the other objects zero
   (`linitObjs_storeAll`); and the elaborator gives the objects of the
   unit, in order, read-only if `const` (`lunit`, `UInv`, `GlobalsR`).
   Open after that: tentative definitions declared more than once; `int main(int, char **)`, which
   `link` gives another entry point;
   and the floating-point functions `elabProgram` adds after
   `elabUnit`. The start-up may fail for lack of memory (§5.2.4.1), so
   the theorem assumes it succeeds.
