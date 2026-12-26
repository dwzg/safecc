# Floating types in the proved fragment

Status: started (2026-12-22). The functions that compute floating
operations are proved (`safecc.Front.Fp`: `fp_correct`,
`fp_correct128`). This note is the plan for the other half: a meaning of
the floating types in the surface semantics (`safecc.Front.Sem`), the
elaborator proved on it, and the end-to-end theorems for the programs
that use them.

## What stands in the way today

1. **The fragment has no floating values.** `objTy` rejects every
   floating type; `lmbase` lets a member have one, for the layout only.
2. **`elabUnit` is not what is compiled.** The compiler compiles what
   `elabProgram` gives. That is the program of `elabUnit` with
   - every floating type replaced by the type that holds its encoding
     (`Fp.coreProgram`: `unsigned int`, `unsigned long long`,
     `struct .ld`), and
   - the functions for the operations in front (`Front.Fp.needed`).

   The end-to-end theorems of `safecc.EndToEnd` are about the program of
   `elabUnit`. For a
   program that uses floating arithmetic, `compile` rejects that program:
   it calls functions that are not there, and has objects of floating
   type. This is the message `paper-fragment` prints.
3. **A call of such a function changes the memory.** It leaves the
   objects of the function behind, dead (`Front.Fp.After`). The theorems
   about the elaborator say that the surface run and the core run end in
   *the same* memory, so the surface semantics has to have those objects,
   or the theorems a weaker relation.
4. **The elaborator computes operations on constants itself**
   (`fpCall`), so whether an operation leaves such objects depends on its
   operands.

## Decisions

### Values

A value of floating type is its kind and its encoding: a constructor
`SV.flt (k : FloatKind) (bits : Nat)`. Its meaning is
`safecc.C.Ieee`, for the format of the kind (§5.2.4.2.2, Annex F). The
memory has the bytes of the encoding, the lowest first (§6.2.6.1p4, the
psABI), for all three kinds; the surface semantics does not mention
`unsigned int` or `struct .ld`.

The clauses that give the operations: §6.3.1.2 (`_Bool`), §6.3.1.4 (to
and from integers, undefined where the integral part has no value in the
type), §6.3.1.5 (between floating types), §6.3.1.8 (usual arithmetic
conversions), §6.5.3.3 (unary `+`, `-`, `!`), §6.5.5, §6.5.6, §6.5.8,
§6.5.9, §6.5.15, §6.5.16.

Left to the implementation, and fixed by the model: every operation and
constant is evaluated to the range and precision of its type
(`FLT_EVAL_METHOD` 0, §5.2.4.2.2p9), rounding is to nearest, ties to even
(`FLT_ROUNDS` 1), and an operation that gives a NaN gives the canonical
quiet NaN; negation changes only the sign.

### The core language: floating objects are those of their encodings

The interpreter now loads and stores an object of type `float`, `double`
or `long double` as the encoding that is its value: an `unsigned int`, an
`unsigned long long` or the 16 bytes (`loadVal`, `storeVal`, `encodeVal`,
`decodeVal`, `retCheck`). Before, it was stuck there. No core program
that is compiled has such an object, and the compiler rejects one
(`Select.fitsTy`), so the meaning of a compiled program is unchanged.

The reason is where the proofs are. The theorems about the elaborator
are about the terms that `elabExpr` and `elabStmt` give, before
`coreProgram`. If those terms have a meaning, the new cases of the
theorems are new cases of loads and stores. The alternatives were to
state every claim about `mapExpr coreTy` of the term, or to have the
elaborator write core types itself; both touch every lemma about a term.

`coreProgram` is then one theorem about the interpreter
(`safecc.Front.Fp.Map`): the program with the types replaced starts with
the same memory and gives the same result.

### The memory a helper leaves

Decided 2026-12-22. The surface semantics gets the storage that the
implementation uses for an operation as a parameter, as it already has
the frame of each function (`Platform.frame`, `room`) and the address of
each object. The parameter cannot bend the specification, by its type and
not by a hypothesis:

- It gives only *which dead objects* an operation leaves behind, from the
  memory before it: a list of allocations, or `none` where there is no
  room (`outOfMemory`, §5.2.4.1).
- The semantics appends them itself, after the objects that are there,
  with their lifetimes ended (§6.2.4p2), whatever the parameter says of
  them.
- The *value* of the operation is that of `safecc.C.Ieee`, and whether
  its behaviour is undefined depends on the operands alone.

So no choice of the parameter changes a value, a live object, or a check
of undefined behaviour. The definition is `fpRun`
(`safecc.Front.Sem.Float`), and these are lemmas beside it: `fpRun_indep`,
`fpRun_undef`, `fpRun_live`, `fpRun_mem`, `fpRun_check`. The parameter can
change where later objects lie, as any allocation can; addresses are the
implementation's choice (§6.2.4p2).

The parameter is a field of the program in the semantics (`LProg.fst`)
and of the identifiers in scope (`PEnv.fst`). Its default is no storage at
all: `none` for each operation. A run that reaches an operation then does
not return (`Err.room`, §5.2.4.1), so the theorems that do not name a
storage (`elabUnit_*`, `elabProgram_compile_exit_init`) are as true as
before, and say nothing of such a run. The theorems with the ending `_fp`
(`elabProgram_compile_exit_fp`, `driver_compile_exit_fp`) say it.

There the parameter is a definition, not a hypothesis: `callStore ctx`,
the objects that the call of the function in the linked program leaves
(`safecc.Front.Sem.FpCall`). It gives a storage only where that call
returns the value that the semantics has for the operation. So the proof
about the elaborator needs no hypothesis that the functions are linked and
right. That they are is `call_fpRun` (`safecc.Front.Sem.ElabFloat`):
with the functions in the program, `callStore` has no storage for an
operation only where the call runs out of memory. And it does not depend
on what the devices answer (`storeOk_input`, by `callFun_input` of
`safecc.C.InputMono`).

The alternative, no trace in the surface memory and a renaming of
allocations between the two runs, needs a second semantics of the core
language with floating operations as primitives, a simulation for all of
the interpreter, and an extra hypothesis that the program does not run
out of memory.

### The storage, computed

The evaluator of the surface semantics (`safecc --run-surface`,
[03-semantics.md](03-semantics.md)) needs the storage of each operation. The
value it has from the model (`Ieee`); but the memories of the two runs are
equal, to the last byte of the dead objects, and what these hold depends on the
path through the function. No theorem says it in closed form, so the model is no
shortcut here: the call has to run.

It ran in the interpreter of the core semantics, whose memory is a list: each
access took time in proportion to all allocations before it, and an operation
adds some 65. `safecc.Front.Sem.FpRun` is an interpreter for the part of the
core language that the functions use, with the memory as a parameter (`MOps`):
- on the memory of the semantics it is sound: what it gives, the interpreter
  gives, and it changes no allocation that was there (`sounds` in
  `safecc.Front.Sem.FpRunOk`, by induction on the fuel);
- on the fast memory of the evaluator (`FMem`) it gives the same, as the
  operations of the memory do (`run_hom`, `fast_hom`).

So the evaluator takes the memory after the call from there (`fpFast`,
`Fast.FStore`), and `fpStore_ok` says that this is `callStore`. Where the
interpreter does not know a construct it gives nothing, which is safe, and
`safecc_tests/FpStore.lean` checks that it knows all that the functions have.
An operation takes a constant time now, some 0.1 to 0.5 ms.

### Constants

A floating constant is the value `Ieee.ofDecimal` or `Ieee.ofBinary`
gives (§6.4.4.2). An operation the elaborator computes uses no storage, but
where its value is a `long double` (below).
The semantics says which operations those are; the choice is the
implementation's (§6.6p5). They are those of the expressions built from
constants alone: integer, character and floating constants, parentheses,
unary `+` and `-`, the binary arithmetic operators and the comparisons,
`~`, `!`, `&&` and `||` on integers,
`?:` with a first operand of integer type, `sizeof` of and casts to arithmetic
types named by keywords, and a conversion of such an expression as if by assignment
(`fcVal`, `safecc.Front.Sem.Cst`, a function on the source without a
scope). The elaborator uses the same function (`EV.src`), and `fcVal_run`
proves that its value is the one the semantics gives. An operation without
a value, `(int)3e9` say, is not computed: it is left to the run, where it
is undefined.

### Compound assignment

`E1 op= E2` with a floating operand is `E1 = E1 op E2`, but that `E1` is
evaluated once (§6.5.16.2p3). The core language has no such operation on a
floating type: the object is read, the operation is a call, and the object is
stored, so its address is needed twice. The value of `E2`, converted to the
common real type (§6.3.1.8p1), is kept in an object of the implementation,
the old value is read from the object that `E1` designates, and the result is
stored in it (`fpStep`). How the object is found depends on the form of the
operands (`Sem.LvWay`, `lvWay`):

| `E1`, `E2` | Way | Semantics |
|---|---|---|
| `E1` without side effects (`pureE`: identifiers, integer constants, members, subscripts, `*`, the binary arithmetic operators) | after `E2`, evaluated twice by the elaborator | `fpAsg` |
| the same with a volatile access in `E1`, or with no other side effects than those of `x++`, `x--`, `x = e` and the like on identifiers of no floating type (`stepS`; `x++` on one of a floating type keeps its old value in the object that keeps the value of `E2`), as in `*y++ += a * *x++` | after `E2`, once; its address is kept | `fpAsgP` |
| any other `E1`, as `*f()`, if `E2` calls nothing and has no side effects but those of `x++` and `++x` (`calmE`) | before `E2`, once; its address is kept | `fpAsgL` |
| otherwise, as `*f() += g()`, up to four levels | before `E2`, once; its address is kept in an automatic object of the function | `fpAsgL` with `placeFor` |
| otherwise, from the fifth level on | temporary objects of the function | not in the fragment |

So a function that `E2` calls does not run between the read and the store,
and the object that is read is the one that is stored, also where the
function changes what `E1` designates (`a[i] += h()`, where `h` changes
`i`). The operands are unsequenced (§6.5.16p3), so either may come first; the
checks of §6.5p2 are those of unsequenced operands. An earlier version
evaluated `E1` before `E2` for the store and after it for the read, which
mixed two objects; the semantics did the same, so no theorem showed it.

The implementation's objects have static storage duration, one each for a
unit:
- `.scratch` keeps an encoding of up to 64 bits, as for a bit-field;
- `.wide` keeps a `long double` (`Ast.wideDecls`, in a unit that has such an
  operator and may name the type);
- `.place` keeps the address (`Ast.placeDecls`, in a unit that needs it).

`stashPtr`, `stash` and `unstash` say where a value is kept, `addrKept` how the
address is. A function that is called may use the objects itself, so none of
them can keep the address while `E2` calls something. For that the function that
has the assignment gets objects of its own, `void *.kept0;` to `.kept3`
(`Ast.keepUnit`, `Elab.keptName`), of automatic storage duration: a rewriting of
the unit declares them at the start of the body, so both runs have them, and
each activation has its own, also where `E1` or `E2` calls the function again.
Another assignment of that kind in `E2` keeps its address at the same time, so
the *level* of an assignment chooses the object (`Sem.keepD`, `Elab.placeNm`): 0
if `E2` has no such assignment, otherwise one more than the highest level in it.
Assignments in `E1` are finished before the address of `E1` is kept and may have
the same level. Only the address needs such an object. The value of `E2` is kept
when both operands are evaluated and nothing is called any more, so `.scratch`
and `.wide` do for it.

There are four levels (`Elab.keptMax`), so `a += b += c += d += e()` with a
call in each left operand is in the fragment and one more is not: the elaborator
then takes temporary objects of the function, which works for any depth. A
function has only the objects of the levels that its body uses.

Where the semantics reads one of the objects, it checks that
the value is there. The check never fails for the forms in the table; if it
did, the semantics would define too little, not something wrong.

`++E` and `--E` are `E += 1` and `E -= 1` (§6.5.3.1p2). The value of `E++` is
the old one (§6.5.2.4p2). The operand 1 is a constant, so its value needs no
object: the old value is kept instead, when it is read, and read from there
after the store (`fpPostStep`, `fpPostBy`). It is kept as it was read, not
computed back from the new one, which rounding would forbid (`f++` with `f`
2^24 leaves it 2^24).

Not here: an object of a volatile floating type, and a bit-field with a
floating `E2`.

### The linked program

`elabProgram_compile_exit_init` states the end-to-end theorem for the
program of `elabProgram`. The locked theorems about `elabUnit` stay as
they are. It covers every translation unit of the fragment, whatever
functions it uses: they come first in the program, so start-up gives them
the first addresses after the objects, and the memory the program starts
with (`InitMem`) has their names before those of the unit
(`linkedUnit_runStaticM`). `driver_compile_exit_init` states it for the program that
`Main.lean` hands to `compile`: a file of any name, after `forTarget`. On
RV64 that is every program; on RV32 those whose functions and
initializers have no integers of 64 bits (`Wide.narrowProg`), as the
lowering of the others is not proved.

A program cannot define a function with a name of these: `elabProgram`
rejects a name that starts with `__safecc_fp_`, and the fragment has no
such identifier (`implName`).

### `ldDef` in the program

A program that mentions `long double`, or uses one of its functions, needs
the structure for it, before its other types. `elabUnits` adds it to the
finished program where it is needed (`Fp.withLd`), so that every program has
it (`elabUnits_ldOk`). Before, the elaborator noted in its state whether the
source names the type, `elabProgram` checked the result, and an internal
error was possible in principle. The functions that a program uses are read
off the finished program too (`Fp.fpUses`). So neither a type name nor a call
of a function changes the elaborator's state.

### `long double`

A value of the type in the core is the 16 bytes of its encoding (`Value.agg`):
the interpreter loads and stores them, also before `coreProgram` replaces the
type by the structure. So the memories of the two runs are the same here too,
and the relation of the values is a function (`fltVal`). What is particular:

- *Constants.* The core language has no constant of a structure type. A
  constant is the call of `mk128`, which leaves dead objects behind like any
  other operation. So the semantics has a constant as an operation,
  `FOp.ldc`, with a storage: its value is the encoding, whatever the storage.
  A zero that an initializer list leaves out is one too (`lzeroRun`). An
  operation on constants that is computed at translation and has a `long
  double` as its value, as the conversion of `1` in `x + 1`, uses the storage
  of the constant (`cstStore`).
- *What is computed at translation.* Nothing that has an operand of type
  `long double`: `1.0L / 3` divides when the program runs. The initializers of
  objects with static storage duration are the exception, below.
- *Bytes.* A `long double` is copied by its bytes, and these keep what they
  are of. A `float` or `double` is copied as a number. So reading a `long
  double` of which a byte is one of a pointer (by a union, or `memcpy`) is
  undefined in the semantics (`decodeFlt`), though the number is defined for a
  `double`. C17 makes it so only for a trap representation (§6.2.6.1p5):
  that defines too little.

Rejected: a constant expression of structure type in the core language. It is
one more form of expression in the interpreter and every pass of the compiler,
and in their proofs, for the cost of a call. Also rejected: an object with
static storage duration for each constant, as for string literals. The
semantics would have to list the constants that the elaborator makes, the
converted ones too.

### Initializers of objects with static storage duration

These are computed at translation (§6.6p2, §6.7.9p4), on both sides by one
function: `trCst` gives the value of an expression that is built from
constants, of type `long double` too (`fcValG`), converted to the type of the
object. The elaborator writes the items of that value (`Leaf.cst`,
`cstItems`; a `long double` is two integers), the semantics evaluates the
expression in a scope whose operations use no storage (`PEnv.trAt`), and
`fcValG_run` proves that this gives the same value. Another initializer, as an
address constant, is folded as before. The enumeration constants in scope are
the elaborator's on one side (`Elab.St.ecs`) and those of `σ` on the other
(`PEnv.ecs`); `fcValG_ecs` proves that this makes no difference for an
expression of the fragment.

An expression that a program evaluates when it runs has no need for them:
there `N * 1.5`, with `N` an enumeration constant, is a call like any other
operation, on both sides. So `fcVal`, which decides what the elaborator folds,
needs no scope.

### The safe profile

The functions are in the safe profile, so that the theorem of the profile
holds for the programs that use them
(`07-safe-profile.md`, stages 31 and 36). `unpack`, and for `long double` `unpackq`,
`shlq`, `shrq` and `mulw`, check that their pointers are not
null for that, in every program. The conversions to
integer types divide by zero where the type does not have the value
(`Elab.arithConvC`, `Front.Fp.fp_checked`, `Front.Fp.fp_checked128`), in every program too: the behaviour
is undefined there, so the plain compiler is free to, and there is one set of
functions and one proof. It costs a test of the sign, a comparison and a
division in each conversion, in two more calls. The limits for a `long double` are
encodings of 128 bits, which the functions take in words (`limArgsQ`).

## What the fragment will cover

In this order, one commit per proved step:

1. `float` and `double`: objects, members, arrays, parameters and
   results; constants; load, store, assignment and argument conversion;
   the operators above, conditions, compound assignment, `++` and `--`,
   casts.
2. Initializers of objects with static storage duration (§6.6p8).
3. `long double`.

Left out: complex types (`__STDC_NO_COMPLEX__`), `<fenv.h>` and
floating-point exceptions (not in a freestanding implementation, §4p6),
and `volatile` floating objects.

## State

| Step | State |
|------|-------|
| Core interpreter: floating objects | done |
| `coreProgram` preserves the run (`Fp.Map`) | done |
| `ldDef` in every program that needs it (`elabUnits_ldOk`) | done |
| End-to-end theorem for the program of `elabProgram` | done |
| The theorem for the program of the driver (`driver_compile_exit_init`) | done |
| The functions in front at start-up (`linkedUnit_runStaticM`) | done |
| `SV.flt`: objects, constants, loads, stores, assignment, parameters, results, initializers, where no conversion is needed | done |
| The operations with their storage, and the calls that compute them (`fpRun`, `call_fpRun`) | done |
| The operators, comparisons, conditions, casts and conversions as if by assignment (`qty`, `qrun`), with the storage of the program in the end-to-end theorem | done |
| Constant expressions computed at translation (`fcVal`, `trCst`), in static initializers too | done for constants with the unary, arithmetic, bitwise and logical operators, the comparisons, `?:`, `sizeof` of and casts to arithmetic types named by keywords; in static initializers also enumeration constants and `long double`, and the operand of the outermost casts may be such an expression, so that these may use typedef names |
| Compound assignment, `++` and `--`, prefix and postfix, in the three types | done, but where both the lvalue and the right operand have a call or an assignment, for a bit-field, and for a volatile floating object |
| Floating constants as operands of casts in integer constant expressions (§6.6p6, `fltImm`) | done, but for a `long double` |
| In a static initializer that has a floating operation: `sizeof` of an expression, and a cast in an operand to a type that a typedef name names | open |
| `long double`: objects, members, elements, parameters, results, constants, operators, conditions, casts, conversions as if by assignment, initializers, automatic and static | done |
| Arguments of type `long double` for `...` | open: they are kept in an array with one element of 8 bytes for each argument, which `Ast.nameUnit` declares before the types are known (`Ast.argsDecl`); a `long double` takes two, aligned to 16 bytes, so the array and the place of each argument would depend on the types |
