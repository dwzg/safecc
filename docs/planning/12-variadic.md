# Functions with a variable number of arguments in the proved fragment

Status (2026-12-23): calls and definitions of such functions, `va_start`,
`va_arg`, `va_copy`, `va_end` and `va_list` as a type like any other are in
the fragment; since 2027-01-02 also for arguments of more than eight bytes. The last section says
what is left out.

The compiler could do this before; the surface semantics
(`safecc/Front/Sem`) gave these programs no meaning, so the end-to-end
theorems said nothing about them. This note says what the semantics says
now, what the elaborator does, how the two are related, and which undefined
behaviour the semantics does not find.

## What the standard says

* A parameter type list that ends in `, ...` gives no information about the
  number and types of the parameters after the comma (§6.7.6.3p9). At least
  one parameter comes before it (§6.7.6p1). The function type is not
  compatible with one without the ellipsis (§6.7.6.3p15).
* In a call, the arguments after the last declared parameter get the default
  argument promotions (§6.5.2.2p7): the integer promotions, and `float`
  becomes `double` (§6.5.2.2p6). No other conversion is done, and the number
  and types are not compared with those of the definition (§6.5.2.2p8). All
  arguments are evaluated before the call, unsequenced (§6.5.2.2p10).
* The arguments are reached through `<stdarg.h>` (§7.16). `va_list` is "a
  complete object type suitable for holding information needed by the
  macros" (§7.16p3). `va_start` makes the first argument after the named
  ones the next one (§7.16.1.4p3); `va_arg(ap, T)` has the type and the value
  of the next argument and steps to the one after it (§7.16.1.1p2, p3);
  `va_copy` makes a second list in the same state (§7.16.1.2p2); `va_end`
  ends the use of a list (§7.16.1.3p2).

How the arguments get to the function, and what a `va_list` is, the
implementation decides. A semantics on which a proof about an implementation
rests has to say it too, since the program can see some of it (a `va_list`
has a size and an address, and its representation can be read).

### What is undefined

| Behaviour | Clause | In the semantics |
|---|---|---|
| A call of a function defined with an ellipsis through an expression of a type without one, or the reverse, or with other parameters | §6.5.2.2p6, p9 | undefined: the function types differ (`callVia`, `LProg.sigs`) |
| `va_arg` with no next argument | §7.16.1.1p2 | undefined: the list points past the object, and it is moved further (§6.5.6p8) or read; with no trailing argument it is a null pointer |
| `va_arg` with a type not compatible with that of the argument | §7.16.1.1p2 | undefined where the bytes read are not all written (`long` for an `int` on RV64) or are no value of the type; **not found** where they are (`int` for a `long`): the value is that of the bytes |
| The exceptions: a signed type and its unsigned type where the value is in both, and `void *` and a pointer to a character type | §7.16.1.1p2 | defined, with the value the standard gives |
| `va_arg` on a list that was never started or copied | §7.16.1.1p2 | undefined: an indeterminate object is read |
| A list used after `va_end` | §7.16.1.3p2 | **not found**: the list keeps its value |
| A list used by the caller after a function it was passed to used `va_arg` on it | §7.16p3 | **not found**: the caller's list keeps its value, as the called function had a copy |
| A list used after the function that started it returned | §7.16.1.3p2 | **not found** while the block with the call lives; undefined after it (§6.2.4p2) |
| No `va_end`, or a second `va_start` without one | §7.16.1p1, §7.16.1.4p4 | **not found** |
| `va_start` whose second operand is not the last parameter, or is of a `register`, array, function or small type | §7.16.1.4p4 | **not found**: the operand is not used |

"Not found" means that the semantics gives the program the meaning it has in
this implementation, which undefined behaviour permits (§3.4.3p2). The
theorems are of the form "if the source, in the semantics, returns `v`, so
does the executable". A meaning where the standard has none makes them say
more, not less. What matters is the other direction: for a program whose
behaviour the standard defines, the semantics must give that behaviour. That
is so, and is what a review should check.

The type of the arguments is not in the memory of the semantics, as there is
no rule about effective types (§6.5p7) either; that is why `va_arg` with
another type is found by the bytes only.

## What the semantics says

1. **The type.** The type of a function with an ellipsis has one more
   parameter than the declaration names, of the type `argsTy`
   (`lellipsis`, used by `lprotoDecl` for declarations and by `lparamsV` for
   definitions). `argsTy` is a pointer to `void` with the qualifier
   `restrict`, which the compiler gives no type of the source (it drops the
   qualifier, which §6.7.3.1p6 allows). So no function type a program can write
   otherwise is that type, and the rules on compatible types need no change.
2. **The call.** The arguments after the named ones are one argument,
   `Ast.Expr.trailing x as`, for that parameter (`qtyArgs`). `as` are the
   expressions of the source and `x` is an object of the calling function
   that keeps their values: an array of `unsigned long long` with an element
   for each, or where one may be wider an array of `long double` that has room for all (below). `qrunTrail` evaluates them from left to right, after the named
   ones, converts each to its promoted type (`argPromote`), and stores it as
   an object of that type in its element (`slotRun`). The evaluations are
   unsequenced, so their accesses must not clash with each other
   (`qtrailCons`) nor with those of the named arguments (`qargsCons`). The
   value is the pointer to `x`; without such arguments, a null pointer.
3. **The definition.** The parameter `Elab.argsName` holds that pointer. It
   is an object like the other parameters (§6.9.1p9, p10).
4. **`va_start`.** The header gives `ap` the value of the reserved name
   `__safecc_va_start` (§7.1.3). In a function with an ellipsis its value is
   that pointer, as a pointer to `unsigned long long` (`vaStartRun`).
5. **`va_arg`, `va_copy`, `va_end`, `va_list`.** These are not special.
   `va_list` is a typedef name of `unsigned long long *`, and the macros of
   the header are expressions with assignments, pointer arithmetic and casts
   that the fragment had already: `va_arg(ap, T)` moves `ap` by the elements
   a `T` takes and reads a `T` where it pointed; `va_copy` is an assignment;
   `va_end(ap)` reads `ap`. The theorem is about the translation unit after
   preprocessing, so the text of the header is part of the program it speaks
   about. So a `va_list` may be a parameter, a member, copied, or reached
   through a pointer, with no rule of its own.

That an argument is found again where it was stored rests on points 2 and 5:
each argument is stored in the element after those of the one before it, or in the next even one if
its type is aligned to 16 bytes (`Elab.slotPos`, `Elab.slotEnd`), and `va_arg` moves the list in the same way. A signed and an
unsigned type of the same rank have the same size and the same
representation of the values in both (§6.2.5p9), and so have all pointers to
objects here, which gives the exceptions of §7.16.1.1p2.

### Where the object is

The object `x` is declared by `Ast.nameUnit`, which already declares the
objects of compound literals and of the values of calls: in the innermost
enclosing block, before the item with the call. The elaborator and the
semantics are given the same unit, with these declarations. It is a rewriting
of the source that is argued and not proved, as for compound literals: it
adds a declaration of a name that no program can write, and puts the
arguments of the call under one node, without changing their order or number.

It is done for a call that names a function which the unit declares with an
ellipsis, and where the calling function does not declare the name again; and,
since 2027-01-01, for a call through a pointer to such a function (`Rets.more`):
an object, an element of an array, a member, or what a cast gives. The rewriting
knows a member by its name only. Where two structures have members of one name that
point to functions, with an ellipsis and without or with other numbers of parameters,
the call keeps its arguments, and has no meaning in the semantics.

### How large it is

An argument may be wider than eight bytes: a `long double`, a structure or a union. The rewriting
does not know types, but it knows the declarations in scope (`Rets`), and from
their specifiers and the number of derivations which expressions may have such a type
(`Rets.wide`). For these the size of the array is a constant expression with `sizeof`
of a type name, or of an lvalue that has the type of the argument and no side
effects (`Rets.wideSize`): for `*p++` it is `sizeof(*p)`. The array has `long double` as its
element type, which is aligned to 16 bytes, as `_Alignas` in a block is outside the fragment. What is
computed here is not trusted to be enough: the semantics and the elaborator both check that the arguments, by their types, fit
(`Elab.slotsFit`). Where they do not, the semantics gives the program no meaning and the
elaborator takes an object of its own.

## What the elaborator does

* The core language has no variable number of arguments, and the back end
  passes eight in registers. A function with an ellipsis and at most seven
  named parameters is a core function with one more, of the type `argsTy`.
  Its last argument is the address of an array of 8-byte slots.
* `Ast.Expr.trailing` becomes assignments to the slots, one after the other,
  joined by commas, and then the address (`argStores`). Where the arguments
  do not fit in the array, the elaborator allocates another object of the right size
  (`placeArgs`), as it does for the calls `nameUnit` leaves alone.
* `Ast.packUnit` leaves at most seven named parameters, the last of them a structure
  with the others, where it can (since 2027-01-02). The structure stands before the
  arguments for the ellipsis, which stay as they are.
* Another function with more than eight core parameters keeps the older scheme
  (`blockPtr`): the parameters after the seventh are in the block too.

Before this change the arguments after the named ones were evaluated before
the named ones; now all are evaluated from left to right. Both are orders
§6.5.2.2p10 allows.

A parameter type list of `void` and an ellipsis violates a constraint
(§6.7.6.3p10); the elaborator accepted it and now rejects it.

The macros `va_start`, `va_copy` and `va_end` of the header are now plain
casts to `void`, as the statements of the fragment have them.

The convention is safecc's own and not that of the psABI, so a function with
an ellipsis can be called only by code that safecc compiled.

## How they are related

The memory of the semantics and that of the core program are the same, so
the object `x` and the parameter `.args` are in both, at the same place. The
new proofs are:

* `elab_trailing` (`safecc.Front.Sem.ElabTrailing`): the core expression for
  the arguments evaluates as `qrun` says, by induction on them, from the
  proof that the elaborator is correct on a store of an initializer
  (`elabStore_ok`).
* `elabExpr_vaStart`, `QR.vaStart` (`ElabPEffBase`): the value of
  `va_start`.
* `callForm_eq`, `qtyArgs_callForm`: a call of the fragment reaches the
  elaborator's case for a fixed number of arguments, so that `elabExpr_call`
  and all that follows it holds as before.
* `elabDeclarator_fun`, `elabDeclarator_proto`: the declarators with an
  ellipsis.

`safecc_tests/Sem.lean` computes what some programs return by the surface
semantics alone (`surfCall`), through the macros of the header, and compares
it with the core program: lists that are copied, passed on, reached through a
pointer, the exceptions of §7.16.1.1p2, and the undefined cases above.

The end-to-end theorems (`driver_compile_exit_init`,
`driver_compile_exit_fp`, `driver_compile_exit_wide`) have the statements
they had; the units they speak of are more.

## What is left out

* An argument of more than eight bytes whose size the rewriting cannot write down: `g()->m`, where `g` returns a
  pointer, or a structure without a tag and a typedef name that a call returns.
* Calls through what another call returns, or `?:` gives, a pointer to a function
  with an ellipsis, and through members whose name does not say the type (above).
* Functions that return a pointer to a function and have an ellipsis.
* More than seven named parameters before the ellipsis, where `Ast.packUnit` leaves them: in
  a function that another unit can call or whose name is used for a pointer, where an
  argument for one of the last parameters has a store in it, or where the addresses of too many are taken.
* Calls in the initializer of an object with static storage duration, which
  no constant expression has, and in a declaration `nameD` leaves alone
  (several of them: a type defined in the initializer).
* The safe profile (item 9 of the open work).
