# The safe profile

Status: in use. All stages below are done and proved, but for what each section names as
left out. The short list of what the profile accepts is in
[the status page](../status.md#the-safe-profile); what comes next is in
[the open-work list](08-open-work.md).

This note covers the check, its theorem against the checked semantics of C, what follows
for the compiler with run-time checks, the bound on memory, and the driver
(`safecc --safe`, `--bounded`, `--profile`, `--run --safe`). [What it is](#what-it-is) is
the part to read first. After that there is a section for each stage, in the order in which
they were needed:

| Stage | Subject |
|---|---|
| 1 to 9 | [Programs of integer objects, arrays, structures, pointer parameters and structure values](#stages-1-to-9-programs-of-integer-objects-arrays-structures-pointer-parameters-and-structure-values) |
| 4 | [Checked indices](#checked-indices-stage-4) |
| 10 | [A bound on memory](#a-bound-on-memory-stage-10) |
| 11 | [Counted pointers](#counted-pointers-stage-11) |
| 13 | [Device registers](#device-registers-stage-13) |
| 14 | [Loops that fill arrays](#loops-that-fill-arrays-stage-14) |
| 15 | [goto](#goto-stage-15) |
| 16 | [Unions](#unions-stage-16) |
| 17 | [Null pointers](#null-pointers-stage-17) |
| 18 | [Equality of pointers](#equality-of-pointers-stage-18) |
| 19 | [Pointers of a function](#pointers-of-a-function-stage-19) |
| 20 | [Out-parameters](#out-parameters-stage-20) |
| 21 | [Out-parameters passed on](#out-parameters-passed-on-stage-21) |
| 22 | [Counted pointers moved by a constant](#counted-pointers-moved-by-a-constant-stage-22) |
| 23 | [Pointers to objects of static storage duration](#pointers-to-objects-of-static-storage-duration-stage-23) |
| 24 | [Pointers compared with addresses](#pointers-compared-with-addresses-stage-24) |
| 25 | [Pointers returned](#pointers-returned-stage-25) |
| 26 | [No unsequenced side effects](#no-unsequenced-side-effects-stage-26) |
| 27 | [Returned pointers passed and compared](#returned-pointers-passed-and-compared-stage-27) |
| 28 | [Function pointer parameters](#function-pointer-parameters-stage-28) |
| 29 | [Pointers to objects of the function](#pointers-to-objects-of-the-function-stage-29) |
| 30 | [Pointers of static storage duration](#pointers-of-static-storage-duration-stage-30) |
| 31 | [Floating types](#floating-types-stage-31) |
| 32 | [From the source to the checked program](#from-the-source-to-the-checked-program-stage-32) |
| 33 | [Bit-fields through pointers and subscripts](#bit-fields-through-pointers-and-subscripts-stage-33) |
| 34 | [Arrays from an element on, and one past the end](#arrays-from-an-element-on-and-one-past-the-end-stage-34) |
| 35 | [Pointers that move](#pointers-that-move-stage-35) |
| 36 | [`long double`](#long-double-stage-36) |
| 37 | [The gaps of stage 35](#the-gaps-of-stage-35-stage-37) |
| 38 | [Pointers in objects](#pointers-in-objects-stage-38) |
| 39 | [Counts for pointer parameters](#counts-for-pointer-parameters-stage-39) |

## What it is

`compile_correct` and `compileChecked_correct` have a hypothesis on the
behaviour of the C program: it does not fail. For the plain compiler that
excludes every undefined behaviour; for the compiler with run-time checks
(`04-compiler.md`, "Run-time checks") every one except that of the
arithmetic operators, which ends the program with status 134. Whoever
uses the theorems has to establish the hypothesis, and for C that is the
hard part.

The safe profile removes it. It is a subset of C, decided by a check on
the core program (`safecc.Safe.check`), with this theorem
(`safecc.Safe.checked_fault`):

> A program the check accepts fails in the checked semantics only by
> running out of memory.

So for a program in the profile, compiled with the run-time checks, the
theorem of the compiler holds with one assumption on the execution left:
it does not run out of memory (`safecc.Safe.compileSafe_correct`). The
executable does not fail; it ends, runs forever, and accesses devices
exactly as the C program does in the checked semantics; and where an
arithmetic operator is undefined it ends with status 134.

Running out of memory (§5.2.4.1) is the room for objects and for the
frames of calls (`Platform.frameRoom`). A program in the profile may
recurse without bound, so for the profile alone it stays a hypothesis.
A program whose functions do not call each other in a cycle has a bound
on the memory it takes, computed from the program and the frames of its
compiled code (`safecc.Safe.memBound`). If the layout has room for it,
the last hypothesis goes (`safecc.Safe.compileBounded_correct`):

> For a program the check accepts and whose bound on memory the layout
> has room for, the executable does not fail; it ends, runs forever, and
> accesses devices exactly as the C program does in the checked
> semantics.

"A bound on memory" below has the bound and its proof.

## Stages 1 to 9: programs of integer objects, arrays, structures, pointer parameters and structure values

- **In the profile.**
  - Functions with parameters and a return type that are integer types
    (every kind, `_Bool` included) or, for the return type, `void`;
    calls of them by name, recursion included. Since stage 8 a parameter
    may also be a pointer to an object, and since stage 9 a parameter
    and the return type may be a structure (below).
  - Objects of automatic storage duration of integer types.
  - Objects of static storage duration of integer types (stage 2):
    file-scope objects and `static` objects of functions, without an
    initialiser (§6.7.9p10: zero) or with one.
  - Arrays of integers of static storage duration (stage 4), with or
    without initialisers, subscripted by name with a checked index
    (below): `a[i]` read, assigned, compound-assigned, incremented and
    decremented.
  - `const` objects of static storage duration of these types (stage 5,
    §6.7.3p6), tables and strings in arrays of a character type among
    them: they are read and never assigned.
  - Arrays of integers of automatic storage duration (stage 6, §6.2.4p6),
    subscripted like the others, with an initialiser (§6.7.9p19 and p21:
    the elements it leaves out are zero) or without one.
  - Aggregates (stage 7, §6.2.5p21): arrays of arrays (§6.5.2.1p3),
    structures (§6.7.2.1) whose members are integers, arrays or
    structures, and arrays of structures, of either storage duration,
    `const` or not. An integer object of one is named by members and
    subscripts from the aggregate's name, `r.at.x`, `m[i][j]`,
    `recs[i].v[j + 1]`, with every index checked for its own array, and
    read, assigned, compound-assigned, incremented and decremented.
    Bit-fields (§6.7.2.1p10), which the front end keeps as bits of
    members of character type, come with that.
  - An integer object of an aggregate of automatic storage duration is
    read once it has been assigned: by an initialiser, or by an
    assignment to it where every index is a constant, or one whose value
    the check knows, as in a loop it follows iteration by iteration
    (stage 14, below). Where it does not know an index of the read or of
    the assignment, the read needs the whole aggregate assigned.
  - Pointers to objects as parameters (stage 8, §6.7.6.1, §6.9.1p10):
    `T *p` and `const T *p`, where `T` is an integer type or an aggregate
    of the profile. In the function, `*p` is the object (§6.5.3.2p4),
    and `p->m`, `p->a[i]`, `p->r.v[i]` name integer objects of it like a
    path from an aggregate's name (§6.5.2.3p4), to read, assign,
    compound-assign, increment and decrement; through a `const T *`,
    to read. An argument for such a parameter is the address of an
    object, of a member or of an element, `&x`, `&st`, `&st.m`,
    `&a[i]`, `&p->m` (§6.5.3.2p3), or a pointer parameter of the calling
    function, `p`; a conversion that adds `const` may stand around it
    (§6.3.2.3p2). A pointer of the profile always points to an object
    that is assigned as a whole and that lives longer than the call, so
    the function reads and assigns through it without a check at run
    time. Two parameters may point to one object. Since stage 11 an
    argument may also be an array, `a`, `st.v`, `m[i]`, `p->v`, which is
    converted to the pointer to its first element (§6.3.2.1p3).
  - Counted pointers (stage 11, below): a parameter declared
    `T *__counted_by(n) p` points to the first of `n` elements, and
    `p[i]` names an element like a subscript of an array, with the index
    checked against `n`.
  - Structures as values (stage 9): a structure of the profile is
    assigned as a whole, `a = b`, `t[i] = a`, `*p = a`, `q->m = f(x)`
    (§6.5.16.1p1, p2); it is passed to a function, whose parameter is an
    object of its own (§6.5.2.2p4, §6.9.1p10), and returned
    (§6.8.6.4p3); a conditional expression and a comma expression may
    have such a value; and `f(x).m` is a member of the value of a call
    (§6.5.2.3p3). The value of a structure is read where every integer
    object of it is assigned (§6.3.2.1p2): after an assignment to it as
    a whole, or after assignments to each of them on every path. What
    the padding holds does not matter (§6.2.6.1p6).
  - 64-bit integers on RV32, with that (below).
  - Every arithmetic, bitwise, relational, equality and logical operator,
    the conditional operator and the comma operator; integer
    conversions; simple and compound assignment, increment and
    decrement, to a variable.
  - `if`, `while`, `do`, `for`, `break`, `continue`, `return`, blocks
    with declarations.
  - `switch` (stage 3), with its labels in the compound statement that
    is its body or in a compound statement of that one; fall through,
    `break`, and `continue` to an enclosing loop. No named label in its
    body.
  - `goto` (stage 15), forwards and backwards, out of and into loops,
    blocks and the branches of an `if` (below).
  - Unions (stage 16) whose members overlap only where they have integer
    objects of one size (below), as objects, members and elements, and
    through pointer parameters; not as values.
  - Null pointers (stage 17): a pointer parameter may be a null pointer,
    is compared with one and is a condition, and `*p` is checked
    (below).
  - Pointers compared with each other by `==` and `!=` (stage 18,
    below).
  - Objects of pointer type of a function, declared in a block or
    parameters, assigned by a statement a pointer the function holds or
    a null pointer (stage 19, below).
  - `float` and `double` wherever an integer type may stand (stage 31,
    below).
- **Not in it yet.** Pointers to objects of the function itself
  (`int *p = &x;` with `x` an object of the function), objects of static
  storage duration of pointer type, members that are pointers, pointers
  that are returned, pointers assigned inside an expression or declared
  with `__counted_by` and assigned, pointers compared by `<` and the
  like, or with the address of an object,
  converted to another type or to an integer, pointer arithmetic, subscripts of pointers that are not declared with
  `__counted_by`, pointers to pointers (an array is not converted to a
  pointer except in a subscript of it or as an argument);
  unions as values (read, assigned, passed or returned as a whole),
  unions whose members overlap in part or have a `_Bool`, structures with
  members that are pointers,
  `volatile` objects (device registers are in it: stage 13), labels of a `switch` inside a loop or a
  selection statement of its body, named labels in the body of a
  `switch`, `goto` out of a loop the check follows iteration by
  iteration (that loop is then checked as any other: stage 14), calls through pointers, variadic
  functions. On RV32, a 64-bit integer as an index, and a compound
  assignment, an increment or a decrement of a 64-bit integer that is
  named by an expression with a call or an assignment in it (below).
- **What the check excludes**, besides the constructs above:
  - reading an object before it is assigned (§6.3.2.1p2, §6.7.9p10):
    a flow analysis on the scopes, which records for each variable in
    scope whether every path has assigned it (`Scope`, `Flow`, `Out`).
    Two paths that join keep what both have assigned; a loop body has to
    keep the scope its condition starts with. A `switch` is checked once
    from each of its labels, as the semantics enters it (`chkJump`), and
    once past its body if it has no `default`; a block entered at a label
    has its objects unassigned (§6.8.4.2p7). What every way out has
    assigned is assigned after it.
  - `case` constants outside the type of the controlling expression
    (§6.8.4.2p5), which the core program would give no meaning.
  - using the value of a call that reached the closing brace of its
    function (§6.9.1p12): a function that may complete normally has to
    return `void`, or be `main` (§5.1.2.2.3).
  - function definitions that share a name (§6.9p3), objects of static
    storage duration that share one (§6.9p5), parameters that share a
    name (§6.9.1p6), and a `main` that is not `int main(void)`
    (§5.1.2.2.1).
  - an initialiser of an object of static storage duration that is not
    one integer for the whole object, or for a whole integer object of
    an aggregate (§6.7.9p11), as the core program has it.
  - a subscript of an array whose index is not checked (below), and any
    other use of an array or of a structure.
  - reading an integer object of an aggregate of automatic storage
    duration before it is assigned. The check knows the ones assigned
    at offsets it knows (`Var.done`): constant ones, and those of a loop
    it follows (stage 14). Another array that is read needs an
    initialiser (`int a[8] = {0};`).
  - an assignment to a `const` object of static storage duration or to
    an integer object of one (§6.5.16p2, §6.7.3p6). Start-up makes these objects
    read-only, and a store into one would fail.
  - passing the address of an object that is not assigned as a whole
    where the function is called (`Scope.rootsOk`): the function would
    read an indeterminate value through the pointer (§6.3.2.1p2). So an
    object a function is to fill needs an initialiser first
    (`int r = 0; f(&r);`). The check looks at the object after all
    arguments have been evaluated, which is where the call happens
    (§6.5.2.2p10).
  - a conversion of an argument that takes `const` away from the type
    pointed to (§6.3.2.3p2): the function could assign an object
    defined `const` (§6.7.3p6). The check also excludes this where the
    core program has no such conversion: the address of a `const` object
    of static storage duration, a pointer to a `const` type, or the
    address of a part of what such a pointer points to, for a parameter
    that points to a type that is not `const`.
  - passing a pointer for a parameter that points to another type
    (§6.5p7).
  - an assignment to a parameter that says how many elements another
    points to (`__counted_by`), and its address: the count is what it
    was when the function was called, as long as the function runs.
  - passing a pointer for more elements than the check knows it to
    point to: the address of one object, or a pointer that is not
    counted, for a count that is not a constant below 2.

  The elaborator has checked types before (§6.5 constraints); the check
  of the profile repeats what the proof needs on the core program, so
  the elaborator is not trusted for it.
- **What it does not exclude**: the undefined behaviour of the
  arithmetic operators. Those are the run-time checks' part.
- **`restrict`** (§6.7.3.1) has no meaning in this compiler: the front
  end drops it, as §6.7.3.1p6 permits a translator to, and nothing
  relies on it. Two pointer parameters may point to one object whether
  they are `restrict`-qualified or not, and the program behaves as the
  one without the qualifier.

## 64-bit integers on RV32

On RV32 the front end makes a 64-bit integer a pair of words before the
compiler sees it (`Front.Wide`): a structure of two `unsigned`, and each
operation on it a call of a function that takes and returns such
structures. The check is on the program the compiler takes, so these
programs came into the profile with structures as values, and the
theorem is about them as it is about any program: the functions on pairs
of words are C functions of the program, checked like the others.

Three things in `Front.Wide` are as they are for the profile:

- The functions for division pass the address of the object the
  remainder goes to; they assign it first, since the profile passes the
  addresses of assigned objects only.
- A compound assignment, an increment or a decrement evaluates its left
  operand once (§6.5.16.2p3). For 64 bits the front end kept a pointer to
  the object in a temporary, which the profile does not have. Where
  evaluating the left operand changes nothing (names, members, elements
  with indices free of calls and assignments, objects pointers point
  to), it is now evaluated twice instead, once where the object is read
  and once where it is stored, both after the right operand; where that
  may change something, the integers that the left operand loads are kept
  in temporaries first. The pointer remains for the other left operands,
  and for one that loads a pointer where the right operand may change
  something; those are outside the profile.
- The operations that are undefined for some operands (§6.5p5, §6.5.5p5,
  §6.5.7p3) call a function that divides by zero where they are, as
  before: the checked semantics ends the program there.

An index of a 64-bit type is checked in 64 bits, by calls. The check of
the profile does not take these for a checked index, so such a subscript was
outside the profile on RV32 until the check ran before the lowering
(11-wide.md).

## A bound on memory (stage 10)

Memory is asked for in two places of the semantics, both on entry, and
given back on exit:

- the objects of a block and the parameters of a call (§6.2.4p6,
  §6.9.1p10), which the stack oracle (`Placement.stack`) puts below the
  lowest live object. An object of `s` bytes takes at most `max s 1 +
  16` bytes below the stack pointer: the byte the oracle leaves free
  above it, and the bytes to round its address down to a multiple of 16
  (`objCost`).
- the frame of a call (`Platform.frame`: the frame of the function's
  compiled code), counted against the room for frames
  (`Platform.frameRoom`).

The need of a computation is a pair: bytes of objects, bytes of frames
(`safecc.Safe.Room`).

- An expression needs the most a call in it needs (`needRv`): one call
  returns before the next starts (§6.5.2.2p10).
- A statement of several parts needs the most a part needs; a block
  needs its objects and what its body needs (`needS`). So two blocks one
  after the other need the more of the two, and a loop needs what one
  round needs.
- A call needs the parameters, the frame and what the body needs
  (`needFun`).
- The needs of the functions are computed in rounds (`needTab`): in
  each round a function gets its need if the functions it calls had
  theirs in the round before. After as many rounds as there are
  functions, a function has a need unless it is on a cycle of calls
  (§6.5.2.2p11) or calls a function that is, or calls through an
  expression other than a function's name.

`memBound` is the need of `main`, if there is one and the memory at
start-up has room for it: that many bytes between the stack pointer and
the floor of the layout (`Layout.stackRoom`, 16 MiB by default, less
what the objects of static storage duration take), and that many of
`Layout.frameRoom` (16 MiB by default).

The theorem (`fineAll`) is about the interpreter and so about every
program, in the profile or not: started in a memory with room for what
it needs (`Room`), an evaluation does not stop with `outOfMemory`, and
when it completes, every live object was live before, at the same
address, and the frames are as they were (`Back`). By induction on the
fuel, for lvalues, expressions, argument lists, calls and statements at
once, for the needs of every round.

- Every primitive action except the four that start and end lifetimes
  and calls keeps where the objects are, which are live, and the frames,
  and does not run out of memory (`Calm`, by a tactic that goes through
  each action, as `Grows` does for the trace).
- With room for an object the oracle's place for it fits (`alloc_room`):
  it is above the floor and the first page, below every live object by
  more than a byte, and aligned, as the alignment of every type that has
  a need divides 16 (`declCost` checks it). The stack pointer goes down
  by at most the object's cost.
- When the lifetimes of the objects of a block or a call end, every
  object that is still live was live before the block or the call
  (`live_around`), so the stack pointer is not lower than it was
  (`sp_mono`), whichever way the block was left.

For the profile, a fault of the checked semantics is `outOfMemory` of
the interpreter's call of `main` (`checked_fault_call`), which a program
within its bound does not give (`checked_room`).

The bound is sound, not exact: it takes the cost of every object as if
its address had to be rounded by 15 bytes, the sum over the deepest
chain of calls whether or not the calls on it can happen together, and
the objects of every block whether or not the block is entered.

## Checked indices (stage 4)

A subscript `a[i]` outside the array is undefined (§6.5.2.1p2,
§6.5.6p8). In the profile it ends the program with status 134, as
undefined arithmetic does, and it does so *through* the arithmetic
checks: no new instruction, and the checked semantics is as it was.

- **The elaborator**, for the profile (`--safe`, `--profile`, `--run
  --safe`; `Front.Elab.guardIndex`), writes the index of an array of `n`
  elements as `((i << 0) + c) - c` in a signed type `T` with the largest
  value `max`, where `c = max - (n - 1)`. The shift is undefined for a
  negative `i` (§6.5.7p4), and the addition where `i + c > max`, that is
  `i > n - 1` (§6.5p5). The checked semantics ends the program at both;
  otherwise the value is `i`. `T` is `ptrdiff_t`, or `long long` for an
  index of a longer type; an unsigned index that `T` cannot represent
  becomes negative (§6.3.1.3p3, J.3.5), which the shift catches. An
  index that is a constant inside the array is left as it is: it needs no
  check. Without `--safe` the elaborator writes the index as before.
- **The check** accepts an array only as `a[g]`, where `a` names an array
  of integers and `g` has that shape with a bound below `n`, or is a
  constant from 0 to `n - 1` (`guardBound`). It does not trust the elaborator: a subscript that was
  not written this way is outside the profile.
- **The proof** (`safecc.Safe.Elem`): if the index has a value at all,
  the value is from 0 to `n - 1` (`guard_bound`, by inversion of the
  three operators); then the pointer to the element is formed within the
  array (`ptrAddVal_elem`), and the element is read and stored like an
  integer object. The invariant for an array (`HoldsA`) is one
  allocation of `n` times the element's size, each element holding an
  integer.

Since stage 7 the array of a subscript is any array on a path from an
aggregate's name: `m[i][j]` has two checked indices, each with the bound
of its own array, so `m[0][3]` for `int m[2][3]` ends the program
although the element lies inside `m` (§6.5.6p8, J.2). The proof is
`ptrAddVal_sub`, for the array at any offset of the object.

Since stage 8 the operand of `&` is checked the same way: `&a[i]` is
elaborated for the profile with a checked index, and the check takes it
as the address of an element only so. In C `&a[n]` is the pointer one
past the last element (§6.5.3.2p3, §6.5.6p8); a pointer of the profile
points to an object. Where `n` is a constant the check rejects the program,
or takes the pointer where nothing is accessed through it (stage 34);
otherwise the program ends with status 134.

The cost is three checked operations for each subscript. A cheaper
check, and leaving it out where the index is known to be in range, are
optimisations for later; they are the compiler's business and do not
touch the profile.

### Bit-fields whose structure an index finds

The bytes of a bit-field are stored one after the other, and the first store
may change what the lvalue reads: in `v[v[0].f].f = 257` the index. The
structure is determined once (§6.5.16p3, §6.5.16.2p3). Until 2026-12-23 the
lvalue was evaluated again for each byte, which was wrong for an index in the
bit-field's own bytes. After that the elaborator kept the integers it reads
from parts of objects, for the profile only. Since stage 33 the profile does
as the plain program: the address of the bit-field is kept in an object of the
elaborator. A bit-field of more than one byte that is read through a parameter
(`p->f`) is read without an object for the address, as the check of the pointer
has no effect (`Elab.guardFree`).

## Counted pointers (stage 11)

A pointer of the profile points to one object. A function that works on
an array of any length needs more: the pointer to the first element and
the number of elements. The profile takes the two as two parameters and
an annotation that ties them together:

```c
#include <safecc.h>
int sum(const int *__counted_by(n) p, int n);
```

`p` points to the first of `n` elements. The spelling is that of clang's
`-fbounds-safety`. The pointer is a pointer as before: the annotation
changes neither its type nor how it is passed, and the program means
what it means without it (`Fun.counts` records it for the check; the
semantics does not read it).

- **The language.** `__counted_by ( identifier )` is a keyword of safecc
  that stands among the qualifiers of a `*` (`Front.Grammar`,
  `type-qualifier`; an extension, §J.5, in the names §7.1.3p1 reserves).
  The elaborator takes it for the pointer a parameter is, where the
  identifier names a parameter of an integer type of the same function,
  declared before or after, and the pointer points to an object type.
  It rejects it anywhere else: on an object, a member, a return type, a
  pointer to a pointer. Declarations of one function agree on it or
  leave it out. A function with it has its parameters in registers and
  no variable number of them.
- **`<safecc.h>`** is built in and declares nothing for safecc, which
  defines `__safecc__`. `include/safecc.h` is the header for other
  compilers: there `__counted_by(n)` is a macro that expands to nothing,
  unless it is defined already (as it is for clang with
  `-fbounds-safety`), and the program is one of the standard.
- **In the function**, `p[i]` (which is `*(p + i)`, §6.5.2.1p2) names
  the element `i`, an integer or an aggregate of the profile, as a
  subscript of an array does; `p[i].m` and `p[i].v[j]` go on from it,
  and `&p[i]` is a pointer to one object. The index is checked against
  `n` as an index of an array is against its length (stage 4), through
  the arithmetic checks: the elaborator writes `((i << 0) + c) - c` in
  `ptrdiff_t`, where `c` is `max - (n - 1)` and `n` is read from the
  parameter (`Front.Elab.guardCount`). The program ends with status 134
  for a negative `i`, for `i` not less than `n`, and for an `n` that is
  not positive. `*p` and `p->m` are the object `p` points to, as for
  any pointer, without a check: a pointer of the profile always points
  to an object, also where it is passed for no elements (an array has
  at least one).
- **The count stays.** The function does not assign `n` and does not
  pass its address (the check, `Var.frozen`). So `n` is the count of the
  call at every subscript, and the check of the index needs no more
  than a read of it. A function that wants to count down copies it.
- **At a call**, the argument for a counted pointer has as many elements
  as the argument for its count says, after the conversion to the type
  of the count (§6.5.2.2p7). The elaborator sees the number of elements
  where the argument is
  - an array of `len` elements (`a`, `st.v`, `m[i]`, `p->v`, a string):
    the count is a constant from 0 to `len`, or it is checked to be one
    (`guardIndex` with `len + 1`);
  - a counted pointer of the calling function, `p`: the count is the
    very parameter that counts `p`, or it is checked to be from 0 to
    that (`guardCount`);
  - the address of one object, `&x`, `&a[i]`, `&p[i]`, or a pointer
    that is not counted: the count is a constant that is not more than
    1.

  A count that is checked and too large, or negative, ends the program
  with status 134 where the function is called, whether or not the
  function would have used the elements. What the count has been
  checked against is the number of elements of *that* array: the array
  of a member is not passed for the members after it (§6.5.6p8).
- **The check** does not trust the elaborator. It takes a subscript of a
  pointer only where the pointer is a parameter with a count and the
  index has the shape of the checked one, against that count
  (`cguard`); and an argument for a counted pointer only where it finds
  a bound on the argument for the count (`cbound`, `argNeeds`) that the
  argument for the pointer is good for (`Bound.fits`, `Bound.pass`,
  `Bound.one`). The count is of an integer type that is not longer than
  `ptrdiff_t`: on RV32 not `long long`.
- **Not yet.** A counted pointer is moved only by a constant and only
  as an argument (stage 22), and counted pointers that
  are not parameters (members, objects, return values), a count that is
  an expression, or the other annotations of `-fbounds-safety`
  (`__sized_by`, `__ended_by`).

The cost is that of a checked index and a read of the count for each
subscript, and nothing for a call with a constant count or with the
caller's own.

## Device registers (stage 13)

A program for a bare-metal platform talks to its devices through their
registers, which it reaches by volatile accesses through pointers made
from integers (C17 §6.3.2.3p5, §6.7.3p7). The platform says where its
devices are (`Platform.devices`, `--device`), and the accesses to them
are the observable behaviour (§5.1.2.3p6) that the theorem of the
compiler is about. The check takes the platform's devices as a
parameter: `check t prog (inDevice pf)`.

```c
struct uart { unsigned char thr, ier, fcr, lcr, mcr, lsr, msr, scr; };
#define UART ((volatile struct uart *)0x10000000)
static void put(unsigned char c) {
  while (!(UART->lsr & 0x20)) { }
  UART->thr = c;
}
```

- **The lvalues.** `*(volatile T *)A` with `A` an integer constant, and
  the members of a structure such an lvalue designates (`U->f`, which
  is `(*U).f`, §6.5.2.3p4). The check computes the address from the
  constant: the conversion is modulo the address space, and a member is
  at its offset, also modulo the address space (`devAddr`). The address
  0 is the null pointer and is not one (§6.3.2.3p3).
- **The access** is a read or a write of an integer type. It is in the
  profile if the platform has a device register there that accepts an
  access of that size (`inDevice`, `Platform.accepts`), at an address
  aligned for the type (§6.2.8p1). A read as `_Bool` is not: a register
  may hold another value than 0 or 1 (§6.2.6.1p5). The value written is
  an integer, converted to the type of the register (§6.5.16.1p2).
- **Why the pointer reaches the device.** A pointer made from an integer
  has the provenance of an exposed object that holds the address, and
  none otherwise (§6.3.2.3p5, TS 6010). A program of the profile never
  converts a pointer to an integer (§6.3.2.3p6), so no allocation is
  exposed (`Hid`, kept by every step: `Frame.hid`, `Upd.hid`, start-up)
  and the pointer has no provenance: an access through it goes to the
  device (`isDeviceAccess`). Without a device there, or misaligned, the
  access would be undefined; the check rejects it.
- **Not in it.** A subscript of such a pointer (`UART[5]`, pointer
  arithmetic on a pointer that points to no object is undefined in the
  semantics), a pointer object that holds such a pointer, volatile
  objects that are not device registers, and an access whose address
  the check cannot compute.
- **The driver.** `--profile`, `--run --safe`, `--safe` and `--bounded`
  take `--device`: the check allows accesses to those devices.
  `tests/Device` has programs in the profile, which the differential
  test also runs and compiles with `--safe` and, if bounded, with
  `--bounded`, under qemu-system on the `virt` machine; without the
  device the profile rejects them.

The theorems keep their form. The check accepts the program for a set of
accesses `dev` (`check t prog dev`), and a new hypothesis says the
platform has a device register for each of them (`dev a s → inDevice pf
a s`, with `o.pf` in `compileSafe_correct` and
`compileBounded_correct`). With `dev := inDevice pf` it holds by
`id`; with no accesses (`check t prog`, the default) it holds
trivially, and that is the theorem of before. The driver checks for the
devices of the layout, which are those of the executable's platform
(`compileChecked_inDevice`).

## Loops that fill arrays (stage 14)

An array of automatic storage duration is often assigned by a loop
before it is read (§6.2.4p6: its elements are indeterminate until then):

```c
int a[4];
for (int i = 0; i < 4; i++) a[i] = i;
return a[3];
```

The check follows such a loop iteration by iteration, as the semantics
runs it (§6.8.5.3p1), with the counter's value known in each
(`Check.loopFrom`, `Check.unroll`):

- **The loops it follows.** A `for` statement with a condition and a
  step, right after an assignment of its counter, `x = e0` (the
  declaration `int i = 0` of a `for` statement is this, in the core
  program). `e0` is a value the check computes (`Scope.eval`): an
  integer constant, a conversion, an arithmetic operator or a comparison
  of such values. The counter is an integer object of automatic storage
  duration that is not `const`, not a count of `__counted_by` and not
  yet frozen. The step is a compound assignment of a constant to the
  counter, `i++`, `i--`, `i += 2` (§6.5.2.4p2, §6.5.16.2p3), whose value
  the check computes like the operator (`stepVal`, with the conversion
  back to the counter's type, §6.3.1.3).
- **In each iteration** the counter is pinned (`Var.pin`): read-only to
  the body, with its value `K` known. The condition, evaluated with that
  value, is a value the check computes; if it is 0 the loop ends there
  (§6.8.5p4), otherwise the body is checked with the counter's value
  known, so `a[i]` is an element at a known offset and its assignment
  counts (`Scope.index`, `Var.done`). Then the step gives the next
  value, and the next iteration starts from the scope the body and its
  `continue`s leave. A `break` leaves the loop with its own scope,
  which joins the one the loop ends with. The body is checked as any
  statement: an `if` in it has both branches checked, even where the
  check knows the value of its condition, so a `continue` before an
  assignment means the assignment may not happen.
- **The budget.** At most `unrollMax` = 1024 iterations, nested loops
  each with their own. A loop that the check cannot follow this way (a
  condition it cannot compute, a body that assigns the counter or takes
  its address, more iterations) is checked as before: the generic check
  of a loop, which keeps the scope of its condition. So the check
  rejects nothing it accepted before.
- **The proof.** In an iteration the counter's allocation is hidden from
  the typing (`Typing.hide`): the invariant of frames keeps a hidden
  allocation as it is, calls included, so the counter still holds `K`
  after the body. The frozen clause of the invariant says what a frozen
  variable holds: its known value if it has one, its count otherwise
  (`Extra`). `sound_unroll` is by induction on the budget, with the
  induction on the fuel for the body.

The executable is the same: the check only knows more of the program.

## goto (stage 15)

A `goto` jumps to its label in the function (§6.8.6.1); the semantics
runs the statement around the label that catches the jump again from
the label (`Stmt.catches`, `execStmt` with a target). The check gives
each named label a scope, the entry of the label, and checks the
statement after the label from it:

- **Forward jumps.** The check meets the `goto`s before their label: it
  carries them, with the scope each arrives with, to the statements
  after them (`chkStmt`'s `P`), and the entry of the label is the meet of
  the scope where control reaches the label in order and those
  (`entryOf`). Code after a `goto` that nothing reaches but the label
  is checked from the scopes of the jumps alone.
- **Backward jumps.** A `goto` after its label is recorded with its
  scope (`Out.gotos`) and goes outwards until a statement that has the
  label catches it (`Out.catch`): there it must bring at least the
  entry of the label (`labsOk`), as a loop's body must bring back at
  least the scope of its condition.
- **Blocks.** Leaving a block ends the lifetime of its objects
  (§6.2.4p6); a jump into a block from outside makes them anew,
  unassigned (§6.2.4p6, §6.8.6.1). A label in a block may be the target
  of such a jump only if its entry asks nothing of the block's objects
  (`Out.pop`); a jump past an initialiser then reads an unassigned
  object, and the check rejects it.
- **Limits.** No named label in the body of a `switch` (its jumps are
  `chkJump`'s); a loop the check follows iteration by iteration (stage
  14) has no `goto` out of it and no label, or the check takes it as
  any other. A `goto` to a label that is not in the function is an
  error of the front end (§6.8.6.1p1), and `chkFun` asks that none is
  left.
- **The proof.** `SoundAll` has a sixth part, `goto`: a statement entered
  at one of its labels with what the label asks ends as the check says
  (`sound_goto`, by cases on the statement as the semantics seeks the
  label). The handler at the end of each statement (`sound_catch`) uses
  it at the same fuel. `chk_labs` says the labels the check records are
  the statement's named labels.

The executable is the same: the compiler took `goto` before.

## Unions (stage 16)

The members of a union lie at its start and overlap (§6.7.2.1p16). A
store to a member writes the bytes of its integer objects, and a read of
another member reads its own from the bytes there (§6.5.2.3p3, footnote
95). The profile takes a union in which that read gives a value:

- **The type** (`Wf.union`, checked by `okUnion`). Every member is a type
  of the profile, at offset 0, inside the union and aligned for it. No
  member has an integer object of type `_Bool`, whose bytes may not be a
  value (§6.2.6.1p5). And an integer object of one member that starts
  inside another member is an integer object of that one too, at the
  same offset and of the same size: `union { int i; unsigned u; }`,
  `union { struct { int a, b; } s; int x; }` and
  `union { unsigned w[2]; int s[2]; }` are in the profile;
  `union { long long l; int i; }` and `union { int i; unsigned char c[4]; }`
  are not.
- **Overlap.** So two integer objects of an aggregate of the profile
  that overlap are at one offset, of one size, and either of one type
  or of two that are not `_Bool` (`Leaf.apart`, `KSame`). A store to one
  writes every byte of the other, and every pattern of those bytes is a
  value of either type (§6.2.6.2). The invariant of an aggregate
  (`HoldsG`) is unchanged: an integer object whose offset is marked
  assigned reads as a value; marking the offset of a store marks every
  integer object there, of whichever member (`decodeInt_ksame`).
- **The check.** `chkLv` takes a member of a union as one of a
  structure (§6.5.2.3p3), and the marks are by offset, so a member is
  read where a member at its offset was stored, as `v.x = 4; return
  v.s.a;`, and not where none was, as `v.x = 4; return v.s.b;`. An
  object of static storage duration of a union type is zero, which
  every member reads as a value (§6.7.9p10), and its initialiser
  initialises its first member.
- **Values.** A structure with a union in it is a value of the profile
  (stage 9): it is read as a whole where every integer object of every
  member is assigned, and its bytes are copied. A union itself is not
  read, assigned, passed or returned as a whole yet.

The executable is the same: the compiler took unions before.

## Null pointers (stage 17)

A pointer parameter of the profile points to an object or is a null
pointer (§6.3.2.3p3): `f(0)`, `f(NULL)` and `f(p)` with `p` a null
pointer are calls of the profile. The invariant of a pointer object says
so (`PointeeN`, `SlotP`), and so does the one of an argument (`ValOK`,
`PtrArg`).

- **Tests.** `p == 0`, `p != NULL`, `0 == p` (§6.5.9p3, p5, p6), and a
  pointer as a condition (`if (p)`, `while (p)`, `p && …`, `!p`:
  §6.8.4.1p2, §6.5.13p3, §6.5.3.3p5), which the elaborator writes as
  `p != 0` (`truth`). The check takes a comparison of a pointer the
  function holds with a null pointer constant, and its value is 1 where
  the pointer is null and 0 otherwise, or the other way round
  (`evalRv_ptrEqs`, stage 18): a pointer the profile holds is null or
  the address of an object, which is not 0.
- **Indirection.** `*p` where `p` is a null pointer is undefined
  (§6.5.3.2p4). The elaborator writes `*p` and `p->m` as
  `*(1 / (p != 0), p)` (`nullGuard`): the division is undefined where
  `p` is null (§6.5.5p5), and the checked semantics ends the program
  with status 134 there, as for any arithmetic that is undefined. The
  check accepts `*p` only in that form (`chkLv`), and the proof takes
  the value of the comma as the pointer, which is then not null
  (`evalRv_nullGuard`).
- **Counted pointers.** A pointer that may be null has no element: it is
  passed for a parameter declared with `__counted_by(n)` only where the
  count of the call is known to be 0 (`Bound.zero`, `Bound.pass`), and
  so is a null pointer constant; a counted pointer of the calling
  function is passed for its own count. A subscript of a counted
  pointer is checked against its count, which is then greater than 0, so
  a counted pointer is not null there.
- **The runtime of RV32.** The helpers for 64-bit division are C
  (`Front.Wide`), elaborated with the checks when the program is, so the
  pointer through which one returns the remainder is checked too.

The executable has one division more for each `*p` of `--safe`, as the
checked indices do (stage 4).

## Equality of pointers (stage 18)

Two pointers are compared by `==` and `!=` (§6.5.9p6): they are equal
where both are null, or both point to one object, or one points just
past an object and the other to the start of an object that follows it.
The profile takes such a comparison where each operand is a pointer the
function holds or a null pointer constant (`ptrOpd`, `ptrHeld`), as
`if (p != q)` in a function that swaps what two pointers point to, or
`dst == src` where one may be passed for both.

- **The semantics** compares the addresses (`Mem.ptrEq`) where neither
  pointer is to an object whose lifetime has ended, whose value is then
  indeterminate (§6.2.4p2). A pointer of the profile is null or points
  to an object allocated before the function's own, which is live
  (`PointeeN`, `LiveP`), so the comparison has a value, 1 or 0 (`int`,
  §6.5.9p3; `ptrEq_live`, `evalRv_ptrEqs`).
- **Not yet.** `<`, `<=`, `>`, `>=` of pointers are defined only for
  pointers into one object (§6.5.8p5), which the check does not know.
  A pointer is compared with the address of an object of static storage
  duration from stage 24, not yet with that of an object of the
  function (`p == &x`).

The executable is the same: the compiler took equality of pointers
before.

## Pointers of a function (stage 19)

A function has objects of pointer type of its own: declared in a block
(§6.2.4p6), as `const int *best = a;`, or its parameters, and it assigns
them (§6.5.16.1). The profile takes that where what is assigned is a
pointer the function holds or a null pointer, so a pointer of a function
points to an object made before the function was called, or is null,
whatever the function assigns:

- **The assignment** (`ptrSet`, `ptrSrc`). `p = e;` as an expression
  statement (§6.8.3), `p` an object of pointer type of the function not
  declared with `__counted_by`, and `e` a null pointer constant
  (§6.3.2.3p3) or a pointer of the function that has been assigned and
  points to an object of the type, maybe converted to a pointer to the
  `const` type (§6.3.2.3p2). A declaration with an initialiser is that
  assignment (§6.7.9p11). The address of an object of the function
  (`p = &x;`) is not in it: the check does not follow the lifetime of
  `x` (§6.2.4p2) yet. The address of an object of static storage
  duration is (stage 23).
- **Assigned before read.** A pointer of a block starts unassigned
  (§6.2.4p6) and is read where every path has assigned it, as an integer
  object is (`Var.obj`); where its declaration is reached again, as in
  the body of a loop, it is unassigned again (`.uninit`).
- **The proof.** The invariant of an object of pointer type is
  unchanged (`SlotP`: once assigned, null or a pointer to an object
  allocated before the function's own). What changes is what a
  computation leaves alone: no expression changes an object of pointer
  type (`Frame.ptr`), so an lvalue `p->m` keeps the object it starts from
  while the right operand of `=` is evaluated (`RootPtr.frame`); a
  statement may change the function's own (`FrameS`), and a call as a
  whole changes none of its caller's (`FrameS.toFrame`, `sound_call`).

The executable is the same: the compiler took pointers of a function
before.

## Out-parameters (stage 20)

A function may fill an object for its caller through a parameter of
pointer type, as `void get(int *p) { *p = 5; }` or `void init(struct s
*p)` that assigns every member: the caller passes the address of an
object it has not assigned yet (`int x; get(&x); return x;`) and reads
the object after the call. Reading an object before it is assigned is
undefined (§6.3.2.1p2), so the profile takes that where the function
assigns the whole object on every path before it reads it, and before it
returns:

- **The parameter** (`Var.out`). A parameter of the type pointer to a
  type of the profile that is not `const`, not declared with
  `__counted_by` (`outsOk`). In the function it starts as an aggregate
  that is not assigned (`Var.outify`): `*p`, `p->m` and `p[0]` are
  assigned and read as the parts of a local object are, and the function
  returns only where all of it is assigned (`Scope.outsDone`, on the
  closing brace and at every `return`). The pointer itself is not a
  value of the function: it is not compared, not passed on (but for
  another out-parameter, stage 21), not
  assigned to another pointer and not moved (`ptrHeld`, `passPtr`,
  `ptrSrc`), and the function does not assign it (§6.9.1p10). It may be
  null: then the function, which has not compared it with null, applies
  `*` to it, which the checked semantics stops (stage 17).
- **The caller** (`chkArgs`, `Fills`). For an out-parameter the argument
  `&x` or `&lv` names an object, or a subobject of the type at an offset
  the check knows, of an object of the caller that is not a pointer,
  not `const` and not a count (`outVar`, `outPlace`, `Scope.fillsOk`).
  After the call the subobject is assigned (`Scope.fillAll`, `Var.fill`).
  Another argument may point to the same object as usual, which is then
  assigned already.
- **Which parameters.** The check finds them (`outsOf`): a parameter is
  an out-parameter of its function if the function passes the check with
  that parameter as its only one. If the program does not pass with all
  that it finds, it is checked with none, as before this stage.
- **The proof.** The typing has, for each out-parameter of the running
  function, the pointer its caller passed (`Typing.op`), and the
  invariant of the parameter says which integer objects of what it points
  to are assigned (`OutP`, from `Var.has`); the argument is a null
  pointer or points to an object allocated before the function's own,
  writable, maybe unassigned (`OutArg`, `ParOK`, `count_vars`). Where the
  function returns, `Scope.outsDone` gives the whole object assigned
  (`OutDone`, `OutPost`, `outPost_of`), which the call gives its caller
  (`SoundAll.call`, `sound_call`), and the caller's invariant then holds
  of the scope with the object assigned (`FillDone`, `Vars.fillAll`).

The executable is the same: the compiler took such programs before, and
the checked semantics stops a read of an unassigned object.

**Not yet.** The address of a subobject at an index the check does not
know is not known to be filled. Stage 21 passes out-parameters on.

A known limit: what a call in the right operand of `&&` or `||` assigns
through an out-parameter is not carried on to where that operand was
evaluated (§6.5.13p4, §6.5.14p4), as in `if (c || get(&b) || b)` or
`if (!c && !get(&b)) return b;`. An assignment there, `(b = 2)`, is carried
on, and so is what a call in the first operand assigns. Since stage 39
such an object is set to zero and named, so the program stays in the profile.

## Out-parameters passed on (stage 21)

A function may hand its own out-parameter on, as `void two(int *p) {
get(p); }`, or the address of a part of what it points to, as
`get(&p->x)`: the call fills that object, or that part of it, so the
function may read it afterwards and has assigned it when it returns.

- **The check** (`argLoad`, `Scope.outPtr`, `outPlace`). For an
  out-parameter of the called function, the argument `p` that is an
  out-parameter of the caller pointing to the same type fills
  `(p, 0, U)`, and `&lv` where `lv` starts from such a `p` fills the
  subobject at the offset the check knows (`Var.fill` on the pointer's
  entry, `Scope.fillsOk` takes out-parameters). `&lv` where `lv` starts
  from another pointer of the caller is checked as for any other
  parameter (`addrPlace`): what it points to is assigned already.
- **Which parameters** (`outsOf`). The search starts from every
  parameter that may be an out-parameter and drops, round by round,
  each with which its function does not pass when the other functions
  have the out-parameters of the round before, until none is dropped.
  So a function may pass its out-parameter on to another one, or to
  itself. As before, the check of the whole program is what counts:
  the search only proposes.
- **The proof.** The argument for such a parameter is the pointer the
  caller was given (`Typing.op`), a null pointer or one into the object
  it fills, with the offset of the subobject added (`FillAt`, its second
  case). What the call leaves there (`OutPost`) is then the part of what
  the caller's out-parameter points to that is assigned
  (`FillDone`, `Vars.fillOut`, `Var.fill_has_ptr`), and the caller's
  invariant of its out-parameter (`OutP`) holds with the scope's marks
  of it (`Var.has`) and the subobject's integer objects.

## Counted pointers moved by a constant (stage 22)

A counted pointer may be passed on moved by a constant, for the elements
that are left, as in `return p[0] + sum(p + 1, n - 1);` (§6.5.6p8: the
result points to the element `k` on, or one past the last). This is the
usual way to walk an array by recursion.

- **The elaborator** (`Elab.Expr`, `.add`). `p + k`, where `p` is a
  parameter declared with `__counted_by(n)` and `k` an integer constant
  that is not negative and fits `ptrdiff_t`, adds `k` checked to be at
  most `n` (`guardCount`, not strict): the program ends with status 134
  where it is moved, if there are fewer than `k` elements.
- **The check** (`chkPtr`, its case for `ptrAdd`). It takes `p + K` as
  an argument for a counted pointer only where `p` is such a parameter,
  the index has the shape of the checked one against its own count
  (`cguard`) with a constant (`guardConst`) of at least 1, and the
  argument for the count is that same count less a constant `d` that is
  at least `K` (`cbound`, `Bound.sub`, `Bound.moved`). The count is of a
  signed type, so `n - d` does not wrap. `p` itself may be passed for
  `n - d` elements with `d` not negative (`Bound.pass`). The callee may
  write through the pointer only where the caller may.
- **The proof.** A counted pointer may now point one past its last
  element, when its count is 0 (`n - 1` with `n` equal to 1): the
  invariant of a counted parameter gives its address below the end of
  the address space and aligned for its type, not an object there
  (`ParOK`, `ParSt`, `Slot`, `RootPtr`, `Extra`), and the elements only
  for indices below the count (`Elems`, `PtrArg`). A counted pointer is
  therefore never dereferenced as such, nor held or compared (`ptrHeld`,
  `ptrSrc`, `passPtr`). The value of `p + K` is the address `K` elements
  on (`ptrAddVal_upto`, `Wf.size_mod`), and its elements are those of
  `p` from `K` on, for indices below `n - d` (`Bound.le`, `cbound_le`,
  `cguard_const`).

The executable for the programs the compiler took before is the same:
a constant added to a counted pointer was not in the profile.

## Pointers to objects of static storage duration (stage 23)

An object of static storage duration lives as long as the program
(§6.2.4p3), so a pointer of a function may hold its address whatever the
function does later: `struct point *o = &origin;`, `const int *t =
table;`, `int *p = &counters[i];`, `const char *s = "abc";` (a string
literal is such an array, §6.4.5p6), or `static int calls; int *c =
&calls;` in a block. And it may hold the address of a part of what a
pointer it holds points to, `const struct point *lo = &b->lo;`.

- **The check** (`chkPtrSet`, `chkAddr`, `addrOk`). Where the right
  operand of the assignment to a pointer of the function is not a
  pointer the function holds (`ptrSrc`), it is `&x`, `&lv` or an array
  `lv` converted to a pointer to its first element (§6.3.2.1p3), maybe
  converted to add a `const`. The object `lv` starts from is one of
  static storage duration that no object of the function hides
  (`Scope.isStatic`, §6.2.1p4) and that is assigned, all of it; or it is
  the object a pointer of the function points to. The subobject has the
  type the pointer points to, and an array has an element. A `const`
  object is pointed to only by a pointer to a `const` type (§6.7.3p6).
  The address of an object of the function (`&x`, `x` a local) is still
  not in it.
- **The proof** (`sound_addr`). The objects of static storage duration
  were allocated before any function was called (`Good.glob`, at the
  entry of each call from the objects of the scope), and a name that no
  object of the function has is looked up among them
  (`Vars.lookup_static`, `Good.static_lt`). So the address is a pointer
  to a subobject of an object allocated before the function's own, all of
  it assigned (`Var.ini_of_init`): the invariant of a pointer of the
  function (`Pointee`) holds of it as it does of a pointer the call gave.
  The right operand may evaluate an index and so change the memory and
  the scope: the pointer being assigned is found in the scope after it
  (`FrameS.trans`).

The executable is the same: the compiler took such programs before.

## Pointers compared with addresses (stage 24)

A pointer the function holds may be compared by `==` and `!=` with the
address of an object that lives as long as the function runs: `p ==
&counters[i]`, `p == table`, `&g.b != p`, `p == &q->lo`, `s == "ab"`.

- **The check** (`chkCmpAddr`, the `ptrCmp` case of `chkRv`). One
  operand is a pointer the function holds or a null pointer (`ptrOpd`,
  `ptrHeld`), as in stage 18; the other is `&x`, `&lv` or an array `lv`
  converted to a pointer to its first element, of an object of static
  storage duration that is assigned, or of a part of what a pointer of
  the function points to: what `chkAddr` (stage 23) takes for a pointer
  to the type of the subobject, `const`. The address may come first; the
  pointer held is then looked up in the scope after it. Two addresses
  are not compared, nor the address of an object of the function, whose
  lifetime the check does not follow (§6.2.4p2).
- **The proof** (`sound_ptrCmp_held_addr`, `sound_ptrCmp_addr_held`,
  `chkCmpAddr_addr`). The address is a pointer to an object allocated
  before the function's own (`sound_addr`, `Pointee`), so it is live.
  The pointer held is null or points to such an object too
  (`evalRv_ptrOpd`, now with `PointeeN`); where it is evaluated first,
  the evaluation of the address leaves its object as it was (`Frame`),
  so it is still live. Then the comparison has a value, 1 or 0
  (`ptrCmp_live`).

The executable is the same: the compiler took such comparisons before.

## Pointers returned (stage 25)

A function may return a pointer to an object of static storage duration,
which lives as long as the program (§6.2.4p3), or a null pointer: the
lookup of an entry in a table of devices, `struct dev *dev_get(int i) {
if (i < 0 || i >= 4) return NULL; return &devs[i]; }`, an element of a
constant table, a counter of the file. Its caller assigns what it
returns to a pointer of its own, `struct dev *d = dev_get(2);`, and uses
it as any other.

- **The check.** The type of the call is a pointer (`Ty.ptr`,
  `Ty.ofCType`). The function returns (`chkRetPtr`) a null pointer, the
  address of an object of static storage duration that is assigned or of
  a part of one, or an array of one converted to a pointer to its first
  element (`chkAddr` with `st`, which excludes the objects a pointer of
  the function points to), or what a call of such a function returns
  (`chkPtrCall`); maybe converted to add a `const`. Not a pointer the
  function was given or holds, which may point to an object of its
  caller (§6.2.4p2), nor the address of its own object. A pointer of
  the function may be assigned what a call returns (`chkPtrSet`), where
  the type it points to is the same and the conversion takes no `const`
  away, and where every object of static storage duration is assigned
  after the call (`Scope.globsOk`). Stage 27 passes it on and compares
  it; it is not used otherwise (`*f()`), only as a statement.
- **The proof.** What a function returns as a pointer says nothing of
  the memory, which changes as the caller goes on: it is null or points
  to a subobject of the type of the object of static storage duration at
  some position `i`, the `i`-th of the check's scope `G` and of the
  objects start-up allocated (`StaticP`, the case of `HasTy`, which has
  `G` now). Where the function returns, the scope has `G` as its tail,
  and the object the address is of is found there and assigned
  (`staticP_of`, `Vars.find_pos`, from `sound_addr`). Where the caller
  holds the pointer, its scope has `G` as its tail too, so the object at
  position `i` is assigned as a whole and was allocated before the
  caller's own (`StaticP.pointee`, `Vars.slot_at`, `Good.glob`): the
  invariant of a pointer of the function (`PointeeN`). A call returns
  the pointer as it is (`leaveFun_ptr`).

The executable is the same: the compiler took functions that return
pointers before.

## Returned pointers passed and compared (stage 27)

What a function returns as a pointer is passed at once to another
function, `value(find(2))`, `bump(or_spare(3))`, and compared with a
pointer the caller holds or a null pointer, `if (find(k) != NULL)`,
`s == find(1)`: the object it points to lives as long as the program
(§6.2.4p3), so it is not indeterminate (§6.2.4p2).

- **The check.** An argument for a pointer parameter that is a call
  (since stage 38, `Scope.stored`), maybe converted to the parameter's type, returns a pointer
  to the type the parameter points to (`ptrRet`), and the conversion
  takes no `const` away (§6.5.16.1p1); the parameter is not declared
  with `__counted_by`, since the function returns no count; and every
  object of static storage duration is assigned after the call
  (`Scope.globsOk`), as where a pointer of the caller is assigned what a
  call returns. An operand of `==` or `!=` with a pointer the function
  holds or a null pointer may be such a call (`retCmp`; since stage 38, `Scope.stored`) as
  well as an address (stage 24).
- **The proof.** The pointer is null or points to an object of static
  storage duration at some position of the check's scope (`StaticP`), so
  where every such object is assigned it is a pointer of the profile
  (`StaticP.pointee`): what the parameter asks of its argument
  (`PtrArg`, `sound_ptrRet`), and live where it is compared
  (`sound_cmpOpd`, which the two theorems of stage 24 now take for their
  other operand). `chkArgs` tests for a call before it looks at the
  argument (`isCall`), so that it stays structurally recursive.

The executable is the same.

## No unsequenced side effects (stage 26)

"If a side effect on a scalar object is unsequenced relative to either a
different side effect on the same scalar object or a value computation
using the value of the same scalar object, the behavior is undefined"
(§6.5p2): `i = i++ + 1`, `i++ + i`, `a[i] = i++`, `f(i++, i)`,
`(x = 1) + (x = 2)`. The semantics evaluates operands from left to right
(03-semantics, decision 3) and gives such a program the meaning of that
order, and the compiler keeps it; so the theorem held of them, but the
profile's promise, that no undefined behaviour is left to reason about,
did not hold against C. The profile now rules them out.

- **The check** (`safecc.Safe.Seq`, `seqProg`, run by `check` after
  `checkCore`). Each expression has the objects it modifies and those
  it reads (`Eff`). Two operands that are unsequenced (§6.5p3) do not
  modify what the other reads or modifies (`Eff.unseq`); the first
  operand of `&&`, `||`, `?:` and `,` is sequenced before the rest
  (§6.5.13p4, §6.5.14p4, §6.5.15p4, §6.5.17p2). An assignment, compound
  assignment, `++` or `--` modifies its object after the value
  computations of its operands, not after their side effects (§6.5.16p3,
  §6.5.2.4p2): they do not modify it, except where that is done before
  their value, after a sequence point inside them (`Eff.store`, `Eff.d`):
  `i = f(i++)` is defined. The arguments of a call are unsequenced with
  each other; the body of the function is indeterminately sequenced with
  the caller (§6.5.2.2p10) and does not count.
- **The objects** (`Loc`, `Root`). A named object of the function or of
  static storage duration, with the path of members and constant
  indices to the subobject: `v[2]++ + v[3]` and `x.a++ + x.b` are in the
  profile, `v[2]++ + v[i]` is not, nor `u.a++ + u.b` of a union
  (§6.7.2.1p16). What a pointer of the function points to, by the
  pointer's name and the path from it: `p->a = p->b++` is in the
  profile. Two pointers may point to one object or to one of static
  storage duration (stage 23), so `*p = g++` is not; a pointer points to
  an object of the function only from stage 29, which counts such an
  object as one whose address is taken (`heldStmt`). An access to a device register is a side
  effect (§5.1.2.3p2), so a register is not accessed twice unsequenced:
  registers at constant addresses 16 bytes apart or more, or members of
  one block, are distinct; `THR = THR | 1` is in the profile.
- **Assignments in several steps.** The elaborator writes an assignment to
  a bit-field, and a compound assignment with a floating operand, as a
  comma: it keeps the value of the right operand in an object of its own
  (`.scratch`, `__safecc_tmp`), and the steps that follow store it. The
  sequence point of that comma is not one of the source, so the check
  takes what is kept as unsequenced with the rest (`keepEff`,
  `Eff.steps`): `s.f = s.f++`, `v[i].f = i++` and, for a `double`,
  `x += x++` are out of the profile. The bits that a step stores in a byte
  count as an object of their own (`Key.bits`), as `s.a = s.b = 0` is
  defined where the two share a byte. The elaborator's objects are none of
  the program and conflict with nothing (`ownName`). Until 2026-12-24 the
  check took that comma for the operator of the source, and accepted such
  programs with bit-fields; the value of the left operand of a compound
  assignment did not count as read beside a side effect in an argument
  (`i += f(i++)`).
- **The proof.** None is needed: the check only rejects programs, and the
  theorem of the profile is proved from the rest of the check
  (`checkCore`, `check_ok`).

The test `operators.c` had `++x + x--`, which this rejects; it is split
into two statements.

## Function pointer parameters (stage 28)

A parameter that is a pointer to a function (§6.7.6.3p8), `int (*f)(int)`,
is called, `f(x)` or `(*f)(x)` (§6.5.2.2p1), or passed on to another
function; a function of the program is passed for it, by its name or by
`&name` (§6.3.2.1p4). This is how a function takes a comparison, a step
or a callback, and it was the most common reason after `void *` and
pointers without a count why the programs of `tests/Run` are out of the
profile.

- **The check.** Such a parameter has its own entry (`Var.fn`), which
  is never assigned (`init` stays false): no statement assigns it and no
  expression reads it as a value, and a block cannot declare one, so the
  pointer always is what the call gave it. An argument for one is the
  name of a function of the program of the type the parameter points to,
  or such a parameter of the caller of that type (`chkFnArg`); the
  function has no parameter declared with `__counted_by`, since the
  type of the pointer does not say the count. A call through the
  parameter checks the arguments against the parameter types of that
  type (§6.5.2.2p2, p7), with no count, and as for an out-parameter
  nothing: an argument that points to an object points to one that is
  assigned, though the function may be one that assigns it first.
- **The proof.** The typing has, for the name of each such parameter, the
  function its pointer points to (`Typing.fn`); the object of the
  parameter holds that pointer (`Extra`), and the pointer is that of a
  function of the program of the type (`FunOK`, `Good.fnp`). A call
  gives the callee those of its arguments (`fnOf`, `FnArgs`). A call
  through the parameter loads the pointer (`evalRv_fnVar`) and is then a
  call of that function (`SoundAll.call`), whose arguments are as its
  parameters ask: no counts, an object that is assigned for each
  out-parameter, and a pointer to a function of the program for each
  parameter that is one in turn (`sound_fnArg`). The address of a
  function is a value of a pointer (`FunMem`, `FunOK.addr_lt`), so it
  can be stored in the callee's parameter.
- **Memory.** The bound on memory (`memBound`) follows calls by the name
  of the function; a call through a pointer has none yet, so a program
  that makes one is in the profile but not bounded (`--bounded` rejects
  it).

Pointers to functions of static storage duration and in structures came
later, with objects of a function that are pointers to functions (stage 38, "Pointers to functions" there).

## Pointers to objects of the function (stage 29)

`int x = 1; int *p = &x; *p = 2;`: a pointer of the function that holds
the address of another object of the function (§6.5.3.2p3). Until now a
pointer of the function pointed only to objects made before the function
was called, or of static storage duration, so it could not outlive what
it points to. An object of the function lives until its block ends
(§6.2.4p6), and a pointer to it is indeterminate after that (§6.2.4p2).

- **The check.** `p = &y`, by a statement, for an object `y` of the type
  `p` points to that is declared before `p`, in `p`'s block or one around
  it: so `y` is deeper in the scope (`Scope.pos`, counted from the
  outermost entry, which stays while the entry is in scope) and lives at
  least as long as `p`. The conversion that adds a `const` is allowed
  (§6.3.2.3p2), and `p = r` for another such pointer `r` deeper than `p`.
  The entry of `p` records the name and position of `y` (`Var.tgt`) and
  stays unassigned, so no rule that reads a pointer reads `p`
  (`Scope.point`). Where two paths meet, the record stays only if both
  have the same one (`Scope.meet`). Then `*p` is `y` where the name `y`
  still denotes the object at that position (`Scope.target`,
  `Scope.alias`): `*p` is read, assigned and compound-assigned as `y` is
  (`loadVar`, `assignVar`, `assignOpVar`), `p->m` and `(*p)[i]` are
  subobjects of `y` (`varPlace`), and `p` passed for a pointer parameter
  is `&y` passed (`passPtr`, `addrVar`). The check of definite assignment
  and of `const` (§6.5.16p2) is the one for `y`. An object whose address
  a pointer takes is one whose address is taken for the sequencing check
  (`heldStmt`, §6.5p2), so `x++ + *p` is out of the profile.
- **The proof.** The scope's meaning (`Vars`) says, for an entry with a
  record, that its allocation holds the address of the object at that
  position of the environment below it (`AtOK`). Assigning `&y` or `r`
  stores that address (`Vars.point`); nothing else stores into the
  pointer, since the profile has no pointer to a pointer. `*p` with its
  null check then evaluates to the address `y` denotes and changes
  nothing (`evalLv_alias`), so each rule for `*p` is the rule for `y`
  with that lvalue (`sound_loadVar`, `sound_assignVar`,
  `sound_assignOpVar`, `sound_varPlace`, `sound_addrVar`). The address
  is of an object of the function, so the pointer is never stored where
  the function's caller could read it, and no pointer the function
  returns is one (`chkRetPtr`).

A pointer that may point to one of two objects, comparisons of such
pointers, and pointers to pointers are not in the profile yet.

## Pointers of static storage duration (stage 30)

`static int g; static int *gp = &g;`: an object of static storage
duration of pointer type (§6.2.4p3). Its lifetime is the whole execution,
so what it holds must be valid in every function, and start-up, not a
statement, gives it its value (§6.7.9p10, p11; §5.1.2p1).

Stage 38 replaced the rules and the proof of this stage by more general ones: such a pointer is a cell now, which the
program may assign, and which may be `const`. What follows is how it was.

- **The check.** An object of static storage duration of the type
  pointer to an integer type or to an aggregate of the profile, not
  itself `const` (`globVar`). Its initialiser is none, a null pointer
  constant (the front end writes the integer zero of a pointer's size,
  `ptrInit`), or an address constant (§6.6p9): the address of an object
  of static storage duration of the scope that is not a pointer, plus an
  offset where that object has a subobject of the type the pointer points
  to (`globPtrOk`, `subAt`: the object itself, an element of an array
  subobject, a member of a structure subobject). The pointed-to object is
  not `const` unless the pointer points to a `const` type (§6.3.2.3p2);
  a string literal (§6.4.5p6) is a `const` array, so `const char *s =
  "abc";` is in and `char *s = "abc";` is out. The entry is an assigned
  pointer (`Var.agg`), so the rules for pointers read it, compare it and
  pass it, and `*gp` is the object it points to. No rule assigns an
  object of static storage duration of pointer type, so a call cannot
  change it, and `Frame` keeps it as it is.
- **The proof.** Start-up (`startup_good`) now gives the scope's meaning
  (`Vars`) at the bound of all allocations it made, so that a pointer
  entry may point to any object of static storage duration
  (`Pointee`). It stores the address of a pointer before it stores the
  integer initialisers of what the pointer points to, and before it makes
  the `const` objects read-only, which no rule of `Pres` preserves. So
  while start-up runs, the scope has the pointer entries unassigned
  (`Var.unptr`, `Le.unptr`), and what the objects hold is kept apart: a
  null pointer, or the address of its initialiser (`PtrsAt`). Every store
  start-up makes is to one object, which other names do not denote
  (`Vars.lookup_inj`). At the end, the object the address designates is
  assigned and of the right type, and the pointer entries become assigned
  (`Vars.unptr_up`).

A pointer of static storage duration that the program assigns needs a
frame (`Frame`) that lets a call change it while it keeps pointing to an
object of static storage duration; `const` pointers need a read-only
room for a pointer. Both came with stage 38, as did arrays of
pointers.

## Floating types (stage 31)

Design, 2026-12-24. Programs of the profile compute with `float` and
`double`: objects, members, arrays, parameters and results of these types,
the operators, comparisons, conditions, conversions, compound assignment,
`++` and `--`, and constants.

**The check stays on the program the compiler takes**, that is, after
`Elab.Fp.coreProgram` has replaced a value of floating type by the integer
of its encoding and the functions for the operations (`Front.Fp.needed`)
have been added; on RV32 also after 64-bit integers have become pairs of
words. Two ways were weighed.

1. *The added functions are functions of the program, checked like the
   others*, as those for 64-bit integers on RV32 are. The theorem of the
   profile does not change at all, and neither does its proof: it is about
   every program the check accepts. It covers both targets alike, since
   the lowering for RV32 changes the bodies of these functions, and the
   check sees what comes out. The bound on memory counts their objects and
   frames without a new rule. What has to be done is on the side of the
   functions: they have to be programs of the profile.
2. *The added functions are known to the check by name and body*, and
   their safety comes from `fp_correct`. Then the proof of the profile
   needs a new case for a call (that a memory `After` the call is one the
   invariants of `safecc.Safe.Inv` allow), a second one for the
   conversions that trap, and there is no such theorem for the bodies
   that the lowering for RV32 gives with run-time checks (there is one now,
   see 11-wide.md), so the profile would lose RV32.

The first is less work and claims less without proof. It is what is
implemented. A first experiment settled that it is possible: of the
functions for `float` and `double` only `unpack` was outside the profile,
because it stores through its pointer parameters without the check for a
null pointer (stage 17); the check finds that they are out-parameters
(stage 20), and accepts everything else as it is.

- **One set of functions.** `unpack` now has that check itself,
  `*(1 / (m != 0), m) = ...`, also in a program that is compiled without
  `--safe`. So there is one set of functions, the one `fp_correct` is
  proved for, whichever way a program is compiled: a value that a program
  computes with `--safe` is the value of the model on RV64 by the same
  theorem. Each operand costs three divisions of 1 by 1, less than it
  sounds, as `unpack` now stores each result once instead of up to twice:
  97700 instead of 94700 instructions for 100 additions of `double`. A
  second version without the checks, for programs compiled without
  `--safe`, would need `fp_correct` for both.
- **What is undefined.** The operations themselves are defined on every
  operand, as Annex F has them (§F.3): an overflow gives an infinity, a
  division by zero an infinity or a NaN, and a conversion to a narrower
  floating type out of range (§6.3.1.5p1) an infinity. None of them ends
  the program. A conversion to an integer type other than `_Bool` is
  undefined where the integral part has no value in the type
  (§6.3.1.4p1), and for an infinity and a NaN. (Annex F, §F.4, has an
  unspecified value there; safecc does not define `__STDC_IEC_559__`.) The
  core program did not show it: it is a call of a function that returns
  some integer. The
  elaborator now calls another function (`f2ic`, `d2ic`, `f2uc`, `d2uc`)
  with the limits of the type the value is converted to, which divides by
  zero where the value is outside them, before it converts. So the checked
  semantics ends the program there with status 134, as for an integer
  overflow. The limits are encodings: the bits of a value without its sign
  are in the order of the magnitudes, so the test is one comparison of
  integers with a constant, and a NaN and an infinity are above every
  limit. That the functions do this is proved (`fp_checked`). The plain
  compiler calls them too (stage 32): the behaviour is undefined there.
- **A constant** operand whose value fits is converted at translation.
- **Sequencing** (stage 26). An operator is a call in the core program,
  `x++ * y` is `mul64(x++, y)`: the source has no call there and so no
  sequence point before it (`ownFun`), or `x = x++ * 2` would be accepted.
  Compound assignment is `(.scratch = E2, E1 = E1 op .scratch)`: a comma,
  whose sequence point the source does not have either, or `x += x++` would
  be accepted. And two of them in one expression, `f(x += 1, y += 2)`, both
  use `.scratch`, which is no object of the source and no reason to reject
  the program. Bit-fields, and 64-bit integers on RV32, had the same
  problems before floating types came: such programs were accepted.
- **Termination and the bound.** The one loop of the functions, in the
  division, has a constant number of rounds. The theorem needs no more
  than that a function has a bound on memory, and the functions do not
  call each other in a cycle (`Front.Fp.ordered`).
- **RV32.** The theorems of the profile are about the program the compiler
  takes and hold on both targets as before. What they do not say on RV32 is
  that the added functions compute the model after their 64-bit integers
  have become pairs of words with run-time checks: that was tested, as for every
  64-bit integer there, and is proved since the lowering with checks is
  (11-wide.md).
- **From the source.** `driver_compileBounded_fp` joins the theorem of the
  profile with the one for the front end, as
  `elabUnit_compileBounded_init` does for programs without floating types,
  and with the same limits: for the program elaborated without the checks
  of indices and pointers (stage 32 is about the one with them).
- **An assignment operator** with a floating operand whose left side has an
  effect or calls a function, `a[i++] += 1.5` or `v[(int)x] *= 2`: the
  elaborator keeps the address of the object, which the profile takes since
  stage 33.
- **`long double`** is stage 36.

## From the source to the checked program (stage 32)

The theorems from the C source (`driver_compileBounded_fp`,
`elabUnit_compileBounded`) are about the program that the elaborator gives
without the checks of the profile. The driver compiles another one with
`--safe`: the elaborator has put checks of indices, counts, pointers and
conversions in it (stages 4, 11, 17, 31). This stage connects the two.

### What is true

The first idea of the theorem was: if `main` returns `v` in the surface
semantics, the executable of `safecc --safe` exits with `v`. **That is
false**: a check can fire in a run that has a meaning in the surface
semantics, and even in one that has a meaning in C. In each of these
programs `--run-surface` gives a value and `--safe` ends with status 134:

1. `int m[2][3]; m[0][3]`. The surface semantics bounds pointer arithmetic
   by the whole object, so this is `m[1][0]`. In C it is undefined (§6.5.6p8:
   the array is `m[0]`; J.2 names this example), and the check knows it.
2. `f(&a[i])` for `int a[4]` and `i` equal to 4: the address of one past the
   end is C (§6.5.6p8, §6.5.3.2p3), but the profile does not take it (stage 4).
3. `f(a, 1)` for `f(const int *__counted_by(n) p, int n)` that reads `p[1]`:
   the annotation is no part of C and has no meaning in the semantics.
4. `&p->b` for a null pointer `p`: undefined in C (§6.5.3.2p4), an address
   in the surface semantics.

So there are two theorems.

* **For every program** whose two elaborations are related: if `main`
  returns `v` in the surface semantics, the executable ends, with status `v`
  and the accesses of `main` to devices, or with status 134
  (`trapStatus`). It gives no other value, does not fail, and does not run
  forever. It needs no bound on memory: the checks take none, so there is
  room where the run without them had it.
* **For a program whose checks are all sure**, that is, can only fire where
  `main` does not return in the surface semantics either: the executable ends with
  status `v` and the accesses of `main`, as without the checks. This says nothing of a
  `main` that runs forever. A check stands before the other operand, so `*p = f()`
  with a null `p` ends with status 134 also if `f` never returns, where the surface semantics runs
  forever. C allows that: `*p` itself is undefined (§6.5.3.2p4), and the order of the operands is
  unspecified (§6.5.16p3). It does not for `h(f())` with a null `h`, as the arguments are evaluated
  before the call (§6.5.2.2p10); there the check is too early. Until 2026-12-26 `--profile` said more than this ("each fires
  only where the source has no meaning"). Sure are the
  checks of a pointer that is then read or written through, and those of a
  subscript of a declared array of one dimension whose element is then read
  or written. None of the four programs above has only such checks.

### The way

The proof could be about the elaborator with the checks on. Its
correctness is proved for `s.guard = false`, by one induction over the
source for each kind of expression, with that hypothesis in some 27 places
and in invariants. With checks, the statement for each kind of expression
would change (a trap is a third result), so all of it would be proved again,
and every later stage of the profile would have to be proved in it.

Instead the **two core programs are compared** (`Front.Guard`): the
elaborator is run twice, with and without the checks, and a function
`relProgram` says whether the first program is the second with checks put
in. This is translation validation: nothing is proved about the elaborator
with the checks on, only that the comparison is right, and the comparison
is a hypothesis that the kernel or the driver can compute. A program that it
does not accept has no theorem from the source; the core theorems (it never
fails) hold for it as before.

The comparison follows the structure of the checked program. What it has
to know of a subexpression depends on where it stands, so it has *modes*
(`Guard.Mode`):

| mode | the two expressions |
|---|---|
| `lv` | designate the same object |
| `dl` | do so, or the checked one stops and the object of the other cannot be accessed |
| `rv` | have the same value |
| `dp` | are the same pointer, or the checked one stops and nothing can be accessed through the other |
| `ix` | have the same number, in types that may differ: an index |
| `cv` | the checked one has the number of the other, or a negative number if the type of the check cannot represent it |
| `pl` | assign the object for an address (stage 33) the same pointer, or the checked one stops and nothing can be accessed through the other's |
| `tr` | are both zero or both not (§6.8.4.1p2): a pointer `p` and `p != 0` |

A check has a rule at the mode where it is put: `((i << 0) + c) - c` is
`i` in `ix`, `1 / (p != 0), p` is `p` below `*` in `dl`, a conversion is
the expression itself where the number fits. All other rules say that the
same operator on related operands is related.

**The simulation** is one theorem about the interpreter (`Guard.simAll`),
by induction on the fuel of the run without checks and, inside, on the
relation: when an expression gives a value and a memory, the related one
gives, with enough fuel, the same memory and the value that the mode asks
for, or it stops with an error that is not lack of fuel. The memories are
equal, not only related, because checks write nothing and both programs
declare the same objects. Nothing has to be said about most errors: the
check of the profile (`check`) accepts the checked program, so its only
errors are the traps and lack of memory (`checked_fault_call`), and a check
takes no memory. A trap is an error of integer arithmetic (`Guard.Arith`),
and there the machine exits with 134. For sure checks the modes `lv`, `rv`,
`ix` and `tr` allow no such error, and `dl` and `dp` allow one only together
with the fact that the object cannot be accessed (`Guard.Dead`): the pointer
has no object, or lies fewer than 4096 bytes after address 0 or after the end
of its object, and stays so. The first page has no object (`Mem.fits`), which
is why the offsets of members are limited to it.

**From the source**, `elabProgram_runMain_st` gives the run of the program
without checks, from the memory in which the checked one starts too, since
start-up depends only on the types, the objects of static storage duration
and the names of the functions. The frames are those of the executable that
was compiled, that of the checked program.

**Floating types.** The conversions to integer types were checked with
`--safe` and `--checked` only, by a call of another function (stage 31), so
the two programs had different functions, and so other addresses. The
elaborator now calls that function in every program, where the behaviour is
undefined anyway if the check fires (§6.3.1.4p1). Its theorems speak of the
checked function (`Sem.FOp.callOf`, `Sem.call_fpRun`), and the comparison
finds the same calls on both sides. So the theorem from the source holds for
`--checked` with these conversions as well
(`Safe.driver_compileChecked_src`). (A conversion from `long double` had another check
until stage 36.)

### The theorems

`Safe.driver_compileSafe_src` is the theorem for `safecc --safe`, with the
two cases above, and `Safe.driver_compileBounded_src` adds, for `--bounded`,
what holds for every run. Their hypothesis on the comparison is a
computation: `safecc --profile FILE` does it and prints which of the
two theorems the program has, or that it has none. The trace of a run that a
check ends is not described: that it is a beginning of the accesses of `main`
would need the memory at the error, which the interpreter does not give.

Of the 115 programs of `tests/Run/safe` in the profile on RV64 114 are related,
and 74 have only sure checks; on RV32 it is 113 and 75 of 114. (Before stage 33 it
was 86 and 59 of 95, and 85 and 58 of 94.) The two programs of
`tests/Heldout` in the profile are related, and have a check that is not sure.

### What is left out

`relProgram` compares programs that declare the same objects. Until stage 33 the
profile had other objects for bit-fields that a pointer or a subscript designates and
for some assignments to floating objects, and until stage 36 for a member of the
structure that a function returns, `f().b`: now both programs keep the value in the
object that `Ast.nameUnit` declares for it, and read the member there (`valMember`).

The comparison fails where a count of a character type is passed from an
object: a value of a character type can carry a byte of another object, and
the check takes only the number. An argument for a count that is an integer
constant expression (`f(a, sizeof a / sizeof *a)`, §6.6p6) is a constant in the
program with checks; the comparison evaluates the other one (`constVal?`).

And the theorems are about one file: the surface semantics is of one
translation unit.

## Bit-fields through pointers and subscripts (stage 33)

`p->f = 1` and `a[i].f |= 2` read and store the bytes of the bit-field one
after the other, and the lvalue is evaluated once (§6.5.16p3): a store may
change an object that it reads. The plain program keeps the address of the
bytes in an object of the elaborator:

    (.scratch = v, (.place = &p->[bytes], (.scratch = ..., (.place[0] = ..., value))))

The profile did not take `.place`, a pointer that an expression assigns, so
with `--safe` the lvalue was evaluated again for each byte, and the integers
it reads from parts of objects were kept in temporary objects. The two programs
then declare different objects and `relProgram` rejects them (stage 32). There
were three ways to close that:

- **The plain program evaluates the lvalue again too.** Then the two
  programs have one form. But that it is right rests on §6.5p7: no store to a
  bit-field of type `int` changes a pointer or an index. The surface semantics
  has no such rule, so the theorem for the plain program would be false.
- **A rule of `relProgram`** that relates the two forms. The memories of the
  two runs then differ in `.place`, so the simulation, which has equal
  memories, would become one of related ones in every case; and the rule
  needs that no store to the bit-field changes `p`, which the relation does
  not know but the soundness proof of `check` does. The two proofs would have to be
  done together.
- **The profile takes `.place`.** Both programs then have the same objects,
  the lvalue is evaluated once in both, and the checks are in it at one
  place: the rules of `relProgram` that exist relate them. Only `check`
  and its proof change. This is the way taken. It removes the difference
  instead of proving it harmless.

**The check.** The object `__safecc_place` of a function is its
*address object* (`Var.adr`, `Safe.adrName`): the elaborator's, as no program may declare a name of this kind
(`Ast.reservedDecl`). It was a static object, known by its type, until 2026-12-27. An expression may name it in two places only:

- `(P = &l, e)`, or with an array converted to a pointer (§6.3.2.1p3), with `l`
  an lvalue that the check takes (`chkLv`) or an integer object
  (`Scope.varAdr`). In `e` the entry of `P` has the place that `l` designates
  (`Place`, `Adr.held`); after `e` it has none (`Adr.free`);
- `*P` in `e`: the place the entry has.

So `l` is evaluated once, also where it has a side effect: `v[i++].f = 300` is in
the profile now, and in the plain program, which kept such an address in a
temporary object, it is elaborated the same way (`bitPlace`, `formWay`). Not
where `l` has an assignment that needs one of the elaborator's objects itself,
as `v[w.f = 1].f = 2`: the right operand is kept in `.scratch` while `l` is
evaluated. There, and where `l` calls a function, the address is in a temporary
object still, which the profile does not take.

The entry for `P` is no other object: no name finds it (`Scope.find`), so no
rule reads or assigns it otherwise. Another assignment of `P` in `e` is
rejected, and so was a call of a function that may assign `P` too. Since `P` is an object of the
function (16-implementation-objects.md) no function that is called can assign it, and `e` may have calls.

**Quiet functions.** Some calls in `e` cannot be avoided: the operators on
floating types are calls (stage 31), and on RV32 those on 64-bit integers
(`Front.Wide`), also of the elaborator's `unsigned long long` object. So the
check looks for functions that leave `P` alone (`quietOf`): those that
compute an operator of the source (`__safecc_...`) and pass the check in a
scope where `P` is out of reach (`Adr.lock`), with only each other to call. One
that has no parameter of pointer type may be called in `e` (`Sig.quiet`).

**Floating types.** With that the profile elaborates every assignment to an
object of floating type as the plain program does, too (`fpAssignOp`): `x++`
keeps the old value in `.scratch`, and `a[i++] += 1.5` the address in `.place`.

**The proof.** An expression changes no object of pointer type (`Frame.ptr`),
which is what keeps the objects that lvalues start from; `P` is the one
exception. In the ghost typing `P` has a type of another size than its own,
so that no object of the profile is there and the frame says nothing of what
it holds, only that it stays an object for a pointer (`Frame.cell`). While `e`
is evaluated the typing changes, as it does for the counter of a loop that
the check follows (`Typing.hide`): `P` has type `void`, so nothing changes it,
and the typing has the address it holds with the place (`Typing.adr`). The
invariant of a scope says that this address is that place
(`Good.adr`), which every computation keeps, as `RootPtr` stays true from
the evaluation of an lvalue to the store through it. A quiet function is
checked with `void` for `P` as well, so the theorem for it is the one for all
functions, applied to the program of the quiet functions alone
(`quietOK_of`): it changes no object that has that type, so it leaves `P`.

**The comparison** relates the two programs with the rules it had, but its
checks were not sure (stage 32): `p->f` is elaborated as the bytes of an array,
`decay(p->[bytes]) + i`, and where `p` is a null pointer the plain program goes on
until it accesses them. So the mode `dp` now has a distance too, as `dl`, which a
conversion of an array and an addition of a constant that is not negative keep
(`Dead.ptrAdd`). And in `(P = &l, e)` the check in `l` is sure if `e` cannot be
evaluated without an access through `P` before anything else but the
elaborator's `.scratch` is assigned (`usesPl`, `usesPl_ne`), which is so for every
assignment the elaborator writes. For that the simulation knows that `P` and
`.scratch` are two objects, which it has from the environment of the function (`Own`): the
two are declared by it, each once. So a driver that sets the bits of a structure through
a pointer has the second theorem: its executable ends with the value of the
source.

**Sequencing** (`seqProg`) looks at the source's lvalue: in `(P = &l, e)` the
steps in `e` read and store the object that `l` designates (`skel`), and the
value computations and side effects of `l` are those of one operand, unsequenced
with the right one (`unplace`). So `g[i++].a = i` is rejected (§6.5p2), and
`g[i++].a = 1` is not.

## Arrays from an element on, and one past the end (stage 34)

`f(&a[4], 0)` for `int a[4]` is C: the pointer one past the last element
(§6.5.3.2p3, §6.5.6p8), and no element. The profile ended such a program with
status 134, and did not take `sum(a + 1, 3)` at all, the elements from one on.

- **The check** (`tailPlace`, `decayPlace`) takes `a + K` and `&a[K]`, with an
  array `a` and a constant `K` from 0 to its number of elements `n`, as the
  argument for a parameter declared with `__counted_by` whose count is a constant
  that is at most `n - K`. So `K` may be `n` where the count is 0: the function
  accesses nothing through the pointer, since every subscript is checked
  against the count.
- **The elaborator** leaves the constant `n` in `&a[n]` as it is
  (`onePast`), as it does a smaller one, and makes a constant of an integer
  constant expression (§6.6p6) that is an index, a count or `K`
  (`guardIndex`, `elabCounted`, `constTail`).
- **What is rejected.** Any other use of a constant pointer one past the end,
  as an argument for a pointer to one object, to assign it or to compare it,
  gets a message at compile time instead of status 134 when the program runs.
  Where the index is not a constant, the program still ends there.
- **The proof** (`sound_tail`): a counted parameter needs a pointer that is
  below the end of the address space and aligned for its type, and an object
  only for the indices below the count (stage 22). The pointer one past the
  end has the first two, because the array lies in an object that has them and
  the size of an element is a multiple of its alignment (`Wf.arr`).

**Left out**: a count that is not a constant with such a pointer, `f(a + 1, n)`.
Pointers held in objects that go through an array are stage 35.

## Pointers that move (stage 35)

    for (p = a; p != a + n; p++) s += *p;       while (n--) *d++ = *s++;
    for (end = p + n; p < end; p++) *p = 0;     f(a + i, n - i);

A pointer of the profile so far points to one object, or, declared with
`__counted_by`, to the first of several, and then the function does not assign
it. This stage has pointers that go through an array.

**What the check has to know** of such a pointer `p` at each `*p` is that there is
an element, and at each `p++` that the result is no further than one past the
last (§6.5.6p8). Both are questions about the array and the place in it.
Three ways to know them were compared:

- **A second and a third object of the elaborator** for each such pointer,
  which hold the first element and the number of elements from the start of the
  function on. Then every use has one form of check. But the comparison with the
  program without checks (stage 32) needs programs that declare the same
  objects. So either the plain program has these objects too, and with it the
  surface semantics, which would then speak of objects that C does not have; or
  the simulation relates memories with different allocations and addresses. The
  first spoils the specification, the second is a new proof of the simulation
  for something the source says already.
- **A whole-program invariant found by a solver.** The check would no longer
  be a function one can read.
- **Facts about the pointer in the scope of the check**, each a relation to
  something that is there at run time: another object of the program. The check
  that is put in then compares `p` with that. Nothing is added to the program
  but arithmetic. This is the way taken.

**The facts** (`Fact`, in `Var.mv` of the entry of the pointer):

| fact | says of the pointer `p` to `T` | from |
|---|---|---|
| `arr r b e` | points into the array `r`, an object that the function names or a part of one at a constant place, or one past its last element: at least `b` elements before it and `e` from it on | `p = a`, `p = a + 4`, `p = x.v`, `p = m[1]` |
| `base x n b e` | the same for the elements of the parameter `x` counted by `n`; the function assigns neither | `p = x`, `p = x + n` |
| `upto y e` | the pointer `y`, which moves too, lies behind `p`, with an element at each place from `p` up to it, at least `e` | `y = p + n` |
| `own e` | at least `e` elements from `p` on | `p = q + i` |
| `lin n i d e` | `n - i + d` elements from `p` on, for the integer objects `n` and `i`, and at least `e` | `T *__counted_by(n) p`, `p + i` |

A pointer has facts if the function moves it, compares it with `<` or the like,
subtracts it, assigns it a sum, or relates it to one that has them (`moving`); a
parameter declared with `__counted_by` also where the function assigns its count or
reads `*p`. Of a parameter that keeps its first element and its count, `base` speaks.

`p = q` copies the facts of `q`. A move of `p` by `c` changes the numbers in them. A
write to an integer object that a fact speaks of ends the fact, except that `n -= c` and
`i += c` change `d` (`Fact.write`). An assignment to `y` ends `upto y`. A
fact names its objects by their position in the scope, so an object of an inner block
with the same name is another one; at the end of a block the facts about its
objects go (`Scope.prune`). Where two paths meet, the facts stay that both have
(`Scope.meet`), with the smaller numbers. Before a loop the check looks for facts
that an iteration keeps (`Scope.loopHead`), a number that goes down being 0, and
then checks that it does; without them it follows the loop as before.

**The checks** are put in by a pass of its own (`Front.Moves.program`) after the
elaborator, as `(1 / (c), e)`: it asks the check of the profile where a pointer
is not known to have the elements, and tries the conditions that the facts allow. Nothing
rests on this pass: its result has to pass the check, and the comparison with the
source. They end the program with status 134 through a division by zero, as that of
a null pointer does (stage 17):

- before `*p`, `p->m`, `p++`: `p < a + N` with `arr`, `p < x + n` with `base`,
  `p < y` with `upto` (stage 37 says when), and `n - i + d >= 1` with `lin`. After it the check knows
  that there is an element (`Scope.assume`), so `*p++` and `*p; p++` have one check.
- before `p += 2`: also `p + 1 < a + N`.
- before `p--`: `a < p`, with `arr` and `base` (and `upto` from stage 37 on).
- `p + i` for an `i` that is not a constant: `i` is checked against the number of elements,
  as an index is (stages 4 and 11).
- an argument for a parameter declared with `__counted_by`: a fact has to say
  that there are as many elements; so `f(p, n)`, and `f(p + i, n - i)`, whose
  count is not constant.

**One past the end** is a pointer like the others here: it is formed, assigned,
compared and passed for no elements, without status 134. Only an access through
it, or a step further, ends the program.

**Comparisons.** `==` and `!=` are defined for all these pointers, since the arrays are
live. `<`, `<=`, `>`, `>=` (§6.5.8p5) need one array: the check
takes them where a fact says that both are in one. `p - q` (§6.5.6p9) too; for counted
parameters from stage 37 on.

**The comparison with the source** (stage 32). `e` in `(1 / (c), e)` is what the
plain program has, so the two programs are related (`Rel.checkAny`), if `c` only reads
objects (`pureB`). Where the array is a declared object of one dimension, the check is
sure (`sureOk`, `sureOk_sure`): `p + j < a + N` fires where `p` has less than `j + 1`
elements, and then moving `p` on by more than `j` is undefined, and nothing can be read
or written through a pointer that is at the end or behind it (`Dead`); `a < p` fires
where `p` is at the first element, and then `p--` is undefined. And for `a + i`
with an index the program has a check that lets one past the end through
(`Rel.checkForm`). So a program with such pointers only has the value of the source:
`for (p = a; p != a + 4; p++)`, a copy of a string to an array, two pointers that meet.
The checks for counted pointers are not sure, for the reason of stage 11:
`__counted_by` says something that C does not; nor are those for a member array or a
row of a matrix (stage 32).

**The theorems from the source** (`driver_compileSafe_src` and
`driver_compileBounded_src`) had the hypothesis that the program with checks is the one
that `elabProgram` gives with `guard := true`. Their proofs did not use it, and with
the pass it would be another program, so it is gone: they hold for any program with
checks that is in the profile and related to the source.

**The proof.** The invariant (`Good`) has a part for these pointers (`MvsOK`): each
points where its facts say, into an object that lives as long as the pointer or
longer, or one past it; and each is in an object of the function that no other
pointer points to. `safecc.Safe.Move` has the operations on them, `Safe.Still` that a call
whose arguments have no side effects leaves the integers of the facts as they are,
`Safe.Entry` blocks and parameters. A loop is proved from the facts at its head, by
induction on the fuel (`sound_while`, `sound_doWhile`, `sound_for`). The proof found
several errors in the check as it was first written, all of facts that
outlived what they were about: `p = q` kept a fact of `q` that spoke of `p`; a block
left facts about its objects; a pointer could be assigned the address of an object with a
shorter lifetime.

Tests: `move_*.c` in `tests/Run/safe`, and random programs
(`tests/Random/gen_safe_moves.py`) whose pointers sometimes leave their arrays. Since no
sanitizer reports a pointer that is only formed outside its array, the program for the
host compiler has the index of each pointer beside it and says itself where it is
undefined; the executable has to end with status 134 there and nowhere else.

**Left out**, but for what stage 37 brings:

- An array that another pointer leads to: `for (p = s->v; p < s->v + 4; p++)`, and a
  row with an index that is not a constant, `p = m[i]`.
- A pointer moved on by a number that is not constant and assigned, as the middle in a
  binary search, but for `p + i` where `p` is a counted parameter or has a `lin` fact.
- `p[i]` for a pointer into a named array that moved, with an `i` that is not constant.
- `f(p, m)` for a pointer into a named array and a count `m` that is not constant.
- `f(p + (i + 1), n - (i + 1))`: the index has to be an integer object (`i++` first).

## `long double` (stage 36)

Programs of the profile compute with `long double` (binary128) wherever they may with
`double` (stage 31), on both targets. As there, the check is on the program the
compiler takes, and the functions for the operations are functions of the program,
checked like the others. Three things kept them out.

- **The halves of a value.** `mk128`, `lo128` and `hi128` reached them through a
  pointer converted to `unsigned long long *`. In the core program a `long double` is
  a structure with the members `lo` and `hi` (`Elab.Fp.ldDef`), and the functions now
  name them. C cannot write the tag of that structure, so the C text of the
  functions has another one (`Elab.Fp.qTag`, `helperProgram`). `fp_correct128` asks of the
  program that it has the structure; it now asks where the members are
  too (`Front.Fp.LdOk`), which every program of `elabProgram` satisfies
  (`startProgram_ld`), so no theorem about a source program changes.
- **Pointer parameters** of `unpackq`, `shlq`, `shrq` and `mulw` are checked not to be
  null, as those of `unpack` are: `*(1 / (h != 0), h)`. Two compound assignments through
  them are written out, since the profile has none on 64-bit integers behind a pointer
  on RV32. The proofs of the functions (`shlq_ok` and so on) hold as they did, but for
  these two steps.
- **Conversions to integer types.** Only `--checked` and `--safe` checked that the type
  has the value, by two comparisons and with a temporary object, so the program with
  checks was another one than the source gives, and nothing was proved of the check.
  Now every program calls `q2ic` and `q2uc`, as it calls `d2ic` and `d2uc` for `double`.
  They take the limits of the type in words of 64 bits, compare the encoding
  with them (`in128`) and divide by zero outside them. `fp_checked128` is the theorem, the
  surface semantics and its proof have the same call (`FOp.callOf`), and the elaborator's
  second mode for it (`conv`) is gone. `driver_compileChecked_src`, the theorem for
  `--checked`, no longer asks that the program be the one without these checks.

The elaborator's object for a `long double` in a compound assignment (`.wide`) is in the
profile like the one for a `double`, so both programs have the same objects, and
`relProgram` relates them; no check of a floating operation is one that can fire
where the source has a meaning.

Tests: `ldouble*.c` in `tests/Run/safe` and `tests/Run/safe/trap`; `gen_safe_floats.py` and
`gen_safe_traps.py` have the type.

## The gaps of stage 35 (stage 37)

**`p - s` for the elements of a counted parameter**, as in

    const char *p = s;                       while (s < e && *s == ' ') s++;
    while (n && *p) { p++; n--; }            while (e > s && e[-1] == ' ') e--;
    return p - s;                            return e - s;

C defines the difference if both point into one array and the result is a value of
`ptrdiff_t` (§6.5.6p9). Both are now known for these:

- **The distance.** Every aggregate of the profile has a size that `ptrdiff_t` can say
  (`smallTy`, asked where it is declared), and the invariant says so of each object
  (`HoldsG`). Elements that lie one after the other are in one object (`Fwd.small`), so
  their distance is a value of `ptrdiff_t`, although the check does not know which
  array it is (`sameArr_dist`). An array of more than half the address space is no
  longer in the profile.
- **The relation.** `p = s` gives `s` the fact `upto p 0`. A move of `p` by a constant
  used to end the facts that speak of `p`. Now it changes them, `upto p e` to
  `upto p (e + c)`, if there are elements at the places that `p` passes (`Scope.slide`,
  `FactOK.shift`). Both pointers have to be to a `const` type or both not.
- **Null pointers.** `p = s` holds for a null `s` with `n` 0, so `upto` has a flag that
  says whether the pointers are known not to be null; `<` and `-` need it, and
  where it is not set the check is `1 / (s != 0)`. (`p - s` for two null pointers is
  undefined in C17.)

**`e--` where another pointer is known to be before `e`.** With `upto e k` for a pointer
`s`, there are `k` elements right before `e` (`Scope.back`, `back_ok`), so `e--` and
`e[-1]` need no first element of an array to compare with. The check in front of them is
`s < e`.

**Checks against another pointer say what the program says already.** `y` in `upto y e`
need not be the end of the array: `q = p + 1; ... *p` may be right where `p == q`. A
check `p < q` there would end the program without need, and the pass of stage 35 could put
one in. It now does so only where a condition around says the same (`Env.less` in
`Front.Moves`): in the body of `while (p < q)` or `for (; p != q; )`, in the right operand
of `p < q && ...`, as long as neither is assigned. There is one exception. If a function is
not in the profile with these checks alone, the pass tries again and also checks against a
pointer `y` whose one assignment is `y = p + n` for a parameter `p` counted by `n`. That is a check
against the count, with the meaning of stage 11, as long as the function has not made `n` smaller and left
`p` where it was before that assignment; then the check ends the program too early.

**An array that is filled only through a pointer that moves**, `int a[5]; for (p = a; p <
a + 5; p++) *p = 0;`. The check follows the loop iteration by iteration, as it does for
an index (stage 14), if something of an array of the function is unassigned there
(`follow`, `sound_follow`). It knows when the loop ends because both pointers of the condition are at places
in one array that their facts say exactly (`Fact.exact`, `known_ok`): `b` elements before
and `e` from it on, and `b + e` the length. There is no new fact. At most 1024
iterations; `while` and `for`, not `do`.

**Values of structures.** `mk(4).in.y`, a member of a member of the value of a call, is
`(*&lv).y` for an object of the elaborator, and `*&lv` was not an lvalue of the profile;
now it is `lv` (§6.5.3.2p3). And the value of a compound literal with more than one member,
`return (struct c){x, y};`, was outside, since the check knew only one assignment before
the address (`chkAfter`).

**Left out, and what it would cost:**

- **An array turned round in place**, `while (p < q) { t = *p; *p++ = *q; *q-- = t; }`.
  In the last iteration `q--` goes to the element that `p` has just left, so the check has
  to know of an element before `p`. That is a fact of a new kind, `own b e` with `b` elements before the
  pointer and `e` from it on, in place of `own e`; and since `p` may then be behind `q`, a relation that
  allows a distance of -1. Every theorem about facts has a case for it (`FactOK`, `step`, `shift`,
  `below`, `above`, `meet`, `widen`, and what the comparison with the source says):
  about 500 lines, and it brings this one idiom. Over an array that the function names, the
  idiom is in the profile since stage 35 (`tests/Run/safe/move_string.c`).
- `p - s` where one is a pointer to a `const` type and the other is not: `upto` would
  need to say that the elements may be read only.
- An array filled by a `do` loop, or by a function that has a count.

Tests: `move_length.c`, `move_fill.c`, `value_member.c`, `literal_value.c` in `tests/Run/safe`,
`trap/move_length.c`, `reject/move_reverse.c` and `reject/move_fill.c`; `gen_safe_moves.py` has the new forms.

## Pointers in objects (stage 38)

    struct node { int key; struct node *left, *right; };      static struct node *freelist;
    pid->params = params;                                     struct event **p = &s->agenda;

So far an object of pointer type is one that the function declares, and the scope of the
check says where it points. A pointer that is a member or an element, or an object of static
storage duration that is assigned, is changed by other functions and through other
pointers, so what the check knows of it has to be the same at every time: an invariant of
the memory.

### What the held-out programs ask for

The 80 programs of `tests/Heldout` and `tests/Heldout2` were read by the check and by a
script that lists what their types and expressions use. 4 are in the profile on RV64 (2 before stage 37, whose rules
for values of structures brought `orbit` and `2/20_othello_ai`; the second is outside on
RV32, where its index has 64 bits). The first reason of the others, and
what else each uses:

- **A**: pointers to objects as members or elements, or pointers to pointers (52 programs);
- **U**: a subscript of, or a step from, a pointer that has no count: a parameter without
  `__counted_by`, a member, a string (67);
- **V**: objects of type `void *` (29); **F**: calls through pointers to functions, or
  such pointers in objects (19); **P**: conversions between pointer types, or of integers to pointers (16); **N**: unions (5).

| program | outside because of | also uses |
|---|---|---|
| `arena` | object of type `struct arena *` | A P U V |
| `avl` | object of type `struct node *` | A |
| `bank` | object of type `struct sim` | A |
| `base64` | object of type `char const *[10]` | A P U |
| `bf` | object of type `struct {…}[5]` | A U |
| `bignum` | pointer into an array assigned (`big_dec`) | U |
| `bitpack` | object of type `struct {…} *` | A U |
| `calc` | object of type `struct {…}[15]` | A |
| `calendar` | object of type `char const *[8]` | A U |
| `crc` | object of type `struct algo[3]` | A F V |
| `fft` | subscript of `x`, which has no count (`fft`) | U |
| `fmt` | object of type `struct sink *` | A P U V |
| `framing` | object of type `void const *` | F U V |
| `grid_path` | **in the profile** |  |
| `heap` | object of type `struct task[6]` | A F U V |
| `huffman` | object of type `char const *[4]` | A U |
| `hull` | subscript of `p`, which has no count (`sort_points`) | U |
| `ini` | object of type `char const *[4]` | A P U V |
| `ipudp` | object of type `char const *[5]` | A U |
| `json` | object of type `char const *[12]` | A U |
| `life` | `pattern` moves and has no count (`stamp`) | U |
| `lisp` | object of type `struct {…}[8]` | A F N U |
| `lru` | object of type `struct cache` | A P U V |
| `lu` | subscript of `perm`, which has no count (`lu_factor`) | U |
| `lzss` | object of type `char const *[8]` | A U |
| `malloc` | object of type `struct block *` | A P U V |
| `orbit` | **in the profile** | F |
| `pid` | **in the profile** |  |
| `raster` | array that may be read before it is assigned (`flood`) | U |
| `regex` | object of type `struct {…}[15]` | A U |
| `regs` | volatile object that is no device register | P V |
| `sched` | object of type `struct thread[5]` | A U |
| `sha256` | subscript of `p`, which has no count (`compress`) | U V |
| `sort` | `a` moves and has no count (`swap_bytes`) | A F U V |
| `stackvm` | object of type `struct {…}[7]` | A U |
| `strmap` | object of type `struct {…}` | A U V |
| `uart_ring` | volatile object that is no device register | U V |
| `utf8` | object of type `struct {…}[8]` | A U V |
| `vending` | object of type `struct {…}[6][4]` | F |
| `wrap` | object of type `struct word` | A U |
| `2/01_uart_driver` | object of type `struct uart` | A U V |
| `2/02_hdlc_link` | object of type `struct Wire` | A F U V |
| `2/03_ipv4_responder` | subscript of `p`, which has no count (`get16`) | P U |
| `2/04_lzss_codec` | object of type `struct matcher` | A U |
| `2/05_myers_diff` | object of type `struct {…}` | A U |
| `2/06_chacha20_poly1305` | subscript of `p`, which has no count (`load32_le`) | U V |
| `2/07_sha256_hkdf` | object of type `void *` | P U V |
| `2/08_json_reader` | object of type `struct {…}[10]` | A N U |
| `2/09_ini_config` | object of type `struct {…}[8]` | A F U V |
| `2/10_nfa_regex` | object of type `struct regex` | A U |
| `2/11_tiny_lisp` | object of type `struct {…}[14]` | A F N U |
| `2/12_expr_vm` | object of type `struct {…}[11]` | A U |
| `2/13_avl_intrusive` | object of type `struct mm` | A P U |
| `2/14_tlsf_alloc` | object of type `struct {…}[100]` | A P U V |
| `2/15_astar_grid` | object of type `char const *[16]` | A F U |
| `2/16_hull_geometry` | subscript of `p`, which has no count (`sort_points`) | A U |
| `2/17_fft_spectrum` | subscript of `x`, which has no count (`fft_execute`) | U |
| `2/18_least_squares` | subscript of `x`, which has no count (`nrm2`) | U V |
| `2/19_pid_motor` | object of type `struct {…} *` | A |
| `2/20_othello_ai` | **in the profile** |  |
| `2/21_rtos_sched` | object of type `struct msgq` | A F U V |
| `2/22_tcp_fsm` | object of type `struct Tcb[2]` | F U V |
| `2/23_calendar_dates` | subscript of `out`, which has no count (`expand`) | U |
| `2/24_loan_ledger` | object of type `struct {…}[10]` | A U |
| `2/25_reed_solomon` | subscript of `p`, which has no count (`poly_eval`) | U |
| `2/26_btree_index` | subscript of `p`, which has no count (`rd32`) | A F U V |
| `2/27_mini_printf` | object of type `struct out *` | A F P U V |
| `2/28_archive_reader` | object of type `struct File[2]` | A P U V |
| `2/29_strbuf_tests` | object of type `struct test_case[2]` | A F P U V |
| `2/30_ima_adpcm` | subscript of `in`, which has no count (`encode_block`) | U |
| `2/31_lru_cache` | object of type `struct cache[2]` | F U V |
| `2/32_bignum_rsa` | address of an unassigned object passed (`bn_powmod`) | U |
| `2/33_markdown_html` | object of type `struct {…}[12]` | A U |
| `2/34_cpu6502` | object of type `struct cpu const *` | A U |
| `2/35_raster_canvas` | object of type `struct Canvas` | A U |
| `2/36_kalman_tracker` | address of an unassigned object passed (`tracker_update`) |  |
| `2/37_utf_transcode` | object of type `struct {…}[8]` | A P U |
| `2/38_elevator_sim` | address of an unassigned object passed (`main`) | N |
| `2/39_table_query` | object of type `struct {…}` | A F N P U |
| `2/40_i2c_sensor` | object of type `struct i2c_pins const *` | A F U V |

**A alone** brings few: of the 52 programs, 48 also use one of the others, 47 of them **U**. The four that use
only A are `avl`, `bank`, `2/19_pid_motor` and `calc`, and `calc` steps through a
string by a pointer of static storage duration, which is a string without a count. So this stage would bring **three**
programs. This is a prediction, from reading them against the rules below, and not a test: `avl` (a tree over a
static array of nodes, with a free list and `struct node **`; its `n->left = n->right = NULL` also needs
an assignment of a pointer inside an expression, which the profile has not), `bank` (a list of events in a structure,
inserted through `struct event **`) and `2/19_pid_motor` (a pointer to parameters in an
automatic structure). With pointers to functions in constant tables `vending` would be
the fourth. The 48 others need it too, but it is not enough for any of them.

**What should come after it, or before it, is U.** It stands in the way of at least 67 programs (the script
looks at parameters and members only, not at objects of the function such as `p` in `crc`), and
alone in the way of 11. Two parts of it differ much in cost:

- **Counts that the compiler finds.** The programs have no `__counted_by`, but most of
  their functions are `static` and take `T *p, int n`. As for out-parameters
  (`outsOf`), the compiler can try the pairs of a pointer and an integer parameter, keep those with which
  the function and its callers pass the check, and put in the checks that belong to them.
  The declaration is only read by the elaborator and the check, so this needs no new
  proof of the profile. As a test, a script wrote `__counted_by` before every pointer parameter
  that an integer parameter follows, in copies of the programs: `fft` is then in
  the profile as it is, and `hull` has 8 of its 10 functions in it instead of 5. It also makes
  others worse (`life`, `2/32_bignum_rsa`), where the integer is no count, so the search is necessary. What a
  wrong guess can do is to end a program that has a meaning, with status 134: the
  count then says more than the source, and the relation to the source is "checked", not "sure".
- **Strings.** `const char *s` read up to its null character. A pointer into a `const`
  array of static storage duration that has a null character at its end or later stays
  one, since the array never changes; `s++` is defined where `*s != 0`, which can be checked.
  This is a kind of pointer of its own, also for members and tables of strings.

Then counts for members (`struct { T *buf; size_t len; }`), where both change together, and `void *` as a
pointer to bytes.

### The invariant

**A pointer that is stored in an object, and is assigned, is null, or points to an
object of its type of static storage duration, or to a part of one; and if the type it points to is not
`const`, the object is not.**

Let `Θ` say the type of each allocation, as now, and let the first `G` allocations be those of the
objects of static storage duration. For a value `q` of the type pointer to `U` qualified `c`:

    Stat Θ U c q  :=  q = null  ∨  ∃ id < G, ∃ o,  q = ⟨id, base id + o⟩  ∧  Sub (Θ id) o U  ∧  (c = false → the object is not const)

This says nothing about the memory: these objects live as long as the program (§6.2.4p3), do not
change their type or address, and all of what they contain is assigned from the start (§6.7.9p10).
So it is also said of a value in a register, of a structure value (`AggVal`), of an argument and of a result,
and no later action can make it false.

It could be weaker: "an object that lives at least as long as the holder". That was
considered and is not the way taken first. The holder of `s->next = n` is known by a pointer, and the
check would have to know for each pointer which block its object belongs to, and each
function would have to say in its interface which of its parameters outlives which (`pid_reset(pid, params)`
stores one parameter in the other). The proof would be about sets of allocations at every store, call and end of
a block. Static objects need none of that. What is lost is a list whose nodes are automatic objects,
and a structure that holds a pointer to an array of the function that declares both.

**How it is kept:**

- **At a store** `lv = e` to a member, an element or an object of static storage duration of pointer type, `e` has to be
  *static*, which the check decides by its form: a null pointer constant; the address of an object of
  static storage duration or of a part of it, `&pool[i]` with a checked index, a string literal; the
  value of another stored pointer; the result of a call, which has this property already (stage 25);
  `&p->m` or `&p->v[i]` for a static `p`; `c ? a : b` of such; an object of the function of pointer type that was last assigned a
  static value (a flag in its entry of the scope, met at joins); a *static parameter*.
- **Static parameters.** `insert(n->left, key)` returns `n`, `schedule(s, ...)` stores `&s->pool[i]`. That a
  parameter only ever gets static pointers is found as out-parameters are
  (`outsOf`): start with all, drop those for which a call passes something else, until nothing changes; the
  check of each call then asks for it. The caller's object that is no static one, `set(&x)` for an automatic `x`,
  stays allowed for the others.
- **At the end of a block and at a return** there is nothing to check: no stored pointer points to
  an object that ends. This is the reason for the choice.
- **Structures** are assigned, passed and returned with their pointers. An automatic structure has its members
  assigned one by one, as now; a pointer that is unassigned is not read.
- **At the start** the initialisers have to be null or addresses of the right type (`globPtrOk`, for
  members too).

**What the check knows of a pointer that is read** from an object: null, or a whole object of its type that is
assigned. So `e->m` for a read pointer `e` is checked for null, as a parameter is (stage 17), and the lvalue is a
part of *some* object of the type: a place without a name. The check needs no more of it, since all static objects are assigned
completely and stay so. Nothing about aliasing is assumed: a store through one name leaves every
other static object of the types it had.

**Pointers to pointers** come with it: `struct node **pp` points to an object whose only part
is a pointer. An object of the function whose address is taken, `take_min(r, &m)`, has to hold a static pointer from then on.

**Pointers to functions** as members would be the second part: null or a function of the program of that type.
A call through one has to be allowed for every such function, as for parameters that are
pointers to functions now, and has no bound on its memory (`--bounded`).

### The run-time cost

- **None in space**, and no object is added: no pointer gets wider, no count is stored.
- **One check for null for each `*e`** of a read pointer. It is what a parameter has now: 17 instructions, one of them a division,
  by the code of `int get(const struct node *n) { return n->key; }` on RV64 with and without `--safe`. In `for (p = head; p; p = p->next) s += p->v;` that
  is two checks for each node.
- **Chains cost more.** The check evaluates `e` twice, `*(1 / (e != 0), e)`, so `a->b->c->d` has 7 checks,
  2^k - 1 for k arrows. A program can avoid it by naming the pointers. Better would be a check that
  evaluates once; the core has no expression for it, and one that is new would have to go through the compiler's proof. This is
  to be decided when the programs show it matters; `avl` has chains of 2.
- A pointer of the function that has just been checked could keep that knowledge in the scope, as moving pointers do. This would also
  remove checks that parameters have today. It is not part of this stage.

### What stays out

- **Lists and trees over static arrays of nodes are in**: this is what the stage is for. The array is
  an object of type `struct node[256]`, and the free list holds the addresses of its elements. A node that is
  back in the free list and still used through an old pointer is an error of the program that this does not find:
  it reads an object of the right type, and C defines that.
- **Pools like malloc's stay out**: `static char heap[N]` cut into blocks that are used as other types
  (`malloc`, `arena`, `2/14_tlsf_alloc`). The invariant is that an object is only accessed with the
  type it was declared with, and this is what makes one statement about all static objects possible. In C too, an object declared as an array of `char` has
  that effective type (§6.5p6, p7). `container_of` (`lru`, `2/13_avl_intrusive`) stays out for the same reason: it goes from a member to the structure through `char *`.
- **Pointers to automatic objects** in objects: a list on the stack, `struct buf b = {local, 0}`.
- **Counts**: a read pointer is one to one object. `s->buf[i]` and `names[i][j]` need U above. So a table of strings can be declared, indexed
  and passed on, but its strings not read beyond their first character; **arrays of pointers are of little use before strings are.**
- `p - pool` as the index of a node, and `<` of read pointers: the check does not know that both are in
  one array, only that each is in some.
- `void *`, unions with pointers in them, `volatile` pointers, conversions between pointer types.

### The proof, and the order

This was the plan; what was done is below. The part of the proof that grows is the layout (`Leaf` has a case for pointers), the invariant (`HoldsG`: what an assigned pointer
holds is `Stat`), the values of structures, loads and stores of pointers through a place without a name, start-up, and the static
parameters in the interface of a function (`Sig`). The theorems about a program should keep their statements. An estimate from stages 31 to 37: 2500 to
3500 lines, in three commits that are each complete:

1. members, elements and objects of static storage duration of pointer type, in static objects (`avl` without `&m`);
2. automatic structures with pointers, pointers to pointers, static parameters (`avl`, `bank`, `2/19_pid_motor`);
3. pointers to functions in constant tables (`vending`).

### What is done: stored pointers

All three parts.

**The invariant** is `PtrInv.ok U c q`, for each pointer `q` to `U` that an assigned part of an object holds (`HoldsG`) or
a structure value has (`AggVal`). The class leaves open what it says; the proof of the profile takes `StaticP`,
"null, or a part of an object of static storage duration, of the type `U`, not `const` unless `c`".
It says nothing of the memory, so nothing the program does ends it. (For strings, the same place can
say more of a `const char *`: that a null character follows.) Any object of pointer
type has the size of `unsigned long`, so a pointer in an aggregate counts as an integer object of that type wherever only the
bytes matter: which parts are assigned (`Leaf`, `Var.done`), and that a store changes no other part.

**Cells.** No flag says that a pointer of the function is static. Instead such an object is taken for an *array of one
pointer* (`cellTy`): the same bytes, size and alignment, and `HoldsG` then says of it what it says of a pointer in a
structure. So objects of static storage duration of pointer type, objects of the function and static parameters need no
rules of their own: they are read (`ptrLoad`) and assigned (`ptrAssign`) as elements are, also inside an expression
(`for (; n; n = n->next)`), and where two paths meet, what is known is met as for any array. The ghost typing gives the
object its type when it comes into scope (`Var.move`, `CellP.cell`), as for the pointers that move.

**Which objects are cells** is found from the form of the program (`cellsIn`, `statsOf`), and nothing depends on it but
what is accepted: one that is assigned static pointers only, and whose value is stored, returned or passed for a static
parameter, or that an expression assigns. The others stay as they were, so they may point to automatic objects.
A parameter is static if every call gives it a static pointer; the check asks it of each call, for an argument of the type
of a cell (`argTy`, `StArgs` in the proof). A function whose address is taken has none.

**Objects without a name.** `n->left->key` starts from a stored pointer. The lvalue has a judgement of its own
(`chkFar`, `sound_far`): it gives a type and whether the object is `const`, and what it designates is a static
pointer to that type (`FarPost`), since a part of an object of static storage duration is one (`StaticP.sub`). A read then
needs only that all of these objects are assigned (`Scope.globsLive`), and a store leaves every object one of its
type (`Pointee.store`), so the scope stays as it is. Bit-fields and floating members keep the address in the elaborator's object
(`Adr.far`).

**The check for null.** The elaborator writes `*(1 / (p != 0), p)` for every pointer that is read from an object, not
only for one with a name (`Elab.heldPtr`). The proof that this ends the program only where `*p` is undefined
(`Rel.checkPtr`) takes any `p` whose evaluation changes nothing, and that of the check uses that a second evaluation gives
the same (`evalRv_mono`).

**Start-up** has one case less: a pointer of static storage duration is an aggregate too, and its initialisers, the addresses
among them, are stored as they come (`initOk`, `globPtrOk`), in structures and tables as well.

**Pointers to pointers** need no rule of their own but that a pointer may point to a pointer type (`okPte`): an object of
type `struct node *` is a part of a cell, of an array or of a structure, and what is stored through `struct node **` is a static
pointer, whoever holds the object. So `&m` is passed for a cell `m` (`objIs`), also unassigned for an out-parameter, and one whose
address is taken has to be a cell: a pointer that may point to an object of the function is not given away by its address.

**Pointers to functions.** `StaticP` has a second case: a pointer to a function of the program of the type `U`
without counts (`FunPt`). It says nothing of the memory either, so tables, members and assignments of such pointers come with the rest:
start-up stores the address of a function as that of an object (`globPtrOk`), and the name of a function and a parameter
that is a pointer to one are values (`chkRv`). A stored pointer may be null, a parameter may not (`Var.fn`). So the call `t[i](x)` is guarded
as `*p` is, `(1 / (t[i] != 0), t[i])(x)`, by a pass before the check (`Front.Calls`), and the
comparison with the program without checks takes the guard, because a call through a null pointer is undefined (`Rel.callPtr`, §6.5.2.2p1). The arguments
are checked as in a call through a parameter (`ptrFnCall`): no function of the type may keep the pointer it is given.
An object of a function that is a pointer to a function is always a cell.
A stored pointer is not passed for a parameter, which is called without a check, and `(*t)[i++](x)`
and the like stay out, since the check evaluates the pointer twice. As before, a program with a call through a pointer has no bound on its
memory.

**Not accepted** although the invariant would allow it: `f(x)->m` and `(p = q)->m`, where the pointer is no object and
its evaluation cannot be repeated for the check. The program has to name the pointer.

### Programs that run forever

What `--bounded` promises of a control loop, as `while (1)` in `main`:

- *It never fails*, whether `main` returns or not (`compileBounded_correct`, `driver_compileBounded_src`). That includes that a check ends it with status 134.
- *It does what the source does* (`driver_compileBounded_loop`): if the program, whose `main` has no parameters, makes any number of turns of a loop in the surface semantics (`LProg.Reaches`,
  `safecc/Front/Sem/Loop.lean`), the process runs forever and shows the accesses to devices that the source makes up to some turn, no others and no fewer; or, only with checks that may
  fire where the source has a meaning (`loose`), a check has ended it. This holds for every input with which the devices answer, and one executable serves them all.

The proof puts turns together that the simulation of the checks relates one by one, since each of them completes (`Guard.loopAt_rel`, and `Guard.Zero.loopAt_zero` for the objects that are set to 0).
So a check that cannot fire in an execution that completes never ends a loop whose turns complete, wherever in the turn it stands. What is left is a turn that does
not complete; there the theorem speaks of everything up to the last turn that did.

The loop may be a `while`, `do` or `for` statement, in `main`, in an `if` there, or in a function that `main` calls, directly or through others. With checks put in, a call
may have another form, with a cast or a comparison around it, so the theorem says only that the machine with the checks gets as far (`Machine.Gets`), not that the
statement with them is one that comes to a loop. Not yet: a loop in a `switch`, or one that the body of another loop reaches after some turns (item 16 of
docs/planning/08-open-work.md).

### Where the checks stand

A check of a pointer or of an index stands where the pointer or the index is evaluated, before the operands after it.
If one of those calls a function that does not return, the check ends a run that would never have reached the access: `*p = f()`, `a[i()] = f()`, `h(f())`.

For `*` and `[]` C allows that. The operator `*` (§6.5.3.2p4) and the addition in `E1[E2]` (§6.5.6p8) are what is undefined, both are in the left operand, and the
order of the operands is unspecified (§6.5.16p3); safecc evaluates the left one first. The semantics here is more lenient and has the undefined behaviour at the access.
A call is different: its arguments are evaluated before it (§6.5.2.2p10), and only the call is undefined, so the check of a stored pointer to a function
is too early if an argument does not return.

Counted on RV64: of the 894 checks in the 14 held-out programs of the profile, 51 have a call of a function of the program in a later operand (in 11 of the programs), and 20 of the 747 in the
programs of `tests/Run/safe` that return. Most of these calls surely return, which the check does not know.

What was considered:

1. *Leave them, and let `--profile` tell the programs without such a place apart*: not done, a distinction of little use.
2. *For a call, test the target in the back end, at the call.* Then the check is where C has the undefined behaviour, and `t[i++]()` and passing a stored pointer on would be possible, since the
   pointer is evaluated once. To be done as a step of its own.
3. *For `*p`, test the address at the access*: a member of a structure that a null pointer points to can lie above the first page, so the address does not tell. And at the access of an element nothing is known of the bounds.
4. *Evaluate the right operand first, into a temporary*: a new object in the core program, so the simulation would need a relation of memories, and the proof of the elaborator fixes the order.

## Counts for pointer parameters (stage 39)

Three ways to know how many elements a parameter without `__counted_by` points to.
From here on the 80 programs of `tests/Heldout` and `tests/Heldout2` guide the work on the
profile, so **for the profile they are no longer held out**: a number of them that
is in the profile says what was aimed at, not how the profile does on programs it has not seen.

**What the programs have** (a script over the core programs; 418 parameters are indexed or moved, or passed on to one that is):

| | parameters |
|---|---|
| indexed, moved or passed on | 418 |
| every caller knows how many elements it passes: an array, a part of one, its own such parameter | 292 |
| ... and at every call it is a constant | 242 |
| ... the same constant at all calls | 158 |

For the 11 programs that lack nothing but counts, the callers know all of them in 10 (not in `bignum`).

**(a) Hidden parameters.** Each such parameter `p` gets two more, the elements before and
from `p` on, and each call passes them. The check is then about the array that was passed, so it ends
no program that has a meaning, and there is no guess.

- *Are the addresses a hard obstacle?* No. They are for all programs, since a program can look at an address, but one of the
  profile cannot. What stands in the way is that a hidden parameter is an object
  in the core semantics: the objects after it get other numbers and, on the stack, other addresses. Two ways around it
  fail. The count does not fit beside the pointer in the padding of its object: a structure of both has
  16 bytes on RV64, and the slot of 16 holds 15. And objects of static storage duration for the counts, which would move
  nothing but the top of the stack, are wrong for a function that is active twice.
- *What the simulation needs.* A relation of memories in place of equality: a map of allocations, the
  same contents, pointers that correspond at the same offset. The lowering of 64-bit integers has such a map (`Wide.MR`), but its
  objects keep their addresses. Here they move, so the bytes of a stored pointer differ, and the
  relation has to know which bytes are pointers, and that no integer is read from them. The check of the profile
  implies that, but the simulation does not use it so far: it is proved for all programs that `relProgram` accepts.
- *How many lines:* 4000 to 5000. For comparison: the relation and the actions on it are 3500 lines in `Wide`, and the simulation here has
  3300, of which every lemma says that the memories are equal. The check itself needs little, since a hidden count is a count.
- *For stage 38?* Hardly. Its pointers point to static objects, and nothing moves. The relation would help if stored
  pointers had counts in a table beside them.
- *Calls through pointers to functions:* the type decides. If one function of a type that has its address taken needs
  the counts, all of them get them, and every call through a pointer of that type passes them; there is no conversion between such types in the
  profile. A caller that does not know a count makes the program one outside the profile.
- *Sure* in the sense of stage 32 are the checks for a whole array of one dimension only, as for arrays now, and to say that the proof has to
  carry what was passed from the call to the check, another 400 lines or so.

**(b) Counts found by name**, from the integer parameters, as suggestions to the user. No new proof, but a guess. Many functions have nothing to
suggest: `poly_eval(p, deg)` reads `p[deg]`, so the count is `deg + 1`; `convex_hull(p, n, hull)` writes up to `n + 1` elements of `hull`; `expand(out)` has
no integer parameter. What made two programs worse in the trial of stage 38 was a neighbour that is no count, beside a pointer to *one* object:
`alive(const Board *b, int x, int y)` in `life`, and `bn_bit(const bn *a, int i)` in `2/32_bignum_rsa`. Then every caller fails, since it passes one object for `x`.
The rule that the function must index the parameter excludes both.

**(c) Sizes from the callers, as constants.** Where every call passes the same constant number of elements, that number is a fact about the
program, not a guess, and nothing has to be passed. The parameter is then what `T p[static N]` declares (§6.7.6.3p7), with the check
`i < N`, and the check of each call confirms it. Both programs have the same objects, so the simulation stays as it is. This is 158 of the
418 parameters. A copy of the function for each constant brings it to 242; the copies are functions of their own, for which the comparison needs a rule.
The elements before `p` have to be constant too, or a valid `p[-1]` would end the program. Cost: 900 to 1300 lines, most of them for a constant
count in the check and its proof, which `T p[static N]` needs anyway.

**What counts bring.** A prototype outside the repository added the counts to the core programs as real parameters, which is (a) without its proof, and asked the check of today:

| | in the profile, RV64 |
|---|---|
| now | 4 of 80 |
| with every count that the callers know | 5 (`fft`) |
| with all automatic arrays and structures taken as assigned, without counts | 5 (`2/36_kalman_tracker`) |
| with both | 10 (also `lu`, `2/17_fft_spectrum`, `2/23_calendar_dates`, `2/32_bignum_rsa`) |

So **counts alone bring one program, however they are found.** The next obstacle is the same in `hull`, `lu`, `2/17`, `2/23` and `2/32`: an array or a structure is passed to a function
that fills it, and the check does not know that it is assigned afterwards (§6.3.2.1p2). An out-parameter may be such an array if the function fills all of it by a loop up to
a constant, which (c) provides and (a) does not. Or the program with checks sets automatic arrays to 0 where they are declared. C allows that, since a program that reads
an unassigned element has no meaning; it costs time at each entry, and the simulation needs a relation again, but one with the same addresses.
The prototype took objects as assigned by making them static, which gives `hull` and `2/38_elevator_sim` another error, of the sequencing check, that
the real programs would not have; so they may come in too. No program of the prototype was compiled or run.

**Recommendation: (c), then arrays that a function fills, then this count again.** Hidden parameters are the better
idea than guesses, for the reason that makes them good: the size comes from the one who knows it. But 242 of the 292 sizes that they would carry are constants,
and those need no parameter, no second memory and no new simulation. (a) is worth its 4000 lines only for the other 50 parameters, and should wait until
they stand in the way of programs. (b) should not be built for its own sake: at most a hint of `--profile` for the parameters that (c) leaves.

### Step 1: constant sizes from the callers

    static int sum(const int *p) { ... p[i] ... }       static int at(const int a[static 4], int i);
    int a[6]; ... sum(a) ... sum(b.v)

**The count.** A parameter with a constant number of elements is one with a count whose name is a number,
`(p, ".sz.6")` in `FunDef.counts` (`szName`, `szOf`; no identifier of C starts with a dot). In the ghost
state the count of a name was the value of the parameter of that name; for these names it is the
number (`Typing.cnt`). So the rules and the proof of stage 11 hold for them, with these additions: an index
is checked against the constant as that of an array is (`Scope.sized`), also where it has a side effect,
`p[k++]`; `p` starts with the fact `base p N` (stage 35), or, if the function moves it, with `own N`; and an
argument has to have `N` elements, as for a constant count before (`Bound.lit`).

**The search** (`Front.Sizes.find`) runs if the program is not in the profile without it. For each parameter that is indexed or
moved, or goes to one that is, it takes the numbers that the calls show: the length of an array, of a
row or of a member, less a constant offset; 1 for the address of one object; that of a parameter that the
caller passes on. **It only proposes.** The numbers go into the program, and `Safe.check` asks for the elements at every
call, as for a declared count. If the search were wrong, the program would be rejected.

**Recursion.** A call in which a function passes on its own parameter unchanged says nothing in the search, so a
parameter that only such calls reach has no number. In the check, each call is checked with what the *caller's* parameter is known to
have; the proof is by induction on the calls that are running, and starts with one from outside. Where a
recursion passes `p + 1`, no constant holds and there is none.

**Functions whose address is taken are left alone**, whatever the others of their type do: a call through a pointer
passes no number, and `chkFnArg` rejects the address of a function with a count. With `static`
such a function is therefore outside.

**Different constants.** If the calls show different numbers, all of them have the elements up to the smallest, `n`. That is used for
constant indices below `n`, which need no check, and for passing the parameter on. **It is not used for an index that varies**: a check against the
smallest would end a valid program that reads further in the call with the larger array, so
the program is rejected instead (`reject/size_differs.c`). The same holds where the calls pass `a + 1`: `p[-1]` would have a meaning.

**`static`** in the brackets is an annotation: the number is a condition on every call, also where the function does not
read so far (`reject/size_static.c`). Its size is evaluated as that of an array at that place (`staticSizes`); one that
cannot be is an error. As with `__counted_by`, an index that varies is checked against the number that is written, though C lets the array be larger.

**Which checks are sure.** None is, so far, in the sense of stage 32, so a program that needs one is "checked". In
the 80 programs the search finds 221 parameters, 150 with one number at all calls, and at **127** of these every call passes a whole object of one
dimension, or such a parameter: there a check that fires means that the program reads outside the object, which has no meaning in the surface semantics either. To prove it, the
simulation has to know at the check where the call pointed `p`, and that nothing has changed `p` since. It knows
the types of the objects of a function, but not their values. That would be an invariant of its own, about 400 to 600 lines. No check is needed for a constant
index.

**The programs.** With step 1, `fft` is in the profile on both targets (status 124, as with gcc). 5 of 80 on RV64, 4 on RV32. The first reason
of the others is that of the table of stage 38, but for these, which get further:

| program | now outside because of |
|---|---|
| `hull` | subscript of `poly`, passed arrays of different sizes (`twice_area`) |
| `life` | `pattern` moves over strings of different lengths (`stamp`) |
| `lu` | address of an unassigned array passed (`lu_solve`) |
| `2/16_hull_geometry` | object of type `struct {...}` with a pointer (`convex_hull`) |
| `2/17_fft_spectrum` | address of an unassigned array passed (`find_peaks`) |
| `2/23_calendar_dates` | address of an unassigned array passed (`expand`) |

### Step 2: what a function has to fill

The prototype above took every array as assigned, and so did not say how many programs a rule for functions that fill an array would bring. Reading
the functions says it, and the answer is **one**:

| program | what the function does |
|---|---|
| `lu` | assigns all of `x[0]` to `x[N-1]` in a loop up to the constant: following the loop suffices |
| `2/17_fft_spectrum` | writes the peaks it finds and returns how many; the caller reads those |
| `2/23_calendar_dates` | the same with dates |
| `hull` | the same with points |
| `2/32_bignum_rsa` | assigns `*q` and `*r` only if they are not null, `if (r) *r = rem;` |
| `2/36_kalman_tracker`, `2/38_elevator_sim` | assign `*out` only if they succeed, and the caller tests what they return |

So three idioms are asked for beside the loop: **the first `k` elements** are assigned, where `k` is what the function returns or an
integer object, `out[n++] = v;` and `for (i = 0; i < n; i++) out[i]`; **assigned if not null**; and **assigned if the
result is not 0**. (This is what led to the two designs below.) The first is a relation between an array and an integer, like `lin` for pointers, with a check `i < k` where an
element is read (the design puts in none); and it is also what `raster` needs for its stack. The other two are flags on an out-parameter.

Tests of step 1: `size_calls.c`, `size_static.c`, `recursive/size_down.c`, `trap/size_index.c`, `trap/size_negative.c`, `reject/size_*.c` in `tests/Run/safe`;
functions without counts in `gen_safe_moves.py`.

### Step 2: automatic objects that are set to zero

    int perm[N];  int sign = lu_factor(lu, perm);        Report r;  if (!run(&sim, &r)) return 1;  ... r.end ...

An automatic object that the check cannot show to be assigned before it is read is set to zero where its declaration is reached, as
gcc does with `-ftrivial-auto-var-init=zero`, instead of rejecting the program. The rule covers all that the
alternative below follows with relations, and the two forms that it leaves for later (*assigned if not null*, *assigned if the result is not 0*).

**What C17 says.** An object without an initializer has an indeterminate value (6.2.4p6, 6.7.9p10): an *unspecified value* or a trap representation (3.19.2).
To read a trap representation is undefined (6.2.6.1p5), and so is to read an object that could have been declared `register`, whose address is never taken (6.3.2.1p2).
What is left is an unspecified value, and which one it is the implementation chooses each time (3.19.3): it may be 0.
Annex J.2 lists each use of an indeterminate value as undefined, without this distinction; it is informative, and under that reading zero is allowed too, as anything is. **So setting to zero never leaves C.** The two readings
differ in what it hides: by the first, a program without an error may be compiled; by the second, a program with one.

| object, or a part of one | reading it unassigned | zero | done |
|---|---|---|---|
| integer type but `_Bool`, address taken (`&x`, an array that is subscripted) | unspecified value: no trap representations here (6.2.6.2) | one of the values allowed | yes |
| `float`, `double`, `long double`, the same | unspecified value: each encoding is a value or a NaN | the value 0.0, allowed | yes |
| `_Bool`, the same | undefined if the byte is neither 0 nor 1, which nobody knows before | *defines* what may be undefined | yes, a hardening |
| pointer to an object, the same | may be a trap representation; also a pointer to no object is indeterminate (6.2.4p2) | *defines* it: a null pointer, and a later `*p` is caught by the check for null (stage 17) | yes, a hardening; proved, but no program reaches it before stage 38, since the profile has no pointers to pointers |
| structure with padding | the structure is never a trap representation (6.2.6.1p6), its members as above | each member is assigned 0; the padding stays unspecified, and nothing in the profile reads it | yes |
| union (stage 16) | as the member that is read | 0 in every member, since they have one size | yes |
| scalar whose address is not taken | undefined (6.3.2.1p2) | | no: rejected as before |
| structure whose address is not taken, `struct s t; t.x = 1; return t;` | undefined, if one takes the assignment to `t.x` as none to `t` | | no: rejected as before |
| object whose declaration a `goto` or `switch` jumps over | indeterminate all the same (6.2.4p6) | not reached | no: rejected as before |

An array that is subscripted could not be `register`: the conversion to a pointer computes its address (footnote to 6.7.1p6).
A compound assignment, a copy or an argument reads as well, with nothing else to say.

So there are two cases of hardening, `_Bool` and pointers: there zero does not choose between values that C allows but defines what C may leave undefined, as the checks do.

**What the user is told.** By Annex J.2 such a read is a mistake of the program; by the text of the standard it gives an unspecified value. Either way
the read is no longer found by a rejection. So `--safe`, `--bounded` and `--run --safe` name each such object on the error output, with status 0 all the same, and `--profile` does among its lines:

    safecc: lu.c: note: main: perm may be read before it is assigned; it is set to zero where it is declared (C17 6.7.9p10, J.2)

The core program has the names of the objects and not their lines, so the function is given. There is no option for the strict answer: whoever wants it takes the note as an error.

**Which objects.** If the program is not in the profile and is with all objects of the table set to zero, bisection looks for a small set of them that suffices, with some `k log n` checks for `k` of `n` objects (`Front.Sizes.program`).
An object that the check can follow is left alone. **At most 1024 scalars for one object** (`Front.Zero.most`), each stored by itself: a larger one is
rejected as before, with a note that says so. A loop would need a counter, which is an object that the program without checks does not have, and then the memories of the simulation differ in more than bytes; or a statement of its own in the core language, which every pass of the
compiler would have to carry. The limit needs nothing in the proof. An array of 1024 `char` takes 32 kB of code and 0.15 s to compile, and in a loop of 1000 iterations its million stores take less than 0.1 s under QEMU.

**The programs**, compiled with `--safe` and `--bounded` for both targets, by this compiler and by the one before from copies of the sources with the zeros written in, and compared with gcc:

| program | set to zero (scalars) | result, as gcc |
|---|---|---|
| `lu` | `x`, `perm` (5 each), `lu` (25) in `main`, `col` (5) in `check_inverse` | 41 |
| `2/17_fft_spectrum` | `peaks` (16) in `main` | 102 |
| `2/23_calendar_dates` | `when` (40) in `main` | 210 |
| `2/36_kalman_tracker` | the matrices `si` (4) in `tracker_update` and `inv` (4) in `main`, of 28 objects that could be | 60 |
| `2/38_elevator_sim` | the structure `r` (5) in `main` | 94 |

So **10 of the 80 programs are in the profile on RV64 and 9 on RV32**, after 5 and 4. `raster` gets as far as with the relations (its next reason is `bool *open = ...`), `2/32_bignum_rsa` to a string without a count
(`from_hex`), and `hull` stays outside, as its next reason is not an unassigned object but the count of `twice_area`. The others keep their first reason. The five are "checked", not "sure": for the checks they had, not for the zeros.

**The bound on memory** is the same: no object is added. **The time** is one store for each scalar, each time the declaration is reached, and the code is as long. The largest
object in the table has 40 scalars.

**The proof.** The check needs nothing new: an assignment of a constant to each scalar, as `= {0}` gives. Setting to zero is a pass on the core program *before* the
checks, and its proof is a theorem of its own, so the simulation of stage 32 keeps its equal memories:

1. `q`, the program from the source, returns `v`; then `q0`, the same with zeros put in, returns `v` with the same events. *New.*
2. `q0` returns `v`; then the program with checks does, or stops. *Stage 32, as it is*, with `q0` for `q`.

`relProgram p q` then says: `p` is `q` with checks put in, or `q0` with checks, for the `q0` that sets to zero what `p` does. **`driver_compileSafe_src` and `driver_compileBounded_src` keep their
statements, word for word**; the definition of `relProgram` under them accepts more.

For step 1 the memories are related: the same allocations at the same addresses, live, exposed and read-only alike, and *each byte of `q` is unassigned with 0 in `q0`, or both are equal*. For the values: equal, or in `q` a
character that carries an unassigned byte and in `q0` the number 0, or two structures related byte by byte. **Is the result of the surface semantics the same wherever it has one? Yes.** Reading an unassigned byte is undefined there at every type but the character types. Those give a
value that can only be copied; to compute with it, to compare or convert it to another type, or to branch on it is undefined. So in a run that has a result, no number, no address and no event comes from such a byte, and `main` returns an `int`.
Of a program that does read an unassigned `int`, the theorem says nothing, since the surface semantics is stricter than C there and gives it no result. That zero is right for it is the argument above, not a theorem. It still has the theorems that start at the core program: it never fails.

`Front.Guard.ZeroRel` has the relation and the primitive actions, `Front.Guard.ZeroSim` the zeros, the evaluation functions and `callFun_zero`, and `Front.Zero` the pass. They
are 2115 lines; the estimate was 850 to 1250 with tests. The primitive actions took twice as long as thought, since each of the 40 has its own lemma. The pass looks at the place of each scalar itself
(that it lies in the object and is aligned), so the proof needs nothing of the layout of types: after the declaration was reached the object is live, writable, large enough and aligned, and so the zeros can be stored.

**The time of the check.** Two things made it slow for some programs, before this stage too, and with several checks for one program they would have hurt more. A `for` loop with a counter was always followed iteration by iteration first; now
only if its body names another object that is not assigned, or a pointer moves (`Scope.follows`), and otherwise after the general rule has failed. And a parameter that points to a type with many scalars was tried as an out-parameter
in every program; now only if the program declares such an object without an initializer (`outCands`). The time of one check on RV64:

| program | before | after |
|---|---|---|
| `2/38_elevator_sim` | 27.7 s | 0.2 s |
| `2/36_kalman_tracker`, with its zeros | 16.8 s | 0.1 s |
| `fft` | 1.3 s | 0.3 s |
| `2/17_fft_spectrum` | 0.9 s | 0.1 s |

Tests: `zero/*.c`, `zero/recursive/calls.c`, `reject/zero_*.c` in `tests/Run/safe`, `safecc_tests/Guard.lean`; random programs of `gen_safe_zero.py` leave some elements unassigned and read them. Nine programs moved from `reject/` to `zero/`: they were outside only for
an object that may be unassigned.

### The time of the check, measured after stage 38

A sample of `safecc --profile` for the slow programs showed two causes.

**A search repeated at every call.** `outsOf`, the search for the out-parameters, gave a function from names to parameters. Compiled, such a definition
takes the name as one more argument, and does the search again each time the check looks at a call. One search takes
1 to 2 ms, the check of `kalman` some 15 ms, and about 95 % of the time went into the repetitions. `outsOf` gives a table now, as `statsOf` does
since stage 38, where the same mistake was found first; the head of `Safe/Check.lean` says so. And `Sizes.sized` says whether the
program is in the profile, so `Sizes.program` does not check it a second time.

User time of `--profile`, before and with the table alone (a shared machine under load):

| program | RV64 | RV32 |
|---|---|---|
| `2/36_kalman_tracker` | 6.3 s, 0.56 s | 20.1 s, 0.99 s |
| `lu` | 2.2 s, 0.39 s | 16.2 s, 0.84 s |
| `2/17_fft_spectrum` | 1.3 s, 0.43 s | 5.0 s, 0.67 s |
| `fft` | 0.83 s, 0.27 s | 2.7 s, 0.42 s |
| `2/32_bignum_rsa` (not in the profile) | not measured, 0.15 s | 65 s, 0.28 s |
| `2/38_elevator_sim` | 4.4 s, 4.3 s | 5.0 s, 4.5 s |

`scripts/difftest-heldout.sh` gives three of them a limit of 20 s on RV32.

**The list of assigned offsets**, left as it is. `Var.mark` keeps the assigned scalars of an object as a list (`Var.done`). In `2/38_elevator_sim`
`*s = (Sim){ .rng = seed }` assigns some thousand scalars one by one, and each looks through the list of those before it: 0.15 to 0.4 s for
one check of `sim_init`, and the search for the objects that are set to zero needs up to 10 checks. `2/31_lru_cache` takes 3.6 s for the same reason. What
a bit mask in place of the list would bring is not measured; about 80 places of the proofs, most in `Inv.lean`, speak of the list. Some 40 % of the time of
`--profile` for `2/38_elevator_sim` is not the check: it compiles the program for the bound on its memory.

### An alternative not taken: the first `k` elements are assigned

This design was not built: 3500 to 5000 lines for four programs. Setting to zero brings three of them, and two others, for about 1000.

    while (...) if (...) out[n++] = v;  return n;        n = f(a);  for (i = 0; i < n; i++) ... a[i] ...

**The relation.** The check keeps, at each point of a function, inequalities `x + c <= y` between
integer objects of the function that no pointer points to (`Var.hidden`), constants, and one number for each
automatic array or filled parameter `a`, and each integer object `o` of its elements: `len(a.o)`. It means: *the elements of `a` with
an index below it are assigned in their part `o`*. In the invariant `len` is not computed: there are numbers that satisfy
all the inequalities and for which this holds. So a structure whose members are assigned one after the other
(`s[n].x = 1; s[n].y = 2; n++;`) needs no rule of its own.

**"At least", everywhere, and no new check.** C17 does not support a check `i < k` before a read, not even where
the assigned elements are exactly the first `k`. The value of an unassigned element is indeterminate, that is an *unspecified value* or a trap
representation (3.19.2), and the integer types of this ABI but `_Bool` have no trap representation. 6.3.2.1p2 makes the read undefined only for an object that could have been
declared `register`, and an element of an array that is subscripted is none. That it is undefined here is the choice of
`03-semantics.md` (item 5), stricter than C17. So the check could end a program that C gives a meaning. The step puts in **no check**: `i < k` has to follow from the
inequalities, or the program is rejected. Then "at least the first `k`" is enough in each rule:

| rule | what it does | needs |
|---|---|---|
| `a[i].o = v` | if `i <= len(a.o)` is known, then `i + 1 <= len(a.o)`; otherwise nothing | at least |
| a store beyond `k` | nothing is learned, nothing is lost: an assigned element stays assigned | at least |
| `k++`, `k--`, `k = 0` | `k` is replaced in the inequalities; `len` stays, so after `x = s[--sp].x` also `s[sp].y` may be read (`raster`) | at least |
| read of `a[i].o` | `i + 1 <= len(a.o)` has to be known; `0 <= i < N` is the check of the subscript, as before | at least |
| two paths meet | the inequalities both have, with the weaker constant | at least |
| a loop | an invariant, found by iterating and then checked once, at the start of the body *behind* the condition: `for (i = 0, j = n - 1; i < n; j = i++)` has `0 <= j` only there | at least |
| declaration reached again | `len` is 0 again | - |
| a check `i < k` put in | not done; it would need "exactly" and a rule of C that is not there | exactly |

**Forms of `k`.** There is no special object `k`; each integer that the inequalities speak of can be one.

| `k` | taken | in the 80 programs |
|---|---|---|
| a local integer object or parameter, address not taken, any integer type but `_Bool` | yes | `raster`, `hull`, `2/17`, `2/23` |
| the value a function returns | yes: at each `return e`, `e <= len(p.o)` | `hull`, `2/17`, `2/23` |
| a constant | yes | `lu` |
| `int *n` | no: `n` would be an object that a pointer points to | one, and its array is reached through `uint8_t **` (`2/28`) |
| a member, `b->buf[b->n++]` | no: it says something about a *type*, that each function which gets a `b` may assume and has to keep | some 20 programs, all outside now for the types of their objects |
| a member of a returned structure, `h.n` | no, it needs stage 38 | `2/16` |

An unsigned object wraps: `n - 1` has a value here only if `1 <= n` is known, and `n + 1` only if something bounds `n`. For signed ones overflow is undefined, and trapped.

**Calls.** A parameter `p` of a function gets one of three descriptions. The function is checked with it, so a recursion does not justify itself but by
induction on the running calls, as in step 1:

- *fills*: at each `return`, `N <= len(p.o)` for the `N` of step 1. After the call the array is assigned. This is an out-parameter that is an array.
- *fills the first r*: at each `return e`, `e <= len(p.o)`. After `n = f(a)`, `n <= len(a.o)`.
- *reads the first n*, for a parameter `n`: the function is checked with `n <= len(p.o)`, and every index of `p` has to be proved to be in `0..n-1`. The call has to
  show `n <= len(a.o)`. Unlike a count found by name (b), this puts in no check and ends no program: the name only says where to look.

What the caller has to know of the result `r`: **nothing**. If `r` is negative, "the elements below `r`" is empty. That `r <= N` follows from the
relation: the elements exist, since they were assigned. And each `a[i]` in the caller has its check `0 <= i < N` anyway, which is sure for an array of one dimension.
(`return 3` from a function that assigned one element is rejected at the `return`.)

**`lu` is the special case `k = N`.** At the end of `for (i = 0; i < N; i++) x[i] = ...` the inequalities have `N <= i` and `i <= len(x)`, so
`N <= len(x)`. No second mechanism for `x`, `perm` and `col`. But `lu` also fills a matrix, `dst[i][j]` in two loops (`copy`), and that is an addition: `len` counts the complete rows, and a second number the elements of row `i`;
where `i` changes and the row is complete, `len` grows by one.

**The programs.** This time a prototype follows the assigned elements: 550 lines outside the repository, not proved, with the rules above, on
the core programs. Only arrays and parameters it can show to be assigned are then given to the check of today as such; nothing is taken as assigned. Eleven small programs that read
one element too many, return too large a number, leave a gap or skip a member are all rejected. **9 of the 80 are in the profile on RV64, 8 on RV32** (now 5 and 4); no program was compiled and run with it:

| program | after the step |
|---|---|
| `lu`, `2/17_fft_spectrum`, `2/23_calendar_dates` | **in the profile**, on both targets |
| `hull` | **in the profile**, on both; needs *reads the first n* (`twice_area(hull, n)`, `twice_area(arrow, 4)`), the three above do not |
| `fft`, `grid_path`, `orbit`, `pid` | in the profile, as before |
| `2/20_othello_ai` | in the profile on RV64, as before |
| `raster` | the stack passes; now `bool *open = dy < 0 ? &above : &below` (`flood`) |

The other 70 have the first reason they had after step 1: those of the table of stage 38, with the changes under step 1. For `2/26_btree_index` that is known
without *reads the first n* only, since the prototype did not end in 50 minutes with it. These are first reasons; what is behind them the prototype does not say.

**Assigned if the pointer is not null**, for later. `if (r) *r = rem;`, and calls with `0` or `&x`. An out-parameter may be null today, and the function has to assign it on every path where it is used.
What is missing is the path on which it is null: there the object need not be assigned. The condition `r != 0` would mark the pointee as assigned on its other branch, and a call with `&x` gets the
object as assigned, since `&x` is not null. This is a rule for `Scope.meet` and conditions, without inequalities (`2/32_bignum_rsa`).

**Assigned if the result is not 0**, for later. `if (!invert(&m, &w)) return;`. The function is described by: at each `return e`, `e` is the constant 0 or `*out` is assigned. The caller knows it only on the branch
where the result is not 0, so the scope needs a fact "if `v` is not 0, `x` is assigned" for the object `v` that holds the result, or the call has to be the condition itself (`2/36_kalman_tracker`, `2/38_elevator_sim`).

**Sure checks.** The step puts in none, so none has to be proved sure. The four new programs would be "checked", for the size checks of step 1.
The 400 to 600 lines for the 127 parameters share little with it. Their invariant is one of the *simulation* (`Front.Guard.Sim`): the object `p` still holds the pointer that the call gave it, when the check fires. The inequalities are part of the invariant of the
*check* (`Safe.Good`), about the program with checks alone, and they say nothing about pointers. In common is only that an object no pointer points to keeps its value in a call; `Safe.Still` has that for `Good`, and the
simulation would need its own. So it does not have to come first. The inequalities do help in another way: in the 8 programs of this table with checks of subscripts or without any, 111 checks are put in, and for 45 of them `0 <= i < N` follows from the inequalities (21 of 22 in
`lu`). Such a check could be left out, which is faster and leaves nothing to be sure of. That needs a rule in the comparison, and is not part of the step.

**Cost.** 3500 to 5000 lines, in three commits that are each complete:

| | lines | brings |
|---|---|---|
| inequalities (add, forget, shift, meet, widen), sound for any numbers | 300 to 400 | |
| in the check: values of indices, conditions, stores, loops; the invariant through the rules of the profile | 1700 to 2400 | `raster` gets further |
| *fills* and *fills the first r*, with the search for them, and rows | 900 to 1300 | `lu`, `2/17`, `2/23` |
| *reads the first n* | 400 to 600 | `hull` |
| tests, and a generator with arrays filled in part | 250 to 350 | |

The second row is the uncertain one. Stage 35 also added facts that every rule has to keep, and took 11000 lines, though most of them for the pointers. Its frame lemmas (`SameMv`, `Still`,
`Fact.write`) are there and can be used. Finding the invariant in the check itself costs time for nested loops, as each level runs the body several times;
the prototype keeps the invariants of inner loops, and still takes 1 to 3 seconds for `lu` and `2/17`, and does not end
for `2/26`. So the search needs a bound, after which the check goes on without the relation.

## The proof

Three results are joined (`safecc.Safe.Thm`).

1. **The interpreter stops a checked program only for a permitted
   reason** (`safecc.Safe.Sound`, `soundAll`): no fuel, no memory, or an
   arithmetic operator applied where it is undefined. By induction on
   the fuel, for expressions, argument lists, calls, statements, and
   statements entered at a label, at once. The invariant (`safecc.Safe.Inv`):
   - each variable in scope has an allocation of its own, live, writable,
     of its type's size and alignment, and it holds an integer of its
     kind if the scope says it is assigned (`Holds`, `Vars`); an
     aggregate has one of its type's size, below the end of the address
     space, and each integer object of it (`Leaf`) that the scope says
     is assigned (`Var.has`) holds an integer of its kind (`HoldsG`,
     `Slot`); a `const` object of static storage duration has the same
     without being writable (`HoldsR`), and it is always assigned;
   - a parameter of pointer type has an allocation with the room for a
     pointer, and it holds a pointer (`HoldsP`, `SlotP`) to a subobject
     (`Sub`) of the right type of an object that was allocated before
     the function's own objects and whose integer objects are all
     assigned (`Pointee`); writable unless the parameter points to a
     `const` type;
   - a value of a structure type is the bytes of an object of the type,
     with the representation of an integer where each integer object of
     the type lies (`AggVal`, `HasTy`); a parameter of structure type
     takes such a value (`ValOK`);
   - the functions are where the context says (`FunMem`);
   - every allocation has a type, the one it was allocated for (a ghost
     `Typing`; an object of the profile is only ever accessed with that
     type, §6.5p7);
   - a computation adds allocations, and leaves every allocation its
     function did not make itself as an object of its type, with the
     integer objects that were assigned still assigned (`Pres`, `Frame`).
     This is what lets a caller's scope survive a call, for its own
     objects and for the objects of static storage duration alike: the
     callee may store into the latter, and they stay what the caller's
     scope says. A function's own objects are the allocations from a
     bound on (`Good.own`); only they can lose their values, when a
     declaration is reached again (§6.2.4p6);
   - the objects of static storage duration are the tail of every
     environment and of every scope (§6.2.1p4, `lookupVar`). The check
     looks at the tail of the scope at each call (`Scope.globsOk`), so
     the callee starts from the scope the check gave them.

   The primitive actions on such objects are in `safecc.Safe.Act`, those
   on integer objects of aggregates in `safecc.Safe.Elem`, calls and
   returns in `safecc.Safe.Call`. A subscript is evaluated at a lower
   fuel than the expression around it, so the induction is on all fuels
   up to the current one (`soundAll_le`).

   The layout of the aggregates is in `safecc.Safe.Layout`: which
   integer objects a type has and where (`Leaf`), which subobjects
   (`Sub`), and that two integer objects of a type the check accepts
   (`okType`, `Wf`) do not overlap (`Leaf.apart`), so a store into one
   leaves the others as they are. A path of members and subscripts
   evaluates to the pointer to the subobject the check has computed
   (`sound_lv`): the offsets add up without wrapping because the object
   ends below the end of the address space, which is why the invariant
   bounds the memory's address range (`Good.limit`). A path may start
   from the object a pointer parameter points to; then it is a path in
   the allocation the pointer points into, from the offset the pointer
   has there (`RootPtr`, `Vars.find_obj`), and a store through it leaves
   the caller's scope true because the allocation keeps what it held
   (`Pres`): the caller's object was assigned as a whole and still is.

   An argument that is the address of an object of the caller is first
   only a pointer into the caller's allocation (`PtrOK`): arguments
   evaluated after it may still assign the object. Where the function is
   called, the check has seen the object assigned as a whole in the
   scope after the arguments (`Scope.rootsOk`), and the invariant of
   that scope makes the pointer one to an assigned object
   (`argOK_valOK`). The callee's own objects start after every
   allocation of the caller, so no pointer of the profile points to an
   object whose lifetime ends before the pointer's does (§6.2.4p2).

   A structure is read as a whole from a subobject every integer object
   of which is assigned, which gives a value of its type
   (`loadVal_agg`). A store of such a value to a subobject
   (`storeVal_agg`) assigns the integer objects of the subobject and
   leaves the others as they were: an integer object of the object is
   one of the subobject or does not overlap it (`Sub.leaf_cases`). The
   scope then has every integer object of the subobject assigned
   (`Scope.fill`, `Vars.find_objs`), where the check knows the offset.

   For counted pointers the ghost state also has the value of each
   count of the running function (`Typing.cnt`). The parameter that is
   the count holds that value as long as the function runs: no store
   goes to it (`Var.frozen`, `count_load`). The pointer it counts points
   to the first of that many elements, each a subobject of an object
   that is assigned as a whole, at the pointer's address plus a multiple
   of the element's size (`Vars.elems_of`). A checked index that has a
   value has one from 0 to below the count (`cguard_inv`, by inversion
   of the three operators and of the reads of the count), so the pointer
   to the element is formed within the array (`ptrAddVal_elem`), and the
   path goes on from the element (`RootPtr`). At a call, each argument
   for a pointer is good for every count its bound allows (`PtrArg`,
   `Bound.le`), the value of the argument for the count is within that
   bound after its conversion (`cbound_le`), and so the callee starts
   with its counted pointers pointing to as many elements as its counts
   say (`CntArgs`, `CntPre`).
2. **The interpreter and the C machine agree**
   (`safecc.C.Machine.simAll`, from the semantics).
3. **The C machine applies an arithmetic operator where it is undefined
   only where the checked semantics ends the program**
   (`safecc.Safe.Trap`, `step_traps`): at the frame of a unary minus, a
   binary operator or a compound assignment, when the operand that
   completes it arrives (`frameTraps`). This holds for every program. It
   is proved by a tactic that goes through each action of the machine
   (`plain`), as `Grows` is for the trace (`safecc.C.Events`).

A fault of the checked semantics is a fault of the machine at a state
where no trap applies (`withTraps_error`). By 2 the interpreter stops
with the same fault; by 1 it is no memory or arithmetic; by 3 arithmetic
would have been a trap. What is left is no memory.

Start-up (§5.1.2) gives the invariant for the call of `main`
(`startup_good`): it allocates the objects of static storage duration
with zero bytes (§6.7.9p10), which every integer type reads as a value,
allocates the functions, and stores the initialisers, each into the
object of its name (the names are distinct) with the bytes of an integer
of the object's type, for an aggregate into one whole integer object of
it. The types of the structures are laid out by the check as start-up
lays them out (`typeEnv_go`). Then it
makes the `const` objects read-only (§6.7.3p6), which leaves them
readable with the values they have.

## The driver

- `safecc --profile FILE...` says whether the program is in the profile,
  with the reason if not. For a program in the profile it also says
  whether it is bounded: the bytes of automatic objects and of frames it
  takes at most, or why it has no bound. And it says what the checks have to
  do with the source (stage 32).
- `safecc --safe FILE... -o OUT` compiles with the run-time checks if
  the program is in the profile, and rejects it otherwise.
- `safecc --bounded FILE... -o OUT` does the same and also rejects a
  program without a bound on its memory that the layout has room for:
  what `compileBounded_correct` is about.
- `safecc --run --safe FILE...` runs the program in the checked
  semantics if it is in the profile.
- `--device BASE:SIZE[:WIDTH]` with any of them: the platform has that
  device, and the check allows accesses to its registers (stage 13).

All of them elaborate the program for the profile: the indices of arrays
and of counted pointers are checked, and the counts of calls, and then the
pointers that move (`Front.Moves.program`).

Tests: `safecc_tests/Safe.lean` (the check), `tests/Random/gen_safe.py`,
`gen_safe_floats.py`, `gen_safe_traps.py` and `gen_safe_moves.py` (random programs of the
profile, those of `gen_safe_traps.py` with operators, subscripts and conversions that may
be undefined, which have to end with status 134 exactly where the
sanitizers of gcc or clang report them, and those of `gen_safe_moves.py` with
pointers that may leave their arrays; `scripts/difftest-random.sh`),
`safecc_tests/Bound.lean` (the bound), `tests/Run/safe` (programs in the
profile, compiled with `--safe` and `--bounded` and run; programs in the
profile without a bound, in `recursive`; programs that end with status 134,
in `trap`;
programs outside it, in `reject`), `tests/Device` (programs that drive a
UART, in the profile with the device).

## Later stages

1. **More pointers.** Pointers to objects of the function itself, and
   pointers returned that point to objects of the caller, where the check
   can follow the lifetime of what they point to; pointers compared with the address of an
   object of the function; pointers in objects (stage 38); what stages 35 and 37 leave out; and counted pointers that are
   members.
2. **Bounds for recursion.** A function that calls itself with a
   measure that decreases has a bound too; the check would have to find
   the measure and its greatest value.

Each stage widens the check and its proof; the theorem keeps its form.
