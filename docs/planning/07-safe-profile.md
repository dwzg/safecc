# The safe profile

Status: stages 1 to 6 done (2026-12-13): programs of integer objects,
automatic and of static storage duration, `const` or not, with `switch`,
and arrays of integers of either storage duration with checked indices.
The check, its
theorem against the checked semantics of C, the corollary for the
compiler with run-time checks, and the driver (`safecc --safe`, `safecc
--profile`, `safecc --run --safe`).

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
frames of calls (`Platform.frameRoom`). It stays a hypothesis for now:
a program in the profile may recurse without bound. The last of the
later stages below is about it.

## Stages 1 to 6: programs of integer objects and arrays of them

- **In the profile.**
  - Functions with parameters and a return type that are integer types
    (every kind, `_Bool` included) or, for the return type, `void`;
    calls of them by name, recursion included.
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
    subscripted like the others. An element is read once every element
    has been assigned: by an initialiser (§6.7.9p19 and p21: the elements
    it leaves out are zero), or by an assignment to each element with a
    constant index.
  - Every arithmetic, bitwise, relational, equality and logical operator,
    the conditional operator and the comma operator; integer
    conversions; simple and compound assignment, increment and
    decrement, to a variable.
  - `if`, `while`, `do`, `for`, `break`, `continue`, `return`, blocks
    with declarations.
  - `switch` (stage 3), with its labels in the compound statement that
    is its body or in a compound statement of that one; fall through,
    `break`, and `continue` to an enclosing loop. Labels of `goto` may
    stand, as long as there is no `goto`.
- **Not in it yet.** Pointers (an array is not converted to a pointer
  except in a subscript of it), arrays of arrays,
  structures and unions, floating types, `volatile`
  objects, `goto`, labels of a `switch` inside a loop or a selection
  statement of its body, calls through pointers, variadic functions. On
  RV32, 64-bit integers, as objects and as indices: there the front end
  makes them pairs of words before the compiler sees them
  (`Front.Wide`), and the check is on the program the compiler takes.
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
    one integer for the whole object, or for a whole element of an array
    (§6.7.9p11), as the core program has it.
  - a subscript of an array whose index is not checked (below), and any
    other use of an array.
  - reading an element of an array of automatic storage duration before
    every element is assigned. The check knows the elements assigned by
    constant indices (`Var.done`); a loop that fills an array does not
    count, so such an array needs an initialiser (`int a[8] = {0};`).
  - an assignment to a `const` object of static storage duration or to
    an element of one (§6.5.16p2, §6.7.3p6). Start-up makes these objects
    read-only, and a store into one would fail.

  The elaborator has checked types before (§6.5 constraints); the check
  of the profile repeats what the proof needs on the core program, so
  the elaborator is not trusted for it.
- **What it does not exclude**: the undefined behaviour of the
  arithmetic operators. Those are the run-time checks' part.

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

The cost is three checked operations for each subscript. A cheaper
check, and leaving it out where the index is known to be in range, are
optimisations for later; they are the compiler's business and do not
touch the profile.

## The proof

Three results are joined (`safecc.Safe.Thm`).

1. **The interpreter stops a checked program only for a permitted
   reason** (`safecc.Safe.Sound`, `soundAll`): no fuel, no memory, or an
   arithmetic operator applied where it is undefined. By induction on
   the fuel, for expressions, argument lists, calls, statements, and
   statements entered at a label, at once. The invariant (`safecc.Safe.Inv`):
   - each variable in scope has an allocation of its own, live, writable,
     of its type's size and alignment, and it holds an integer of its
     kind if the scope says it is assigned (`Holds`, `Vars`); an array
     has one of its elements' sizes together, each holding an integer
     (`HoldsA`, `Slot`), for an array that is not assigned as a whole
     those elements the scope lists (`Var.has`); a `const` object of
     static storage duration has the same without being writable
     (`HoldsR`, `HoldsAR`), and it is always assigned;
   - the functions are where the context says (`FunMem`);
   - a computation changes only the objects in its environment and
     adds allocations (`Frame`), which is what lets a caller's scope
     survive a call;
   - the objects of static storage duration are the tail of every
     environment and of every scope (§6.2.1p4, `lookupVar`). A call may
     change them, and they stay assigned: the check looks at the tail
     of the scope again at each call, each `return` and each closing
     brace of a function (`Scope.globsOk`), so the proof needs no
     separate argument that the flow analysis keeps them assigned. After
     a call the caller's scope is put together from its own objects,
     which the call has not changed, and the objects of static storage
     duration as the callee left them (`Vars.splice`).

   The primitive actions on such objects are in `safecc.Safe.Act`, those
   on elements of arrays in `safecc.Safe.Elem`, calls and returns in
   `safecc.Safe.Call`. A subscript is evaluated at a lower fuel than the
   expression around it, so the induction is on all fuels up to the
   current one (`soundAll_le`).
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
of the object's type, for an array into one whole element of it. Then it
makes the `const` objects read-only (§6.7.3p6), which leaves them
readable with the values they have.

## The driver

- `safecc --profile FILE...` says whether the program is in the profile,
  with the reason if not.
- `safecc --safe FILE... -o OUT` compiles with the run-time checks if
  the program is in the profile, and rejects it otherwise.
- `safecc --run --safe FILE...` runs the program in the checked
  semantics if it is in the profile.

All three elaborate the program for the profile: the indices of arrays
are checked.

Tests: `safecc_tests/Safe.lean` (the check), `tests/Run/safe` (programs
in the profile, compiled with `--safe` and run; programs outside it).

## Later stages

1. **`goto`.** The flow analysis has to follow jumps backwards: a scope
   for each label that every `goto` to it keeps, as a loop keeps the
   scope of its condition.
2. **More arrays.** Arrays of arrays, and arrays as members; reading an
   element of an array of automatic storage duration that has been
   assigned while others have not; a loop that assigns every element.
3. **Structures, and pointers to single objects** whose lifetime the
   check can follow (parameters that point to a caller's object).
4. **A bound on memory.** For programs without recursion the frames of
   the calls in progress are bounded by the call graph; with that bound
   below the platform's room, the last hypothesis goes.

Each stage widens the check and its proof; the theorem keeps its form.
