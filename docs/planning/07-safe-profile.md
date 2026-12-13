# The safe profile

Status: stage 1 done (2026-12-13): integer programs. The check, its
theorem against the checked semantics of C, the corollary for the
compiler with run-time checks, and the driver (`safecc --safe`,
`safecc --profile`).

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
frames of calls (`Platform.frameRoom`). It stays a hypothesis in stage 1:
a program in the profile may recurse without bound. Stage 5 below is
about it.

## Stage 1: integer programs

- **In the profile.**
  - Functions with parameters and a return type that are integer types
    (every kind, `_Bool` included) or, for the return type, `void`;
    calls of them by name, recursion included.
  - Objects of automatic storage duration of integer types.
  - Every arithmetic, bitwise, relational, equality and logical operator,
    the conditional operator and the comma operator; integer
    conversions; simple and compound assignment, increment and
    decrement, to a variable.
  - `if`, `while`, `do`, `for`, `break`, `continue`, `return`, blocks
    with declarations.
- **Not in it yet.** Objects of static storage duration, pointers,
  arrays, structures and unions, floating types, `volatile` objects,
  `switch`, `goto` and labels, calls through pointers, variadic
  functions. On RV32, 64-bit integers: there the front end makes them
  pairs of words before the compiler sees them (`Front.Wide`), and the
  check is on the program the compiler takes.
- **What the check excludes**, besides the constructs above:
  - reading an object before it is assigned (§6.3.2.1p2, §6.7.9p10):
    a flow analysis on the scopes, which records for each variable in
    scope whether every path has assigned it (`Scope`, `Flow`, `Out`).
    Two paths that join keep what both have assigned; a loop body has to
    keep the scope its condition starts with.
  - using the value of a call that reached the closing brace of its
    function (§6.9.1p12): a function that may complete normally has to
    return `void`, or be `main` (§5.1.2.2.3).
  - function definitions that share a name (§6.9p3), parameters that
    share a name (§6.9.1p6), and a `main` that is not `int main(void)`
    (§5.1.2.2.1).

  The elaborator has checked types before (§6.5 constraints); the check
  of the profile repeats what the proof needs on the core program, so
  the elaborator is not trusted for it.
- **What it does not exclude**: the undefined behaviour of the
  arithmetic operators. Those are the run-time checks' part.

## The proof

Three results are joined (`safecc.Safe.Thm`).

1. **The interpreter stops a checked program only for a permitted
   reason** (`safecc.Safe.Sound`, `soundAll`): no fuel, no memory, or an
   arithmetic operator applied where it is undefined. By induction on
   the fuel, for expressions, argument lists, calls and statements at
   once. The invariant (`safecc.Safe.Inv`):
   - each variable in scope has an allocation of its own, live, writable,
     of its type's size and alignment, and it holds an integer of its
     kind if the scope says it is assigned (`Holds`, `Vars`);
   - the functions are where the context says (`FunMem`);
   - a computation changes only the objects in its environment and
     adds allocations (`Frame`), which is what lets a caller's scope
     survive a call.

   The primitive actions on such objects are in `safecc.Safe.Act`, calls
   and returns in `safecc.Safe.Call`.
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

Start-up (§5.1.2) of a program without objects of static storage
duration allocates its functions and nothing else (`startup_funs`),
which gives the invariant for the call of `main`.

## The driver

- `safecc --profile FILE...` says whether the program is in the profile,
  with the reason if not.
- `safecc --safe FILE... -o OUT` compiles with the run-time checks if
  the program is in the profile, and rejects it otherwise.

Tests: `safecc_tests/Safe.lean` (the check), `tests/Run/safe` (programs
in the profile, compiled with `--safe` and run; programs outside it).

## Later stages

1. **Objects of static storage duration** of integer types. They are
   initialised (§6.7.9p10), so reads need no flow analysis; the
   invariant gains the globals of the context.
2. **`switch` and labels.** The flow analysis has to follow jumps; the
   semantics has them already.
3. **Arrays with bounds checks.** An index outside the array becomes a
   trap, as arithmetic did: a new test instruction, the checked
   semantics extended, and the check of the profile requiring that
   arrays are only indexed.
4. **Structures, and pointers to single objects** whose lifetime the
   check can follow (parameters that point to a caller's object).
5. **A bound on memory.** For programs without recursion the frames of
   the calls in progress are bounded by the call graph; with that bound
   below the platform's room, the last hypothesis goes.

Each stage widens the check and its proof; the theorem keeps its form.
