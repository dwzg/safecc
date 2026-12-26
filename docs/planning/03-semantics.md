# Semantic foundation: design (phase 1)

Status: first increment done (2026-12-10). All modules in the table below exist. This note records the design decisions behind the
`safecc.C.*` modules. Clause numbers refer to C17 (ISO/IEC 9899:2018), as
read via draft N2310. Memory-model references are to the provenance model
of ISO/IEC TS 6010:2025, as described in the public WG14 working drafts
(N3005 and its successors) and the Cerberus papers.

## Layers

| Module | Contents |
|---|---|
| `safecc.C.ImplDefined` | Data models (sizes, signedness): the J.3 choices. |
| `safecc.C.Types` | C types, composite (struct/union) definitions, layout: `sizeof`, `_Alignof`, member offsets. |
| `safecc.C.Integers` | Integer conversions (§6.3.1.1–§6.3.1.3), usual arithmetic conversions (§6.3.1.8), and integer operators, with explicit UB outcomes. |
| `safecc.C.Memory` | Provenance-based memory model in the style of TS 6010: allocations, abstract bytes, loads, stores, pointer arithmetic, and integer↔pointer casts. |
| `safecc.C.Syntax` | The **elaborated core language**: a typed AST in which every implicit conversion is explicit. |
| `safecc.C.Interp` | An executable reference semantics: a definitional interpreter with fuel that reports UB. |
| `safecc.C.Machine` | A second semantics: an abstract machine with explicit continuations (small steps, no fuel). |
| `safecc.C.MachineEquiv` | The proof that the machine and the interpreter agree. |
| `safecc.C.Print` | Prints the core language as C source, for differential testing. |

The future front end (preprocessor, parser, elaborator) will produce the
core language. The compiler will consume it. The end-to-end theorem will be
stated against the semantics defined here.

## Key decisions

1. **The core is fully elaborated.**
   - Lvalue conversion (§6.3.2.1p2), array-to-pointer decay (§6.3.2.1p3),
     integer promotions and the usual arithmetic conversions are explicit
     nodes (`load`, `decay`, `cast`).
   - Pointer arithmetic is distinguished from integer arithmetic (`ptrAdd`,
     `ptrDiff`, `ptrCmp`).
   - The semantics therefore never has to infer a type; it only checks
     dynamic conditions. `sizeof` and other constant expressions are folded
     by the elaborator.
   - **The typing the compiler relies on is checked dynamically.** A core
     program that breaks it gets stuck (an elaborator bug, not UB), so a
     program that does not fail meets it:
     - the operands of a comparison `cmp k` both have kind `k`
       (§6.5.8p3, §6.5.9p4, §6.3.1.8);
     - the left operand of an arithmetic operator `binop k` has kind `k`,
       and so does the right one unless the operator is a shift (§6.3.1.8,
       §6.5.7p3); likewise the right operand of a compound assignment has
       the computation kind (§6.5.16.2p3), and in the flat language the
       old value a compound assignment reads has the kind of its lvalue;
     - the `case` constants of a `switch` are in range of the controlling
       value's kind (`caseCheck`, §6.8.4.2p5);
     - a returned value has the function's return type: the same integer
       kind, a pointer, or a struct or union (`retCheck`, §6.8.6.4p3);
       a `void` value is never returned (a constraint, §6.8.6.4p1).
     Using a `missing` value is still reported as UB first, and returning
     one is a use (§6.9.1p12: the value of a call of a function that
     reached its closing `}` is used by the caller). The compiler relies on
     this: from pass 4 on, a register with no value stands for `missing`,
     and no operation of a program that does not fail reads one as a word
     (see `04-compiler.md`, pass 6). The
     compiler's selection pass (pass 4 of `04-compiler.md`) uses them to
     pick signed or unsigned machine operations.

2. **UB is an explicit outcome, never an assumption.**
   - Every operation that can have undefined behaviour returns
     `Except UB α`.
   - The `UB` type enumerates the reasons, each with its clause number.
   - The interpreter is therefore an oracle that detects UB.

3. **Evaluation order is fixed left to right.**
   - The standard leaves the order of evaluating operands unspecified
     (§6.5p3). Choosing one order is a legitimate implementation choice, and
     the compiler will be proved to respect it.
   - **Not detected:** unsequenced conflicting side effects (§6.5p2,
     which are UB). The safe profile rules them out statically
     (`safecc.Safe.seqProg`, 07-safe-profile stage 26), as MISRA Rules
     13.2 and 13.3 do. Detecting them dynamically is future work.

4. **The memory model is concrete addresses plus provenance**
   (PNVI-ae-udi, the TS 6010 model).
   - A pointer is a provenance (an allocation ID, or empty) plus an
     address.
   - Accesses check that the provenance's allocation is alive and that the
     access lies inside it (§6.5.3.2, §6.5.6p8, §6.2.4p2).
   - Pointer bytes stored in memory carry their provenance. An
     integer-to-pointer cast recovers provenance from the exposed, live
     allocation whose footprint (including one-past-the-end) contains the
     address; a pointer-to-integer cast exposes.
   - **A value of character type carries the byte it was read from.** See
     "Values that carry a byte" below. Loads leave the memory alone.
   - **Addresses come from an allocation oracle** (`Placement`, a field
     of `Platform`). It sees where the existing allocations lie (base,
     size, liveness; not their contents) and the size and alignment of
     the new one, and returns its base address. The standard leaves
     addresses to the implementation (§6.2.4p2, §6.3.2.3p5–6), so the
     semantics leaves them to the platform, as it does device input.
   - An address that is misaligned, in the first page, below the floor
     of the platform's memory (`Platform.floor`, 0 by default: memory
     need not start at address 0 on hardware), past the limit,
     or less than one byte away from a live allocation does not fit: the
     allocation fails with `outOfMemory`, a resource limit, not UB. Dead
     allocations' space may be reused (stack frames do).
   - **So live allocations are always at least one byte apart**
     (`Mem.Sep`, kept by `alloc` and `kill`). "One past the end of A"
     never equals "start of B" for live A and B, the
     user-disambiguation ("udi") case of TS 6010 never arises, and
     integer-to-pointer casts are deterministic.
   - The default oracle (`Placement.bump`) places each allocation above
     the previous one, from address 4096; the test corpus runs with it.
   - The stack oracle (`Placement.stack top`) places each allocation just
     below the lowest live one, aligned to 16, from `top` down. It is the
     oracle the compiled code implements (`04-compiler.md`, pass 8).
   - Allocation IDs are never reused. A pointer to a dead object keeps its
     provenance and is detected on use.
   - **Calls take frames.** The platform gives the bytes a call of each
     function takes besides its objects (`Platform.frame`) and the room for
     the frames of the calls in progress (`Platform.frameRoom`). A call
     whose frame does not fit fails with `outOfMemory`, a resource limit
     (§5.2.4.1; recursion is permitted, §6.5.2.2p11, but no implementation
     has room for unbounded depth), and a return gives the frame back
     (`Interp.pushFrame`, `popFrame`; the memory counts the bytes in use).
     Both default to 0, so the interpreter and the corpus are unaffected.
     The compiler states the frames its code needs (pass 9 of
     `04-compiler.md`), and its theorem holds on a platform with those
     frames: a program that does not fail there does not overflow the
     compiled code's stack either.
   - **Pointer subtraction is computed in `ptrdiff_t`.** Besides the
     conditions of §6.5.6p9 (same object, result representable), it is
     UB (`ptrDiffOverflow`) when the distance in bytes or the element
     size is not representable in `ptrdiff_t`. This is an implementation
     limit that GCC and Clang share: they do not support objects larger
     than `PTRDIFF_MAX`, and they compute the difference as a byte
     distance divided by the element size, as pass 4 does.

5. **Using an indeterminate value is treated as UB; copying it as
   characters is not.**
   - Decoding a value of any type but a character type from an
     indeterminate byte is reported as UB. This is *stricter* than C17,
     where for types without trap representations an indeterminate value is
     merely unspecified (§6.2.6.1p5, §6.3.2.1p2).
   - Reading one through an lvalue of character type gives a value that
     carries the indeterminate byte: it can be stored, passed and returned,
     and computing with it is UB. See "Values that carry a byte".
   - Copying an object (struct assignment, `memcpy` through the core's
     byte-copy primitive) copies abstract bytes and is unaffected.
   - Modelling indeterminate values symbolically in arithmetic is future
     work. The safe profile (MISRA Rule 9.1) forbids such reads anyway.

6. **Executable, structurally recursive definitions with fuel.**
   - The interpreter uses mutual structural recursion on a fuel argument.
     It is therefore computable both by the Lean kernel (proofs by `decide`
     or `rfl`) and by compiled code (tests).
   - Running out of fuel is a separate outcome, not UB.
   - Primitive actions (loads, stores, operators, function entry and exit)
     live in a fuel-free monad `Act`; only the recursive evaluation
     functions use fuel. The abstract machine reuses the same actions.

7. **Jumps use a seek mode, not continuations.**
   - `execStmt` takes an optional target label. With a target, a statement
     descends to the label without evaluating anything and runs from
     there; the enclosing statements then continue normally (a loop body
     entered by a jump is followed by the loop's next test).
   - `switch` seeks its matching `case` label or `default` (§6.8.4.2p5).
     `case` labels are found only outside nested `switch` statements.
   - `goto l` completes with the outcome `goto l`, which propagates like
     `break` until the smallest statement containing `l`. That is always a
     sequence, an `if`, or the labeled statement itself, so only these
     catch it; they run again, seeking `l`.
   - Blocks left by a jump end their objects' lifetime; blocks entered by a
     jump create fresh, uninitialised objects (§6.2.4p6). A declaration
     without initialiser that is reached again makes its object
     indeterminate (`Stmt.uninit`).
   - This keeps the interpreter big-step and structurally recursive. The
     continuation-based view comes with the abstract machine (below).

8. **Two semantics, proved equivalent.**
   - The interpreter is easy to read and to run. The abstract machine
     (`safecc.C.Machine`) makes the control explicit: a state is the term
     under evaluation, its environment, and a continuation (a list of
     frames), in the style of the CEK machine. Each transition does a
     bounded amount of work, and there is no fuel.
   - The machine is the target of the compiler-correctness theorem. Small
     steps let that theorem cover programs that never terminate (control
     loops), and let machine states be matched with the states of compiled
     code.
   - Both semantics perform the same primitive actions (`Act`), so they
     share every rule about memory, conversions and operators, and differ
     only in how they handle control.
   - `Machine.runProgram_iff`: for every result other than running out of
     fuel, the interpreter produces it for some fuel exactly when the
     machine produces it in some number of steps. `Machine.diverges_iff`:
     the machine runs forever exactly when the interpreter runs out of fuel
     for every fuel.
   - The proof relates each interpreter function at fuel `n` to machine
     runs (`Sim`). Its third clause, "if the interpreter runs out of fuel,
     the machine takes at least `n` steps without finishing", together with
     the machine's determinism, gives the converse direction.

9. **Observable behaviour is the sequence of volatile accesses**
   (§5.1.2.3p6).
   - `vload` and `vstore` are the volatile counterparts of lvalue
     conversion and assignment (of integer and pointer types). Each appends an
     event `vread`/`vwrite` (address, size, value) to the trace kept in the
     memory state. A volatile assignment does not read the object back.
   - A `Platform` declares memory-mapped device regions and an *input
     oracle*: a device read delivers the `size` bytes of `input events addr
     size`, a function of the device events so far (`deviceEvents`: the
     accesses inside device regions, each with the bytes it carried, which
     is all a device can see). The
     bytes are read as memory's would be, so a `_Bool` read of a byte
     other than 0 or 1 is UB. That describes any deterministic device, or
     any environment reacting to the program's output. (Since 2026-12-11:
     before, the oracle saw every volatile access and its value was
     converted whole.)
   - A device that changes with time (a clock) is not such a function:
     two reads after the same device events may differ. It is covered
     by quantifying over the oracle. `Platform.withInput` replaces it,
     and a run in which each step of the RISC-V machine has its own
     oracle equals a run under one oracle, for every number of steps
     (`safecc.Rv.frun_limit` in `safecc/Rv/Timed.lean`): the one that
     answers each read as the step that performs it does. A program
     that is safe for every oracle is then compiled correctly whatever
     a clock returns (`toRv_timed`).
   - Device registers are reached through pointers made from integers
     (no provenance, §6.3.2.3p5) and only by volatile accesses; any other
     access through such a pointer is UB. Device regions lie at or above
     4096, each on one side of the platform's floor: allocations stay
     between the floor and the lowest device region above it
     (`Platform.limit`), so devices may also lie below the memory, as a
     UART below the RAM does on many boards. (Since 2026-12-12: before,
     every device had to lie above the allocations.)
   - A device need not answer every access inside its region: the
     platform says which it accepts (`Platform.accepts`, by address and
     size; every access by default). A register has a width, and
     hardware may fault on an access of another width or between
     registers (RISC-V Privileged ISA, physical memory attributes). An
     access inside a device region that the devices do not accept is not
     a device access (`inDevice`), so it is UB (§6.5.3.2p4), like an
     access outside every object. On safecc's RISC-V machine it is an
     access to memory, which faults when the address is vacant. (Since
     2026-12-12.)
   - A volatile object that is ordinary memory is read and written as
     memory, and the access is still an event. Modification by the
     environment (interrupt handlers) is not modelled yet.
   - The behaviour of a terminating program is its exit status plus its
     trace; that of a non-terminating one is the growing trace
     (`Machine.eventsAfter`). `Machine.runTrace_iff` proves that the
     interpreter and the machine agree on terminating programs, traces
     included.


## Values that carry a byte

Byte-wise copies of pointers and of structures with padding are ordinary C:
`memcpy` and `memmove` written in C, the exchange in a `qsort`, serializers.

**What the standard says.**
- Any object may be copied through lvalues of character type (§6.2.6.1p4,
  §6.5p7), and the bytes copied represent the same value.
- An indeterminate byte is no trap representation when a character type
  reads it (§6.2.6.1p5): the read gives an unspecified value (§3.19.2,
  §3.19.3). So does a padding byte (§6.2.6.1p6).
- One exception: using an automatic object that is uninitialised and whose
  address is never taken is undefined, whatever its type (§6.3.2.1p2).
- TS 6010 (draft N3005, 1.4.1 and 1.4.2): reading a byte of a pointer at a
  character type *exposes* the object pointed to. The byte written has no
  provenance, and reading the copy as a pointer finds the exposed object
  again, as an integer-to-pointer cast does. N3005 also describes the
  alternative taken here: bytes that carry what pointer they are of, "with
  all integer operations except character-type stores clearing that info".

**What this model gives.** A load at `char`, `signed char` or `unsigned
char` of a byte with a provenance, or of an indeterminate byte, gives a
value that carries that byte (`Value.byte`), besides its number. Of any
other byte it gives the plain integer. A store of such a value at a
character type writes the byte with what it carries. Any other use takes
the number, and is UB if the byte is indeterminate.

| Keeps the byte | Takes the number |
|---|---|
| lvalue conversion, assignment and its value, initialisation | the integer promotions, so every arithmetic, bitwise, shift, relational and equality operator |
| conversion from one character type to another, implicit or by a cast | conversion to any other type, `_Bool` included |
| parameters and results of character type | arguments for no parameter (promoted, §6.5.2.2p7) |
| the second operand of the comma | `?:` with character operands: its type is `int` (§6.5.15p5) |
| the value of `c++` and `c--` | `!`, `&&`, `\|\|`, conditions, `switch`, subscripts |
| volatile accesses to objects in memory, if the byte is not indeterminate | the new value of a compound assignment; accesses to devices |

A `long double` is loaded as its 16 bytes in the core language
([09-floats.md](09-floats.md)), so a copy of one keeps what they are of. The
surface semantics has a number for its value, and reading one that has a byte of
a pointer is undefined there (`Sem.decodeFlt`): that defines too little.

**`int c = *p; *q = c;`** goes through `int`, so it copies the number.
- For an initialised byte that is of no pointer, nothing is lost: an `int`
  holds every value of a character type.
- For a byte of a pointer, C17 lets the copy represent the same pointer, and
  TS 6010 does so by exposure. Here the provenance is lost: the copy holds
  the right address, and accessing memory through it is UB.
- For an indeterminate byte the conversion to `int` is UB here. In C17 it
  gives an unspecified value.

Both are too little, not wrong: no program gets a meaning that the standard
does not give it. The way to more is a tag on `int` values too, which then
has to survive the four bytes of an `int` object.

**Uninitialised automatic objects.** There are two indeterminate bytes:
- `uninit`: the byte of an automatic object of a scalar type of one byte (a
  character type or `_Bool`) that has not been stored to. Reading it is UB
  at every type, as §6.3.2.1p2 says.
- `indet`: a byte of any other automatic object that has not been stored
  to, or a copy of such a byte. A character type may read it: that takes
  the address of the object, so §6.3.2.1p2 does not apply. Any other type
  may not.

So `char c; char d = c;` is UB, and `char t = *p;` is not when `*p` is
padding, nor is a later `*q = t`: `t` has been assigned to.

**Where it defines too little:**
- bytes of a pointer that went through arithmetic or a wider type: an
  exchange by `^=`, `int c`, `?:`, a compressor or a cipher;
- a pointer made from an integer after its bytes were read: reading does
  not expose here;
- computing with an indeterminate byte, also with no effect (`c ^ c`);
- an uninitialised object of character type or `_Bool` whose address is
  taken: its byte is `uninit`, though C17 makes it unspecified. The core
  language does not record which addresses are taken.

**Where it defines too much:**
- a member of character type of an uninitialised structure whose address is
  never taken. §6.3.2.1p2 speaks of an object that could have been declared
  `register`. Whether that is the member or the structure is not clear, and
  the member is read as unspecified here.

**Pointers put together from bytes.** All bytes with one provenance: the
pointer has it, and every access is checked against that object's bounds,
whatever order the bytes are in. Bytes of pointers to different objects, or
some with none: the pointer has the address and no provenance, also if the
object at that address is exposed (`Mem.decodePtr`). It may be compared and
converted; an access through it is UB. With an indeterminate byte: UB. Half
a pointer copied over another is therefore not a valid pointer. To make one
from an address on purpose, convert an integer (§6.3.2.3p5).

**The surface semantics has the same values** (`safecc.Front.Sem`):
- `SV.byte x t` is the value `x` with what its byte carries, as
  `Value.byte`.
- `SV.num` is the number of a value, for every use that takes one, and is
  UB if the byte is indeterminate. `lconvN` and `qconvN` are an lvalue
  conversion followed by it.
- `SV.conv` is the conversion that keeps the byte.
- One value has less than its object: `c++` and `c--` on a *volatile* object
  of character type give the number without the byte. The elaborator
  computes the old value from the new one, as no object keeps it.
- `elab_peff` relates the two exactly: where the surface semantics gives a
  value, the core gives the same value with the same byte (`toVal`).
- In the first fragments of integer expressions and statements (`elab_int`,
  `elab_assign`, `elab_eff`, `elab_stmt`) a value is a number. They have
  objects of character type, and their theorems speak of the memories in
  which these hold numbers (`Plain`): no byte of a pointer and no copy of an
  indeterminate byte. Without pointers nothing puts one there, so every
  evaluation and execution keeps it so (`run_plain`, `Exec.plain`), and it
  holds in every memory if no object in scope has a character type
  (`Plain.of`). An object that has not been stored to does not matter: its
  byte is `uninit`.

**The compiled code does not change.** What a value carries is a ghost of
the semantics. Down to pass 7 the languages have provenance in memory, so
their registers carry the byte too (`Sel.Val.byte`). Pass 7, which replaces
memory by bytes and pointers by addresses, erases it: an indeterminate byte
is then whatever the memory holds. No pass emits an instruction for it.

## Deliberately deferred (tracked)

The following items are deferred. All of them are needed for full C17
conformance:
- floating-point operations in the core language. The interpreter has
  objects of the types, as objects of their encodings (09-floats). The
  IEEE 754 model of the operations is `safecc.C.Ieee`; the front end
  elaborates `float` and `double` to integers, `long double` to a
  structure of two, and their operations to calls (05-frontend,
  stage 8), so the semantics does not report the undefined behaviour of
  §6.3.1.4p1;
- bit-fields in the core language: the front end elaborates them to
  members of character type and shifts and masks (05-frontend, stage 5),
  for which a structure or union type has a least alignment
  (`CompositeDef.align`, since 2026-12-12);
- variadic functions in the core language: the front end elaborates
  them, and functions with more than eight parameters, to functions that
  take a pointer to a block of arguments (05-frontend, "Arguments");
- `const`-object write detection for automatic objects;
- `volatile` accesses of non-integer type in the core language (the
  front end elaborates those of pointers and floating types to accesses
  of integers, 05-frontend "Volatile objects"), and environment writes
  to ordinary volatile objects;
- `_Alignas` and flexible array members in the core language: the front
  end elaborates them (05-frontend), the first to structures with a
  least alignment, the second to arithmetic on addresses;
- unsequenced side-effect detection.

## What is proved so far

- **Data models.** LP64 and ILP32 meet C17's integer range and rank
  requirements.
- **Integer arithmetic.**
  - Conversions always produce in-range values, and leave in-range values
    unchanged (§6.3.1.3p1).
  - The promotions preserve values.
  - `commonKind` is symmetric, and its result has rank at least `int`.
  - Every integer operator's result is in range for its type.
- **Memory.**
  - Allocation preserves well-formedness, is fresh, and leaves existing
    allocations unchanged.
  - Loading after a store returns the stored bytes.
  - A store leaves other allocations unchanged.
  - Every access after the end of an object's lifetime is UB.
  - Integer values round-trip through their byte encoding.
- **Interpreter.** The kernel runs concrete programs, which yields theorems
  such as "this program exits with 21" or "this program has UB `deadObject`"
  (`safecc_tests/KernelRun.lean`).
- **Abstract machine.** It agrees with the interpreter on every program:
  same exit status, same UB, same faults, same final memory and trace of
  volatile accesses, and it diverges exactly when the interpreter runs out
  of fuel for every fuel (`safecc.C.MachineEquiv`).
  The kernel runs it too.

## Testing

- **Unit tests and kernel-checked runs:** `#guard`, and `decide +kernel`
  on whole programs.
- **Compile-time differential tests** (`scripts/difftest-layout.sh`).
  - safecc writes a C file of `_Static_assert`s for `sizeof`, `_Alignof`,
    `offsetof` and constant integer arithmetic.
  - `clang --target=riscv64-unknown-elf` and
    `clang --target=riscv32-unknown-elf` must accept the file.
- **Run-time differential tests** (`scripts/difftest-run.sh`; the corpus is
  in `tests/Difftest/Programs.lean`).
  - Core test programs are printed as C, compiled with host gcc and clang
    (`-funsigned-char`, which matches the LP64 data model of RV64), and run.
  - Their exit status is compared with the interpreter's result.
  - Programs with UB are not run natively.
  - Their UB must be reported by the interpreter, with the expected reason.
  - Where a sanitizer can see that kind of UB, the program must also fail
    under `gcc -fsanitize=address,undefined`.

## Next steps

1. **Grow the corpus.** Then add a random program generator in Lean (in the
   style of Csmith), so that differential testing scales.
2. ~~**`switch`, `goto` and labels.**~~ Done (decision 7).
3. **Floating point.** The Lean IEEE 754 model is there
   (`safecc.C.Ieee`: binary32, binary64 and binary128), used by the
   front end (05-frontend, stage 8). Next: floating types in the core
   language with the model as their meaning.
4. **Unsequenced side effects.** Ruled out in the safe profile (stage 26
   of 07-safe-profile); detecting them dynamically is still open.
5. ~~**A small-step or relational semantics.**~~ Done (decision 8).
6. ~~**Observable behaviour.**~~ Done (decision 9).
7. **The first compiler pass.** Define the next intermediate language and
   prove the pass preserves behaviour (exit status, UB-freedom, and traces,
   including those of non-terminating programs) against the machine.
