# 64-bit integers on RV32: proving the lowering

Status: proved for programs without volatile 64-bit objects (2026-12-23).
The last section says what is done and what is not.

On RV32 the core program is lowered before it is compiled
(`safecc.Front.Wide`): an integer of 64 bits becomes a structure of two
words, and the operations on it become calls of functions. The end-to-end
theorem for the driver, `driver_compile_exit_init`, covers only programs
the lowering leaves as they are (`Wide.narrowProg`). This note says how the
lowering is proved. The theorem without that hypothesis is
`driver_compile_exit_room` (`safecc/EndToEndWide.lean`); its older form
`driver_compile_exit_wide` has a premise about the lowered program.

## The statement

Let `p1` be the core program and `low` its lowering, both started on the
same platform. If `main` of `p1` returns `v`, with enough fuel, and leaves
the events `evs`, then the run of `low` with enough fuel

1. returns `v` and leaves the events `evs`, or
2. runs out of memory (`Lim`).

The direction is that of all passes: the source is defined, so the target
does the same. There is nothing to say about a source with undefined
behaviour (§3.4.3), so the functions need no particular result there:
signed overflow, a shift by 64, a division by zero, `INT64_MIN / -1`.

### Why there is a second case

A call of a function takes a frame and room for its objects
(`Platform.frameRoom`, `Mem.fits`). The core program has an operator
there, which takes none. So `low` may run out of memory where `p1` does
not (§5.2.4.1). For floating-point arithmetic the same thing is in the
semantics as a storage (`callStore`); here it is a case of the result.

The case goes away when the core program runs with less memory than `low`.
The next section says how much less.

Arithmetic, conversions, pointers, missing returns, wrong calls and
ill-formed programs are not among the cases: a lowering that made
undefined arithmetic would make the theorem false.

### The room for the functions

The functions that the lowering adds call no function of the program, and
each other only in one direction, so what they need at a time has a bound.
`Wide.memNeed` computes it from the program and the frame sizes: `n.1`
bytes for parameters and objects, `n.2` bytes for frames, the most over all
added functions with everything they call. `Wide.userPlatform` is the
platform with that much less: the memory for objects ends `n.1` bytes
earlier, and `frameRoom` is `n.2` bytes smaller. For a program that is not
lowered it is the platform itself. `Wide.forTarget_room` says that if
`main` of `p1` returns on `userPlatform`, then `main` of `low` returns on
the whole platform, with the same value and events and no second case.

*Why this form.* There were three candidates.

* *A bound as a hypothesis on the run*: "at every call at least `n` bytes
  are free". It speaks of every state of a run, and the surface semantics
  has no such notion.
* *A storage in the semantics*, as for floating point: every operator on
  64-bit integers takes room. It would change the surface semantics on RV32
  for something that is a property of this compiler.
* *A smaller machine.* The C program is the same and the semantics is the
  same. Only the numbers that say how much memory there is change, and the
  statement has them already: `room := frameRoom` in the surface program,
  and the floor in the platform that `InitMem` and `startProgram` take. A
  reader sees a C program that runs on a machine with a little less stack.

The third is what the theorem has. The numbers are small. For the 28
programs of `tests/Run` that the lowering changes, `n.1` is at most 392
bytes and `n.2` at most 2560, and the layout of the driver has 16 MB of
each.

*What happens without a bound.* `memNeed` is an `Option`. If it were
`none`, or more than the room for frames, `userPlatform` would be a
platform on which nothing starts, and the theorem would say nothing. A test
in `safecc_tests/Wide.lean` checks for every program there that there is a
bound; that there always is one is not proved.

*The proof* (`Room.lean`). That the functions stay within the bound is
`safecc.Safe.fineAll`, the theorem of the safe profile about code that
needs a bounded room (`setAside`). The simulation is stated for a
proposition `L`, "the lowered program may run out of memory" (`Run`,
`Does`), and `Spare` says that `L` holds or that the room is set aside, so
one proof gives both forms. The initial memories are equal but for the
floor (`startup_lower`).

### Pointers that went through a 64-bit integer

An integer that is read from the bytes of a pointer (through a union, or a
pointer to `long long`) has no provenance in the core semantics
(`Mem.decodeInt`). In `low` the same read is one of a structure, whose
value is its bytes, and they keep the provenance. If they are stored and
read as a pointer again, the pointer of `p1` has none and the one of `low`
may have that of an object. This is the only way in which the two come
apart, and the relation says so: a provenance that a pointer or a byte has
in `p1` it has in `low` too, and one without may have some in `low`.

For most operations that is enough. An access, `p + n`, `p - q` and
`p < q` are undefined in `p1` for a pointer without provenance, so there is
nothing to show. Three things remain.

* **`p == q`, `!p`, `if (p)`** are defined in `p1`, and undefined in `low`
  when the object has ended (§6.2.4p2). The lowering compares the
  addresses, `(unsigned)p == (unsigned)q`.
* **A volatile access to a register of a device** asks for a pointer
  without provenance (`Interp.isDeviceAccess`). The lowering makes the
  pointer anew from its address (`freshE`): for a register it has no
  provenance then, and for an object it has the right one (TS 6010, the
  conversion exposes the object). Both changes cost a register move or
  nothing: the executables of `tests/` for RV32 grow by at most 2 %, and
  most of them not at all.
* **A pointer whose bytes have different origins** has no provenance in
  `p1` (`Mem.decodePtr`), whatever object lies at its address. In `low`
  these bytes might agree, and give an object. By the rule above that is
  related, and there is nothing to show.

  Until the rule for such pointers was that, they got a provenance from
  their address if the object was exposed. The relation then had to know for
  every word which kind of bytes it holds, and `okProg` excluded programs
  that both convert a pointer to an integer and copy a structure whose
  alignment is below that of a word.

### Values that carry a byte

A value of character type may carry the byte it was read from
([03-semantics.md](03-semantics.md)). In `low` it does so more often: where
`p1` has the number of a byte of a 64-bit integer, `low` may have that byte
with a provenance; and where `p1` has an indeterminate byte, `low` may have a
number. `VR` says so. The two behave the same wherever `p1` is defined, with
one condition that the integer promotions give: no operand of an arithmetic
operator, no shift count and no operand of a `switch` has a character type,
since the interpreter takes none there (`okE`, `promoted`).

## What is related to what

* **Addresses.** Every object of `p1` is at the same address in `low`. A
  program can see addresses (§6.3.2.3p6), so nothing weaker works for all
  programs. The allocation oracle of the compiler is a stack
  (`Placement.stack`): the address of a new object depends on the live
  objects only. So `low` may allocate objects of its own as long as they
  are dead again before the next object of `p1` is allocated.
  - The objects of the functions are: they live during the call.
  - *Temporaries* in the blocks of the program are not. The old lowering
    had some: the address and the old value of a compound assignment, the
    value of a `switch`, the address of a volatile object. The new one
    has none (see below). This is the main change to `lower`.
* **Allocations.** A map `f` from the allocations of `p1` to those of
  `low`, injective; the related ones have the same kind, base, size,
  liveness, read-only flag, and related bytes. The allocations of `low`
  that are not in the image are dead. The identifiers differ, since
  the dead objects of the calls take some.
* **Bytes.** The same value; what is indeterminate in `p1` may have any
  value in `low`; the provenance is the counterpart (`f`) of the one in
  `p1`, or there is none in `p1`.
* **Values.** An integer of 32 bits or less: itself. A 64-bit integer `x`:
  8 bytes with the value of `x` modulo `2^64`. A pointer: one with
  the same address and the counterpart of its provenance, if it has one. A
  structure: related bytes.
* **Types.** `ty t` has the size and the alignment of `t`: the structure of
  two words has the alignment 8. So layouts, offsets, array strides and
  the initial memory are the same.
* **Static objects and functions.** `low` has more functions, and start-up
  gives each an address (`startup`). The theorem compares with `p1` with
  functions of the same names in front, as `linkedUnit_runStaticM` does
  for floating-point arithmetic: the memory the program starts with
  (`InitMem`) lists the names.
* **Events.** An access to a volatile object of 64 bits is two accesses of
  words in `low`, the low one first. §6.7.3p7 leaves to the
  implementation what an access is, but the core semantics has made its
  choice: one event of 8 bytes. The two disagree, so programs with such
  objects are outside the fragment (`okProg`). Two ways to include them:
  let the core semantics emit two events on targets of 32 bits (a change
  of a locked definition, and right for the hardware), or relate the
  traces by splitting. It is left open, with a proposal at the end of this
  note; a volatile object of up to 32 bits, device registers included, is
  in.

## The lowering without temporaries

The translation is a pure function on expressions.

* **`l op= r`** where the object or the operation has 64 bits. If the
  value is the new one and evaluating `l` and `r` changes nothing
  (`simpleLv`): `l = l op r`, with `l` evaluated twice. Otherwise a call
  of a function made for the combination of types and operator,
  `upd(&l, r)`: it reads the object, computes, stores, and returns the old
  or the new value. That is the order of the core semantics: the address,
  the right operand, the old value, the store.
* **`x++;`** as a statement has the value nobody uses: it is `++x`.
* **`switch`** on 64 bits: `switch (sel(e))`, where the function `sel`, made
  for the list of the `case` constants, gives the number of the one that
  its argument equals, or 0.
* **Volatile accesses** are calls of `vld(&e)` and `vst(&l, r)`.
* **Division** has no pointer parameter any more: the remainder is
  `a - a / b * b`.

The lowering for the compiler *with run-time checks* stays as it was,
with its temporaries: the check of the safe profile follows assignments
object by object, and does not take the address of an element passed to a
function in every place. No end-to-end theorem uses it.

## The proof

All files are in `safecc/Front/Wide`.

1. **The functions** (`Core.lean`) are terms of the core language, written
   by a script from the C text (`Text.lean`); a test compares them with
   what the elaborator gives for the text, as for `Fp`.
2. **Their execution** (`Run.lean`, `Vc.lean`, `Rep.lean`, `Sound.lean`).
   All of them compute on words and pairs of words in their own objects,
   without pointers. `wp` gives a condition on such stores; `FnOk.calls`
   says that the interpreter does what it says, up to `Lim`, and that the
   memory of the caller is as before, with dead objects added.
3. **Their values** (`Spec.lean`, `Code.lean`, `Correct.lean`,
   `Values.lean`): each function returns what its specification says, on
   all arguments that meet its condition (`needs_calls`), and that is the
   two words of what the operator gives (`arith_spec`, `cmp_spec`,
   `neg_spec`, `bnot_spec`).
4. **Memory** (`Rel.lean`): the relation `MR`; **the actions** of the
   interpreter on related memories (`Act.lean`, `ActVal.lean`,
   `ActMem.lean`).
5. **The functions made for a program** (`Local.lean`, `GenCall.lean`):
   `upd_call`, `Ev_sel`. While one runs, the lowered program has objects
   that the core program does not have (`Loc`).
6. **The simulation** (`Expr.lean`, `Sim.lean`, `Kinds.lean`,
   `SimExpr.lean`, `SimStmt.lean`): the theorem `sim`, by induction on the
   fuel of the core program, for lvalues, expressions, arguments, calls
   and statements.
7. **Start-up and the program** (`Layout.lean`, `Start.lean`,
   `Program.lean`): both programs start with the same memory
   (`start_rel`), and `forTarget_run` is the statement above for what the
   driver compiles.
8. **The room for the functions** (`Room.lean`): `setAside`, and
   `forTarget_room` in `Program.lean`. Then `safecc/EndToEndWide.lean`.

## The fragment

`Wide.okProg` (`Ok.lean`) is computable. It asks for what the elaborator
gives anyway (the type a conversion names is that of its operand, the two
arms of `?:` have one type, no floating types, which `Fp.coreProgram` has
replaced, no object of 2 GB or more), and excludes volatile objects of 64
bits. The tests of
`safecc_tests/Wide.lean` compute it for each of their programs.

## The hypotheses of the end-to-end theorem

`driver_compile_exit_room` has the hypotheses of
`driver_compile_exit_init`, with these differences. It has none about the
lowered program.

* `hw`: `okProg` in place of `narrowProg`, and only for a program that the
  lowering changes (`Wide.changes`). By computation.
* `hi`: the memory the source defines (`InitMem`) lists the functions of
  the lowering (`Wide.addedFuns`) before the others. By computation. The
  theorem says in its conclusion that the initializations succeed from it.
* The start (`hst`), `hi` and the room for frames of the surface program
  are those of `Wide.userPlatform` (above).

`driver_compile_exit_wide` is the older form. There the C program runs on
the whole platform, and for a program that is changed the statement about
the process has the premise that no run of the lowered program runs out of
memory, for the answers `I` of the devices it is about. One run that
returns is enough (`Wide.no_limit`). Neither form follows from the other: a
program that needs the last bytes of the memory may meet the hypotheses of
this one only. Both have a version for floating types (`_fp`).

What `lower` checks itself is no hypothesis: that no two functions have one
name, and that no name of the program is one of the lowering.
`safecc_tests/EndToEndWide.lean` has a program with all of it discharged by
the kernel, up to the exit status of the process, for both forms; for
`driver_compile_exit_room` that is for all answers of the devices.

## What is not done

* **Volatile objects of 64 bits**: the proposal below.
* **That `memNeed` always has a value** is computed for each program, not
  proved for all.
* **The compiler with run-time checks** has a lowering of its own
  (`Checked.lean`). It is tested, not proved.

## Proposal: volatile objects of 64 bits on RV32

Nothing of this is implemented.

### What there is to decide

An access to a volatile object is a side effect (§5.1.2.3p2), and part of
the observable behaviour (§5.1.2.3p6). What constitutes an access is
implementation-defined (§6.7.3p7). RV32 has no instruction that loads or
stores 8 bytes, so the executable makes two accesses of 4 bytes. The core
semantics and the surface semantics both say that there is one, of 8 bytes
(`volatileLoad`, `vget`). At a device register the difference is visible:
the trace of the process has two events, and the device is asked twice.
So no theorem can include these accesses as the definitions are.

In ordinary memory the end-to-end theorems show no volatile access, since
`deviceEvents` keeps those that reach a device.

### The choices

**A. One access of 8 bytes, as now.** No definition changes. A 64-bit
access to a device on RV32 has to be excluded, for example by
`accepts a 8 = false` for the platforms of RV32: then the access is
undefined in the core. Objects in ordinary memory could come in if the
simulation related `deviceEvents` instead of all events. That makes the
conclusion of the locked `forTarget_run` weaker, and leaves a definition of
an access that the machine does not meet: it would have to be given up the
day the theorem shows accesses to ordinary memory.

**B. Two accesses, made by the core semantics.** `volatileLoad` and
`volatileStore` do one access for each part of register width, the lower
address first, with the width from the data model.
- *Locked definitions*: those two, and `vget`, `vput` and `vrdMem` of the
  surface semantics. Theorem texts stay.
- *RV64*: the same meaning. No integer is wider than a register, so the new
  definitions can be proved equal to the old ones there.
- *Cost*: 30 files of the back end, the safe profile and the lowering
  mention the two actions. The passes before instruction selection are
  proved for any kind of integer, so they would have to treat an access as
  a sequence. After that, `vld` and `vst` are two more made functions to
  prove.

**C. Two accesses, made by the elaborator.** The core language keeps its
rule, one access for each `vload` and `vstore`. On a target of 32 bits the
elaborator writes a read of a 64-bit volatile object as two reads of
`unsigned int`, the lower address first, and puts the value together; and a
store as two stores. It does this already for the halves of a volatile
`long double`.
- *Locked definitions*: `vget`, `vput` and `vrdMem`, which give one event
  for each part. The core semantics, the passes and the theorem texts stay.
- *RV64*: the core program is the same, and the surface definitions are
  equal to the old ones, by the same argument as in B.
- *Cost*: `Conv.lean` (`rval`, `assignEV`, `volatileOpEV`, `volatileOnce`),
  `ElabVol.lean`, `ElabPEffBase.lean` and the lemmas about the three
  definitions (5 files mention them). The value stored is needed twice, so
  the elaborator needs a second object of its own beside `.scratch`, which
  may hold the right operand of `op=` at that time. The lvalue is evaluated
  twice, so the proved fragment has to ask that it has no side effect, as it
  does for `op=` on volatile objects now.
- *The lowering* has no wide `vload` left to translate. `okE` keeps its
  condition, which every program from the elaborator then meets, and `vld`
  and `vst` go. A small rule that makes a pair directly from two words keeps
  the code as short as it is.

**D. Two traces and a relation.** The source has one event, the process two,
and the theorem says that one trace is the other one split. No definition
changes, but the conclusion gets a function on traces, and the answers of
the devices to the source have to be derived from those to the machine,
which for an answer that changes between the two halves is not one value a
device gave. It is the hardest to read.

### Recommendation

C. §6.7.3p7 gives the choice to the implementation, and the elaborator is
where this compiler makes such choices. The definition is then what the
hardware does, on both targets, and neither the back end nor its locked
definitions change. B has the same meaning for a user and costs more
proofs. The first step would be the three definitions with the proof that
they are the old ones on RV64, in a commit of its own, since they are
locked.

What a user has to know with B or C, and what the safety manual should say:
a 64-bit volatile access on RV32 is two accesses, low word first, and is not
atomic. A 64-bit timer may change between them; the way to read one is high,
low, high, and again if the high words differ. An interrupt may come between
them too; interrupts are outside the semantics.
