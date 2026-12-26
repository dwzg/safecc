# `volatile` in the proved fragment

Status (2026-12-26): steps 1 to 4 are proved, for volatile objects of
integer type in ordinary memory; the recommendations below were followed.
Of step 6, whole structures and the pointers are proved, but for `op=`, `++` and
`--` on a pointer. The rest of step 6, and steps 5, 7 and 8 are open. The compiler handles `volatile`, and the back end
is proved for it. This note says what it takes to bring programs with
`volatile` into the end-to-end theorems of `safecc.EndToEnd`, in which
order, and what had to be decided first. It was written before the code:
where it says "today", it means before step 1.

## What is proved (steps 1 to 4)

- **Qualifiers.** `Qual` (`safecc.Front.Sem.Qual`): whether an object, a
  member or what a pointer points to is `const` and whether it is
  `volatile`. It takes the place of the one flag for `const` in the
  declarations, the typedef names, the members and the lvalues.
- **Accesses to integers** (`vkind`). Their lvalue conversion (`qconv`) is a
  read (`vget`), a store in them is `vput`; each adds one event to
  `Mem.events`. The value of `v = e` is not read back. The bytes of a
  read count as read *and* written (`vrdOf`), so `v + v` is undefined,
  and the read is not a pending one, so `v = v + 1` is not.
- **Pointers.** `vty` says which lvalues are accessed as volatile objects: those of
  integer and of pointer type. A read of a pointer is `readPtr` and one event with
  its address (`vrdMem`), so the value keeps its provenance; a store is `vasgnP`, and
  the initialization of an automatic one is a store too (`linitVP`). In `E->f` and
  `*E` the pointer `E` is read, so where the implementation would evaluate `E` more
  than once, `volBase` counts that access.
- **`op=`, `++`, `--`** (`vupd`, `qvupd`): the right operand, then the
  lvalue, then one read and one store. The lvalue must have no side
  effect, a volatile read included (`pureE`, `volIn`): names, members,
  subscripts, `*`, `&` and casts between pointer types, so the forms of
  vendor headers, `((T *)block)->CR |= x` and `(&hw)->SR &= ~x`.
- **Order.** The implementation's: operands from left to right, the right
  operand of an assignment first. It is one the standard allows (§6.5p3).
  `run_order` speaks of the integer fragment of `Effect.lean`, which has
  no volatile objects, and stands as it was.
- **Where they are**: named objects at file scope, `static` or automatic,
  members (declared volatile, or of a volatile structure), elements, and
  through pointers. The initialization of an automatic object is a store
  (`linitV`); that of the others is before the program starts.

Outside, and rejected by `lunit` (tests in `safecc_tests/Sem.lean`,
`volOut`): volatile pointers, floating objects, bit-fields, anonymous
members and parameters; the volatile members of the value of an assignment or of `?:`
(those of a call's value are read from the object that keeps it, `Ast.derefKept`);
volatile arrays and structures with an
initializer in a block, and volatile compound literals; `op=`, `++` and
`--` where the lvalue has a side effect or reads a volatile object
(`a[i++] += 1`, `a[v]++`), and the postfix operators on a volatile
`_Bool`, which the compiler does through temporary objects; `sizeof` of a
volatile object in an integer constant expression; the qualifier before
the definition of a structure (`volatile struct {...} x;`). An object of
such a type may be declared; it is an access to it that is not of the
fragment.

Programs with device registers are outside too. The semantics has no
devices, so an access there would be undefined, which claims nothing about
the program but is not its meaning. `lunit` rejects a cast of a constant
address to a pointer to volatile objects (`ldevCast`). An address that is
computed in another way (`(volatile int *)(base + 4)`) is not found: there
the accesses are undefined in the semantics, and the theorems, which are
about executions without undefined behaviour, say nothing.

`uart_ring.c` is inside. `regs.c` is not, for a reason that has nothing to
do with `volatile`: `offsetof` in a `_Static_assert`, an integer constant
expression made from an address (§7.19p3).

## What is there

**The core language** has two forms, `vload k e` and `vstore k lhs rhs`,
for integer and pointer types. `volatileLoad` and `volatileStore`
(`safecc.C.Interp`) do one of two things:

- *A device.* The pointer has no provenance and the bytes lie in a device
  region that accepts the access (`isDeviceAccess`). A read gives
  `Platform.input` of the device events so far; a write changes no object.
- *An object.* Anything else is an ordinary load or store, with its
  undefined behaviour.

Both then append `vread` or `vwrite` (address, size, value) to
`Mem.events`. No other action touches that list (`safecc.C.Events`).

**The back end** keeps the *device* events: `compile_correct` and the
end-to-end theorems speak of `deviceEvents pf m'.events.reverse`, the
accesses that reach a device, each with its bytes. Accesses to volatile
objects in ordinary memory are in the core trace, not in the trace of the
executable. They are still performed: the back end removes no load.

**The elaborator** decides what an access is (05-frontend, "Volatile
objects"): once for an integer or a pointer; two halves for `long double`; byte by byte
for a bit-field; none for a structure as a whole.

**The surface semantics** already runs on the core's `Mem`, so it already
has a field `events`. No program of the fragment changes it. The
theorems' trace `deviceEvents o.pf m'.events.reverse` is therefore always
empty today, although nothing states that.

**The safe profile** checks core programs, so it already covers device
registers at constant addresses (07-safe-profile, stage 13). Its theorem
does not depend on the surface semantics.

## What the standard asks

- §5.1.2.3p2: accessing a volatile object is a side effect, reading
  included.
- §5.1.2.3p6: accesses to volatile objects are evaluated strictly
  according to the rules of the abstract machine. They are the first of
  the three items of observable behaviour.
- §5.1.2.3p4: the part of an expression whose value is not used need not
  be evaluated, unless it has a needed side effect. So `x;` with a
  volatile `x` reads it.
- §6.7.3p7: such an object may change in ways unknown to the
  implementation. An expression that refers to it is evaluated strictly
  by the abstract machine, and at every sequence point its stored value
  agrees with the abstract machine's, but for those unknown changes.
  *What constitutes an access is implementation-defined.*
- §6.7.3p6: referring to an object defined `volatile` through an lvalue
  of a type that is not is undefined.
- §6.5p2: a side effect on a scalar object unsequenced relative to a
  different side effect on it, or to a value computation using its value,
  is undefined. As a read of a volatile object is a side effect, `v + v`
  and `v - v` fall under this sentence, read literally.
- §6.5p3, §6.5.2.2p10: the order of `v + w`, two volatile objects, is
  unspecified, or indeterminate for the bodies of functions called. The
  standard allows two traces.

## Which accesses there are

The implementation has to define an access. The definition should be the
elaborator's, stated in the semantics rather than discovered in the core
program:

| Lvalue | Read | Write |
|---|---|---|
| integer | one access of its size | one access |
| pointer | one access of its size; the event has the address as a number, the value its provenance | one access |
| `float`, `double` | one access of its size | one access |
| `long double` | two of 8 bytes, the low half first | the same |
| bit-field | one per byte that holds it, by address | evaluates the right operand, reads the shared bytes, then writes all its bytes |
| structure or union as a whole | none | none |
| `op=`, `++`, `--` | the read, then the write | |

Points to note:

- An assignment does not read the object back. §6.5.16p3 and its footnote
  leave that open. The value of `v = e` is the converted value of `e`.
- The operand of `sizeof` is not evaluated, so it is not accessed.
- `&v`, and an array that decays, access nothing.
- A *member* is volatile if its declaration or the type of the structure
  lvalue says so (§6.5.2.3p3). This is `const` today: `Cl.lv` carries one
  flag, and `σ.cq` holds the member qualifiers.
- A pointer is accessed by the same forms as an integer, `vload` and `vstore`,
  which have the type of the object (`Interp.volatilePtrLoad`,
  `volatilePtrStore`). The value keeps its provenance, and the event has the
  address as a number. Once provenance is erased the access is one of an
  `unsigned long` (`Raw.volKind`), so that the machine code is that of an
  integer. At a device it is undefined in the core, as no register holds a
  provenance, so the semantics must not promise a volatile pointer *in* a
  device register. Until 2026-12-26 a read was two loads, one for the event and
  one for the value, and a write two stores and a load: an interrupt between
  them made the program use another value than that of the event (§5.1.2.3p6).
- `scripts/volatile-accesses.py` compares the loads and stores of the
  executables with the table, for every type of object.

## Where the trace lives

There are two candidates.

1. **In the memory**, as in the core. `qrun` returns a `Mem` already. A
   volatile read becomes a memory-changing step: `qconv` of a volatile
   lvalue returns a new memory instead of the old one.
2. **In the results**: `qrun` and `LRes` get a list of events beside the
   footprint.

The first is recommended. All refinement theorems say that the surface
run and the core run end in *the same* memory. With events in the memory
they say at once that the traces are equal, without a new conclusion
anywhere. The second needs the trace in `LRes`, in every rule of `LExec`,
`LItems` and `LCall`, in `Justified`, and in every theorem about them.

The cost of the first is that "evaluating an lvalue conversion leaves the
memory alone" stops being true. `qconv` has the right type for the change
(it is a function on `SV × Mem × BFoot`). Its lemmas that conclude
`m' = m` need the hypothesis that the lvalue is not volatile.
`peffOk`-style syntactic conditions that mean "no side effect" (the
operand evaluated twice by `onceLv`, `effectFree`) must treat a volatile
read as an effect.

What it means for the locked statements:

- `LRun`, `LExec`, `LCall` and `LProg.Returns` keep their shape in stage 1.
- `emptyMem` and `InitMem` already fix `events := []`.
- `allocObjs`, `linitObjs` and `lprotect` are unchanged. The
  initialization of a volatile object is no access: it happens before the
  program starts (§5.1.2p1), or, for an automatic object, the elaborator
  makes it a `vstore`. §6.7.9 does not call it an access, so this is
  implementation-defined and has to be written down.

## The values a device gives

A device read needs `Platform`: the regions, `accepts`, and `input`. The
surface semantics has none of them. `LProg` would get a field
`pf : Platform`, and `qrun` would read it (through `PEnv`, as it reads
`σ.call`). `isDeviceAccess`, `deviceBits` and `inDevice` can be used as
they are: they mention only `Platform` and pointers.

This is where the end-to-end statement has to change. Today it is, in
short:

```
hr : P.Returns argv m v m'        -- one run of the source
⊢ … ∧ ∀ I : Rv.Input, (the process with input I) terminates exactly with
      status v and trace deviceEvents pf m'.events.reverse
```

The run `hr` does not depend on `I`, since no program of the fragment
reads a device. With device reads the value, the memory and even
termination depend on it, so the quantifier has to move out:

```
∀ I : Rv.Input,
  hr : (P.withInput I).Returns argv m v m'
  ⊢ (the process with input I) terminates exactly with status v and trace
    deviceEvents pf m'.events.reverse
```

For a program without device reads the old statement follows, because
`Returns` does not depend on `I` then. That should be proved as a
corollary (`Returns.withInput`), so that the locked theorem stays, as
strong as it is, next to the new one. `compile_exit_of_runMain_input`,
which gives the back end's half for each `I`, already has the needed form.

Inputs that change with time need nothing here: `safecc.Rv.Timed` reduces
them to the quantification over `I`.

## Order

The semantics evaluates operands from left to right, or as the elaborator
does where that differs (a subscript `i[a]`, an assignment to a
bit-field). `run_order` justifies that choice for the integer fragment of
`Effect.lean`: if one order gives a value, all orders give the same
value, memory and accesses. With events in the memory that is **false**
for `v + w`: the values agree if both are ordinary memory, the traces do
not. For two device registers even the values may differ.

There are three ways out:

- **(a) Undefined.** Treat an event as a write to one ghost location, so
  that two unsequenced volatile accesses clash. `run_order` stays true
  literally. It rejects defined programs: `t->CNT < t->CCR[0]` and
  `r->head - r->tail` are in the held-out programs, and are everyday
  driver code.
- **(b) A fixed order, documented.** The semantics gives the trace of the
  implementation's order. The theorem then says that the executable shows
  the trace of *one* order the standard allows (§5.1.2.3p6 with §6.5p3),
  which is what correctness of an implementation means. Nothing is
  rejected, but the reader must be told that the trace is not the only
  one.
- **(c) A relation** of all allowed traces, with the theorem that the
  compiled trace is among them. This is the most faithful to the
  standard, and needs a nondeterministic `qrun`. It is worth doing only
  if interleavings (which `run_order` leaves out too) are done with it.

Recommended: (b), with `run_order` restated for what it can say. Two
evaluations of which at most one has an event commute as before. For the
others the *values and objects* agree when no device is read, and the
trace is a permutation. That is a statement about `runO`, with
`Mem` compared up to `events`.

`v + v` on the *same* volatile object is a separate question. §6.5p2 read
literally makes it undefined, and gcc and clang both compile it to two
reads. The semantics should call it undefined (`unseq`), since that only
rejects programs: the footprint of a volatile read then records the bytes
as *read and written*. This costs no held-out program.

## Volatile objects in ordinary memory

Here `volatile` changes nothing but the trace, and no value depends on
the platform. Interrupt handlers and signal handlers, which may change
such an object, are not modelled in the core (03-semantics, 9) and stay
out. The semantics gives the value last stored, one of the behaviours
§6.7.3p7 allows and the only one without an environment.

That accesses to ordinary volatile objects are in `m'.events` but are
filtered from the theorem's conclusion is an existing gap (08-open-work,
"Minor"). It is a fact about the back end: the executable's trace is
defined at the bus, and memory is inside. The surface work neither
closes it nor depends on it.

§6.7.3p6, access through an lvalue that is not volatile, needs no check.
The constraint of §6.5.16.1p1 stops implicit conversions that drop the
qualifier. A cast can still drop it, and the semantics would give the
access the meaning of an ordinary one. That accepts an undefined program,
as for `const` automatic objects today, and only strengthens the theorem.

## What would come in

| Program | Needs |
|---|---|
| `tests/Heldout/regs.c` | volatile members, arrays of volatile elements, `op=` and `++` on them, a cast from `uint32_t *` to a structure pointer |
| `tests/Heldout/uart_ring.c` | volatile members, volatile objects at file scope, a member through a pointer to `const` |
| `tests/Run/volatile.c` | arrays of volatile elements, `op=` with a side effect in the lvalue |
| `tests/Run/misc.c` | a volatile object at file scope, pointer to volatile |
| `tests/Run/generic.c` | a volatile automatic object |
| `tests/Run/volatile_struct.c` | whole structures with volatile members, calls that return them |
| `tests/Run/volatile_list.c` | volatile pointers, to functions too: members, elements, automatic objects |
| `tests/Run/volatile_bitfield.c` | volatile bit-fields |
| `tests/Run/array_param.c` | `volatile` in the brackets of a parameter |
| `tests/Run/volatile_pointer.c`, `volatile_wide.c`, `long_double.c` | also what 09-floats plans, and the lowering of `Front.Wide` for RV32 |

Both held-out programs simulate their devices in ordinary memory, so
**no program of the two corpora needs a device**. This list is from
reading the sources and the first rejection `paper-fragment --why` gives;
each may have a second reason behind the first.

## Steps

The difficulty is relative to what the fragment has cost so far: *small*
is a member of a flexible array, *medium* is bit-fields in initializers,
*large* is calls.

1. **The qualifier in the types of the fragment.** *Medium.* `volatile`
   beside `const` in `primSpecs`, `suSpecs`, `tdSpecs`, `ptrDecl`,
   `LMem`, `σ.cq` and `Cl.lv`; the constraint of §6.5.16.1p1 in `ptrAsg`.
   The pair of flags becomes `Quals`. Until step 2 an access is not of
   the fragment, so programs with unused volatile members come in and the
   existing proofs keep their conclusions. It touches almost every
   signature: do it alone, when no other branch is open.
2. **Reads and writes of volatile integers.** *Medium to large.* `qconv`
   and `qstore` record events. `elab_peff` for `vload` and `vstore`. The
   lemmas "lvalue conversion keeps the memory" are split. The footprint
   of a volatile read is a write (`v + v`). `BFoot` lemmas are unchanged.
3. **`op=`, `++`, `--`.** *Medium.* `volatileOpEV` uses `onceLv` and
   temporaries. The proofs for bit-fields (`ElabBit`) have the same
   shape, as they too go through temporaries.
4. **Members, elements, pointers to volatile, file scope and `static`.**
   *Small* after 1 to 3. `regs.c`, `uart_ring.c`, `volatile.c`, `misc.c`
   and `generic.c` should come in here.
5. **Order.** *Medium.* `run_order` restated as above.
6. **Pointers and bit-fields that are volatile, whole structures.**
   *Medium.* Each has its own elaboration. Whole structures are free: no
   event.
7. **Devices.** *Large.* `Platform` in `LProg` and `PEnv`; the access
   through a pointer without provenance; the new end-to-end theorem with
   `∀ I` outside, and today's as its corollary. `Pointer` arithmetic on
   such a pointer is undefined in the core, so `*(volatile T *)A` and
   members of it are the forms to support, as in the safe profile.
8. **Volatile floating objects.** *Small* after 09-floats, one or two
   accesses by the encoding.

Steps 1 to 4 bring in the programs we have. Step 7 brings in the programs
`volatile` is for.

## Open decisions

| Question | Recommendation |
|---|---|
| Where the trace lives | In `Mem.events`, as the core has it |
| Order of unsequenced accesses to different volatile objects | The implementation's order, documented; `run_order` weakened to a permutation of the trace |
| `v + v` | Undefined, read literally from §6.5p2 |
| Devices in the first version | No: ordinary memory first, with the locked statements unchanged |
| The end-to-end theorem with devices | A new theorem with the input quantified outside; today's kept as a corollary |
| Initialization of an automatic volatile object | As the elaborator has it, and written into the table of accesses |
| Structures as a whole | No access, as documented in 05-frontend |
| Whether to show accesses to ordinary volatile objects in the executable's trace | No: it needs a notion of observation inside the processor, for the back end to define |
