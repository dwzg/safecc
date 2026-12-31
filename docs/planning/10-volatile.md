# `volatile` in the proved fragment

Status (2026-12-27): steps 1 to 4 are proved, for volatile objects of
integer type in ordinary memory; the recommendations below were followed.
Step 6 is proved too: whole structures, bit-fields, and pointers; and step 7, the registers of devices ("Devices" below). Step 8 is proved for `float` and
`double` since 2026-12-31. Step 5 is open. The compiler handles `volatile`, and the back end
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
  the initialization of an automatic one is a store too (`linitV`). In `E->f` and
  `*E` the pointer `E` is read, so where the implementation would evaluate `E` more
  than once, `volBase` counts that access.
  `op=`, `++` and `--` on a pointer are as on an integer (`vupdT`, `Elab.volatileOnceP`): one read and
  one store. The value of `p++` is the pointer that is stored, moved back (`move_back`).
- **`float` and `double`.** Read by `readFlt`, stored by `vasgnP` (and `linitVP`), in one access each;
  the event has the encoding (`vseen`), as the elaborator accesses the object by the unsigned integer
  type of its size (`Elab.Fp.repr`: `QR.vloadF`, `QR.vstoreF`). In a register of a device such an access is
  undefined in the semantics. `op=`, `++` and `--` read the object once and store it once (`fput`), as
  those on other floating objects do, with the object found as there (`lvWay`).
- **`long double`.** Each read and each store is two accesses of 8 bytes, the low half first (`vevents`; on RV32
  each of them is two of 4). A read evaluates the lvalue once for each half (`Elab.ldLoad`) and puts the value together by
  a call of `mk128` (`vjoin`, `FOp.ldc`), so the lvalue must have no side effect (`ldFree`: its form shows
  none, and it reads no volatile object). A store (`ldAsg`, `ldPut`, `fpStepP`) keeps the value in `.wide` and the
  address in `.place` and stores the halves through that. The lvalue is not evaluated again for the second
  half: the first store may have changed what it reads, as in `p->self->q = x` where `q` and `self` are
  members of one union. An earlier draft did evaluate it again; the proof asked for the reason why it
  gives the same object, and there is none. Outside, and compiled with temporary objects: an lvalue with a side
  effect or a volatile read, `E++` and `E--` (they would need a second object for a value), and
  the initializer of an automatic object.
- **Bit-fields** (`safecc.Front.Sem.VolBit`). `bfUnit` is the rule for the unit (below),
  written for the semantics on its own; `bfUnit_elab` proves that the elaborator has the same.
  A read is `unitGet`, an assignment `unitStore`, and `op=`, `++` and `--` are `unitUpd`; each makes
  one load or store of the unit, with its value in the event. Outside: a bit-field that is
  accessed by its bytes, and `op=` with an operand of a floating type.
- **`op=`, `++`, `--`** on integers (`vupd`, `qvupd`): the right operand, then the
  lvalue, then one read and one store. An lvalue without side effects, a volatile
  read included (`pureE`, `volIn`), is evaluated where it is used: names, members,
  subscripts, `*`, `&` and casts between pointer types, so the forms of
  vendor headers, `((T *)block)->CR |= x` and `(&hw)->SR &= ~x`. The address that another
  one designates (`a[i++] += 1`, `a[v]++`) is kept in an object of the function
  (`Elab.volatilePlace`). With a right operand of a floating type the operation is that
  of the floating types, and the accesses are `vload` and `vasgn` (`fput`).
- **Order.** The implementation's: operands from left to right, the right
  operand of an assignment first. It is one the standard allows (§6.5p3).
  `run_order` speaks of the integer fragment of `Effect.lean`, which has
  no volatile objects, and stands as it was.
- **Where they are**: named objects at file scope, `static` or automatic,
  members (declared volatile, or of a volatile structure), elements, and
  through pointers; and parameters (`pqual`), which the call gives their values without an
  access. The initialization of an automatic object is a store of each scalar that its
  initializer sets, or leaves to be zero (`linitV`, `lstoreI`), of a bit-field that is left out
  one of each byte that holds it; that of the others is before the
  program starts.

Outside, and rejected by `lunit` (tests in `safecc_tests/Sem.lean`,
`volOut`): a volatile
`long double` in the cases above, anonymous volatile members; the volatile members of the value of an assignment or of `?:`
(those of a call's value are read from the object that keeps it, `Ast.derefKept`);
a list in a block that initializes a bit-field or a `long double` of a volatile
object, and volatile compound literals; the postfix operators
on a volatile `_Bool`, which the compiler does through temporary objects; `sizeof` of a
volatile object in an integer constant expression. An object of
such a type may be declared; it is an access to it that is not of the
fragment.

## Devices (step 7)

- **The rule.** The semantics has the devices of the platform on which a program runs (`LProg.pf`, `PEnv.pf`): their regions,
  the accesses they accept, and the input, which answers a read from the accesses to devices so far. A volatile access to an integer goes to a
  device if its pointer points to no object, but was made from an integer, and the devices accept the access (`devAt`).
  A read gives what the device answers, as a value of the type (`readDev`); for `_Bool` only 0 and 1 are values
  (§6.2.6.1p5). A store changes no object (`writeVol`). Both are one event, as every volatile access.
- **Undefined** are an address that is not aligned for the type (§6.3.2.3p7), an access that no device accepts, one that is not volatile,
  and one to a pointer object.
- **A region is like an array** (since 2026-12-27, `Mem.move`, `dist`, `order`). A pointer moves inside a region of a device and to one past its
  end, so `PLIC->priority[i]`, `*p++` and the second unit of a run of bit-fields work; two pointers into one region have a difference and an
  order. C and TS 6010 leave this undefined (§6.5.6p8, p9, §6.5.8p5), so an implementation may define it (§3.4.3p2). A step out of the
  region is undefined, and a pointer that was made from an integer and points neither to an object nor to a device does not move.
  The memory has the regions (`Mem.devs`), of which those count that keep a page of distance from the objects (`Mem.regions`), as every
  compiled layout has them. The rule looks at the address alone. With provenance in it, it would not survive the lowering of 64-bit
  integers, after which a pointer without provenance may have one.
- **Order.** Accesses to different registers in one expression, unsequenced, are made in the implementation's order, as
  above. Annex J.1 lets another compiler choose another one: write one access of a register to an expression.
- **The theorems.** `runFile_exit_spec` is about the input of the layout (`Layout.input`), with which the run is computed; if the run
  makes no access to a device it holds for every input (`runFile_exit_nodev`). The executable does not depend on the
  input: it is part of the statement. The theorems on loops that do not end hold for every input (`LProg.withInput`). Those that start from an
  elaborated unit (`driver_compile_exit_room` and the others) are about a source without devices, for every input.
- **Beside the compiler's proof**: `DevOk` says that the devices of the source are devices of the core program with the same answers. It is a field of the
  agreement of scopes (`PAgrees.dev`), and a run brings the platform into the scopes of its functions (`LFun.env`), so that the declarations of a unit
  see none.
- **Tests.** The programs of `tests/Device` make the same accesses in the surface semantics as in the interpreter, for two answers of
  the registers, and the executables under QEMU print the same (`scripts/difftest-run.sh`). In `safecc_tests/Surface.lean`
  the answers depend on the accesses before.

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
objects"): once for an integer or a pointer; two halves for `long double`; one access of its unit
for a bit-field ("Volatile bit-fields: the design"); none for a structure as a whole.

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
| bit-field | one of its unit (below) | evaluates the right operand, reads the unit unless the bit-field fills it, then writes it |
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
  makes each scalar of it a `vstore`. §6.7.9 does not call it an access, so this is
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
   members of it are the forms to support, as in the safe profile. Done ("Devices" above).
8. **Volatile floating objects.** *Small* after 09-floats, one or two
   accesses by the encoding. Done for `float` and `double`.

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

## Volatile bit-fields: the design

What an access to a volatile bit-field is, is implementation-defined (§6.7.3p7).
Until 2026-12-26 safecc accessed the bytes that hold it, one by one. That is wrong for
the use such members have, the fields of a device register: many registers can
only be accessed as a whole word. The RISC-V ELF psABI
(`riscv-cc.adoc` at commit 96c634b21f81 of 2026-12-22) does not mention `volatile`. For a full
`unsigned` container clang and gcc 14 make one 32-bit access for a read and a load
and a store for a write; this was measured on arm64 only, as no RISC-V compiler was at hand.

**The rule.** The *unit* of a bit-field with the declared type `T`, `s` bytes
wide, is the aligned sequence of `s` bytes that contains it; the layout puts
every bit-field inside one (§6.7.2.1p11, psABI). An access to a volatile bit-field
accesses

1. the unit, if no byte of it belongs to another member of the structure than the
   bit-fields of its run (padding may be in it);
2. otherwise the widest aligned sequence of 4, 2 or 1 bytes of which that holds
   and that contains the bit-field; and if there is none, as a bit-field may cross
   such a boundary, the bytes that hold it, by address.

- A read is one load of it. A simple assignment evaluates the right operand,
  loads the unit, and stores it with the new bits; `op=`, `++` and `--` are
  one load and one store. If the bit-field is the whole unit, a simple assignment
  does not load it.
- The unit of a `_Bool` bit-field is accessed as an `unsigned char`, never as
  a `_Bool`: the bits beside it make it a value other than 0 and 1.
- 64 bits on RV32 are two accesses of a word, the low one first, as for a volatile
  `long long`.
- The value of an assignment is the converted value, without a second read
  (§6.5.16p3 and its footnote leave that open). So `x.f = x.f` is a load for the
  read, and a load and a store for the write.

**What a unit must not touch.** Bit-fields after `: 0`, or after another
member, are another memory location (§3.14p3), so a unit never holds
both: that is what 1 and 2 ask, as a run ends there. A flexible array member is
another member too (§6.7.2.1p18), and it may begin inside the unit: at offset 1
in `struct { volatile unsigned a : 8; char d[]; }`. The core type has no member for it, so
the array of the run has to end where it begins. A bit-field of the same run
that is not volatile may lie in the unit. It is written back with the
value that was read, which is no access to it, and no event names it: it is in the
same memory location, so another thread or a handler may not rely on it either.

**Unions.** The unit is that of the bit-field member; the other members do not
count for 1 and 2, as they always share its bytes. Bytes of theirs in it
are read and written back unchanged. §6.2.6.1p7 would let them take
unspecified values; safecc keeps them.

**Alignment.** The unit is aligned because the structure is: the declared type of
a bit-field takes part in the alignment of its structure (psABI,
`CompositeDef.align`), and its offset is a multiple of `s`. For an unnamed
bit-field alone it does not, but that is not accessed. A pointer to a structure that
is not aligned is undefined where it is made (§6.3.2.3p7).

**Bytes that were never assigned.** To load a unit is to load the bits and the
padding in it that have no value yet. For the source an assignment to a
bit-field of an uninitialized structure is defined, but the core language makes it
undefined to load an `unsigned` of which a byte has no value. There are two ways out.

- *Chosen: zeros.* An automatic object gets zeros in the bytes of its bit-fields
  where it is declared, for the same reason, today. In the core type these bytes
  are one array of `unsigned char` for each run. This array takes the padding
  behind the run too, up to the end of its last unit, if the program can access a
  bit-field as a volatile object. Sizes and offsets stay, and the zeros cover the
  padding without a new rule. Conditions 1 and 2 are then "the unit lies in the array".

  The layout is one function that the elaborator and the semantics both use, so that a program
  in which it changes stays in the proved fragment.

  A program can do that if it declares a bit-field `volatile`, or if it has a
  `volatile`-qualified structure or union type with bit-fields in it, as
  `volatile struct reg *r`. That has to be asked of the whole program, all
  its translation units, and not of each structure or object: `r` may point to an
  automatic object of the type `struct reg`, in which nothing is volatile, and
  the types of the units have to be the same when they are linked. A program in
  which neither occurs has the same core program as before. One in which one occurs
  gets at most `s - 1` more zeros for each run of an automatic object with
  bit-fields that its declaration does not initialize as a whole.
- *Not chosen: a load of a unit with unknown bytes* that may be written back.
  It adds no store at all. But the value of such a load is a word of which some bytes
  are unknown, for which the core language has no value above one byte
  (`Value.byte`); the event of the access would have no number; and every proof
  about values, registers and events would have the new case.

What is left as it is today: an object that a `goto` or `switch` enters past its
declaration has no zeros, and neither has a structure placed in an array of characters
that nothing was stored in. There the interpreter reports a load of an indeterminate
value for a program that is defined.

**Devices.** The core language has no arithmetic on a pointer to a device (its address
comes from an integer, §6.5.6p8). The first unit of a run is found without any, so
the bit-fields of a 32-bit register that is a structure of its own, or that comes after a
member which is no bit-field or after a `: 0`, are defined in the interpreter and with
the run-time checks. A second unit in one run, as in
`struct { volatile unsigned a : 32, b : 4; }`, is not: there the plain
executable does the right access, but no theorem covers it, and a checked one
stops. A `: 0` between two registers avoids that.

**Tests.** The table of `scripts/volatile-accesses.py`, written by hand from this
rule: a unit that is full, shared, cut short by a member on either side, by a flexible array
member (which the right operand changes, too) or by `: 0`, crossing a boundary of 4 bytes, of 8 and 64 bits, and in a union. A device
of the `virt` machine of QEMU that takes 32-bit accesses only
(`tests/Device/plic.c`). A structure
that is not initialized, with padding in the unit, and one whose neighbours change in the
right operand. A mutant of the elaborator and one of the semantics, each with a unit one
size too small.
