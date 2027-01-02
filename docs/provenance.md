# Provenance log (clean room)

safecc is developed independently of CompCert and its ports (see
`CONTRIBUTING.md` §2). For each component, this log records the sources it
was designed from. Add an entry in the same pull request that adds or
substantially changes a component.

Entry format:

```
## <component> (<path>)
- Sources: <papers / standard clauses / specifications>
- Notes: <design decisions that deliberately differ from prior work, if any>
- Added: <date>, <PR or commit>
```

---

## Implementation-defined data models (`safecc/C/ImplDefined.lean`, `safecc/Target.lean`)
- **Sources:**
  - ISO/IEC 9899:2018 (C17): §5.2.4.2.1, §6.2.5, §6.2.6, §6.3.1.1 and
    Annex J.3, read via draft N2310.
  - ISO/IEC 9899:2024 (C23) for the two's complement requirement, via
    draft N3220.
  - RISC-V ELF psABI specification: integer data models LP64 and ILP32, and
    plain `char` unsigned.
- **Added:** 2026-12-10 (initial scaffolding).

## Trust linter (`Lint/Trust.lean`)
- **Sources:**
  - Lean 4 core API documentation and source (`Lean.collectAxioms`,
    `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`).
- **Added:** 2026-12-10 (initial scaffolding).

## Statement lock and mutation check (`Lint/Statements.lean`, `scripts/check-statements.sh`, `scripts/check-mutants.sh`)
- **Sources:**
  - NIST FIPS 180-4, Secure Hash Standard: SHA-256 (§4.1.2, §4.2.2,
    §5.1.1, §5.3.3, §6.2).
  - R. E. Tarjan, "Depth-first search and linear graph algorithms",
    SIAM J. Comput. 1(2), 1972: strongly connected components, for the
    axioms of declarations that refer to each other.
  - R. A. DeMillo, R. J. Lipton, F. G. Sayward, "Hints on test data
    selection: help for the practicing programmer", IEEE Computer 11(4),
    1978: mutation analysis, applied here to proofs and to tests.
  - Lean 4 core API (`Lean.Meta.ppExpr`, `Lean.Expr.getUsedConstants`).
- **Added:** 2026-12-21.

## C types, layout, UB catalogue and integer semantics (`safecc/C/Types.lean`, `safecc/C/UB.lean`, `safecc/C/Integers.lean`)
- **Sources:**
  - C17 §6.2.5 (types), §6.2.6.2 (integer representation),
    §6.3.1.1–§6.3.1.3 and §6.3.1.8 (conversions), §6.5p5, §6.5.3.3,
    §6.5.5–§6.5.9 (operators), §6.5.3.4 (`sizeof`), §6.7.2.1 (struct and
    union layout), Annex J.2 (UB) and J.3.5 (implementation-defined integer
    behaviour).
  - RISC-V ELF psABI (scalar alignment, struct layout).
  - Lean core `Int`/`BitVec` lemmas.
- **Validation:** the compile-time differential test against Clang for
  riscv64/riscv32 (`scripts/difftest-static.sh`).
- **Added:** 2026-12-10.

## Memory model (`safecc/C/Memory.lean`)
- **Sources:**
  - ISO/IEC TS 6010:2025 provenance model (PNVI-ae-udi), via the public
    WG14 working drafts (N3005 and successors).
  - Memarian et al., "Exploring C Semantics and Pointer Provenance"
    (POPL 2019).
  - C17 §6.2.4 (lifetimes), §6.2.6 (representations), §6.3.2.3
    (pointer conversions), §6.5.6, §6.5.8, §6.5.9 (pointer operators).
- **Notes:** concrete addresses with a one-byte gap between allocations
  (removes the "udi" ambiguity); allocation IDs never reused; contents as
  lists of abstract bytes, for simple proofs. Reading uninitialised bytes is
  conservatively UB (design note 03, decision 5).
- **Added:** 2026-12-10.

## Core language, interpreter and C printer (`safecc/C/Syntax.lean`, `safecc/C/Interp.lean`, `safecc/C/Print.lean`)
- **Sources:**
  - C17 §6.3.2.1 (lvalues, decay), §6.5 (expressions), §6.8
    (statements), §6.9.1 (function definitions), §5.1.2.2.3 (`main`).
  - J. C. Reynolds, "Definitional Interpreters for Higher-Order Programming
    Languages" (1972), for the definitional-interpreter style.
- **Notes:** a fully elaborated core with explicit conversions, a
  definitional interpreter with fuel, mutual structural recursion, and a
  fixed left-to-right evaluation order.
- **Validation:** `scripts/difftest-run.sh` against gcc and clang, with
  sanitizer cross-checks; kernel-checked runs in
  `safecc_tests/KernelRun.lean`.
- **Added:** 2026-12-10.

## Jumps: `switch`, `goto` and labels (`safecc/C/Interp.lean`)
- **Sources:**
  - C17 §6.8.1 (labeled statements), §6.8.4.2 (`switch`), §6.8.6.1
    (`goto`), §6.2.4p6 (lifetime of objects in blocks entered or left by a
    jump, indeterminate value when a declaration is reached again).
- **Notes:** designed for this project: statements run in a *seek mode*
  that descends to a label without evaluating anything, and a pending
  `goto` is resumed by the smallest enclosing statement containing its
  label (a sequence, an `if`, or the labeled statement). No external
  design was followed.
- **Validation:** Duff's device, fall-through, `goto` out of nested loops
  and into blocks and `switch` bodies, compared with gcc and clang
  (`scripts/difftest-run.sh`); kernel-checked runs.
- **Added:** 2026-12-10.

## Abstract machine and its equivalence proof (`safecc/C/Machine.lean`, `safecc/C/MachineEquiv.lean`)
- **Sources:**
  - M. Felleisen and D. P. Friedman, "Control Operators, the SECD-Machine,
    and the λ-Calculus" (1986), for the CEK machine: term, environment and
    continuation.
  - J. C. Reynolds, "Definitional Interpreters for Higher-Order Programming
    Languages" (1972), for defunctionalised continuations (the frames).
  - M. S. Ager, D. Biernacki, O. Danvy and J. Midtgaard, "A Functional
    Correspondence between Evaluators and Abstract Machines" (PPDP 2003),
    for the correspondence between an interpreter and a machine.
- **Notes:** the machine shares the interpreter's primitive actions. The
  simulation judgement with a clause for running out of fuel, used to get
  both directions of the equivalence from one induction, was designed for
  this project.
- **Validation:** the equivalence theorem; agreement on the whole
  differential-test corpus (`scripts/difftest-run.sh`); a kernel-checked
  machine run.
- **Added:** 2026-12-10.

## Observable behaviour: volatile accesses and platforms (`safecc/C/Interp.lean`, `safecc/C/Machine.lean`)
- **Sources:**
  - C17 §5.1.2.3p6 (observable behaviour), §6.7.3p7 (volatile), §6.3.2.3p5
    (integer-to-pointer conversion, implementation-defined).
- **Notes:** designed for this project: events in the memory state; device
  regions and an input oracle over the event history in a `Platform`;
  device registers reachable only by volatile accesses through pointers
  without provenance.
  The accesses a device accepts (`Platform.accepts`, added 2026-12-12)
  follow the RISC-V Privileged ISA's physical memory attributes: a region
  supports some access widths and faults on the others.
- **Validation:** kernel-checked traces of a polled UART program on both
  semantics (`safecc_tests/Volatile.lean`); a volatile program in the
  gcc/clang corpus; the trace clause of the equivalence theorem.
- **Pointers into a region** (`Mem.move`, `dist`, `order`, added 2026-12-27): C17 §6.5.6p8, p9 and §6.5.8p5, which
  define arithmetic and order for objects only, §3.4.3p2 (what an implementation may do with undefined behaviour), and TS 6010 (draft
  N3005), which leaves them undefined as well. That a region is like an array, and the proof, are this project's own.
- **Added:** 2026-12-10.

## Devices in the layout of an executable (`safecc/Compiler/Compile.lean`, `scripts/bare-shim.py`, `tests/Device`)
- **Sources:**
  - C17 §5.1.2.3p6 (observable behaviour), §6.3.2.3p5 (integers
    converted to pointers), §6.7.3p7 (volatile).
  - The RISC-V Instruction Set Manual: volume I for the encodings of the
    instructions of the shim (RV32I), volume II for the trap vector
    (`mtvec`), the cause of a trap (`mcause`, 11 for an environment call
    from machine mode) and "Physical Memory Attributes".
  - The System V ABI for the entry point in the ELF header.
- **Notes:** the layout with devices and its check are this project's
  own; the theorem is the one of the passes, which had devices before.
  The test runs the executables on QEMU's `virt` machine. What is used
  of that machine is what QEMU's documentation and its device tree say
  of it: memory from 0x80000000, a 16550 UART at 0x10000000 whose line
  status register (offset 5) has the bit 0x20 set when it takes a byte,
  and a test device at 0x100000 that ends the emulation with a status
  (0x5555, or the status times 0x10000 plus 0x3333). QEMU's sources
  were not read; the values were confirmed by running the tests. The
  shim (`scripts/bare-shim.py`) was written for this project.
- **Added:** 2026-12-13.

## Behaviours and forward simulation (`safecc/Compiler/Behaviour.lean`, `safecc/Compiler/Source.lean`)
- **Sources:**
  - X. Leroy, "Formal Verification of a Realistic Compiler" (CACM 2009):
    the idea that a forward simulation into a deterministic target
    determines the target's behaviour.
  - C17 §5.1.2.3p6 for what counts as observable.
- **Notes:** the definitions (transition systems with faults, run with
  absorption at final states, behaviours as termination, divergence and
  trace prefixes) and all proofs were written for this project.
- **Added:** 2026-12-10.

## Pass 1: the flat language, Flatten and its proof (`safecc/Compiler/Flat.lean`, `safecc/Compiler/Flatten.lean`, `safecc/Compiler/FlattenProof.lean`, `safecc/C/Events.lean`)
- **Sources:**
  - Three-address code and numbering the temporaries of an expression
    tree by depth, as a stack: textbook compiler construction (A. V. Aho,
    M. S. Lam, R. Sethi, J. D. Ullman, *Compilers: Principles, Techniques,
    and Tools*, 2nd ed., chapters 6 and 8; R. Sethi and J. D. Ullman,
    "The Generation of Optimal Code for Arithmetic Expressions", JACM 1970).
  - The forward-simulation method of the previous entry.
- **Notes:** the flat language, its machine, the translation, the
  continuation-matching invariant, the measure, and all proofs were
  written for this project. No verified compiler's intermediate languages
  or proofs were consulted.
- **Added:** 2026-12-10.

## Pass 2: the graph language, its translation, specification and proof (`safecc/Compiler/Cfg.lean`, `safecc/Compiler/CfgGen.lean`, `safecc/Compiler/CfgSpec.lean`, `safecc/Compiler/CfgProof.lean`, `safecc/Compiler/Kit.lean`, `safecc/Compiler/Pipeline.lean`)
- **Sources:**
  - Translating structured statements to a control-flow graph by passing
    the successor node down (syntax-directed translation with inherited
    "next" attributes and backpatching): A. V. Aho, M. S. Lam, R. Sethi,
    J. D. Ullman, *Compilers: Principles, Techniques, and Tools*, 2nd ed.,
    sections 6.6 and 6.7.
  - C17 §6.8.6.1 (`goto`), §6.8.4.2 (`switch`), §6.2.4 (lifetimes of block
    objects) for what jumps into and out of blocks must do.
- **Notes:** the graph language, scope instructions, seek points, the
  translation, its relational specification and the proof that the
  translator meets it (placeholders that the specification never mentions,
  so facts survive back-patching), the simulation invariant (continuation
  frames matched to translation contexts, outcomes to exit nodes, block
  frames to scopes) and its proof were designed for this project against
  its own C semantics, using the forward-simulation method of the earlier
  entry. No verified compiler's intermediate languages or proofs were
  consulted.
- **Added:** 2026-12-10.

## Pass 3: Registerise (design and translator)

Designed for this project from the C standard (§6.2.4p6, §6.3.2.1p2,
§6.5.16.1, §6.5.16.2) and TS 6010 (provenance and exposure, which make an
object whose address never escapes unreachable by any other access). The
idea of keeping in registers the variables whose address is never taken is
textbook (Aho, Lam, Sethi and Ullman, "Compilers: Principles, Techniques,
and Tools", 2nd ed., §8.8); the access patterns, the phantom allocations
and the simulation plan are our own.


The simulation proof (`RegSim` to `RegStart`) follows that plan: target
memory is the source memory with the registerised objects erased, each
registerised variable in scope is matched to its temporary, and the
simulation uses the forward-simulation method of the pass 1 entry. It was
written for this project against its own flat language; no verified
compiler's proofs were consulted.
- **Added:** 2026-12-11.

## Allocation oracle (`safecc/C/Memory.lean`, `safecc/C/Interp.lean`)

Addresses as a choice of the implementation follow the C standard
(§6.2.4p2, §6.3.2.3p5–6) and the concrete memory models of Kang et al., "A
Formal C Memory Model Supporting Integer-Pointer Casts" (PLDI 2015), and
Besson, Blazy and Wilke, "A Concrete Memory Model for CompCert" (ITP 2015),
which both let the semantics range over the possible placements; the one
byte gap between live objects keeps TS 6010's provenance recovery
unambiguous. The oracle's interface (slots in, base address out), the
`fits` check and the separation invariant were designed for this project;
the papers were used for the idea only, not for definitions or proofs.
- **Added:** 2026-12-11.

## Pass 4: the selection language and instruction selection (`safecc/Compiler/Sel.lean`, `safecc/Compiler/Select.lean`)

The operations and their results (wrap-around modulo `2^XLEN`, division by
zero and signed division overflow) follow the RISC-V Unprivileged ISA
specification, chapters on the RV32I/RV64I base integer instruction sets
and the "M" extension. The word representation of C integers follows the C
standard (§6.2.6.2, §6.3.1.3). The intermediate language, the ghost
integer/pointer tags, the wrapping scheme and the chain expansion of graph
nodes were designed for this project; no other compiler's instruction
selector or intermediate language was consulted.
- **Added:** 2026-12-11.

The simulation proof (`SelSim`, `SelArith`, `SelInstrLemmas`, `SelInstrCases`, `SelInstr`, `SelCorrect`,
`SelStart`) uses the forward-simulation method of the pass 1 entry: a
matching relation between C values and register words, memory equal and
bounded below `2^XLEN`, and one chain of operations per graph step. The
word arithmetic follows the RISC-V specification and the two's complement
representation of §6.2.6.2. The pointer subtraction limit follows the
documented behaviour of GCC and Clang (no objects larger than
`PTRDIFF_MAX`). The proof was written for this project; no verified
compiler's proofs were consulted.
- **Added:** 2026-12-11.

## Pass 4b: simplification (`safecc/Compiler/Simplify.lean`, `safecc/Compiler/SimplifyProof.lean`)

Copy and constant propagation and the removal of assignments that are not
used are textbook data-flow analyses; the method is Kildall's, "A unified
approach to global program optimization" (POPL 1973). Checking the result of an analysis in place
of proving the analysis is the idea of the entry of pass 5. The facts, what
stays of them where paths join, the checks, the
relation and the proof were designed for this project from the semantics of
the selection language; no other compiler's optimiser or proof was
consulted.
- **Added:** 2026-12-29.

## Pass 4c: results written where they go (`safecc/Compiler/Coalesce.lean`, `safecc/Compiler/CoalesceProof.lean`)

That a copy goes if both sides can share a place is the coalescing of
Chaitin, "Register allocation and spilling via graph colouring" (SIGPLAN
1982), which pass 5 does for whole temporaries. The rule of this pass, its
check, the relation and the proof were designed for this project from the
semantics of the selection language; no other compiler's code or proof was
consulted.
- **Added:** 2026-12-29.

## Pass 5: the location language, register allocation and its validator (`safecc/Compiler/Loc.lean`, `safecc/Compiler/Allocate.lean`)

The register classes (caller-saved `ra`, `t0`–`t6`, `a0`–`a7`;
callee-saved `s0`–`s11`) follow the RISC-V ELF psABI, integer calling
convention. Allocation by colouring an interference graph follows Chaitin,
"Register Allocation and Spilling via Graph Coloring" (SIGPLAN 1982), and
the liveness analysis is the standard backward data-flow analysis,
solved with a worklist as in Kildall, "A unified approach to global
program optimization" (POPL 1973).
Checking the allocator's result with a verified validator instead of
proving the allocator follows the idea of Rideau and Leroy, "Validating
Register Allocation and Spilling" (CC 2010), as described in the paper's
abstract and introduction; the validator here (a liveness post-fixpoint,
interference at writes, call clobbers, one location per temporary) and
the location language were designed for this project, and no other
compiler's allocator or validator was consulted.
- **Added:** 2026-12-11.

The simulation proof of pass 5 (`AllocLive`, `AllocProof`) uses the
forward-simulation method of the pass 1 entry with a matching relation on
live temporaries only, the standard argument for liveness-based register
allocation (agreement on the live-in set, preserved by the liveness
inequalities and by the interference condition at writes). It was written
for this project; no verified compiler's proofs were consulted.
- **Added:** 2026-12-11.

## Pass 6: the calling-convention language and its translation (`safecc/Compiler/Abi.lean`, `safecc/Compiler/CallConv.lean`)

The register roles (arguments and result in `a0`–`a7`, callee-saved
`s0`–`s11`, caller-saved `ra`, `t0`–`t6`, `a0`–`a7`) follow the RISC-V ELF
psABI, integer register and calling conventions. The language, the
staging of arguments through fresh slots, and the save and restore of the
callee-saved registers a function mentions were designed for this project;
no other compiler's calling-convention pass was consulted. The semantics
change it rests on (returning a missing value is UB) follows C17 §6.9.1p12.
The plan for pass 9 to keep objects apart from return addresses follows
Kuznetsov et al., "Code-Pointer Integrity" (OSDI 2014), from its
description of the safe stack.
- **Added:** 2026-12-11.

The simulation proof of pass 6 (`CallConvLayout`, `CallConvSim`,
`CallConvProof`) uses the forward-simulation method of the pass 1 entry.
Its register relation (a location with no value in the source matches
anything) is the usual "less defined than" ordering on values of
denotational semantics; the invariant on callee-saved registers and save
slots states the psABI's convention for the registers a function
mentions. Both were designed for this project against its own languages;
no verified compiler's proofs were consulted.
- **Added:** 2026-12-11.

## Pass 7: the raw-memory language (`safecc/Compiler/Raw.lean`)

Flat byte-addressed memory and little-endian loads and stores follow the
RISC-V Unprivileged ISA specification (load and store instructions). Keeping
the slots of the allocations so that the target asks the same allocation
oracle, and so places objects at the same addresses without a memory
injection, was designed for this project from the oracle of
`docs/planning/03-semantics.md`, decision 4, and the concrete memory models
of Kang et al. (PLDI 2015) and Besson, Blazy and Wilke (ITP 2015) cited
there, used for the idea only. No other compiler's memory-model passes were
consulted.
- **Added:** 2026-12-11.

The simulation proof of pass 7 (`EraseRel`, `EraseAct`, `EraseStart`,
`EraseProof`, `RawGrows`) uses the forward-simulation method of the pass 1
entry, lock-step. Relating a pointer to its address and a memory with
provenance to flat bytes on its live allocations follows the idea of the
concrete memory models of Kang et al. (PLDI 2015) and Besson, Blazy and
Wilke (ITP 2015), used for the idea only; the relations, the invariant
(separation of live allocations, the addresses of functions) and the
lemmas were designed for this project against its own languages. No
verified compiler's proofs were consulted.
- **Added:** 2026-12-11.

Confining loads and stores to live objects (`Raw.Mem.canAccess`, and the
stack-pointer machine's range of automatic objects) follows C17 §6.2.4p2
and §6.5.3.2p4. Relying on that confinement to keep compiler data out of a
program's reach follows the idea of SafeStack (Kuznetsov et al.,
"Code-Pointer Integrity", OSDI 2014), already cited for pass 9; the check
and its proofs were designed for this project.
- **Added:** 2026-12-11.

## Pass 8: objects on a stack (`safecc/C/Memory.lean` `Placement.stack`, `safecc/Compiler/Stk.lean`, `safecc/Compiler/Stack.lean`)

The stack pointer in `sp` (`x2`) and the 16-byte alignment of objects
follow the RISC-V ELF psABI (integer register convention and its stack
alignment) and C17 §6.2.8p2 and §7.19p2 (`max_align_t`). Giving the
compiled code's layout as an allocation oracle follows the plan of
`docs/planning/04-compiler.md`, "Addresses", from the papers cited there.
Computing a layout per node and checking it, rather than trusting the
search that found it, follows the translation-validation approach of the
pass 5 entry. The layout, the language and the translation were designed
for this project; no other compiler's stack-layout pass was consulted.
The simulation proof (`safecc/Compiler/StackMem.lean` to
`StackProof.lean`) uses the forward-simulation method of the pass 1
entry; a call is matched by several target steps. The invariant on blocks
of objects below the stack pointer, the relation of activations and the
lemmas were designed for this project against its own languages. No
verified compiler's proofs were consulted.
- **Added:** 2026-12-11.

Taking struct values out of registers (`safecc/Compiler/Agg.lean`) follows
C17 §6.5.16.1p2 (struct assignment copies the value), §6.5.2.2p4 and p9
(arguments are assigned to parameters; the function has the call's type)
and §6.8.6.4p3 (a returned value), with the RISC-V ELF psABI register
convention for which registers a call keeps (`gp` as a pointer to a global
area follows the psABI's use of `x3`). The kinds of locations are a
dataflow analysis in the style of Kildall ("A unified approach to global
program optimization", POPL 1973), computed without proof and then
checked per node, as in the translation-validation approach of the pass 5
entry. The buffers, the kinds and the translation were designed for this
project; no other compiler's handling of struct values was consulted.
That a returned location of an integer or pointer return type may be of
any kind (2026-12-13) is from §6.8.6.4p3 (a struct value is not a value of
such a type, so the stack-pointer language stops at it, as the C
semantics' `retCheck` does) and §6.2.4p6 (an object without an
initialiser holds whatever its register held).
- **Added:** 2026-12-11.

## Frames of calls in the semantics (`safecc/C/Interp.lean`, `safecc/Compiler/Raw.lean`, `safecc/Compiler/RawFrame.lean`)

A call takes the bytes the platform gives its function's frame and fails
with `outOfMemory` when the frames in progress exceed the platform's room
(C17 §5.2.4.1 resource limits; §6.5.2.2p11 permits recursion). Charging
calls in the source semantics with costs the compiler supplies, so that the
compiler's theorem also covers stack overflow, follows the idea of
Carbonneaux, Hoffmann, Ramananandro and Shao, "End-to-end verification of
stack-space bounds for C programs" (PLDI 2014). The counter in the memory,
where the charge happens (finding the called function, giving the frame
back on return) and the platform fields were designed for this project.
- **Added:** 2026-12-11.

## Pass 9: frames (`safecc/Compiler/Frame.lean` to `FrameStart.lean`)

Putting the slots of every activation and its return address on a second
stack, apart from the objects' stack, follows the safe stack of Kuznetsov
et al., "Code-Pointer Integrity" (OSDI 2014). The use of `tp` (`x4`) as
the frames' pointer and `t5`/`t6` (`x30`/`x31`) as scratch registers, and
the 16-byte rounding of a frame, follow the RISC-V ELF psABI (integer
register convention and stack alignment). Frame sizes are the costs the
platform charges calls, as in the entry on frames of calls in the
semantics. The layout, the expansions and the check were designed for this
project; no other compiler's frame-layout pass was consulted. The
simulation proof uses the forward-simulation method of the pass 1 entry;
a source node is matched by up to four target steps. The relation of
registers, slots and frame bytes, and the lemmas, were designed for this
project against its own languages. No verified compiler's proofs were
consulted.
- **Added:** 2026-12-11.

## RISC-V machine model (`safecc/Rv/Instr.lean`, `safecc/Rv/Exec.lean`)

The instructions and their meaning follow the RISC-V Unprivileged ISA
specification: the chapters on the RV32I and RV64I base integer
instruction sets (integer computational instructions, control transfer,
loads and stores, the little-endian memory model, `x0`) and on the `M`
extension (the table of results of division by zero and signed overflow).
The Sail model of RISC-V (BSD-2-Clause) is the reference for their meaning;
no code of it was copied. The decoded representation, the validity check of
immediates, the separate read-only code map, the device model and the exit
status were designed for this project. Device accesses as the observable
trace follow C17 §5.1.2.3p6 and decision 9 of `03-semantics.md`.
- **Added:** 2026-12-11.

## Pass 9b: addresses in loads and stores (`safecc/Compiler/Fold.lean`, `safecc/Compiler/FoldProof.lean`)

The methods are those of the entry of pass 4b: a forward data-flow analysis
for the sums and a backward one for the registers needed, both checked and not
proved. Which registers a call keeps is from the RISC-V ELF psABI, "Integer
Register Convention"; the 12-bit offsets are from the RISC-V Unprivileged
ISA. The check of all functions for `t0` to `t3`, the relation and the proof were
designed for this project from the semantics of the stack-pointer language; no
other compiler's code or proof was consulted.
- **Added:** 2026-12-29.

## Pass 10: emit (`safecc/Compiler/Emit.lean`, `EmitRel.lean` to `EmitThm.lean`)

The instruction sequences follow the RISC-V Unprivileged ISA
specification and the RISC-V ELF psABI (register names, `ra` as the link
register, `auipc`/`jalr` pairs for distant targets, `lui`/`addi` for
constants with the sign of the low 12 bits). The trampolines at function
addresses, the region of return addresses above the frames, the check of
each function and the layout were designed for this project. The
simulation proof uses the forward simulation of the entry on behaviours
(Leroy, CACM 2009, already cited), with the source's trace projected to
its device events (C17 §5.1.2.3p6); a call node stutters, with a measure
that decreases. The relation, the
lemmas and the proofs were designed for this project against its own
languages and its own machine model. No verified compiler's proofs were
consulted.
- **Added:** 2026-12-11.

The layout of a function's nodes (depth first from the entry, a node
falling through to the successor laid next) and the jumps of a function
over 1 MiB
(`auipc t4` with `jalr x0, t4`) follow the ranges the RISC-V Unprivileged
ISA specification gives `jal` (±1 MiB), the conditional branches (±4 KiB)
and `auipc` with `jalr` (±2 GiB) in "Unconditional Jumps", "Conditional
Branches" and "Integer Register-Immediate Instructions". Ordering blocks
so that jumps become fall-throughs is textbook code layout (a depth-first
ordering of the flow graph, as in Aho, Lam, Sethi, Ullman, *Compilers:
Principles, Techniques, and Tools*, 2nd ed., §9.6). The order is checked where it
is used instead of proved; that check and the proof were designed for
this project.
- **Added:** 2026-12-13.

## Instruction encoding (`safecc/Rv/Encode.lean`)

The base instruction formats (R, I, S, B, U, J), the placement of the
scattered immediate bits, the opcodes, `funct3` and `funct7` values, and
the 6-bit shift amounts of RV64 follow the RISC-V Unprivileged ISA
specification (chapters "RV32I Base Integer Instruction Set", "RV64I Base
Integer Instruction Set", "M Extension" and "RV32/64G Instruction Set
Listings"). The building of words from fields low bits first, the decoder
and the proofs were written for this project. `llvm-mc` (LLVM, Apache-2.0
WITH LLVM-exception) serves only as a test oracle: the expected words in
`safecc_tests/Encode.lean` are its output, and no code of it was used.
- **Added:** 2026-12-11.

## Fetching from memory and read-only code (`safecc/Rv/Fetch.lean`)

Fetching 32-bit instructions little-endian from memory at `pc`, and the
instruction-address-misaligned exception, follow the RISC-V Unprivileged
ISA specification (chapter "RV32I Base Integer Instruction Set"). Read-only,
executable code memory follows the access faults of the RISC-V Privileged
ISA specification ("Physical Memory Protection", "Physical Memory
Attributes"). The machine, the invariant that the code's bytes survive a
step, the equality of runs, and pass 10's argument that its stores avoid
the code (checked at link time by `Emit.funsClear` and `Emit.link`) were
written for this project.
- **Added:** 2026-12-11.

## Aligned accesses (`safecc/Rv/Strict.lean`)

That a load or store at an address that is no multiple of its width may be
performed or raise an exception, as the execution environment decides,
follows the RISC-V Unprivileged ISA specification (chapter "RV32I Base
Integer Instruction Set", "Load and Store Instructions"). That the stack
pointer is a multiple of 16 follows the RISC-V ELF psABI ("Integer Calling
Convention"); the compiler asks it of its layout and of its frames. The two
machines, the lemma that relates them, and the argument that carries the
alignment of an lvalue (§6.3.2.3p7) through the passes are this project's
own.
- **Added:** 2026-12-25.

## ELF executables (`safecc/Rv/Elf.lean`, `safecc/Compiler/EmitElf.lean`)

The file layout follows the System V Application Binary Interface, chapters
"Object Files" ("ELF Header", "Program Header") and "Program Loading": the
identification bytes, the header and program-header fields and their
order for each class, `PT_LOAD`, the zero fill from `p_filesz` to
`p_memsz`, and offsets congruent to addresses modulo the page size.
`EM_RISCV` (243) and `e_flags` follow the RISC-V ELF psABI specification.
The start-up code's system call (`exit`, number 93, status in `a0`)
follows Linux's RISC-V system-call convention, as QEMU's user-mode
emulation implements it. The writer, the reader and the proofs were
written for this project. `llvm-readelf` and `qemu-riscv64`/`qemu-riscv32`
serve only as test tools, and no code of them was used.
- **Added:** 2026-12-11.

## Start-up code (`safecc/Rv/Start.lean`, `safecc/Compiler/EmitStart.lean`, `safecc/Compiler/EmitElfProof.lean`)

The start-up code sets the registers the RISC-V ELF psABI gives a role
at a function's entry (`sp`, `gp`, `tp`, `ra`) and calls `main` (C17
§5.1.2.2.1). That the registers hold arbitrary values before it follows
the RISC-V Privileged ISA, "Reset" (the state after reset is unspecified
apart from the fields it names). The exit code that follows it passes
`main`'s result to Linux's `exit`. The lemma that a machine with more
code behaves as the smaller one from a state they share, and the proofs,
were written for this project.
- **Added:** 2026-12-12.

## The exit code and `ecall` (`safecc/Rv/Exit.lean`, `safecc/Compiler/EmitExit.lean`)

`ecall` and its encoding follow the RISC-V Unprivileged ISA, "Environment
Call and Breakpoints": the instruction makes a service request to the
execution environment, and the environment defines how parameters are
passed. The number of the system call in `a7`, the argument in `a0` and
the number 93 of `exit` follow Linux's system-call convention for RISC-V.
That returning from `main` is as calling `exit` with the returned value
is C17 §5.1.2.2.3. The machine in an environment with `exit` (a state at
the call is final), the simulation between the machine that halts and the
machine that calls `exit`, and the proofs were written for this project.
What the Sail model does at an `ecall` (`bridge/SailBridge/Ecall.lean`)
is read off the model; the names of the trap's registers and fields
follow the RISC-V Privileged ISA ("Machine Cause Register", "Machine
Trap-Vector Base-Address Register", "Machine Status Register").
- **Added:** 2026-12-12.

## Devices that change with time (`safecc/Rv/Timed.lean`, `safecc/Compiler/Input.lean`)

A volatile object may be modified in ways unknown to the implementation
(C17 §6.7.3p7), so what a device read returns is a parameter of the
semantics (`Platform.input`). The run with an input for each step, the
single input that gives the same run (`frun_oracle`) and the statement of
the compiler's theorem for every input were designed for this project.
- **Added:** 2026-12-12.

## Lexing: translation phases 1 to 3 (`safecc/Front/Regex.lean`, `safecc/Front/Lex.lean`)

Trigraphs, line splicing and the end-of-file rule follow C17 §5.1.1.2 and
§5.2.1.1. The classes of preprocessing tokens transcribe the grammar of
§6.4 (§6.4.2 identifiers, §6.4.3 universal character names, §6.4.4.4
character constants, §6.4.5 string literals, §6.4.6 punctuators, §6.4.8
pp-numbers), comments follow §6.4.9, and the longest-token rule is §6.4p4.
Membership is decided with derivatives of regular expressions
(J. A. Brzozowski, "Derivatives of Regular Expressions", JACM 11(4),
1964). The regular expressions, the matcher, the specification `Lexes`
and the proofs were written for this project. `clang -dump-tokens` serves
only as a test oracle.
- **Added:** 2026-12-11.

## Preprocessing: translation phase 4 (`safecc/Front/Preprocess.lean`, `PPExpr.lean`, `Literal.lean`, `Headers.lean`)

Directives and macro replacement follow C17 §6.10 (§6.10.1 conditional
inclusion and its constant expressions, §6.10.2 source file inclusion,
§6.10.3 macro replacement with `#` and `##`, §6.10.4 to §6.10.7, §6.10.8
predefined macros). Integer and character constants are read as §6.4.4.1
and §6.4.4.4 say. The headers transcribe §5.2.4.2.1 (`<limits.h>`),
§5.2.4.2.2 (`<float.h>`, with the IEEE 754 binary32 and binary64 values
of Annex F), §7.9, §7.15, §7.16, §7.18, §7.19, §7.20 and §7.23, with the
target's data model. Rescanning marks tokens with hide sets, after
D. F. Prosser's description of complete macro expansion (X3J11 working
paper 86-196, 1986), which implement the rule of §6.10.3.4p2. The code
was written for this project; `clang -E` serves only as a test oracle.
- **Added:** 2026-12-11.

## Tokens: translation phases 5 to 7 (`safecc/Front/Token.lean`, `Literal.lean`)

Keywords are those of C17 §6.4.1, the types of integer constants follow
the table of §6.4.4.1p5, floating constants the grammar of §6.4.4.2,
character constants §6.4.4.4, string literals and their concatenation
§6.4.5, universal character names §6.4.3, and digraphs §6.4.6p3. The
encodings are UTF-8 (RFC 3629) and UTF-16 (ISO/IEC 10646). The code was
written for this project.
- **Added:** 2026-12-12.

## Parsing (`safecc/Front/Grammar.lean`, `Ast.lean`, `Parse.lean`)

The table of productions transcribes C17 Annex A.2 (with `constant` and
`enumeration-constant` of A.1.5), read from the working draft N2176, and
§6.1p1 for optional symbols. The rules that tell a typedef name from
another identifier are §6.7.8p3, §6.2.1p4 and p7, §6.2.3, §6.7.2p2 and
§6.7.6.3p11. The parser is a recursive descent parser, with binary
operators read by precedence levels (K. Clarke, "The Top-Down Parsing of
Expressions", Queen Mary College, 1986). Its soundness is proved by
checking each result against the grammar, the method of program result
checking and certifying algorithms (M. Blum and S. Kannan, "Designing
Programs that Check Their Work", JACM 42(1), 1995; R. M. McConnell,
K. Mehlhorn, S. Näher and P. Schweitzer, "Certifying Algorithms",
Computer Science Review 5(2), 2011). The grammar table, the derivation
relation, the checker and its proof, the syntax trees and the parser
were written for this project. `clang -fsyntax-only` serves only to
check that the test inputs are C.
- **Added:** 2026-12-12.

## Elaboration (`safecc/Front/Elab/Basic.lean`, `Conv.lean`, `Init.lean`, `Expr.lean`, `Stmt.lean`)

The elaborator follows C17 clause 6, read from the working draft N2176:
scopes, name spaces, linkage and storage duration (§6.2.1 to §6.2.4),
compatible and composite types (§6.2.7), conversions (§6.3), constants
(§6.4.4), expressions with their constraints (§6.5; generic selections
§6.5.1.1, compound literals §6.5.2.5), constant expressions
(§6.6), declarations, declarators and type names (§6.7 to §6.7.8),
initialization (§6.7.9), statements (§6.8) and external definitions
(§6.9). Writing out every implicit conversion in a typed core language is
the design of this project's semantics (`docs/planning/03-semantics.md`,
decision 1, from the papers cited there). Reading an initializer as a
sequence of subobjects with values follows the wording of §6.7.9p17 to
p21. Renaming block-scoped objects apart is alpha-conversion. The
environment, the elaboration of expressions, the reading of initializers
and the checks were written for this project. gcc and clang serve only
as test oracles, on the programs of `tests/Run`.
- **Added:** 2026-12-12.

## Alignment, flexible array members, volatile objects that are not integers (`safecc/Front/Elab/Conv.lean`, `Expr.lean`, `Stmt.lean`)

Written for this project from C17 §6.7.5 and §6.2.8 (alignment
specifiers; a wrapping structure with a least alignment for an object, a
padding member for a member), §6.7.2.1p3 and p18 (flexible array
members, with the layout of the System V ABI: the member at the offset
after the others, aligned as its elements), §6.7.3p7 (volatile accesses
of pointers, floating types and structures, which the standard leaves to
the implementation; pointers keep their provenance as in TS 6010, and since 2026-12-26 are
accessed once, by a form of the core language of their own type),
§6.7.1 and §6.2.4p4 (`_Thread_local` with one thread), §6.7.6.2p1 and
§6.7.6.3p7 (array declarators of parameters), §6.4.4.4p10 (character
constants of several characters, with the values gcc and clang document
and give), and §5.1.2.2.1 (`main` with parameters). gcc and clang serve
only as test oracles.
- **Added:** 2026-12-13.

## Functions without a prototype (`safecc/Front/Parse.lean`, `safecc/Front/Elab/Expr.lean`, `Stmt.lean`)

Declarators with an empty parameter list or an identifier list, and
definitions with a declaration list, were written for this project from
C17 §6.7.6.3p3 and p14, §6.9.1p5 to p7 and p10 (a definition with an
identifier list declares its parameters in the declaration list, and
their values arrive promoted), §6.5.2.2p6 (the default argument
promotions at a call without a prototype, and when the call is
undefined) and §6.7.6.3p15 with §6.2.7p3 (the compatibility of function
types with and without a prototype, and their composite type). gcc and
clang serve only as test oracles.
- **Added:** 2026-12-13.

## Translation units and linkage (`safecc/Front/Elab/Link.lean`, `Stmt.lean`)

Programs of several translation units were written for this project from
C17 §5.1.1.1 and §5.1.1.2 (phase 8: references to objects and functions
of other units are resolved), §6.2.2 (linkage; which declaration `extern`
follows, and the undefined case of both linkages in a unit), §6.2.7p1 and
p2 (when structure and union types of two units are compatible, and that
the declarations of an object or function have compatible types), §6.7.4
(inline definitions, the constraints on them, and that a call may use the
external definition), §6.9p3 and p5 and §6.9.2 (one external definition;
tentative definitions). Types of two units that refer to each other are
compared by refining a partition of the types until it is stable, the
textbook way to find the states of an automaton that behave alike (E. F.
Moore, "Gedanken-experiments on Sequential Machines", Automata Studies,
Princeton University Press, 1956); the simple quadratic form is used.
Giving an identifier with internal linkage a name that tells its unit is
renaming apart. No linker and no other compiler's handling of linkage was
read. gcc and clang serve only as test oracles, on the programs of
`tests/Link`.
- **Added:** 2026-12-13.

## Arguments in a block (`safecc/Front/Elab/Conv.lean`, `Expr.lean`, `Stmt.lean`; `<stdarg.h>` in `Headers.lean`)

Passing the arguments after the seventh, and those of a variable argument
list, in an array of the caller whose address is one more argument, and
`va_list` as a pointer into that array, were written for this project from
C17 §6.5.2.2, §6.7.6.3 and §7.16 (what `va_start`, `va_arg`, `va_copy` and
`va_end` have to do; the default argument promotions). It is not the
convention of the RISC-V ELF psABI, and no other compiler's `<stdarg.h>`
was read for it. gcc and clang were used as test oracles on the programs
of `tests/Run`.

The meaning of these functions in the surface semantics (`Expr.trailing`,
`argPromote`, `slotRun`, `qrunTrail`, `vaStartRun`, `lellipsis`) was written
from the same clauses; the design is in `docs/planning/12-variadic.md`.
- **Added:** 2026-12-12; the semantics 2026-12-23.

## 64-bit integers on RV32 (`safecc/Front/Wide.lean`)

Lowering the core program to one without 64-bit integers (a structure of
two words, calls of functions, compound assignment and `switch` written
out) was written for this project from C17 §6.3.1.3, §6.5.5–§6.5.12 and
§6.5.16.2. The functions use the classical algorithms for numbers of
several words: addition and subtraction with a carry or borrow,
multiplication from partial products, and binary long division with a
restoring step.
- **Reference:** D. E. Knuth, *The Art of Computer Programming*, vol. 2,
  *Seminumerical Algorithms*, 3rd ed., Addison-Wesley, 1997, §4.3.1
  (the classical algorithms).
- **Layout:** the alignment of `long long` on ILP32 is that of the RISC-V
  ELF psABI. No run-time library of another compiler was read; gcc and
  clang were used as test oracles.
- **Added:** 2026-12-12.
- **Proof** (`safecc/Front/Wide/*.lean`, `safecc/EndToEndWide.lean`): written
  for this project from the C standard and the definitions of the core
  semantics; the design is in `docs/planning/11-wide.md`. The relation of
  pointers follows the provenance of TS 6010: the lowered program may have
  one where the program has lost it, not the other way round. The conditions on the
  functions are weakest preconditions (E. W. Dijkstra, "Guarded Commands,
  Nondeterminacy and Formal Derivation of Programs", CACM 18(8), 1975).
  Added 2026-12-23.

## Floating point (`safecc/C/Ieee.lean`, `safecc/Front/Elab/Fp.lean`, `Conv.lean`)

The formats and operations are those C17 Annex F binds to `float` and
`double` (§F.2, §F.3, §F.9: IEC 60559 binary32 and binary64, rounding to
nearest with ties to even), with §5.2.4.2.2 for the characteristics,
§6.3.1.4 and §6.3.1.5 for the conversions, §6.3.1.8 for the usual
arithmetic conversions and §6.4.4.2 for constants. The model computes
each result exactly on integers and rounds once; the run-time functions
do the same on fixed-width integers with guard bits and a sticky bit.
Decimal constants are rounded correctly from the exact rational value.
- **References:** D. Goldberg, "What Every Computer Scientist Should
  Know About Floating-Point Arithmetic", ACM Computing Surveys 23(1),
  1991 (formats, guard digits and the sticky bit, rounding);
  W. D. Clinger, "How to Read Floating Point Numbers Accurately",
  PLDI 1990 (correct rounding of decimal constants by exact integer
  arithmetic).
- **RISC-V:** the encoding of the NaN an operation produces is the
  canonical NaN of the RISC-V unprivileged specification (F and D
  extensions); the sizes and alignments are those of the RISC-V ELF
  psABI.
- No soft-float library and no other compiler's floating-point code was
  read. gcc, clang and glibc (`strtod`) on x86-64 were used as test
  oracles only.
- **`long double`** (2026-12-13): IEC 60559 binary128 with the size and
  alignment of the RISC-V ELF psABI, by the same model (it is generic
  in the format) and by functions written for this project on
  significands of two words, with the classical algorithms for numbers
  of several words (Knuth, *The Art of Computer Programming*, vol. 2,
  §4.3.1, as for `safecc/Front/Wide.lean`). gcc's `__float128` and
  libquadmath's `strtoflt128` were used as test oracles only, through
  the compiler; their sources were not read.
- **Added:** 2026-12-12.

## Bit-fields (`safecc/Front/Elab/Conv.lean`, `Expr.lean`, `Init.lean`; `CompositeDef.align`)

The layout of bit-fields is the rule of the System V ABI (the generic
ABI's chapter on bit-fields in structures: allocation from the least
significant bit on little-endian machines, a bit-field inside a storage
unit of its declared type, zero-width bit-fields, the alignment of the
structure), which the RISC-V ELF psABI takes over for its C types. The
rule was checked on random structures against clang for `riscv64` and
`riscv32` and against gcc and clang natively, as test oracles
(`scripts/gen-layout-tests.py`, `tests/Layout`). Keeping the bit-fields in
bytes of the core type, with loads, shifts, masks and stores, and the
zeros for automatic objects were written for this project. The types and
promotions follow C17 §6.7.2.1 and §6.3.1.1p2. What an access to a
volatile bit-field is was chosen for this project under §6.7.3p7, with §3.14p3 for what a
store may touch: from 2026-12-13 the bytes that hold it, since 2026-12-26 the unit of
its declared type (`bitUnit`, `runLen`, `safecc/Front/Units.lean`). The psABI
(`riscv-cc.adoc`, commit 96c634b21f81 of 2026-12-22) does not mention `volatile`; clang and
gcc 14 were run on arm64, and take the whole container of an `unsigned` there.
- **Added:** 2026-12-12.

## The compiler as one function (`safecc/Compiler/Compile.lean`)

`compile` chains the passes and lays the executable out as the pass 10
entries above describe; `compile_correct` instantiates
`toRv_elf_exit_correct`. `compileChecked` is the same behind the front
with run-time checks. Written for this project.
- **Added:** 2026-12-12.

## Run-time checks (`safecc/Compiler/Checked.lean`, `Harden.lean`, `HardenProof.lean`, `CheckedProof.lean`, `SelCheck.lean`, `Back.lean`)

Which operations are checked is read off the C standard: C17 §6.5p5
(overflow), §6.5.5p5 and §6.5.5p6 (division and remainder), §6.5.7p3 and
§6.5.7p4 (shifts), §6.5.3.3p3 (unary minus), §6.5.16.2p3 (compound
assignment); ending the program with a status follows §5.1.2.2.3. The
checked semantics as the plain one with some faults made transitions
(`LTS.withTraps`), the lifting of a forward simulation to it
(`FwdSim.withTraps`), the tests on machine words (`Select.arithOk`: the
comparison of a sum with its operand, of a product with its quotient, of
an exact result with its sign-extended low part) and their proofs, the
insertion pass and the split of the pipeline into a front and a back end
were written for this project, from the semantics of
`safecc/C/Integers.lean` and the RISC-V specification of the operations
used. No paper was used for them. The exit status 134 is a choice of this
project (it is what a shell reports for a process ended by `SIGABRT`).
The functions that check arithmetic on 64-bit integers on RV32
(`Wide.checks` in `safecc/Front/Wide.lean`) were written for this
project from the same clauses: the sign rule for a sum and a difference,
the product of the magnitudes from products of words, and the bits a
left shift would lose; they were compared with gcc's overflow built-ins
as a test, and no code was taken from gcc or its libraries.
- **Added:** 2026-12-13.

## The safe profile, stages 1 to 19 (`safecc/Safe/`, `Front.Elab.guardIndex`, `Front.Elab.guardCount`)
- **Sources:**
  - C17 §5.1.2 (start-up), §5.1.2.2.1 and §5.1.2.2.3 (`main`), §5.2.4.1
    (limits), §6.2.1p4 (scopes), §6.2.4p3 (static storage duration),
    §6.2.4p6 and §6.7.9p10 (objects with indeterminate values, and the
    zero of objects of static storage duration),
    §6.2.5p20 and p21 (array, structure and aggregate types),
    §6.3.1.3p3 (conversion to a signed type),
    §6.3.2.1p2 (lvalue conversion), §6.3.2.1p3 (arrays converted to
    pointers), §6.5p5 (exceptional conditions),
    §6.5.2.1p2 and p3 (subscripts), §6.5.2.2 (calls), §6.5.2.3
    (members), §6.5.3.2 (`&` and `*`), §6.5.6p8 (pointer addition), §6.5.7p4 (left shift),
    §6.7.2.1 (structures and their layout), §6.5.16
    (assignment), §6.7.3p6 (`const` objects), §6.8 (statements), §6.8.4.2 (`switch`), §6.8.6.4
    (`return`), §6.9.1
    (function definitions), §7.1.3p1 (reserved identifiers), §J.5
    (extensions), read via draft N2310.
  - The semantics of this project (`safecc/C/Interp.lean`,
    `safecc/C/Machine.lean`) and its checked variant
    (`safecc/Compiler/Checked.lean`).
- **Notes:** The check is a definite-assignment analysis over the
  structured statements of the core language, with a summary of the ways
  a statement is left (normally, by `break`, by `continue`). It and its
  soundness proof (a fuel induction over the interpreter with an
  invariant on the objects in scope, and a frame condition for calls)
  were designed for this project from the clauses above; no paper and
  no other compiler or verifier was consulted. Definite assignment as a
  rule of a language is known from Java and C#; their specifications
  were not read for this. Stage 2 (objects of static storage duration)
  extends the invariant to the tail of the environment and has the check
  look at that tail again at calls and returns; it too was designed
  from the clauses above. Stage 3 (`switch`) checks the body once from
  each label, following the interpreter's execution with a target
  (`execStmt`). Stage 4 (arrays with checked indices) writes the bounds
  check of a subscript as integer arithmetic that is undefined exactly
  outside the bounds, so that the run-time checks of arithmetic catch
  it; the encoding and its proof were designed for this project from
  §6.5p5 and §6.5.7p4. Bounds checking of C as such is old and widely
  described; no paper was consulted for this encoding. Stage 5 (`const`
  objects of static storage duration) gives the invariant a read-only
  form for them and has the check exclude assignments to them, from
  §6.5.16p2 and §6.7.3p6. Stage 6 (arrays of automatic storage duration)
  extends the definite-assignment analysis to the elements of an array
  that constant indices designate, from §6.2.4p6 and §6.7.9p19 and p21
  (the order and the completeness of an initialiser). Stage 7
  (structures and arrays of arrays) replaces the array of integers by
  any aggregate of integers: the check follows a path of members and
  subscripts through the layout of the types (§6.7.2.1p15, §6.5.2.3p3,
  §6.5.2.1p3), and the invariant is about the integer objects of the
  aggregate with their offsets. The layout relations and the proof that
  the integer objects of a type do not overlap were designed for this
  project from those clauses. Stage 8 (pointers to objects as
  parameters) takes the rule that a pointer without an annotation points
  to one object from this project's decisions
  (`docs/planning/02-decisions.md`, section 3), and was designed from
  §6.2.4p2 (lifetimes), §6.2.8p1 (alignment), §6.3.2.3p2 and p7
  (conversions of pointers), §6.5p7 (the type an object is accessed
  with), §6.5.2.2p4 and p10 (arguments), §6.5.2.3p4 (`->`), §6.5.3.2p3
  and p4 (`&` and `*`), §6.7.3p6 (`const` objects), §6.7.6.1 (pointer
  declarators) and §6.9.1p10 (parameters). The invariant gives every
  allocation the type it was allocated for and lets a pointer point
  only to an assigned object allocated before the function's own; no
  paper and no other compiler or verifier was consulted for it.
  Ownership and borrowing disciplines for pointers (Rust, Cyclone,
  Checked C) are known in general terms; none of their descriptions was
  read for this. Stage 9 (structures as values) was designed from
  §6.2.6.1 (representations of types; p6 for padding), §6.3.2.1p2
  (lvalue conversion), §6.5.2.2p4 (arguments), §6.5.2.3p3 (a member of
  a value), §6.5.16.1p1 and p2 (simple assignment), §6.5.17p2 (the
  comma operator), §6.8.6.4p3 (`return`) and §6.9.1p10 (parameters),
  and from the semantics of this project, in which the value of a
  structure is its bytes: the proof shows that the bytes read from a
  structure whose integer objects are assigned hold integers there, and
  that a store of them assigns the integer objects of the structure
  stored to and no other (an integer object of an object is one of a
  given subobject or does not overlap it, from §6.5.2.1p2 and
  §6.7.2.1p15). No paper and no other compiler or verifier was
  consulted. The changes to the lowering of 64-bit integers on RV32
  that bring its programs into the profile (`Front.Wide`: the left
  operand of a compound assignment evaluated twice where that changes
  nothing, §6.5.16.2p3; the object for a remainder assigned before its
  address is passed) are this project's own. Stage 10 (a bound on
  memory, `safecc/Safe/Room.lean`) was designed from §5.2.4.1
  (environmental limits), §6.2.4p6 (the lifetime of the objects of a
  block), §6.2.8p2 (alignments), §6.5.2.2p10 and p11 (calls are
  sequenced; recursion), §6.9.1p10 (parameters), and from the semantics
  of this project: its allocation oracle (`Placement.stack`) and its
  count of frames (`Platform.frame`, `Platform.frameRoom`). That the
  stack a program without recursion needs is bounded by the deepest
  chain of its call graph is common knowledge in the practice of
  embedded software, and tools compute such bounds; the definition here
  (the need of statements, the rounds over the functions) and its proof
  (an induction over the interpreter with the invariant that a completed
  computation leaves no object live that was not live before) are this
  project's own. No paper, no such tool and no other compiler or
  verifier was consulted; in particular no work on verified stack bounds
  for other verified compilers was read. Stage 11 (counted pointers)
  takes the spelling `__counted_by(n)` from clang's `-fbounds-safety`,
  as `docs/planning/02-decisions.md` decided, so that one source text
  can be checked by both; that an annotation on a pointer parameter
  names the parameter that counts its elements is all that was taken,
  and it is known from that extension's public description. Neither
  clang's sources nor its documentation were read for this stage. What
  the annotation means here (the count is fixed for the call, the
  subscript is checked against it through the arithmetic checks, the
  caller's count is checked where the elaborator sees the number of
  elements, and the three kinds of argument the check takes), the check
  and its proof (a ghost value for each count, the invariant that a
  counted pointer points to that many elements of an assigned object)
  are this project's own, from §6.3.2.1p3, §6.5.2.1p2, §6.5.2.2p7 and
  §6.5.6p8. No paper and no other compiler or verifier was consulted.
  Stage 13 (device registers) is from C17 §6.3.2.3p3, p5 and p6 (null
  pointers, integers converted to pointers, pointers converted to
  integers), §6.2.6.1p5 (a `_Bool` register), §6.2.8p1 (alignment),
  §6.5.2.3p4 (`->`), §6.7.3p7 (volatile) and §5.1.2.3p6, and from
  TS 6010 for the provenance of a pointer made from an integer (that of
  an exposed object at the address, and none if there is none). The
  invariant that no allocation is exposed, the shapes of lvalue the check
  takes and its proof are this project's own; no paper and no other
  compiler or verifier was consulted.
  Stage 14 (loops that fill arrays) is from C17 §6.8.5p4 and
  §6.8.5.3p1 (how a `for` statement runs), §6.5.2.4p2 and §6.5.16.2p3
  (the step), §6.3.1.3 (its conversion back to the counter's type),
  §6.2.4p6 and §6.3.2.1p2 (elements indeterminate until assigned).
  Following a loop iteration by iteration with the counter's value
  known, hiding the counter's allocation from the typing during an
  iteration, and the proof by induction on the budget are this
  project's own; no paper and no other compiler or verifier was
  consulted.
  Stage 15 (`goto`) is from C17 §6.8.6.1 (the jump and the constraint
  that the label is in the function), §6.8.1 (labeled statements),
  §6.2.4p6 (a block entered by a jump makes its objects anew; an object
  is indeterminate until assigned) and §6.8.4.2p7 (a jump into the scope
  of an object), and from the semantics of this project, which runs the
  statement that catches a jump again from the label. A scope for each
  label that is the meet of the scopes the ways to it bring is the
  general shape of a data-flow analysis, known in general terms; the
  forward and backward treatment of jumps (`P`, `Out.gotos`,
  `Out.catch`), the rule for labels in blocks (`Out.pop`) and the proof
  (`sound_goto`, `sound_catch`, `chk_labs`) are this project's own. No
  paper and no other compiler or verifier was consulted.
  Stage 16 (unions) is from C17 §6.7.2.1p16 (the members of a union at
  its start), §6.5.2.3p3 and footnote 95 (a member read after another
  was stored reinterprets the bytes), §6.2.6.1p5 and p7 (values that are
  not of the type; the bytes a store writes) and §6.2.6.2 (every bit
  pattern of an integer type other than `_Bool` is a value of it). The
  rule on overlapping members (`Wf.union`, `okUnion`, `KSame`) and its
  proof (`Leaf.apart`, `Sub.leaf_cases`, `decodeInt_ksame`) are this
  project's own; no paper and no other compiler or verifier was
  consulted.
  Stage 17 (null pointers) is from C17 §6.3.2.3p3 (null pointer
  constants and null pointers, which compare unequal to a pointer to any
  object), §6.5.9p3, p5 and p6 (equality of pointers), §6.5.3.2p4 (`*`
  applied to a null pointer is undefined), §6.5.5p5 (division by zero
  is undefined), §6.8.4.1p2 and §6.5.3.3p5 (a pointer as a condition and
  the operand of `!`). The check through a division (`nullGuard`), the
  invariant of a pointer that may be null (`PointeeN`) and the proof
  (`evalRv_ptrEqs`, `evalRv_nullGuard`) are this project's own; no
  paper and no other compiler or verifier was consulted.
  Stage 18 (equality of pointers) is from C17 §6.5.9p3 and p6 (the
  result of `==` and `!=` of pointers), §6.5.8p5 (relational
  comparisons only within one object) and §6.2.4p2 (a pointer to an
  object whose lifetime has ended is indeterminate). The rule
  (`ptrOpd`, `ptrHeld`) and its proof (`LiveP`, `ptrEq_live`) are this
  project's own; no paper and no other compiler or verifier was
  consulted.
  Stage 19 (pointers of a function) is from C17 §6.2.4p6 (an object of
  a block, indeterminate where its declaration is reached), §6.5.16.1p1
  and p2 (simple assignment of pointers), §6.3.2.3p2 (a conversion that
  adds a qualifier), §6.7.9p11 (an initialiser is an assignment) and
  §6.8.3 (an expression statement). The rule (`ptrSet`, `ptrSrc`) and
  the split of what a computation leaves alone into expressions
  (`Frame`) and statements (`FrameS`) are this project's own; no paper
  and no other compiler or verifier was consulted.
  Stage 20 (out-parameters) is from C17 §6.3.2.1p2 (reading an object
  that has not been assigned), §6.5.2.2p4 (arguments assigned to the
  parameters), §6.5.3.2p3 (the address of an object) and §6.9.1p10. That
  a parameter may be a way to give back an object is a familiar idea
  (the `out` mode of Ada's parameters, the definite assignment of `out`
  arguments in C#), recalled in general only; the rule (`Var.out`,
  `outsOk`, `Scope.outsDone`, `Fills`, `outsOf`) and its proof
  (`Typing.op`, `OutP`, `OutPost`, `FillDone`) are this project's own,
  and no paper and no other compiler or verifier was consulted.
  Stage 21 (out-parameters passed on) is from the same clauses; the rule
  (`argLoad`, `Scope.outPtr`, the search of `outsOf` from every
  candidate down to a fixed point) and its proof (`FillAt`, `FillDone`,
  `Vars.fillOut`) are this project's own; no paper and no other compiler
  or verifier was consulted.
  Stage 22 (counted pointers moved by a constant) is from C17 §6.5.6p8
  (a pointer plus an integer, within the array or one past it) and
  §6.5.2.2p4; the annotation is that of clang's `-fbounds-safety`
  documentation, as for stage 12. The rule (`guardConst`, `Bound.sub`,
  `Bound.moved`) and its proof (`ParSt`, `ptrAddVal_upto`, the counted
  pointer one past its last element) are this project's own; no paper
  and no other compiler or verifier was consulted.
  Stage 23 (pointers to objects of static storage duration) is from C17
  §6.2.4p3 (the lifetime of such an object is the whole execution),
  §6.2.1p4 (a name of a block hides one of the file), §6.4.5p6 (a string
  literal is such an array), §6.3.2.1p3, §6.5.3.2p3 and §6.5.16.1p1. The
  rule (`chkAddr`, `addrOk`, `Scope.isStatic`) and its proof
  (`Good.glob`, `sound_addr`) are this project's own; no paper and no
  other compiler or verifier was consulted.
  Stage 24 (pointers compared with such addresses) is from C17 §6.5.9p6
  and §6.2.4p2 (a pointer to an object whose lifetime has ended is
  indeterminate). The rule (`chkCmpAddr`) and its proof
  (`sound_ptrCmp_held_addr`, `sound_ptrCmp_addr_held`) are this project's
  own; no paper and no other compiler or verifier was consulted.
  Stage 25 (pointers returned) is from C17 §6.8.6.4p3 (the value is
  converted as if by assignment), §6.2.4p2 and p3, and §6.5.16.1p1. The
  rule (`Ty.ptr`, `chkRetPtr`, `chkPtrCall`) and its proof (`StaticP`,
  `staticP_of`, `StaticP.pointee`, `sound_ptrCall`, `sound_retPtr`) are
  this project's own; no paper and no other compiler or verifier was
  consulted.
  Stage 26 (no unsequenced side effects, `safecc/Safe/Seq.lean`) is from
  C17 §6.5p2 and p3, §5.1.2.3p2 and p3, §6.5.2.2p10, §6.5.2.4p2,
  §6.5.13p4, §6.5.14p4, §6.5.15p4, §6.5.16p3, §6.5.17p2 and §6.7.2.1p16.
  The rule (`Eff`, `Loc`, `seqProg`) is this project's own; no paper and
  no other compiler, checker or verifier was consulted.
  Stage 27 (returned pointers passed and compared) is from C17 §6.5.2.2p7
  (arguments converted as if by assignment), §6.5.16.1p1, §6.5.9p6 and
  §6.2.4p2 and p3. The rule (`ptrRet`, `retCmp`) and its proof
  (`sound_ptrRet`, `sound_cmpOpd`) are this project's own; no paper and
  no other compiler or verifier was consulted.
  Stage 28 (function pointer parameters) is from C17 §6.3.2.1p4
  (function designators), §6.5.2.2p1, p2, p7 and p9, §6.7.6.3p8 and
  §6.9.1p10. The rule (`Var.fn`, `chkFnArg`) and its proof (`Typing.fn`,
  `FunOK`, `FnArgs`, `sound_fnArg`, `evalRv_fnVar`) are this project's
  own; no paper and no other compiler or verifier was consulted.
  Stage 29 (pointers to objects of the function) is from C17 §6.2.4p2
  and p6 (lifetimes, indeterminate pointers), §6.5.3.2p3 and p4 (`&` and
  `*`), §6.5.16.1p1, §6.3.2.3p2 and §6.5p2. The rule (`Var.tgt`,
  `Scope.pos`, `Scope.point`, `Scope.target`, `ownAt`) and its proof
  (`AtOK`, `Vars.point`, `Vars.target`, `evalLv_alias`) are this
  project's own; no paper and no other compiler or verifier was
  consulted.
  Stage 30 (pointers of static storage duration) is from C17 §6.2.4p3
  (static storage duration), §6.6p9 (address constants), §6.7.9p10 and
  p11 (initialisation), §6.3.2.3p2 and p3, §6.4.5p6, §6.5.2.1p2 and
  §6.5.2.3p3 (subobjects). The rule (`globVar`, `globPtrOk`,
  `subAt`) and its proof (`subAt_sub`, `startup_good`) are this project's
  own; no paper and no other compiler or verifier was consulted.
  Stage 38 (stored pointers) is from C17 §6.2.4p2 and p3 (lifetimes), §6.2.5p20 and
  §6.7.2.1p3 (pointers as elements and members), §6.2.6.1 (their bytes), §6.5.3.2p4,
  §6.5.16.1p1, §6.5.16p3, §6.7.3p6 and §6.7.9p10 and p11. The invariant (`PtrInv`,
  `StaticP`), the cells (`cellTy`, `CellP.cell`), the lvalues that start from a stored
  pointer (`chkFar`, `sound_far`, `Pointee.store`) and the search for the static parameters
  (`statsOf`) are this project's own; no paper and no other compiler or verifier was
  consulted.
  Stages 33 and 34 (the elaborator's object for an address, and arrays passed
  from an element on) are from C17 §6.5.16p3, §6.5.16.2p3 and §6.5.2.4p2 (one
  evaluation of the left operand), §6.5p2 and §6.5p3 (sequencing), §6.5.3.2p3,
  §6.3.2.1p3 and §6.5.6p8 (one past the last element) and §6.6p6. The rules
  (`Var.adr`, `Adr`, `quietOf`, `unplace`, `tailPlace`) and their proofs
  (`adrTy`, `AdrSlot`, `Typing.hold`, `AdrOf`, `sound_adr`, `quietOK_of`,
  `sound_tail`) are this project's own; no paper and no other compiler or
  verifier was consulted.
  Stage 35 (pointers that move) is from C17 §6.5.6p8 and p9 (an integer added to
  a pointer, one past the last element, the difference), §6.5.8p5 (`<` of
  pointers), §6.5.2.4p2, §6.5.3.1p2 and §6.5.16.2p3 (`p++`, `++p`, `p += n`),
  §6.2.4p2 and §6.5.5p5. The facts of a pointer (`Fact`), the rules (`mvStill`,
  `mvMove`, `mvSet`, `mvArg`, `Scope.loopHead`), the pass that puts the checks in
  (`safecc/Front/Moves.lean`) and the proof (`MvsOK`, `FactOK`,
  `safecc/Safe/Move.lean`, `Still.lean`, `Entry.lean`, `sureOk_sure`) are this
  project's own; no paper and no other compiler or verifier was consulted.
  Stage 37 (the gaps of stage 35) is from C17 §6.5.6p8 and p9, §6.5.8p5, §6.3.2.1p2,
  §6.5.3.2p3 and §6.5.2.5p4 and p5. The rules (`Scope.slide`, `Scope.back`, `mvKnow`,
  `follow`, `chkAfter`, `smallTy`) and their proofs are this project's own; no paper and
  no other compiler or verifier was consulted. The design of stage 38 (pointers in
  objects) neither. Stage 39 (constant numbers of elements) is from C17 §6.7.6.3p7 (`static` in
  the brackets), §6.5.2.2p4 and p9 and §6.5.6p8; the search (`safecc/Front/Sizes.lean`) and the
  rules (`szOf`, `Scope.sized`) are this project's own, and nothing else was consulted.
- **Added:** 2026-12-13.

## The Sail bridge (`bridge/`, `scripts/sail-model.sh`, `scripts/sail-generate.sh`)

The bridge is proved against the Lean output of the Sail RISC-V model
(`riscv/sail-riscv`, BSD-2-Clause), generated by the Sail compiler
(`rems-project/sail`) with its Lean support library
(`rems-project/lean-sail`), at the commits pinned in `bridge/sail.env`.
The generated models are stored as `bridge/model/Lean_RV64D.tar.gz` and
`bridge/model/Lean_RV32D.tar.gz` (added 2026-12-24), as Sail writes them, under the BSD-2-Clause licences of sail-riscv and Sail,
whose texts are stored beside it. The interpreter of the
model's effects (`SailBridge.Interp`), the register lemmas, the pilot
proofs and the generator script were written for this project from the
generated code's interfaces and the RISC-V Unprivileged ISA.
The CLINT (`SailBridge.Clint`, `SailBridge.Dev`) is stated from the
model's `clint_load` and `clint_store` and its platform constants (the
base address, the size and the offsets of `msip`, `mtimecmp` and
`mtime`). The clock (`SailBridge.Clock`) follows the model's `loop` and
`clint_tick_clock`; the oracle for a run whose steps have inputs of
their own (`safecc/Rv/Timed.lean`) was designed for this project.
- **Added:** 2026-12-12.

## The elaborator proved: integer expressions (`safecc/Front/Sem/Int.lean`, `safecc/Front/Sem/ElabInt.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): the types of constants
  (§6.4.4.1p5, §6.4.4.4p10) and of enumeration constants (§6.4.4.3p2,
  §6.7.2.2p2); the integer promotions and the usual arithmetic
  conversions (§6.3.1.1p2, §6.3.1.8p1); conversions between integer
  types (§6.3.1.3); the operators of §6.5.3.3 and §6.5.5 to §6.5.15 and
  §6.5.17, with the operands each evaluates; undefined behaviour of
  §6.5p5, §6.5.5p5 and §6.5.7p3, p4. No paper.
- **Notes:** The semantics of the fragment (`ty`, `val`) is written from
  these clauses, independently of the elaborator: an operand is converted
  by `DataModel.convert` to the type the operator says, and the
  undefined behaviour is the one the core semantics names. The theorem
  is stated with the core interpreter's `evalRv` and holds for every
  amount of fuel above a bound.
- **Added:** 2026-12-16.

## The elaborator proved: assignments (`safecc/Front/Sem/Assign.lean`, `safecc/Front/Sem/ElabAssign.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): simple and compound assignment
  (§6.5.16p3, §6.5.16.1p2, §6.5.16.2p3), the postfix and prefix increment
  and decrement operators (§6.5.2.4p2, §6.5.3.1p2), modifiable lvalues
  (§6.3.2.1p1), the representation of integer types (§6.2.6.2). No paper.
- **Notes:** The fragment has one side effect, which the value
  computations of its operands precede (§6.5.16p3), so nothing in it is
  unsequenced (§6.5p2). The object's bytes are written and read as the
  core semantics writes and reads them (`Mem.storeBytes`,
  `Mem.loadBytes`).
- **Added:** 2026-12-16.

## The elaborator proved: statements (`safecc/Front/Sem/Stmt.lean`, `safecc/Front/Sem/ElabStmt.lean`, `safecc/C/InterpMono.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): statements and blocks (§6.8p3),
  compound statements (§6.8.2), expression and null statements (§6.8.3),
  the `if` statement (§6.8.4.1), iteration statements (§6.8.5p2,
  §6.8.5.1p1, §6.8.5.2p1, §6.8.5.3p1–p2), `continue` and `break` (§6.8.6.2, §6.8.6.3),
  the sequence point at the end of a full expression (§6.8p4).
  S. Owens, M. O. Myreen, R. Kumar, Y. K. Tan, "Functional Big-Step
  Semantics", ESOP 2016: relating a semantics to an interpreter with a
  clock (fuel), where running out of every clock is divergence.
- **Notes:** The surface semantics is an inductive big-step relation;
  divergence is the absence of a result. The proof shows, for each
  statement form, that the core statement agrees with the relation in
  both directions (a derivation gives a fuel; a result short of fuel
  gives a derivation), using that the core interpreter's results are
  stable under more fuel. The expressions are those of `run`; where a
  full expression has unsequenced accesses (§6.5p2) the statement's
  result is undefined, and the theorem is a refinement: it claims the
  core's result only for the other results. The lemmas and their
  proofs were written for this project.
- **Added:** 2026-12-16.

## The elaborator proved: side effects in operands (`safecc/Front/Sem/Effect.lean`, `safecc/Front/Sem/ElabEff.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): sequencing and unsequenced side
  effects (§5.1.2.3p3, §6.5p2, §6.5p3), the sequence points of `&&`,
  `||`, `?:` and `,` (§6.5.13p4, §6.5.14p4, §6.5.15p4, §6.5.17p2), the
  sequencing of the update of an assignment (§6.5.16p3, §6.5.16.2p3).
  M. Norrish, "C formalised in HOL", PhD thesis, University of Cambridge,
  1998 (Technical Report UCAM-CL-TR-453), and R. Krebbers, "An
  operational and axiomatic semantics for non-determinism and sequence
  points in C", POPL 2014: recording, during evaluation, the objects
  modified since the last sequence point, to find the accesses §6.5p2
  makes undefined.
- **Notes:** The footprint (`Foot`) of an evaluation is its reads, its
  modifications, and its modifications still pending; its design, the
  combinators and the proofs were written for this project.
- **Added:** 2026-12-16.

## The elaborator proved: the order of evaluation (`safecc/Front/Sem/Order.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): the unspecified order of
  evaluation of operands (§6.5p3), unsequenced accesses (§6.5p2), the
  sequencing of the update of a compound assignment (§6.5.16p3).
  M. Norrish, "Deterministic Expressions in C", ESOP 1999: expressions
  without conflicting accesses between sequence points evaluate to the
  same result in every order. R. Krebbers, POPL 2014 (above): the
  non-deterministic order as a choice at each operator.
- **Notes:** The oracle, the frame lemmas (an evaluation leaves the
  objects it does not modify, and commutes with a store to an object
  it does not touch), the memory lemmas they rest on, and the proofs
  were written for this project.
- **Added:** 2026-12-16.

## The elaborator proved: side effects through pointers (`safecc/Front/Sem/PEff.lean`, `safecc/Front/Sem/ElabPEff.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): unsequenced accesses to a
  scalar object (§6.5p2, §6.5p3), the sequencing of the update of an
  assignment and of the read of a compound assignment (§6.5.16p3,
  §6.5.16.2p3), objects as regions of bytes (§3.15, §6.2.6.1p2), and
  the members of a union overlapping (§6.7.2.1p16). R. Krebbers,
  POPL 2014 (above): footprints of accesses to find the conflicts of
  §6.5p2, here at the level of the bytes of objects.
- **Notes:** The byte-range footprint (`BFoot`), the combinators
  (`qmap`, `qbin`, `qseq`, `qstore`), the refinement relations `QR` and
  `QL`, and the proofs were written for this project.
- **Added:** 2026-12-16.
- **Extended:** 2026-12-17, with calls of functions with prototypes
  (`safecc/Front/Sem/ElabCall.lean`), from §6.5.2.2p1, p2, p4, p5, p7
  and p10 (the call, its arguments converted as by assignment, the
  sequence point before the call, the body indeterminately sequenced
  with the caller), §6.5.16.1p1 and p2 and §6.7.6.3p1 and p5; the
  meaning of each function is a parameter of the semantics
  (`PEnv.call`), and the relations ask for enough fuel for each run.
  The combinators `qargsCons` and `qcall` and the proofs were written
  for this project.
- **Extended:** 2026-12-17, with function definitions
  (`safecc/Front/Sem/Fun.lean`, `safecc/Front/Sem/ElabFun.lean`,
  `safecc/Front/Sem/ElabFunDef.lean`), from §5.2.4.1 (the room for the
  frames of calls, a resource limit), §6.2.1p4 (the scope of the
  function identifier and of the parameters), §6.2.4p2 and p6 (the
  lifetimes of parameters), §6.5.2.2p4, p5 and p11 (arguments, value,
  recursion), §6.7.6.3p10 and p14 (`void` and empty parameter lists),
  §6.8.6.4p3 and §6.9.1p2, p5, p9 and p10. Defining the meaning of
  recursive calls by the depth of calls is the step-indexing of
  A. W. Appel and D. McAllester, "An indexed model of recursive types
  for foundational proof-carrying code", TOPLAS 23(5), 2001, used here
  on the depth of calls; the definitions (`LCall`, `Justified`) and the
  proofs were written for this project.
- **Extended:** 2026-12-17, with programs of function definitions
  (`safecc/Front/Sem/ElabUnit.lean`, `safecc/Front/Sem/ElabStart.lean`,
  `safecc/Front/Sem/ElabProg.lean`), from §5.1.1.2 (translation phase
  8), §5.1.2.2.1 and §5.1.2.2.3 (program start-up and termination),
  §6.2.4p2 and §6.9p5. The definitions and proofs were written for this
  project.
- **Extended:** 2026-12-18, with `int main(int argc, char **argv)`
  (`argvObj`, `LProg.Returns` in `safecc/Front/Sem/Fun.lean`,
  `start_call` in `safecc/Front/Sem/ElabRun.lean`), from §5.1.2.2.1p1
  and p2 (the parameters of `main`; `argc` nonnegative, `argv[argc]` a
  null pointer), §6.7.6.3p7 (`char *argv[]` is
  `char **argv`), §6.4.2.1p1 and §7.1.3p1 (the implementation's own
  names are no identifiers) and §6.7.9p10. No other source was used.

## The elaborator proved: statements over pointers (`safecc/Front/Sem/PStmt.lean`, `safecc/Front/Sem/ElabPStmt.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): the controlling expression of
  a selection or iteration statement of scalar type, compared with 0
  (§6.8.4.1p1, p2, §6.8.5p2, p4), a null pointer and the comparison of
  pointers with it (§6.3.2.3p3, §6.5.9p6), expression statements
  (§6.8.3p2), and the sequence point after a full expression (§6.8p4).
- **Notes:** `Exec` of `safecc/Front/Sem/Stmt.lean` was made generic in
  the evaluation of its expressions. The forward refinement `AgreeP`
  and the proofs were written for this project, after the proofs of
  `safecc/Front/Sem/ElabStmt.lean`.
- **Added:** 2026-12-16.

## The elaborator proved: `switch`, labels, `goto` and `return` (`safecc/Front/Sem/LStmt.lean`, `safecc/Front/Sem/ElabLStmt.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): labeled statements (§6.8.1),
  the `switch` statement, its promotion of the controlling expression,
  the conversion of the `case` constants and the jump to a label
  (§6.8.4.2p1 to p5), `break` (§6.8.6.3p2), `goto` (§6.8.6.1),
  `return` and the conversion of its value (§6.8.6.4, §6.5.16.1p2,
  §6.3.1.3), iteration statements entered
  by a jump (§6.8.5p4), and integer and character constants (§6.4.4.1,
  §6.4.4.4, §6.6p6).
- **Notes:** The semantics that starts a statement at a label inside it
  (`LExec`), the agreement `AgreeL` and the proofs were written for this
  project, after the label search of the core interpreter
  (`safecc/C/Interp.lean`).
- **Added:** 2026-12-16.
- **Extended:** 2026-12-17, with `goto` and `return`; and with blocks
  that declare objects (`safecc/Front/Sem/ElabDecl.lean`), from
  §6.2.1p4 and p7 (scopes), §6.2.4p2 and p6 (lifetimes of automatic
  objects, indeterminate values), §6.7.2p2 (type specifiers), §6.7.3
  (`const`), §6.7.6.1p1 (pointer declarators), §6.7.6.2p1 and p3
  (array declarators), §6.7.9p11
  (initializers of scalars) and §6.8.5.3p1 (`for` with a
  declaration); and with initializer lists of arrays, from §6.7.9p2,
  p10, p17, p19, p21 and p23, and §6.3.2.3p3 (null pointer constants);
  and with objects of structure and union type, from §6.2.3p1 (the name
  space of tags), §6.7.2.1, §6.7.2.3p4 and p7 (tags in scope) and
  §6.7.9p13 (an expression of structure or union type initializes such
  an object); and with initializer lists of structures, from §6.7.9p17,
  p10 and p21, §6.7.2.1p15 (members in order, without overlap) and
  §6.2.3p1 and §6.7p3 (distinct member names). The proof of the
  allocation of a block's objects was written for this project, after
  `allocObjects` of the core interpreter (`safecc/C/Interp.lean`).
  2026-12-18, with nested initializer lists, elided braces, unions and
  designators, at block and file scope
  (`safecc/Front/Sem/ElabInit.lean`), from §6.7.9p6 and p7
  (designators), p17 and p18 (the current object), p19 (a later
  initializer overrides an earlier one), p20 (elided braces), p21 and
  p10 (implicit zeros), §6.7.2.1p16 (the members of a union at offset
  0) and §6.5.2.1p2, §6.5.2.3p3 and §6.5.6p8 (the steps to a
  subobject). The surface reading of a list (`lobj`, `llist`,
  `litems`) and the proof that it agrees with the elaborator's
  (`initObject`, `flat_claims`) were written for this project.

## The initializations of the objects succeed (`safecc/Front/Sem/LInit.lean`, `linitC` in `safecc/Front/Sem/Fun.lean`, `addrUB` in `safecc/Front/Elab/Init.lean`)
- **Sources:** ISO/IEC 9899:2017 (N2176): constant expressions and
  address constants (§6.6p7, p9, p11), the initializers of objects with
  static storage duration (§6.7.9p4, p10), program startup (§5.1.2p1),
  pointer arithmetic (§6.5.6p8), conversions between pointer types
  (§6.3.2.3p7), alignment (§6.2.8p1), structure and union members
  (§6.5.2.3p3, §6.7.2.1p15).
- **Notes:** The check that an address constant is evaluated without an
  undefined behaviour, its evaluation without a memory (`lcrun`), and
  the progress proof against the surface semantics (`lcrun_ok`,
  `linitObjs_prog`, `linitObjs_init`) were written for this project.
- **Added:** 2026-12-21.

## The functions for floating-point arithmetic proved (`safecc/Front/Fp/`)
- **Sources:**
  - ISO/IEC 9899:2017 (N2176): §6.3.1.3 to §6.3.1.5 (conversions),
    §6.5.5 to §6.5.9 (the operators), §6.5.7 (shifts), §6.8.5.3 (`for`),
    §6.9.1p10 (parameters), §6.2.4 (lifetimes) and Annex F (IEC 60559
    arithmetic).
  - D. Goldberg, "What Every Computer Scientist Should Know About
    Floating-Point Arithmetic", ACM Computing Surveys 23(1), 1991: that
    guard digits and a sticky digit are enough to round to nearest.
  - J.-M. Muller et al., "Handbook of Floating-Point Arithmetic": the
    same argument for the sum, the product and the quotient.
- **Notes:** The proofs were written for this project, on natural numbers
  and integers, against the model `safecc.C.Ieee`: no library of
  floating-point proofs was read or used. The statement that rounding
  needs only two digits more than the precision and a sticky one
  (`round_jam`), the quotient with a sticky digit (`jamQ`), the
  arithmetic of numbers of two words for `long double`
  (`safecc/Front/Fp/Ops128.lean`), and the
  verification conditions for core functions (`wp`), with their proof
  against the interpreter, are its own, and so are the checks of the conversions to
  integer types by the limits of the type (`lim_iff`, `fp_checked`,
  `fp_checked128`; C17 §6.3.1.4p1). The two references were cited
  from general knowledge of their argument; they were not fetched for
  this work. The short ways for normal numbers (`safecc/Front/Fp/Fast.lean`, 2027-01-02) follow
  from `round_jam` and the encoding of §F.2; no other library's code was looked at.
- **Added:** 2026-12-22.

## The program with checks compared with the program without (`safecc/Front/Guard/`)
- **Sources:**
  - ISO/IEC 9899:2017 (N2176): §6.3.1.3 (conversions between integer
    types), §6.5p5, §6.5.5p5 and §6.5.7p4 (where the checks are
    undefined), §6.5.6p8 (pointers into an array), §6.3.2.3p3 (null
    pointers), §6.8.4.1p2 (conditions), §6.3.1.4p1 (conversions from
    floating types).
  - A. Pnueli, M. Siegel and E. Singerman, "Translation Validation",
    TACAS 1998: the idea of checking each result of a translator instead
    of proving the translator.
- **Notes:** The comparison (`relProgram`), its modes, the simulation in
  the interpreter (`simAll`) and their proofs were written for this
  project. The paper was cited from general knowledge of its idea; it was
  not fetched. No other compiler or verifier was consulted.
- **Added:** 2026-12-24.

## The specification of the preprocessor (`docs/planning/14-preprocessor.md`, `safecc/Front/PP/`)
- **Sources:**
  - ISO/IEC 9899:2018 (C17), read via draft N2310, and ISO/IEC 9899:2011,
    draft N1570: §5.1.1.2, §6.4, §6.6 and §6.10, clause by clause. The two
    versions of §6.10 were compared: C17 adds that the groups after the one
    taken are skipped (§6.10.1p6), that executing a non-directive is undefined
    (§6.10p9), and a footnote on `#line __LINE__`.
  - D. F. Prosser, "Complete macro expansion algorithm", X3J11/86-196, 1986,
    and the annotated version of 2008, both published by D. Spinellis
    (<https://www.spinellis.gr/blog/20060626/>).
  - N. Chataing, S. Dolan, G. Scherer and J. Yallop, "Unboxed Data
    Constructors: Or, How cpp Decides a Halting Problem", POPL 2024
    (arXiv 2311.07369), section 7: how Prosser's algorithm and the standard's
    text are related, and what is known of its termination.
  - A. Wolters, "Formalizing the C preprocessor", bachelor's thesis, Radboud
    University, 2022: looked at for the state of the art; nothing was taken from
    it.
- **Notes:** The marks that show where a replacement ends, in the
  specification and in `safecc/Front/Preprocess.lean`, are this project's own
  reading of §6.10.3.4p2. They replace the hide sets of Prosser's algorithm,
  which the function used before. gcc and clang were run on test texts; the
  code and the internal documentation of no preprocessor were read.
- **Added:** 2026-12-25.

## Which derivation is the right one (`docs/planning/15-tokens-and-names.md`)
- **Sources:**
  - ISO/IEC 9899:2018 (C17), read via draft N2310: §6.2.1, §6.2.3, §6.5.1,
    §6.7.2, §6.7.6.3, §6.7.8, §6.8 and §6.9.1.
  - J.-H. Jourdan and F. Pottier, "A Simple, Possibly Correct LR Parser for
    C11", ACM TOPLAS 39(4), 2017: section 2, on the ambiguities of the grammar
    and on how to read §6.7.6.3p11 and §6.8.4.1p3. Its examples suggested which
    cases to try; the programs were written anew.
- **Notes:** Section 3 of the paper describes the authors' own LR parser, which it
  says is used in CompCert. Parts of that section were read (the choice of the grammar,
  its conflicts, the lists of specifiers) and nothing of it is used: safecc's parser is
  by recursive descent and is older than this note. The parser itself, which the
  paper links to, was not fetched. gcc and clang were run on test programs.
- **Added:** 2026-12-25.

## Objects set to zero (`safecc/Front/Zero.lean`, `safecc/Front/Guard/ZeroRel.lean`, `ZeroSim.lean`)
- **Sources:**
  - ISO/IEC 9899:2018 (C17), read via draft N2310: §3.19.2, §3.19.3, §6.2.4p6,
    §6.2.6.1p5 and p6, §6.3.2.1p2, §6.7.1p6 with its footnote, §6.7.9p10 and Annex J.2.
  - The manual of GCC, "Options That Control Optimization": what
    `-ftrivial-auto-var-init=zero` does, for the user.
- **Notes:** The pass and its proof were written for this project. gcc and clang
  serve only as test oracles, with that option.
- **Added:** 2026-12-25.

## Programs that run forever (`safecc/Front/Sem/Turns.lean`, `Loop.lean`, `safecc/EndToEndLoop.lean`)
- **Sources:**
  - ISO/IEC 9899:2018 (C17), read via draft N2310: §5.1.2.2.1, §5.1.2.3p6, §6.8.5,
    §6.8.5.3, §6.8.6.2p2 and §6.8.6.3p2.
- **Notes:** The relation for the turns of a loop (`Turns`), the memories a program
  gets to (`LProg.Reaches`) and the proofs were written for this project. That what a
  program without an end does is given by what it has done at each of its points is in
  §5.1.2.3p6, and is how the back end states it already (`LTS.Observes`).
- **Added:** 2026-12-26.
