# The compiler: from the core language to an executable

Status: done, all passes are proved (begun 2026-12-10). This note fixes the shape of the correctness
theorem, the proof method shared by all passes, and the pass pipeline.
Clean-room rule: the pipeline below is designed from the requirements of
this project and from published papers (see `docs/provenance.md`), not from
any existing verified compiler's sources.

## The correctness theorem

The source semantics is the abstract machine `safecc.C.Machine`, run on a
`Platform`. Its observable behaviour (03-semantics, decision 9) is one of:

- **terminates** with an exit status and a finite trace of volatile
  accesses;
- **diverges**, with the (finite or infinite) trace given by the trace
  prefixes it produces;
- **fails**: undefined behaviour, or a resource limit.

The theorem for the whole compiler, and for every pass, has this form:

> If the source program does not fail on the platform, then the compiled
> program does not fail either, terminates exactly when the source does,
> with the same exit status and trace, and otherwise produces exactly the
> same trace prefixes.

Programs with undefined behaviour get no guarantee, as the standard allows.
The *safe profile* is what lets users establish the hypothesis: accepted
programs are proved not to fail, except by running out of memory. Its
first stages are done (`07-safe-profile.md`).

## Proof method: forward simulation plus determinism

Every language in the pipeline gets a small-step semantics as a
*deterministic* transition system with faults (`safecc.Compiler.Behaviour`):
a step function, final states with an exit status, and the trace so far.

A pass is proved correct by a **forward simulation**: a relation `R`
between source and target states such that every source step is matched by
one or more target steps, or by none if a measure on the source state
decreases (stuttering), with traces agreeing on related states, and final
states and statuses too unless the source state is stuck (neither final
nor able to step): a run that does not fail never reaches such a state, so
a pass may relate it to a final one (pass 9 does, where a source register
with no value is any word in the target).

Because the target is deterministic, a forward simulation from a source
that does not fail is enough to fix the target's behaviour completely
(`FwdSim.preserves`): the forward direction is the natural one to prove,
and determinism gives the backward one for free. This is the standard
argument for compilers between deterministic languages (Leroy, "Formal
verification of a realistic compiler", CACM 2009, section on simulation
diagrams).

Simulations compose, so the end-to-end theorem is the composition of the
per-pass theorems.

## Addresses

The source semantics takes allocation addresses from the platform (an
allocation oracle, see `03-semantics.md`, decision 4). Passes that keep the
memory layout (the first ones below) use the same oracle on both sides and
need nothing more.
Passes that change it (locals into registers, stack frames, the final
switch to RISC-V's flat memory) cannot reproduce those addresses, and a
program can observe addresses through pointer-to-integer casts.

Decision: allocation addresses become a choice of the platform (an
*allocation oracle*, like device input), constrained by alignment, gaps and
limits. A program is safe only if it is safe for every oracle; each pass
that changes the layout proves that the target's layout corresponds to
*some* oracle. This matches C: the standard leaves addresses to the
implementation (§6.2.4, §6.3.2.3p6). Relevant papers: Kang et al., "A
Formal C Memory Model Supporting Integer-Pointer Casts" (PLDI 2015);
Besson, Blazy and Wilke, "A Concrete Memory Model for CompCert" (ITP 2015).

When: pass 8 (Stack), the first pass that moves objects. Pass 3
(Registerise) does not need the oracle: it keeps every allocation,
including those of the variables it moves into temporaries (a *phantom*
allocation that is never read or written), so every object keeps its
address and allocation ID. Pass 6 (CallConv) keeps the abstract memory
too.

## Pipeline

| # | Pass | Memory layout |
|---|---|---|
| 1 | **Flatten**: core C to three-address code over temporaries; evaluation order and side effects become explicit statements. | unchanged |
| 2 | **CFG**: structured control and jumps to a control-flow graph of instructions. | unchanged |
| 3 | **Registerise**: scalar locals whose address is never taken become temporaries. Runs on the flat language, between passes 1 and 2. | contents only |
| 4 | **Select**: RISC-V operations and addressing modes. | unchanged |
| 4b | **Simplify**: copies, constants, offsets and results that are not used, on the language of pass 4. | unchanged |
| 4c | **Coalesce**: results written straight to the variable that a copy after them would put them in. | unchanged |
| 5 | **Allocate**: registers and spill slots, checked by a validator (Rideau and Leroy, "Validating Register Allocation and Spilling", CC 2010). | unchanged |
| 6 | **CallConv**: the psABI calling convention: one register file, arguments and results in `a0`–`a7`, callee-saved registers saved in stack slots. | unchanged |
| 7 | **Erase**: flat memory of bytes; pointers become addresses; loads and stores only checked to lie in some object. Objects stay where the allocation oracle puts them. | contents only |
| 8 | **Stack**: objects at the addresses of a stack-like allocation oracle, computed from a stack pointer and static offsets; aggregates out of registers. | changes |
| 9 | **Frames**: stack slots, saved registers and return addresses in stack frames, separate from the objects' stack. | changes |
| 9b | **Fold**: the address of a variable, `sp` plus an offset, in the loads and stores that use it. | unchanged |
| 10 | **Emit**: RISC-V instructions, against a model of the ISA from the Sail specification. | unchanged |

Passes 1, 2 and 4 are proved directly. Pass 5 is checked per compilation
by a verified validator (translation validation); a failed check stops the
compiler. Passes 4b, 4c and 9b check what their analyses find in the same
way, but go on without it where a check fails.

## Pass 1: Flatten

The flat language keeps the statements of the core language and replaces
each expression by *code*: three-address instructions over numbered
temporaries, plus conditionals for `&&`, `||` and `?:`. A statement-level
test runs code, then reads a temporary.

- **Temporaries by depth.** An expression translated at depth `d` leaves its
  value in temporary `d` and uses only temporaries `d` and up; its later
  operands go to `d + 1`, `d + 2`, …. The translation needs no fresh-name
  supply, and the simulation invariant is local: frames of an expression
  being evaluated at depth `d` constrain only temporaries below `d`.
- **Temporaries per activation.** A call instruction saves the caller's
  temporaries in its continuation frame, as a hardware call saves
  registers; the callee starts with fresh ones.
- **Shared primitives.** Instructions call the C semantics' primitive
  actions (`Act`), and function definitions, programs and the start-up
  code are generic in the type of function bodies, so the two languages
  share the memory model and the meaning of every operation.
- **Simulation.** Every step of the C machine is matched by one or more
  steps of the flat machine, except a few bookkeeping steps (entering `*e`
  or `&e`, discarding an expression statement's value, collecting an
  argument), which the flat machine does not need; a measure on C states
  decreases on those.

## Pass 2: CFG

The graph language (`safecc.Compiler.Cfg`) keeps the flat instructions and
temporaries; a function body is an array of instructions, each naming its
successors by index. Statements, labels, `goto` and `switch` are gone.
Block scopes stay as instructions: `enter` allocates a block's objects,
`jump k s` closes the `k` innermost scopes (ending their objects'
lifetimes) before continuing at `s`, and `ret` closes them all.

- **Continuation passing.** A statement is translated given the node to
  continue at and a context: the scope depth and the targets of `break`,
  `continue` and each visible label, each with its scope depth. Leaving
  blocks to reach a target is one `jump` that closes the difference.
- **Seek points.** The C semantics performs `goto l` by unwinding to the
  innermost statement that contains `l` and then re-executing it in a mode
  that skips to `l`, entering blocks on the way. The translation returns,
  for each label inside a statement, a *seek point*: the node that does
  exactly that. A statement that catches labels reserves a node for each,
  passes them inward as `goto` targets, and fills them with a jump to its
  seek point once that is known.
- **`switch`.** A jump table over the body's seek points for `case` labels,
  in the order the C semantics searches, else the `default` seek point,
  else past the body.
- **Scopes, one per step.** Leaving `k` blocks is a chain of `k` nodes
  that each close one scope, so the graph machine ends one block's
  objects per step, as the flat machine does. `return` closes its scopes
  the same way before its `ret` node.
- **Specification.** `TrS g tc s nxt n ks` states what the graph `g` holds
  for a statement translated at entry `n`. The translator reserves nodes
  and fills them in later; until then a reserved node holds the
  placeholder `unreachable`, which the specification never mentions. So
  every fact proved part-way through the translation stays true in the
  final graph, and the proof (`CfgSpec.trStmt_spec`) is a plain induction
  on the statement.
- **Simulation.** A flat statement being executed corresponds to the
  entry node of its translation, a label being sought to its seek point,
  and an outcome being passed outwards to the node the producing
  statement's translation continues at. Each flat continuation frame
  corresponds to the translation context and successor node of the point
  where it waits; block frames to open scopes; return frames to
  activations; resume frames to the graph machine's stack. Flat steps
  that only take statements apart or pass outcomes through frames have no
  graph counterpart, and a measure decreases on them.
- **Testing.** The differential test runs every corpus program through
  the graph machine as well; all agree with the interpreter.

## Pass 3: Registerise

Runs on the flat language (`safecc.Compiler.Flat` to itself), before
pass 2, because scopes are still syntactic there: which declaration a
name refers to is decided by the enclosing blocks.

- **Which variables.** A block's variable of integer or object-pointer type
  is *registerised* if, in the block's body (outside inner blocks that
  declare the same name), its address is used only by the access
  patterns Flatten produces for `x`, `x = e`, `x op= e`, `x++` and the
  pointer forms, and by `uninit`. Any other use (`&x`, a member, a volatile
  access, a type that does not match, or a temporary holding `&x` being
  read elsewhere) keeps it in memory. The check is syntactic and complete
  for any flat program, not only for Flatten's output.
- **Temporaries.** Each registerised declaration gets its own temporary,
  numbered above every temporary the function mentions.
- **Patterns.** A load `addrOf d x; load d t d` becomes `copy d r`. A
  store `addrOf d x; e; store d t d b` becomes `e; norm r t b; copy d r`,
  where `norm` computes the value a store of type `t` followed by a load
  gives (`safecc.C.Interp.regVal`). A compound assignment evaluates the
  right operand, reads the old value with `copy` (§6.5.16.2p3: a function
  that the right operand calls does not run between the read and the store), computes the new one with the instructions of the
  ordinary operators, and writes it back with `norm`. `uninit x t`
  becomes `skip`: reading an indeterminate value is undefined (§6.2.4p6,
  §6.3.2.1p2), so the source program cannot observe the difference.
- **Phantom allocation.** The block still allocates `x`, so the layout,
  the allocation IDs and every other object's address are unchanged; the
  target memory differs from the source only in the contents of
  registerised objects.
- **Simulation.** The target memory is the source memory with the bytes
  of the registerised allocations `R` erased (they are allocated but never
  accessed, so they stay uninitialised). Every primitive action through a
  pointer outside `R` commutes with the erasure
  (`safecc.Compiler.RegAct`, proved for all actions the flat machine
  uses; `RegProof.commQ_eval` for flat instructions). Alongside runs an
  invariant: every pointer stored in memory, held in a temporary (other
  than a pending one) or in an environment entry of a variable kept in
  memory names an existing allocation outside `R`, and no allocation in
  `R` is exposed (TS 6010), so integer-to-pointer conversions never reach
  one. The relation between states:
  - the two machines run the same statement structure, with the code
    translated by `trCode σ`, so most steps match one to one;
  - temporaries agree below the function's bound, except *pending* ones:
    between `addrOf d x` and the end of its pattern, the source's `d`
    holds `&x`, which only the pattern's last instruction reads;
  - each registerised variable in scope, with object `i` and temporary
    `r`: loading the object in any memory with the same allocation `i`
    fails or gives the target's `r` (the bytes are uninitialised, or are
    the encoding of one value, whose decoding does not depend on the rest
    of memory);
  - block entry adds the block's registerised objects to `R`; they are
    fresh and uninitialised, so erasing them changes nothing;
  - inside a pattern the source takes more steps than the target (load)
    or fewer (store, compound assignment); the extra steps are stutters
    with a decreasing measure.

## Pass 4: Select

Pass 4 replaces the C operations of the graph language by RISC-V
operations on machine words. Its target, the selection language `Sel`,
keeps the graph, the scopes and the abstract memory of pass 2; only the
values in temporaries and the operations on them change. On RV32 it
refuses 64-bit integer operations: the front end gives the compiler a
program without them (`safecc.Front.Wide`, 05-frontend, stage 7).

- **Register values.** A temporary holds an *integer word* `int n`
  (`n < 2^XLEN`), a *pointer word* `ptr p` (the address with its TS 6010
  provenance), the bytes of a struct or union, or nothing (`undef`). The
  int/pointer tag and the provenance are ghost information: RISC-V
  registers have neither, and pass 7 erases them along with the abstract
  memory. Keeping them until then lets the memory operations stay exactly
  those of the C semantics.
- **Integer representation.** The C value `x` of any integer kind is the
  word `x mod 2^XLEN`, zero-extended for unsigned kinds and sign-extended
  for signed ones. The representation does not depend on the kind, so
  `cond`, `switch` tables and moves need no kind. (The psABI convention
  of sign-extending 32-bit unsigned values in registers matters only for
  calls to code from other compilers; programs are compiled whole.)
- **Operations.** The RV64IM register-register and register-immediate
  operations (`add`, `sub`, `mul`, `div[u]`, `rem[u]`, shifts, `slt[u]`,
  `and`/`or`/`xor`), with unrestricted immediates; pass 10 legalises large
  immediates through a reserved scratch register. Arithmetic on kinds
  narrower than XLEN is done in XLEN bits and then *wrapped* to the kind
  (`addiw` for 32-bit signed, shift pairs or `andi` otherwise), which is
  exact because C leaves signed overflow undefined and defines unsigned
  arithmetic modulo the width (§6.2.5p9, §6.5p5). `add` keeps the
  provenance of a pointer first operand (pointer arithmetic, §6.5.6p8);
  every other operation produces an integer.
- **Memory operations** keep their C types (`load t`, `store t`,
  `vload t`, `vstore t`, `enter`, `uninit`, `la x` for the address of a
  variable) and are defined by the C actions, so pass 4 leaves memory
  unchanged. Conversions between pointers and integers stay explicit
  (`toInt` exposes, `toPtr` recovers provenance, §6.3.2.3p5–6).
- **Typing contract.** Selection needs some static types: the signedness
  of comparison and division operands, and the kind of a `switch`'s
  controlling value relative to its case constants. The elaborator
  guarantees them; the C semantics checks them and gets stuck (an
  elaborator bug, not UB) when they fail: the operands of a comparison
  `cmp k` and of arithmetic `binop k` have kind `k` (except the right
  operand of a shift), the right operand of a compound assignment has the
  computation kind and its old value the kind of the lvalue, and a
  `switch`'s case constants are in range of the controlling value's kind
  (§6.5.8p3, §6.5.9p4, §6.3.1.8, §6.8.4.2p5).
  The flat and graph languages carry the kind of `cmp` along. Since every
  pass proves its simulation for programs that do not fail, the checks
  pass in the graph program that pass 4 translates.
- **Simulation.** Each graph instruction becomes a short chain of `Sel`
  nodes appended to the code array, so every graph node keeps its index;
  the target takes the whole chain for one source step, and the chain's
  internal states need no relation. Temporaries match when each `Sel`
  value represents the C value (`SelSim.VM`: an integer of a kind that
  fits a register and in range, a pointer whose address is below
  `2^XLEN`); memory is equal. Operands are read before the destination is
  written, so a destination may coincide with an operand, as `Flatten`
  produces.
- **Addresses are words.** Every reachable memory is *bounded*: each
  allocation ends below the limit, which is at most `2^XLEN`
  (`Mem.Bounded`, kept by every action through `Mem.Extends`). So the
  addresses of variables, functions and pointers into objects are below
  `2^XLEN`, and `Sel`'s pointer `add`, which wraps, gives the address the
  C semantics computes. A pointer read from memory or made from an
  integer is reduced to `XLEN` bits by the C semantics itself.
- **Words only.** `alu`, `alui`, `ext`, `toInt`, `toPtr`, `cond`,
  `jumpTable`, the base register of `load`, `store`, `vload` and
  `vstore`, and a call, get stuck on a value that is no word
  (`Val.isWord`):
  `undef` (the C
  `missing` value, whose use is UB) or the bytes of a struct. The C
  operations they implement fail on such values too, so the simulation is
  unaffected, and later passes may give such registers any value
  (pass 6).
- **Supported programs.** On RV32 a 64-bit integer does not fit a
  register: `Select.funOk` refuses functions that compute with one or
  take one as a parameter. The driver compiles the program in which such
  integers are pairs of words (`Front.forTarget`), which is not proved
  to behave as the core program does. `_Bool` complement keeps the low bit
  (`~1` is 0), not `~x ≠ 0`.

## Pass 4b: Simplify

Pass 4 translates one flat instruction at a time. So its code copied every
variable to a temporary before using it, put every constant in one, and
computed the address of a member on its own. Pass 4b
(`safecc.Compiler.Simplify`) goes from the selection language to itself:

- **Uses.** An operand that is a copy becomes its source; an operand that is
  a constant becomes an immediate; the base and the offset of an address that
  was computed by `alui add` go into the load or store. Operations on
  constants are computed, and a multiplication by a power of two is a shift.
  An extension of what is extended in the same way already is a move.
- **Results that are not used.** An operation that only writes its
  destination becomes `jump 0` if the result is not needed. Volatile accesses,
  calls, stores and `toInt` (which exposes an allocation) stay.
- **The graph keeps its shape**: one step for one step, with equal memory.
- **Facts** are equations of a temporary with a constant, with another
  temporary (and an offset), or with its own extension. At most 24 are kept.
  Where paths join stay the facts that follow from those of every
  predecessor (`implied`), or what is left of them (`weaker`): a variable
  that is 0 before a loop and counts up in it is no constant, but always
  extended from the width of its type. A worklist finds them, first as if
  only the paths seen were there. The proof uses only `factsOk`: the entry has
  none, and the facts of each node follow from those after each predecessor.
- **Copies.** After `x := t`, uses read the one with the larger number, the
  variable; so `t` is not needed any more, and pass 4c can remove the copy.
  When the source of a copy is written, the copy stays extended as it was.
- **Needed temporaries** are the least solution of the liveness inequalities
  in which an operation that is left out needs nothing; `needOk` checks them.
- **Simulation** (`SimplifyProof`). The facts hold in the registers of the
  source, and the temporaries needed at the node have the same values in both
  programs. That an operation of the simplified form does what the original
  does is only claimed where the original succeeds (`simp_ok`).
- **`add` keeps its operands' places**: only its first operand may be a
  pointer, whose provenance the sum has. A value extended from 8 bits may
  carry the byte it was read from, so its conversion to a number stays.
- **Effect** (2026-12-29): the executable of `tests/Heldout3/33_sci_nbody.c` is
  21 % smaller on RV32 and 16 % on RV64. 400,000 additions of doubles take
  0.50 s in place of 0.67 s on RV32, and loops over arrays 0.8 times as long.
  The compile time is the same.
- **Open.** Parameters stay in memory (pass 3 keeps only variables of blocks in
  temporaries); blocks without objects in memory still
  move `sp`; a conversion to a 64-bit integer (`toInt`) stays, as the value
  could be a pointer; on RV64 the extension from 32 bits is two shifts, where
  `addiw` is one instruction.

## Pass 4c: Coalesce

An assignment `x = e` computes `e` in a temporary `t` and copies it to the
temporary `x`. Pass 5 would give both the same register if it could, but `t`
serves many expressions of the function and gets one location for all of
them. Pass 4c (`safecc.Compiler.Coalesce`) goes from the selection language to
itself once more: where every path to a copy `x := t` comes, by jumps only,
from an operation that writes `t`, and `t` is not needed after the copy, these
operations write `x`, and the copy becomes `jump 0`.

- **Check.** The copies are chosen by a walk (`choose`), which is not proved.
  `check` asks of the entry that it has no pair, of a node with one that it is
  the copy or a jump to a node with the same pair and that `x` is not needed
  before it, nor `t` after the copy, and of every other node before one with a
  pair that it writes `t`. The sets of live temporaries are those of pass 5,
  checked by `liveOk`. A function that fails stays as it is.
- **Simulation** (`CoalesceProof`): one step for one step, with equal memory.
  The live temporaries have the same values in both programs, but at a node
  with the pair `(t, x)` the target has in `x` what the source has in `t`.
- **Effect** of this pass and of the facts at joins (2026-12-29), in
  instructions executed: 4 % fewer for additions of doubles on RV32, 9 % for
  divisions, 25 % for a loop over an array and 43 % for a loop of 64-bit
  integer arithmetic on RV64, 6 % and 8 % for `tests/Heldout3/33_sci_nbody.c`
  on RV32 and RV64. Times under QEMU say little about such changes: the last
  program takes from 3.4 to 5.9 s for a tenth of its steps, with the same
  instructions, depending on where unused code before it moves it.

## Pass 5: Allocate

Pass 5 maps the temporaries of each function to *locations*: the 32
integer registers and an unbounded supply of stack slots. Its target, the
location language `Loc`, is `Sel` with locations in place of temporaries;
syntax, values, memory and every instruction stay the same.

- **Locations.** Location `l < 32` is register `x{l}`; location `32 + i`
  is stack slot `i`. Slots are abstract here: pass 7 places them in the
  frame and loads and stores them through the reserved scratch
  registers `t5` and `t6`. Allocatable are the caller-saved registers
  `t0`–`t2`, `t3`, `a0`–`a7`, the callee-saved registers `s0`–`s11`, and
  every slot; `zero`, `ra`, `sp`, `gp`, `tp`, `t4`, `t5` and `t6` are not
  (pass 10 keeps `t4`).
- **The one semantic difference.** On return, a `Loc` caller finds its
  caller-saved registers (`ra`, `t0`–`t6`, `a0`–`a7`; RISC-V psABI,
  integer calling convention) set to `undef` before the result is
  written. Callee-saved registers and slots keep their values; pass 6
  makes that true by saving and restoring the callee-saved registers it
  uses. So a correct allocation must not keep a value live across a call
  in a caller-saved register.
- **One location per temporary.** Each temporary gets one location for the
  whole function (no live-range splitting); a temporary that does not fit
  in a register lives in a slot throughout. Moves between temporaries are
  kept, and become no-ops when both sides get the same location.
- **Allocator (unverified).** Liveness by a worklist over the nodes to
  a fixed point over bit sets (a node is taken up again when the set of
  one of its successors grew; rounds over all nodes in a fixed order
  took time quadratic in the size of a function); an interference graph
  (temporaries live where another is written, except the source of a
  move into it); greedy
  colouring in order of temporaries, preferring a move partner's
  location, callee-saved registers for temporaries live across a call,
  and a fresh slot when no register is free.
- **Validator (verified).** `Allocate.check` computes liveness
  itself, by the worklist with bounded fuel, which the proof need not
  trust, and checks that (1) the sets are a post-fixpoint of the liveness equations at every node,
  (2) at every node that writes `d`, every temporary live after it is `d`,
  the source of a move into `d`, or in another location than `d`, (3)
  after every call, no temporary but the result is live in a caller-saved
  register, and (4) every temporary used or written has an allocatable
  location. A function that fails the check stops the compiler.
- **Simulation.** Matching states (`AllocProof.MS`): the same memory,
  frames, environments and program counters, and at node `pc`, for every
  temporary `t` live at `pc`, the source value of `t` equals the target
  value at `φ t` (`Agree`). Uses are live, so operands read the same
  values (`eval_rename`); condition (2) keeps the other live temporaries
  when `d` is written, since a move writes the value its source already has
  (`agree_setDest`); condition (1) carries the invariant to the successors
  (`AllocLive.live_succ`). A frame waiting for a call keeps, for every
  temporary live after the call except the result, condition (3) and the
  agreement, so the clobber on return changes nothing live. Each source
  step is one target step. The proof (`AllocLive`, `AllocProof`) uses only
  the check, never the allocator.

## Pass 6: CallConv

Pass 6 gives the registers to the machine. Its target, the
calling-convention language `Abi`, has the syntax of `Loc` and the same
abstract memory, but one register file for the whole program instead of
one per activation; only stack slots belong to an activation.

- **Calls.** A call passes its arguments in `a0`–`a7` and gets its result
  in `a0` (RISC-V ELF psABI, integer calling convention). The translation
  copies the arguments to `a0`, `a1`, …. Where one of them, or the function
  pointer, is in a register this writes, it first copies them all to fresh
  *staging* slots, so no argument register is overwritten before it is
  read, whatever locations the arguments are in (`CallConv.direct`,
  `callOps_spec`).
  The callee reads its parameters from the argument registers at entry.
  More than eight arguments (the psABI passes the rest on the stack) are
  refused; the front end does not produce such calls (it passes the
  other arguments in a block of the caller, 05-frontend, "Arguments").
- **Callee-saved registers.** In `Loc` a call keeps every callee-saved
  register and slot of the caller by definition. In `Abi` nothing does:
  each function copies the registers among `s0`–`s11` that it mentions to
  *save* slots at entry and back before each return. Save and staging
  slots lie after every location the function mentions.
- **Returns.** `ret t` copies `t` to `a0`; `Abi`'s `ret` leaves the
  callee's registers to the caller, which copies `a0` to the call's
  destination.
- **Simulation.** The register relation is *less defined* (`LD`):
  where a `Loc` location has no value (`undef`), the `Abi` location may
  hold anything; otherwise they are equal. That covers a callee's fresh
  registers, the caller-saved registers clobbered on return, the
  registers the entry gives a word (pass 8, "Objects read only where they
  are assigned"), and the save and staging slots, without liveness. It needs every operation that
  succeeds on `undef` to give `undef` or to ignore it (`eval_ld`): only a
  move copies one. Since the C operations fail on `missing` values,
  `Sel`'s word operations, conversions, conditions and `switch` get stuck
  on a non-word, and returning a `missing` value is UB (§6.9.1p12);
  stores, arguments and volatile accesses of one were UB already. Each
  activation remembers the registers `E` at its entry (`Inv`): the save
  slots hold the saved registers' values in `E`, and every other
  callee-saved register still holds its value in `E`, since the function
  does not mention it. A frame waiting for a call (`FInv`) constrains
  only the slots and the registers a call keeps, which the callee gives
  back by the restores. Each `Loc` step is matched by one or more `Abi`
  steps: the moves of a call and the call, the restores and the return,
  the call and the saves, the return and the move of the result. The
  final state needs equal values, which hold because the returned
  register of a return that succeeds is never `undef`.

## Pass 7: Erase

The source memory model is abstract: allocations with provenance, liveness
and per-byte initialisation. RISC-V has bytes at addresses. Rather than
change the layout and the representation in one step, pass 7 changes only
the representation. Its target, the raw-memory language `Raw`, runs the
programs of `Abi` unchanged (the translation is the identity) on a
different machine:

- **Flat memory.** A byte at every address; loads and stores read and
  write the bytes at an address, with no provenance or initialisation
  check. A pointer is its address.
- **Confined accesses.** A load or store must lie inside one live
  allocation, or inside a range of automatic objects that has no slots
  (`Raw.Mem.canAccess`; the raw machine's range is empty). Every access of
  a C program without undefined behaviour does (`Mem.check`), so the check
  costs the proofs little; in exchange the later passes may keep data of
  their own in memory (return addresses, saved registers, the bytes of
  struct values) where no program store can reach it, and need not prove
  per pass that the program leaves it alone.
- **The same addresses.** `Raw` keeps the *slots* of the allocations
  (base, size, liveness), which is all the allocation oracle sees, and
  asks the oracle as the C semantics does. So every object lies at the
  same address in both machines, for every oracle, and pass 7 needs no
  memory injection.
- **Values.** Registers hold words (`int`), the bytes of a struct or union
  (`agg`, without provenance), or no value (`undef`, until a later pass).
- **Start-up.** The raw memory starts as the C memory after start-up,
  without provenance (`Raw.ofMem`); the compiler can compute it, since
  start-up is a function of the program and the platform.
- **Simulation.** Registers are related by erasure (`Erase.VR`: a pointer
  to its address, which is below `2^XLEN`; an uninitialised byte of an
  aggregate to any byte). Memories are related on the bytes of live object
  allocations only; their slots, limit, events and oracle are equal
  (`Erase.MR`), so an access C allows the raw machine allows too. Each primitive action of the C semantics that succeeds is
  matched by the raw one (`Erase.Sim`, in `EraseAct`); the separation of
  live allocations (`Mem.Sep`) shows that a store to one object leaves the
  others' bytes alone, and that a function's allocation is the only one at
  its address, so the raw machine finds the same function by address.
  Volatile accesses go to a device exactly when their address is in a
  device region, since no object lies there. The activation at the bottom
  of the stack is `main`'s, which returns an `int`, so `a0` holds no
  pointer when the program ends and both machines give the same exit
  status. The simulation is lock-step
  (`safecc.Compiler.Erase.erase_correct`); start-up gives the invariant
  (`EraseStart`).

## Pass 8: Stack

- **The oracle.** The compiled code implements one particular allocation
  oracle, `Placement.stack top`: each object goes just below the lowest
  live one, at least one byte away and aligned to 16 bytes (the alignment
  of `max_align_t`), the first one below `top`. Start-up uses it too, so
  static objects and functions lie just below `top`. The source run under
  that oracle has exactly the target's addresses; the theorem is used for
  that oracle.
- **The language.** `safecc.Compiler.Stk` runs on the raw machine's memory
  and values. Register `sp` (`x2`, which the allocator never uses) holds
  the address of the lowest automatic object. `alloc n` moves it down,
  `jump n s` and `ret n t` move it back up; an activation has no
  variables, scopes or parameters any more. The machine keeps the slots of
  start-up's allocations, and only those, to find a function by its
  address. Its range of automatic objects runs from `sp` up to the stack
  pointer at start-up, and `alloc`, `jump` and `ret` move its low end with
  `sp` (`Stk.initMem`): accesses still reach only the objects.
- **Static offsets.** An object of `s` bytes takes `room s` bytes (`s + 1`
  rounded up to 16), whatever the stack pointer, since the stack pointer
  stays a multiple of 16. So at each node the offset of each variable
  below the function's frame base (the stack pointer at its entry) is
  static. The translation `safecc.Compiler.Stack` computes a *layout* per
  node (variables and offsets, the bytes of each open block, the depth in
  use) by a search from the entry and checks it, as pass 5 checks its
  allocation: the entry has the parameters' layout and every successor has
  the layout its predecessor's instruction leads to. `la` of a variable in
  scope becomes `alui add d sp off`; a prologue allocates the parameters
  and stores the arguments from `a0`, `a1`, ….
- **Out of memory.** `alloc` fails where the source does: when the lowest
  object would lie in the first page or below the platform's floor. The frames' stack of pass 9 lies
  above the buffers of struct values, so this limit stays.
- **Simulation.** Registers equal except `sp`, which holds the
  activation's frame base minus the depth of its layout; memory bytes and
  events equal, and the target keeps only start-up's slots. Each
  activation's frame base is the low end of the blocks of objects of the
  activations below it, and the source's variables lie at their layout's
  offsets below it. The live automatic objects of all activations lie in
  nested blocks below the stack pointer of start-up's allocations
  (`StackMem.Good`), so the oracle's stack pointer is the low end of the
  last block, allocating puts an object `room s` bytes below it, and
  closing a block brings it back up by the block's bytes. Every action
  but allocation, `la` of an automatic object and the accesses ignores
  the slots (`StackAct.Blind`); an access the source allows lies in one of
  start-up's allocations or in a block, inside the target's range
  (`StackRel.good_wider`), so the target allows it too (`StackAct.Fwd`). One source step is one target step, except a call,
  which the prologue's steps follow (`StackCall`). The frame base stays
  below `2^XLEN`, because the first call finds `main` at a live address
  below it. The theorem is `safecc.Compiler.StackProof.stack_correct`;
  start-up gives the invariant (`StackStart`).
- **Calls check types.** As in the C semantics (§6.5.2.2p9), the raw and
  stack-pointer machines check that the type of a called function is
  compatible with the call's (`callable`; `Raw.State.call` carries the
  call's). Only the types that pointers point to can differ, so the caller
  knows what the callee returns: the aggregates translation below relies on it.
- **Aggregates (`safecc.Compiler.Agg`, translated, tested and proved).**
  A second translation of the stack-pointer language into
  itself. A struct or union value in a register (`agg`) has no RISC-V
  counterpart.
  - *Buffers.* Each register gets a buffer of `Z` bytes, `Z` being the
    size of the program's largest struct or union type, at `gp` (`x3`,
    which holds `top`), above every object; the access check keeps the
    program's loads and stores out of it. A register holds a struct when
    its buffer holds the bytes. Stack slots may still hold struct values;
    pass 9 gives every slot room for one.
  - *Kinds.* An analysis, checked per node like the layouts, gives every
    location a kind: `word` (never a struct), `agg n` (a struct of `n`
    bytes, or no value) or `any`. The kinds come from an unproved
    iteration; only their check matters. Loading a struct into a location,
    storing one from it and moving one between locations become copies
    (a `copy` pseudo-instruction between memory, a buffer and a slot). A
    move from a slot to a register needs a known kind; a move of a word
    stays a move.
  - *Calls.* A struct argument or result travels in the buffer of its
    register. The caller checks that its arguments have the kinds of the
    call type's parameters, and the callee that its result has the kind of
    its return type; as the call checks the types, each side then knows
    the other's kinds. Callee-saved registers never hold a struct (checked),
    so saving them needs no copy; the register allocator (pass 5) keeps
    temporaries that may hold a struct out of them. After a call, the
    caller-saved registers other than `a0` have kind `any`, and so do
    they at a function's entry: they still hold the caller's values.
  - *Objects read only where they are assigned.* C code has variables that
    some paths leave unassigned, and reads that only the other paths
    reach. The register of such a variable would have kind `any` at the
    read. So pass 6 gives the word 0, at the function's entry, to every
    caller-saved register that some path reads before it writes it
    (`CallConv.unset`, by the liveness of pass 5); in correct C code this
    is one `li` for such a variable, and none for the others. The
    simulation of pass 6 allows any value there.
  - *Functions that end without a value* (§6.9.1p12). A function of a
    struct type may do so where its caller does not use the value: at the
    end of a `switch` over an enumeration, say, or after a loop that the
    compiler cannot see is endless. Its caller still moves the result out
    of `a0`. So a location of kind `agg n` may have no value in the source;
    its buffer or slot then holds any bytes in the target (`AggRel.LR`,
    `SL`), and the slots of the two machines may differ there.
  - *What is accepted.* The check passes for every program that puts no
    struct value in a location (`AggTotal.agg_total`): every location then
    has kind `word`, at the entry and after calls too (`Agg.dkOf`). For the
    other programs there is no theorem, only the argument that a location
    that is still read has the kinds of the assignments that reach it, and
    `tests/Random/gen_paths.py`.
  - *Copies by words.* A `copy` says what its two addresses are multiples
    of: the alignment of the type for an object, whose misalignment the C
    semantics makes undefined (§6.3.2.3p7), at most 8, and 8 for buffers and
    slots. Pass 10 copies with the widest loads and stores that this
    allows, then narrower ones for the rest (`Emit.copyWidths`,
    `copyParts`). Each part starts at a multiple of its width
    (`EmitCopy.copyParts_ok`). For an object, pass 9 proves the alignment
    from the check of the raw machine (`Raw.sizeAt`), and the semantics of
    `Stk` keeps it (`Stk.placeAligned`); for a buffer or a slot,
    `Emit.check` looks at the offset (`Emit.evenPlace`). Devices do not take part: a
    volatile access is no `copy` (`Sel.Op.vload`, `vstore`), and a `copy`
    reaches objects only (`Raw.access`). The value of a structure with
    volatile members, read as a whole, is no volatile access
    (05-frontend).
  - *Testing.* The differential tests run the translated program with
    every struct value in a register forgotten after each step.
  - *Simulation.* Lock-step (`safecc.Compiler.AggProof.agg_correct`).
    Words equal; a struct in a register of kind `agg n` is in the target
    register's buffer; a struct in a slot is the same value, unless the
    source has none; the target's
    memory is the source's below `top` (`AggMem.mixB`), and every object
    lies below `top` (`AggMem.Fits`), so the buffers are out of every
    access's reach. A suspended activation records the kinds its call
    leaves (`AggSim.FR`): the result's kind in `a0`, callee-saved
    registers and `sp` words, the other registers unknown. The relations
    are in `AggRel` and `AggSim`, the steps in `AggStep` and `AggRun`; the
    check's bound on the locations (`AggRel.lt_width`) keeps every buffer
    inside the `Z` bytes of its register.
- **Functions (planned).** A function's allocation is one byte; its
  address is where a jump to its code lies.

## Pass 9: Frames

Stack slots, the save slots of callee-saved registers and return
addresses go into frames on a second stack, separate from the objects'
stack, as in SafeStack (Kuznetsov et al., "Code-Pointer Integrity",
OSDI 2014): no store to an object can reach a return address.

- **The budget.** Frames take memory the C program never asked for, so the
  compiled code could run out of stack where the source does not. The
  source semantics therefore charges every call the frame the platform
  gives its function (`03-semantics.md`, decision 4, "Calls take
  frames"); every language down to `Stk` counts the bytes in use the
  same way (`Raw.pushFrame` when the called function is found,
  `Raw.popFrame` on return), and every pass keeps the count. Pass 9
  computes each function's frame size, and its theorem holds on a
  platform whose `frame` gives these sizes; the frames' stack then has
  room for every call the source makes.
- **Placement.** The frames' stack lies above the buffers of struct values
  (from `top + 32 * Z`), outside every object and outside the range of
  automatic objects, so no access of the program reaches it. Register
  `tp` (`x4`, which the allocator never uses) points to the current
  frame; `t5` and `t6` are the scratch registers for loading and storing
  slots.
- **Frames.** A slot takes room for a word or a struct value (`max` of
  the word size and the largest struct a `copy` puts in a slot, rounded
  up to 8); a frame holds the function's slots and a word for the return
  address (stored by pass 10), rounded up to 16. `tp` holds the end of
  the current frame: a function's prologue adds its frame size, its
  return subtracts it, so `tp` is the frames' base plus the bytes the
  semantics counts (`Mem.frames`).
- **The language.** Pass 9 targets `Stk` itself, with three additions:
  `ldf d off` and `stf off a` load and store a word at `tp + off`, and a
  `copy` reaches the bytes at `tp + off` (`Place.frame`). None of them
  checks an access: no object lies there.
- **The translation** (`safecc.Compiler.Frame`; done, tested on the
  corpus for RV64 and RV32). Source node `n` becomes target node `4 n`
  and at most three more for its expansion: a slot an operation reads is
  loaded into `t5` or `t6` first, a slot it writes is stored from `t5`
  after; a move between slots copies the slot's bytes. The check rejects
  a function that names `gp`, `tp`, `t5` or `t6`, a frame, or a load or
  store of a struct.
- **Words in slots.** A slot holds a word in `XLEN / 8` bytes, so the
  proof needs every word a register or slot holds below `2 ^ XLEN`. The
  operations reduce their results; addresses of variables and functions
  are below the memory's limit, and the stack pointer never leaves the
  address space (`Stk.free`; done).
- **Prerequisites.** The relation of pass 9 lets a register hold any word
  where the source holds no value, so the source must not use such a
  register as an address or a callee: accesses check that their base is
  a word (`Raw.Op.eval`), calls that the callee is (`Raw.step`,
  `Stk.step`; done). And it needs registers never to hold struct
  values: `Agg`'s theorem runs its target strictly (`Stk.strictLts`,
  which gets stuck where a register would receive one; done). A source
  `main` that returns no value is stuck, while the target returns the word
  it happens to hold, so a simulation need not agree on finality at stuck
  source states (`FwdSim.final`; done).
- **The proof** (`safecc.Compiler.FrameProof.frame_correct`; done). The
  source and the target both run strictly. A target register agrees with
  the source's where the source holds a word; the slots of every
  activation, suspended ones included, are in the bytes of its frame
  (`FrameRel`), and the target memory is the source's with the frames'
  bytes above `FB` (`FrameMem`). Every expansion is proved once per kind
  of instruction (`FrameOp`, `FrameMv`, `FrameCtl`, `FrameCopy`), from the
  steps of `FrameStep` and `FrameRun`; the simulation is in `FrameSim`
  and start-up in `FrameStart`. The check also rejects two functions of
  the same name, so that `Frame.sizes` gives each its own frame size.

## Pass 9b: Fold

Pass 8 makes the address of a variable `sp` plus an offset, in an operation of
its own (`alui add d sp off`), and a load or store at `d` follows. That was
one instruction in ten to fifteen. Pass 9b (`safecc.Compiler.Fold`, called by
`Frame.trProg`) goes from the stack-pointer language to itself:

- **Uses.** The base and the offset of such a sum go into the loads, stores,
  copies and sums that use it, if the offset fits 12 bits; a copy of the
  address becomes the sum. The facts go along edges to nodes with one
  predecessor only: an address is made right before its use.
- **Results that are not needed.** The sum becomes `d := d`, for which pass 10
  emits nothing. (`jump 0` would do in pass 4b, but here it moves `sp` by 0,
  which needs a proof that `sp` is a word.)
- **Registers belong to the program**, not to an activation. So a register is
  needed at a call if the function called, or its caller after it, may read
  it. The pass tracks only the argument registers, all of which it takes to be
  needed at calls and returns, and `t0` to `t3`. The check asks of every
  function that it needs none of these four at its entry and after a call; so a
  program with one function that fails stays as it is.
- **Simulation** (`FoldProof`): one step for one step of the strict machine,
  with equal memory and slots. Within a function the registers needed at the
  node are the same, between functions all but `t0` to `t3`. The strict machine
  also asks that no register holds a struct value; so the relation says this of
  the target's registers, also of those that are not needed.
- **Effect** (2026-12-29), in instructions executed: 12 % fewer for additions
  of doubles on RV32 and 10 % on RV64, 18 % and 14 % for a loop over an array, 9 %
  and 10 % for `tests/Heldout3/33_sci_nbody.c`.

## Pass 10: Emit

Pass 10 turns the stack-pointer language, after pass 9, into RISC-V
instructions, and proves them against a machine model of RISC-V. The Sail
model in Lean cannot be a dependency yet: it has no published package, it
needs an unreleased Sail compiler, it pins another Lean toolchain, and it is
about 171,000 lines for RV64 alone. So pass 10 proves against a small model
of our own, and a later milestone proves that model agrees with Sail's on
the instructions we emit (decision of 2026-12-11). Since then, the Sail
output has been built with our toolchain; see `06-sail-bridge.md`.

- **The machine model** (`safecc.Rv`). It has the instructions we emit, from
  the RISC-V Unprivileged ISA: the base integer instructions of RV32I and
  RV64I and the `M` extension, at width `XLEN`. The Sail model is a
  reference for each instruction's meaning.
  - *State.* A machine state has a `pc`, 32 `XLEN`-bit registers (`x0`
    reads as zero), a byte at every address, and the trace.
  - *Code.* Code is fetched from a read-only map from addresses to decoded
    instructions, kept apart from the data memory. A second machine
    fetches it from memory (see "Fetching from memory" below), and the
    ELF writer puts it in an executable (see "ELF executables" below).
  - *Read-only memory.* The configuration names read-only bytes; a store
    to one faults (an access fault).
  - *Vacant addresses.* The configuration names the addresses without
    memory (`vacant`; Privileged ISA, "Physical Memory Attributes"). A
    load or store that reaches one, outside the devices, faults (an
    access fault). By default no address is vacant.
  - *Misaligned accesses.* The Unprivileged ISA ("RV32I", "Load and Store
    Instructions") leaves them to the execution environment, which may
    perform them or raise an exception. The model does either
    (`Rv.Config.aligned`): it performs them byte by byte, or faults. The
    theorems about the executable (`Compiled.cfg`) are about the machine
    that faults, so they say that the program makes no such access. That
    machine is the stricter one: where it does not fault, the other one
    behaves alike (`Rv.strict_run`). The C semantics makes a misaligned
    access undefined (§6.3.2.3p7), and pass 7 passes that on
    (`Raw.sizeAt`). The accesses the compiler adds are aligned because
    the objects end at a multiple of 16 (`Layout.top`), the frames start at
    one and have sizes that are multiples of 16, and so is the room for them
    (`Layout.frameRoom`); `compileCfg` rejects any other layout
    (`Layout.Aligned`). `Pipeline.toRv_correct` and its variants leave the
    addresses free, and are about the machine that performs the accesses.
  - *Devices.* A load or store inside a device region that the devices
    accept (`Platform.accepts`) goes to the device: a load returns the
    platform's input, and both record an event. Every other access reads
    or writes memory.
  - *The end.* The machine stops when `pc` reaches the address that
    start-up gives `main` as its return address (`Config.halt`,
    `Emit.Linked.halt`). The exit status is then in `a0`. The address
    is a parameter of linking: a multiple of 4 below the platform's
    memory, 0 by default.
- **What the hardware observes.** The source records an event for every
  volatile access, but the machine sees only the accesses that reach a
  device. Its trace is therefore the source trace with device events only,
  and each value is the access's bytes (`Event` modulo `2^(8 size)`). The
  theorem of pass 10 relates the traces through this projection. A
  forward simulation from the source with its trace projected
  (`LTS.mapEvents`) into the machine keeps the behaviours: same exit
  status, projected traces, divergence for divergence.
- **Semantics changes first.**
  - *What the device sees.* The input oracle receives the device events
    only, since the device sees nothing else.
  - *What the device returns.* A device read delivers `size` bytes: the
    oracle's value modulo `2^(8 size)`, then converted to the access's
    kind.
  - *Who is affected.* Both changes touch the volatile load of the C
    semantics and of `Raw`, and the passes that relate them.
- **Function addresses.** Start-up gives each function a one-byte
  allocation. The stack oracle puts these 16 bytes apart where the code
  starts (`Placement.stack`, `Platform.code`), so the function's address
  holds a *trampoline*: `auipc t4`, `jalr x0` to the function's code in the
  text just above. A call through a pointer is `jalr ra, 0(f)`.
  - *Calls by name.* A call of a function by its name (§6.3.2.1p4) keeps
    the name through all passes (`Flat.Callee`), and pass 10 jumps to the
    function's entry node: `jal ra`, or `auipc ra` and `jalr ra` in a
    program with 1 MiB of code or more (`Emit.callTo`). The entries come
    from a first layout, since the lengths of the code do not depend on
    them; `linkWith` checks them against the layout that uses them.
  - *Why there.* A first layout had the functions between the static
    objects and the stack, as the oracle puts every other allocation. Then
    the trampolines shared their pages with data, so the executable had a
    segment that was writable and executable; and under QEMU, where a
    store to a page with translated code faults, every call cost several
    microseconds.
  - *What it takes.* The oracle sees whether it places an object or a
    function (`AllocKind`). A function is not an object (§6.2.5p1), so the
    bounds the passes use, "every object lies below `top`", are about
    objects only (`AggProof.Fits`, `EmitProof.MI`).
- **Registers.** Pass 10 needs a scratch register of its own: for a
  trampoline, a large immediate, a far offset, or the bytes of a copy. It
  takes `t4` (`x29`), which the register allocator gives up (`Loc.callerRegs`).
  `ra` (`x1`) is the link register; the allocator never uses it. The
  program must not name `x0`, `ra` or `t4`, and pass 10 checks this.
- **Return addresses.** Return addresses lie in a region of their own,
  `R` bytes above the frames, where `R` is the platform's room for frames
  (`frameRoom`): a frame that ends at `tp` keeps its caller's return
  address at `tp + R - W`. The open frames end at distinct addresses at
  least `W` apart, so their words do not overlap.
  - *Why not in the frame.* A first design kept the return address in the
    frame's top word. But the stack-pointer machine's memory does not hold
    return addresses, so once the frame is gone the machine's bytes there
    differ from the source's. A later frame may read such a word before
    writing it, for instance the reload of a slot that one path leaves
    uninitialised. The source then holds a word the machine does not. The
    region above the frames is one the source never reaches, so its bytes
    do not matter.
  - *Save and restore.* The prologue's `addi tp, tp, S` is followed by
    `sd ra, R-W(tp)`, and the release before a `ret` is preceded by
    `ld ra, R-W(tp)`. Where `R - W` does not fit 12 bits, `lui t4` and
    `add t4, t4, tp` come first and the access has the low 12 bits
    (`Emit.through`), as for every far offset.
  - *The check.* Pass 10 checks each function, as pass 8 checks layouts.
    - The entry increments `tp` by `S`, at most the frame the platform
      charges the function's calls.
    - Every other write to `tp` subtracts `S` and is followed by a `ret`.
    - Nothing writes `gp`.
    - Only `alloc` and the releases write `sp` (`Emit.keepsSp`: no
      operation and no load from the frame). `sp` then stays at or above
      the lowest address of an object (the end of the first page, or the
      platform's floor if that is higher), where the C memory model's
      stack ends (`Stk.alloc`), and `linkProgram` checks that it starts
      there.
    - Every frame access lies in `[tp - S, tp)` while the frame is open,
      and every buffer access in the first `B` bytes from `gp`.
    - Jump-table values are `XLEN`-bit words.
    - A `ret` does not return `sp`: it moves `sp` before it puts the
      value in `a0`, while the source returns the register's value from
      before the move.
- **Values without a word.** Where the source's register holds no value
  (`undef`), the machine's holds 0. This is what start-up gives every
  register but `sp`, `gp` and `tp`. A `ret` without a value therefore
  clears `a0`. Without this, a register the source sees as empty could
  reach memory with a stray value (`stf` stores 0 for it) and come back
  as a word that differs from the source's.
- **`_Bool` stores** store `sltu ra, x0, b`, the value converted to
  `_Bool` (§6.3.1.2), as the source's store does. The value goes in `ra`,
  which holds nothing while the frame is open, because an offset that
  does not fit in 12 bits needs `t4` for the address; a volatile store has
  no offset and uses `t4`.
- **The translation.** Each node becomes a short sequence of instructions,
  and each function's nodes lie one after another in the text region, in
  the order of a depth-first walk from the entry (`Emit.orderOf`): a node
  is followed by its first successor where that has no place yet, so
  control mostly runs to the node laid next. Nodes without code
  (`unreachable`) get no place; nodes the entry does not reach follow.
  The order is computed, not proved: a node falls through only where the
  order holds it at its place and its successor at the next
  (`Emit.fallsTo`), and `Emit.layout` refuses a function with a node
  that has code but no place (`Emit.covers`; the walk leaves none).
  - *Operations.*
    - `li` builds the constant in its destination.
    - `alu` and `alui` become one R- or I-type instruction, with `t4`
      holding an immediate that does not fit.
    - `ext` becomes a shift left and a shift right.
    - `la` and `lfun` load the address that start-up gave.
    - Loads and stores pick the width and the sign from the type.
  - *Control.*
    - *Fall-through.* A node ends with a jump to its successor, unless
      the successor lies next. A node that does nothing, such as a move
      of a register to itself (`Emit.mvTo`) or an addition of 0 to `sp`,
      has no code there and the address of its successor. The machine
      stays while the source goes through such nodes, which is at most as
      often as nodes are left in the order (`EmitProof.measure`,
      `Follows`).
    - *After a call.* The callee returns to the caller's next node where
      that lies next, and to a jump to it otherwise (`RetTo`).
    - *Far jumps.* `jal` reaches ±1 MiB. In a function whose code is
      longer (`Emit.isFar`, measured with short jumps), every jump
      between nodes is `auipc t4` and `jalr x0, t4` instead, which reach
      ±2 GiB; `t4` is the emitter's own register and dead between nodes.
      The choice is one per function, so the lengths still do not depend
      on addresses.
    - `cond` becomes a branch against `x0` over one jump: `bnez` over the
      jump to the second successor where the first lies next, else `beqz`
      over the jump to the first, then the second successor's jump or
      fall-through. Branches only skip that one jump.
    - `jumpTable` becomes a chain of compares, each a `bne` over the
      case's jump.
    - `alloc` and `jump` move `sp`.
    - `ret` converts the result to the return type in `a0`, then jumps to
      `ra`.
  - *Copies.* `copy` becomes loads and stores through `t4`, of words,
    halfwords or bytes as the alignment of its places allows (pass 8,
    "Copies by words"), with `ra` as the address scratch. It is unrolled:
    a loop needs a register for each address, and the pass has two in all.
  - *Linking.* The expansions' lengths do not depend on addresses, so
    `Emit.link` lays out each function's code from the text base `TB`,
    then resolves the jumps between nodes and puts in the addresses that
    start-up gives objects and functions (`li` of the address). It refuses
    code with an instruction whose immediates do not fit
    (`Rv.Instr.valid`), so the proof needs no range argument. The proof is
    about the linked code; `Linked.listing` prints it as assembly text,
    which the tests assemble with `llvm-mc`. Symbolic assembly for a
    system linker comes later.
- **Placement.** The buffers from `gp`, the frames from `FB` and the
  return addresses from `FB + R` lie apart from the objects; every device
  region lies above them or below the memory (below the end of the first
  page or the platform's floor). The theorem assumes this of `top`, `B`
  and `FB`.
  The code from `CB`, the trampolines and above them the text, is in the
  code map, apart from the data memory and above the return addresses;
  `link` checks that the trampolines are apart, and that the text does not
  leave the address space.
- **Simulation.**
  - *Registers.* A machine register other than `x0`, `ra` and `t4` holds
    the bits of the source's (0 where it holds no word); the source's
    words are below `2^XLEN`, as in pass 9.
  - *Memory.* The machine's memory is the source's below the region of
    return addresses, `FB + R`. Below it lie the objects, the buffers and
    the frames; no device region meets them.
  - *Activations.* While a frame is open, its activation's return address
    is in the region of return addresses; while it is closed (at the
    entry and at a `ret`), it is in `ra`. `main`'s is 0.
  - *Steps.* A source step is matched by its node's instructions, a call
    by the `jal ra` or by the `jalr ra` and the trampoline, a return by the
    restore and the `jalr`.
- **Open after pass 10.**
  - *Function allocations* (done). `Raw`'s access check allowed the one
    byte of a function's allocation; on a machine whose code shares the
    data memory, a store there would change a trampoline. The raw memory
    now records the allocations of functions (`Raw.Mem.funs`, from
    start-up), and the check excludes them (§6.2.5p1: a function is not
    an object), which every C program without undefined behaviour
    respects (`EraseProof.check_access`).
  - *Encoding.* Instructions are encoded as 32-bit words in the base
    formats, with a decoder and the proof that every valid instruction
    decodes to itself (`safecc.Rv.decode_encode`, in `safecc/Rv/Encode.lean`).
    The unit tests pin the encoding to `llvm-mc`'s on every operation and
    the extremes of every immediate, and the differential test compares
    the bytes of every corpus listing with the assembler's.
  - *Fetching from memory.* A second machine (`safecc.Rv.flts`, in
    `safecc/Rv/Fetch.lean`) fetches 4 bytes at `pc` from read-only memory,
    decodes and executes them, and never consults the map of decoded
    instructions. When the read-only bytes are exactly the code's and
    memory holds the code's encoding, it runs as the first machine
    (`frun_eq`) and has the same behaviours: a store into the code
    faults, so the code's bytes never change. Pass 10 runs its code
    read-only: every store it makes avoids the code, since the objects,
    the buffers, the frames and the return addresses all lie below it
    (`EmitProof.Lay`; `linkProgram` checks that the functions' addresses
    are there, `Emit.funsHigh`). Its theorem
    then holds on the machine that fetches from memory
    (`EmitProof.emit_correct_fetch`).
  - *The program's memory.* The theorem holds on a machine with any
    vacant addresses outside `[F, E)`, where `F` is the lowest address
    of an object, `max 4096 floor` for the platform's floor
    (`Platform.floor`), and `E` is the end of the return addresses
    (`Lay.ram`): compiled code loads from and stores to this range and
    the devices only. The invariants say where things are: every
    object's allocation and `sp` are at or above `F` (`MI.low`,
    `MI.autoLow`, `RG.sp`), and the buffers, frames and return addresses
    lie between `top` and `E`. The floor is a parameter of the C
    semantics (`Mem.fits`), so "the program does not fail" includes that
    its stack stays in the platform's memory; passes 1 to 9 carry it
    along unchanged (`Raw.Mem.floor`, `Stk.alloc`).
  - *ELF executables* (part of T1 in `01-foundations.md`). `safecc.Rv.Elf`
    writes an image (entry point and `PT_LOAD` segments) as an ELF file
    for RV32 or RV64, and states what a loader reads from a file
    (`Elf.parse`, `Image.mem`). Reading a written file gives the image
    back (`Elf.parse_write`).
    - `Emit.elfImage` builds the executable of a linked program. It has
      four segments, or more where the objects have long runs of zeros,
      which are not in the file (`chop`): the start-up code with the exit code, the stack,
      the objects with the buffers and the frames, and the code (the
      trampolines and the text). The first and the last can be executed,
      the others written.
    - No page is both writable and executable (`Emit.elfImage_wx`). The
      machine fetches its instructions from the executable segments only,
      and a step changes memory in the writable ones only
      (`EmitProof.elf_wx`, `compile_wx`): the machine has no data memory
      where the code is, so a load or store there is a fault, which a
      program that does not fail never has. `scripts/check-wx.py` reads
      the program headers of the executables the tests compile.
    - `const` objects are in the writable segment. A program that writes
      one is undefined (§6.7.3p6), so the theorems need no protection of
      it; a segment of their own would need the oracle to know which
      objects are `const`.
    - From the stack's base to the end of the code, the loaded bytes are
      those of the start state `Emit.initState`, and the entry point
      holds the start-up code (`Emit.elfImage_mem`, `elfImage_start`,
      `elfImage_entry`, `elfFile_spec`).
    - *The start-up code* (`Emit.startOf`, proved in
      `safecc.Compiler.EmitStart`). It clears the integer registers,
      sets `sp`, `gp` and `tp` as the start state has them and calls
      `main`.
      - It ends at the halt address, below the platform's memory. Its
        addresses are vacant for loads and stores in the machine
        (`Linked.startCfg`), so the program cannot read or change it.
      - `start_run`: from any registers, the machine reaches `main`
        with the registers of `Emit.initState`, memory and events
        unchanged.
      - `start_correct`: the conclusions of `emit_correct_fetch` hold
        from the start-up code, on the machine with the start-up code.
        The proof runs the prefix on the larger machine
        (`Rv.prefix_preserves` in `safecc.Rv.Start`: a machine with
        more code, which reaches a state of the smaller machine's,
        behaves as the smaller from there).
      - `toRv_start_correct` composes it with passes 1 to 9.
    - *The loaded executable* (`safecc.Compiler.EmitElfProof`). A state
      a loader makes from the image (`Loads`: at the entry point, with
      the image's bytes in memory, any registers and any memory outside
      the image) is a state `start_correct` covers (`elf_state`,
      `elf_correct`). `toRv_elf_correct` is the theorem from the C
      program to the machine loaded from the file `Emit.elfFile`
      writes.
    - *Devices that change with time* (`safecc.Compiler.Input`,
      `safecc.Rv.Timed`).
      - The compiler does not look at the platform's input oracle: the
        linked program for the platform with another oracle is the
        same code and memory (`linkProgram_withInput`,
        `startProgram_withInput`).
      - `Rv.trun` runs the machine with an oracle for each step;
        `Rv.frun_oracle` gives one oracle under which `frun` takes the
        same `n` steps.
      - The oracles for different `n` agree on the reads the shorter
        run performs (`Rv.oracle_stable`), so there is one for every
        `n` (`Rv.limit`, `Rv.frun_limit`). It is defined with the
        axiom of choice: no bound is known on the steps a run takes to
        its next device read.
      - `toRv_timed`, `toRv_start_timed`: for a C program that is safe
        for every oracle, and any oracles `J` for the steps, there is
        one oracle `I` such that the machine with `I` runs as `trun`
        with `J` does, for every number of steps, and behaves as the C
        program with `I`.
        The Sail bridge uses it for the model's clock.
    - *The exit code* (`Emit.exitInstrs`, proved in
      `safecc.Compiler.EmitExit`) follows the start-up code, where
      `main` returns to: it sets `a7` to 93, the number of Linux's
      `exit`, and executes `ecall`, with `main`'s result still in `a0`
      (C17 §5.1.2.2.3).
      - The machine has the instruction `ecall` (`Instr.ecall`) and
        stops at it: what a system call does is the execution
        environment's.
      - `Rv.elts` and `Rv.eflts` (`safecc.Rv.Exit`) are the machine in
        an environment with `exit`: a state at an `ecall` with 93 in
        `a7` is final, and the value of `a0` is the exit status. The
        halt address plays no part in them.
      - `Rv.exit_preserves`: a machine with these two instructions
        where a smaller machine halts behaves, in that environment, as
        the smaller machine does.
      - `exit_correct`, `elf_exit_correct`, and from the C program
        `toRv_elf_exit_correct`: the process a loader makes from the
        file calls `exit` exactly when the C program terminates, with
        the C program's exit status and its device accesses as the
        trace; it runs forever exactly when the C program does.
      - The environment's part is the system call: that Linux ends the
        process with the status in `a0`, of which the parent sees the
        low 8 bits.
      - On the Sail model, in machine mode, the `ecall` is the trap
        "environment call from M-mode": the bridge's
        `compiled_elf_exit` runs the model from reset to that trap,
        with 93 in `a7` and the C program's exit status in `a0`
        (`06-sail-bridge.md`).
    - The differential test runs every corpus executable under
      `qemu-riscv64` and `qemu-riscv32`, and checks its exit status.
    - Still open: the loader itself (that an operating system or
      platform puts the segments where the file says) and the system
      call `exit` in the kernel.

## Devices: the platform of an executable

The passes and the machine have devices (above); until 2026-12-13 the
compiler as one function (`Compiler.compile`) did not, and its theorem
was stated for a platform without them. Now the layout says which
devices the platform has (`Compiler.Layout`):

- **`devices`, `accepts`, `input`**: the device regions, the accesses
  they accept and what they answer reads with, as `Platform` has them.
  `compileCfg` checks that each region lies outside the memory of the
  executable: above its code, or below the page under its stack (the
  page with the exit code), and above the first page and inside the
  address space. That is the hypothesis of `toRv_elf_exit_correct`, so
  `compile_correct`, `compileChecked_correct` and the theorems of the
  safe profile hold as they were stated, for the platform `o.pf`, which
  now has the devices of the layout (`compile_platform`). They are about
  every layout, and so about every `input`: whatever the devices answer.
- **`top`** was there before: the address where the objects of static
  storage duration end. The stack lies below them, the frames and the
  code above. A machine has memory somewhere; `top` puts the executable
  there.
- **The driver**: `--device BASE:SIZE[:WIDTH]` (as often as needed) and
  `--top ADDR` for a compilation. `safecc --run` takes `--device` too,
  `--reads N` for what a read of a device is answered with, and
  `--trace` to print the accesses to devices when the program has
  ended. Without `--device` everything is as before.
- **What the theorem says for such a program**: the machine
  (`Rv.eflts`) does not fail, and its trace, the accesses to the device
  regions, is the trace of the C program; it executes the environment
  call that ends the program exactly when the C program terminates.
  What is left to the platform is what was left to Linux before: to
  load the image (`EmitProof.Loads`), and to end the program at that
  environment call. And that the hardware is the machine of the model:
  memory where the image is, devices where the layout says, and
  nothing else that the program reaches.
- **Tested on a machine without an operating system**
  (`tests/Device`, `scripts/difftest-run.sh`): the programs poll and
  write the UART of QEMU's `virt` machine. Their executables, for RV64
  and RV32, plain and with the run-time checks, run under
  `qemu-system-riscv64` and `qemu-system-riscv32` with the image loaded
  into the machine's memory (`--top 0x82000000`), and must write to the
  UART what the interpreter's trace says, and end with its status. The
  execution environment is `scripts/bare-shim.py`: twenty instructions
  that set the trap vector, jump to the entry point and, at the
  environment call, end the machine with the status. They are not
  compiled by safecc and no theorem is about them.
- **Still open**: a start-up for hardware that needs more than a loaded
  image (copying initialised data from ROM, a stack pointer the
  hardware does not set: the start-up code sets its own registers, but
  the image has to be in writable memory), interrupts, and devices in
  the safe profile (`07-safe-profile.md`, the next stage).

## Ending the program from inside a call (`exit`)

The safe profile (phase 4 of `02-decisions.md`) turns undefined behaviour
it cannot exclude statically into a trap: the program ends at once, with
a status. C has no statement for that (`_Exit` is a library function of a
hosted implementation, §7.22.4.5; how a freestanding program ends is
implementation-defined, §5.1.2.1), and it cannot be written with the
constructs the languages of the pipeline have: a program ends only when
`main` returns. So every language gets one more instruction, `exit`,
which abandons the calls in progress and ends the program as if `main`
had returned the status (§5.1.2.2.3).

- **Semantics.** In each language the state after `exit` is the final
  state a return from `main` gives: a returned value and an empty stack
  of activations. Nothing is released: the objects and frames of the
  abandoned calls stay as they are, and no simulation needs them again,
  since a final state does not step. Where a pass's relation ties the
  stack to the memory (frames in use, the frame pointer), it gets a case
  for a final state that says nothing about them.
- **Machine code** (pass 10). The status is in `a0`; the code loads the
  address at which the program ends into `t4` and jumps there. That is
  the address `main` returns to, where the start-up code calls `exit` of
  the execution environment. The address is a field of the platform
  (`Platform.halt`), so that the translation of a function knows it;
  `Emit.link` checks that it is the address it was given.
- **Order.** The instruction is added from the last language upwards, so
  that at every step all proofs hold and no pass yet produces an
  instruction the next does not take:
  1. the stack-pointer language `Stk` (passes 8b, 9 and 10). Done:
     `Stk.Instr.exit`, `AggProof` (the status has kind `word`),
     `FrameProof.sim_exit`, `EmitProof.sim_exit`.
  2. `Sel`'s instructions with the semantics of `Raw` (pass 8), `Abi`
     (pass 7), `Loc` (pass 6) and `Sel` (pass 5). Done:
     `Sel.Instr.exit t`. The status is the value of `t`, which must be
     an integer: a final state's value is compared exactly by pass 7 and
     must not be a pointer for pass 8a, and an `int` is neither undefined
     nor a pointer in a program that does not fail. Pass 7 moves the
     status to `a0` (`mv a0, t; exit a0`), and `Stack.check` rejects an
     `exit` of any other location, so pass 8 translates it to `Stk`'s
     `exit` alone. Relations with a case for the ended program:
     `StackProof.SS.halt`.
  3. `Cfg` (pass 4), `Flat` (passes 2 and 3). Done: `Cfg.Instr.exit t`
     and `Flat.Code.exit t`, whose status is the `int` in the temporary
     `t`. In the flat language `exit` is code, not a statement, so that
     a check can end the program in the middle of an expression. Pass 3
     keeps it, pass 4 makes it a node, pass 5 an instruction.
  4. The core language has no `exit`: C has no such construct, and the
     checks of the safe profile are added to flat code (see "Run-time
     checks" below), so no pass above the flat language needs one.

## Run-time checks (the checked semantics)

The first part of the safe profile's run-time checks: undefined behaviour
of integer arithmetic becomes a trap. Built: `exit` in every language
below C; `LTS.withTraps` and `FwdSim.withTraps`
(`safecc.Compiler.Behaviour`); the test instruction `arithOk` of the flat
language, its selection (`Select.arithOk`) and the proof that the selected
operations compute it (`safecc.Compiler.SelCheck`,
`SelInstrCases.sel_arithOk`); the checked semantics of the C machine, the
flat machine and the graph machine (`safecc.Compiler.Checked`); the pass
that inserts the tests (`safecc.Compiler.Harden`) and its proof
(`HardenProof.harden_sim_correct`); the proofs that passes 1, 3 and 2
keep traps (`safecc.Compiler.CheckedProof`); the front with checks
(`Pipeline.toCfgChecked_correct`); the compiler with checks and its
theorem (`Compiler.compileChecked`, `compileChecked_correct`); the driver
(`safecc --checked`, `safecc --run --checked`); and tests
(`tests/Run/trap`, and every program of `tests/Run` compiled with checks).

- **Which behaviour.** The five kinds an arithmetic operator raises
  (`DataModel.arith`, `DataModel.neg`): signed overflow (§6.5p5),
  division by zero (§6.5.5p5), a quotient that is not representable
  (§6.5.5p6), a shift count out of range (§6.5.7p3), and a left shift of
  a negative value or with a result that is not representable (§6.5.7p4).
  They arise in three places: unary minus, a binary operator, and a
  compound assignment. Every other undefined behaviour stays undefined;
  excluding it statically is the rest of the safe profile
  (`07-safe-profile.md`). A conversion from a floating type to an
  integer type that does not have the value (§6.3.1.4p1) is one of the five
  kinds in the core program that the front end gives: a call of a function
  that divides by zero there (`Elab.arithConvC`, `Front.Fp.fp_checked`, `Front.Fp.fp_checked128`).
- **The checked semantics.** A transition system with some of its faults
  made defined (`LTS.withTraps`): where a step fails and the fault is a
  trap in that state, the system moves to a final state instead. For C
  the state is one that applies an arithmetic operator, the fault one of
  the five kinds, and the final state that of `main` returning the trap
  status. Nothing else of the semantics changes, so a program without
  these faults behaves as before. Which states trap is decided from the
  state alone (`Flat.Instr.traps`): the next step applies the operator to
  integers of the kinds it expects and the operation is not defined on
  them. The trap status is 134 (`trapStatus`).
- **Where the checks are added.** In the graph language, after
  registerisation (pass 3b, `Harden`): there a compound assignment to a
  variable kept in a temporary is already an ordinary binary operator,
  and the checks do not disturb the patterns pass 3 recognises. An
  instruction that can raise one of the five kinds gets a test before
  it and a branch to two trap nodes of its own, which leave the program
  with the trap status (`exit`). (The trap nodes are not shared by the
  function: every node of a graph must have one static nesting of
  scopes for pass 8, and checks sit at different depths.) Unary minus of
  `a` is tested as `0 - a`; a compound assignment converts the old value
  first, as the instruction does. The tests use the scratch temporaries
  of pass 4, which no instruction of the function reads.
- **The test** is one new instruction of the flat language,
  `arithOk d op k a b`: `d` is 1 if `a op b` is defined in kind `k`, and
  0 otherwise. It never fails on integers of the right kinds. Pass 4
  selects machine operations for it, so the arithmetic of the check is
  proved once, on words, where the operators are selected:
  - a shift: the count is below the width (one unsigned comparison,
    which also rejects negative counts); a signed left shift also needs
    the left operand shifted right by width − 1 − count to be zero;
  - division and remainder: the divisor is not zero, and for a signed
    kind the operands are not the least value and −1;
  - signed `+`, `-`, `*` of a kind of at most half a register: the exact
    result is in the register, and is compared with its sign-extended
    low part;
  - signed `+` and `-` of a kind as wide as a register: the wrapped
    result is below the left operand exactly when the right operand is
    negative (for `-`: positive);
  - signed `*` of such a kind: the left operand is zero, or the wrapped
    product divided by it gives the right operand back and the operands
    are not −1 and the least value. (The high half of the product would
    be cheaper; that needs a new machine operation and is left for
    later.)
- **Proofs.**
  1. Passes 1, 3 and 2 keep traps: from a state related to one in which
     the source traps, the target reaches a state in which it traps, at
     the instruction for that operator (`CheckedProof.flatten_keep`,
     `reg_keep`, `cfg_keep`). With their simulations this gives
     simulations between the checked semantics (`FwdSim.withTraps`).
     Pass 3 is the one case with work: the compound assignment to a
     variable kept in a temporary has become a conversion and a binary
     operator, and the target traps at that operator. Done.
  2. Pass 3b is a simulation from the checked semantics of the graph
     language into its plain semantics: the test decides exactly whether
     the instruction traps (`HardenProof.traps_tests`). Done.
  3. From there on the proved passes apply unchanged. Passes 4 to 10
     are composed once, behind any front that produces the graphs
     (`safecc.Compiler.Back`, `Back.Front`); the plain compiler puts
     passes 1, 3 and 2 before them, the compiler with checks passes 1,
     3, 2 and 3b. Done: `compileCfg_correct`, and from it
     `compile_correct` and `compileChecked_correct`.
- **The theorem** (`compileChecked_correct`). If the C program does not
  fail in the checked semantics, the executable does not fail, and it
  terminates, diverges and produces traces exactly as the C program does
  in the checked semantics: where an arithmetic operator is undefined,
  both end with status 134 and the trace so far. The hypothesis still
  excludes every other undefined behaviour.
- **Running the checked semantics.** `Compiler.runChecked` steps the C
  machine with traps; `safecc --run --checked` prints what it gives. It
  takes the program as the compiler with checks does (`Front.forTarget`
  with `checked`).
- **64-bit integers on RV32.** Arithmetic on them is expanded by the
  front end before the compiler sees it (`Front.Wide`). For the compiler
  with checks the front end uses functions that test the operands and
  divide by zero where the operator of the core program is undefined
  (`Wide.checks`), which the checks of pass 3b then catch. That part is
  tested, as the lowering is, not proved: the theorem is about the
  lowered program.
- **Open.** The checks are not optimised: every operator that can be
  undefined is tested, also where the operands are constants or the test
  was made before.

## Order of work

1. `safecc.Compiler.Behaviour`: transition systems, behaviours, forward
   simulation, and `FwdSim.preserves`. (Done.)
2. The flat language, its semantics, and pass 1 with its simulation.
   Done: `safecc.Compiler.Flat`, `safecc.Compiler.Flatten`, and the proof
   `safecc.Compiler.FlattenProof.flatten_correct` (start-up agrees; for a
   C program that does not fail, the flattened program has the same
   behaviour). The trace-growth side condition is proved once for all
   primitive actions (`safecc.C.Events`).
3. Pass 2 (CFG): the flat language's structured statements to a
   control-flow graph. The memory layout is unchanged, so it needs no
   address oracle. Done: the graph language `safecc.Compiler.Cfg`, the
   translation `safecc.Compiler.CfgGen`, a relational specification of
   the translation with the proof that the translator meets it
   (`safecc.Compiler.CfgSpec.trStmt_spec`), the forward simulation
   (`safecc.Compiler.CfgProof.cfg_correct`), and the two passes composed
   (`safecc.Compiler.Pipeline.toCfg_correct`: for a C program that does
   not fail, its control-flow graphs have the same behaviour).
4. Pass 3 (Registerise) on the flat language. Done: the `copy` and `norm`
   instructions, the translation (`safecc.Compiler.Registerise`, tested
   on the corpus), memory erasure (`RegMem`), the commutation and
   invariant lemmas for all primitive actions (`RegAct`) and flat
   instructions (`RegProof.commQ_eval`), the forward simulation
   (`safecc.Compiler.RegCorrect.sim`, from `RegSim`, `RegStep`,
   `RegFrame`, `RegBlock` and `RegStmt`), start-up
   (`safecc.Compiler.RegStart.reg_correct`: the registerised program
   starts with the same memory and, if the flat program does not fail,
   has the same behaviour), and the three passes composed
   (`safecc.Compiler.Pipeline.toCfgReg_correct`, on every target of
   `safecc.Target.all`).
5. Allocation oracle in the source semantics (before pass 7). Done:
   `Platform.place` (`safecc.C.Placement`), checked by `Mem.fits`; live
   allocations stay separated (`Mem.Sep`, `alloc_sep`, `kill_sep`,
   `Sep.of_slots`). Passes 1–3 are unchanged: they run with the same
   oracle on both sides, and so does pass 7. Open for pass 8: "safe for
   every oracle" has to
   exclude running out of memory, since an oracle can always answer with
   an address that does not fit. The plan is to assume that the source
   has no UB under any oracle (out of memory allowed), and to prove that
   the target behaves as the source does under the oracle that the
   target's layout defines, running out of memory where it does.
6. Pass 4 (Select) on RV64. Done: the typing checks above in the C
   semantics (passes 1–3 re-proved), member addresses taken modulo the
   address space (as `Sel`'s `add` does), the language
   `safecc.Compiler.Sel`, and the translator `safecc.Compiler.Select`
   (`trProg`, with `supported` refusing 64-bit integers on RV32), tested
   on the corpus on RV64 and RV32 against the interpreter (new program
   `int_ops`). The simulation proof: the per-instruction lemma
   (`SelSim.sel_instr`), the forward simulation
   (`safecc.Compiler.SelCorrect.sim`), start-up
   (`safecc.Compiler.SelStart.sel_correct`), and the four passes composed
   (`safecc.Compiler.Pipeline.toSel_correct`, for programs `Select`
   supports). Writing the proof found four mismatches, now fixed:
   complement of `_Bool`, the kind of a compound assignment's old value,
   pointer addresses at or above `2^XLEN` in the matching relation, and
   pointer differences of objects larger than `PTRDIFF_MAX`
   (`03-semantics.md`, decisions 1 and 4).
7. Pass 5 (Allocate). Done: the location language `safecc.Compiler.Loc`
   (with the caller-saved clobber on return), liveness, the allocator,
   the validator `Allocate.check` and the translation
   (`safecc.Compiler.Allocate.trProg`), tested on the corpus on RV64 and
   RV32 against the interpreter (new program `pressure`, which spills to
   stack slots) and with unit tests of the validator
   (`safecc_tests/Allocate.lean`). The simulation proof from the
   validator's conditions (`safecc.Compiler.AllocProof.alloc_correct`),
   and the five passes composed (`safecc.Compiler.Pipeline.toLoc_correct`,
   for programs `Select` supports, when allocation succeeds).
8. Pass 6 (CallConv). Done: the semantics changes it needs (word
   operations, conditions and `switch` stuck on a non-word in `Sel`;
   returning a `missing` or `void` value fails in C; passes 4 and 5
   re-proved), the language `safecc.Compiler.Abi`, and the translator
   `safecc.Compiler.CallConv` (`trProg`, refusing calls with more than
   eight arguments), tested on the corpus on RV64 and RV32 against the
   interpreter. The simulation proof
   (`safecc.Compiler.CallConvProof.callconv_correct`, with the layout facts
   in `CallConvLayout` and the less-defined lemmas in `CallConvSim`;
   `toInt` and `toPtr` are now stuck on a non-word too), and the six
   passes composed (`safecc.Compiler.Pipeline.toAbi_correct`).
9. Pass 7 (Erase). Done: the raw-memory language `safecc.Compiler.Raw`
   (flat memory, the same oracle), tested on the corpus on RV64 and RV32
   against the interpreter. The simulation proof
   (`safecc.Compiler.Erase.erase_correct`, with the memory relation in
   `EraseRel`, the primitive actions in `EraseAct`, start-up in
   `EraseStart` and the growth of the trace in `RawGrows`), and the seven
   passes composed (`safecc.Compiler.Pipeline.toRaw_correct`).
10. Pass 8 (Stack). Done: the stack oracle `Placement.stack`, the language
   `safecc.Compiler.Stk` and the translation `safecc.Compiler.Stack` with
   its layout check, tested on the corpus on RV64 and RV32 against the
   interpreter with the stack oracle, and on a program whose exit status
   depends on addresses (`safecc_tests/Placement.lean`). The simulation
   proof (`safecc.Compiler.StackProof.stack_correct`, with the blocks of
   objects in `StackMem`, the actions in `StackAct`, the layouts in
   `StackLay` and `StackRel`, the steps in `StackStep` and `StackCall`,
   and start-up in `StackStart`), and the eight passes composed
   (`safecc.Compiler.Pipeline.toStk_correct`). Aggregates out of
   registers (`safecc.Compiler.Agg`), tested on the corpus on RV64 and
   RV32, with the simulation proof
   (`safecc.Compiler.AggProof.agg_correct`) and the passes composed
   (`safecc.Compiler.Pipeline.toAgg_correct`).
11. Pass 9 (Frame). Done: the frame instructions of `Stk` (`ldf`, `stf`,
   `Place.frame`), the translation `safecc.Compiler.Frame` with its check,
   tested on the corpus on RV64 and RV32 against the interpreter with the
   frame budget, the simulation proof
   (`safecc.Compiler.FrameProof.frame_correct`) and the nine passes
   composed (`safecc.Compiler.Pipeline.toFrame_correct`, on a platform
   that charges every call its function's frame size).
12. Pass 10 (Emit). Done, in this order:
    1. the semantics changes: the device input sees device events, with
       their bytes, and delivers `size` bytes (done);
    2. `t4` out of the allocator (done);
    3. the forward simulation with projected events (done:
       `LTS.mapEvents`, so that `FwdSim` applies unchanged);
    4. the machine model `safecc.Rv`, with unit tests (done:
       `safecc_tests/Rv.lean`);
    5. the translation, its check, linking and the assembly printer
       (done: `safecc.Compiler.Emit`, `safecc.Rv.Print`), tested on the
       corpus on RV64 and RV32 on the model against the frames pass,
       with the listings assembled by `llvm-mc`, and on a device program
       (`safecc_tests/Emit.lean`);
    6. the proof, and the ten passes composed (done):
       - the relation (`EmitRel`);
       - what straight-line code computes and where linking puts it
         (`EmitSeq`, `EmitLi`, `EmitOps`, `EmitCode`, `EmitNode`);
       - the step of every operation other than a call
         (`EmitProof.sim_nc`): registers, loads and stores, and volatile
         accesses to devices and objects (`EmitMem`), the prologue and
         the release (`EmitFrame`);
       - `jump`, `alloc`, `ldf`, `stf`, branches and jump tables
         (`EmitCtl`);
       - `copy`, in parts of at most a word between places that are equal or
         apart (`EmitCopy`);
       - a call node, which the machine stutters on, the call state (the
         `jalr` and the callee's trampoline; linking checks that
         trampolines are at nonzero multiples of 4), a `ret` node and the
         caller's resumption (`EmitCall`);
       - the end (the machine halts at `main`'s return address exactly
         when the source returns from `main`, with `a0`'s low 32 bits as
         the exit status), the
         traces, and the forward simulation assembled
         (`EmitProof.sim`, `EmitProof.emit_preserves` in `EmitThm`);
       - start-up: the machine's initial state (`Emit.initState`, with
         the code loaded in memory, which `Emit.runProgram` runs) is
         related to `main`'s call (`EmitProof.start_rel`);
       - the theorem (`EmitProof.emit_correct`: when `Emit.linkProgram`
         succeeds; `EmitProof.emit_correct_fetch` on the machine that
         fetches from memory) and the ten passes composed
         (`safecc.Compiler.Pipeline.toRv_correct`): from a C program
         that does not fail, the machine, fetching its code from memory,
         does not fail; it halts exactly
         when the program terminates, with its exit status and its
         device events as the trace; it runs forever exactly when the
         program does; and its traces are the prefixes of the program's
         device events.

       Next: the open points above. Function allocations are out of the
       access check, instructions have a proved encoding, and the
       theorem holds on a machine that fetches its read-only code from
       memory. Linked programs are written as ELF executables with
       proved start-up code; the machine loaded from the file behaves
       as the C program (`toRv_elf_correct`), and the executables run
       under QEMU. The Sail bridge remains.
