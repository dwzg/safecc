# The Sail bridge on RV32: study and plan

Status: done (2026-12-24). The study was written before any proof about
RV32; "Progress" says what became of it, and is the part to read first.

safecc's theorems speak of its own machine (`safecc.Rv`), for RV64 and
RV32. The bridge ([06-sail-bridge.md](06-sail-bridge.md)) proved that this
machine agrees with the official Sail model of RISC-V, for RV64 only. This
note asks what the same theorem for RV32 needs, and plans it.

## How the Sail model takes XLEN

- **A configuration at the time Sail runs.** `model/core/xlen.sail` has
  `type xlen : Int = config base.xlen`, with `xlen in {32, 64}`. The build
  of sail-riscv runs Sail once per configuration file
  (`rv64d_v256_e64.json`, `rv32d_v256_e32.json`, ...), and Sail writes the
  value into the types: `abbrev xlenbits := (BitVec 64)`. A generated model
  has one width. There is no Lean term in which the width is a variable.
- **So RV32 needs a second generated model.** It is the target
  `generated_lean_rv32d` of the same sources at the same commits, so no pin
  changes.
- **The two outputs are nearly the same text.** 182,781 lines for RV64 and
  182,903 for RV32. After renaming the library, 5,062 lines are on one side
  of the diff only, in 77 of the files. Many are numbers of type variables
  in comments, or the order of declarations.

### What a second model costs

| | RV64 | RV32 |
|---|---|---|
| Archive | 830 KB | 824 KB |
| Unpacked | 52 MB | 52 MB |
| Generation with Sail on this Mac, other builds running | about 10 min | under 3 min (z3's answers are kept from the first) |
| Both, from an empty build directory, a heavier load | 18 min together | |
| Memory of Sail, one sample | 0.65 GB | not measured |

- **`scripts/sail-generate.sh` runs on this Mac**, without docker: opam,
  cmake, z3, gmp and pkg-config are here; make stands in for ninja. The
  model for RV64 it generates has the committed hash (`MODEL_SHA256`), so
  the committed model is reproduced on a second platform (macOS on arm64).
  So is the committed model for RV32, from an empty build directory.
- **CI.** Building a model takes about 7 minutes on a cache miss, and the
  proofs about 3 minutes more. One job for both would double that, so RV32
  is a job of its own, with a cache of its own. The weekly job that
  regenerates the model generates both.

## What depends on the width

In the 9,600 lines of `bridge/SailBridge`, counted before the work:

| Form | Occurrences |
|---|---|
| `BitVec 64` | 173 |
| `safecc.Rv.trunc 64` | 67 |
| `(m := 64)` (extensions) | 45 |
| `2 ^ 64` | 43 |
| `decode 64` | 36 |
| `xlen = 64` | 35 |
| `BitVec.ofNat 64` | 26 |
| `asSigned 64` | 7 |

Most are the width and nothing else. Some are 64 on RV32 too: `mstatus`,
`menvcfg`, `mseccfg`, `medeleg`, `minstret`, `mtime`, `mtimecmp`, the
bounds of the PMA regions, the number of PMP entries and the size of a
cache block.

### What differs in the instructions

- **`W` instructions, `ld`, `sd`, `lwu`.** safecc has no `W` instructions
  at all. Its decoder rejects the three others at width 32
  (`LdOp.ofF3 32`, `StOp.ofF3 32`), so no step on RV32 executes them.
- **Shifts.** The model's clause for `slli`, `srli` and `srai` asks on RV32
  that bit 5 of the six-bit amount is zero. safecc's decoder checks
  `imm < X`. The amount of `sll` is the low 5 bits (`log2_xlen`), and
  safecc's `b % X`.
- **`lui`, `auipc`.** The immediate is extended from 32 bits to `XLEN`:
  the identity on RV32.
- **`mul`, `div`, `rem`.** The model computes on unbounded integers in both
  widths; the overflow case is `-2^31 / -1`.
- **Addresses.** Registers hold 32 bits, and `rs1 + imm` wraps there.
- **Physical addresses have 34 bits on RV32** (`physaddrbits_len`, for the
  34-bit addresses of `Sv32`), 64 on RV64. In machine mode the model
  extends the 32-bit address with zeros. This is the largest difference for
  the proofs: on RV64 the virtual and the physical address have the same
  type and the lemmas use one for the other.
- **8-byte accesses** do not exist: the model asserts
  `width <= xlen_bytes`. The lemmas about accesses of 1, 2, 4 or 8 bytes
  must be about 1, 2 or 4.
- **The CLINT** has 64-bit registers in both. RV32 reaches them as two
  halves, which the bridge's `Clint` already describes.

### What differs around them

- **Reset.** `mstatush`, `menvcfgh`, `mseccfgh` and `medelegh` exist on
  RV32 only, and the model reports a change to them separately. The
  registers themselves are 64 bits wide in the model on both.
- **The trap of `ecall`.** `mcause` has its interrupt bit at 31.
- **Configuration.** The two files differ in the extensions that exist at
  one width only (`Zcf`, `Sv32` against `Sv39`, pointer masking, `Svpbmt`
  and others) and in the sizes of some fields. The decoder tries `Zcf` and
  the like among the 16-bit instructions, which the bridge never reaches.
- **The compiler's side is generic.** `toRv_start_timed`, `Emit.elfFile`
  and `Elf.parse` hold for every target in `Target.all`. The bridge
  uses `t.xlen = 64` only to enter its own theorems.

## Two widths from one source

Three ways were compared.

1. **A theorem generic in the width.** Not possible as such: the two models
   are different constants with different types.
2. **A copy of the sources made by a script.** It works, but the copy has
   to be read as well as the original, or the script trusted.
3. **The same source files, elaborated twice.** Chosen.
   - `bridge/SailWidth.lean` (RV64) and `bridge/rv32/SailWidth.lean`
     define what the width decides, as macros: `XLEN` is the numeral `64`
     or `32`, `open_model` opens the model's namespace, and so on.
   - A macro is replaced before elaboration, so the statements are about
     `BitVec 64` as before, and `omega` and `decide` see numerals. An
     `abbrev XLEN : Nat` would not do: `omega` treats `2 ^ XLEN` as an
     atom.
   - `bridge/` and `bridge/rv32/` are two Lake packages with the same
     `SailBridge/*.lean`. Each has its own model and its own check of the
     axioms (`#assert_std_axioms` is in the shared root module).

A trial of the third way on RV64, before this note: the whole bridge builds
with `XLEN` and `open_model` in place of the literals, and the hash of the
type of each of its 918 constants is unchanged. So the theorem for RV64 is
the same theorem.

## Estimate

- The proofs of the decoder, the frames, the reset and the run hardly
  mention the width: a few places each.
- Real work: physical addresses of 34 bits (`Fetch`, `Vmem`, `Dev`, `Map`,
  `Prefetch`), the widths of an access (`Vmem`), and the arithmetic of
  `Mul` and `Ecall` with 63 and 31.
- The risk is in the proofs by `rfl` and `decide` that unfold the model:
  a different configuration can take another path there.
- If nothing disagrees, the final theorem is reachable. It must have the
  hypotheses of the theorem for RV64, with 32 for 64.

## Order of work

Each step builds and is useful by itself.

1. The model for RV32: scripts, archive, hash, regeneration in CI.
2. The width out of the sources: `SailWidth.lean`, RV64 unchanged.
3. The package `bridge/rv32`: the interpreter, registers, decoder, fetch
   and step.
4. The ALU instructions, jumps and branches.
5. Loads and stores, the CLINT.
6. The step for every instruction, the run, reset.
7. The compiled program and `compiled_elf_exit`.
8. CI, and the documents that say RV32 has no bridge.

A disagreement between `safecc.Rv` and the model is a finding: it is
reported, checked against the specification, and fixed on the side that is
wrong.

## Progress

**The whole bridge is proved for RV32**, up to
`SailBridge.compiled_elf_exit`, from the same sources as for RV64.
**No disagreement between `safecc.Rv` and the Sail model was found**, so
`safecc.Rv` did not change.

### The theorem

`compiled_elf_exit` in `bridge/SailBridge/Exit.lean` is one text with two
builds. In `bridge/rv32` its `XLEN` is 32 and its model is `LeanRV32D`. If
the C program with the platform's input terminates with exit status `v`,
the Sail model, reset and run by its loop with its clock ticking, reaches
the trap of the exit code's `ecall`, with 93 in `a7` and `v` in `a0`.

Its hypotheses are those for RV64, with 32 for 64:

| Hypothesis | Why |
|---|---|
| `ht`, `hsup`, `habi`, `hstk`, `hagg`, `hfr`, `hl`, `hf`, `himg` | The passes of the compiler succeed and write the file, which reads as an image |
| `hpf`, `hfb`, `hbuf`, `hfit`, `htb`, `hsb` | The layout: frames, buffers and stack have room below `2 ^ 32` |
| `h`, `hsafe` | The C program starts, and does not fail for any input |
| `hxl : t.xlen = 32` | The target is RV32 |
| `hdevs` | The platform has no devices, or the model's CLINT |
| `hlo`, `hent`, `htext`, `hhi'`, `hmain` | The image is in main memory of the model, above its devices and below `2 ^ 32` |
| `hcr : ReservationIdle` | `cancel_reservation`, which the model leaves open, leaves the state alone |
| `hp : PreReset` | What reset does not set: triggers off, no HTIF, `mseccfg.PMM` zero, hart 0 |
| `hentry`, `hld` | The loader: the reset address is the entry point, and memory holds the image |

None of them says that the two machines agree. They can be met: the
hypotheses that compute were evaluated for two programs of the corpus on
RV32, placed in `[2^31, 2^32)`, and hold. The memory map the model is
configured with satisfies `MainAt` and `ClintAt`, with main memory
`[2^31, 2^32)`: `mainAt_default` and `clintAt_default` in
`SailBridge.Witness`, for both widths.

In this theorem `prog` is the program after `Front.Wide`, which splits
64-bit integers. The next one starts from the source. As on RV64, the
loader, the handler at `mtvec`, a Linux process, and floating-point
instructions are outside.

### From the C source (`SailBridge.Source`, 2026-12-24)

`runSource_sail` joins the bridge with `safecc.Front.Sem.runSource_exit`, for
both widths. On RV32 the lowering of 64-bit integers is inside, so nothing is
left between the syntax tree of the source and the Sail model.

**Statement.** Let `runSource t path tu ly fuel d fpFuel = .ok (o, v, m')`: a
computation in which the front end and the compiler accept the file and its
`main` returns `v` by the semantics of C. Then `v` is a value of `int`, the
Sail model resets, and after some number of iterations of its loop, its clock
ticking, the hart is in the trap of the executable's call of `exit`
(`ExitCall`), with 93 in `a7` and `v` in `a0`.

| Hypothesis | Why |
|---|---|
| `ht`, `hxl` | `t` is the target of the build's width |
| `h` | `runSource` gives the executable and the value. All that is assumed about the compiler and the program |
| `himg` | The file reads as an ELF image |
| `hld : Loaded img σ` | The loader, which is outside the model: the image's bytes are in memory, and the reset address is its entry point. The rest of the memory and all integer registers are arbitrary |
| `hin : InMainMemory img R` | The image lies in main memory of the model's PMA regions, above its devices |
| `hdevs : BoardDevices ly R` | The layout has no devices, or the model's CLINT |
| `hcr : ReservationIdle` | `cancel_reservation`, which the model leaves open, changes no state |
| `hp : PreReset σ` | What reset does not set: triggers off, no HTIF, no pointer masking, hart 0 |

- `runSource_sail_run` is the whole run: after every number of steps the
  model agrees with safecc's machine of the executable on `pc`, registers and
  memory, and is still in the configuration `MConfig`. That machine never
  fails, has the one result `v` and the program's trace, and does not run
  forever.
- `compile_sail` is the same for a core program and `compile`, with every
  behaviour of the program: divergence, and traces of device accesses.
- **Memory.** The default layout puts objects below `2^31`, outside the
  model's main memory. The layout must ask for another place: `--top
  0x84000000` on the command line.

**Devices.** The run theorems now also say what the program does to the
CLINT: `msip` and `mtimecmp` hold what the device accesses of the run leave
(`ClintWrites`; `mtime` moves with the clock).
- The surface semantics has no devices. `runSource` gives no value for a
  program that accesses a device register: `lunit` rejects a constant address
  cast to a pointer to a volatile type, and an access through another address
  that belongs to no object is undefined. So `runSource_sail` with the CLINT
  says of a program that `runSource` accepts that it runs beside the CLINT.
- That its trace `deviceEvents o.pf m'.events.reverse` is always empty is
  argued ([10-volatile.md](10-volatile.md)), not proved. The theorem has the
  trace, so it does not depend on it.
- A program that does access the CLINT is covered from the core language on,
  by `compile_sail`.

**It is not vacuous** (`SailBridge.Witness`, both widths): `loop_exits` (a
loop; 42) and `big_exits` (a 64-bit object converted to `int`, lowered on
RV32; 3).
- The kernel runs `runSource`, the ELF reader and the check that the image is
  in `[2^31, 2^32)` (`decide +kernel`).
- The state of the model is made from any state by loading the image and
  setting the registers of `PreReset` (`board`).
- `ReservationIdle` stays a hypothesis, as the model does not define the
  function.
- By evaluation only (`#guard`): that the syntax trees are those of the C
  texts, and `runSource` for two larger programs. One is a loop over an array
  through a pointer and a call, for which the kernel takes 8 GB of memory; the
  other has arithmetic on 64-bit integers, whose helper functions it takes
  minutes to compile.

### How the width is handled

- **Shared sources.** `SailWidth.lean` defines 16 macros and the name of the
  model's namespace. Everything else is in the shared files.
- **Physical addresses.** Lemmas about the physical side are about
  `BitVec PLEN`. `pbits% a` is the physical address of `a`: `a` on RV64, `a`
  extended to 34 bits on RV32.
- **Hypotheses only RV32 needs** are written `on_rv32% p`, which is `True`
  on RV64: that a load is not `ld` or `lwu`, a store not `sd`, a shift
  amount below 32. safecc's decoder gives them (`decode_load_32`,
  `decode_store_32`, `decode_shift_amount`), so no step theorem has them.
- **The CLINT on RV32** accepts accesses of 4 bytes only
  (`Clint.accepts`), as RV32 has no 8-byte loads and stores.
- **RV64 has not changed.** The types of the bridge's 918 constants for
  RV64 were compared by hash before and after. Seven lemmas have a new
  hypothesis `True` (`ld_backwards`, `st_backwards`, `run_decode_load`,
  `run_decode_store`, `run_decode_shiftiop`, `shamt6_toNat`,
  `shift_value`). All others, among them every step theorem and every
  theorem about runs and programs, are the same.

### What the study got wrong

- The estimate was too high. The proofs that unfold the model (`rfl`,
  `decide`, `sail_eval`) went through nearly unchanged; so did reset.
- `Smmpm` (pointer masking) does not exist on RV32, so the hypothesis on
  `mseccfg.PMM` is not needed there. It stays, to keep one statement.

### Times

Measured on the 8-core Mac of the project, with other builds running:

| | RV64 | RV32 |
|---|---|---|
| Building the model | about 7 min | under 12 min (another build of the bridge ran beside it) |
| Largest process while building it | not measured | 2.0 GB |
| Proofs of the bridge, all | 3 min 46 s | 3 min 47 s |

In CI each width is a job of its own with its own caches, so the time to a
result stays that of one width (about 7 minutes for the model on a cache
miss, then the proofs); the machine time doubles. The weekly regeneration
generates both models in one job.

Since the theorem from the source (2026-12-24) the bridge imports safecc's
front end, so the bridge's jobs build most of safecc too; both keep it in
their caches. The witnesses take about 20 seconds and 4 GB of memory for each
width.

### What is left

- The parser and the preprocessor, before the syntax tree `runSource` takes.
- Programs with device registers in the surface semantics (steps 5 to 8 of
  [10-volatile.md](10-volatile.md)).
- The open points of [06-sail-bridge.md](06-sail-bridge.md), which are the
  same for both widths.
