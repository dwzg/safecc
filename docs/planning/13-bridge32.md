# The Sail bridge on RV32: study and plan

Status: study (2026-12-24), written before any proof about RV32. The
sections "Order of work" and "Progress" are kept up to date.

safecc's theorems speak of its own machine (`safecc.Rv`), for RV64 and
RV32. The bridge ([06-sail-bridge.md](06-sail-bridge.md)) proves that this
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
| Memory of Sail, one sample | 0.65 GB | not measured |

- **`scripts/sail-generate.sh` runs on this Mac**, without docker: opam,
  cmake, z3, gmp and pkg-config are here; make stands in for ninja. The
  model for RV64 it generates has the committed hash (`MODEL_SHA256`), so
  the committed model is reproduced on a second platform (macOS on arm64).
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

Nothing is proved about RV32 yet.
