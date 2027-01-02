# The Sail bridge

Status: done for both targets.

**RV32 (2026-12-24).** The same proofs hold for RV32: `bridge/rv32` builds
the sources of `bridge/SailBridge` against the model for RV32. This note
describes them for RV64, where 64 is `XLEN`;
[13-bridge32.md](13-bridge32.md) says what differs, and describes
`SailBridge.Source`: the theorem from the C source to the Sail model
(`runSource_sail`).

Status: started (2026-12-12). The generated model is committed as an
archive, checked against Sail in CI, and
the bridge package has its first instruction at the level of `execute`.
This note records how the Lean output of the Sail RISC-V model is built
with our toolchain, what it contains that matters for trust, and the plan
for the milestone that proves our machine model (`safecc.Rv`) agrees
with it.

## What was built

The first experiment (2026-12-11) took these steps by hand.
`scripts/sail-generate.sh` now takes them for RV64, at the versions pinned
in `bridge/sail.env` (see "In the repository" below).

1. **Sail from source.**
   - Commit `9bd2f40` of `rems-project/sail` (2026-12-11). It reports
     itself as `Sail 0.20.3 (sail2 @ 9bd2f40)`; the Lean output of
     sail-riscv needs this development version, not the 0.20.3 release.
   - OCaml 5.3.0 through opam 2.1.5, with z3, `libgmp-dev` and
     `pkg-config` from Ubuntu. Then `opam install --deps-only .` and
     `make install` in the Sail checkout. cvc4 was not needed for the
     Lean output.
2. **The Lean model** from `riscv/sail-riscv`, commit `f352d8b`
   (2026-12-11):
   ```
   cmake -S . -B build -G Ninja -DDOWNLOAD_CPP_DEPENDENCIES=FALSE
   cmake --build build --target generated_lean_rv64d
   cmake --build build --target generated_lean_rv32d
   cmake --build build --target generated_lean_executable_rv64d
   ```
   Each target takes about 6 minutes and writes a Lake package under
   `build/model/`.
3. **Our toolchain.**
   - Each package pins Lean v4.34.1 and requires the support library
     `rems-project/lean-sail` at tag `v10` (commit `e4745c8`), which also
     pins v4.34.1.
   - We set `lean-toolchain` to v4.36.0 in a checkout of lean-sail `v10`
     and in each model, pointed the model's `Sail` requirement at that
     checkout (`path = ...`), and ran `lake update` and `lake build`.

## Results

| Package | Lines of Lean | Build on v4.36.0 (4 cores) | Errors |
|---|---|---|---|
| lean-sail `v10` | 1,690 | 9 s | 0 |
| RV64D | 182,789 | 392 s (381 jobs) | 0 |
| RV32D | 182,886 | 409 s (381 jobs) | 0 |
| RV64D, executable variant | about the same | 392 s | 0 |

- **Builds.** Everything builds on v4.36.0 without a change. The only
  diagnostic is one warning, an unused `termination_by` in `Vmem.lean`.
- **Largest file.** `InstsEnd.lean` (75,000 lines, the `execute`
  functions) takes 175 s alone.
- **Lean versions.** The mismatch noted earlier (v4.29.0) was the pin of
  sail-riscv's `lean_emulator`, not of the model. The model targets
  v4.34.1, which is close enough.

## Trust

The model cannot live under `safecc/`: the lint bans `axiom`, `Float`,
`partial` and `IO` there.
- **Default variant.**
  - `RiscvExtras.lean` declares 75 `axiom`s as uninterpreted functions:
    - the floating-point operations;
    - the load reservations;
    - terminal reads and writes;
    - random bits;
    - the switch for experimental extensions.
  - `#print axioms` lists all of them for the whole step `try_step`.
  - The integer instruction families need few of them. For example, the
    `execute` of the family that holds `ITYPE` needs none beyond `propext`
    and `Quot.sound`. The decoder `ext_decode` also needs
    `sys_enable_experimental_extensions`.
- **Executable variant.**
  - `RiscvExtrasExecutable.lean` defines the same names: as `panic`
    (logically `default`), or as `false`.
  - `try_step`, `ext_decode` and every `execute` depend only on `propext`,
    `Classical.choice` and `Quot.sound`.
  - Its stubs give floating point a meaning RISC-V does not have, so a
    bridge built on it must not state anything about floating-point
    instructions.
- **Elsewhere.**
  - `FakeReal.lean` defines `real` as `Float`.
  - lean-sail has one `partial` function, the elaborator of its
    `match_bv` syntax. It is meta-level code, not part of the model.
  - lean-sail's runner uses `IO`.
- **Rule for the bridge.**
  - The bridge is a separate Lake package outside `safecc/`.
  - Each of its theorems must depend only on the three standard axioms.
    `#assert_std_axioms` checks each one, and a self-test checks that it
    rejects `sorry` and `native_decide`.
  - The platform stubs: `scripts/sail-model.sh` rewrites each `axiom` of
    the generated `RiscvExtras.lean` to a `noncomputable def` whose value
    is `Classical.ofNonempty`. The stubs then stay unspecified, as the
    axioms leave them, but with no new axiom. With them, the whole step
    `try_step` depends only on the standard three.

## Shape of the model

- **Effects.**
  - An instruction is a program in a free monad (`PreSailM`) over the
    effects of lean-sail's `ArchSem` interface: register reads and writes,
    memory reads and writes, barriers, exceptions and others.
  - lean-sail's sequential interpreter, which uses `Std` hash maps, is
    only one interpretation.
  - The bridge can interpret the effects directly against the state of
    `safecc.Rv`.
- **Instruction meanings** are short and read like the specification. For
  example, `ADDI` writes `rX_bits rs1 + sign_extend imm` with `wX_bits`.
- **The whole step** (`try_step`) also covers:
  - privilege modes and interrupts;
  - PMP and PMA checks;
  - address translation;
  - compressed and misaligned fetch;
  - the platform configuration (`PlatformConfig.lean`, 12,000 lines).

## In the repository

- **`bridge/sail.env`** pins the commits of Sail, sail-riscv and
  lean-sail, the OCaml version, and `MODEL_SHA256`, the hash of the
  committed model's files.
- **`bridge/model/Lean_RV64D.tar.gz`** (830 KB; 52 MB unpacked) is the
  model for RV64 exactly as Sail writes it (`Lean_RV32D.tar.gz` is the one
  for RV32), with the licences of sail-riscv and
  Sail. lean-sail has no licence file, so it is fetched, not stored.
- **`scripts/sail-generate.sh`** builds Sail with opam unless the pinned
  Sail is on `PATH`, and generates the model. `--check` fails unless the
  result has hash `MODEL_SHA256`; `--update` replaces the archive and the
  hash.
- **`scripts/sail-model.sh`** checks the archive against `MODEL_SHA256`,
  unpacks it to `bridge/.model` (not tracked), fetches lean-sail, and
  applies our toolchain and our stubs. A stamp file makes it a no-op when
  nothing changed. It needs no opam.
- **`bridge/`** is a Lake package that requires safecc and the model.
  - `SailBridge.Interp`: `run` interprets the model's effects on a bridge
    state `SState`, which keeps `x1`–`x31` by number. `run_bind`: `run` is
    a monad morphism.
  - `SailBridge.Regs`: `rX_bits` and `wX_bits` are `getX` and `setX`.
    `RegsAgree` relates the registers to those of `safecc.Rv.State`.
  - `SailBridge.Interp` also interprets memory reads and writes (on
    `SState.mem`, little-endian), ignores the announcement of a write's
    address, and interprets Sail's early-return monad `SailME` (`runE`).
  - `SailBridge.Eval`: symbolic evaluation of model programs. `sail_eval`
    splits a program at its effects and reduces known conditions;
    `reduceRunReg` evaluates register reads and writes, `reduceGroundBEq`
    comparisons of enumeration constants, and `run_forIn_yield` Sail
    loops whose iterations change nothing.
  - `SailBridge.Fetch`: `run_fetch`, the model's instruction fetch in
    machine mode with PMP off, at a 4-aligned `PC` in executable RAM:
    it reads the word from `SState.mem` and changes nothing. It goes
    through address translation, the PMA and PMP checks (a loop over the
    16 PMP entries) and the device test; each step is a lemma that checks
    in about a second.
  - `SailBridge.Extensions`: the extension checks the decoder makes
    (`Zihintpause`, `Zicfilp`) read registers only and leave the state
    alone.
  - `SailBridge.Decode`: decoder tests as arithmetic on the word
    (`beq_toNat`, `sail_extract_toNat`), and the decoder of the register
    fields.
  - `SailBridge.Chain`: the decoder as a chain of clauses.
    - `encdec_backwards` is one definition of 28.8k lines that tries the
      model's encodings in turn, each nested in the `none` branch of the
      one before. Rewriting that term costs its size at every step: the
      first decoder proof took 60 seconds for the ninth clause.
    - `peel_decoder 42` defines the first 42 clauses (`decTry0` …
      `decTry41`, which cover RV64IM) and the decoder from each clause on
      (`decRest0` … `decRest42`), and `encdec_backwards_eq` proves by
      `rfl` that `decRest0` is the decoder. The split and its proof take
      about a second.
  - `SailBridge.Clauses`: `decTry k_none` for each clause: it fails on a
    word that differs from its encoding in a fixed field (opcode,
    `funct3`, `funct7`). `dec_skip` reads the clause's number from the
    goal and steps over it, with `omega` proving the difference. All 42
    lemmas check in 2 seconds.
  - `SailBridge.OpImm`: the six `ITYPE` instructions (`addi`, `slti`,
    `sltiu`, `xori`, `ori`, `andi`) and the three shifts by an immediate
    (`slli`, `srli`, `srai`; `SHIFTIOP`).
    - `run_execute_itype` computes Sail's `execute`, and `itype_agrees`
      proves it writes what safecc's `IOp.eval` computes.
    - `run_decode_itype`: Sail's `ext_decode`, on a word with the
      `OP-IMM` opcode and a `funct3` other than the shifts', gives the
      `ITYPE` instruction with the word's fields. `decode_itype`: a word
      safecc's `decode` reads as one of the six is such a word.
    - The decode proof takes about a second: six `dec_skip` and one
      clause evaluated.
    - `try_step_itype`, `try_step_shift`: the whole step agrees with
      safecc's `fstep`.
  - `SailBridge.State`: reading a state after writes. Simplification
    procedures reduce `(σ.write r v).read r'`, reads through `setX`, and
    the memory and integer registers after a write to another register.
  - `SailBridge.Frame`: `ReadOnly m` (runs and changes nothing) and
    `Frame ws m` (changes only the registers `ws`), proved by the tactics
    `read_only` and `frame` from the structure of the program. These
    handle functions such as `update_mip`, whose result does not matter
    but whose case splits would multiply (a brute-force split timed out).
  - `SailBridge.Step`: the whole step, independent of the instruction.
    - `MConfig`: the configuration (one active hart in machine mode,
      `mstatus.MIE` clear, all triggers disabled, no landing pad
      expected, every PMP entry off (`PmpOff`), no HTIF, `misa.M` set,
      `mseccfg.MLPE` clear so that landing pads (`Zicfilp`) are off,
      `mstatus.MPRV` clear and `mseccfg.PMM` zero so that loads and
      stores run at the hart's privilege without pointer masking,
      hart number 0, which places the hart's registers in the CLINT, and
      a trap vector `mtvec` whose mode is not a reserved one). It is
      what reset establishes: `mie`, `mip` and `mideleg` are not
      constrained, as the model leaves them undefined, and the PMP
      configuration need not be zero.
    - `run_hart_active_retire`: the step's core (pending triggers and
      interrupts, fetch, decode, the landing-pad check, execute), given
      what the decoder and `execute` do with the word.
    - `run_try_step_retire`: the whole of `try_step` (`mip`, `minstret`,
      icount triggers, the program counter, trigger updates) returns
      `false`. The instruction executes in the state `σ.pre pc v b`, and
      the step ends in `SState.post` of the result: `nextPC` moved to
      `PC`, `minstret` counted.
    - `Agree`: a safecc state and a model state agree on the integer
      registers, `PC` and memory.
    - `try_step_setX`: the step of any instruction that writes one
      register and falls through. Given that the model decodes the word
      as `instr`, that `execute instr` is `setX k (val σ)`, and that this
      keeps the registers in agreement with safecc's `s.set rd v`: from
      states that agree, Sail's `try_step` and safecc's `fstep` reach
      states that agree, and `MConfig` holds again. The theorems per
      instruction below are instances.
    - `try_step_exec`: the general form, for instructions that also
      change `nextPC`. The instruction executes in a state that satisfies
      `ExecIn` (the configuration, the registers of `s`, `PC` still the
      instruction's address, `nextPC` the next one) and must reach one
      that satisfies `ExecOut` for safecc's next state. `ExecOut.fall`,
      `ExecOut.jump` and `ExecOut.jump_link` are the outcomes of jumps
      and branches.
  - `SailBridge.Op`: the ten base register-register instructions
    (`RTYPE`: `add`, `sub`, `sll`, `slt`, `sltu`, `xor`, `srl`, `sra`,
    `or`, `and`): `run_decode_rtype`, `run_execute_rtype`, `rtype_value`,
    `try_step_rtype`. `add x0, x0, x2` to `add x0, x0, x5` are the `NTL`
    hints of `Zihintntl`: the model decodes them as `NTL`, which does
    nothing, as does safecc's `add` to `x0` (`run_decode_ntl`).
  - `SailBridge.Mul`: `mul`, `div`, `divu`, `rem`, `remu`.
    - The decoder clauses ask whether the `M` extension is enabled;
      `MConfig.misaM` answers.
    - Sail computes on unbounded integers and truncates. `mul_value`,
      `div_value` and `rem_value` prove the results are safecc's
      `ROp.eval`, including division by zero and the signed overflow
      (`tdiv_overflow`).
    - `try_step_op`: the step agrees for every register-register
      instruction safecc decodes.
  - `SailBridge.Utype`: `lui` and `auipc`. `auipc` reads `PC`, which is
    still the instruction's address while it executes. `auipc` with `rd`
    zero has the encoding of the landing pad `LPAD`; with `Zicfilp` off
    the model reads it as `auipc`.
  - `SailBridge.Jump`: `jal`, `jalr` and the six branches, through
    `try_step_exec`.
    - The model's `jump_to` traps on a target that is not 4-aligned;
      safecc's `jumpTo` faults there. The step theorems assume `fstep`
      succeeds, so they never meet that case.
    - `jalImm_toNat`, `btypeImm_toNat`: the offsets Sail assembles from
      the word's bits are safecc's `jImm` and `bImm`.
    - `jalr` runs `update_elp_state`, which does nothing with `Zicfilp`
      off.
  - `SailBridge.Vmem`: the model's `vmem_read` for a load and
    `vmem_write` for a store.
    - Assumptions: the access is 1, 2, 4 or 8 bytes, in a readable
      (load) or writable (store) PMA region above the model's devices,
      and does not wrap around the address space; and it is aligned, or
      the region raises no exception for a misaligned load or store.
    - Then the access information is machine mode without pointer
      masking, no trigger matches, the access is not split at a page
      boundary (the model does that only with address translation on),
      translation is the identity, the PMA and PMP checks pass, and the
      read returns the bridge memory's bytes (`run_vmem_read_load`).
    - A misaligned access that leaves the region's atomicity granule is
      split into 2, 4 or 8 equal parts (`run_split_misaligned` lists the
      seven shapes). The model reads or writes the parts in a loop;
      `runE_untilFuelM` turns the loop into an iterated function, which
      is unrolled. `MemBits` (for a read) and `MemWritten` (for a write)
      say what the parts done so far amount to, so that every shape
      ends in the same bytes.
    - A store announces its address, which `run` ignores, and then
      replaces the bytes (`SState.writeMem`, `run_vmem_write_store`).
      The model converts the value to a vector of bytes and back;
      `to_bytes_le_1` to `to_bytes_le_8` show that this is the identity.
    - The split at a page boundary has conditions on a platform
      constant in the types of its terms; the simproc `reduceIteClosed`
      evaluates them.
  - `SailBridge.Load`: the seven loads, through `try_step_exec`.
    - `try_step_load` assumes the address is outside safecc's device
      regions and satisfies the assumptions of `SailBridge.Vmem`.
    - `extend_value_toNat`: the model's sign or zero extension is
      safecc's `LdOp.extend`.
    - `try_step_load_dev`: a load from a register of the CLINT (see
      `SailBridge.Dev` below). safecc's machine takes the value from
      the platform's input and records a read event; the model reads
      the register.
  - `SailBridge.Store`: the four stores, through `try_step_exec`.
    - `try_step_store` has the assumptions of `try_step_load`, with a
      writable region.
    - safecc faults on a store to a read-only byte (`romStore`); the
      theorem assumes `fstep` succeeds, so it never meets that case. The
      model would write there unless the PMA region forbids it: the
      correspondence between `Config.rom` and the PMA regions belongs to
      the statement about whole programs.
    - `try_step_store_dev`: a store to a register of the CLINT. The
      machine records a write event; the model changes the register.
  - `SailBridge.Clint`: the model's CLINT as a device of safecc's
    platforms.
    - `Clint` is the state of `msip`, `mtimecmp` and `mtime` for hart
      0. `Clint.accepts` lists the accesses the model implements: 4 or
      8 bytes at a register, 4 bytes at the high half of `mtimecmp` or
      `mtime`. `Clint.read` and `Clint.write` say what they do (a write
      to `msip` sets bit 0 only).
    - `Clint.run c0 evs` is the state after the device events `evs`
      from `c0`; `Clint.input c0` is the read function of a platform
      whose device starts in `c0` (`Platform.input`).
    - `ClintDev pf`: the platform `pf` has the CLINT's region as its
      only device region and accepts what the CLINT accepts.
      `IsClint c0 pf` adds that it reads what the CLINT returns, from
      the registers `c0`. `Clint.platform` builds one.
    - `ClintStep s s' c c'`: the CLINT `c'` after a step of the machine
      is `c` after the device events the step added. Every step
      theorem concludes it; the step theorems themselves do not fix
      what the platform's input is.
  - `SailBridge.Dev`: the model's path for an access to the CLINT.
    - `mem_read` and `mem_write_value` ask whether the address is a
      device's (`is_mmio_readable`, `is_mmio_writable`) and hand the
      access to `clint_load` and `clint_store`, which are `Clint.read`
      and `Clint.write` (`run_clint_load`, `run_clint_store`).
    - Every access the CLINT accepts is aligned, so the model never
      splits it. The PMA region that holds it must be readable (load)
      or writable (store); PMP is off.
    - `run_vmem_read_clint`, `run_vmem_write_clint`: the whole access
      of a load or store. `run_vmem_read_of` and `run_vmem_write_of`
      (`SailBridge.Vmem`) are the part shared with RAM.
    - Not covered: the model's other devices (the signature device at
      `0xC000000` and HTIF, which `MConfig` turns off).
    - `tick_clock` advances `mtime` between steps, outside `try_step`.
      `SailBridge.Run` iterates `try_step` alone, so there `mtime`
      changes only when the program writes it; `SailBridge.Clock` has
      the run with the ticks.
  - `SailBridge.Prefetch`: the prefetch hints.
    - The model decodes `ori` with `rd` zero and immediate bits 4–0
      equal to 0, 1 or 3 as `ZICBOP` (`Zicbop` is enabled); safecc
      decodes `ori` to `x0`, which writes nothing.
    - The hint computes the address of a cache block and runs a load's
      translation and access checks on it, ignoring the result. In
      `MConfig` this changes no state (`run_execute_zicbop`). The block
      address is aligned, which the model's PMA check requires of a
      cache access (it reports an internal error otherwise).
    - `try_step_itype` now covers every encoding of the six operations.
  - `SailBridge.Agree`: `try_step_agree`, one theorem for every
    instruction safecc decodes. A load or store adds `DataOk`, one of
    two cases. Memory (`AccessOk`): its bytes are outside safecc's
    device regions and in a readable or writable PMA region above the
    model's devices, the access does not wrap around the address space,
    and it is aligned, or the region permits misaligned accesses. The CLINT (`DevOk`): the
    access is a device access of safecc's platform that the CLINT
    accepts, and its PMA region is readable or writable; for a load,
    the platform's input answers the read with the value of the
    model's register.
  - `SailBridge.Run`: `frun_agree`, the step theorem iterated.
    - `sailRun` steps the model as safecc's `frun` steps its machine:
      until `pc` is the address `main` returns to, at most `n` times.
    - If `frun` reaches `s'`, the model reaches a state that agrees
      with `s'`. `AgreeDev c0 s σ` is the agreement with the device:
      `Agree s σ`, and the model's CLINT registers are `c0.run` of the
      machine's events.
    - `CodeOk` is about the layout alone: safecc's read-only memory
      (`Config.rom`), the only memory its machine fetches from, is above
      the model's devices and in executable regions.
    - `RunOk` collects `DataOk` along safecc's run, for the steps that
      `fstep` takes without a fault.
    - `RunOk.of_memOk`: `RunOk` holds for every run when safecc's memory
      is memory of the model and its device the model's CLINT (`MemOk`:
      an access that safecc's machine performs without a fault
      satisfies `AccessOk` or `DevOk`) and the platform's input is the
      CLINT's (`InputOk`). safecc's machine faults on an access to a
      vacant address, so a step it takes accesses a device register or
      no vacant address (`DataOk.of_memOk`, for one step). Where that
      machine is the strict one (`Rv.Config.aligned`), it faults on a
      misaligned access too, so the step's access is aligned.
  - `SailBridge.Map`: `CodeOk` and `MemOk` from the two memory maps.
    - `MainAt R lo hi`: `[lo, hi)` is main memory in the PMA regions
      `R` (readable, writable and executable). `MisalignedAt R lo hi`:
      its regions permit misaligned accesses, which only a machine of
      safecc that performs them needs. The program that `compile` gives
      makes none, so `compile_sail` and `runSource_sail` do not ask for
      it, and the board of `SailBridge.Witness` raises an exception for
      every misaligned access. `MainAt.head` and `MainAt.cons` find it in a list of
      regions; `range_subset_in` and `range_subset_out` are the model's
      modular range test in terms of numbers.
    - `ClintAt R`: every access the CLINT accepts matches a readable
      and writable region of `R` (`ClintAt.head`, `ClintAt.cons`).
    - `DevicesAt pf R`: safecc's device regions are devices of the
      model. The platform has no device regions, or its device region
      is the CLINT's (`ClintDev pf`) and `ClintAt R` holds.
      `DevicesOk c0 pf R` adds the input (`IsClint c0 pf`).
    - `memOk_of_main`, `codeOk_of_main`: when every address outside
      `[lo, hi)` is vacant in safecc's machine, its code is inside,
      its device regions are devices of the model (`DevicesAt`) and
      `lo` is above the model's devices.
    - `frun_agree_main` and `reset_frun_agree_main` (in
      `SailBridge.Reset`): the run theorems with these assumptions in
      place of `CodeOk` and `RunOk`.
  - `SailBridge.Compiled`: `compiled_agree`, the compiler's theorem
    (`safecc.Compiler.Pipeline.toRv_correct`) and `frun_agree_main`
    joined: a compiled program runs on the Sail model as on safecc's
    machine. `compiled_reset_agree` is the same from the model's reset,
    with the compiler's theorem for the start-up code
    (`toRv_start_correct`): the model's state before `reset ()` has the
    program and its start-up code in memory and the reset address at
    the start-up code; `ofSail` is safecc's machine state for it.
    `compiled_elf_agree` states it for the executable: the model's
    memory holds the bytes of the ELF file's segments, and its reset
    address is the file's entry point. All three hold for a platform
    without device regions and for one whose device is the CLINT
    (`DevicesOk`); from reset, the CLINT starts in the state the model
    has before the reset (`clintOf σ`).
  - `SailBridge.Ecall`: the model's step at an `ecall`, where safecc's
    machine stops.
    - `try_step_ecall`: from states that agree, in `MConfig`, with the
      word of `ecall` at `PC`, `try_step` takes the trap "environment
      call from M-mode" (`EnvCall`). The integer registers (with them
      `a7` and `a0`), the memory, the PMA regions and the CLINT are
      unchanged; `mcause` is 11, `mepc` the address of the `ecall`,
      `mtval` zero; `mstatus` has `MIE` clear and `MPP` machine mode;
      `PC` is the base of `mtvec` (`trapBase`).
    - The trap handler is evaluated to the exact state it leaves
      (`SState.trap`, `run_exception_handler_ecall`): it also clears
      `mstatus.MPELP`, `MPV` and `GVA`, `mtval2`, `mtinst` and
      `tcontrol.mte`. With every trigger disabled the trigger loops do
      nothing, an exception in machine mode is not delegated
      (`run_exception_delegatee_M`), and the model has no `Smdbltrp`.
    - `MConfig.tvec` is what makes the trap defined: with a reserved
      mode in `mtvec` the model stops with an internal error. Reset
      sets the mode to direct (`run_reset_tvecs`).
    - What the handler at `mtvec` does with the call is the execution
      environment's, as on safecc's side (`safecc.Rv.Exit`).
  - `SailBridge.Exit`: the model run through a compiled program's exit
    code, which safecc's machine of `Linked.startCfg` halts in front
    of.
    - `exit_code_trap`: from states that agree, with the bytes of
      `addi a7, x0, 93` and `ecall` at `PC` in main memory, two more
      iterations of the model's loop (ticks included) end in the trap
      of the `ecall` (`ExitCall`): machine mode, `PC` at the base of
      `mtvec`, `mcause` 11, `mepc` the address of the `ecall`, 93 in
      `a7`, and the exit status in `a0`.
    - `compiled_elf_exit`: the conclusions of `compiled_elf_clock`,
      and for the same input: if the C program terminates with exit
      status `v`, the model, from reset, is after some number of
      iterations of its loop (`sailAt`) in that trap with `v` in `a0`.
    - The exit code is still in memory when `main` returns: its
      addresses are vacant for the compiled program, and a run leaves
      vacant bytes alone (`safecc.Rv.frun_vacant`).
    - What remains the execution environment's is the handler at
      `mtvec`: that it ends the program with the status in `a0`.
  - `SailBridge.Clock`: the same with the model's clock ticking.
    - The model's `loop` calls `tick_clock` every `plat_insns_per_tick`
      iterations; it adds one to `mtime` (`run_tick_clock`,
      `SState.tick_clint`) and keeps the agreement and `MConfig`
      (`Agree.tick`, `MConfig.tick`). With `mstatus.MIE` clear the timer
      interrupt it may make pending is not taken.
    - `loop` calls `try_step` with `exit_wait` set, which matters for a
      waiting hart only (`run_try_step_wait`).
    - `sailLoop` is the body of `loop` iterated, at most `n` times and
      until `PC` is the halt address. It leaves out the test of
      `htif_done` (HTIF is off in `MConfig`), `cycle_count ()` and the
      printing.
    - A clock is not a function of the program's device events, so the
      platform's input cannot describe it directly. safecc's machine
      runs with an input for each step (`safecc.Rv.trun`); at step `k`
      it is what the model's CLINT holds after `k` iterations
      (`clockInput`). `trun_agree`: that run and the model's loop end
      in states that agree.
    - `compiled_reset_clock`, `compiled_elf_clock`: there is one input
      `I` of the platform (`safecc.Rv.limit`) such that, for every `n`,
      safecc's machine with `I` takes `n` steps as the run above does
      and the model's loop reaches a state that agrees, and the machine
      with `I` behaves as the C program with `I` (`toRv_start_timed`).
      The C program is assumed safe for every input. The input does
      not depend on `n`, so a program that does not halt runs on the
      model, clock included, as one execution of the C program does.
  - `SailBridge.Ends`: `Ends m σ Q`, the program `m` run in `σ` ends in
    a state that satisfies `Q`, with rules that follow the program and
    a tactic (`ends_walk`) that applies them. It is for long programs
    whose exact final state does not matter. The state becomes a chain
    of register writes; reads of it are rewritten with lemmas
    (`read_write_same`, `read_write_ne`), because reads reduced by
    definition made the kernel unfold the whole chain.
  - `SailBridge.Reset`: `run_reset`, the model's `reset ()` establishes
    `MConfig`, sets `PC` to the reset address, and keeps the integer
    registers, the memory, the PMA regions and the CLINT's registers.
    - Reset writes some sixty registers. For most of the functions it
      calls only a frame is proved (which registers they may write);
      `reset_pmp` (a loop that turns every PMP entry off), the
      update of `mseccfg` (which must keep `PMM`) and `reset_tvecs`
      (which sets the trap vectors' mode to direct) get lemmas of
      their own.
    - `PreReset`: what `MConfig` needs and reset does not touch
      (triggers disabled, no trigger written, no HTIF, `mseccfg.PMM`
      zero, hart number 0). The values `sail_model_init` assigns
      satisfy the first four (`preReset_init`); the model never writes
      `mhartid`, which is the platform's choice.
    - `ReservationIdle`: an assumption. `reset` calls the extern
      `cancel_reservation`, which the model leaves uninterpreted; the
      theorems assume that it runs and leaves the model's state alone.
      It is a hypothesis of the theorems, not an axiom.
    - `reset_frun_agree`: reset, then `sailRun`, agrees with `frun`
      from a state with the same registers and memory whose `pc` is
      the reset address.
  - Covered, through the whole step: all 45 of safecc's instructions (9
    register-immediate, 15 register-register, `lui`, `auipc`, `jal`,
    `jalr`, 6 branches, 7 loads, 4 stores), in every encoding safecc
    decodes.
  - The whole bridge checks in about three minutes once the model is
    built.
  - `SailBridge`: `#assert_std_axioms` on every theorem.
- **CI.**
  - The `bridge` job of `.github/workflows/ci.yml`, one for each width,
    restores the unpacked
    and built model from a cache keyed by the archive, `bridge/sail.env`,
    `scripts/sail-model.sh` and `lean-toolchain`. On a miss it unpacks and
    builds the model, and saves the cache before it builds the bridge, so
    a failing proof does not lose the built model.
  - `.github/workflows/sail-model.yml` runs `scripts/sail-generate.sh
    --check` when the pins, the archive or the generator change, weekly,
    and on demand. It caches Sail's opam switch.
  - `scripts/ci.sh` builds the bridge (the first time, about 7 minutes to
    build the model). The main CI job skips that with
    `SAFECC_SKIP_BRIDGE=1`, as the `bridge` job covers it.

## What remains

1. **Packaging.** Decided (2026-12-12): commit the generated model as an
   archive with its hash, and check in CI that Sail regenerates it. Plain
   files were rejected: `InstsEnd.lean` alone is 48.8 MB, close to
   GitHub's 50 MB warning, and its diffs are unreadable. Generating on
   every cache miss was rejected because opam resolves Sail's own
   dependencies afresh, so the output the proofs are about would not be
   recorded. The model for RV32 was added in the same way (2026-12-24).
2. **Configuration.**
   - The bridge theorem holds for one machine configuration: memory as
     main memory, no address translation, PMP allowing every access, no
     pending interrupts.
   - It must also fix the privilege mode.
   - Our executables run as Linux user processes, where `ecall` with
     `a7 = 93` is the `exit` system call. Sail models `ecall` as a trap,
     so the end-to-end statement must assume the kernel's `exit`. The
     safety manual lists that assumption (section 3).
     - safecc's side is done: its machine has `ecall` and stops at it,
       and `toRv_elf_exit_correct` says the executable reaches the
       `ecall` with 93 in `a7` and the exit status in `a0` exactly when
       the C program terminates (`04-compiler.md`, "The exit code").
     - The bridge's step theorem (`try_step_agree`) is about steps
       safecc's machine takes, so it says nothing at the `ecall`;
       `try_step_ecall` does: the model takes the trap "environment
       call from M-mode" and leaves `a7` and `a0` to the handler.
3. **Decode.**
   - Prove that, on the words our encoder produces, Sail's decoder gives
     the instruction our decoder gives, or a hint that does the same.
     Done for every word our decoder accepts.
   - The cost no longer grows with an encoding's place in the chain of
     tries: `SailBridge.Clauses` proves once, per clause, on which
     words it fails.
   - `bv_decide` cannot be used: it trusts `Lean.ofReduceBool`, as
     `native_decide` does. The proofs go by case analysis and `simp`, so
     their size is the main risk.
4. **Execute.** For each instruction we emit (RV64I, RV32I and `M`),
   prove that Sail's `execute`, interpreted on our state, is our `step`.
   Loads and stores need `run` to interpret memory effects. Done for
   the register-immediate and register-register instructions (`M`
   included), `lui`, `auipc`, jumps, branches, and loads from and
   stores to RAM, aligned or not.
5. **Pilot first.** Done: `addi` went through the whole step, and the
   step is now split into a part independent of the instruction
   (`run_try_step_retire`) and decoder and `execute` lemmas per
   instruction. The decoder chain (`SailBridge.Chain`) removed the cost
   that grew with an encoding's place: the six `ITYPE` instructions
   check in seconds.
6. **Next.**
   - Done: misaligned loads and stores, which the model splits.
   - Done: loads and stores in safecc's device regions, for the
     model's CLINT (`SailBridge.Clint`, `SailBridge.Dev`,
     `try_step_load_dev`, `try_step_store_dev`).
     - safecc's `Platform` says which accesses its devices accept
       (`Platform.accepts`), as the CLINT accepts only some widths at
       some offsets.
     - `AgreeDev` relates the model's CLINT registers to the machine's
       device events. The machine's trace is the trace of the C program
       (`toRv_correct`), so a compiled program's volatile reads of
       `mtime` return what the model's register holds, and its writes
       reach the register.
     - Done: the clock (`tick_clock` between steps, which changes
       `mtime` without an event of the program), in
       `SailBridge.Clock`: `compiled_reset_clock` and
       `compiled_elf_clock` run the model's loop with its ticks.
     - Open: the model's signature device and HTIF, and devices the
       model does not have (a UART).
   - Done: the shifts, `RTYPE`, `MUL`, `DIV`, `REM`, the `NTL` hints,
     `LUI`, `AUIPC`, jumps, branches, loads from and stores to RAM, and the prefetch hints, collected in `try_step_agree`.
     safecc's instruction set has no
     `W` forms, so `ADDIW`, `RTYPEW`, `SHIFTIWOP` and the `W` forms of
     `M` are not needed.
   - `ecall`: a trap in the model; see item 2. Done: the model's step
     at the `ecall` takes the trap (cause 11 in machine mode, `mepc`
     the address of the `ecall`) and leaves `a0` and `a7` as they are
     (`try_step_ecall`). Done: the model's loop run through the exit
     code of a compiled program, from reset to that trap
     (`compiled_elf_exit` in `SailBridge.Exit`).
   - Done: the step iterated (`frun_agree`).
   - Done: `CodeOk` and `RunOk` from the memory maps
     (`frun_agree_main`).
     - safecc's machine has vacant addresses (`Config.vacant`), where a
       load or store faults.
     - Pass 10 proves that compiled code runs without a fault when
       `[4096, E)` is not vacant, `E` being the end of its return
       addresses (`toRv_correct`, for any vacancy map `V` with this
       property).
     - The bridge asks that every address outside the model's main
       memory is vacant.
   - Done: the two joined for compiled programs
     (`SailBridge.Compiled`, `compiled_agree`). Under the assumptions of
     `toRv_correct`, on the 64-bit target, for a platform without device
     regions whose memory `[lo, hi)` is main memory of the model: if the
     C program does not fail, safecc's machine runs `n` steps without a
     fault, and the model, from a state that agrees with the machine's
     initial state, reaches a state that agrees with the machine's.
     - The floor of the platform's memory is a parameter of the C
       semantics (`Platform.floor`, `Mem.fits`), carried through passes
       1 to 10, so the program's objects and stack lie in `[lo, hi)`.
     - The machine has no memory outside `[lo, hi)`
       (`SailBridge.outside`).
     - The code lies in `[lo, hi)` when the text ends at or below `hi`:
       it is the trampolines, at the functions' allocations, and the
       text above them (`EmitProof.linkProgram_rom`).
   - Done in `compiled_agree`, `compiled_reset_agree` and
     `compiled_elf_agree`: device regions. The platform has none, or
     its device is the model's CLINT (`DevicesOk`), below the platform's
     floor as the model's devices lie below its main memory
     (`Platform.limit`, and `toRv_correct` for such platforms).
   - Done: the model's `reset ()` establishes `MConfig` (`run_reset`),
     and a reset followed by a run agrees with `frun`
     (`reset_frun_agree`).
   - Done: the initial state (`compiled_reset_agree`). `compiled_agree`
     starts the model at `main` in a state that agrees with
     `Emit.initState`; no platform starts there.
     - safecc now emits start-up code and proves it
       (`safecc.Compiler.EmitStart`, `toRv_start_correct`): from any
       integer registers, it sets them as `Emit.initState` has them and
       calls `main`; the machine halts where `main` returns to.
     - The start-up code lies below the platform's floor, in main
       memory of the model. In safecc's machine its addresses are
       vacant for loads and stores, so the program cannot read or
       change it.
     - The theorem starts from a model state before `reset ()` that
       satisfies `PreReset`, whose reset address is the start-up code
       and whose memory holds the start-up code and, from the
       platform's floor, the bytes of `Emit.initState` (objects, stack
       and code). The integer registers are arbitrary.
     - Its conclusion: safecc's machine, started in `ofSail σ`, runs `n`
       steps without a fault, and the model, reset and stepped alike,
       reaches a state that agrees with the machine's. What the machine
       does is what the C program does (`toRv_start_correct`).
     - For the executable (`compiled_elf_agree`): the file
       `Emit.elfFile` writes reads as an image (`Elf.parse`); the
       model's memory holds the image's bytes (`Image.mem`) and its
       reset address is the image's entry point. The machine has data
       memory from the platform's floor to the end of the text.
     - Open: the loader itself, which is outside the model. That it
       puts the segments' bytes in the model's memory and the entry
       point in `pc_reset_address` is the hypothesis.
   - What comes before reset: `init_model` asserts `config_is_valid ()`,
     and `sail_model_init` writes undefined values (nondeterministic
     choices, which `run` does not interpret) before the ones `PreReset`
     is about. Then the loader: the ELF file's segments in the model's
     memory and its entry point as the reset address.
