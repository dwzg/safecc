# Paper: first outline

**Superseded:** the paper is in [`paper/`](../../paper/README.md). This outline is kept as
a record.

Status: outline, 2026-12-21. Every claim below names the theorem, script
or commit that backs it. Claims marked **(pending)** must not go into the
text until the named work has landed.

**Form.**
- Single author.
- CC BY 4.0.
- Published on the author's blog and in this repository, with no venue.

The structure is chosen for a compiler, top-down from the theorem. It
borrows two principles from the author's DeRTOS paper (15 December 2026),
not its layout:
- separate what is proved from what is only tested, everywhere;
- give an open account of how an AI agent built it, including where the
  agent went wrong.

## Working title

*safecc: a C17 compiler for RISC-V, proved in Lean from the C standard to
the exit status, written by an AI agent*

## Abstract (draft)

Compilers are trusted, not proved, by almost everyone who uses C. safecc
is a compiler for a stated fragment of C17 to RV64 and RV32 executables,
written and proved in Lean 4, whose theorem connects the source to the
binary. The meaning of the source is a semantics written directly from
clauses 6.5–6.9 of the C standard, allowing every order of evaluation.
The theorem says that the executable's process exits with the status the
program returns from `main`, through:
- a proved elaborator;
- ten proved compiler passes;
- a machine model of RISC-V;
- an ELF writer whose loaded image is proved to be the machine's start
  state.

A safe profile, decided by a check on the program, removes the hypothesis
that the program has no undefined behaviour. All theorems rest on Lean's
three axioms alone.

The project was designed clean-room, from the standard and published
papers, without reading any existing verified compiler. All code, proofs
and documents were written by an AI coding agent directed by the author
over about twelve days. We describe what the author decided, how the
agent went wrong, and which of the evidence does not depend on the
agent's good behaviour.

## Contributions (draft)

1. **A semantics of C17 source written from the standard**
   (`safecc.Front.Sem`). It allows every evaluation order of §6.5p3,
   makes unsequenced side effects undefined (§6.5p2), and cites a clause
   in every definition.
2. **A proved elaborator** from syntax trees to an explicit core
   language, on a large fragment (Section 5): `elabUnit_runStatic`,
   `elabUnit_run`, `elab_peff`, `elab_lstmt`.
3. **A proved back end:**
   - ten passes from the core language to linked RV64/RV32 code;
   - an encoder with a proved decoder;
   - an ELF writer with a proved loader round trip.

   The theorems are `compile_correct` and `toRv_elf_exit_correct`. They
   cover termination with exit status, divergence, and the trace of
   device accesses.
4. **One theorem from source to exit status**.
5. **A safe profile** that removes the undefined-behaviour hypothesis:
   `compileSafe_correct`, `compileBounded_correct`.
6. **Clean-room method and trust discipline:**
   - a provenance log;
   - a trust linter with planted faults (`check-lint-fixtures.sh`);
   - differential testing against gcc and clang.
7. **An account of building it with an AI agent.**

## Section plan

The order follows the theorem: first what it says, then the pieces it is
made of, then what it rests on.

### 1. Introduction
- What C programmers trust today.
- What verified compilers so far assume about the source semantics.
- Why a semantics taken from the standard matters.
- The headline theorem, informally.
- How it was built: by an AI agent. Agents now produce large verified
  artefacts, and they tend to weaken statements. So the evidence must not
  depend on the agent's good behaviour.
- "We do not claim" paragraph:
  - not all of C17: no floating point proved, no preprocessor proved;
  - no person outside the project has read the proofs;
  - the RISC-V model is not yet tied to Sail.

### 2. Overview by example
One program carried through every stage:

source → `Split` → elaborated core → passes → RV64 → ELF → exit status.

Candidate program: a struct with a bit-field stored through `->`, a
`switch`, a global.

### 3. The semantics of C source (`safecc/Front/Sem`, about 55k lines)
- **The surface semantics:**
  - units: `lunit`, `LProg.RunsFrom`;
  - expressions: `qty`/`qrun`;
  - statements: `LStmt`.
- **Evaluation order:** all orders, plus the §6.5p2 check.
- **Memory:** TS 6010 provenance (`safecc/C/Memory.lean`). The source and
  the core allocate the same blocks. This decided several designs: the
  elaborator was changed to avoid temporaries (b7f03ac), and compound
  literals are allocated where the core allocates them (1299788).
- **Where the source semantics is looser than the standard** (honest
  list). The theorems are unaffected because they assume the elaborator
  accepted the program:
  - `enum E` is read as `int`, and clashes of tag kinds are left to the
    elaborator;
  - repeated declarations in a block (`int x; int x;`) are accepted.

### 4. The elaborator and its proof
- The refinement direction.
- The invariants `UInv`, `PAgrees`, `FileTagsP`, `PKeeps`.
- The `Split` pass for several declarators, and why it needs no proof of
  its own (`lunit_splitUnit`).
- **Compiler faults found by proving**, each with its regression test:
  - `struct {…} x, y;` gave `y` the inner type;
  - unsized tentative arrays were not completed (§6.9.2,
    `completeTentative`);
  - null-pointer constants and integer constant expressions
    (`Elab/Conv.lean`).

  Collect the complete list from the history.

### 5. The fragment
A table: in, rejected, and compiled but not proved. Frozen from the
item-1 row of `docs/planning/08-open-work.md` at publication.

### 6. The back end and the machine
- The passes as forward simulations. Cite Leroy (CACM 2009) for the idea
  only.
- Interpreter and abstract machine proved equivalent (`MachineEquiv`).
- Devices and traces.
- The run-time-checked variant.
- `safecc.Rv`, the encoder, the ELF writer and loader.

### 7. The safe profile
`safecc.Safe.check`, `checked_fault`, `compileSafe_correct`,
`compileBounded_correct`.

### 8. What the theorem rests on, and what checks the checks
The trusted base first:
- Lean's kernel and the three axioms;
- `safecc.Rv` against Sail (started, not finished);
- the loader assumptions;
- the unproved preprocessor and RV32 64-bit lowering.

Then what is tested rather than proved, and how the checks are checked.
**What exists:**
- **Trust linter**, with planted faults that it must catch:
  `check-lint-fixtures.sh`.
- **Axiom check** on the main theorems.
- **Differential tests** against gcc and clang:
  - `difftest-run.sh`;
  - `difftest-static.sh` for layout against clang.
- **QEMU runs** of `tests/Device`.
- **The gate before every push**, `scripts/ci.sh`.

**Missing checks.** Proposed before publication:
- **(a) A lock on theorem statements.** A digest of the statement of each
  headline theorem; the build fails when one changes until the change is
  accepted. In this project, changes to theorem hypotheses were only
  flagged in agents' reports. Examples: the `elabUnit_run` hypothesis on
  `.scratch`, and `PSane` gaining a field.
- **(b) Audits of the statements** by fresh agent instances, reading each
  headline theorem and the surface semantics against the C standard
  clauses it cites. This is the check for statements that say too little,
  or a semantics looser than the standard.
- **(c) Planted faults for the end-to-end check.** For example, a
  deliberately wrong elaborator case that the proofs must reject.

### 9. How it was built
**Who did what.** Claude, in Claude Code:
- Claude Opus 5.5 wrote most of it (255 commits);
- Claude Fable 5.2 wrote 58 commits, on 12–13 December;
- the first commit was on 10 December 2026.

From 17 December the agent coordinated parallel sub-agents, each in its
own git worktree, and merged their work after the full check.

The author:
- wrote no code and no proofs;
- set the goal, chose the order of the work (a list of open items, from
  hardest to easiest), allowed parallel agents, and set the rules in
  `CLAUDE.md`;
- made the clean-room decision.

**What made it work.**
- Rules in the repository (`CLAUDE.md`): the clean room, the banned
  constructs, never weakening a statement, the gate before every push.
- The gate itself.
- The linter's planted faults.
- Differential testing against two compilers.

**Where the agent went wrong.** All are recorded in this session's
history; check each against the commits before writing:
- **A regression pushed past the gate:** 1e46533, fixed in 370bcc5. The
  agent read a summary of the check's output that hid a failing step. The
  check's script now prints a status for that step, and it is always
  read.
- **The coordinator removed a running sub-agent's worktree.** Nothing
  committed was lost.
- **A sub-agent stopped build processes**, so that the coordinator's
  check failed for an unrelated reason. It was rerun.
- **The coordinator told a sub-agent something false about the
  standard:** that a block-scope typedef may never be declared again. The
  sub-agent checked §6.7p3 and corrected it.
- **Surface semantics looser than the standard**, found by the agents
  themselves (Section 3), and fixed where cheap, for example for arrays of
  structures with flexible array members (a9bfffd).
- **Hypotheses of intermediate theorems changed** as the fragment grew.
  Each was reported; no person checked them all (see 8a).

**Threats to validity:**
- one project and no control group;
- the audits, if done, are by the same agent;
- the author did not read the proofs;
- the speed of the work.

### 10. Related work
Every work must be read at its primary source. Quotations and numbers come
from it, not from memory.

Verified compilers:
- the CompCert papers;
- CakeML;
- CompCert4Lean (arXiv:2611.21084). Cite the paper only: its code is
  outside the clean room, so read the abstract and the text, not the
  listings.

C semantics:
- Cerberus and TS 6010;
- Krebbers;
- Ellison and Roşu;
- Norrish.

Safe subsets: Checked C, and `__counted_by`.

AI agents and verified software. Start from the references of the
author's DeRTOS paper, and add that paper itself:
- Paraskevopoulou ICFP 2026;
- Vero;
- vHarness;
- AlphaVerus.

### 11. Limitations and open work
Items 2–13 of `docs/planning/08-open-work.md`, grouped by kind.

### Appendix A. Use of an AI agent
### Appendix B. Reproducing the results
`scripts/ci.sh`, the difftest scripts, the commit described, and the logs
of the runs whose numbers are quoted.

## Evaluation numbers to collect by script
Today's figures:
- Lines of Lean:
  - `C`: 5.2k;
  - `Compiler`: 43.3k;
  - `Rv`: 2.7k;
  - `Front`: 66.5k, of which `Sem` is 55.4k and `Elab` 5.4k;
  - `Safe`: 20.9k;
  - in all, 139k lines and about 4,900 theorems.
- Test corpus: 418 programs in `tests/Run` and 50 link tests.

Still to collect:
- **How many test programs fall inside the proved fragment** (`lunit`
  succeeds). The most telling single number.
- Build time from clean.
- A table against other verified compilers, by the numbers their papers
  state, noting what each one proves and trusts.

## Before the first full draft

1. Prove the composition theorem from source to exit status. **In
   progress.**
2. Write the script for the numbers.
3. Add the lock on theorem statements, and run one audit of the
   statements (Section 8 a, b).
4. Freeze the fragment table.
