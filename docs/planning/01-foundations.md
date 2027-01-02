# Foundations: which standard, which language, what to trust

Status: written on 2026-12-10, before any code, and kept as it was. What was decided
is in [02-decisions.md](02-decisions.md). Research snapshot of that day. The sources for each claim
are listed at the end. Anything marked *(unverified)* could not be checked
against a primary source.

This note answers the three questions we started with:

1. Which C standard should we target?
2. Can or should the compiler enforce MISRA C?
3. Should the compiler be self-hosting, and which implementation language
   should we use (Lean, Rust, ...)?

It also records the landscape facts that shape those answers, and the open
questions the team needs to decide.

---

## 0. TL;DR

| Question | Recommendation |
|---|---|
| C standard | **C17 (ISO/IEC 9899:2018) as the first conformance target**, delivered first as a *conforming freestanding implementation* with every optional feature declared absent. Design the semantics so that **C23** is an incremental second milestone, not a rewrite. Adopt the **ISO/IEC TS 6010:2025** provenance memory model from day one. |
| MISRA | **Yes, but as a layer on top of something stronger.** The core should be our own *formally defined* safe profile whose theorem is "accepted programs have no undefined behaviour (UB), or trap deterministically". That theorem makes the compiler-correctness guarantee **unconditional** for accepted code. Build MISRA C:2025 conformance checking and reporting on top of it for the decidable rules, plus a deviation mechanism. Licensing of the rule text needs a conversation with MISRA early. |
| Language | **Lean 4 for both the implementation and the proofs.** Not Rust: Aeneas and Verus swap Lean's unverified code generator for rustc plus a translation layer, and you lose having the code and its proofs in one place. |
| Self-hosting | **Not in the literal "rewrite it in C" sense.** Instead, follow a staged *trust-reduction roadmap*: (1) a strict Lean coding discipline; (2) safecc compiles Lean's own emitted C, which removes clang from the trusted base and enables diverse double-compiling against gcc and clang; (3) a verified assembler and ELF writer; (4) an optional CakeML-style bootstrap inside the logic, treated as a research stretch goal. |

---

## 1. Which C standard?

### Facts
- **C17/C18** (ISO/IEC 9899:2018) is C11 plus defect fixes, with no new features.
- **C23** (ISO/IEC 9899:2024) was published on 2024-10-31; `__STDC_VERSION__` is `202311L`.
- **C2y** is not published. The working draft is N3998 (Oct 2026). WG14
  proposes publishing it as "C29" in December 2029, with a feature freeze
  around spring 2027.
- **ISO/IEC TS 6010:2025** (pointer provenance memory model, based on C17) was
  published on 2025-05-15. It grew out of the Cerberus work.
- **MISRA C:2025** covers C90, C99, C11 and C18. **It does not cover C23**;
  MISRA said in May 2025 that work on C23 had begun.
- **CompCert** accepts C99 plus a selection of C11 features. It does not
  support VLAs, `_Complex`, threads or atomics.

**What C17 makes optional.** A conforming implementation can leave these out
and signal their absence with a macro:

| Feature | Absence macro |
|---|---|
| VLAs | `__STDC_NO_VLA__` |
| Atomics | `__STDC_NO_ATOMICS__` |
| Threads | `__STDC_NO_THREADS__` |
| Complex | `__STDC_NO_COMPLEX__` |
| Annex F (IEEE floating point) | `__STDC_IEC_559__` not defined |
| Annex K (bounds-checking interfaces) | `__STDC_LIB_EXT1__` not defined |

**What C17 freestanding requires.** Only the headers `<float.h>`,
`<iso646.h>`, `<limits.h>`, `<stdalign.h>`, `<stdarg.h>`, `<stdbool.h>`,
`<stddef.h>`, `<stdint.h>` and `<stdnoreturn.h>`. These need no library
functions at all.

**What C23 changes:**
- **Mandatory:** two's complement; `_BitInt`, with `BITINT_MAXWIDTH >= ULLONG_WIDTH`, so 64 is enough; and variably modified *types*.
- **Still optional:** automatic-storage VLAs, atomics, threads and complex.
- **Removed:** K&R (identifier-list) function definitions.
- **Larger freestanding library:** `<stdbit.h>`, most of `<string.h>` (`memcpy`, `memset`, `strlen`, ...) and `memalignment`.
- **New features:** `nullptr`, `constexpr`, `typeof`, `[[attributes]]`, `#embed`, `auto`, `bool`/`true`/`false` as keywords, digit separators, `unreachable`, and others.

### Recommendation
1. **Milestone A: a C17 freestanding conforming implementation.**
   - Define `__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__`, `__STDC_NO_THREADS__` and
     `__STDC_NO_COMPLEX__`. Do not claim Annex F or Annex K at first.
   - This is *fully* standard-conforming. It also matches MISRA C:2025's newest
     supported language, so MISRA and conformance agree on one dialect.
   - Freestanding means we can claim conformance without a verified libc.
2. **Pin every implementation-defined choice to the C23-compatible option**:
   two's complement, the usual LP64 or ILP32 data models, and `CHAR_BIT == 8`.
   C17 lets us choose these, and making the C23 choices costs nothing.
3. **Milestone B: C23 freestanding.** The new freestanding library functions
   (`memcpy`, `strlen`, ...) are a good showcase for *verified* library code.
   `_BitInt(N≤64)` can lower to existing integer machinery.
4. **Later, optional:**
   - **Hosted:** link against an existing libc such as musl or picolibc,
     declared as part of the trusted base, with the boundary specified.
   - **Annex F:** requires a formal IEEE 754 model in Lean. CompCert uses Flocq
     in Rocq; CompCert4Lean presumably ported it *(unverified)*.
   - **Atomics:** see §3; they are needed to compile Lean's own emitted C.
   - **VLAs:** probably never.
5. **C2y:** track it, but don't target it before it stabilises (around 2029).

**What we must not claim.** "Standard compliant" means something specific:
documented implementation-defined behaviour (C17 §J.3), all required
diagnostics, translation limits (§5.2.4.1), and the absence macros. We should
write the J.3 document *as a Lean definition* and make the semantics depend
on it.

**A note on floating point.** Freestanding C17 still requires `float` and
`double` and `<float.h>`, so a floating-point model is not optional.
- Lean 4's built-in `Float` is backed by C `double`. Some of its operations are
  defined in Lean's logic through `Float.Model`, but others are opaque to the
  logic.
- Constant folding and every float semantic must therefore use our own
  IEEE 754 binary32/binary64 model written in Lean. It must never use Lean's
  `Float` at compile time.

---

## 2. Can the compiler enforce MISRA C? Does that make sense?

### Facts about MISRA C:2025
- **Counts:** about 223 guidelines, made up of 201 rules and 22 directives
  (counts differ slightly between tool vendors).
- **Categories:** Mandatory, Required and Advisory, plus Disapplied (one
  guideline).
- **Only rules are checkable:** they are classified as *decidable* or
  *undecidable*, and as *single translation unit* or *system* scope.
  Directives are mostly about process and documentation and are not
  mechanically checkable.
- **About a quarter of the rules are undecidable** (roughly 51 of 201, per one
  vendor's mapping). Examples:
  - Rule 1.3: no undefined or critical unspecified behaviour
  - Rule 9.1: no reads of uninitialised values
  - Rule 18.1: pointer arithmetic stays in bounds
  - Rule 22.x: resource and stream misuse
- **The text is copyrighted.** Open-source tools cannot ship rule texts. For
  example, cppcheck makes users supply them. MISRA says it licenses "headline"
  text to tool vendors on request.
- **There is no formal or machine-readable definition of MISRA rules**
  (I found none).
- **MISRA Compliance:2020** requires a Guideline Enforcement Plan, deviation
  records and permits, and re-categorisation plans. A compliant toolchain
  needs to support that workflow.
- **Prior art:** CompCert accepts "the full MISRA-C 2004 subset" and enforces
  MISRA-structured `switch` by default. AbsInt's MISRA checker, RuleChecker,
  is a separate tool and is not verified. I found **no verified MISRA checker**.

### Does it make sense? Yes, and the reason is more interesting than "MISRA in the compiler"
A verified compiler's theorem always has the form:

> *if the source program has no undefined behaviour, then every behaviour of
> the binary is a behaviour of the source.*

This hypothesis is the weak point of the whole story. A user cannot easily
establish that their program has no UB, so in practice the guarantee is
conditional on something nobody checked. MISRA's purpose is largely to keep
programs away from UB and from implementation-defined behaviour, so the two
fit naturally.

**Proposal: three layers.**

1. **The safe profile, which we define and formalise.** A restricted C subset,
   described in Lean, with two parts:
   - **Static rules:** decidable checks on the typed AST, covering the essential
     type model, no implicit narrowing, structured control flow, no recursion
     (optional), no dynamic allocation (as MISRA Rule 21.3 already requires),
     restricted pointer forms, and so on.
   - **Verified run-time checks:** traps the compiler inserts for what cannot
     be decided statically. These cover signed overflow, division by zero,
     shift ranges, array indexing on known-size arrays, and similar cases.

   **The theorem:** for every program the checker accepts, every execution of
   the *binary* is either an execution of the source C program (which has no
   UB) or ends in a defined trap.

   This is a strictly stronger guarantee than CompCert gives, and to my
   knowledge nobody has shipped it. It is also the thing a safety assessor
   actually wants.

2. **The MISRA C:2025 conformance layer.** A checker for the decidable rules,
   with machine-readable compliance reports, a deviation mechanism (pragmas
   and/or config with permit IDs), and a Guideline Enforcement Plan export.
   - Each rule is implemented as a predicate on our elaborated AST, with a
     proof that the checker decides it.
   - Many MISRA rules (the essential type model in Rules 10.x, Rule 13.x
     side-effect ordering, and others) need exactly the type and elaboration
     information a compiler front end already has. This is the real
     engineering argument for doing it *in the compiler*.
   - Undecidable rules are either discharged by the safe-profile theorem
     (Rules 1.3 and 9.1, and Rule 18.1 for the cases the profile covers) or
     reported as "requires external evidence".

3. **Reporting only for directives.** The tool can help produce the evidence,
   but compliance with directives is a property of the development process.

**Caveats to be honest about:**
- **The interpretation gap.** Formalising an English rule is an
  interpretation. "Proven MISRA enforcement" only means proven against *our*
  formal reading. We should publish our reading where licensing allows, and
  check it against MISRA's example suite.
- **Licensing.** Before we write formal rule definitions, contact MISRA. A
  formal definition might count as a derivative of the rule text. Rule
  *numbers* and our own wording are probably fine *(legal question, not
  verified)*.
- **No dialect for C23 yet.** MISRA does not cover C23, which is one more
  reason to anchor on C17.
- **Bounds safety across function boundaries.** This is the hard research
  item in the safe profile: a pointer parameter has no length. Options are:
  - fat pointers, which change the ABI and break interoperability;
  - CN- or Checked C–style annotations;
  - restricting the profile to array parameters with static sizes plus
    verified checks.

  We should decide this deliberately; it is the core design question of the
  profile.

---

## 3. Implementation language and self-hosting

### What "self-hosting" would buy, and what it would cost
Self-hosting a C compiler means writing it in C. A *verified* self-hosting
compiler would then need proofs about C source code, using a program logic on
top of our own C semantics (as VST does on CompCert's Clight). The end-to-end
theorem could then carry through the compiler compiling itself. That is the
ideal closed loop.

But:
- **Cost.** Proving a C codebase of compiler size correct in a program logic
  costs several times more than writing it in a proof assistant's functional
  language. Nobody has done it for a C compiler (I found no precedent).
- **Velocity.** Every pass would be written twice: once as a spec and once in
  C, with refinement proofs between them.
- **CakeML** is the existence proof that verified self-hosting works. But it
  does it the other way round: the compiler is written in the *logic*, and the
  bootstrap compiles the logic's definition inside the prover. That took about
  a decade of work by several people.

### Lean 4 versus Rust versus Rocq
- **Lean 4 (recommended).**
  - Code and proofs live in one place; there is no separate extraction step.
  - Fast compiled code (reference-counting runtime with in-place updates). Lean
    compiles itself, about 2,900 source files, which is real evidence that it
    can handle compiler-sized code.
  - Strong momentum for AI-assisted proving.
  - Directly relevant ecosystem: Sail→Lean ISA models (RISC-V, used by SafeJIT
    and an AI-verified xv6), AWS LNSym (AArch64 semantics), Lean-MLIR (verified
    peephole rewriting), `bv_decide` (a verified bit-blaster in core),
    CompCert4Lean, and Certora's Clight-in-Lean.
- **Rust with Aeneas or Verus (not recommended as the primary language).**
  - Aeneas supports only safe Rust without some control-flow and generics
    patterns.
  - You trust rustc + Charon + Aeneas *instead of* Lean's code generator, so
    the trusted base gets no smaller.
  - Code and proofs drift apart, and toolchain drift has been reported.
  - Rust's real strengths (ecosystem, speed, hiring) are less important to a
    proof-first project.
  - A good *secondary* use: Cedar's model of "Lean spec plus Rust production
    code plus differential testing", if we ever want a fast unverified sibling.
- **Rocq (the alternative).**
  - The most mature compiler-verification library (CompCert, VST, Flocq,
    Iris).
  - Extraction to OCaml adds an extraction step to the trusted base.
  - Now that CompCert4Lean exists, Lean's main remaining drawback (no
    CompCert-scale library) is largely gone, subject to licence (§4).

### What we trust if we write it in Lean
- **Proofs:** the Lean kernel, which is C++, plus independent re-checkers such
  as lean4lean.
- **Execution:**
  - The Lean code generator (LCNF → C), which is unverified.
  - `lean.h`, which is C11 with `_Atomic` and guarded GCC builtins.
  - The **C++20 runtime**, plus libuv, mimalloc and OpenSSL.
  - The bundled clang and lld.
  - Any `@[extern]` or `@[implemented_by]` code.
- **Known gaps:** in 2023 and again in December 2025 there were bugs where
  compiled code diverged from the logical definition. The December 2025 one
  (`Array.foldlMUnsafe`) let `native_decide` prove `False`.

**A non-negotiable coding discipline for the compiler's own code, enforced by
a linter in CI:**
- No `@[extern]`, `@[implemented_by]`, `unsafe`, `partial` or `native_decide`.
  Termination comes from well-founded recursion or fuel.
- No `IO` inside verified passes.
- No `Float`.
- `#print axioms` on the top-level theorem must show only `propext`,
  `Classical.choice` and `Quot.sound`.

### Recommended trust-reduction roadmap (instead of literal self-hosting)
1. **T0.** Lean, then Lean's C, then clang, under the discipline above. The
   trusted base is documented explicitly.
2. **T1: verified assembler and ELF writer.** CompCert does not have this. We
   encode instructions ourselves and prove encoding and decoding against the
   Sail-generated Lean ISA model. This removes binutils from the trusted base
   and is a clear differentiator.
3. **T2: "safecc compiles Lean".** safecc compiles the C that Lean emits for
   safecc itself (lowering only the guarded builtins, and `alloca` if needed),
   then:
   - **Diverse double-compiling** (Wheeler) against gcc and clang builds. This
     gives strong evidence against "trusting trust" style attacks and against
     clang miscompiling us.
   - **Prerequisites:**
     - Single-threaded `_Atomic` lowering, or a `lean.h` configuration without
       atomics.
     - A **minimal C runtime** to replace Lean's C++ runtime for our use, since
       a compiler process needs only allocation, reference counting and file
       I/O. That runtime could then itself be written in safecc's safe profile
       and verified.
   - This is the realistic version of "self-hosting". The compiler is written
     in Lean, and its *binary* is produced by itself.
4. **T3 (research, optional): bootstrap inside the logic.** A CakeML-style
   bootstrap needs a deep embedding of LCNF or a Lean subset, a verified
   lowering from it to our C or IR, and fast kernel-checked evaluation. Running
   a whole compiler through kernel reduction is currently impractical, and
   `native_decide` would bring back the trust we are trying to remove. Revisit
   once T0–T2 are done.

---

## 4. Build on CompCert4Lean, or start clean-room?

CompCert4Lean (arXiv 2611.21084, Nov 2026) reports porting CompCert 3.17's
verified core to Lean in about six weeks.
- **What it claims:** one expert directing parallel coding agents; typed
  CompCert C down to x86-64; all 4,908 proof obligations discharged without
  project-specific axioms.
- **What it still relies on:** CompCert's OCaml front end and assembly
  printer, and GCC/binutils to assemble and link.
- **Conflicting status:** its README says proof completion is "still in
  progress", which contradicts the paper.
- **Licence:** the CompCert-derived files remain under the **INRIA
  non-commercial** licence.

CompCert's licence is split:
- **Non-commercial INRIA:** most of `backend/` and `cfrontend/`.
- **LGPL-2.1+:** `lib/`, `common/` (Values, Memory, Events, Globalenvs,
  Smallstep, ...) and `cparser/`.
- **LGPL-3+:** Flocq and MenhirLib.
- **BSD:** `runtime/`.

So the semantic infrastructure is reusable under the LGPL. The verified
*passes* are not, unless we hold an AbsInt licence.

| Option | Speed | Licence | Differentiation |
|---|---|---|---|
| A. Fork CompCert4Lean | fastest | non-commercial unless AbsInt licence | low |
| B. Clean-room, own design, ideas from published papers | slowest | ours (e.g. Apache-2.0) | high |
| C. Hybrid: reuse LGPL infrastructure (memory model, events, small-step framework, Flocq), write our own passes; use CompCert4Lean only as a *reference* | medium | LGPL infrastructure + ours | high |

The recommendation depends on question Q1 below. If we want an open,
commercially usable result, **C** is the sensible choice. If we use AI agents,
the clean-room discipline needs care: the agents have almost certainly seen
CompCert's source.

### Where safecc would differ from CompCert (what makes it worth doing)
1. A verified **front end**: preprocessor (translation phases 1–4),
   elaboration and type checking. All of these are unverified in CompCert.
2. A verified **assembler and ELF writer** (T1).
3. The **safe-profile theorem** (§2): unconditional correctness for accepted
   programs.
4. **MISRA C:2025** checking with proven decision procedures and
   compliance-workflow support.
5. **C17 and then C23 conformance**, including `_Generic`, `_BitInt` and the
   C23 freestanding library.
6. **TS 6010 provenance semantics.**
7. An open licence (if option B or C).

---

## 5. A first sketch of phases (to refine once Q1–Q6 are answered)

0. **Semantic foundation.**
   - Lean definitions of C17 syntax, a TS 6010 memory model, a J.3
     implementation-defined profile, and an **executable reference
     interpreter** that detects UB.
   - Differential testing against Cerberus, gcc and clang, using c-testsuite,
     Csmith and YARPGen. GCC's torture tests are GPL; use them as data only.
1. **Thin end-to-end slice.**
   - Integers, pointers, structs and functions.
   - Lowered to RISC-V (RV64, then RV32) through a few intermediate languages,
     with no optimisation.
   - An end-to-end Lean theorem against the Sail RISC-V model.
2. **Full C17 front end.**
   - A verified preprocessor and lexer.
   - A parser that is either verified or checked by a verified validator.
   - A verified elaborator to the core language.
3. **Safe profile and MISRA layer.**
4. **Breadth.**
   - Optimisations, register allocation (with translation validation where it
     is cheaper).
   - AArch64, via LNSym or Sail.
   - Hosted mode with a trusted libc.
5. **Trust reduction:** T1 and T2, then C23.

---

## 6. Open questions for the team

- **Q1. Licence and goals.** Open source (which licence?), commercial, or
  research? This decides option A, B or C in §4.
- **Q2. Primary targets.**
  - RISC-V is the easiest because the Sail model is available in Lean.
  - MISRA users mostly run ARM Cortex-M (Armv7-M/Armv8-M). LNSym covers
    AArch64 (A-profile), and I found no Lean M-profile model. Is an embedded
    M-profile target a requirement?
  - Do we need x86-64?
- **Q3. Freestanding only, or hosted as well**, and which libc to trust?
- **Q4. Bounds-safety design** for the safe profile: fat pointers, annotations,
  or restricted parameters (§2)?
- **Q5. Qualification ambitions** (DO-178C, ISO 26262, IEC 61508)? If yes,
  process artefacts are needed from the start. CompCert's 2026 DO-178C credit
  claim shows there is a path.
- **Q6. How much of the engineering and proof work will be done by AI
  agents?** The 2026 evidence (CompCert4Lean, AI-verified xv6, Anthropic's
  agent-built Rust C compiler) suggests a lot is possible. Our process
  (specifications first, small trusted core, CI that checks `#print axioms`)
  should be designed for that.

---

## Sources

**Standards**
- C23: https://www.iso.org/standard/82075.html
- C23 draft text N3220: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf
- C17-era draft N2310: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf
- WG14 projects page: https://www.open-std.org/jtc1/sc22/wg14/www/projects
- C2y schedule (N3827): https://www.open-std.org/jtc1/sc22/WG14/www/docs/n3827.pdf
- WG14 August 2026 minutes (N3953): https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3953.htm
- TS 6010: https://www.iso.org/standard/81899.html

**MISRA**
- MISRA C overview: https://misra.org.uk/misra-c/
- MISRA forum, C23 status: https://forum.misra.org.uk/showthread.php?tid=1728
- MISRA forum, headline licensing: https://forum.misra.org.uk/showthread.php?pid=3388
- Guideline counts (LDRA): https://ldra.com/MISRA
- Decidability mapping (CodeSonar): https://docs.adacore.com/live/wave/codesonar_manual/html/codesonar_manual/WarningClasses/MISRA_C.html
- cppcheck MISRA addon: https://raw.githubusercontent.com/danmar/cppcheck/main/addons/misra.py
- MISRA Compliance:2020: https://misra.org.uk/app/uploads/2021/06/MISRA-Compliance-2020.pdf

**CompCert and related**
- CompCert: https://compcert.org/
- CompCert manual (supported C): https://compcert.org/man/manual005.html
- CompCert manual (what is proved): https://compcert.org/man/manual001.html
- CompCert licence: https://github.com/AbsInt/CompCert/blob/master/LICENSE
- CompCert structure and size: https://absint.com/compcert/structure.htm
- CompCert4Lean: https://arxiv.org/abs/2611.21084 and https://github.com/fanlong/compcert4lean
- Certora CLean: https://github.com/Certora/clean
- Cerberus: https://www.cl.cam.ac.uk/~pes20/cerberus/
- CN: https://github.com/rems-project/cn
- CakeML: https://cakeml.org/
- CakeML bootstrap (ITP 2021): https://drops.dagstuhl.de/opus/volltexte/2021/13896/pdf/LIPIcs-ITP-2021-1.pdf

**Lean**
- Sail RISC-V: https://github.com/riscv/sail-riscv
- LNSym: https://github.com/leanprover/LNSym
- Lean-MLIR: https://arxiv.org/abs/2407.03685
- Lean v4.22.0 release notes: https://lean-lang.org/doc/reference/latest/releases/v4.22.0/
- Lean v4.30.0 release notes: https://lean-lang.org/doc/reference/latest/releases/v4.30.0/
- lean4lean: https://arxiv.org/abs/2403.14064
- Compiler/logic divergence (`Array.foldl` / `native_decide`): https://leanprover-community.github.io/archive/stream/113488-general/topic/Array.2Efoldl.20bug.20(can.20prove.20False.20with.20native_decide).html

**Rust**
- Aeneas: https://github.com/AeneasVerif/aeneas
- Verus feature support: https://verus-lang.github.io/verus/guide/features.html
- SymCrypt verification blog: https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/
- Cedar (Lean spec + Rust code + differential testing): https://arxiv.org/abs/2407.01688

**Trust and bootstrapping**
- Diverse double-compiling (Wheeler): https://arxiv.org/abs/1004.5534
- Guix full-source bootstrap: https://guix.gnu.org/blog/2023/the-full-source-bootstrap-building-from-source-all-the-way-down/

**AI-assisted compiler work**
- Anthropic, building a C compiler with agents: https://www.anthropic.com/engineering/building-c-compiler

**Test suites**
- SuperTest: https://www.solidsands.com/products/supertest
- Perennial CVSA: https://peren.com/pages/cvsa.htm
- Csmith: https://github.com/csmith-project/csmith
- YARPGen: https://github.com/intel/yarpgen
- c-testsuite: https://github.com/c-testsuite/c-testsuite
