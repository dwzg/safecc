# Decisions (2026-12-10)

Status: in force. The phase plan in section 5 is that of the first day; what is left now
is in [08-open-work.md](08-open-work.md).

This note follows up on [01-foundations.md](01-foundations.md) and records the
answers to its open questions Q1–Q5.

| # | Decision |
|---|---|
| Q1 | Open source, plus some private research. **Developed independently of CompCert4Lean and of CompCert's source code.** |
| Q2 | **RISC-V only** for now. RV64 first, RV32 soon after, because RV32 is the embedded and MISRA-relevant variant. |
| Q3 | **Freestanding only** (C17 §4, with optional features declared absent). |
| Q4 | Bounds safety through **annotations, without changing pointer representation (no fat pointers)**. Design in §3 below. |
| Q5 | Aim for **IEC 61508-3 qualifiability**, without commissioning third-party certification for now. Plan in §4 below. |

---

## 1. Licence

**Recommendation: Apache-2.0 WITH LLVM-exception for the whole repository.**

Why Apache-2.0:
- It is the licence Lean 4 core, Mathlib, LNSym and most of the Lean ecosystem
  use, so code can move in both directions without friction. The Sail RISC-V
  model is BSD-2-Clause, which is compatible.
- It is permissive, so industrial users in IEC 61508 settings can adopt it.
  Copyleft (GPL or LGPL) puts many of them off.
- It includes an explicit **patent grant**, which matters for compilers and
  safety tooling.

Why the LLVM exception:
- safecc will place some of its own code into users' binaries: runtime support
  routines and the verified freestanding `<string.h>` functions for C23.
- Plain Apache-2.0 would require attribution notices for anyone shipping such
  binaries.
- The exception removes that requirement, as it does for LLVM's compiler-rt.

Private research fits this model:
- Keep it on private branches or in a private fork until it is ready.
- Apache-2.0 does not require publishing anything.

Other housekeeping:
- Add a DCO (`Signed-off-by`) so the provenance of every contribution is on
  record.

Alternatives considered:
- **MIT:** no patent grant.
- **MPL-2.0:** file-level copyleft, a reasonable middle ground but uncommon in
  Lean.
- **LGPL:** only needed if we reused CompCert's LGPL files, which we are not
  doing.

### Independence from CompCert and CompCert4Lean: clean-room rules

Ideas, published algorithms and architecture are not copyrightable, and
CompCert's design is described in many papers. Our risk is *code-level*
copying. That risk is higher with AI agents, which have very likely seen
CompCert's Rocq source.

**Do not use as inputs:**
- The CompCert4Lean repository.
- CompCert's `.v`/`.ml` sources, including the LGPL parts; we keep things
  simple by not using them.
- Certora CLean.

**Allowed inputs:**
- Published papers, the ISO standard, TS 6010, and the Sail RISC-V model
  (BSD-2).
- Lean core and Mathlib.

**Agent instructions:**
- Every agent prompt carries the clean-room rule: no fetching or reproducing
  those repositories.
- Agents cite papers, not code.

**Our design should differ structurally anyway.** This is natural, not
cosmetic:
- A TS 6010 provenance memory model rather than CompCert's block-offset model.
- A verified front end.
- The safe-profile semantics, with traps as defined behaviour.
- Our own intermediate languages, designed for RISC-V and verified checks.

**Records:**
- A `docs/provenance.md` log lists, for each major component, the papers it is
  based on.
- An optional periodic similarity scan against CompCert's sources, run by
  someone who does not otherwise work on the code.

---

## 2. Scope implied by Q2 and Q3

**Target architecture and ABI:**
- **RV64IMAC first**, then **RV32IMAC**, following the standard RISC-V psABI
  (LP64 and ILP32 integer ABIs).
- `F`/`D` are later. C17 requires `float` and `double`, so until then the
  floating-point types run through a verified soft-float library, which also
  works on cores without an FPU.

**Correctness reference:**
- The Sail RISC-V model, generated as Lean.
- *Staging (2026-12-11).* The Lean output of Sail is not yet a usable
  dependency. It has no published package, it needs an unreleased Sail
  compiler, it pins another Lean toolchain, and it is about 171,000 lines
  for RV64 alone. Pass 10 therefore proves against a small RISC-V model of
  our own, `safecc.Rv`, written from the RISC-V Unprivileged ISA with the
  Sail model as a reference. A later milestone proves that model agrees
  with the Sail-generated one on the instructions we emit
  (`04-compiler.md`, "Pass 10").
- *Update (2026-12-11).* Sail built from source, and its RV64 and RV32
  output builds unchanged on our Lean v4.36.0. The default output declares
  75 axioms for platform stubs and floating point. The bridge therefore
  lives in a separate package with stubs of our own
  (`06-sail-bridge.md`).

**Library:**
- We ship only the freestanding headers, so there is no libc in the trusted
  base.

**Output, in two stages:**
- **First:** an assembly text file assembled by binutils/LLVM, with that step
  listed as trusted.
- **Then (T1):** our own verified encoder and ELF writer.

---

## 3. Bounds safety: recommendation

### Options considered

| Option | Verdict |
|---|---|
| Fat pointers | **Rejected.** They change `sizeof(T*)` and the ABI, break interoperability with assembly and existing libraries, and conflict with what users expect from C. |
| Standard VLA parameter syntax (`size_t n, int a[n]`) | Elegant, but **MISRA Rule 18.8 bans VLA types, including in parameters**, and Rule 18.10 bans pointers to variably modified types. It clashes with MISRA, so it is rejected as the main mechanism. |
| Full specifications in the style of CN or VST (separation logic) | Too heavy for the default user. It can come later as an opt-in "proof mode". |
| **Annotations plus a local discipline plus verified checks** | **Recommended.** This is the same direction as clang's `-fbounds-safety` (`__counted_by`, `__single`). |

### Design: no change to pointer representation

1. **A pointer without an annotation means a single object.**
   - `T *p` may only be dereferenced as `*p` or `p->f`.
   - Pointer arithmetic and indexing on it are rejected in the safe profile.
   - This is consistent with MISRA Rule 18.4 (advisory: no `+`/`-` on
     pointers).
2. **Arrays of known size.**
   - Indexing of local and global arrays, and of `T a[static N]` parameters,
     is checked statically where possible and otherwise trapped at run time.
   - `a[static N]` is standard C99 and is not a VLA. The *caller* is checked
     to pass at least `N` elements, which matches MISRA Rule 17.5.
3. **Counted pointers across function boundaries:**
   ```c
   void fill(uint8_t *SAFECC_COUNTED_BY(n) buf, size_t n);
   ```
   - `SAFECC_COUNTED_BY` is a macro from `<safecc.h>`.
   - Under safecc it expands to the C23 attribute `[[safecc::counted_by(n)]]`
     or an equivalent built-in; under any other compiler it expands to nothing.
   - The source stays portable C17 and does not change the ABI.
   - The callee may index `buf[i]` with a check `i < n`, static or trapped.
   - At each call site the compiler must establish that the argument has at
     least `n` elements, either statically or with an inserted check.
   - **Open question:** should the spelling be compatible with clang's
     `__counted_by` so that code can be checked by both? Probably yes.
4. **Temporal safety without a heap.**
   - MISRA Rule 21.3 already forbids `malloc`/`free`, so there are no heap
     use-after-free bugs.
   - For the stack, a conservative static rule: the address of an automatic
     object may not be stored anywhere that outlives the object (MISRA
     Rule 18.6 territory).
   - Code that needs more than this goes outside the profile.
5. **Escape hatch.**
   - An explicit `SAFECC_UNCHECKED` region or function, or plain non-profile
     translation units, opts code out.
   - The theorem then becomes **conditional** for that code: it must have no
     UB, exactly as in CompCert.
   - Each use is recorded as a MISRA-style deviation in the compliance report.

**The resulting theorem for safe-profile code.** If the program is accepted,
then every behaviour of the RISC-V binary is either a behaviour of the C17
source (which has no UB) or a defined trap.

**This is the main research contribution, and it is scoped.** We do not need
to solve bounds safety for arbitrary C, only for this subset. The subset is
roughly what disciplined embedded code already looks like.

---

## 4. IEC 61508: what it costs

**How the standard treats compilers:**
- IEC 61508-3 §7.4.4 classifies off-line support tools as T1, T2 or T3.
  **A compiler is T3**, because it can introduce errors directly into the
  executable.
- For a T3 tool the user must justify confidence in it. That means a
  specification and manual, evidence that the tool conforms to its
  specification, version and configuration control, and known-defect
  handling.
- The standard's Table A.3 also recommends language subsets and coding
  standards, and certified tools or tools with "increased confidence from
  use".

**Why it is not much extra effort for us:**
- The formal proof is the strongest possible evidence of conformance.
- What remains is mostly documentation we should write anyway.

**Precedent:**
- MTU qualified CompCert to IEC 61508-3 SCL 3 (and IEC 60880) in 2017.
- CompCert received DO-178C certification credit in 2026.

**Low-cost "qualifiable by design" plan, built as we go:**

1. **Requirements traceability.** Each tool requirement (for example "implements
   C17 §6.5.6 additive operators for the supported types") maps to a Lean
   definition and theorem. CI generates the trace matrix from code
   annotations.
2. **Safety manual.** It covers:
   - the exact theorem statement in plain language;
   - the trusted base (Lean kernel, Lean code generator, clang, runtime, and
     binutils until T1);
   - implementation-defined choices (J.3);
   - unsupported features and the absence macros;
   - assumptions about the hardware, such as conformance to the Sail model.
3. **Tool qualification kit.**
   - A test suite users can run in their own environment, with expected
     results: c-testsuite, our own tests, Csmith/YARPGen differential runs,
     and later SuperTest if a sponsor pays for it.
   - The proof itself, re-checkable with lean4lean or another independent
     checker.
4. **Configuration management.** Reproducible builds; a pinned Lean toolchain;
   every release tagged with its `#print axioms` output and test results.
5. **Known-defects list and a defined process for reporting defects.**
6. **For users:** the safe profile and MISRA report help them meet Table A.3
   ("language subset", "coding standard") for their own code.

**What we deliberately do not do now:**
- **Paid third-party certification** (TÜV, exida, ...). It is expensive and can
  happen later on top of the artefacts above.
- **Running the project under a formal IEC 61508 development lifecycle.**
  Today's research cadence would stall under it.

---

## 5. Updated phase plan

0. **Repository scaffolding.**
   - Lean project and Lake build.
   - CI with an axiom linter (no `extern`, `implemented_by`, `unsafe`,
     `partial`, `native_decide`).
   - Licence and DCO.
   - `provenance.md` and an outline of the safety manual.
1. **Semantic foundation.**
   - C17 abstract syntax.
   - The J.3 profile for RV64 and RV32.
   - TS 6010 memory model.
   - Executable reference interpreter that detects UB.
   - Differential tests against gcc and clang.
2. **Thin vertical slice.**
   - Integers, pointers, structs, functions, `switch`/loops.
   - Lowering to RV64 assembly.
   - End-to-end theorem against the Sail RISC-V model (in Lean).
3. **Front end.** Verified preprocessor, lexer, parser and elaborator.
4. **Safe profile.** Annotations, verified checks, the unconditional theorem.
5. **MISRA C:2025 layer.** Contact MISRA about licensing *before* this phase.
6. **Soft-float and RV32. Verified encoder and ELF writer (T1).**
7. **T2.** safecc compiles Lean's emitted C for itself, then
   diverse double-compiling.

## Round 2 decisions

- **Annotation spelling.** We are compatible with clang's `-fbounds-safety`:
  `<safecc.h>` provides `__counted_by(n)` (and `__single` as the default
  meaning of a plain pointer). Under clang they map to the native attributes;
  under other compilers they expand to nothing.
- **Recursion** is a profile option and **off by default**.
  - **With recursion off,** and with no cycles through function pointers, the
    call graph is acyclic, so worst-case stack usage is a computable number.
    The compiler can then *prove* the stack fits in a configured size (for
    example, an `__safecc_stack_size` linker symbol). This closes the
    stack-overflow gap: stack exhaustion is outside the C abstract machine, so
    CompCert-style theorems do not cover it, and IEC 61508 users care about it.
  - **With recursion on,** the theorem says "behaves as the source, or traps,
    or exhausts the stack". This is weaker and is shown as such in the report.
- **Contacting MISRA is optional** (see below).

### MISRA: what we can do without contacting them
(This is an engineering assessment, not legal advice.)
- **Rule numbers** ("Rule 10.3") and **our own short, independently written
  descriptions** in diagnostics. Open-source checkers such as cppcheck do this.
- **Full rule text** in output, supplied by the user from their own licensed
  copy through a `--misra-rule-texts=FILE` option, as cppcheck's MISRA addon
  does.
- **Formal predicates in Lean that encode our interpretation of a rule.**
  - Copyright protects expression, not the rule's idea, so the Lean code is
    our own work.
  - We must not paste rule text into comments or documentation.
- **Trademark wording.** Saying "checks MISRA C:2025 rules" is fine.
  Claiming "MISRA certified" or "MISRA compliant tool" is not, unless MISRA
  grants it.

### What still needs MISRA's permission
- **Shipping headline texts** in our output or documentation.
- **Committing or redistributing the MISRA example suite.** Its licence is for
  individual use, so it can run in a private CI only, never in the repository.

**When to contact MISRA:**
- Only if we want to ship headline texts or want their feedback on our
  interpretations.
- At the earliest, around the MISRA phase (phase 5).
- The safe-profile theorem is the core result; the MISRA layer is a reporting
  convenience on top of it.
