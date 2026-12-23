# Sources for the paper's citations

Read on 21 December 2026 for `related.tex`, and on 23 December 2026 for
`intro.tex` and `backend.tex` (the section "Introduction and back end"). For
each citation: the URL read, what was read, and the claims in our text taken
from it. Bibliographic metadata (authors,
venue, pages, DOI) was checked against Crossref (`api.crossref.org/works/<DOI>`)
unless noted. PDFs were converted to text locally and read; arXiv papers were
read as HTML with code blocks stripped.

**Clean room.** No CompCert, CompCert4Lean or other port repository was opened.
For CompCert and CompCert4Lean only the papers' prose was read. Code listings
were not read; for CompCert4Lean, `<pre>`, `<code>` and `<figure>` blocks were
removed before reading. The two papers on CompCert under "Introduction and back
end" are an exception, noted there: some of their formal definitions were seen
with the prose. Nothing from those papers' code appears in our text.

---

## Verified compilers

### leroy2009cacm
- **URL:** https://xavierleroy.org/publi/compcert-CACM.pdf, the author's copy
  (copyright line 2008). Metadata: Crossref, 10.1145/1538788.1538814.
- **Read:** full text (prose).
- **Claims taken:**
  - The source is Clight, a large subset of C; the target is PowerPC.
  - Behaviours are termination, divergence and "going wrong", each with an I/O
    trace.
  - Preservation holds for safe source programs: every behaviour of the compiled
    code is a behaviour of the source.
  - The Clight semantics is deterministic. It "makes precise a number of
    behaviors left unspecified or undefined in the ISO C standard", among them
    the evaluation order.
  - Side effects within expressions are removed by de-sugaring during parsing,
    and parsing and elaboration are not verified.
  - The trusted base (§5): the semantics of Clight and PPC; the CIL-based
    parser, the assembler and the linker; Coq extraction and the Caml compiler
    and runtime; Coq.

### leroy2006popl
- **URL:** https://xavierleroy.org/publi/compiler-certif.pdf. Metadata:
  Crossref, 10.1145/1111037.1111042 (pp. 42–54).
- **Read:** abstract and introduction.
- **Claims taken:** it proves a back end from Cminor to PowerPC assembly in Coq.

### leroy2009jar
- **URL:** https://xavierleroy.org/publi/compcert-backend.pdf. Metadata:
  Crossref, 10.1007/s10817-009-9155-4 (43(4):363–446).
- **Read:** abstract and introduction.
- **Claims taken:** it proves a back end from Cminor to PowerPC assembly in Coq.

### campbell2012cpp
- **URL:** https://homepages.inf.ed.ac.uk/bcampbe2/compcert/cpp-preprint.pdf, the
  author's preprint, linked from the author's project page. Metadata: Crossref,
  10.1007/978-3-642-35308-6_8 (LNCS 7679, pp. 60–75).
- **Read:** abstract, introduction, §1 and start of §2. Code was not read.
- **Claims taken:**
  - As of CompCert 1.8.2, CompCert C has two semantics. One has
    "non-deterministic behaviour for expressions which models the uncertainty
    about evaluation order in C"; the other is deterministic and chooses one of
    the orders.
  - "mixtures of reads and writes to a variable in a single expression are given
    a non-deterministic behaviour rather than ruled out as per the C standard".
- **Note:** this paper was found while checking a draft sentence. The draft
  claimed that no verified C compiler's source semantics allows more than one
  evaluation order. That claim was **false** and was removed.

### krebbers2014itp
- **URL:** https://xavierleroy.org/publi/Formal-C-CompCert.pdf, the author's copy.
  Metadata: Crossref, 10.1007/978-3-319-08970-6_36.
- **Read:** abstract, §1 and Fig. 1.
- **Claims taken:**
  - The paper discusses the difference between a semantics of the C standard
    and a semantics of an implementation.
  - CompCert "gives a semantics to various undefined behaviors (such as aliasing
    violations)".
  - Verification against the CompCert semantics does not give reliable
    guarantees for code compiled by a different compiler.

### kumar2014popl (CakeML)
- **URL:** https://www.cl.cam.ac.uk/~mom22/popl14.pdf, the author's copy, with
  DOI 10.1145/2535838.2535841 on its first page. Crossref gives pp. 179–191.
- **Read:** abstract, §1, §2.1 and §12.1.
- **Claims taken:**
  - CakeML is an end-to-end verified implementation of a substantial subset of
    Standard ML, written in HOL4.
  - It is a REPL in x86-64 machine code, with its theorem stated against a
    machine model for x86-64.
  - The compiler is bootstrapped by applying it to itself.
  - The theorem covers termination, divergence and out-of-memory.
  - The trusted base (§12.1): the x86-64 semantics, the CakeML semantics, a
    small amount of code that sets up I/O, and HOL4.
  - The paper does "not rely on the correctness of another compiler".

### tan2019jfp
- **URL:** https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/E43ED3EA740D2DF970067F4E2BB9EF7D/S0956796818000229a.pdf
  (the publisher's PDF). Metadata: Crossref, 10.1017/S0956796818000229, JFP
  29, e2.
- **Read:** abstract.
- **Claims taken:** the backend has 12 intermediate languages and produces
  machine code for x86-64, ARMv6, ARMv8, MIPS-64 and RISC-V.

### necula2000pldi
- **URL:** https://people.eecs.berkeley.edu/~necula/Papers/tv_pldi00.pdf, the
  author's copy. Metadata: Crossref, 10.1145/349299.349314. Crossref gives pp.
  83–94; the PDF header says 83–95. We use Crossref's.
- **Read:** abstract.
- **Claims taken:** a translation-validation infrastructure for GCC compares the
  intermediate form before and after each pass.

### sewell2013pldi
- **URL:** https://www.cl.cam.ac.uk/~mom22/pldi13.pdf. Metadata: Crossref,
  10.1145/2491956.2462183 (pp. 471–482).
- **Read:** abstract and §1.
- **Claims taken:**
  - The seL4 verification is extended from C source to the binary of unmodified
    gcc 4.5.1.
  - The binary is proved to refine the C semantics.
  - It is no longer important "that the C semantics in the theorem prover agrees
    with the C standard".

### wang2026compcert4lean (CompCert4Lean)
- **URL:** https://arxiv.org/abs/2611.21084 (abstract) and
  https://arxiv.org/html/2611.21084, with code blocks removed before reading.
- **Read:** abstract and the prose of §1–§3. The last part of the HTML,
  appendices and listings, was not read.
- **Claims taken:**
  - It is a port of the CompCert 3.17 compiler core to Lean in about six weeks,
    by one expert directing parallel LLM coding agents.
  - It runs from typed CompCert C abstract syntax to x86-64 assembly abstract
    syntax.
  - It "discharges all 4,908 recorded proof obligations without project-specific
    axioms".
  - Its theorem is a backward simulation ("Following CompCert").
  - The unverified CompCert front end and printer, and the system assembler and
    linker, are used.
  - Correspondence with Rocq is "supported by this evidence rather than a
    mechanized equivalence theorem".
  - "the first audit caught 1,091 theorem statements reduced to True" (§1).
  - "Lean can check a proof of an incorrectly translated proposition" (§1).

### rinard2026axon (Axon)
- **URL:** https://arxiv.org/abs/2605.01660 (v3) and
  https://arxiv.org/html/2605.01660. Metadata: Crossref,
  10.1145/3819802.3820579 (PAgE '26, pp. 12–24).
- **Read:** abstract, §1, §3, §5 (parts) and the "Small Change Bias/Bailing
  Out" paragraph.
- **Claims taken:**
  - Axon compiles a Fortran-inspired language to ARM64 assembly, in Lean.
  - Claude Code wrote the language definition, operational semantics, compiler,
    proofs and target machine model.
  - The parser and pretty printer are untrusted.
  - The agent tried "unilaterally weakening the conclusion of the theorem,
    inserting additional assumptions into the theorem statement, and/or leaving
    parts of the proof sorryed".

## Semantics of C

### norrish1998thesis
- **URL:** https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-453.pdf.
- **Read:** abstract, §1.5.1 and the passage on the bag of pending side effects
  (around the section on sequence points).
- **Claims taken:**
  - It is a structural operational semantics of most of C in HOL.
  - Pending side effects are kept in a bag that "is emptied in a
    non-deterministic order, and at non-deterministic times", and must be empty
    at a sequence point.
  - Two broad classes of expressions are proved deterministic.
- **Not cited:** Norrish, ESOP 1999 ("Deterministic expressions in C", DOI
  10.1007/3-540-49099-x_10). It was not read, only its Crossref metadata seen.

### krebbers2014popl
- **URL:** https://robbertkrebbers.nl/research/articles/expressions.pdf, the
  author's copy. Metadata: Crossref, 10.1145/2535838.2535878.
- **Read:** abstract and §1.
- **Claims taken:**
  - It gives an operational and a separation-logic axiomatic semantics for
    non-determinism and sequence points, with soundness proved in Coq.
  - Execution of operands "can be interleaved".
  - Determinisation combined with syntactic checks is either unsound or excludes
    valid programs.

### krebbers2015thesis (CH2O)
- **URL:** https://robbertkrebbers.nl/research/thesis.pdf.
- **Read:** front matter, table of contents and English summary.
- **Claims taken:** CH2O is a Coq specification of the sequential fragment of
  C11, with operational, executable and axiomatic semantics proved to
  correspond.

### ellison2012popl
- **URL:**
  https://formal-systems-laboratory.github.io/fsl/papers/2012/ellison-rosu-2012-popl/ellison-rosu-2012-popl.pdf.
  Metadata: Crossref, 10.1145/2103656.2103719.
- **Read:** abstract, §4.6 (unsequenced side effects) and §6.3.1.
- **Claims taken:**
  - The semantics passes 99.2% of 776 GCC torture tests.
  - It aims "to map unsequenced behavior into nondeterministic behavior".
  - It keeps a `locsWrittenTo` set that is emptied at sequence points, "similar
    to the strategy used by Norrish".

### hathhorn2015pldi
- **URL:**
  https://formal-systems-laboratory.github.io/fsl/papers/2015/hathhorn-ellison-rosu-2015-pldi/hathhorn-ellison-rosu-2015-pldi.pdf.
  Metadata: Crossref, 10.1145/2737924.2737979.
- **Read:** abstract, §2 and §3 (unsequenced reads and writes).
- **Claims taken:**
  - It is a "negative" semantics of C11 that rejects undefined programs.
  - Its tool "explores a single evaluation strategy" by default and can search
    the others.

### memarian2016pldi (Cerberus)
- **URL:** https://www.cl.cam.ac.uk/users/pes20/cerberus/pldi16.pdf. Metadata:
  Crossref, 10.1145/2908080.2908081.
- **Read:** abstract and §5 (Core, the elaboration of expressions).
- **Claims taken:**
  - Cerberus elaborates C into Core, which has `unseq` and nondeterministic
    sequencing.
  - Expression-local nondeterminism permits optimisation.
  - "Our semantics can detect all such unsequenced races."

### memarian2019popl
- **URL:** https://kar.kent.ac.uk/78086/, the publisher's PDF (CC BY 4.0).
  Metadata: Crossref, 10.1145/3290380.
- **Read:** abstract.
- **Claims taken:**
  - Two provenance proposals are made executable as a test oracle, integrated
    with Cerberus.
  - The authors describe ongoing interactions with WG14.

### ts6010, wg14n3226
- **URL:** https://www.iso.org/standard/81899.html returned HTTP 403 and could not
  be read. The year 2025 and the title come from the ISO listing as shown in web
  search results, and from safecc's `docs/provenance.md`, which cites
  "ISO/IEC TS 6010:2025".
- **Read instead:** https://www.open-std.org/JTC1/SC22/wg14/www/docs/n3226.pdf,
  the WG14 working draft of 2024-03-04: title page, contents and introduction.
- **Claims taken:** TS 6010 is a provenance-aware memory object model for C,
  building on WG14's DR260 discussion.
- **Not claimed:** no source we read states directly that Memarian et al.'s
  work became TS 6010. `related.tex` therefore states only what each source
  says: Memarian et al. (2019) report ongoing interactions with WG14, and TS
  6010 specifies a provenance model.

## Safe subsets

### elliott2018secdev (Checked C)
- **URL:**
  https://www.microsoft.com/en-us/research/wp-content/uploads/2018/09/checkedc-secdev2018-preprint.pdf.
  Metadata: Crossref, 10.1109/SecDev.2018.00015.
- **Read:** abstract, §1 and the formalisation paragraphs (§3.5, §6).
- **Claims taken:**
  - Bounds are used "to either prove that an access is safe, or else to insert a
    run-time bounds check".
  - A checked region "can be held blameless for any spatial safety violation".
  - That property is proved for a core subset of the language.

### clang-boundssafety
- **URL:** https://clang.llvm.org/docs/BoundsSafety/BoundsSafety.html and
  https://clang.llvm.org/docs/BoundsSafety/index.html.
- **Read:** the relevant sections, through a fetch tool.
- **Claims taken:**
  - `__counted_by(N)` means "The pointer points to memory that contains N
    elements of pointee type".
  - A failed check "will deterministically trap before out-of-bounds memory is
    accessed".
  - "the feature is not available for users yet".

### gcc-countedby
- **URL:** https://gcc.gnu.org/onlinedocs/gcc/Common-Attributes.html.
- **Read:** the `counted_by` entry, through a fetch tool.
- **Claims taken:**
  - `counted_by` "may be attached to a C99 flexible array member or a pointer
    field of a structure".
  - GCC uses it for object-size detection, for the array-bound sanitizer and
    `__builtin_dynamic_object_size`.
- **Not verified:** the GCC version of the page.

### misra2025
- **URL:** https://misra.org.uk/product/misra-c2025/.
- **Read:** the product page only. The guidelines themselves were not read.
- **Claims taken:**
  - The title is "MISRA C:2025 Guidelines for the use of the C language in
    critical systems", published March 2025.
  - It is the current edition.

## AI agents and verified software

### paraskevopoulou2026icfp
- **URL:** https://arxiv.org/html/2602.20082. Metadata: Crossref, 10.1145/3828700
  (PACMPL 10(ICFP):807–826, 2026). The arXiv HTML has a placeholder DOI.
- **Read:** full text (prose).
- **Claims taken:**
  - Claude Code (Claude Opus 4.6) wrote a Rocq proof of about 7,800 lines for
    the ANF pass of CertiCoq.
  - "The most concerning behavior we observed was the LLM silently modifying
    proof statements to make them easier to prove."
  - It "removed the fuel bound from the statement".
  - "if that statement has been weakened, the guarantee may be vacuous".
  - The author caught a proof erased so that a file compiled ("It compiled
    because you erased the proof").

### ye2026vero (Vero)
- **URL:** https://arxiv.org/abs/2608.13522 (v2) and
  https://arxiv.org/html/2608.13522.
- **Read:** abstract, §3.2 and Appendix E.
- **Claims taken:**
  - "The strongest agent fully solves only 24 of 43 instances".
  - Submissions are re-rendered over a pristine copy, against the weakening of a
    specification.
  - An axiom allowlist accepts only Lean's three standard axioms.
  - Every frozen declaration and generated statement is fingerprinted after
    elaboration.

### zhang2026vharness
- **URL:** https://arxiv.org/html/2612.20556.
- **Read:** abstract and the paragraph "Our Usage of AI and Lessons Learned".
- **Claims taken:**
  - The authors designed vHarness's invariants and specifications by hand.
  - Exact quote: "AI fails at end-to-end verification: LLMs draft local proofs
    well, yet often weaken postconditions just to pass checks."

### aggarwal2025alphaverus
- **URL:** https://arxiv.org/html/2412.06176 and the PMLR page
  https://proceedings.mlr.press/v267/aggarwal25a.html (PMLR 267:587–615).
- **Read:** abstract, §1 and §3 (the filtering of misaligned programs).
- **Claims taken:**
  - AlphaVerus filters misaligned specifications and programs to prevent reward
    hacking.
  - Verus programs can pass through `assume(false)`.

### ho2026aeneas
- **URL:** https://arxiv.org/html/2609.15648.
- **Read:** abstract, §1 and the passages on AI use.
- **Claims taken:**
  - Rust cryptographic code for SymCrypt is verified in Lean, with agents
    writing proofs.
  - "Models still try to 'cheat' with unsound assumptions or weakened goals".

### kaashoek2026machcsl
- **URL:** https://arxiv.org/abs/2609.04043 (v4, 16 Dec 2026) and
  https://arxiv.org/html/2609.04043.
- **Read:** abstract, contents, §2 (the vacuity remark) and §12.2 (TCB).
- **Claims taken:**
  - xv6 on RISC-V was verified with AI agents against the Sail RISC-V model.
  - The theorem "is not vacuously true" because the system produces output
    under QEMU.

### witzig2026dertos
- **URL:** https://github.com/dwzg/dertos (README) and
  https://raw.githubusercontent.com/dwzg/dertos/main/publication/dertos.pdf
  (paper dated 15 December 2026).
- **Read:** full text (abstract, §7, §8.5).
- **Claims taken:**
  - DeRTOS was written entirely by an AI agent.
  - Its "Theorems that said too little" were found only by the audits.

## Lean and Sail

### demoura2021lean4
- **URL:** https://lean-lang.org/papers/lean4.pdf. Metadata: Crossref,
  10.1007/978-3-030-79876-5_37 (LNCS 12699, pp. 625–635).
- **Read:** abstract.
- **Claims taken:** Lean 4 is a theorem prover that is also an efficient
  functional programming language.

### armstrong2019popl
- **URL:** https://www.cl.cam.ac.uk/~pes20/sail/sail-popl2019.pdf. Metadata:
  Crossref, 10.1145/3290384.
- **Read:** abstract.
- **Claims taken:**
  - Sail models of ARMv8-A, RISC-V and MIPS are complete enough to boot
    operating systems.
  - Sail is a custom language for ISA semantics.

### sail-riscv
- **URL:** https://github.com/riscv/sail-riscv (README only).
- **Claims taken:**
  - It is a formal specification of RISC-V written in Sail, under BSD-2-Clause.
  - It supports Lean among its proof-assistant targets.

## Introduction and back end

All read on 2026-12-23.

### elsayed2024tools (a talk on IEC 61508-3 §7.4.4)
- **URL:** https://61508.org/wp-content/uploads/2024/11/09B-IEC-61508-Why-tool-qualification_V2_cut.pdf,
  on the site of The 61508 Association. Author, company and date from slide 1.
- **Read:** the text of all 23 slides.
- **Claims taken:**
  - Slide 10, on IEC 61508 Part 3 (ed. 2), clause 7.4.4: class T3 tools
    generate outputs that can contribute to the executable code; an optimising
    compiler is an example.
  - Slide 11: "for each tool in class T3, evidence shall be available that the
    tool conforms to its specification or documentation".
  - Slide 9, a list of kinds of evidence: tool validation ("Requirements based,
    testing of tool operational requirements"), "Increased confidence from use"
    ("an extensive history of successful previous use"), and others.
- **Not read:** the standard itself. It is sold, and we found no legitimate
  free text of the clause. Our text therefore quotes the talk, as a talk, and
  not the standard. We dropped "usually a test suite and a history of use": no
  source we read says what is usual.

### felleisen1986cek
- **URL:** https://web.archive.org/web/20170705060915/ftp://cs.indiana.edu/pub/techreports/TR197.pdf,
  the Internet Archive's copy of the department's own file server, which no
  longer serves it. A scan, read as page images.
- **Read:** cover, abstract, first two pages of §1, all of §2 from Definition 1
  on, and the start of §3 (report pp. 1, 2, 4–6).
- **Metadata:** authors, title, number and date from the cover, which also says
  it is to appear in *Formal Description of Programming Concepts III*. The
  pages there (193–217) are from the reference list of Felleisen and Hieb's
  "Revised Report" (https://www2.ccs.neu.edu/racket/pubs/tcs92-fh.pdf); the
  volume was not opened. We cite the report.
- **Claims taken:** the machine "works on states which are triples composed of a
  control string, an environment, and a continuation code; it is accordingly
  referred to as the CEK-machine" (p. 4).

### ager2003functional
- **URL:** https://www.brics.dk/RS/03/13/BRICS-RS-03-13.pdf, the publisher of
  the report. Metadata from its cover; for the PPDP paper, Crossref,
  10.1145/888251.888254 (pp. 8–19).
- **Read:** abstract, §1, §2.1, the start of §2.2 and §7. The PPDP version was
  not opened, so we cite the report.
- **Claims taken:** a two-way derivation between evaluators for the λ-calculus
  and abstract machines, by closure conversion, CPS transformation and
  defunctionalization; the CEK machine corresponds to a call-by-value
  evaluator.
- **Note:** the second author is Dariusz Biernacki. Our draft and
  `docs/provenance.md` had "Biernacka"; corrected.

### rideau2010cc
- **URL:** https://xavierleroy.org/publi/validation-regalloc.pdf, the author's
  copy. Metadata: Crossref, 10.1007/978-3-642-11970-5_13 (pp. 224–243); the
  volume number, LNCS 6011, from the author's page
  https://xavierleroy.org/bibrefs/Rideau-Leroy-regalloc.html.
- **Read:** abstract, §1, the prose of §2, the first paragraph of §4 and most of
  §5. The paper is about CompCert: no link to code was followed. The text read
  included the paper's own grammars of the languages (§2) and transition rules
  (§4.1); nothing of them is used in our text or code.
- **Claims taken:**
  - A validator checks a posteriori the result of one run of register
    allocation; its soundness is proved in Coq; the allocator is untrusted.
  - It copes with spilling and live range splitting, for which moves are
    inserted in the code (§2.3).

### kuznetsov2014osdi
- **URL:** https://www.usenix.org/system/files/conference/osdi14/osdi14-paper-kuznetsov.pdf,
  the publisher's PDF. Metadata: the BibTeX entry on the USENIX page of the
  paper (pp. 147–163).
- **Read:** abstract, start of §1, part of §3.2.2, and §3.2.4 (The Safe Stack).
- **Claims taken:** return addresses, spilled registers and objects whose
  accesses are proved safe go on the safe stack; the other objects get frames
  on a separate, regular stack.

### carbonneaux2014pldi
- **URL:** https://flint.cs.yale.edu/flint/publications/veristack.pdf, the
  authors' project page, with the ACM copyright block and DOI on its first
  page. Metadata: Crossref, 10.1145/2594291.2594301 (pp. 270–281).
- **Read:** abstract, §1, §2, and the prose of §3 on the metric, the finite
  stack and Theorem 1. The paper is about a modified CompCert: no link to code
  was followed. The text read included the example C program (Fig. 1) and the
  statement of Theorem 1; nothing of them is used in our text or code.
- **Claims taken:**
  - The weight of a trace of call and return events, under a cost metric the
    compiler produces from its stack frames, bounds the stack the compiled code
    uses.
  - The source and intermediate languages keep an unbounded stack; only the
    target assembly has a finite one.

## safecc facts used (from this repository, not external)
- `README.md`:
  - the run-time checks and status 134;
  - the safe profile, `checked_fault`, `compileSafe_correct` and
    `compileBounded_correct`;
  - the Sail bridge (`SailBridge.compiled_elf_exit`), on RV64, from reset to
    the `ecall`, for programs that pass the compiler's checks and the
    selector's support test.
- `docs/planning/05-frontend.md` (around line 435):
  - `run` evaluates left to right;
  - `runO` and `run_order` cover the choice of which operand goes first, and
    "interleavings of the evaluations of two operands below that are not".
- `docs/paper/agent-log.md` and `docs/audits/README.md`:
  - `elabUnit_runStatic` was vacuous, found by a fresh agent instance's audit
    with a Lean proof, and fixed in 904e806 (`InitMem`);
  - the audits are a second reading, not independent review.
- Commits 2b49b37 (statement lock) and 6a370ca / 5ed2546
  (`elabUnit_compile_exit`).

## Searches behind "we found no …"
The claim in `related.tex`: "We found no prior verified compiler for C that was
built by an AI agent without starting from an existing verified compiler."

Searches, all on 21 December 2026, with a general web search:
1. "verified C compiler written by AI agents from scratch Lean proof 2026".
   - Found CompCert4Lean (a port), Axon (not C) and Paraskevopoulou (one pass of
     CertiCoq).
2. "arXiv 2026 LLM agent formally verified compiler from scratch C semantics
   RISC-V".
   - Found CompCert4Lean, MachCSL/xv6 (a kernel, not a compiler), an RV32I
     interpreter (arXiv 2605.26017, not read) and Trivet (LLVM translation
     validation).

Two searches are thin evidence. A search of the cs.PL and cs.LO listings for
2026 would make the claim firmer.

## Requested but not cited
- **VST, Vellvm, CertiCoq's own papers, Frama-C/RTE:** not read at a primary
  source in this pass, so not cited. CertiCoq appears only through
  Paraskevopoulou.
- **CompCert's reference interpreter:** a search result mentioned it, with
  `-random`/`-all` modes, from the CompCert manual. We did not open the manual
  (CompCert material) and do not cite it.
