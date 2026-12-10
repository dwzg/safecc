# safecc

A formally verified C17 compiler for RISC-V, written and proved in Lean 4.
**Status: semantic foundation.** The repository has:
- C17 integer types and struct layout for RISC-V;
- a provenance-based memory model (TS 6010);
- an elaborated core language;
- an executable reference interpreter that detects UB;
- an abstract machine (small-step semantics), proved equivalent to the
  interpreter, against which compiler correctness will be stated;
- the first compiler pass (Flatten: expressions to three-address code over
  temporaries), proved correct by a forward simulation;
- the second pass (structured control, `goto` and `switch` to a
  control-flow graph), proved correct the same way; the two passes'
  theorems compose.

All of it is proved in part and differentially tested against gcc and clang.
There is no code generation yet.

**Goals:**
- **Conformance:** a conforming *freestanding* C17 implementation first,
  then C23.
- **Target:** RISC-V, RV64 first, then RV32.
- **The safe profile:** an end-to-end proof that the binary behaves as the C
  source, plus a profile under which accepted programs provably have no
  undefined behaviour (or trap deterministically).
- **MISRA:** MISRA C:2025 rule checking on top of the safe profile.
- **Qualification:** documentation aimed at IEC 61508-3 tool qualification.

## Build

Requires [elan](https://github.com/leanprover/elan). The Lean version is
pinned in `lean-toolchain`.

```
lake build                         # library and driver
lake test                          # unit tests
lake lint                          # trust linter on the verified library
scripts/ci.sh                      # everything CI runs
lake exe safecc --target-info rv64 # show the RV64 data model
```

## Documents
- [Foundational decisions](docs/planning/01-foundations.md): which C
  standard to target, MISRA, implementation language, self-hosting and
  trust.
- [Decisions, rounds 1–2](docs/planning/02-decisions.md): licence, scope,
  bounds-safety design, IEC 61508 plan.
- [Semantic foundation](docs/planning/03-semantics.md): design, what is
  proved, testing, next steps.
- [Compiler design](docs/planning/04-compiler.md): correctness theorem, proof
  method, pass pipeline.
- [Contributing](CONTRIBUTING.md): DCO, clean-room rule, trust discipline.
- [Safety manual](docs/safety-manual/README.md): outline and trusted base.
- [Provenance log](docs/provenance.md).

## Licence

Apache-2.0 WITH LLVM-exception. See [LICENSE](LICENSE).
