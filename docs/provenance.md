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
