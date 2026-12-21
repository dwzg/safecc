# Audits of the theorem statements

Lean checks that every proof proves its statement. Nothing checks that a
statement says what it is meant to say. These audits read the statements of
the headline theorems, and the definitions they rest on, against the C
standard and the documents that describe their intent.

**Who did them.** Each audit was done by a fresh instance of the same AI
agent that wrote the code. It was given the repository and the questions,
but not the coordinator's view of the work, and it could not change the
repository. This makes an audit a second reading, not an independent review.

**What happens to the findings.** The coordinator checks each finding
against the code before acting on it. The fix for each finding, or the
reason it is left open, is recorded in the "Audit findings" section of
`docs/planning/08-open-work.md`.

| Date | Scope | Report |
|------|-------|--------|
| 2026-12-21 | Front end: `elabUnit_runStatic`, `elabUnit_run`, the surface semantics against C17 | `2026-12-21-front-end.md`; its Lean proof that `elabUnit_runStatic` was vacuous is `2026-12-21-vacuous.lean.txt` |
| 2026-12-21 | Back end and safe profile: `compile_correct`, `toRv_elf_exit_correct`, `compileSafe_correct`, `compileBounded_correct` | `2026-12-21-back-end.md` |
