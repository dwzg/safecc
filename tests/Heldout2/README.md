# Held-out programs, second corpus

40 ordinary C17 programs (12,826 lines), written when all 40 of
`tests/Heldout` had come into the proved fragment and that corpus could not
measure anything new. They measure how much C the compiler and the proved
fragment take that they were not extended for.

- **Who wrote them:** an AI agent told not to read this repository, or to
  find out or guess what the tool supports. It fixed the topics (`TOPICS.md`)
  before it wrote any code. It is a model of the same family that writes
  safecc, so this is not an independent sample of C in use.
- **How blind:** not strictly. The agent reported that the environment had
  put the project's `CLAUDE.md`, an index of notes and the titles of recent
  commits into its context before it started, so that it knew that the tool
  is a C compiler for RISC-V, and had seen words like "variadic" and
  "volatile 64-bit objects on RV32". It says that it did not choose topics or
  code with that in mind. The brief also asked for different styles, and gave
  as examples callbacks, tables, unions and bit-fields, floating point, and
  `goto` for cleanup, where natural.
- **Checks:** each program returns the status in `EXPECTED.tsv` with gcc 14
  at `-O0` and `-O2` and clang, on 64-bit and 32-bit targets, with either
  signedness of `char`, and runs clean under the address and
  undefined-behaviour sanitizers.
- **Order:** the programs are committed before safecc is run on any of
  them. The first measurement is reported whatever it is.
- **Counting, fixed before the first measurement:** all 40 count, on RV64
  and on RV32. What a strict reader might object to: `13` steps from a member
  to the structure that contains it, `39` casts between a structure and its
  first member (allowed by §6.7.2.1p15), `14` hands out memory from a
  declared array but stores only bytes there.
- **Use:** once the fragment or the compiler is extended because of a
  program here, the corpus is no longer held out, and later counts must
  say so. Do not change a program to make it pass.
