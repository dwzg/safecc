# Held-out programs

40 ordinary C17 programs, to measure how much C the compiler and the proved
fragment take that they were not extended for.

- **Who wrote them:** an AI agent told not to read this repository or to
  guess what safecc supports. It fixed the topics (`TOPICS.md`) before it
  wrote any code. It was told that the programs would measure a tool. It
  is a model of the same family that writes safecc, so this is not an
  independent sample of C in use.
- **Checks:** each program returns the status in `EXPECTED.tsv` with clang
  at `-O0` and `-O2`, with either signedness of `char`, and runs clean under
  the address and undefined-behaviour sanitizers.
- **Order:** the programs were committed before safecc was run on any of
  them. The first measurement is reported whatever it is.
- **Counting, fixed before the first measurement:** all 40 count.
  `arena.c` keeps objects of other types in a static array of
  `unsigned char`, as arenas do; read strictly, that is undefined
  (§6.5p7). It is counted and named where the count is given.
- **Use:** once the fragment or the compiler is extended because of a
  program here, the corpus is no longer held out, and later counts must
  say so. Do not change a program to make it pass.
