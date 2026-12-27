# Held-out programs, third corpus

40 ordinary C17 programs (9,767 lines) by forty kinds of C programmers, written on
2026-12-27 when all 80 programs of `tests/Heldout` and `tests/Heldout2` were in the
proved fragment and could not measure anything new.

- **Who wrote them:** an AI agent told not to read this repository, or to find out or
  guess what the tool supports. It fixed the plan (`TOPICS.md`) before it wrote any code: a
  kind of programmer for each program, with the habits of such a person (a student with a
  textbook of the 1980s, a firmware engineer, somebody who ports old code, and so on),
  where the second corpus had forty topics. The brief named no construct of C. It is a model of
  the same family that writes safecc, so this is not an independent sample of C in use.
- **How blind:** not strictly. Before it began, the environment had put the project's
  `CLAUDE.md`, an index of notes of four lines, the branch name and the titles of five
  commits into its context. The titles speak of registers of devices, of volatile bit-fields
  and pointers "in the fragment", and of mutants. It opened no file of the project and did not run safecc.
- **What the brief excluded:** compiler extensions, headers that a freestanding implementation does
  not have, undefined behaviour, and results that depend on the sizes of `long` or pointers or on the
  signedness of `char`. It also asked that gcc and clang accept each program with `-pedantic-errors`;
  because of that `01` has `int main(void)` where its author had written `int main()`, a very common
  form in such code.
- **Checks:** each program returns the status in `EXPECTED.tsv` with clang and gcc 14 at `-O0`,
  `-O2` and `-O3`, on 64-bit ARM, 32-bit ARM and i686, with either signedness of `char`, and is
  clean under the address, undefined-behaviour and memory sanitizers.
- **Order:** the programs are committed before safecc is run on any of them. The first
  measurement is reported whatever it is.
- **Counting, fixed before the first measurement:** all 40 count, on RV64 and on RV32. What a strict
  reader might object to: `08` hands out structures from a declared array of `unsigned char`, as
  allocators do, against the rule on effective types (6.5p7); `25` shifts negative integers right and
  `29` (`37` perhaps) converts values out of range to `signed char` or `char`, which the
  implementation defines; several take `int` for 32 bits and letters for contiguous.
- **Use:** once the fragment or the compiler is extended because of a program here, the
  corpus is no longer held out, and later counts must say so. Do not change a program to
  make it pass.
