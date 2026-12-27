# Plan: 40 programs, 40 kinds of programmers

Written before any code. S = 30 to 100 lines, M = 100 to 250, L = 250 to 500.
Each program is one file, C17, freestanding, result in the exit status.

| NN | Name | Size | Programmer | What they write |
|----|------|------|------------|-----------------|
| 01 | student_textbook | S | Student with a textbook from the 1980s | Temperature table, counting words, reversing strings, globals and int everywhere |
| 02 | contest | S | Contest solver | Several short tasks in one file: sieve, modular power, knapsack; short names, big global arrays |
| 03 | firmware_ring | M | Firmware engineer | UART driver over a simulated register block, ring buffer, state machine |
| 04 | unix_wc | M | Unix utility author | Counting lines, words and bytes and folding lines, option parsing with argv from a table |
| 05 | game_tiles | L | Game programmer (2D, C99 style) | Fixed-timestep game loop, entities, tile collisions, fixed-point vectors, RNG |
| 06 | numeric_lu | M | Numerical scientist | LU decomposition with pivoting, residual norms, Newton sqrt, doubles |
| 07 | driver_blk | L | Kernel and driver developer | Block device queue, intrusive lists, ops tables, goto cleanup, negative errno codes |
| 08 | lib_strbuf | L | Library maintainer with a public header style | String builder with a header section, opaque type, version macros, error enum, documentation comments |
| 09 | teacher_bst | M | Teacher of data structures | Binary search tree and traversals with heavily commented code, nodes from a pool |
| 10 | security_tlv | L | Security engineer | Bounds-checked parser of a TLV certificate-like format, explicit overflow checks |
| 11 | emu_8bit | L | Hobbyist emulator author | Small 8-bit CPU with flags, opcode table, test ROM |
| 12 | db_btree | L | Database person | B+ tree on fixed pages, slotted records, range scan |
| 13 | compiler_pascal | L | Compiler student | Lexer, recursive descent, bytecode generation and stack machine for a tiny language |
| 14 | port_oldcode | M | Someone porting old code | K&R-era inventory program brought to prototypes, with old portability macros left in |
| 15 | test_engineer | M | Test engineer | A small unit test framework and a table-driven suite for a date library |
| 16 | audio_synth | S | Audio programmer | Oscillators, envelope, biquad filter, float buffers, peak and RMS |
| 17 | net_ipv4 | M | Network programmer | Building and parsing IPv4 and UDP headers, checksums, byte order |
| 18 | macro_lover | M | Someone who loves macros | X-macros, generic containers by macro, token pasting |
| 19 | macro_hater | S | Someone who hates macros | Fractions with enums, static const and inline functions, no preprocessor beyond include |
| 20 | crypto_hash | M | Cryptography implementer | SHA-256 and HMAC, constant-time compare |
| 21 | embedded_pid | S | Control engineer | Fixed-point PID loop with a simulated plant |
| 22 | alloc_author | L | Allocator author | Free-list heap with coalescing in a static arena, alignment, consistency check |
| 23 | shell_glob | S | Unix shell tinkerer | Glob matching with sets, table of patterns |
| 24 | bignum_hobby | M | Recreational mathematician | Big integers in base 10^9: factorial, Fibonacci, digit sums |
| 25 | graphics_raster | M | Demoscene and graphics coder | Software rasteriser: lines, triangles, blending into a frame buffer |
| 26 | bank_cobol | S | Business programmer who came from COBOL | Ledger with fixed records, amounts in cents, interest and rounding |
| 27 | chess_moves | M | Chess programmer | Bitboards, knight and king attacks, sliding moves, perft of a small position |
| 28 | regex_engine | S | Fan of automata theory | Thompson construction and NFA simulation |
| 29 | proto_printf | L | Libc implementer for small systems | snprintf with varargs, plus strtol and friends |
| 30 | rtos_sched | M | RTOS developer | Cooperative scheduler with priorities, timers, semaphores and protothread-like tasks |
| 31 | bioinf_align | S | Bioinformatician | Global sequence alignment by dynamic programming, scoring matrix |
| 32 | compress_huff | L | Data compression enthusiast | LZ77 and canonical Huffman coding, round trip |
| 33 | sci_nbody | S | Physics graduate student | Leapfrog integration of a few bodies, energy drift |
| 34 | modern_c17 | S | Programmer keen on modern C | Compound literals, designated initialisers, generic selection, static assertions |
| 35 | sort_collector | M | Algorithm course assistant | Six sorts through function pointers, stable check, counted comparisons |
| 36 | sat_solver | S | Formal methods student | DPLL solver on small CNF formulas, pigeonhole and colouring |
| 37 | json_lib | L | Web backend developer who has to write C | JSON parser to a tree and serialiser |
| 38 | puzzle_oneliner | S | Lover of terse code | Queens, collatz, bit tricks, comma operators and conditional chains |
| 39 | misra_auto | L | Automotive engineer under coding rules | Door and window controller with single exits, explicit casts, unsigned suffixes, fault log |
| 40 | lisp_tiny | L | Lisp enthusiast | Tiny Lisp reader and evaluator with tagged cells and closures |

## Changes to the plan

No topic, programmer or program was replaced. Lengths that came out over the
planned class: 13 has 521 lines instead of at most 500; some of the short ones
have 101 to 123 lines instead of at most 100 (16, 23, 26, 28, 36); 03 and 14
have a few lines over 250.
