# Topics (fixed before any code was written)

01 uart_driver: interrupt-driven UART driver with ring buffers against a simulated register block
02 hdlc_link: HDLC-style byte-stuffed framing, CRC-16 and a small retransmitting link layer
03 ipv4_responder: Ethernet/ARP/IPv4/ICMP/UDP mini stack answering requests
04 lzss_codec: LZSS compressor and decompressor with hash chains and a bit stream
05 myers_diff: line diff with Myers' O(ND) algorithm, edit script and patch
06 chacha20_poly1305: authenticated encryption
07 sha256_hkdf: SHA-256, HMAC and HKDF key derivation
08 json_reader: JSON parser into an arena-backed tree, with path queries
09 ini_config: INI configuration loader driven by a schema table
10 nfa_regex: regular expression compiler and Thompson/Pike NFA simulation
11 tiny_lisp: Lisp interpreter with a mark-and-sweep garbage collector
12 expr_vm: expression language compiled to bytecode for a stack machine
13 avl_intrusive: intrusive AVL tree used as an address-range map
14 tlsf_alloc: two-level segregated-fit memory allocator over a static pool
15 astar_grid: A* path finding on a weighted grid with an indexed binary heap
16 hull_geometry: convex hull, polygon area, calipers and point location
17 fft_spectrum: radix-2 FFT, window and peak detection in double precision
18 least_squares: polynomial fitting by Householder QR
19 pid_motor: fixed-point PID controller with a simulated DC motor
20 othello_ai: Othello bitboard move generator and alpha-beta search
21 rtos_sched: priority scheduler with semaphores, queues and priority inheritance (simulated tasks)
22 tcp_fsm: TCP connection state machine, two endpoints over a lossy wire
23 calendar_dates: civil date arithmetic, ISO weeks, holidays and recurrences
24 loan_ledger: decimal money, amortisation schedule and double-entry ledger
25 reed_solomon: Reed-Solomon error-correcting code over GF(256)
26 btree_index: B-tree index over fixed-size pages with range scans
27 mini_printf: printf-style formatter with a sink callback
28 archive_reader: archive container reader with an error-reporting framework and cleanup paths
29 strbuf_tests: unit-test harness with fixtures exercising a string-builder library
30 ima_adpcm: IMA ADPCM audio codec with a synthesised test signal
31 lru_cache: LRU cache with hash index and pluggable backing store
32 bignum_rsa: multi-precision arithmetic, Montgomery exponentiation, toy RSA
33 markdown_html: Markdown subset to HTML converter
34 cpu6502: 8-bit CPU emulator running small machine-code programs
35 raster_canvas: line, circle, fill and blit on a 1-bpp canvas, with run-length export
36 kalman_tracker: Kalman filter tracking noisy positions in single precision
37 utf_transcode: UTF-8/UTF-16 transcoding with validation and simple case folding
38 elevator_sim: discrete-event simulation of a lift group
39 table_query: in-memory relational tables with filter, join and aggregate operators
40 i2c_sensor: I2C bus and pressure/temperature sensor driver with bit-field registers and calibration
