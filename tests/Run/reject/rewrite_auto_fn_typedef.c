/* A function that is declared in a block with auto, by a typedef name (C17 6.7.1p7). */
typedef int fn(void); int main(void) { auto fn f; return 0; }
