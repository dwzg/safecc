/* An else belongs to the nearest if before it that has none (C17 6.8.4.1p3),
   also through other statements, and not to one in a do statement or a block. */
static int one(int a, int b) { if (a) if (b) return 1; else return 2; return 3; }
static int loop(int a, int b) { if (a) while (b) if (b > 1) return 4; else return 5; return 6; }
static int label(int a, int b) { if (a) l: for (; b; b = 0) if (b > 1) return 7; else b = 5; else return 8; return 9; }
static int block(int a, int b) { if (a) { if (b) return 1; } else return 2; return 3; }
static int inside(int a, int b) { if (a) do if (b) return 1; while (0); else return 2; return 3; }

int main(void) {
  int r = one(1, 0) + 10 * one(0, 1);                            /* 2 + 30 */
  r += loop(1, 1) + loop(0, 1);                                  /* 5 + 6 */
  r += block(1, 0) + block(0, 1) + inside(1, 0) + inside(0, 0);  /* 3 + 2 + 3 + 2 */
  return r + label(1, 1);                                        /* 9 */
}
