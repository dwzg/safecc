/* Arrays of automatic storage duration that loops assign (C17 6.2.4p6,
   6.8.5.3p1): counting down, by steps of two, an array of arrays, and a
   counter declared before the loop. Each loop has a constant start, a
   condition on the counter and a constant step, and its body leaves the
   counter alone, so the check follows it iteration by iteration. */
int main(void) {
    int up[8];
    for (int i = 7; i >= 0; i--) up[i] = 7 - i;
    unsigned char pairs[6];
    for (int i = 0; i < 6; i += 2) {
        pairs[i] = (unsigned char)i;
        pairs[i + 1] = (unsigned char)(i * 3);
    }
    int grid[3][5];
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 5; c++) grid[r][c] = r * 5 + c;
    long sq[5];
    int k;
    for (k = 0; k < 5; k++) sq[k] = (long)k * k;
    int s = 0;
    for (int i = 0; i < 8; i++) s += up[i];
    for (int i = 0; i < 6; i++) s += pairs[i];
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 5; c++) s += grid[r][c];
    for (int i = 0; i < 5; i++) s += (int)sq[i];
    /* 28 + 24 + 105 + 30 = 187 */
    return s - 100;
}
