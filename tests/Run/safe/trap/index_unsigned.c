/* An index of an unsigned type that wraps to a large value
   (C17 6.2.5p9, 6.5.6p8). */
long t[8];
int main(void) {
    unsigned u = 0;
    u--;
    t[u] = 1;
    return 0;
}
