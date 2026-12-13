/* A store through an index that an earlier store made too large
   (C17 6.5.6p8). */
static int next[5] = {1, 2, 3, 4, 5};
int main(void) {
    int i = 0;
    int n = 0;
    while (n < 100) { i = next[i]; n++; }
    return n;
}
