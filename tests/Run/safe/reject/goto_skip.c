/* A goto that jumps past the assignment of an object the code after its
   label reads (C17 6.8.6.1, 6.3.2.1p2). */
int main(void) {
    int c = 1;
    int x;
    if (c) goto l;
    x = 1;
l:
    return x;
}
