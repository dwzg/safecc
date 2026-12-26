/* A scalar whose address is not taken: reading it before it is assigned is undefined (C17 6.3.2.1p2). */
int main(void) {
    int x;
    if (0) x = 1;
    return x;
}
