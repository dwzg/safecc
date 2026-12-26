/* A switch that jumps past the declaration of an array (C17 6.8.4.2p7, the example): it is not set to 0. */
static int f(int k) {
    switch (k) {
        int a[2];
    case 0:
        a[0] = 1;
        return a[1];
    default:
        return 2;
    }
}
int main(void) { return f(0); }
