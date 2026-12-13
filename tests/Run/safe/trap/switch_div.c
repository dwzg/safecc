/* Division by zero (C17 6.5.5p5) at a label of a switch. */
static int f(int op, int a, int b) {
    switch (op) {
    case 0: return a + b;
    case 1: return a / b;
    default: return 0;
    }
}

int main(void) {
    int r = f(0, 4, 0);
    r += f(1, 4, 0);
    return r;
}
