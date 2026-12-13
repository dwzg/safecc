/* Signed overflow (C17 6.5p5) in an object of static storage duration. */
static int total = 2147483000;

static void add(int n) { total += n; }

int main(void) {
    for (int i = 0; i < 10; i++) add(100);
    return total & 1;
}
