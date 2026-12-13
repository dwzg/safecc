/* A pointer to a pointer. */
static int f(int **p) { return 1; }
int main(void) { return f(0); }
