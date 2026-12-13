/* A negative index of an array (C17 6.5.6p8). */
static unsigned char buf[16];
static int at(int i) { return buf[i]; }
int main(void) { return at(3) + at(-1); }
