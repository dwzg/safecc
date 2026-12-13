/* A negative shift count (C17 6.5.7p3). */
int n = -1;
int main(void) { unsigned x = 1; return (x >> n) & 1; }
