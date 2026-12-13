/* A shift count equal to the width (C17 6.5.7p3). */
int n = 32;
int main(void) { int x = 1; return (x << n) & 1; }
