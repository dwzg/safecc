/* A function that is used and not defined (C17 6.9p5; the behaviour is undefined, and the program does not link). */
int f(int a); int main(void) { return f(0); }
