/* The program refers to a function that it does not define before a local object
   hides it (C17 6.9p5; the behaviour is undefined, and it does not link). */
int f(int a); int main(void) { int r = f(0); int f = 1; return r + f; }
