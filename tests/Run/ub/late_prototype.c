/* C17 6.5.2.2p6: the prototype that follows converts no argument of the call */
int f();
int main(void) { return f(42.0); }
int f(int a) { return a; }
