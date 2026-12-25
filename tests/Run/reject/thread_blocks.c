/* C17 6.7.1p3: _Thread_local on every declaration of the object or on none */
int f(void) { extern _Thread_local int t; return t; } int g(void) { extern int t; return t; } int main(void) { return 0; }
