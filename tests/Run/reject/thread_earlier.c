/* C17 6.7.1p3: _Thread_local on every declaration of the object or on none */
_Thread_local int x; extern int x;
int main(void) { return 0; }
