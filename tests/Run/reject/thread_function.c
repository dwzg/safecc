/* C17 6.7.1p4: _Thread_local is not for a function */
_Thread_local int f(void);
int main(void) { return 0; }
