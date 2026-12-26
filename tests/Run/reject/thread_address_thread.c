/* C17 6.6p9, 6.7.9p4: the address of an object of thread storage duration is no constant */
_Thread_local int t; _Thread_local int *p = &t; int main(void) { return 0; }
