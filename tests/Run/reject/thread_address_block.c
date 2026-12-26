/* C17 6.6p9, 6.7.9p4: the address of an object of thread storage duration is no constant */
int main(void) { static _Thread_local int t; static int *p = &t; return 0; }
