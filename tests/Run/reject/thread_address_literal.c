/* C17 6.6p9, 6.7.9p4: the address of an object of thread storage duration is no constant */
_Thread_local int t; int **p = &(int *){ &t }; int main(void) { return 0; }
