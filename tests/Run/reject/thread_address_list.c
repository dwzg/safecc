/* C17 6.6p9, 6.7.9p4: the address of an object of thread storage duration is no constant */
_Thread_local int t; int main(void) { static struct { int n; int *p[2]; } s = { 1, { 0, &t } }; return s.n; }
