/* The same tag in the elements of the array that the parameter points to (C17 6.2.1p4, 6.7.2.3p8, 6.5.2.2p2). */
int f(struct late *(*cb)[2]);
struct late { int x; };
int main(void) { struct late l = { 0 }, *q[2] = { &l, &l }; return f(&q); }
int f(struct late *(*cb)[2]) { return (*cb)[1]->x; }
