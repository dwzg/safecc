/* C17 6.5.2.2p9: the function has a parameter int (*)[3] and is called as one with a
   parameter int (*)[4]. Both are compatible with int (*)[], but not with each other
   (6.7.6.2p6). */
typedef int (*four)[4];
typedef int fn(four);
static int three(int (*a)[3]) { return (*a)[2]; }
int main(void) { int m[4] = { 1, 2, 3, 4 }; fn *f = (fn *)three; return f(&m); }
