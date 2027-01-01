/* A function with a prototype, defined with an identifier list (C17 6.9.1p6, 6.7.6.3p15);
   and declarations whose variable has the name of its tag (6.2.3p1). */
typedef unsigned int word;
struct pair { int a; long b; };

static int add(short *, word, struct pair);
long call(int);

long call(int k) { short s = 30; struct pair pair = { 1, 2 }; return add(&s, k, pair) + add(&s, 2.9, pair); }

static int add(p, n, q)
  register short *p;
  struct pair q;
  word n;
{
  *p += n;
  return *p + q.a * 2 + (int)q.b;
}

static struct pair swap(struct pair p) { struct pair r = { (int)p.b, p.a }; return r; }
struct pair *pair = &(struct pair){ 3, 4 };

static int last(void) { return pair->a + (int)pair->b; }

int main(void) {
  int r = (int)call(1);                                 /* 31 + 4 + 33 + 4 = 72 */
  struct pair pair = swap((struct pair){ 5, 6 });       /* 6, 5 */
  struct pair origin = (struct pair){ 7, 8 };
  return r - pair.a * (int)pair.b - origin.a + last();  /* 72 - 30 - 7 + 7 */
}
