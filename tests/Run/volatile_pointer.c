/* Volatile objects of pointer and floating types (C17 6.7.3p7): read,
   written, and updated by ++, -- and compound assignment; through members
   and through a volatile lvalue for an object that is not volatile. */
int x[4] = {1, 2, 3, 4};
int *volatile gp = x;
volatile double gd = 1.5;
volatile float gf;
static int twice(int v) { return 2 * v; }
int (*volatile fp)(int) = twice;
struct s { int *volatile p; volatile double d; int n; };
int main(void) {
  int r = 0;
  int *volatile p = &x[1];
  r += *p + *gp;                 /* 3 */
  p++; r += *p;                  /* 6 */
  p += 1; r += *p--;             /* 10 */
  r += *--p;                     /* 12 */
  gp = p + 2; r += *gp;          /* 16 */
  r += p == &x[1];               /* 17 */
  gd += 2.25; gd *= 2; r += (int)gd;   /* 7.5 -> 24 */
  gf = gd; gf++; r += (int)gf;   /* 8.5 -> 32 */
  --gd; r += gd == 6.5;          /* 33 */
  r += fp(4);                    /* 41 */
  fp = twice; r += (*fp)(1);     /* 43 */
  struct s s = { x, 0.5, 1 }, *q = &s;
  q->p += 3; r += *q->p;         /* 47 */
  q->d = q->d + s.n; r += (int)(q->d * 2);   /* 50 */
  int *volatile *pp = &p;        /* a volatile lvalue for an object */
  *pp = &x[3]; r += **pp;        /* 54 */
  volatile int vi = 5; vi += 2.6; r += vi;   /* 7 -> 61 */
  return r;
}
