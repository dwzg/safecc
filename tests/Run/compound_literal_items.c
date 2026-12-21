/* Compound literals (C17 6.5.2.5p5): one object per literal, of the
   enclosing block, initialized each time the literal is evaluated; a
   block item with one literal (in an expression statement, a return
   statement or a declaration) and items with several. */
struct s { int a, b; };

static int f(int x) { return *&(int){ x + 1 }; }
static int g(int x) { int *p = &(int){ x }; *p += 2; return *p; }
static int h(void) { return (struct s){ .b = 3 }.a + (struct s){ .b = 4 }.b; }

int main(void) {
  int r = 0;
  int *p = &(int){ 3 };                         /* a declaration */
  r += *p;                                      /* 3 */
  *p = 7;
  r += *p;                                      /* 7 */
  p = &(int){ 1 };                              /* an expression statement */
  r += *p;                                      /* 1 */
  r += f(4) + g(5);                             /* 5 + 7 */
  r += h();                                     /* 4 */
  int *q = 0, n = 0, i = 0;
again:;
  int *t = &(int){ i };                         /* the same object each time */
  if (q && q == t && *q == i) n++;
  q = t;
  r += *t;                                      /* 0 + 1 + 2 */
  if (++i < 3) goto again;
  r += n;                                       /* 2 */
  int *a = &(int){ 10 }, *b = &(int){ 20 };     /* two literals in one item */
  r += *b - *a;                                 /* 10 */
  r += sizeof (int[]){ 1, 2, 3 } / sizeof (int); /* 3: a literal not evaluated */
  if (r) r += (int){ 2 };                       /* in a substatement: 2 */
  {
    struct s *u = &(struct s){ 5, 6 };
    u->a += (int){ 1 };                          /* 6 */
    r += u->a + u->b;                           /* 12 */
  }
  return r;
}
