/* An empty string literal (C17 6.4.5) in a program with compound literals
   (C17 6.5.2.5), whose objects are other objects: of a statement in a
   statement, several in a statement, at file scope and as arguments. */
struct p { int a, b; };
static const char *const e = "";
static struct p g;
static int *fs = (int[]){7, 8};

static int f(const int *p, const char *s) { return *p * 10 + (s[0] != 0); }
static int h(struct p v, const char *s) { return v.a - v.b + s[0]; }
static int k(int a, const char *s) { return a * 2 + (sizeof "" == 1) + s[0]; }

int main(void) {
  int x = 3, r = 0;
  if (x) g = (struct p){x, 4};
  r += g.a * 10 + g.b;                     /* 34 */
  if (x) x = (int){x + 4};
  while (x < 9) x += *&(char){1};
  r += x;                                  /* 43 */
  r += f((int[]){3}, "") + h((struct p){5, 3}, "") + k((int){2}, "");   /* 80 */
  x = (int){x + 1} + (int){1};
  return r + x + fs[1] - fs[0] + e[0];     /* 92 */
}
