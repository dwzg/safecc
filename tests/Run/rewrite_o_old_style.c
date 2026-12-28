/* Definitions with an identifier list (C17 6.9.1p6) that every use in the unit
   calls with as many arguments (6.5.2.2p6): the promoted types of the arguments
   agree with those of the parameters. */
typedef unsigned char u8;
struct pt { int x, y; };
enum { N = 4 };

static int weigh();                     /* no prototype before the definition */
char *skip();

int length(s)
char s[];
{
  int i = 0;
  while (s[i]) ++i;
  return i;
}

void swap(v, i, j)
int v[], i;
int j;
{
  int t = v[i];
  v[i] = v[j];
  v[j] = t;
}

int biggest(a, b) int a, b; { return a > b ? a : b; }
struct pt mirror(p) struct pt p; { struct pt q; q.x = p.y; q.y = p.x; return q; }
double half(x) double x; { return x / 2; }

static int early(void) { return weigh(200, 3, 1.5f, 'a'); }  /* 200 + 3 + 3 + 97 */

/* parameters whose types are not their promotions (6.9.1p10) */
static int weigh(a, b, f, c)
u8 a;
short b;
float f;
register char c;
{
  return a + b + (int)(f * 2) + c;
}

char *skip(s, n) char *s; unsigned n; { while (n-- > 0 && *s) s++; return s; }
int sum(v, n) const int v[N]; int n; { return n == 0 ? 0 : v[n - 1] + sum(v, n - 1); }
int zero(p, n) void *p; unsigned long n; { char *c = p; while (n--) *c++ = 0; return *(char *)p; }

int main(argc, argv)
int argc;
char **argv;
{
  int v[N] = { 1, 2, 3, 4 };
  short s = 7;
  u8 b = 9;
  char buf[6] = "abcde";
  struct pt p = { 3, 5 };
  swap(v, 0, N - 1);
  if (v[0] != 4 || v[3] != 1 || sum((const int *)v, N) != 10) return 1;
  if (biggest(s, b) != 9 || biggest(-1, biggest(2, 'c')) != 'c') return 2;
  if (length("hello, world") != 12 || length(buf) != 5) return 3;
  if (length(skip(buf, 2u)) != 3 || zero(buf, 1ul) || length(buf)) return 4;   /* a char * for a void * */
  p = mirror(mirror(mirror(p)));
  if (p.x != 5 || p.y != 3) return 5;
  if (half(9.0) != 4.5 || half(1.0f) != 0.5) return 6;
  if (early() != 303 || weigh(300, 70000, 2.0, 1) != 44 + 4464 + 4 + 1) return 7;
  if (zero((void *)v, (unsigned long)sizeof v) || v[2]) return 8;
  return 42 + (argc > 100) + (argv == 0 && argc > 100);
}
