/* Objects of static storage duration of pointer type (C17 6.2.4p3) that
   the program reads and does not assign: a null pointer (6.7.9p10) or the
   address of an object of static storage duration, or of a part of one,
   of the type the pointer points to (6.6p9, 6.7.9p11). What they point to
   is read, assigned and passed; a string literal is such an array
   (6.4.5p6). */
struct pair { int a; int b[3]; };

static struct pair v = {1, {2, 3, 4}};
static int t[4] = {5, 6, 7, 8};
static int g;
static int *gp = &g;
static int *gq = &t[2];
static int *gr = &v.b[1];
static const char *gs = "safe";
static const int *gn;
static int *gz = 0;

static void set(int *p, int x) { *p = x; }

static void bump(void) { *gp += 10; }

int main(void) {
  set(gp, 4);                               /* g == 4 */
  bump();                                   /* g == 14 */
  *gq += 1;                                 /* t[2] == 8 */
  int *q = gr;
  *q = *q * 2;                              /* v.b[1] == 6 */
  int r = g + t[2] + v.b[1] + (*gs == 's'); /* 14 + 8 + 6 + 1 */
  if (gn)
    r += *gn;
  if (gz)
    r += *gz;
  if (gp == &g)
    r += 100;
  return r;                                 /* 129 */
}
