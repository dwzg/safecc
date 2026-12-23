/* Parameters declared with typedef names of array types, of any element type
   (C17 6.7.6.3p7, 6.7.8p3): adjusted to pointers to the elements, with the
   qualifiers of the elements (6.7.3p9); arrays of such arrays; prototypes. */
#define N 3
typedef double matrix[N][N];
typedef double vector[N];
struct p { int x, y; };
typedef struct p pts[4];
typedef union { int i; char c[4]; } us[2];
typedef char open[];

static double trace(matrix, int);
static double row_sum(vector rows[N], int i);

static void scale(matrix a, double k) { for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i][j] *= k; }
static double trace(matrix a, int n) { double t = 0; for (int i = 0; i < n; i++) t += a[i][i]; return t; }
static double row_sum(vector rows[N], int i) { double s = 0; for (int j = 0; j < N; j++) s += rows[i][j]; return s; }
static double at(const matrix a, int i, int j) { return (*(a + i))[j]; }
static double dot(const vector a, const vector b) { double s = 0; for (int i = 0; i < N; i++) s += a[i] * b[i]; return s; }
static int sum(pts a) { int s = 0; for (int i = 0; i < 4; i++, a++) s += a->x * a->y; return s; }
static int first(us u, open s) { u++; return u->i + s[1]; }
static int size(matrix a) { return sizeof a == sizeof(double *) && sizeof *a == N * sizeof(double); }

int main(void) {
  matrix m = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 } };
  pts q = { { 1, 2 }, { 3, 4 }, { 5, 6 }, { 7, 8 } };
  us u = { { 1 }, { 2 } };
  int r = 0;
  scale(m, 2);                                     /* the caller's array */
  r += (int)trace(m, N);                           /* 30 */
  r += (int)row_sum(m, 1);                         /* 30 */
  r += (int)at((const double (*)[N])m, 2, 1);      /* 16 */
  r += (int)dot(m[0], m[0]);                       /* 56 */
  r += sum(q);                                     /* 100 */
  r += first(u, (char[]){ 1, 2 }) + size(m);       /* 4 + 1 */
  return r;
}
