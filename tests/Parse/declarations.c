/* Declarations (C17 6.7): every production of A.2.2 the parser accepts. */
typedef unsigned long size_t;
typedef int T, *PT, AT[3], FT(int);
typedef struct node { int v; struct node *next; } node;

extern int e1;
static int s1 = 1, s2;
int a1[3], a2[] = { 1, 2, 3 }, a3[2][3], a4[sizeof(int) * 2];
const int c1 = 1;
volatile int v1;
int *const cp = &s1;
const int *restrict pc;
int *volatile *const *ppp;
signed char sc; unsigned char uc; short sh; unsigned short us; long l; unsigned long ul;
long long ll; unsigned long long ull; long int li; int long unsigned ilu; _Bool bo;
const T ct = 1;
PT ptv;
AT atv;
FT ftv;

struct empty_tagged;
struct s1 { int a; char b; long c; };
struct s2 { struct s1 in; int arr[4]; struct s2 *self; int (*fp)(void); };
struct bits { unsigned a : 3, b : 5; int : 0; unsigned c : 1; };
union u1 { int i; char c[4]; struct { int x, y; }; };
struct { int anon; } anon_var;
enum e1 { E_A, E_B = 3, E_C };
enum e2 { F_A = E_C + 1, F_B, };
enum e1 ev = E_B;

_Static_assert(sizeof(int) == 4, "int is 32 bits");
struct with_assert { int x; _Static_assert(1, "ok"); };

/* declarators */
int (paren);
int *fp1(void);
int (*fp2)(void);
int (*fp3(int a))(int b);
int (*(*fp4)(int))[3];
void (*signal(int sig, void (*handler)(int)))(int);
int proto0();
int proto1(void);
int proto2(int, char *);
int proto3(int a, ...);
int proto4(int a[], int b[3], int (*c)[3], int f(int), int (*g)(int));
int proto5(const int, int *const, const char *const *);
int proto6(T), proto7(T t), proto8(int (T)), proto9(int (*)(T));
int proto10(int T);          /* T is the parameter's name here */
inline int inl(void) { return 0; }
_Noreturn void never(void);
static inline int si(void) { return 1; }

/* type names */
size_t z1 = sizeof(int *), z2 = sizeof(int (*)(void)), z3 = sizeof(int [3]),
  z4 = sizeof(int (*)[3]), z5 = sizeof(const char *const), z6 = sizeof(struct s1),
  z7 = sizeof(enum e1), z8 = sizeof(int (*(*)(int))[2]), z9 = sizeof(T *),
  z10 = sizeof(unsigned), z11 = sizeof(int *[3]);

/* initializers */
int i1 = 1, i2 = { 2 };
int i3[4] = { 1, 2, [3] = 4 };
int i4[2][2] = { { 1, 2 }, { 3, 4 }, };
struct s1 i5 = { 1, 'b', .c = 3 };
struct s2 i6 = { .in = { .a = 1 }, .arr = { [1] = 2, 3 }, .self = &i6 };
struct s2 i7 = { .in.a = 1, .arr[2] = 5 };
char str1[] = "hello", *str2 = "world";
int *ip = &i3[1];

/* typedef names and scopes (6.7.8p3, 6.2.1) */
typedef int U;
U u1v;
void scopes(void) {
  U a;                /* U is a type */
  int b = sizeof(U);
  {
    int U = 2;        /* now an object */
    b = U * b;        /* a multiplication */
    b = (U) + 1;      /* a parenthesised expression */
  }
  U *c = &a;          /* a type again: declares c */
  unsigned U;         /* declares an object U: a type specifier came before */
  U = 1;
  for (int U = 0; U < 1; U++) b += U;
  enum { V = 1 };
  typedef char V2;
  V2 d = V;
  (void)c; (void)d;
}
struct tagns { int U; U *p; };   /* members have their own name space */
int params(U U) { return U; }
int label_ns(void) { U x = 0; U: x++; if (x < 2) goto U; return x; }
