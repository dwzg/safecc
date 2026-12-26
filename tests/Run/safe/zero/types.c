/* An object of each type that the profile sets to 0, read before it is assigned: the value of the
   integer and floating ones is unspecified (C17 3.19.2, 6.2.6.1p5), as their address is taken (6.3.2.1p2);
   that of a _Bool and of a pointer may be a trap representation, and 0 and a null pointer define it. */
/* zero: main: sc */
/* zero: main: us */
/* zero: main: i */
/* zero: main: ll */
/* zero: main: b */
/* zero: main: f */
/* zero: main: d */
/* zero: main: ld */
/* zero: main: s */
/* zero: main: u */
/* zero: main: m */
/* status: 144 */
struct inner { char c; long long x; };
struct outer { _Bool b; struct inner in[2]; double d; };
union both { unsigned u; int i; };

static void dirty(void) {
    unsigned a[64];
    for (int i = 0; i < 64; i++) a[i] = 0xDEADBEEFu;
}
static void sc_(signed char *p, int c) { if (c) *p = 9; }
static void us_(unsigned short *p, int c) { if (c) *p = 9; }
static void i_(int *p, int c) { if (c) *p = 9; }
static void ll_(long long *p, int c) { if (c) *p = 9; }
static void b_(_Bool *p, int c) { if (c) *p = 1; }
static void f_(float *p, int c) { if (c) *p = 9; }
static void d_(double *p, int c) { if (c) *p = 9; }
static void ld_(long double *p, int c) { if (c) *p = 9; }
static void s_(struct outer *p, int c) { if (c) { p->d = 1; p->in[1].x = 7; } }
static void u_(union both *p, int c) { if (c) p->u = 9; }

int main(void) {
    int n = 0;
    dirty();
    signed char sc; sc_(&sc, 0); n += sc == 0;
    unsigned short us; us_(&us, 0); n += us == 0;
    int i; i_(&i, 0); n += i == 0;
    long long ll; ll_(&ll, 0); n += ll == 0;
    _Bool b; b_(&b, 0); n += !b;
    float f; f_(&f, 0); n += f == 0;
    double d; d_(&d, 0); n += d == 0;
    long double ld; ld_(&ld, 0); n += ld == 0;
    struct outer s; s_(&s, 0);
    n += !s.b + (s.d == 0) + (s.in[1].x == 0) + (s.in[0].c == 0);
    union both u; u_(&u, 0); n += u.i == 0;
    short m[2][3]; m[1][1] = 5; n += m[1][1] + m[0][2] + m[1][2] + 9 * (m[1][0] == 0);
    return n + 117;
}
