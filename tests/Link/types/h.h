/* Types that two translation units declare: they are compatible (C17
6.2.7p1), so the units mean the same objects and functions. */
struct b;
struct a { struct b *pb; int va; };
struct b { struct a *pa; int vb; };
union u { int i; unsigned char c[4]; };
typedef struct { int k; struct { int lo : 3; unsigned hi : 5; } bits; } packed;
struct flex { int n; int data[]; };
enum color { RED, GREEN = 5, BLUE };
typedef int (*binop)(int, int);
int many(struct a *p1, int p2, int p3, int p4, int p5, int p6, int p7, int p8, struct b *p9, packed *p10);
int var(struct a *p, ...);
inline int cube(int x) { return x * x * x; }
extern _Alignas(16) char buf[32];
extern struct flex *fl;
int apply(binop f, int x, int y);
extern union u uu;
extern packed pk;
int old();
extern int arr[];
