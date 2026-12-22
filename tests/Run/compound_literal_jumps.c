/* Compound literals (C17 6.5.2.5) reached by jumps: into and past them, from
   a case label in a substatement; nested, recursive, hidden identifiers, and
   in the clauses of loops. */
struct p { int a, b; };
static int f(struct p *q, int v) { q->a += v; return q->a * 10 + q->b; }
static int duff(int x) { int r = 0; switch (x) { if (0) case 1: r = f(&(struct p){1, 2}, 3); else default: r = f(&(struct p){.b = 7}, 1); r += 1; case 9: { struct p *z = &(struct p){r}; r += z->a; } } return r; }
static int jump(int n) { int k = 0, *p = 0; goto in; out: if (k > 3) return *p + k; in: p = (int[]){k, k * k}; p[1] += n; k += p[1] > 100 ? 100 : 1; n = p[1]; goto out; }
static int skip(void) { int *p = 0; int i = 0; top: if (i++) return *p; { goto mid; } p = &(int){99}; mid: p = &(int){5}; *p += i; goto top; }
static int nest(int a) { return (struct p){(int){a} + (int){a + 1}, *(int[]){(struct p){3, a}.b}}.b + ((struct p[]){{1, 2}, {a, 4}})[1].a; }
static int cond(int a) { int *p = a ? (int[2]){a} : (int[2]){-1, -2}; return p[0] * 3 + p[1]; }
static int shadow(int x) { int r = x; { int x = 4; int *q = &(int){x}; { int x = 6; r += *q * x + *&(int){x}; } } return r; }
static int fordecl(void) { int s = 0; for (int i = 0, *q = (int[]){1, 2, 3}; i < (int){3}; i += (int){1}) { s = s * 10 + q[i] + (int){i}; q[i] = 0; } return s; }
static int rec(int n) { int *m = &(int){n}; int r = n ? rec(n - 1) : 0; return r + *m * *m; }
static int commas(int n) { int r = ((struct p){n, 1}, (struct p){2, n}.b); r += (n++, (int){n}); return r; }
static int dow(void) { int i = 0, t = 0; do { int *c = &(int){i}; t += (*c)++; t += *c; if (t > 50) break; if (i == 2) continue; } while (++i < *&(int){6}); return t; }
int main(void) {
  int r[] = {duff(1), duff(2), duff(9), jump(3), skip(), nest(4), cond(5), cond(0), shadow(2), fordecl(), rec(4), commas(3), dow()};
  unsigned h = 0; for (int i = 0; i < (int)(sizeof r / sizeof *r); i++) h = h * 31 + (unsigned)r[i];
  return (int)(h % 251);
}
