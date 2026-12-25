/* Automatic objects with bit-fields that are declared without an initializer
   (C17 6.2.4p6, 6.7.9p10) and get their values member by member: structures,
   unions, arrays, nested ones; in loops, where each iteration has a new
   object. */
struct reg { unsigned en : 1, div : 7; int trim : 5; unsigned long id; _Bool irq : 1; };
struct dev { char name[3]; struct reg r[2]; union { struct { unsigned lo : 4, hi : 4; } n; unsigned char raw; } u; };
static struct reg make(int x) {
  struct reg r;
  r.en = 1; r.div = x; r.trim = -x; r.id = x * 10ul; r.irq = x > 2;
  return r;
}
static int score(const struct reg *r) { return r->en + r->div * 2 + r->trim * 3 + (int)r->id + r->irq; }
static int fill(int n) {
  struct dev d;
  d.name[0] = 'a';
  for (int i = 0; i < 2; i++) { d.r[i].div = n + i; d.r[i].en = i; d.r[i].trim = -i - 1; }
  d.r[0].irq = d.r[1].irq = 1;
  d.u.n.hi = 5; d.u.n.lo = 3;
  return d.r[0].div + 10 * d.r[1].div + d.r[0].trim + d.r[1].trim * 2 + d.r[1].en + d.r[0].irq + d.u.raw + d.name[0];
}
int main(void) {
  struct reg a = make(3), b;
  b = a; b.div = 100;
  if (score(&a) != 1 + 6 - 9 + 30 + 1 || score(&b) != 1 + 200 - 9 + 30 + 1) return 1;
  if (fill(4) != 4 + 50 - 1 - 4 + 1 + 1 + 0x53 + 'a') return 2;
  int sum = 0;
  for (int i = 0; i < 4; i++) { struct reg c; c.trim = i; c.trim -= 2; sum = sum * 5 + c.trim + 2; }
  for (struct reg c; sum < 1000; sum += c.div) { c.div = 100; }
  return sum - 1038;
}
