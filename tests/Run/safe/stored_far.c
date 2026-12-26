/* Objects that a stored pointer leads to (C17 6.5.3.2p4, 6.5.2.3p4):
   members, nested structures, elements of arrays in them by a checked
   index (6.5.2.1p2), and assignments, compound assignments and addresses
   of them. */
struct inner { short v[3]; long long big; };
struct outer { struct inner in[2]; unsigned char flags; unsigned bits : 5; struct outer *next; };
static struct outer x, y;
static struct outer *cur = &x;
static short *spot;

static int add(const short *p, int by) { return *p + by; }
static void put(struct inner *p, int v) { p->v[0] = v; p->big = 3000000000LL; }

int main(void) {
  cur->next = &y;
  cur->next->next = &x;
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 3; j++) cur->next->in[i].v[j] = 10 * i + j;
  if (y.in[1].v[2] != 12) return 1;
  cur->next->in[1].v[1] += 5;
  cur->next->in[1].v[1]++;
  if (y.in[1].v[1] != 17) return 2;
  spot = &cur->next->in[1].v[1];
  *spot -= 7;
  if (add(&cur->next->in[1].v[1], 1) != 11) return 3;
  put(&cur->next->in[0], 6);
  if (y.in[0].v[0] != 6 || cur->next->in[0].big != 3000000000LL) return 4;
  cur->in[0] = cur->next->in[0];
  cur->next->in[1] = cur->in[0];
  if (x.in[0].big != y.in[1].big) return 5;
  cur->flags = 250;
  cur->flags += 10;                     /* 260 as an unsigned char */
  cur->next->bits = 33;
  cur->next->bits |= 2;
  if (cur->flags != 4 || cur->next->bits != 3) return 6;
  cur = cur->next;
  return cur == &y && cur->next == &x && (cur == &y ? cur->in[0].v[2] : 0) == 2 ? 42 : 7;
}
