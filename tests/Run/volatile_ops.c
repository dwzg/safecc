/* Volatile objects in ordinary memory, inside the proved fragment: reads
   and stores (C17 6.7.3p7), compound assignment, increment and decrement
   (6.5.16.2p3, 6.5.2.4p2, 6.5.3.1p2), members, elements, pointers to
   volatile types, file-scope, static and automatic objects. */
struct regs { volatile unsigned mode; unsigned plain; volatile unsigned short af[2]; volatile signed char lvl; };
static struct regs hw;
static unsigned block[4];
static volatile unsigned char head, tail;
static volatile long long wide = 1;
static volatile _Bool flag;
static int calls;
static int next(void) { calls++; return calls; }
static int diff(int a, int b) { return a - b; }

static unsigned update(struct regs *r, unsigned pin) {
  r->mode = (r->mode & ~(3u << pin)) | (2u << pin);
  r->af[pin >> 2] |= 1u << (pin & 3);
  (&hw)->lvl -= 3;                    /* the address operator in the lvalue */
  return r->mode + r->af[1] + (unsigned)-hw.lvl;
}

static int spin(volatile int *left) {
  int n = 0;
  while (*left) { --*left; n++; }
  do { n += 10; } while ((*left)++ < 2);
  for (; *left > 0; *left -= 1) n += 100;
  return n;
}

int main(void) {
  int sum = 0;
  sum += update(&hw, 4) == 32 + 1 + 3;
  sum += update(&hw, 6) == 160 + 5 + 6;

  volatile struct regs *v = &hw;      /* every member volatile (6.7.3p9) */
  v->plain = 7; v->plain <<= 2; hw.plain++;
  sum += 10 * (v->plain == 29);

  volatile unsigned *p = (volatile unsigned *)block;
  p[1] = 0x1234; *p = p[1] >> 4; p[2] ^= p[0]; p[3] = p[2]-- + 1;
  sum += 100 * (block[0] == 0x123 && block[2] == 0x122 && block[3] == 0x124);

  head = 250; head += 10; tail = head++; tail *= 100;
  unsigned char old = tail--;
  sum += 1000 * (head == 5 && old == (unsigned char)400 && tail == (unsigned char)399);

  wide <<= 40; wide += head; { long long high = wide >> 38; wide |= high; }  /* one access a time (6.5p2) */
  sum += 10000 * (wide == ((1ll << 40) | 5));

  flag = 4; flag ^= 1; ++flag; flag *= 5;
  sum += 100000 * flag;

  volatile int left = 3;
  sum += 1000000 * (spin(&left) == 3 + 30 + 300);
  volatile int a[2][2];
  a[1][0] = next(); a[1][0] += next(); a[0][1] = a[1][0];
  sum += 10000000 * (diff(a[1][0], left) == 3 && a[0][1] == 3);
  { static volatile int s = 5; int t = s; s = t + s; sum -= s % 3; }
  (void)head; left;
  return (sum + (int)sizeof(left++) + (left ? 1 : 0)) % 251;
}
