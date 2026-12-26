// Compound assignments, `++` and `--` on volatile objects that an lvalue with
// side effects or a call designates (C17 6.5.16.2p3, 6.7.3p7): the lvalue is
// evaluated once, also where the right operand calls a function that assigns
// to volatile objects in the same way, or calls the same function again.
struct dev { unsigned ctrl, stat; volatile unsigned head, ring[4]; };

static volatile int v[4] = {1, 2, 3, 4};
static volatile unsigned char b[2] = {250, 3};
static volatile struct dev devs[2];
static double x = 1;
static int calls;

static int at(int i) { calls++; return i; }
static volatile unsigned *reg(int i) { calls++; return &devs[i].ctrl; }
// keeps an address too
static unsigned bit(int n) { v[at(0)] += v[at(1)] - 1; return 1u << n; }
static int down(int n)
{
  if (n == 0) return 1;
  // the address of v[n % 4] is kept in each call
  v[at(n) % 4] += down(n - 1);
  return v[n % 4];
}

int main(void)
{
  int i = 0, n;
  volatile int at_most = 1;
  int *p, a[2] = {0, 1};

  *reg(1) |= bit(3);
  if (devs[1].ctrl != 8 || v[0] != 2 || calls != 3) return 1;
  *reg(at(0)) ^= *reg(1) + bit(1);
  if (devs[0].ctrl != 10 || v[0] != 3 || calls != 8) return 2;

  // the steps of the lvalue, once
  v[i++] <<= 2;
  if (v[0] != 12 || i != 1) return 3;
  v[i++] -= v[3] - 1;
  if (v[1] != -1 || i != 2) return 4;
  p = a;
  v[*p++]++;
  if (v[0] != 13 || p != a + 1) return 5;
  if (v[(i = 3)]-- != 4 || v[3] != 3 || i != 3) return 6;
  if (++b[at(0)] != 251 || b[at(0)]++ != 251 || (b[at(0)] += 10) != 6 || b[0] != 6) return 7;
  v[(int)(x += 1)] *= 2;
  if (v[2] != 6 || x != 2) return 8;

  // a volatile object that says which one
  v[at_most] = 5;
  v[at_most]++;
  v[at_most] += at(2);
  if (v[1] != 8) return 9;
  devs[0].ring[devs[0].head] |= 5;
  devs[0].head++;
  devs[0].ring[devs[0].head++] += 7;
  if (devs[0].ring[0] != 5 || devs[0].ring[1] != 7 || devs[0].head != 2) return 10;

  // nested, on different objects
  v[0] = 1, v[1] = 2, v[2] = 3, v[3] = 4;
  calls = 0;
  n = v[at(0)] += v[at(1)] *= v[at(2)] -= v[at(3)] += at(5);
  if (v[3] != 9 || v[2] != -6 || v[1] != -12 || v[0] != -11 || n != -11 || calls != 5) return 11;

  // calls of the function itself in the right operand
  v[0] = 1, v[1] = 1, v[2] = 1, v[3] = 1;
  if (down(3) != 4 || v[1] != 2 || v[2] != 3 || v[3] != 4) return 12;
  return 0;
}
