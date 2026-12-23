/* Constant expressions with floating operands (C17 6.6p6, p8) in static
   initializers, an array size, a case label and _Static_assert. The program
   returns the number of checks that hold. */
enum { N = 3 };
static double d1 = sizeof(int) * 2.0;
static double d2 = N / 2.0;
static int c1 = 1.0 < 2.0;
static int c2 = (int)3.9 + 1;
static float d3 = 1 ? 0.1 : 2;
static double d4 = !0.0;
static int arr[(int)2.5];
static double d5 = -(-0.0);
static float f6 = 16777217;
static unsigned char u = 200.7;
static long long ll = 1e18;
static _Bool b = 0.1;
static double d7 = 1.0/0.0;
_Static_assert((int)1.5 == 1, "x");
int main(void){
  int r = 0;
  r += d1 == 8.0; r += d2 == 1.5; r += c1 == 1; r += c2 == 4; r += d3 == 0.1f; r += d4 == 1.0;
  r += sizeof arr / sizeof arr[0] == 2; r += 1.0/d5 < 0 ? 0 : 1; r += f6 == 16777216.0f;
  r += u == 200; r += ll == 1000000000000000000LL; r += b == 1; r += d7 > 1e308;
  int e = N; double z = N * 0.5 + sizeof(char); r += z == 2.5; r += e == 3;
  switch ((int)2.9) { case (int)2.1: r++; }
  return r;
}
