/* Volatile objects of type float and double (C17 6.7.3p7): read, assigned, initialized,
   as members and elements and through pointers; op=, ++ and --, also where the lvalue
   has a side effect; the value of an assignment is the value
   stored, which is not read back (6.5.16p3). */
typedef volatile float vf;
struct sensor { int id; vf value; volatile double sum; };
static vf level = 0.25f;
volatile double total;
static struct sensor bank[2] = { { 1, 1.5f, 0 }, { 2, 2.5f, 1 } };
static float filter(vf *in, float last) { return last * 0.5f + *in * 0.5f; }
static double drain(volatile double *p) { double v = *p; *p = 0; return v; }
int main(void) {
  float last = 0;
  const volatile float scale = 4;
  volatile double window[3];
  int r = 0;
  level = level + 1;                                  /* 1.25 */
  r += (int)(level * scale);                          /* 5 */
  for (int i = 0; i < 3; i++) window[i] = i + 0.5;
  for (int i = 0; i < 3; i++) total = total + window[i];
  r += (int)(total * 2);                              /* 9 -> 14 */
  for (int i = 0; i < 2; i++) { struct sensor *s = &bank[i]; s->sum = s->sum + s->value; last = filter(&s->value, last); }
  r += (int)(bank[1].sum * 2);                        /* 7 -> 21 */
  r += (int)(last * 8);                               /* (0.375 + 1.25) * 8 = 13 -> 34 */
  r += drain(&total) == 4.5 && total == 0;            /* 35 */
  last = level = total = 3.7;                         /* the value stored, converted: 3.7f */
  r += last == 3.7f && (int)total == 3;               /* 36 */
  r += level ? 1 : 0;
  r += !(total < 0);
  r += level > 3 && level < 4;                        /* 39 */
  last = level = 3.75f;
  level += 1; level--; --level; level *= 2;
  double w = window[0]++ + window[1]--;               /* 0.5 + 1.5 */
  int i = 0;
  window[i++] -= 0.25; total = window[i] / 0.25;      /* 1.25, 2 */
  struct sensor *s = bank; (s++)->value /= 3;         /* 0.5 */
  r += level == (last - 1) * 2 && w == 2;             /* 40 */
  r += window[0] == 1.25 && i == 1 && total == 2;     /* 41 */
  r += bank[0].value == 0.5f && s == &bank[1];        /* 42 */
  return r;
}
