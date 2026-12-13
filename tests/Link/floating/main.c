#include "vec.h"

long double acc = 1.5L;

int main(void) {
  struct vec a = { 1.5, 2.0 }, b = { 4.0, 0.25 };
  struct wide w = { 2.5L, 1.5f };
  double d = dot(a, b);                        /* 6.5 */
  long double s = scale(w, 3);                 /* (2.5 + 1.5) * 3 + 1.5 = 13.5 */
  float h = halve(9.0f);                       /* 4.5 */
  return (int)(d * 2) + (int)(s * 2) + (int)(h * 2) + (acc == 13.5L);   /* 13 + 27 + 9 + 1 */
}
