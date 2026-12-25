/* The least value of long long, which the type has, and then -1 for an
   unsigned type, which does not (C17 6.3.1.4p1). */
int main(void) {
  long double p = 4611686018427387904.0L; /* 2 to the 62 */
  long long l = (long long)(-p - p);
  unsigned long long u = (unsigned long long)(l < 0 ? -1.0L : p);
  return (int)(u >> 60);
}
