/* The first value that long long does not have (C17 6.3.1.4p1). */
int main(void) {
  long double p = 4611686018427387904.0L; /* 2 to the 62 */
  long long l = (long long)(p + p);
  return l > 0;
}
