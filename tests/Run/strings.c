/* Character arrays and string literals (C17 6.4.5), with functions like
   those of <string.h>, which a freestanding implementation has not. */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

static size_t length(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
static int compare(const char *a, const char *b) {
  while (*a && *a == *b) { a++; b++; }
  return (unsigned char)*a - (unsigned char)*b;
}
static char *copy(char *dst, const char *src) { char *d = dst; while ((*d++ = *src++)) ; return dst; }
static void *fill(void *p, int c, size_t n) { unsigned char *q = p; while (n--) *q++ = (unsigned char)c; return p; }
static void reverse(char *s) {
  for (size_t i = 0, j = length(s); i + 1 < j; i++) { char t = s[i]; s[i] = s[--j]; s[j] = t; }
}
static bool is_digit(char c) { return c >= '0' && c <= '9'; }
static int parse(const char *s, int *out) {
  int v = 0, n = 0; bool neg = false;
  if (*s == '-') { neg = true; s++; n++; }
  while (is_digit(*s)) { v = v * 10 + (*s++ - '0'); n++; }
  *out = neg ? -v : v;
  return n;
}
static char *format(char *buf, int v) {
  char tmp[12]; int n = 0; unsigned u = v < 0 ? 0u - (unsigned)v : (unsigned)v;
  do { tmp[n++] = '0' + u % 10; u /= 10; } while (u);
  if (v < 0) tmp[n++] = '-';
  char *p = buf; while (n) *p++ = tmp[--n];
  *p = 0;
  return buf;
}
static uint32_t hash(const char *s) { uint32_t x = 2166136261u; while (*s) x = (x ^ (unsigned char)*s++) * 16777619u; return x; }

static const char *const words[] = {"delta", "alpha", "charlie", "bravo", "echo"};
static char text[32] = "safe";

int main(void) {
  uint32_t x = 0;
  x ^= hash("hello, world"); x ^= length("") + length("four") * 10;
  x += compare("abc", "abd") < 0; x += compare("b", "abc") > 0; x += compare("same", "same") == 0;
  x += compare("ab", "abc") < 0; x += compare("\xff", "a") > 0;       /* compared as unsigned char */
  copy(text + length(text), "cc"); x ^= hash(text); reverse(text); x ^= hash(text) >> 3;
  /* sort the words by pointer exchange */
  const char *sorted[5];
  for (int i = 0; i < 5; i++) sorted[i] = words[i];
  for (int i = 1; i < 5; i++)
    for (int j = i; j > 0 && compare(sorted[j - 1], sorted[j]) > 0; j--) {
      const char *t = sorted[j]; sorted[j] = sorted[j - 1]; sorted[j - 1] = t;
    }
  for (int i = 0; i < 5; i++) x = x * 31 + sorted[i][0];
  int v; char buf[16];
  x += parse("12345x", &v); x ^= v; x += parse("-987", &v); x ^= (unsigned)v;
  x ^= hash(format(buf, -2147483647 - 1)); x ^= hash(format(buf, 0)); x ^= hash(format(buf, 90210));
  fill(buf, 'z', 5); buf[5] = 0; x ^= hash(buf);
  /* adjacent literals are one (5.1.1.2p1, phase 6); escapes; a literal's type is an array */
  x ^= hash("ab" "cd"); x += sizeof("ab" "cd"); x += "\t\\\"\'\a"[2]; x += sizeof "\0x" + sizeof "";
  char local[] = "local"; local[0] = 'L'; x ^= hash(local);
  x += u8"é"[0] == 0xc3;
  return x % 251;
}
