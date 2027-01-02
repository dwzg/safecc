/* String literals with the prefixes L, u and U in expressions: arrays with static
   storage duration of the element types of the prefixes (C17 6.4.5p6), which are int,
   unsigned short and unsigned int here. Literals with the same characters and another
   prefix have elements of other types. */
typedef int wc;
typedef unsigned short c16;
#ifdef __CHAR32_TYPE__   /* unsigned long in a gcc for bare machines on RV32 */
typedef __CHAR32_TYPE__ c32;
#else
typedef unsigned int c32;
#endif
static const wc *names[] = { L"zero", L"one", L"" };
static const c16 *half = u"ab";
static int len(const wc *s) { int n = 0; while (*s++) n++; return n; }
static unsigned sum(const c32 *s) { unsigned r = 0; while (*s) r += *s++; return r; }
static const wc *pick(int i) { return i ? names[1] : L"other"; }
int main(void) {
  const wc *p = L"ab";
  const c32 *q = U"ab";
  const char *c = "ab";
  wc own[] = L"xy";
  if (len(p) != 2 || len(L"") != 0 || len(names[0]) != 4 || len(pick(0)) != 5 || len(pick(1)) != 3) return 1;
  if (p[1] != 'b' || q[1] != 'b' || half[1] != 'b' || c[1] != 'b' || half[2]) return 2;
  if (p[2] || q[2] || c[2] || c[0] != 'a' || half[0] != 'a') return 3;
  if (sizeof L"abc" != 16 || sizeof u"abc" != 8 || sizeof U"abc" != 16 || sizeof "abc" != 4) return 4;
  if (L"\x12345"[0] != 0x12345 || u"\xffff"[0] != 65535 || U"\xffffffff"[0] != 4294967295u) return 5;
  if (L"\xffffffff"[0] != -1 || L"é"[0] != 0xe9 || u"€"[0] != 0x20ac) return 6;
  if (sum(U"AB") != 131 || *(L"abc" + 2) != 'c' || _Generic(L"a"[0], int: 0, default: 1)) return 7;
  own[0] = 'q';
  return own[0] + *&u"*"[0] + (L"k" ? 1 : 0);   /* 113 + 42 + 1 */
}
