/* The macros on sizes and the order of bytes that gcc and clang define (names
   of the implementation, C17 7.1.3p1) say what holds on the target. */
#if defined __LP64__ != (__SIZEOF_LONG__ == 8 && __SIZEOF_POINTER__ == 8)
#error "__LP64__"
#endif
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ && __BYTE_ORDER__ != __ORDER_BIG_ENDIAN__
#error "__BYTE_ORDER__"
#endif

union word { unsigned w; unsigned char b[sizeof(unsigned)]; };

int main(void) {
  union word u = { 1 };
  int r = 0;
  r += __SIZEOF_SHORT__ == sizeof(short);
  r += 2 * (__SIZEOF_INT__ == sizeof(int));
  r += 4 * (__SIZEOF_LONG__ == sizeof(long));
  r += 8 * (__SIZEOF_LONG_LONG__ == sizeof(long long));
  r += 16 * (__SIZEOF_POINTER__ == sizeof(void *));
  r += 32 * (u.b[0] == (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__));
  return r + (__CHAR_BIT__ == 8) - 22;   /* 63 + 1 - 22 */
}
