/* The headers of a freestanding implementation (C17 4p6) that this
   program can use: <limits.h>, <stdbool.h>, <stddef.h>, <stdint.h>,
   <stdalign.h>, <iso646.h>, <stdnoreturn.h>; and static assertions. */
#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <iso646.h>
#include <stdnoreturn.h>

_Static_assert(CHAR_BIT == 8, "bytes have 8 bits");
_Static_assert(sizeof(int32_t) == 4 && sizeof(int16_t) == 2 && sizeof(int8_t) == 1, "exact widths");
_Static_assert(sizeof(int64_t) == 8, "64 bits");
_Static_assert(sizeof(intptr_t) == sizeof(void *), "intptr_t holds a pointer");
_Static_assert(sizeof(size_t) == sizeof(ptrdiff_t), "size_t and ptrdiff_t");
_Static_assert(INT_MAX == 2147483647 && INT_MIN == -INT_MAX - 1, "int has 32 bits");
_Static_assert(UINT16_MAX == 65535 && INT8_MIN == -128, "limits of exact-width types");
_Static_assert((size_t)-1 == SIZE_MAX, "SIZE_MAX");
_Static_assert(alignof(max_align_t) >= alignof(long long), "max_align_t");
_Static_assert(offsetof(struct { char c; int i; }, i) == alignof(int), "offsetof");
_Static_assert(true == 1 && false == 0 && sizeof(bool) == 1, "bool");
_Static_assert(UINT8_C(255) == UINT8_MAX && INT32_C(-5) < 0, "constant macros");
_Static_assert(INTPTR_MAX == PTRDIFF_MAX, "pointer-sized types");
_Static_assert(SCHAR_MAX == 127 && UCHAR_MAX == 255 && SHRT_MIN == -32768, "small types");
_Static_assert(CHAR_MIN == 0 && CHAR_MAX == UCHAR_MAX, "plain char is unsigned on RISC-V");
_Static_assert(sizeof(wchar_t) == 4, "wchar_t is int");
_Static_assert(sizeof(L'a') == sizeof(wchar_t) && sizeof(L"ab") == 3 * sizeof(wchar_t), "wide literals");

struct header { uint8_t kind; uint16_t length; uint32_t id; int_least8_t small; uint_fast8_t quick; };
_Static_assert(offsetof(struct header, length) == 2 && offsetof(struct header, id) == 4, "layout");

static uint16_t checksum(const uint8_t *p, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i++) s += (uint32_t)p[i] << (i % 2 ? 0 : 8);
  while (s >> 16) s = (s & UINT16_MAX) + (s >> 16);
  return (uint16_t)~s;
}

int main(void) {
  struct header hd = {7, 513, UINT32_C(0xcafef00d), -3, 200};
  bool ok = hd.kind == 7 and not (hd.length != 513) or false;
  uint8_t raw[8] = {0x45, 0x00, 0x1c, 0xff, 0xab, 0xcd, 0x12, 0x34};
  uint16_t c = checksum(raw, sizeof raw);
  intptr_t ip = (intptr_t)&hd; struct header *back = (struct header *)ip;
  uint32_t x = c ^ back->id ^ (uint32_t)(hd.small * 3) ^ hd.quick ^ (uint32_t)ok << 20;
  x += NULL == (void *)0; x += sizeof(max_align_t) >= alignof(max_align_t);
  x += INT_LEAST16_MAX >= 32767; x += UINT_FAST32_MAX >= 4294967295u; x += INT32_MIN < 0;
  return x % 251;
}
