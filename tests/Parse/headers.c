/* The freestanding headers parse, and macros are replaced before parsing. */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <limits.h>
#include <stdalign.h>
#include <iso646.h>
#include <stdnoreturn.h>
#include <float.h>
#define ARRAY_LEN(a) (sizeof(a) / sizeof((a)[0]))
#define MAX(a, b) ((a) > (b) ? (a) : (b))
uint8_t bytes[4] = { 1, 2, 3, UINT8_MAX };
int32_t big = INT32_MAX;
uint64_t huge = UINT64_C(18446744073709551615);
size_t n = ARRAY_LEN(bytes);
ptrdiff_t d = 0;
bool flag = true;
wchar_t wc = L'x';
noreturn void stop(void);
int pick(int a, int b) { return MAX(a, b) and not (a bitand b); }
size_t off = offsetof(struct { int a; long b; }, b);
int ali = alignof(int);
void *np = NULL;
