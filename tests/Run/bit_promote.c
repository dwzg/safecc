/* The type of the value of a bit-field (C17 6.3.1.1p2, 6.7.2.1p10): int if that
   has all values of its width, else unsigned int if that has, whatever the rank
   of the declared type; a wider one is not promoted. */
#include <limits.h>
#define TY(e) _Generic((e), int: 1, unsigned: 2, default: 3)

struct narrow {
	int i3 : 3, i31 : 31, i32 : 32;
	unsigned u3 : 3, u31 : 31, u32 : 32;
	long l3 : 3, l31 : 31, l32 : 32;
	unsigned long m3 : 3, m31 : 31, m32 : 32;
	long long x3 : 3, x31 : 31, x32 : 32;
	unsigned long long y3 : 3, y31 : 31, y32 : 32;
};
struct wide {
	long long x33 : 33, x40 : 40;
	unsigned long long y33 : 33, y40 : 40;
#if LONG_MAX > 0x7fffffff
	long l33 : 33, l40 : 40;
	unsigned long m33 : 33, m40 : 40;
#endif
};
static struct narrow n = { 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 };
static struct wide w;

/* its type is int and its size that of int, and 1 - 5 is negative */
#define INT(a) (TY(n.a + 0) == 1 && TY(+n.a) == 1 && sizeof(+n.a) == sizeof(int) && n.a - 5 < 0)
/* unsigned int: 1 - 5 is not negative */
#define UINT(a) (TY(n.a + 0) == 2 && TY(-n.a) == 2 && sizeof(+n.a) == sizeof(int) && n.a - 5 > 0)
#define WIDE(a) (TY(w.a + 0) == 3 && sizeof(+w.a) == 8)

int main(void)
{
	if (!INT(i3) || !INT(i31) || !INT(i32)) return 1;
	if (!INT(u3) || !INT(u31) || !UINT(u32)) return 2;
	if (!INT(l3) || !INT(l31)) return 3;
	if (!INT(m3) || !INT(m31)) return 4;
	if (!INT(x3) || !INT(x31) || !INT(x32)) return 5;
	if (!INT(y3) || !INT(y31) || !UINT(y32)) return 6;
	/* gcc leaves this one a long int where that has 32 bits: the same values */
	if (n.l32 - 5 >= 0 || n.m32 - 5 < 0 || sizeof(+n.l32) != 4 || sizeof(+n.m32) != 4) return 7;
	if (!WIDE(x33) || !WIDE(x40) || !WIDE(y33) || !WIDE(y40)) return 8;
	w.x33 = w.x40 = -1;
	w.y33 = w.y40 = 1;
	if (w.x33 >= 0 || w.x40 - 5 != -6 || w.y33 != 1 || w.y40 + 4294967296 != 4294967297) return 9;
#if LONG_MAX > 0x7fffffff
	w.l33 = w.l40 = -1;
	w.m33 = w.m40 = 1;
	if (!WIDE(l33) || !WIDE(l40) || !WIDE(m33) || !WIDE(m40)) return 10;
	if (w.l33 - 5 != -6 || w.l40 >= 0 || w.m33 != 1 || w.m40 != 1) return 11;
#endif
	/* the values of assignments, ++x, comma and ?: are promoted, too (that of x++
	   not by clang) */
	int k = 1;
	if ((n.y3 = 1) - 5 >= 0 || (n.y3 += 2) - 5 >= 0 || ++n.y3 - 5 >= 0) return 12;
	if ((0, n.y3) - 5 >= 0 || (k ? n.y3 : n.y31) - 5 >= 0 || -n.y3 >= 0 || ~n.y3 >= 0 || n.y3 - 5u < 0) return 13;
	n.x3 = -4;
	n.y32 = 4294967295;
	if (n.x3 >> 1 != -2 || n.x3 / 2u != 2147483646 || n.y32 + 1 != 0 || n.y32 / -1 != 1) return 14;
	/* as an operand of a wider type */
	return n.y3 - 5LL == -1 && n.x3 + 0ULL == -4ULL && n.y32 + 1LL == 4294967296 ? 0 : 15;
}
