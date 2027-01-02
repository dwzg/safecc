/* Arguments of more than eight bytes for an ellipsis (§6.5.2.2p7, §7.16.1.1):
   structures, unions and long double, alone and beside others. */
#include <stdarg.h>

struct big { int a[5]; };
struct small { short x, y; };
struct align { long double d; char c; };
union u { double d[3]; char c; };
typedef struct big B;
typedef long double LD;
struct holder { B b; struct big *p; B arr[2]; LD ld; struct small s; };

static int sum(const char *f, ...)
{
	va_list ap;
	int r = 0;
	va_start(ap, f);
	for (; *f; f++)
		switch (*f) {
		case 'i': r += va_arg(ap, int); break;
		case 'd': r += (int)va_arg(ap, double); break;
		case 'L': r += (int)va_arg(ap, long double); break;
		case 'B': { struct big b = va_arg(ap, struct big); r += b.a[0] + b.a[4]; break; }
		case 's': { struct small s = va_arg(ap, struct small); r += s.x * s.y; break; }
		case 'A': { struct align a = va_arg(ap, struct align); r += (int)a.d + a.c; break; }
		case 'U': { union u u = va_arg(ap, union u); r += (int)u.d[2]; break; }
		case 'p': r += va_arg(ap, struct big *)->a[1]; break;
		}
	va_end(ap);
	return r;
}

static B mk(int x) { B b = {{x, x + 1, 0, 0, x}}; return b; }
static LD half(int x) { return x / 2.0L; }

int main(void)
{
	struct big b = {{1, 2, 3, 4, 5}};
	B arr[2] = {{{10}}, {{20, 0, 0, 0, 1}}}, *p = arr;
	struct small s = {3, 4};
	struct align a = {7.5L, 2};
	union u u = {{0, 0, 9}};
	struct holder h = {{{1}}, &b, {{{2}}, {{3}}}, 11, {2, 2}}, *q = &h;
	LD ld = 5;
	int i = 1;

	if (sum("B", b) != 6) return 1;
	if (sum("L", 2.0L) != 2) return 2;
	if (sum("iLiLL", 1, 2.0L, 3, ld, ld * 2) != 21) return 3;      /* long double after one element, and after two */
	if (sum("iBiL", 1, arr[1], 2, 3.5L) != 27) return 4;
	if (sum("sBsA", s, *p, s, a) != 43) return 5;
	if (sum("UiUd", u, 1, u, 2.5f) != 21) return 6;
	if (sum("BBBL", h.b, *h.p, q->arr[1], q->ld) != 21) return 7;
	if (sum("sp", q->s, q->p) != 6) return 8;
	if (sum("Bi", *p++, i++) != 11 || p != arr + 1 || i != 2) return 14;
	i = 1;
	if (sum("BL", mk(4), half(6)) != 11) return 9;
	if (sum("BLi", i ? b : arr[0], i ? 1 : ld, i) != 8) return 10;
	if (sum("BB", (B){{6, 0, 0, 0, 1}}, *(B *)q->p) != 13) return 11;
	if (sum("L", (LD)i) + sum("L", -ld) + sum("i", (int)ld) != 1) return 12;
	for (struct big k = {{0}}; sum("B", k) < 3; k.a[0]++) i++;
	if (i != 4) return 13;
	while (sum("iL", i, ld = ld - 1) > 4) i--;
	return 42 - (i != 2);
}
