/* The sizes of member arrays from sizeof and _Alignof of types in scope
   (C17 6.7.6.2p1, 6.6p6, 6.5.3.4). */
#include <stddef.h>
struct s { unsigned f : 3; short h; };
typedef struct s T;
union u { struct s s; unsigned char raw[sizeof(struct s)]; };
struct o {
	unsigned char raw[sizeof(struct s) * 2 + 1];
	struct in { char c[sizeof(T)]; } in;
	char d[sizeof(struct in) + _Alignof(T)];
	T *p[sizeof(T *) / 4];
};
int main(void)
{
	union u u = { { 5, 0x1234 } };
	struct o o;
	if (sizeof o.raw != 9 || sizeof o.in != 4 || sizeof o.d != 8 || sizeof o.p != sizeof(void *) * sizeof(void *) / 4)
		return 1;
	if (u.raw[2] != 0x34 || u.raw[3] != 0x12) return 2;
	o.raw[8] = 7;
	o.d[5] = 9;
	struct b { char e[sizeof(union u) - 1]; } b;
	b.e[2] = 1;
	if (o.raw[8] + o.d[5] != 16 || sizeof b != 3) return 3;
	return offsetof(struct o, in) == 9 ? 0 : 4;
}
