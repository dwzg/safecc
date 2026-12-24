/* An index that shares its byte with the bit-field that is assigned (C17
   6.5.2.3p3): the element is determined once (6.5.16p3). */
struct t { unsigned n : 12; };
union u { unsigned char at; struct t v[4]; };
static union u x;

int main(void)
{
	x.at = 0;
	x.v[x.at].n = 0x102;
	if (x.v[0].n != 0x102 || x.v[2].n != 0 || x.at != 2) return 1;
	x.v[x.at].n = 0xf01;
	if (x.v[2].n != 0xf01 || x.at != 2) return 2;
	x.at = 0;
	x.v[x.at].n += 3;
	return x.v[0].n == 0x103 && x.v[3].n == 0 ? 42 : 3;
}
