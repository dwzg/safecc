/* An operand of `op=` or `++` that a converted floating value designates (C17 6.3.1.4,
   6.5.2.4, 6.5.16.2p3): the element is found once, read and written. */
struct s { int a; int g : 5; unsigned h : 7; };
struct o { struct s in[2]; };

static double x = 2.75, y = 1.5;
static float third = 3.99f;
static float F[4] = { 1, 2, 3, 4 };
static double D[2][3];
static int I[4] = { 10, 20, 30, 40 };
static struct s B[4];
static struct o O[2];

int main(void)
{
	struct s *p = B;
	int i = 1;

	F[(int)x] += 1.5;
	F[(int)(x + y) - 1]++;
	--F[(int)y];
	if (F[0] != 1 || F[1] != 1 || F[2] != 4.5f || F[3] != 5) return 1;
	D[(int)y][(int)x] = 6;
	D[(int)y][(int)x] /= 4;
	if (D[1][2] != 1.5) return 2;
	I[(int)third] <<= 2;
	I[(int)x]--;
	I[(unsigned char)x + 1] += F[(int)x];
	if (I[2] != 29 || I[3] != 164) return 3;
	/* bit-fields of an element */
	B[(int)x].g = 15;
	B[(int)x].h = 100;
	B[(int)x].h += 30;
	--B[(int)x].g;
	(p + (int)y)->g -= 3;
	p[(long)third].h ^= 5;
	if (B[2].g != 14 || B[2].h != 2 || B[1].g != -3 || B[3].h != 5 || B[2].a != 0) return 4;
	O[(int)y].in[(int)0.5].g = -7;
	O[i].in[(int)y - 1].g *= 2;
	if (O[1].in[0].g != -14 || O[1].in[1].g != 0 || O[0].in[0].g != 0) return 5;
	/* the value of a bit-field that such an operand designates */
	i = B[(int)x].g + (B + (int)third)->h;
	return i == 19 ? 0 : 6;
}
