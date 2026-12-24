/* Assignments to several bit-fields and members in one expression, which are
   sequenced or to different objects (C17 6.5p2, 6.5.16p3), also bit-fields
   that share a byte. */
struct t { unsigned a : 3, b : 11, c : 2; int d; };
static struct t s, v[4];
static int two(int x, int y) { return x * 100 + y; }
static int id(int x) { return x; }

int main(void)
{
	int i = 1;
	s.a = s.b = s.c = 3;
	if (s.a != 3 || s.b != 3 || s.c != 3) return 1;
	s.a = s.b++;
	if (s.a != 3 || s.b != 4) return 2;
	if (two(s.a += 1, s.b += 2) != 406 || (s.a = 2) + s.b != 8) return 3;
	v[1].b = v[2].b = 700;
	v[i].b += v[i + 1].b;
	if (v[1].b != 1400 || v[2].b != 700) return 4;
	s.d = (s.a = 5) + 1;
	s.a = id(s.a++);
	if (s.d != 6 || s.a != 5) return 5;
	s.b = i++;
	v[s.d & 3].b = s.a;
	return v[2].b + s.b + i;
}
