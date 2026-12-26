/* Objects with thread storage duration (C17 6.2.4p4, 6.7.1p3): the one thread of the
   program has one of each, initialized before it starts. */
struct s { int a, b[3]; unsigned f : 5; };
_Thread_local int x = 3;
extern _Thread_local int x;
static _Thread_local struct s s = { 1, { 2, 3 }, 9 };
_Thread_local static int order = 4;
_Thread_local int zero, arr[4];
_Thread_local const char *text = "abc";
_Thread_local int *lit = (int[]){ 5, 6 };

static int next(void)
{
	static _Thread_local int n = 10;
	extern _Thread_local int x;
	return n++ + x;
}
static int other(void)
{
	static _Thread_local int n = 100;
	return n++;
}
/* the size of one is a constant, its address is not (6.6p6, p9) */
static unsigned size = sizeof s.b + sizeof zero;

int main(void)
{
	int *p = &s.b[1], n = 1;
	int *q[2] = { &x, arr };
	*p += 4;
	q[1][3] = 8;
	(*q[0])++;
	s.f += 30;
	if (s.b[1] != 7 || arr[3] != 8 || x != 4 || s.f != 7 || zero != 0) return 1;
	if (next() != 14 || next() != 15 || other() != 100 || other() != 101) return 2;
	{
		extern _Thread_local int x;
		x = n;
	}
	if (next() != 13 || order != 4 || text[1] != 'b' || lit[1] != 6) return 3;
	return size == sizeof s.b + sizeof(int) ? 0 : 4;
}
