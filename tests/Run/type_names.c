/* Types that expressions write with function and array declarators (C17 6.7.7):
   they get typedef names before the function (safecc.Front.Rewrite, typeUnit). */
typedef int T;
struct ops { int (*op)(int, int); };
typedef void (*handler)(int);

static int add(int a, int b) { return a + b; }
static int first(struct ops *o) { return o->op(20, 1); }
static int got;
static void note(int x) { got += x; }
static T one(T x) { return x + 1; }

static void *const nothing = (void *)(int (*)[4])0;
static int (*const table[2])(int, int) = { add, (int (*)(int, int))0 };
static const unsigned size = sizeof(short[7]);

/* a pointer to a function of any type (6.3.2.3p8) */
static int jump(void (*to)(void), struct ops *o) { return ((int (*)(struct ops *o))to)(o); }

static int kind(int k)
{
	switch (k) {
	case 0: return _Generic(add, int (*)(int): 1, int (*)(int, int): 2, default: 3);
	case 1: return _Generic(&table[0], int (*const *)(int, int): 4, int (**)(int, int): 5);
	default: return _Generic((T (*)[2])0, int (*)[3]: 6, int (*)[2]: 7, int *: 8);
	}
}

int main(void)
{
	struct ops o = { table[0] };
	int grid[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } }, *flat = grid[0];
	void *cells = grid;
	((void (*)(int))(handler)note)(3);
	(*(void (*)(int n))note)(4);
	if (nothing || table[1] != (int (*)(int, int))0 || _Alignof(T[9]) != _Alignof(int)) return 1;
	return jump((void (*)(void))first, &o) + got + kind(0) + kind(1) + kind(2) + size
		+ (*(int (*)[3])(flat + 3))[1] + ((T (*)[3])cells)[1][2] + ((T (*)(T))one)(1) + sizeof(T[2][3]) / sizeof(T[2]);
}
