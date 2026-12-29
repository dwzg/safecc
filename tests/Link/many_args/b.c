int many(int a, int b, int c, int d, int e, int f, int g, int h, signed char i, unsigned short j);
int here(void);

int main(void)
{
	int r = many(0, 1, 0, 0, 0, 0, 0, 1, 1, 2);
	return here() == 29 && r == 48 ? 42 : 1;
}
