/* C17 6.5.2.2p9: a function called through a type whose parameter points to an array
   of another size, not one of no known size: the types are not compatible (6.7.6.2p6). */
static int three(int (*a)[3]) { return (*a)[0]; }
int main(void)
{
	int b[4] = { 1, 2, 3, 4 };
	int (*q)(int (*)[]) = three;
	int (*r)(int (*)[4]) = q;
	return r(&b);
}
