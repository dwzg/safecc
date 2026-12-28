/* A pointer to a structure that is completed later, and used before that (C17
   6.7.2.3p4): its declaration stays where it is (safecc.Front.Rewrite,
   laterUnit), and the compiler takes it. */
struct late *early;
static int is_set(void) { return early != 0; }
struct late { int x; };
int main(void)
{
	struct late s = { 4 };
	if (is_set()) return 1;
	early = &s;
	return early->x + is_set();
}
