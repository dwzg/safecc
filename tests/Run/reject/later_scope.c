/* An identifier is used before the declaration that begins its scope (C17 6.2.1p7, 6.5.1p2). */
static int f(void) { return p != 0; } static struct s *p; struct s { int a; }; int main(void) { return f(); }
