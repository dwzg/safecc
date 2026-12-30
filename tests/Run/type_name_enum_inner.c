/* Type names whose array sizes name an enumeration constant that an inner declaration
   declares again, or declares first (C17 6.2.1p4, 6.7.2.2p3): no name at file scope is
   right for the type. */
enum { N = 4 };
int outer(void) { return (int)sizeof(char[N]); }
int inner(void) { enum { N = 7 }; return (int)sizeof(char[N]); }
int both(void) { int k = (int)sizeof(char[N]); { enum { N = 9 }; k = k * 10 + (int)sizeof(char[N]); } return k; }
int after(void) { { enum { N = 5 }; } return (int)sizeof(char[N]); }
int only(void) { enum { P = 6 }; return (int)sizeof(char[P]); }
int main(void)
{
	if (outer() != 4 || inner() != 7 || both() != 49 || after() != 4 || only() != 6) return 1;
	return 42;
}
