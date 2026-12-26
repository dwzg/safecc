/* A selection or an iteration statement is a block, and so is each of its substatements
   (C17 6.8.4p3, 6.8.5p5): what an expression of it declares ends with it. */
struct s { char c; };
enum { A = 1 };

static int f_while(void) { enum { x = 1 }; { while (sizeof(enum { x = 2 }) == 4) break; return x; } }
static int f_if(void) { enum { x = 1 }; if (sizeof(enum { x = 2 }) == 4) return x; else return 9; }
static int f_sub(void) { enum { x = 1 }; int r = 0; if (1) r = sizeof(enum { x = 2 }); return x * 10 + r; }
static int f_for(void) { int n = 0; for (n = sizeof(struct s { int a[4]; }); n < 17; n++) n += sizeof(struct s); return n * 10 + sizeof(struct s); }
static int f_for2(void) { int n = 0; for (n = 0; n < (int)sizeof(struct s { int a, b; }); n++) n += sizeof(struct s); return n * 10 + sizeof(struct s); }
static int f_switch(void) { switch (sizeof(struct s { int a, b; })) { case 8: return sizeof(struct s); } return 0; }
static int f_after(void) { switch (sizeof(struct s { int a, b; })) { case 8: break; } return sizeof(struct s); }
static int f_do(void) { do { ; } while (sizeof(struct s { int a, b; }) == 0); return sizeof(struct s); }

static int f_decl(void)
{
	int r = 0;
	for (int i = sizeof(struct s { int a, b; }); i < 9; i++) r = sizeof(struct s);
	return r * 10 + sizeof(struct s);
}
static int f_body(void)
{
	int r = 0;
	for (struct s { int a, b; } x = { 0, 1 }; x.a < 1; x.a++) { struct s { int a[4]; }; r = sizeof(struct s) + x.b; }
	return r * 3 + sizeof(struct s);
}
static int f_else(void) { int r = 0; if (0) r = sizeof(enum { A = 5 }); else r = A; return r * 10 + A; }
static int f_case(void) { switch (8) { case sizeof(struct s { int a, b; }): return sizeof(struct s); } return 0; }
static int f_return(void) { { return sizeof(struct s { int a, b; }) + sizeof(struct s); } }
static int f_align(void) { int r = 0; if (_Alignof(struct s { int a; }) == 4) r = sizeof(struct s); return r * 10 + sizeof(struct s); }
static int f_literal(void) { int r = 0; if ((struct s { int a, b; }){ 1, 2 }.b == 2) r = sizeof(struct s); return r * 10 + sizeof(struct s); }
static int f_cast(void) { int r = 0; if ((struct s { int a, b; } *)0 == 0) r = sizeof(struct s); return r * 10 + sizeof(struct s); }
static int f_twice(void)
{
	int r = 0;
	while (r < (int)sizeof(struct s { int a, b; })) { struct s x = { 1, 1 }; r += x.a + x.b; }
	do r += sizeof(struct s); while (r < (int)sizeof(struct s { int q[8]; }));
	return r + sizeof(struct s);
}
static int f_nested(void)
{
	int r = A;
	if (sizeof(enum { A = 2 })) if (sizeof(enum { A = 3 })) r += A; else r += 100;
	switch (sizeof(enum { A = 9 })) default: r += A;
	return r * 10 + A;
}
/* an unnamed object of a controlling expression lives as long as the statement (6.5.2.5p5) */
static int f_objects(void)
{
	int *p = 0, r = 0;
	if ((p = (int[]){ 5, 6 })) r = p[1];
	while (r < 9) { p = (int[]){ r }; r = *p + 1; }
	for (p = &(int){ 3 }; *p; --*p) r++;
	return r;
}

int main(void)
{
	if (f_while() != 1 || f_if() != 2 || f_sub() != 14) return 1;
	if (f_for() != 331) return 2;
	if (f_for2() != 91 || f_switch() != 8 || f_after() != 1 || f_do() != 1) return 3;
	if (f_decl() != 81 || f_body() != 52 || f_else() != 11 || f_case() != 8 || f_return() != 16) return 4;
	if (f_align() != 41 || f_literal() != 81 || f_cast() != 81) return 5;
	if (f_twice() != 33 || f_nested() != 131 || f_objects() != 12) return 6;
	return 0;
}
