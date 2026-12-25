/* Objects with static storage duration whose initializers give bit-fields values
   (C17 6.7.9p4, p10, p17-p21): the bits of the others stay, a later initializer
   for the same bit-field wins (p19), and those without one are zero (p10). */
struct flags { unsigned mode : 3; int level : 5; _Bool on : 1; unsigned : 7; unsigned id : 30; };
struct flags one = { 5, -7, 1, 0x15555555 };
static struct flags later = { .level = 3, .mode = 2, .level = -1, .id = 1 };
static const struct flags table[3] = { { 1, 2, 0, 3 }, [2] = { .on = 4.5, .id = 1u << 29 } };
/* a conversion to the type of the bit-field, then its low bits (6.3.1.3) */
struct small { signed char a : 3; unsigned char b : 4; unsigned short c : 9; };
struct small small[2] = { { 3, 0x1F, 0x3FF }, { -4, 2.9, 'A' } };
/* around members that are none, and one that holds an address */
struct mixed { char tag; unsigned lo : 6; int *p; unsigned hi : 12, end : 20; };
static int target = 9;
struct mixed mixed = { 'x', 33, &target, 0xABC, 0x12345 };
union either { unsigned bits : 9; unsigned char byte; };
static union either either = { 0x1FF }, other = { .byte = 7 };
enum { N = 3 };
struct nested { struct flags f; struct { unsigned x : N, y : N + 1; } in[2]; };
static struct nested nested = { { 7, 1 }, { { 1, 2 }, { 3, 4 } } }, brace = { 6, 2, 1, 9, 5, 6, 7, 8 };

static int check(void)
{
	static struct flags inner = { 4, 9 };
	static struct small deep[2][2] = { { { 1 }, { 2 } }, { { 3, 5 } } };
	inner.level++;
	return inner.mode * 100 + inner.level + deep[1][0].b + deep[0][1].a;
}

int main(void)
{
	if (one.mode != 5 || one.level != -7 || !one.on || one.id != 0x15555555) return 1;
	if (later.mode != 2 || later.level != -1 || later.on || later.id != 1) return 2;
	if (table[0].level != 2 || table[1].id || table[1].mode || !table[2].on || table[2].id != 1u << 29) return 3;
	if (small[0].a != 3 || small[0].b != 15 || small[0].c != 511) return 4;
	if (small[1].a != -4 || small[1].b != 2 || small[1].c != 65) return 5;
	if (mixed.tag != 'x' || mixed.lo != 33 || *mixed.p != 9 || mixed.hi != 0xABC || mixed.end != 0x12345) return 6;
	if (either.bits != 0x1FF || either.byte != 0xFF || other.bits != 7) return 7;
	if (nested.f.mode != 7 || nested.f.level != 1 || nested.in[0].y != 2 || nested.in[1].x != 3) return 8;
	if (brace.f.id != 9 || brace.in[0].x != 5 || brace.in[1].x != 7 || brace.in[1].y != 8) return 9;
	if (check() != 417 || check() != 418) return 10;
	return 0;
}
