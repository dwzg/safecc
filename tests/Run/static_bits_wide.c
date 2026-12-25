/* Bit-fields wider than an unsigned int in objects with static storage duration
   (C17 6.7.2.1p4, 6.7.9p4): outside the fragment of the surface semantics. */
struct wide { unsigned low : 3; unsigned long long id : 33; long long key : 50; };
struct wide one = { 5, 0x155555555ull, -3 };
static struct wide table[2] = { [1] = { .key = 1ll << 48, .id = 1ull << 32 } };

int main(void)
{
	static struct wide inner = { .id = 0x1FFFFFFFFull };
	inner.id++;
	if (one.low != 5 || one.id != 0x155555555ull || one.key != -3) return 1;
	if (table[0].id || table[1].id != 1ull << 32 || table[1].key != 1ll << 48) return 2;
	return inner.id != 0;
}
