/* Floating types in the safe profile: ++, --, compound assignment with one
   operand of a floating type or both, and conditions (C17 6.5.2.4, 6.5.3.1,
   6.5.15, 6.5.16.2, 6.8.5). */
static double total;

int main(void)
{
	double c = 0;
	for (float x = 0; x < 1; x += 0.25f) c++;
	if (c-- != 4 || --c != 2 || !c) return 1;
	int i = 7;
	i *= 1.5;
	i -= 0.5f;
	unsigned char u = 200;
	u /= 1.7;
	if (i != 9 || u != 117) return 2;
	c = c ? c > 1 && c < 7.0f ? 1e-3 : 2 : 3;
	total += c;
	total = total - 1e-3;
	if (total || -total != 0) return 3;
	struct { unsigned n : 10; } s = {100};
	s.n *= 2.5;
	return s.n - 200;
}
