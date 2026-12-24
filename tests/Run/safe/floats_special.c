/* Floating types in the safe profile: infinities, NaNs, zeros and subnormal
   numbers (C17 Annex F). No operation on floating types ends the program. */
int main(void)
{
	double inf = 1e308 * 10, nan = inf - inf, zero = 0, one = 1;
	if (inf != one / zero || -inf != -one / zero || one / -zero != -inf) return 1;
	if (nan == nan || nan < one || nan >= one || !(nan != 0) || !nan) return 2;
	double big = 1e300, tiny = -1e-60, least = 4.9406564584124654e-324;
	float narrow = big, third = 1.0f / 3;
	if (narrow != inf || (float)tiny != 0) return 3;
	if (least / 2 != 0 || third * 3 != 1) return 4;
	return 21;
}
