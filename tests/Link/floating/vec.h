/* Floating types in two translation units. */
struct vec { double x, y; };
struct wide { long double v; float f; };
double dot(struct vec a, struct vec b);
long double scale(struct wide w, int k);
extern const double half;
extern long double acc;
float halve(float x);
