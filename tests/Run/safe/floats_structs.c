/* Floating types in the safe profile: members, pointers to structures and to
   floating objects, structures as values (C17 6.5.2.3, 6.5.16.1). */
#include <stddef.h>

struct point { float x, y; };
struct body { struct point at; double mass; double v[2]; int n; };

static struct body bodies[2] = {{{1.0f, 2.0f}, 3.0, {0.5, -0.5}, 7}, {{-1.0f}, 1.5, {4}, 1}};

static void step(struct body *b, double dt)
{
	b->at.x += b->v[0] * dt;
	b->at.y += (float)(b->v[1] * dt);
	b->mass *= 1.0 - dt / 100;
	b->n++;
}

static void out(double x, double *half, float *f) { *half = x / 2; *f = x; }

static struct point add(struct point a, struct point b)
{
	struct point r;
	r.x = a.x + b.x;
	r.y = a.y - -b.y;
	return r;
}

int main(void)
{
	step(&bodies[0], 0.25);
	step(&bodies[1], 2);
	if (bodies[0].at.x != 1.125f || bodies[0].at.y != 1.875f || bodies[0].n != 8) return 1;
	if (bodies[1].at.x != 7 || bodies[1].mass != 1.5 * (1.0 - 2 / 100.0)) return 2;
	double half;
	float f;
	out(0.1, &half, &f);
	if (half != 0.05 || f == 0.1 || f != 0.1f) return 3;
	struct point o = {0.5f, 1}, p = add(bodies[0].at, o);
	if (p.x != 1.625f || add(p, p).y != 5.75) return 4;
	return offsetof(struct body, mass) + sizeof(struct body);
}
