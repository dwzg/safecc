/* Two-body orbit in normalised units (GM = 1), integrated with the classical
 * fourth-order Runge-Kutta method.  Checks conservation of energy and angular
 * momentum, that the body returns after one period, and that halving the step
 * reduces the error by roughly 2^4. */

#include <stdbool.h>

struct state {
    double x, y;
    double vx, vy;
};

typedef struct state (*deriv_fn)(double t, const struct state *s);

static double sqrt_newton(double a)
{
    double x = a > 1 ? a : 1;

    if (a <= 0)
        return 0;
    for (;;) {
        double next = 0.5 * (x + a / x);
        if (next >= x)
            return x;
        x = next;
    }
}

static struct state gravity(double t, const struct state *s)
{
    double r2 = s->x * s->x + s->y * s->y;
    double r3 = r2 * sqrt_newton(r2);

    (void)t;
    return (struct state){
        .x  = s->vx,
        .y  = s->vy,
        .vx = -s->x / r3,
        .vy = -s->y / r3,
    };
}

static struct state axpy(const struct state *s, double h, const struct state *d)
{
    struct state r = *s;
    r.x  += h * d->x;
    r.y  += h * d->y;
    r.vx += h * d->vx;
    r.vy += h * d->vy;
    return r;
}

static void rk4_step(deriv_fn f, double t, double h, struct state *s)
{
    struct state k1, k2, k3, k4, tmp;

    k1 = f(t, s);
    tmp = axpy(s, h / 2, &k1);
    k2 = f(t + h / 2, &tmp);
    tmp = axpy(s, h / 2, &k2);
    k3 = f(t + h / 2, &tmp);
    tmp = axpy(s, h, &k3);
    k4 = f(t + h, &tmp);

    *s = axpy(s, h / 6, &k1);
    *s = axpy(s, h / 3, &k2);
    *s = axpy(s, h / 3, &k3);
    *s = axpy(s, h / 6, &k4);
}

static double energy(const struct state *s)
{
    double r = sqrt_newton(s->x * s->x + s->y * s->y);
    return 0.5 * (s->vx * s->vx + s->vy * s->vy) - 1.0 / r;
}

static double momentum(const struct state *s)
{
    return s->x * s->vy - s->y * s->vx;
}

static bool near(double a, double b, double eps)
{
    double d = a - b;
    return -eps < d && d < eps;
}

/* Integrate one full period; return the distance from the starting point.
 * *crossings counts the changes of sign of y. */
static double one_orbit(struct state s, double period, int steps, int *crossings)
{
    const struct state s0 = s;
    const double e0 = energy(&s), l0 = momentum(&s);
    const double h = period / steps;

    *crossings = 0;
    for (int i = 0; i < steps; i++) {
        double y = s.y;
        rk4_step(gravity, i * h, h, &s);
        if ((y < 0) != (s.y < 0))
            ++*crossings;
    }
    if (!near(energy(&s), e0, 1e-4) || !near(momentum(&s), l0, 1e-4))
        return -1;

    double dx = s.x - s0.x, dy = s.y - s0.y;
    return sqrt_newton(dx * dx + dy * dy);
}

int main(void)
{
    /* Start at perihelion of an ellipse with a = 1, e = 0.5. */
    const double pi = 3.14159265358979323846, ecc = 0.5;
    struct state s = { .x = 1 - ecc };
    int c1, c2;

    s.vy = sqrt_newton((1 + ecc) / (1 - ecc));
    if (!near(energy(&s), -0.5, 1e-12))
        return 1;

    double coarse = one_orbit(s, 2 * pi, 500, &c1);
    double fine   = one_orbit(s, 2 * pi, 1000, &c2);
    if (coarse < 0 || fine < 0)
        return 2;
    if (coarse > 1e-3 || fine > 1e-4)
        return 3;
    double ratio = coarse / fine;
    if (ratio < 12 || ratio > 40)
        return 4;

    /* Aphelion distance, sampled at half a period. */
    struct state half = s;
    for (int i = 0; i < 400; i++)
        rk4_step(gravity, 0, pi / 400, &half);
    int aphelion = (int)(-half.x * 1000 + 0.5);
    if (aphelion != 1500)
        return 5;

    return aphelion / 20 + c1 + c2;
}
