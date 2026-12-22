/*
 * PID temperature controller in Q16.16 fixed point, driving a simulated
 * heater with thermal lag and a transport delay.  The output saturates, so
 * the integrator uses clamping anti-windup.
 */
#include <stdbool.h>
#include <stdint.h>

typedef int32_t q16_t;

#define Q16_ONE         65536
#define Q16(x)          ((q16_t)((x) * Q16_ONE + ((x) >= 0 ? 0.5 : -0.5)))
#define Q16_FROM_INT(i) ((q16_t)((i) * Q16_ONE))

static q16_t q16_sat(int64_t v)
{
    if (v > INT32_MAX) return INT32_MAX;
    if (v < INT32_MIN) return INT32_MIN;
    return (q16_t)v;
}

/* Division rather than a shift: rounds toward zero for either sign. */
static q16_t q16_mul(q16_t a, q16_t b)
{
    return q16_sat((int64_t)a * b / Q16_ONE);
}

static q16_t q16_add(q16_t a, q16_t b)
{
    return q16_sat((int64_t)a + b);
}

static int q16_round(q16_t a)
{
    return (a >= 0 ? a + Q16_ONE / 2 : a - Q16_ONE / 2) / Q16_ONE;
}

typedef struct {
    q16_t kp, ki, kd;
    q16_t out_min, out_max;
    q16_t integral;
    q16_t prev_meas;
    bool  primed;
} pid_ctrl_t;

static q16_t pid_update(pid_ctrl_t *pid, q16_t setpoint, q16_t meas)
{
    q16_t err = q16_add(setpoint, -meas);
    q16_t p = q16_mul(pid->kp, err);
    q16_t d = 0;

    /* Derivative on measurement avoids a kick when the setpoint moves. */
    if (pid->primed)
        d = q16_mul(pid->kd, q16_add(pid->prev_meas, -meas));
    pid->prev_meas = meas;
    pid->primed = true;

    q16_t i = q16_add(pid->integral, q16_mul(pid->ki, err));
    q16_t out = q16_add(q16_add(p, i), d);

    if (out > pid->out_max) {
        out = pid->out_max;
        if (err > 0)
            return out;         /* do not wind up any further */
    } else if (out < pid->out_min) {
        out = pid->out_min;
        if (err < 0)
            return out;
    }
    pid->integral = i;
    return out;
}

#define DELAY 4

typedef struct {
    q16_t temp;
    q16_t ambient;
    q16_t pipe[DELAY];
    unsigned head;
} plant_t;

static void plant_step(plant_t *pl, q16_t power)
{
    q16_t delayed = pl->pipe[pl->head];
    pl->pipe[pl->head] = power;
    pl->head = (pl->head + 1) % DELAY;

    /* dT = gain * power - loss * (T - ambient) */
    q16_t heat = q16_mul(Q16(0.04), delayed);
    q16_t loss = q16_mul(Q16(0.02), pl->temp - pl->ambient);
    pl->temp += heat - loss;
}

struct result {
    int peak;
    int settle;         /* last step outside the +-1 degree band */
    int final;
};

static struct result simulate(pid_ctrl_t *pid, plant_t *pl, int target, int steps)
{
    struct result r = { .peak = -1000 };

    for (int n = 0; n < steps; n++) {
        q16_t u = pid_update(pid, Q16_FROM_INT(target), pl->temp);
        plant_step(pl, u);
        q16_t diff = pl->temp - Q16_FROM_INT(target);
        if (diff > Q16_ONE || diff < -Q16_ONE)
            r.settle = n;
        if (q16_round(pl->temp) > r.peak)
            r.peak = q16_round(pl->temp);
    }
    r.final = q16_round(pl->temp);
    return r;
}

int main(void)
{
    pid_ctrl_t pid = {
        .kp = Q16(3.0), .ki = Q16(0.05), .kd = Q16(6.0),
        .out_min = 0, .out_max = Q16_FROM_INT(100),
    };
    plant_t plant = { .temp = Q16_FROM_INT(20), .ambient = Q16_FROM_INT(20) };

    if (q16_mul(Q16(-1.5), Q16(2.25)) != Q16(-3.375))
        return 1;
    if (q16_mul(Q16_FROM_INT(30000), Q16_FROM_INT(30000)) != INT32_MAX)
        return 2;

    struct result up = simulate(&pid, &plant, 150, 600);
    if (up.final != 150 || up.peak > 165 || up.settle > 400)
        return 3;

    struct result down = simulate(&pid, &plant, 60, 800);
    if (down.final != 60 || down.settle > 600)
        return 4;

    int duty = q16_round(pid.integral);
    if (duty < 15 || duty > 25)         /* steady state needs 20 % */
        return 5;
    return (up.peak + up.settle * 3 + down.settle + duty) % 120 + 6;
}
