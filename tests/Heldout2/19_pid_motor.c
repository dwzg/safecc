/*
 * Speed controller for a small DC motor, all in Q16.16 fixed point, together
 * with a discrete model of the motor and its driver stage.
 */

#include <stdint.h>
#include <stdbool.h>

typedef int32_t q16_t;

#define Q16_ONE         65536
#define Q16(x)          ((q16_t)((x) * 65536.0 + ((x) < 0 ? -0.5 : 0.5)))
#define Q16_INT(i)      ((q16_t)((i) * Q16_ONE))

#define PWM_MAX         Q16_INT(24)     /* supply voltage */

static q16_t q16_sat(int64_t v)
{
    if (v > INT32_MAX) {
        return INT32_MAX;
    }
    if (v < INT32_MIN) {
        return INT32_MIN;
    }
    return (q16_t)v;
}

static q16_t q16_mul(q16_t a, q16_t b)
{
    int64_t p = (int64_t)a * b;

    /* round half away from zero; division keeps this independent of >> */
    p += p >= 0 ? Q16_ONE / 2 : -(Q16_ONE / 2);
    return q16_sat(p / Q16_ONE);
}

static q16_t q16_add(q16_t a, q16_t b)
{
    return q16_sat((int64_t)a + b);
}

static q16_t q16_sub(q16_t a, q16_t b)
{
    return q16_sat((int64_t)a - b);
}

static q16_t q16_clamp(q16_t v, q16_t lo, q16_t hi)
{
    return v < lo ? lo : v > hi ? hi : v;
}

static q16_t q16_abs(q16_t v)
{
    return v < 0 ? q16_sub(0, v) : v;
}

/* ------------------------------------------------------------ controller */

typedef struct {
    q16_t kp;
    q16_t ki;               /* already multiplied by the sample time */
    q16_t kd;               /* already divided by the sample time */
    q16_t d_filter;         /* first-order filter coefficient, 0..1 */
    q16_t out_min;
    q16_t out_max;
} pid_params_t;

typedef struct {
    const pid_params_t *params;
    q16_t integral;
    q16_t last_measured;
    q16_t derivative;
    bool  saturated;
    bool  primed;
} pid_ctrl_t;

static void pid_reset(pid_ctrl_t *pid, const pid_params_t *params)
{
    pid->params = params;
    pid->integral = 0;
    pid->last_measured = 0;
    pid->derivative = 0;
    pid->saturated = false;
    pid->primed = false;
}

static q16_t pid_step(pid_ctrl_t *pid, q16_t setpoint, q16_t measured)
{
    const pid_params_t *k = pid->params;
    q16_t error = q16_sub(setpoint, measured);
    q16_t delta = pid->primed ? q16_sub(measured, pid->last_measured) : 0;
    q16_t integral;
    q16_t raw;
    q16_t out;

    pid->primed = true;
    pid->last_measured = measured;

    /* derivative on the measurement: no kick when the set point jumps */
    pid->derivative = q16_add(pid->derivative,
                              q16_mul(k->d_filter, q16_sub(delta, pid->derivative)));

    integral = q16_add(pid->integral, q16_mul(k->ki, error));
    raw = q16_add(q16_mul(k->kp, error), integral);
    raw = q16_sub(raw, q16_mul(k->kd, pid->derivative));
    out = q16_clamp(raw, k->out_min, k->out_max);

    /* conditional integration against wind-up */
    pid->saturated = out != raw;
    if (!pid->saturated || (raw > out) != (error > 0)) {
        pid->integral = integral;
    }
    return out;
}

/* ----------------------------------------------------------------- plant */

typedef struct {
    q16_t current;          /* A */
    q16_t speed;            /* rad/s */
    q16_t load;             /* Nm, opposes motion */
} motor_t;

/* Coefficients per 1/8 ms step, derived from R = 1.2 ohm, L = 2 mH,
 * Ke = Kt = 0.05, J = 2e-4, b = 1e-4. */
static const q16_t C_VOLT  = Q16(0.0625);           /* dt / L */
static const q16_t C_RES   = Q16(0.075);            /* dt R / L */
static const q16_t C_EMF   = Q16(0.003125);         /* dt Ke / L */
static const q16_t C_TORQ  = Q16(0.03125);          /* dt Kt / J */
static const q16_t C_LOAD  = Q16(0.625);            /* dt / J */

static void motor_step(motor_t *m, q16_t volts)
{
    int i;

    for (i = 0; i < 8; i++) {
        q16_t di = q16_mul(C_VOLT, volts);
        q16_t dw = q16_mul(C_TORQ, m->current);

        di = q16_sub(di, q16_mul(C_RES, m->current));
        di = q16_sub(di, q16_mul(C_EMF, m->speed));
        if (m->speed > 0) {
            dw = q16_sub(dw, q16_mul(C_LOAD, m->load));
        } else if (m->speed < 0) {
            dw = q16_add(dw, q16_mul(C_LOAD, m->load));
        }
        dw = q16_sub(dw, m->speed / 16384);     /* viscous friction */
        m->current = q16_add(m->current, di);
        m->speed = q16_add(m->speed, dw);
    }
}

/* ---------------------------------------------------------------- set point */

typedef struct {
    q16_t value;
    q16_t max_step;
} ramp_t;

static q16_t ramp_step(ramp_t *r, q16_t target)
{
    q16_t diff = q16_sub(target, r->value);

    r->value = q16_add(r->value, q16_clamp(diff, -r->max_step, r->max_step));
    return r->value;
}

typedef struct {
    int   at_ms;
    q16_t target;
    q16_t load;
} profile_t;

static const profile_t profile[] = {
    {    0, Q16_INT(200),  Q16(0.0)   },
    {  600, Q16_INT(200),  Q16(0.05)  },
    { 1200, Q16_INT(-150), Q16(0.02)  },
    { 2000, Q16_INT(900),  Q16(0.02)  },    /* beyond the supply */
    { 2600, Q16_INT(50),   Q16(0.0)   },
    { 3400, 0,             Q16(0.0)   },
};

#define PROFILE_LEN ((int)(sizeof profile / sizeof profile[0]))
#define RUN_MS      3400

static uint32_t fold(uint32_t h, q16_t v)
{
    h ^= (uint32_t)v;
    h *= 0x01000193u;
    return h ^ (h >> 15);
}

int main(void)
{
    static const pid_params_t params = {
        .kp = Q16(0.18),
        .ki = Q16(0.0045),
        .kd = Q16(0.35),
        .d_filter = Q16(0.2),
        .out_min = -PWM_MAX,
        .out_max = PWM_MAX,
    };
    pid_ctrl_t pid;
    motor_t motor = { 0, 0, 0 };
    ramp_t ramp = { 0, Q16_INT(2) };
    uint32_t h = 0x811c9dc5u;
    q16_t peak = 0;
    int settled = 0;
    int sat_count = 0;
    int phase = -1;
    int t;

    /* arithmetic sanity */
    if (q16_mul(Q16(1.5), Q16(-2.25)) != Q16(-3.375)
        || q16_mul(Q16_INT(30000), Q16_INT(30000)) != INT32_MAX
        || q16_add(INT32_MIN, -1) != INT32_MIN
        || q16_mul(-1, Q16(0.5)) != -1) {
        return 1;
    }

    pid_reset(&pid, &params);
    for (t = 0; t < RUN_MS; t++) {
        q16_t sp;
        q16_t volts;

        if (phase + 1 < PROFILE_LEN && profile[phase + 1].at_ms == t) {
            phase++;
            motor.load = profile[phase].load;
        }
        sp = ramp_step(&ramp, profile[phase].target);
        volts = pid_step(&pid, sp, motor.speed);
        motor_step(&motor, volts);

        if (q16_abs(motor.speed) > peak) {
            peak = q16_abs(motor.speed);
        }
        sat_count += pid.saturated;
        if (profile[phase + 1].at_ms - t == 1) {        /* end of a phase */
            if (q16_abs(q16_sub(motor.speed, profile[phase].target)) < Q16_INT(2)) {
                settled |= 1 << phase;
            }
        }
        if (t % 20 == 0) {
            h = fold(h, motor.speed);
            h = fold(h, volts);
        }
    }
    /* all phases but the impossible one must reach their target */
    if (settled != 0x17) {
        return 2 + settled;
    }
    if (sat_count < 100 || peak > Q16_INT(490)) {
        return 40;
    }
    h = fold(h, sat_count);
    return 41 + (int)(h % 200u);
}
