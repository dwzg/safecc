/* Heater control loop, Q16.16 fixed point. Runs every 100 ms on target. */
#include <stdint.h>
#include <stdbool.h>

typedef int32_t q16_t;

#define Q16(x)        ((q16_t)((x) * 65536.0 + ((x) >= 0 ? 0.5 : -0.5)))
#define Q16_ONE       ((q16_t)65536)
#define PWM_MAX       1000
#define FAULT_LIMIT   5

typedef struct {
    q16_t kp, ki, kd;
    q16_t out_min, out_max;
    q16_t integral;
    q16_t prev_meas;
    bool  first;
} pid_ctrl_t;

static q16_t q16_sat(int64_t v)
{
    if (v > INT32_MAX) return INT32_MAX;
    if (v < INT32_MIN) return INT32_MIN;
    return (q16_t)v;
}

static q16_t q16_mul(q16_t a, q16_t b)
{
    int64_t p = (int64_t)a * b;
    return q16_sat((p + (p >= 0 ? 32768 : -32768)) / 65536);
}

static q16_t clamp(q16_t v, q16_t lo, q16_t hi)
{
    return v < lo ? lo : (v > hi ? hi : v);
}

/* derivative on measurement, integral with clamping as anti-windup */
static q16_t pid_step(pid_ctrl_t *c, q16_t setpoint, q16_t meas)
{
    q16_t err = q16_sat((int64_t)setpoint - meas);
    q16_t d = c->first ? 0 : q16_sat((int64_t)c->prev_meas - meas);
    int64_t u;

    c->integral = clamp(q16_sat((int64_t)c->integral + q16_mul(c->ki, err)),
                        c->out_min, c->out_max);
    c->prev_meas = meas;
    c->first = false;
    u = (int64_t)q16_mul(c->kp, err) + c->integral + q16_mul(c->kd, d);
    return clamp(q16_sat(u), c->out_min, c->out_max);
}

/* first order plant with dead time: T' = (gain * u - (T - ambient)) / tau */
static q16_t plant_temp = Q16(20.0);
static uint16_t pwm_delay[4];

static void plant_step(uint16_t pwm)
{
    static uint8_t pos;
    q16_t heat = (q16_t)pwm_delay[pos] * (Q16_ONE / PWM_MAX) * 80;

    pwm_delay[pos] = pwm;
    pos = (uint8_t)((pos + 1u) % 4u);
    plant_temp += (heat - (plant_temp - Q16(20.0))) / 64;
}

int main(void)
{
    pid_ctrl_t pid = {
        .kp = Q16(0.05), .ki = Q16(0.0008), .kd = Q16(0.2),
        .out_min = 0, .out_max = Q16_ONE, .first = true
    };
    q16_t setpoint = Q16(60.0), peak = 0;
    uint32_t pwm_sum = 0;
    int settled_at = -1, faults = 0;

    for (int k = 0; k < 1500; k++) {
        q16_t meas = plant_temp + ((k * 7919) % 13 - 6) * 256;   /* ADC noise */
        q16_t u = pid_step(&pid, setpoint, meas);
        uint16_t pwm = (uint16_t)(((int64_t)u * PWM_MAX) >> 16);

        plant_step(pwm);
        pwm_sum += pwm;
        if (plant_temp > peak) peak = plant_temp;
        if (plant_temp > setpoint - Q16_ONE && plant_temp < setpoint + Q16_ONE) {
            if (settled_at < 0) settled_at = k;
        } else {
            if (settled_at >= 0) faults++;
            settled_at = -1;
        }
    }
    if (settled_at < 0 || faults > FAULT_LIMIT) return 1;
    return (int)((uint32_t)settled_at + pwm_sum / 1000u + (uint32_t)(peak / 65536)) % 256;
}
