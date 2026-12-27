// one voice, 8 kHz, block based: osc -> filter -> envelope -> soft clip
#include <stdint.h>

#define SR       8000.0f
#define BLOCK    64
#define NBLOCKS  60
#define TWO_PI   6.28318530718f

typedef struct { float phase, inc; } Osc;
typedef struct { float b0, b1, b2, a1, a2, z1, z2; } Biquad;
typedef enum { ENV_IDLE, ENV_ATTACK, ENV_DECAY, ENV_SUSTAIN, ENV_RELEASE } EnvStage;
typedef struct { EnvStage stage; float level, attack, decay, sustain, release; } Env;

// good to about 1e-4 on [-pi, pi]
static inline float fast_sin(float x)
{
    if (x >  1.5707963f) x =  3.1415927f - x;
    if (x < -1.5707963f) x = -3.1415927f - x;
    float x2 = x * x;
    return x * (1.0f - x2 * (1.0f/6 - x2 * (1.0f/120 - x2 * (1.0f/5040))));
}

static float osc_saw(Osc *o)
{
    float out = 2.0f * o->phase - 1.0f;
    o->phase += o->inc;
    if (o->phase >= 1.0f) o->phase -= 1.0f;
    return out;
}

static void biquad_lowpass(Biquad *f, float hz, float q)
{
    float w = TWO_PI * hz / SR;
    float s = fast_sin(w), c = fast_sin(TWO_PI / 4 - w);
    float alpha = s / (2 * q), a0 = 1.0f / (1.0f + alpha);
    f->b0 = f->b2 = (1 - c) * 0.5f * a0;
    f->b1 = (1 - c) * a0;
    f->a1 = -2 * c * a0;
    f->a2 = (1 - alpha) * a0;
}

static float biquad_tick(Biquad *f, float x)
{
    float y = f->b0 * x + f->z1;
    f->z1 = f->b1 * x - f->a1 * y + f->z2;
    f->z2 = f->b2 * x - f->a2 * y;
    return y;
}

static float env_tick(Env *e)
{
    switch (e->stage) {
    case ENV_ATTACK:
        e->level += e->attack;
        if (e->level >= 1.0f) { e->level = 1.0f; e->stage = ENV_DECAY; }
        break;
    case ENV_DECAY:
        e->level -= e->decay;
        if (e->level <= e->sustain) { e->level = e->sustain; e->stage = ENV_SUSTAIN; }
        break;
    case ENV_RELEASE:
        e->level *= e->release;
        if (e->level < 0.001f) { e->level = 0.0f; e->stage = ENV_IDLE; }
        break;
    case ENV_IDLE:
    case ENV_SUSTAIN:
        break;
    }
    return e->level;
}

static float soft_clip(float x)
{
    if (x > 1.0f) return 2.0f / 3;
    if (x < -1.0f) return -2.0f / 3;
    return x - x * x * x / 3;
}

int main(void)
{
    static float buf[BLOCK];
    static int16_t pcm[BLOCK * NBLOCKS];
    Osc osc = { 0.0f, 220.0f / SR };
    Biquad lp = { 0 };
    Env env = { ENV_ATTACK, 0, 0.004f, 0.0005f, 0.6f, 0.995f };
    float energy_on = 0, energy_off = 0;
    int peak = 0, crossings = 0;

    biquad_lowpass(&lp, 600.0f, 0.707f);
    for (int b = 0; b < NBLOCKS; b++) {
        if (b == 40) env.stage = ENV_RELEASE;
        for (int i = 0; i < BLOCK; i++) buf[i] = osc_saw(&osc);
        for (int i = 0; i < BLOCK; i++) buf[i] = biquad_tick(&lp, buf[i]);
        for (int i = 0; i < BLOCK; i++) buf[i] = soft_clip(1.5f * buf[i] * env_tick(&env));
        for (int i = 0; i < BLOCK; i++) {
            pcm[b * BLOCK + i] = (int16_t)(buf[i] * 32000.0f);
            if (b < 40) energy_on += buf[i] * buf[i]; else energy_off += buf[i] * buf[i];
        }
    }
    for (int i = 1; i < BLOCK * 40; i++) {
        int a = pcm[i] < 0 ? -pcm[i] : pcm[i];
        if (a > peak) peak = a;
        if (pcm[i - 1] < 0 && pcm[i] >= 0) crossings++;     // about 220 Hz * 0.32 s
    }
    if (env.stage != ENV_IDLE || energy_off >= energy_on) return 1;
    return crossings + peak / 1024 + (int)(energy_on / 32);
}
