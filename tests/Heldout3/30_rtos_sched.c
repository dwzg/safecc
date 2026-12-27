/**
 * @file    kern.c
 * @brief   Tiny run-to-completion kernel: priorities, software timers,
 *          counting semaphores and message queues. Simulated tick.
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#define KERN_MAX_PRIO       8u
#define KERN_FOREVER        UINT32_MAX

typedef enum { K_OK = 0, K_TIMEOUT = -1, K_FULL = -2 } kstatus_t;
typedef enum { TS_DORMANT, TS_READY, TS_BLOCKED, TS_DELAYED } tstate_t;

typedef struct ktask ktask_t;
typedef void (*kentry_t)(ktask_t *self, void *arg);

struct ktask {
    const char *name;
    kentry_t    entry;
    void       *arg;
    uint8_t     prio;           /* 0 is the most urgent, one task each */
    tstate_t    state;
    uint16_t    resume;         /* line where the body continues */
    uint32_t    wake;
    kstatus_t   result;
    const void *waiting_on;
    uint32_t    runs;
};

typedef struct { uint16_t count, limit; } ksem_t;

typedef struct {
    ksem_t    items;
    uint32_t *slots;
    uint8_t   size, rd, wr;
} kqueue_t;

static struct {
    ktask_t *by_prio[KERN_MAX_PRIO];
    uint32_t ready;             /* bit n: priority n is ready */
    uint32_t now;
    uint32_t idle;
} kern;

/* Task bodies are written between K_BEGIN and K_END and keep their state in
   static variables; a blocking call returns to the kernel. */
#define K_BEGIN(t)   switch ((t)->resume) { case 0:
#define K_END(t)     } (t)->state = TS_DORMANT; (t)->resume = 0
#define K_YIELD_(t)  do { (t)->resume = __LINE__; return; case __LINE__:; } while (0)
#define K_DELAY(t, ticks) \
    do { kern_block((t), NULL, (ticks)); K_YIELD_(t); } while (0)
#define K_SEM_WAIT(t, sem, ticks) \
    do { if (!kern_sem_take((t), (sem), (ticks))) K_YIELD_(t); } while (0)

static void kern_ready(ktask_t *t)
{
    t->state = TS_READY;
    t->waiting_on = NULL;
    kern.ready |= 1u << t->prio;
}

static void kern_block(ktask_t *t, const void *obj, uint32_t ticks)
{
    t->state = obj != NULL ? TS_BLOCKED : TS_DELAYED;
    t->waiting_on = obj;
    t->wake = ticks == KERN_FOREVER ? KERN_FOREVER : kern.now + ticks;
    kern.ready &= ~(1u << t->prio);
}

static void kern_create(ktask_t *t, const char *name, uint8_t prio, kentry_t entry, void *arg)
{
    *t = (ktask_t){ .name = name, .entry = entry, .arg = arg, .prio = prio };
    kern.by_prio[prio] = t;
    kern_ready(t);
}

static bool kern_sem_take(ktask_t *t, ksem_t *s, uint32_t ticks)
{
    if (s->count > 0u) {
        s->count--;
        t->result = K_OK;
        return true;
    }
    kern_block(t, s, ticks);
    return false;
}

/* hand the unit to the most urgent waiter, or count it */
static kstatus_t kern_sem_give(ksem_t *s)
{
    for (uint8_t p = 0; p < KERN_MAX_PRIO; p++) {
        ktask_t *t = kern.by_prio[p];
        if (t != NULL && t->state == TS_BLOCKED && t->waiting_on == s) {
            t->result = K_OK;
            kern_ready(t);
            return K_OK;
        }
    }
    if (s->count >= s->limit) {
        return K_FULL;
    }
    s->count++;
    return K_OK;
}

static kstatus_t kern_queue_put(kqueue_t *q, uint32_t v)
{
    if ((uint8_t)(q->wr - q->rd) >= q->size) {
        return K_FULL;
    }
    q->slots[q->wr++ % q->size] = v;
    return kern_sem_give(&q->items);
}

static uint32_t kern_queue_pop(kqueue_t *q)     /* after waiting on q->items */
{
    return q->slots[q->rd++ % q->size];
}

static void kern_tick(void)
{
    kern.now++;
    for (uint8_t p = 0; p < KERN_MAX_PRIO; p++) {
        ktask_t *t = kern.by_prio[p];
        if (t == NULL || t->state < TS_BLOCKED || t->wake != kern.now) {
            continue;
        }
        t->result = t->state == TS_BLOCKED ? K_TIMEOUT : K_OK;
        kern_ready(t);
    }
}

static void kern_run(uint32_t until)
{
    while (kern.now < until) {
        if (kern.ready == 0u) {
            kern.idle++;
            kern_tick();
            continue;
        }
        uint8_t p = 0;
        while (!(kern.ready & (1u << p))) {
            p++;
        }
        ktask_t *t = kern.by_prio[p];
        t->runs++;
        t->entry(t, t->arg);
        if (t->state == TS_DORMANT) {
            kern.ready &= ~(1u << p);
        }
        if (t->runs % 4u == 0u) {               /* running costs time, too */
            kern_tick();
        }
    }
}

/* ------------------------------ application ------------------------------ */

static uint32_t      raw_slots[4];
static kqueue_t      raw_q = { { 0, 4 }, raw_slots, 4, 0, 0 };
static ksem_t        alarm_sem = { 0, 1 };
static ktask_t       sensor, filter, watchdog, blinker;
static uint32_t      dropped, average, alarms, timeouts, blinks;

static void sensor_task(ktask_t *self, void *arg)
{
    static uint32_t n;
    const uint32_t *samples = arg;

    K_BEGIN(self);
    for (n = 0; n < 60u; n++) {
        if (kern_queue_put(&raw_q, samples[n % 8u] + n) != K_OK) {
            dropped++;
        }
        K_DELAY(self, n % 10u < 7u ? 1u : 12u);
    }
    K_END(self);
}

static void filter_task(ktask_t *self, void *arg)
{
    (void)arg;
    K_BEGIN(self);
    for (;;) {
        K_SEM_WAIT(self, &raw_q.items, KERN_FOREVER);
        average = (average * 7u + kern_queue_pop(&raw_q) * 16u) / 8u;
        if (average > 900u) {
            (void)kern_sem_give(&alarm_sem);
        }
        K_DELAY(self, 4u);
    }
    K_END(self);
}

static void watchdog_task(ktask_t *self, void *arg)
{
    (void)arg;
    K_BEGIN(self);
    for (;;) {
        K_SEM_WAIT(self, &alarm_sem, 25u);
        if (self->result == K_OK) {
            alarms++;
            K_DELAY(self, 10u);
        } else {
            timeouts++;
        }
    }
    K_END(self);
}

static void blinker_task(ktask_t *self, void *arg)
{
    const uint32_t *period = arg;

    K_BEGIN(self);
    while (blinks < 20u) {
        blinks++;
        K_DELAY(self, *period);
    }
    K_END(self);
}

int main(void)
{
    static uint32_t samples[8] = { 40, 42, 39, 55, 61, 48, 44, 90 };
    static uint32_t period = 11;
    uint32_t h;

    kern_create(&watchdog, "wdog", 0, watchdog_task, NULL);
    kern_create(&sensor, "sens", 1, sensor_task, samples);
    kern_create(&filter, "filt", 3, filter_task, NULL);
    kern_create(&blinker, "blnk", 6, blinker_task, &period);
    kern_run(500);

    if (blinks != 20u || sensor.state != TS_DORMANT || filter.state != TS_BLOCKED) {
        return 1;
    }
    if (alarms == 0u || timeouts == 0u || dropped == 0u) {
        return 2;
    }
    h = kern.idle + average * 3u + alarms * 5u + timeouts * 7u + dropped * 11u;
    h += watchdog.runs + sensor.runs * 2u + filter.runs * 3u + blinker.runs * 4u;
    return (int)(h % 253u) + 2;
}
