/* Tick-driven simulation of a preemptive priority scheduler: per-priority
 * FIFO run queues with a ready bitmap, round robin within a level, aging of
 * starved threads, sleeping, and a mutex with priority inheritance. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define NPRIO   8           /* 0 is the most urgent */
#define QUANTUM 3
#define AGE_LIMIT 40

enum tstate { T_READY, T_RUNNING, T_SLEEPING, T_BLOCKED, T_DONE };

/* A thread's behaviour is a string: 'c' compute one tick, 's' sleep five
 * ticks, 'L' lock, 'U' unlock; the string repeats `loops` times. */
struct thread {
    const char *script;
    int loops, base_prio, prio;
    enum tstate state;
    int pc, slice, wake_at, ready_since, cpu, finished_at;
    struct thread *next;
};

static struct thread *rq_head[NPRIO], *rq_tail[NPRIO];
static uint32_t ready_map;
static struct thread *owner, *waiters;  /* of the single mutex */
static int now, switches;

static void enqueue(struct thread *t)
{
    int p = t->prio;

    t->state = T_READY;
    t->ready_since = now;
    t->next = NULL;
    if (rq_head[p])
        rq_tail[p]->next = t;
    else
        rq_head[p] = t;
    rq_tail[p] = t;
    ready_map |= 1u << p;
}

static void dequeue(struct thread *t)
{
    int p = t->prio;
    struct thread **link = &rq_head[p], *prev = NULL;

    while (*link != t) {
        prev = *link;
        link = &prev->next;
    }
    *link = t->next;
    if (rq_tail[p] == t)
        rq_tail[p] = prev;
    if (!rq_head[p])
        ready_map &= ~(1u << p);
}

static int top_prio(void)
{
    int p = 0;
    while (p < NPRIO && !(ready_map >> p & 1))
        p++;
    return p;
}

static void set_prio(struct thread *t, int prio)
{
    bool queued = t->state == T_READY;
    if (queued)
        dequeue(t);
    t->prio = prio;
    if (queued)
        enqueue(t);
}

/* Returns false if the thread had to block. */
static bool lock(struct thread *t)
{
    if (!owner) {
        owner = t;
        return true;
    }
    t->state = T_BLOCKED;
    t->next = waiters;
    waiters = t;
    if (owner->prio > t->prio)
        set_prio(owner, t->prio);       /* inheritance */
    return false;
}

static void unlock(struct thread *t)
{
    struct thread **best = &waiters;

    t->prio = t->base_prio;
    owner = NULL;
    if (!waiters)
        return;
    for (struct thread **w = &waiters; *w; w = &(*w)->next)
        if ((*w)->prio < (*best)->prio)
            best = w;
    owner = *best;                      /* hand over directly */
    *best = owner->next;
    enqueue(owner);
}

/* Execute script operations up to and including one that takes time. */
static void run_tick(struct thread *t)
{
    for (;;) {
        switch (t->script[t->pc++]) {
        case 'c': t->cpu++; t->slice++; return;
        case 's': t->state = T_SLEEPING; t->wake_at = now + 5; return;
        case 'L': if (!lock(t)) return; break;
        case 'U': unlock(t); break;
        default:                        /* end of the script */
            t->pc = 0;
            if (--t->loops > 0)
                break;
            t->state = T_DONE;
            t->finished_at = now;
            return;
        }
    }
}

static int simulate(struct thread *th, int n)
{
    struct thread *cur = NULL;
    int idle = 0, left;

    for (now = 0; now < 5000; now++) {
        left = 0;
        for (int i = 0; i < n; i++) {
            left += th[i].state != T_DONE;
            if (th[i].state == T_SLEEPING && th[i].wake_at <= now)
                enqueue(&th[i]);
            else if (th[i].state == T_READY && th[i].prio > 0
                     && now - th[i].ready_since > AGE_LIMIT)
                set_prio(&th[i], th[i].prio - 1);
        }
        if (!left)
            return idle;

        if (cur && (top_prio() < cur->prio || (cur->slice >= QUANTUM && top_prio() == cur->prio))) {
            if (cur != owner)
                cur->prio = cur->base_prio;     /* aging boost is used up */
            enqueue(cur);
            cur = NULL;
        }
        if (!cur && !ready_map) {
            idle++;
            continue;
        }
        if (!cur) {
            cur = rq_head[top_prio()];
            dequeue(cur);
            cur->state = T_RUNNING;
            cur->slice = 0;
            switches++;
        }
        run_tick(cur);
        if (cur->state != T_RUNNING)
            cur = NULL;
    }
    return -1;
}

int main(void)
{
    static struct thread th[] = {
        { .script = "cs",          .loops = 40, .base_prio = 1 },
        { .script = "ccLcUs",      .loops = 12, .base_prio = 2 },
        { .script = "cccccccccc",  .loops = 9,  .base_prio = 4 },
        { .script = "cccc",        .loops = 20, .base_prio = 4 },
        { .script = "LccccUcc",    .loops = 10, .base_prio = 6 },
    };
    enum { N = sizeof th / sizeof th[0] };
    static const int want_cpu[N] = { 40, 36, 90, 80, 60 };
    unsigned digest = 0;

    for (int i = 0; i < N; i++) {
        th[i].prio = th[i].base_prio;
        enqueue(&th[i]);
    }
    int idle = simulate(th, N);
    for (int i = 0; i < N; i++) {
        if (th[i].cpu != want_cpu[i])
            return 2;
        digest = digest * 61 + (unsigned)th[i].finished_at;
    }
    if (idle < 0 || owner || waiters || ready_map)
        return 3;
    return (int)((digest + (unsigned)(switches * 3 + idle)) % 120) + 4;
}
