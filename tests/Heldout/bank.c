/*
 * Discrete-event simulation of a bank branch: customers arrive at random,
 * wait in a single queue and are served by the first free teller.  Events are
 * kept in a sorted linked list.  Integer time (seconds) and an integer random
 * source keep the run reproducible.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define MAX_EVENTS  16
#define MAX_QUEUE   64
#define MAX_TELLERS 4
#define CLOSING     (4 * 3600)

enum event_kind { ARRIVAL, DEPARTURE };

struct event {
    struct event *next;
    int time;
    enum event_kind kind;
    int teller;
};

struct sim {
    struct event pool[MAX_EVENTS];
    struct event *free, *agenda;
    int now;

    int queue[MAX_QUEUE];           /* arrival times, circular */
    int qhead, qlen;

    int ntellers;
    int busy_since[MAX_TELLERS];    /* -1 when idle */

    uint32_t rng;

    struct {
        int arrived, served, balked;
        int max_queue, max_wait;
        long total_wait, total_busy;
        long queue_area;            /* integral of queue length over time */
    } st;
};

static int uniform(struct sim *s, int lo, int hi)
{
    s->rng = s->rng * 1664525u + 1013904223u;
    return lo + (int)((s->rng >> 16) % (uint32_t)(hi - lo + 1));
}

static bool schedule(struct sim *s, int delay, enum event_kind kind, int teller)
{
    struct event *e = s->free;
    struct event **p;

    if (e == NULL)
        return false;
    s->free = e->next;
    e->time = s->now + delay;
    e->kind = kind;
    e->teller = teller;

    /* after events of the same time, so ties are first come first served */
    for (p = &s->agenda; *p && (*p)->time <= e->time; p = &(*p)->next)
        ;
    e->next = *p;
    *p = e;
    return true;
}

static void begin_service(struct sim *s, int teller, int arrived_at)
{
    int wait = s->now - arrived_at;

    s->st.total_wait += wait;
    if (wait > s->st.max_wait)
        s->st.max_wait = wait;
    s->busy_since[teller] = s->now;
    /* one customer in eight has complicated business */
    schedule(s, uniform(s, 0, 7) ? uniform(s, 60, 240) : uniform(s, 400, 900),
             DEPARTURE, teller);
}

static void on_arrival(struct sim *s)
{
    s->st.arrived++;
    if (s->now < CLOSING)
        schedule(s, uniform(s, 10, 110), ARRIVAL, -1);

    for (int t = 0; t < s->ntellers; t++) {
        if (s->busy_since[t] < 0) {
            begin_service(s, t, s->now);
            return;
        }
    }
    if (s->qlen == MAX_QUEUE || (s->qlen > 10 && uniform(s, 0, 2) == 0)) {
        s->st.balked++;
        return;
    }
    s->queue[(s->qhead + s->qlen++) % MAX_QUEUE] = s->now;
    if (s->qlen > s->st.max_queue)
        s->st.max_queue = s->qlen;
}

static void on_departure(struct sim *s, int teller)
{
    s->st.served++;
    s->st.total_busy += s->now - s->busy_since[teller];
    s->busy_since[teller] = -1;
    if (s->qlen > 0) {
        int arrived_at = s->queue[s->qhead];
        s->qhead = (s->qhead + 1) % MAX_QUEUE;
        s->qlen--;
        begin_service(s, teller, arrived_at);
    }
}

static void simulate(struct sim *s, int ntellers, uint32_t seed)
{
    *s = (struct sim){ .ntellers = ntellers, .rng = seed };
    for (int i = 0; i < MAX_EVENTS; i++) {
        s->pool[i].next = s->free;
        s->free = &s->pool[i];
    }
    for (int t = 0; t < MAX_TELLERS; t++)
        s->busy_since[t] = -1;

    schedule(s, 0, ARRIVAL, -1);
    while (s->agenda) {
        struct event *e = s->agenda;
        s->agenda = e->next;
        s->st.queue_area += (long)s->qlen * (e->time - s->now);
        s->now = e->time;
        if (e->kind == ARRIVAL)
            on_arrival(s);
        else
            on_departure(s, e->teller);
        e->next = s->free;
        s->free = e;
    }
}

int main(void)
{
    static struct sim s;
    long prev_wait = -1;
    unsigned digest = 0;

    for (int tellers = 2; tellers <= MAX_TELLERS; tellers++) {
        simulate(&s, tellers, 4711);
        if (s.st.arrived != s.st.served + s.st.balked || s.qlen != 0)
            return 1;
        /* Little's law, exact for an emptied system */
        if (s.st.queue_area != s.st.total_wait)
            return 2;
        if (s.st.total_busy > (long)tellers * s.now || s.now < CLOSING)
            return 3;
        long mean = s.st.total_wait / s.st.served;
        if (prev_wait >= 0 && mean > prev_wait)
            return 4;               /* more tellers cannot hurt here */
        prev_wait = mean;
        digest = digest * 101 + (unsigned)mean + (unsigned)s.st.max_queue * 7
               + (unsigned)s.st.max_wait + (unsigned)s.st.balked;
    }
    return (int)(digest % 115) + 5;
}
