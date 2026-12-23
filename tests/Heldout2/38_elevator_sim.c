/*
 * Discrete-event simulation of a group of lifts.
 *
 * Events live in a binary heap ordered by (time, sequence number), so that
 * simultaneous events are handled in the order in which they were scheduled.
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#define FLOORS          12
#define CARS            3
#define CAPACITY        6
#define MAX_PEOPLE      300
#define MAX_EVENTS      400

#define T_FLOOR         20      /* tenths of a second between floors */
#define T_DOOR          30
#define T_BOARD         10

typedef enum { EV_ARRIVE, EV_CAR_AT_FLOOR, EV_DOOR_CLOSED } EventType;
typedef enum { DIR_DOWN = -1, DIR_IDLE = 0, DIR_UP = 1 } Direction;

typedef struct {
    long      time;
    uint32_t  seq;
    EventType type;
    union {
        int person;
        int car;
    } u;
} Event;

typedef struct {
    int  from, to;
    long arrived, boarded, delivered;
    int  next;                  /* in a waiting queue; -1 ends it */
} Person;

typedef struct {
    int       floor;
    Direction dir;
    bool      moving, door_open;
    int       load;
    int       riders[CAPACITY];
    uint16_t  assigned;         /* floors with a hall call given to this car */
    long      travelled;
} Car;

typedef struct { int head, tail; } Queue;

typedef struct {
    long     now;
    uint32_t seq;
    Event    heap[MAX_EVENTS];
    int      nevents;
    Person   people[MAX_PEOPLE];
    int      npeople, delivered;
    Queue    hall[FLOORS][2];           /* 0: going down, 1: going up */
    Car      cars[CARS];
    uint32_t rng;
    unsigned handled;
} Sim;

/* ---- event queue ---- */

static bool earlier(const Event *a, const Event *b)
{
    return a->time != b->time ? a->time < b->time : a->seq < b->seq;
}

static void schedule(Sim *s, long delay, EventType type, int id)
{
    Event e;
    int i = s->nevents++;

    e.time = s->now + delay;
    e.seq = s->seq++;
    e.type = type;
    if (type == EV_ARRIVE)
        e.u.person = id;
    else
        e.u.car = id;
    for (; i > 0 && earlier(&e, &s->heap[(i - 1) / 2]); i = (i - 1) / 2)
        s->heap[i] = s->heap[(i - 1) / 2];
    s->heap[i] = e;
}

static Event next_event(Sim *s)
{
    Event top = s->heap[0], last = s->heap[--s->nevents];
    int i = 0, child;

    while ((child = 2 * i + 1) < s->nevents) {
        if (child + 1 < s->nevents && earlier(&s->heap[child + 1], &s->heap[child]))
            child++;
        if (!earlier(&s->heap[child], &last))
            break;
        s->heap[i] = s->heap[child];
        i = child;
    }
    s->heap[i] = last;
    return top;
}

/* ---- waiting queues ---- */

static void enqueue(Sim *s, Queue *q, int person)
{
    s->people[person].next = -1;
    if (q->head < 0)
        q->head = person;
    else
        s->people[q->tail].next = person;
    q->tail = person;
}

static int dequeue(Sim *s, Queue *q)
{
    int p = q->head;
    if (p >= 0)
        q->head = s->people[p].next;
    return p;
}

/* ---- car control: the collective algorithm ---- */

static bool rider_for(const Sim *s, const Car *c, int floor)
{
    int i;
    for (i = 0; i < c->load; i++)
        if (s->people[c->riders[i]].to == floor)
            return true;
    return false;
}

static bool wants_stop(const Sim *s, const Car *c, int floor)
{
    return rider_for(s, c, floor) || (c->assigned >> floor & 1);
}

static bool work_beyond(const Sim *s, const Car *c, Direction d)
{
    int f;
    for (f = c->floor + d; f >= 0 && f < FLOORS; f += d)
        if (wants_stop(s, c, f))
            return true;
    return false;
}

static Direction choose_direction(const Sim *s, const Car *c)
{
    Direction d = c->dir == DIR_IDLE ? DIR_UP : c->dir;
    if (work_beyond(s, c, d))
        return d;
    d = d == DIR_UP ? DIR_DOWN : DIR_UP;
    return work_beyond(s, c, d) ? d : DIR_IDLE;
}

static void open_doors(Sim *s, int id);

static void depart(Sim *s, int id)
{
    Car *c = &s->cars[id];

    c->dir = choose_direction(s, c);
    if (c->dir == DIR_IDLE) {
        if (wants_stop(s, c, c->floor))
            open_doors(s, id);
        return;
    }
    c->moving = true;
    schedule(s, T_FLOOR, EV_CAR_AT_FLOOR, id);
}

static void open_doors(Sim *s, int id)
{
    Car *c = &s->cars[id];
    long busy = T_DOOR;
    int i, kept = 0, pass;

    c->door_open = true;
    c->moving = false;
    c->assigned &= (uint16_t)~(1u << c->floor);
    for (i = 0; i < c->load; i++) {
        Person *p = &s->people[c->riders[i]];
        if (p->to == c->floor) {
            p->delivered = s->now + busy;
            s->delivered++;
            busy += T_BOARD;
        } else {
            c->riders[kept++] = c->riders[i];
        }
    }
    c->load = kept;

    /* board those going our way first; when nothing is left ahead, the others */
    for (pass = 0; pass < 2; pass++) {
        int up = (c->dir != DIR_DOWN) ^ pass;
        if (pass == 1 && c->dir != DIR_IDLE && (c->load > 0 || work_beyond(s, c, c->dir)))
            break;
        while (c->load < CAPACITY) {
            int p = dequeue(s, &s->hall[c->floor][up]);
            if (p < 0)
                break;
            s->people[p].boarded = s->now + busy;
            c->riders[c->load++] = p;
            busy += T_BOARD;
        }
    }
    schedule(s, busy, EV_DOOR_CLOSED, id);
}

/* ---- dispatcher ---- */

static int cost(const Sim *s, const Car *c, int floor)
{
    int d = floor > c->floor ? floor - c->floor : c->floor - floor;
    bool towards = c->dir == DIR_IDLE || (floor - c->floor) * c->dir >= 0;
    int stops = 0, f;

    for (f = 0; f < FLOORS; f++)
        stops += wants_stop(s, c, f);
    return d * 2 + (towards ? 0 : 2 * FLOORS) + stops * 3 + c->load * 2;
}

static void hall_call(Sim *s, int floor)
{
    int i, best = 0;

    for (i = 0; i < CARS; i++)
        if (s->cars[i].assigned >> floor & 1)
            return;
    for (i = 1; i < CARS; i++)
        if (cost(s, &s->cars[i], floor) < cost(s, &s->cars[best], floor))
            best = i;
    s->cars[best].assigned |= (uint16_t)(1u << floor);
    if (!s->cars[best].moving && !s->cars[best].door_open)
        depart(s, best);
}

static void handle(Sim *s, const Event *e)
{
    Car *c;

    switch (e->type) {
    case EV_ARRIVE: {
        const Person *p = &s->people[e->u.person];
        enqueue(s, &s->hall[p->from][p->to > p->from], e->u.person);
        hall_call(s, p->from);
        break;
    }
    case EV_CAR_AT_FLOOR:
        c = &s->cars[e->u.car];
        c->floor += c->dir;
        c->travelled++;
        if (wants_stop(s, c, c->floor))
            open_doors(s, e->u.car);
        else
            depart(s, e->u.car);
        break;
    case EV_DOOR_CLOSED: {
        int floor;
        c = &s->cars[e->u.car];
        c->door_open = false;
        floor = c->floor;
        depart(s, e->u.car);
        if (s->hall[floor][0].head >= 0 || s->hall[floor][1].head >= 0)
            hall_call(s, floor);        /* somebody was left behind */
        break;
    }
    }
}

/* ---- experiment ---- */

static uint32_t rnd(Sim *s, uint32_t n)
{
    s->rng = s->rng * 1103515245u + 12345u;
    return (s->rng >> 16) % n;
}

static void sim_init(Sim *s, uint32_t seed, int people, int gap, int lobby_percent)
{
    long t = 0;
    int i;

    *s = (Sim){ .rng = seed };
    for (i = 0; i < FLOORS; i++)
        s->hall[i][0].head = s->hall[i][1].head = -1;
    for (i = 0; i < CARS; i++)
        s->cars[i].floor = i * (FLOORS - 1) / (CARS - 1);
    for (i = 0; i < people; i++) {
        Person *p = &s->people[s->npeople++];
        p->from = (int)rnd(s, 100) < lobby_percent ? 0 : (int)rnd(s, FLOORS);
        do
            p->to = (int)rnd(s, FLOORS);
        while (p->to == p->from);
        t += (long)rnd(s, (uint32_t)(2 * gap));
        p->arrived = t;
        schedule(s, t, EV_ARRIVE, i);
    }
}

typedef struct { long mean_wait, worst_wait, mean_total, floors, end; } Report;

static bool run(Sim *s, Report *r)
{
    int i;

    while (s->nevents > 0) {
        Event e = next_event(s);
        if (e.time < s->now || ++s->handled > 100000)
            return false;
        s->now = e.time;
        handle(s, &e);
    }
    if (s->delivered != s->npeople)
        return false;
    *r = (Report){ 0, 0, 0, 0, s->now };
    for (i = 0; i < s->npeople; i++) {
        const Person *p = &s->people[i];
        long wait = p->boarded - p->arrived;
        /* nobody travels faster than a car */
        int d = p->to > p->from ? p->to - p->from : p->from - p->to;
        if (wait < 0 || p->delivered - p->boarded < (long)d * T_FLOOR)
            return false;
        r->mean_wait += wait;
        r->mean_total += p->delivered - p->arrived;
        if (wait > r->worst_wait)
            r->worst_wait = wait;
    }
    r->mean_wait /= s->npeople;
    r->mean_total /= s->npeople;
    for (i = 0; i < CARS; i++)
        r->floors += s->cars[i].travelled;
    return true;
}

int main(void)
{
    static Sim sim;
    static const struct { uint32_t seed; int people, gap, lobby; } runs[] = {
        { 1, 1, 10, 100 }, { 2, 60, 200, 0 }, { 3, 300, 40, 50 }, { 4, 300, 15, 90 }, { 5, 200, 1, 20 },
    };
    uint32_t h = 2166136261u;
    long light = 0;
    size_t i;

    for (i = 0; i < sizeof runs / sizeof runs[0]; i++) {
        Report r;
        sim_init(&sim, runs[i].seed, runs[i].people, runs[i].gap, runs[i].lobby);
        if (!run(&sim, &r))
            return 1 + (int)i;
        if (i == 1)
            light = r.mean_wait;
        else if (i == 3 && r.mean_wait <= light)
            return 10;                  /* a rush has to hurt */
        h = (h ^ (uint32_t)r.mean_wait) * 16777619u;
        h = (h ^ (uint32_t)r.worst_wait) * 16777619u;
        h = (h ^ (uint32_t)r.mean_total) * 16777619u;
        h = (h ^ (uint32_t)r.floors) * 16777619u;
        h = (h ^ (uint32_t)r.end) * 16777619u;
        h = (h ^ sim.handled) * 16777619u;
    }
    return 11 + (int)((h ^ h >> 16) % 239u);
}
