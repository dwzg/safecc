/*
 * A fixed-priority, tick-driven kernel in the shape used on small
 * microcontrollers.  There are no real stacks here: a task is a function
 * called once per time slice that keeps its place in a "resume point", in the
 * manner of protothreads.  Blocking calls therefore return a status and the
 * task macro returns to the scheduler.
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#define configMAX_PRIORITIES	8
#define configMAX_TASKS		8
#define FOREVER			0xFFFFFFFFu

struct tcb;
typedef void (*task_fn)(struct tcb *self);

enum task_state { TASK_READY, TASK_DELAYED, TASK_BLOCKED, TASK_DEAD };

struct list { struct tcb *head, *tail; };

struct tcb {
	const char *name;
	task_fn fn;
	void *arg;
	struct tcb *next;		/* ready or wait queue */
	struct list *queue;		/* the queue this task is in, if any */
	int resume;			/* resume point of the body */
	uint8_t base_prio, prio;
	uint8_t state;
	bool timed_out;
	uint32_t wake;
	uint32_t slices;
	struct mutex *waits_for;
	int i;				/* scratch variables of the body */
	uint32_t v;
};

struct mutex { struct tcb *owner; struct list waiters; };
struct msgq {
	uint32_t *buf;
	uint8_t cap, head, count;
	struct list readers, writers;
};

static struct {
	struct list ready[configMAX_PRIORITIES];
	uint32_t ready_mask;
	struct tcb tasks[configMAX_TASKS];
	int ntasks;
	uint32_t tick;
	uint32_t switches;
	const struct tcb *last;
} k;

static uint32_t trace_hash = 2166136261u;
static void trace(uint32_t what) { trace_hash = (trace_hash ^ what ^ k.tick << 12) * 16777619u; }

/* ---- lists: ordered by priority, FIFO among equals ---- */

static void list_insert(struct list *l, struct tcb *t)
{
	struct tcb **pp = &l->head;

	while (*pp && (*pp)->prio >= t->prio)
		pp = &(*pp)->next;
	t->next = *pp;
	*pp = t;
	if (!t->next)
		l->tail = t;
	t->queue = l;
}

static void list_remove(struct tcb *t)
{
	struct list *l = t->queue;
	struct tcb **pp, *prev = NULL;

	if (!l)
		return;
	for (pp = &l->head; *pp != t; pp = &(*pp)->next)
		prev = *pp;
	*pp = t->next;
	if (l->tail == t)
		l->tail = prev;
	t->next = NULL;
	t->queue = NULL;
	if (l == &k.ready[t->prio] && !l->head)
		k.ready_mask &= ~(1u << t->prio);
}

static void make_ready(struct tcb *t)
{
	list_remove(t);
	t->state = TASK_READY;
	list_insert(&k.ready[t->prio], t);
	k.ready_mask |= 1u << t->prio;
}

static void block_on(struct tcb *t, struct list *l, uint32_t timeout)
{
	list_remove(t);
	t->state = l ? TASK_BLOCKED : TASK_DELAYED;
	t->wake = timeout == FOREVER ? FOREVER : k.tick + timeout;
	t->timed_out = false;
	if (l)
		list_insert(l, t);
}

static void set_priority(struct tcb *t, uint8_t prio)
{
	struct list *q = t->queue;

	if (t->prio == prio)
		return;
	list_remove(t);
	t->prio = prio;
	if (t->state == TASK_READY)
		make_ready(t);
	else if (q)
		list_insert(q, t);
}

/* ---- services; "false" means: blocked, call again when resumed ---- */

static bool mutex_lock(struct tcb *t, struct mutex *m)
{
	struct tcb *o;

	if (!m->owner || m->owner == t) {
		m->owner = t;
		t->waits_for = NULL;
		return true;
	}
	t->waits_for = m;
	/* priority inheritance along the chain of owners */
	for (o = m->owner; o && o->prio < t->prio; o = o->waits_for ? o->waits_for->owner : NULL) {
		set_priority(o, t->prio);
		trace(0x100u + t->prio);
	}
	block_on(t, &m->waiters, FOREVER);
	return false;
}

static void mutex_unlock(struct tcb *t, struct mutex *m)
{
	struct tcb *w = m->waiters.head;

	set_priority(t, t->base_prio);
	m->owner = w;			/* direct hand-over */
	if (w)
		make_ready(w);
}

static bool msgq_send(struct tcb *t, struct msgq *q, uint32_t v)
{
	if (q->count == q->cap) {
		block_on(t, &q->writers, FOREVER);
		return false;
	}
	q->buf[(q->head + q->count++) % q->cap] = v;
	if (q->readers.head)
		make_ready(q->readers.head);
	return true;
}

static bool msgq_recv(struct tcb *t, struct msgq *q, uint32_t *v, uint32_t timeout)
{
	if (q->count == 0) {
		block_on(t, &q->readers, timeout);
		return false;
	}
	*v = q->buf[q->head];
	q->head = (uint8_t)((q->head + 1) % q->cap);
	q->count--;
	if (q->writers.head)
		make_ready(q->writers.head);
	return true;
}

static void kernel_tick(void)
{
	int i;

	k.tick++;
	for (i = 0; i < k.ntasks; i++) {
		struct tcb *t = &k.tasks[i];

		if (t->state != TASK_READY && t->state != TASK_DEAD &&
		    t->wake != FOREVER && t->wake <= k.tick) {
			t->timed_out = t->state == TASK_BLOCKED;
			t->wake = FOREVER;
			make_ready(t);
		}
	}
}

static void kernel_run(uint32_t until)
{
	while (k.tick < until) {
		struct tcb *t = NULL;
		int p;

		for (p = configMAX_PRIORITIES - 1; p >= 0; p--)
			if (k.ready_mask & 1u << p) {
				t = k.ready[p].head;
				break;
			}
		if (t) {
			if (t != k.last)
				k.switches++;
			k.last = t;
			t->slices++;
			t->fn(t);
			if (t->state == TASK_READY)	/* round robin */
				make_ready(t);
		}
		kernel_tick();
	}
}

static struct tcb *task_create(const char *name, task_fn fn, void *arg, uint8_t prio)
{
	struct tcb *t = &k.tasks[k.ntasks++];

	t->name = name;
	t->fn = fn;
	t->arg = arg;
	t->base_prio = t->prio = prio;
	t->wake = FOREVER;
	make_ready(t);
	return t;
}

/* ---- the body macros ---- */

#define TASK_BEGIN(t)	switch ((t)->resume) { case 0:
#define TASK_END(t)	} list_remove(t); (t)->state = TASK_DEAD
#define YIELD(t)	do { (t)->resume = __LINE__; return; case __LINE__:; } while (0)
#define DELAY(t, n)	do { block_on(t, NULL, n); YIELD(t); } while (0)
#define AWAIT(t, call)	do { (t)->resume = __LINE__; /* fall through */ case __LINE__: \
			     if (!(call)) return; } while (0)

/* ---- application ---- */

static struct mutex bus;
static uint32_t samples_buf[4];
static struct msgq samples = { .buf = samples_buf, .cap = 4 };
static uint32_t total, received, timeouts, bus_waits_max;

static void sensor_task(struct tcb *self)
{
	TASK_BEGIN(self);
	for (self->i = 0; self->i < 24; self->i++) {
		self->v = self->v * 25173u + 13849u;
		AWAIT(self, msgq_send(self, &samples, self->v >> 16 & 0xFF));
		trace(0x200u + (uint32_t)self->i);
		if (self->i % 6 == 5)
			DELAY(self, 9);
	}
	TASK_END(self);
}

static void logger_task(struct tcb *self)
{
	TASK_BEGIN(self);
	for (;;) {
		self->resume = 1;
		/* fall through */
	case 1:				/* line numbers are larger than this */
		if (self->timed_out) {
			self->timed_out = false;
			timeouts++;
			trace(0x300u);
		}
		if (!msgq_recv(self, &samples, &self->v, 5))
			return;
		total = total * 3u + self->v;
		received++;
		DELAY(self, 1 + self->v % 3);
	}
	TASK_END(self);
}

/* low priority: holds the bus for a long time */
static void flash_task(struct tcb *self)
{
	TASK_BEGIN(self);
	for (;;) {
		AWAIT(self, mutex_lock(self, &bus));
		for (self->i = 0; self->i < 6; self->i++) {
			trace(0x400u + self->prio);
			YIELD(self);
		}
		mutex_unlock(self, &bus);
		DELAY(self, 4);
	}
	TASK_END(self);
}

/* high priority: needs the bus briefly */
static void motor_task(struct tcb *self)
{
	TASK_BEGIN(self);
	for (;;) {
		DELAY(self, 13);
		self->v = k.tick;
		AWAIT(self, mutex_lock(self, &bus));
		if (k.tick - self->v > bus_waits_max)
			bus_waits_max = k.tick - self->v;
		trace(0x500u + (k.tick - self->v));
		mutex_unlock(self, &bus);
	}
	TASK_END(self);
}

/* medium priority: burns processor time */
static void crunch_task(struct tcb *self)
{
	uint32_t *acc = self->arg;

	TASK_BEGIN(self);
	for (self->i = 0; self->i < 120; self->i++) {
		*acc = *acc * 69069u + 1u;
		if (self->i % 10 == 9)
			DELAY(self, 7);
		else
			YIELD(self);
	}
	TASK_END(self);
}

int main(void)
{
	static uint32_t acc1 = 1, acc2 = 2;
	struct tcb *t[6];
	uint32_t h;
	int i;

	t[0] = task_create("flash", flash_task, NULL, 1);
	t[1] = task_create("logger", logger_task, NULL, 4);
	t[2] = task_create("sensor", sensor_task, NULL, 5);
	t[3] = task_create("motor", motor_task, NULL, 7);
	t[4] = task_create("crunch1", crunch_task, &acc1, 3);
	t[5] = task_create("crunch2", crunch_task, &acc2, 3);
	kernel_run(700);

	if (received != 24 || t[2]->state != TASK_DEAD || t[4]->state != TASK_DEAD)
		return 1;
	/* with inheritance the wait is bounded by the critical section */
	if (bus_waits_max == 0 || bus_waits_max > 9)
		return 2;
	if (t[0]->prio != t[0]->base_prio && bus.owner != t[0])
		return 3;

	h = trace_hash ^ total;
	for (i = 0; i < 6; i++)
		h = h * 31u + t[i]->slices + (uint32_t)(unsigned char)t[i]->name[0];
	h = h * 31u + k.switches;
	h = h * 31u + timeouts;
	h = h * 31u + (acc1 ^ acc2);
	return 4 + (int)((h ^ h >> 17) % 240u);
}
