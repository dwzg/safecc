/* A structure or union type that a member, an object, a typedef name or a
   function's return type names before its declaration is declared there, at
   file scope, and completed later (C17 6.7.2.3p8, 6.2.1p4). */
#include <stddef.h>
struct task {
	const char *name;
	struct list *queue;             /* not declared before */
	struct task *next;
	struct mutex *waits_for;
	union slot *slots[2];
	int (*run)(struct task *self, struct list *l);
};
typedef struct mutex mutex_t;
struct mutex *lock(struct mutex *m);    /* a return type; the parameter names the same type */

struct list { struct task *head, *tail; int n; };
struct mutex { struct task *owner; struct list waiters; };
union slot { long l; char c[4]; struct pool *p; };
struct pool { union slot s[2]; struct pool *next; };
static struct pool *pools;

static void push(struct list *l, struct task *t)
{
	t->next = NULL, t->queue = l;
	if (l->tail) l->tail->next = t; else l->head = t;
	l->tail = t, l->n++;
}
struct mutex *lock(struct mutex *m) { return m->owner ? NULL : m; }
static int run(struct task *self, struct list *l) { return self->queue == l ? l->n : -1; }

int main(void)
{
	static struct pool p;
	struct list l = {0};
	mutex_t m = {0};
	struct task a = { .name = "a", .run = run }, b = { .name = "b", .run = run, .waits_for = &m };
	pools = &p;
	p.s[1].p = pools;
	a.slots[1] = &p.s[1];
	push(&l, &a), push(&l, &b);
	if (lock(&m) != &m) return 1;
	m.owner = &a, push(&m.waiters, &b);
	if (lock(&m) || b.waits_for->owner->name[0] != 'a') return 2;
	return a.run(&a, &l) * 100 + b.run(&b, &l) * 10 + m.waiters.n + (a.slots[1]->p->next == NULL);
}
