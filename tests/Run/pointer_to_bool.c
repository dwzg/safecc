/* A pointer converted to _Bool as if by assignment (C17 6.5.16.1p1, 6.3.1.2p1):
   0 for a null pointer, 1 for any other, in an assignment, an initializer, a
   list of them, an argument and a return statement. */
#include <stdbool.h>
#include <stddef.h>

struct node { int v; struct node *next; };
struct flags { bool some; int n; bool more[2]; };

static int calls;
static struct node *step(struct node *p) { calls++; return p->next; }

static bool has(const struct node *p) { return p; }
static bool has_next(struct node *p) { return step(p); }
static int count(bool a, int b, _Bool c) { return a + 10 * b + 100 * c; }
static int twice(int x) { return 2 * x; }

int main(void)
{
	struct node b = { 2, NULL }, a = { 1, &b };
	int arr[2] = { 0, 0 }, r = 0;
	int (*f)(int) = twice, (*g)(int) = 0;
	void *none = NULL;

	bool x = &a, y = none, z = arr;
	if (!x || y || !z) return 1;
	x = b.next;
	y = a.next;
	if (x || !y) return 2;
	/* the value of the assignment is the value of the object */
	if ((x = &b) != 1 || (y = b.next) != 0) return 3;
	int n = x = &a;
	if (n != 1) return 4;

	struct flags s = { a.next, 5, { b.next, &a } };
	if (!s.some || s.n != 5 || s.more[0] || !s.more[1]) return 5;
	s = (struct flags){ .n = 1, .some = none, .more = { [1] = "text" } };
	if (s.some || s.more[0] || !s.more[1]) return 6;

	if (!has(&a) || has(b.next) || !has_next(&a) || has_next(&b) || calls != 2) return 7;
	if (count(&a, 3, b.next) != 31 || count(none, 0, &r) != 100) return 8;

	x = f; y = g;
	if (!x || y) return 9;
	x = twice;
	r += x + f(3);

	volatile bool w = &r;
	const bool c = none;
	r += w + c;
	for (struct node *p = &a; (x = p); p = p->next) r += p->v;
	return r;
}
