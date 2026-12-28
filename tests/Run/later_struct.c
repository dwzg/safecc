/* Pointers at file scope to structures that are completed after them (C17
   6.7.2.3p4, 6.2.5p22): they are declared behind the structures
   (safecc.Front.Rewrite, laterUnit). */
#include <stddef.h>

static struct node *head;
struct tree;
typedef struct tree tree;
typedef struct job job;
tree *root = NULL;
static struct node *table[4], *const nothing = 0;
extern job *queue;

int length(const struct node *p);

struct node { int v; struct node *next; };
struct tree { int key; tree *left, *right; struct node *list; };
struct job { int id; job *next; };
job *queue;

static void push(struct node *n) { n->next = head; head = n; }
int length(const struct node *p) { int n = 0; for (; p; p = p->next) n++; return n; }

int main(void)
{
	struct node a = { 1 }, b = { 2 }, c = { 3 };
	tree t = { 7 }, l = { 5 };
	job j = { 9 };
	if (head || root || queue || nothing || table[3]) return 1;
	push(&a); push(&b); push(&c);
	table[1] = head->next;
	root = &t; t.left = &l; l.list = table[1];
	queue = &j;
	return length(head) + root->left->list->v + queue->id + sizeof *table[0] / sizeof(void *);
}
