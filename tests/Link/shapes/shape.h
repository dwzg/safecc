/* Types, objects and functions that two translation units share. */
#ifndef SHAPE_H
#define SHAPE_H
struct point { int x, y; };
typedef struct { struct point a, b; } rect;
struct node;                       /* opaque here */
struct list { struct node *head; int n; };
extern int counter;
extern const char *const names[];
int area(const rect *r);
void push(struct list *l, int v);
int sum(const struct list *l);
static inline int twice(int x) { return 2 * x; }
#endif
