/* A function that passes on the address of one member of what its
   out-parameter points to fills that member only: the object is not
   assigned as a whole, so the caller may not read it (C17 6.3.2.1p2). */
struct point { int x; int y; };
static void get(int *p) { *p = 5; }
static void half(struct point *p) { get(&p->x); }
int main(void) {
    struct point q;
    half(&q);
    return q.x;
}
