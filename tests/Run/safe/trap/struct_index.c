/* A structure assigned to an element of an array outside the array
   (C17 6.5.6p8): status 134. */
struct p { int x; int y; };
static struct p tab[3];
static int n = 3;
int main(void) { struct p a = {1, 2}; tab[n] = a; return tab[0].x; }
