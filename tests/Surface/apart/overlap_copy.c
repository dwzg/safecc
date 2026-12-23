/* A structure assigned to one that overlaps it, but not exactly (C17
   6.5.16.1p3). The semantics reads all the bytes, then stores them. */
struct s { int a[3]; };
union { struct s x; struct { int p; struct s y; } z; } u;
int main(void) { u.z.y = u.x; return 0; }
