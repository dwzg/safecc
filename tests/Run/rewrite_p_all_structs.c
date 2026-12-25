/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct pt { int x; }; static int f(struct pt a, struct pt b, struct pt c, struct pt d, struct pt e, struct pt g, struct pt h, struct pt i, struct pt j) { return a.x + j.x; } int main(void) { struct pt v = { 3 }; return f(v, v, v, v, v, v, v, v, v); }
