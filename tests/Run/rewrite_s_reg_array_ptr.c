/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
int main(void) { int a[3] = { 1, 2, 3 }; register int *p = a, s = 0; register int (*q)[3] = &a; for (register int i = 0; i < 3; i++) s += *p++; return s + (*q)[2]; }
