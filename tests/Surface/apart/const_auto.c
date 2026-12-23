/* An object with automatic storage duration defined const, modified through a
   pointer (C17 6.7.3p6). The semantics puts only the const objects with
   static storage duration in read-only storage. */
int main(void) { const int x = 1; int *p = (int *)&x; *p = 2; return *p - 2; }
