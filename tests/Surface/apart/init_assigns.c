/* The initializer is a full expression (C17 6.8p4), so its side effects come
   before what follows it. The semantics takes the initialization for an
   assignment, whose store is unsequenced with them (6.5.16p3). */
int main(void) { int x = x = 3; return x - 3; }
