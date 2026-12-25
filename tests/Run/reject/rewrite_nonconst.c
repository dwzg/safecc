/* The initializer of a compound literal outside a function is no constant expression (C17 6.5.2.5p3). */
int g = 1; int *p = (int[]){ g }; int main(void) { return *p; }
