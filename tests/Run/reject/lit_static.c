/* C17 6.7.9p4, 6.5.2.5p5: a compound literal in a function is no constant */
int main(void) { static int *p = (int[]){ 1, 2 }; return *p; }
