/* C17 6.7p4: declarations of one object with types that are not compatible */
extern int x;
long x = 1;
int main(void) { return x != 0; }
