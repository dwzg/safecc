/* C17 6.5.8p5: the relation of pointers into different objects */
static int a, b;
int main(void) { return &a < &b; }
