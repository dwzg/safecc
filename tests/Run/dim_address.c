/* The address of an array before its type is complete (C17 6.3.2.1p3, 6.2.5p22):
   its declaration stays as it is (safecc.Front.Rewrite, dimUnit), and the
   compiler takes it. */
extern int t[];
static int (*whole(void))[] { return &t; }
int t[3] = { 1, 2, 3 };
int main(void) { return (*whole())[2] + sizeof t / sizeof *t; }
