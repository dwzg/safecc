/* Functions that are defined with an empty list (C17 6.7.6.3p14): they have no parameters.
   Some are declared with an empty list or with (void) too, before and after (6.7p4). */
static int calls;

int counter();
static int *where();
static int counted() { calls++; return calls; }
int counter(void) { return counted() + 10; }
int counter();
static int *where() { static int n = 5; return &n; }
static void twice() { counted(); counted(); }

int main() {
  int r = counter();               /* 11 */
  twice();
  r += *where() + counted();       /* 5 + 4 */
  *where() = 7;
  return r * 2 + where()[0];       /* 47 */
}
