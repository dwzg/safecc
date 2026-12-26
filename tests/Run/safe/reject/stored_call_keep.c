/* A function that stores the pointer it is given (C17 6.2.4p2: the object
   must outlive it) is not called through a stored pointer, which does not
   tell which function runs. */
static const int *last;
static void keep(const int *p) { last = p; }
static void (*const table[1])(const int *) = {keep};
int main(void) {
  { int a = 3; table[0](&a); }
  return *last;
}
