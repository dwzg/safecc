/* An object of static storage duration of pointer type that is assigned
   the address of an object of automatic storage duration (C17 6.2.4p2):
   such an object may hold a pointer that outlives what it points to. */
int y;
int *p = &y;
int main(void) {
  int x = 1;
  p = &x;
  return *p;
}
