/* An object of static storage duration of pointer type that the program
   assigns (C17 6.5.16.1p1): a function it calls may assign it too, and
   whether it points to an object of the type it points to is then not
   known from the function alone; not in the profile yet. */
int x, y;
int *p = &x;
int main(void) {
  p = &y;
  return *p;
}
