/* A structure that holds the address of an object of the function (C17
   6.2.4p2): not in the profile, as a stored pointer points to objects of
   static storage duration only. */
struct s { int *p; };
int main(void) { int x = 1; struct s s = {&x}; return *s.p; }
