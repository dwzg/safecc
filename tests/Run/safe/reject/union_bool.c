/* A union with a _Bool member: not every byte stored as the other member
   is a value of _Bool (C17 6.2.6.1p5), so the profile has none. */
union u { unsigned char c; _Bool b; };
int main(void) { union u v; v.c = 2; return v.b; }
