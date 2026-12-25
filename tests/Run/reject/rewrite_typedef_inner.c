/* The types that the two declarations of T define are two (C17 6.7.2.3p5, 6.5.16.1p1). */
typedef struct { int a; } T; int main(void) { T x = { 0 }; { typedef struct { int a; } T; T y = x; return y.a; } }
