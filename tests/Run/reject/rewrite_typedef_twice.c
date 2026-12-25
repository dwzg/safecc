/* Two structure types without a tag are two types, so that T is declared twice (C17 6.7.2.3p5, 6.7p3). */
int main(void) { typedef struct { int a; } T; typedef struct { int a; } T; T x = { 0 }; return x.a; }
