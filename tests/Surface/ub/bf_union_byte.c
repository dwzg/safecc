/* A bit-field and a character of a union that has its bits (C17 6.5p2). */
union { struct { unsigned p : 9, a : 4; } u; unsigned char c[4]; } w;
int main(void) { return (w.u.a = 1) + (w.c[1] = 2); }
