/* The size of an array in the initializer that determines it (C17 6.5.3.4p1, 6.7.9p22). */
int t[]; int t[] = { 1, sizeof t }; int main(void) { return t[1]; }
