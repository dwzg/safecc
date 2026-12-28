/* The size of an array that only the end of the unit completes (C17 6.5.3.4p1, 6.9.2p2). */
int t[]; int main(void) { return sizeof t; }
