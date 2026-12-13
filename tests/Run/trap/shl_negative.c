/* A left shift of a negative value (C17 6.5.7p4). */
int n = 1;
int main(void) { int x = -1; return (x << n) & 1; }
