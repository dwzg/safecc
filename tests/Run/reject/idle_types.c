/* Two declarations of a function that is not used have types that are not compatible (C17 6.7p4). */
int f(int a); int f(long a); int main(void) { return 0; }
