/* A shift of unsigned long long by a negative count (C17 6.5.7p3). */
unsigned long long a = 1; int n = -1;
int main(void) { return (int)(a >> n); }
