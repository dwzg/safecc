/* A shift of long long by its width (C17 6.5.7p3). */
long long a = 1; int n = 64;
int main(void) { return (int)(a << n); }
