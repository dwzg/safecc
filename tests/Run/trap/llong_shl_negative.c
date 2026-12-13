/* A left shift of a negative long long (C17 6.5.7p4). */
long long a = -1; int n = 1;
int main(void) { return (int)(a << n); }
