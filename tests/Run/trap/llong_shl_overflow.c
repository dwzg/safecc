/* A left shift of long long into the sign bit (C17 6.5.7p4). */
long long a = 3; int n = 62;
int main(void) { return (int)((a << n) & 1); }
