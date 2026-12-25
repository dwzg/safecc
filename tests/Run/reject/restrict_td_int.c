/* restrict on a typedef name for an integer type (C17 6.7.3p2) */
typedef int T;
int main(void){ restrict T a = 0; return a; }
