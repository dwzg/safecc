/* two parameters with one name in the type of a parameter (C17 6.7p3) */
int f(int a, int (*g)(int a, int a));
int main(void){ return 0; }
