/* A function that is only declared, with one type that is written in two ways
   (C17 6.7.6.3p7): these declarations stay as they are (safecc.Front.Rewrite,
   idleUnit), and the compiler takes them. */
int rows(int *a);
int rows(int a[3]);
int main(void) { return 5; }
