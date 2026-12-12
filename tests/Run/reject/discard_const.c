/* C17 6.5.16.1p1: a conversion that discards a qualifier */
int main(void) { const int k = 1; int *p = &k; return *p; }
