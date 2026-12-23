int main(void){ int a[3] = {1, 2, 3}, *p = a; *p++ = *p; return a[0]; }
