double d[2] = {1, 2}; int main(void) { double *p = d; *p++ += *p; return (int)d[0]; }
