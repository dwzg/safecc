/* TS 6010: every other byte of two pointers to different objects. */
int main(void)
{
    int x = 1, y = 2;
    int *p = &x, *q = &y, *r;
    unsigned char *a = (unsigned char *)&p, *b = (unsigned char *)&q, *c = (unsigned char *)&r;
    for (unsigned i = 0; i < sizeof p; i++) c[i] = i % 2 ? a[i] : b[i];
    return *r;
}
