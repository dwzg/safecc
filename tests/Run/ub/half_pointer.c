/* C17 6.2.6.1p4, 6.5.3.2p4; TS 6010: half of a pointer copied over another one
   is no pointer to an object, wherever its address lies. */
int main(void)
{
    int x[2] = {1, 2}, y[2] = {3, 4};
    int *p = &x[0], *q = &y[0];
    unsigned char *a = (unsigned char *)&p, *b = (unsigned char *)&q;
    for (unsigned i = 0; i < sizeof p / 2; i++) a[i] = b[i];
    return *p;
}
