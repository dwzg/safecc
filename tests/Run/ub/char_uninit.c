/* C17 6.3.2.1p2: c could have been declared register and is not initialised,
   so reading it is undefined, also only to copy it. */
int main(void)
{
    unsigned char c;
    unsigned char d = c;
    (void)d;
    return 0;
}
