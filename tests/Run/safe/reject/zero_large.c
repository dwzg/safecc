/* An array of more scalars than the profile sets to 0, each by an assignment of its own (Front.Zero.most). */
static void fill(unsigned char *p, int c) { if (c) p[0] = 1; }
int main(void) {
    unsigned char buf[4096];
    fill(buf, 0);
    return buf[4095];
}
