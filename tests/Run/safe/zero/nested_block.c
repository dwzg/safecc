/* An object in a block of a loop, a switch and a function that is called more than once; and one that
   the check follows, which is not set to 0. */
/* zero: pick: r */
/* zero: main: q */
/* status: 21 */
struct r { int v[2]; short k; };
static int pick(int c) {
    switch (c) {
    case 0: {
        struct r r;
        r.v[c] = 4;
        return r.v[0] + r.v[1 - c] + r.k;
    }
    default:
        return 5;
    }
}
int main(void) {
    int s = 0, done[3];
    for (int i = 0; i < 3; i++) done[i] = i;
    for (int i = 0; i < 2; i++) {
        unsigned char q[4];
        q[i] = (unsigned char)(i + 1);
        s += pick(i) + q[0] + q[1] + q[2] + q[3];
    }
    return s + pick(0) + done[2] + done[1] + done[0] + 2;
}
