/* A state machine over a pseudo-random input: a switch in a loop, with
   the state in an object of static storage duration. */
static unsigned seed = 7u;
static int state;
static int accepted;

static int input(void) {
    seed = seed * 1664525u + 1013904223u;
    return (int)((seed >> 24) % 3u);
}

static void step(int in) {
    switch (state) {
    case 0:
        if (in == 0) state = 1;
        break;
    case 1:
        switch (in) {
        case 0: break;
        case 1: state = 2; break;
        default: state = 0;
        }
        break;
    case 2:
        if (in == 2) { accepted++; state = 0; }
        else if (in == 0) state = 1;
        else state = 0;
        break;
    default:
        state = 0;
    }
}

int main(void) {
    for (int i = 0; i < 400; i++) step(input());
    return accepted & 127;
}
