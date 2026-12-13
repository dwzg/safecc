/* Objects of static storage duration of integer type (C17 6.2.4p3): zero
   without an initialiser (C17 6.7.9p10), shared by all calls. */
int g;
static int count = 3;
unsigned char wrap = 250;
long big = -5;
_Bool flag = 1;

static void bump(int by) {
    count += by;
    wrap += 10;
    g++;
}

static int next(void) {
    static int n = 40;
    return n++;
}

static int shadow(void) {
    int g = 7;
    g++;
    return g;
}

int main(void) {
    int r = g;
    bump(4);
    bump(-1);
    r += count + wrap + (int)big + flag;
    next();
    r += next() + shadow() + g;
    return r & 127;
}
