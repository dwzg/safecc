int main(void) {
    int x = 2, r = 0;
    switch (x) {
    case 1: r = 1;
        while (r < 5) { case 2: r += 2; }
    }
    return r;
}
