/* An index outside a `const` array (C17 6.5.2.1p2, 6.5.6p8): the checked
   index ends the program. */
static const int table[4] = {1, 2, 3, 4};

static int get(int i) { return table[i]; }

int main(void) {
    int s = 0;
    for (int i = 0; i <= 4; i++) s += get(i);
    return s;
}
