/* A pointer to a `const` object: pointers are not in the profile. */
static const int table[4] = {1, 2, 3, 4};

int main(void) {
    const int *p = table;
    return p[1];
}
