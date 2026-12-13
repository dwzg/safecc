/* A named label in the body of a switch is not in the profile. */
int main(void) {
    int x = 1;
    switch (x) {
    case 1:
    l:
        return 1;
    }
    goto l;
}
