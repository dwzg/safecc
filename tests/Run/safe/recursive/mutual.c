/* Two functions that call each other (C17 6.5.2.2p11): in the safe
   profile, but with no bound on the memory the program takes
   (docs/planning/07-safe-profile.md), as the depth of the calls depends
   on the argument. */
static int odd(int n);

static int even(int n) { return n == 0 ? 1 : odd(n - 1); }

static int odd(int n) { return n == 0 ? 0 : even(n - 1); }

int main(void) { return even(10) * 4 + odd(7) * 2 + even(3); }
