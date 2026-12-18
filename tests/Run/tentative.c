/* Tentative definitions (C17 6.9.2p2): an array of unknown size that is
   only tentatively defined gets one element, set to zero (EXAMPLE 2 of
   6.9.2p5); repeated tentative definitions define one object. */
int one[];
int x;
int x;
int y;
int y = 7;
int y;
int main(void) {
  one[0] += 5;
  return one[0] + x + y;
}
