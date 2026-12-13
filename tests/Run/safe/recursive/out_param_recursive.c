/* A function may pass its out-parameter on to itself: the check finds
   its out-parameters by dropping, from all that may be, those with which
   it does not pass, until none is dropped (C17 6.3.2.1p2, 6.5.2.2p4). */
static void deep(int *p, int n) {
  if (n > 0) {
    deep(p, n - 1);
    *p += 1;
  } else {
    *p = 0;
  }
}

int main(void) {
  int d;
  deep(&d, 4);
  return d;
}
