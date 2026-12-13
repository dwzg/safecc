/* A pointer to a const-qualified type converted to one that is not and
   assigned (C17 6.3.2.3p2, 6.7.3p6): not in the profile. */
static const int k = 3;
static void set(const int *q) {
  int *p = (int *)q;
  *p = 4;
}
int main(void) { set(&k); return k; }
