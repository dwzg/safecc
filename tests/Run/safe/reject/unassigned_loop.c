/* An object assigned only in the body of a loop whose number of
   iterations the check does not know: the body may not run, so x may be
   read before it is assigned (C17 6.2.4p6, 6.3.2.1p2). */
int main(void) {
  int x;
  int n = 3;
  for (int i = 0; i < n; i++) x = i;
  return x;
}
