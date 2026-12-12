/* Statements and external definitions (C17 6.8, 6.9). */
int g1, g2 = 2;
static int helper(int n);
int main(void) {
  int a = 0, i;
  ;
  { }
  { int b = 1; a += b; { a++; } }
  if (a) a = 1;
  if (a) a = 2; else a = 3;
  if (a) if (g1) a = 4; else a = 5;       /* else goes with the nearest if */
  if (a) { a = 6; } else if (g2) { a = 7; } else { a = 8; }
  switch (a) {
    case 1: a = 10; break;
    case 2:
    case 1 + 2: a = 11;
    default: a = 12; break;
  }
  switch (a) ;
  while (a > 100) a--;
  do a++; while (a < 3);
  do { a++; } while (a < 5);
  for (i = 0; i < 3; i++) a += i;
  for (;;) break;
  for (; a < 20;) a++;
  for (i = 0;; i++) { if (i > 2) break; else continue; }
  for (int j = 0, k = 1; j < k; j++) a += j;
  for (int j = 0; ; ) { a += j; break; }
  goto end;
  a = 100;
 end:
  a = helper(a);
 last: ;
  return a;
}
static int helper(int n) {
  if (n <= 1) return 1;
  return n * helper(n - 1);
}
void nothing(void) { return; }
int after;
