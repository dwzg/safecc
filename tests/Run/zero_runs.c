/* Objects of static storage duration that are zero (C17 6.7.9p10), large ones
   between others that are not: the executable has no bytes for long runs of
   zeros (safecc.Compiler.ZeroSegs), and the program must not see it. */
int first = 7;
char low[300000];
short pair[2] = { 11, 12 };
char tail[270000] = { 1, 2, 3 };
int last = 9;

int main(void) {
  if (low[0] || low[150000] || low[299999] || tail[3] || tail[269999]) return 1;
  low[150000] = 5;
  tail[269999] = 6;
  if (low[149999] || low[150001] || tail[269998] || tail[2] != 3) return 2;
  return first + pair[0] + pair[1] + last + low[150000] + tail[269999];   /* 7 + 11 + 12 + 9 + 5 + 6 */
}
