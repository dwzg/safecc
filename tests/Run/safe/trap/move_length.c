/* A string without its null character: the pointer reaches the end of the counted array
   (C17 6.5.6p8, 6.5.3.2p4). */
#include <safecc.h>
static int length(const char *__counted_by(n) s, int n) {
  const char *p = s;
  while (*p) p++;
  return (int)(p - s);
}
int main(void) { char b[3] = {'a', 'b', 'c'}; return length(b, 3); }
