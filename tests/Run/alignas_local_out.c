/* Alignment specifiers of automatic objects (C17 6.7.5) that the proved fragment leaves
   out: of an array whose size its initializer gives (6.7.9p22), with the definition of a
   structure type, in the declaration of a for statement (6.8.5.3p1). */
#include <stdalign.h>
#include <stdint.h>
static int off(const void *p, unsigned a) { return (int)((uintptr_t)p % a); }
int main(void) {
  char pad = 1;
  alignas(16) char text[] = "abcde";
  alignas(8) struct { char a, b; } s = { 2, 3 };
  int bad = off(text, 16) + off(&s, 8), n = 0;
  for (alignas(16) char i = 0; i < 3; i++) { bad += off(&i, 16); n += i; }
  return bad == 0 ? pad + s.a + s.b + n + (int)sizeof text + (text[4] == 'e') + 26 : 1;   /* 1 + 5 + 3 + 6 + 1 + 26 */
}
