/* Character constants of several characters (C17 6.4.4.4p10,
   implementation-defined: as gcc and clang have them) and _Thread_local
   (C17 6.7.1, 6.2.4p4; there is one thread). */
#if 'ab' != 0x6162 || '\0a' != 'a' || 'abcd' != 0x61626364 || '\377\377' != 65535
#error multi
#endif
_Thread_local int t1 = 3;
static _Thread_local int t2;
extern _Thread_local int t1;
int f(void) { static _Thread_local int n = 1; extern _Thread_local int t1; return n++ + t1; }
int main(void) {
  int r = 0;
  r += 'ab' == 0x6162;
  r += 'abcd' == 0x61626364;
  r += '\377\377\377\377' == -1;
  r += '\1\0' == 256;
  r += sizeof 'ab' == sizeof(int);
  r += 'a\0' == 97 * 256;
  switch (0x4142) { case 'AB': r += 10; }
  t2 = f() + f();   /* 4 + 5 */
  return r + t2;
}
