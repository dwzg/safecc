/* C17 6.5.2.2p6: without a prototype a pointer to a qualified character type is
   right for a parameter that points to an unqualified one, or to void, which an
   assignment would not allow (6.5.16.1p1) */
int length(s) char *s; { int n = 0; while (s[n]) n++; return n; }
int first(p) void *p; { return *(unsigned char *)p; }
int main(void) {
  const char *text = "seven";
  const signed char b[2] = { 7, 0 };
  return length(text) * 10 + first(b) + length(b);   /* 50 + 7 + 1 */
}
