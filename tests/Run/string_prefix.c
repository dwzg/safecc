/* Adjacent string literals have the encoding prefix that one of them has, also
   those before it (C17 6.4.5p5), with the characters and escape sequences of
   each converted by itself (5.1.1.2p1(5), (6)). */
int main(void) {
  if (sizeof("é" L"b") != 12) return 1;
  if (sizeof(L"b" "é") != 12) return 2;
  if (sizeof("é" u"b") != 6) return 3;
  if (("é" L"b")[0] != 0xe9) return 4;
  if (sizeof("\xe9" L"b") != 12 || ("\xe9" L"b")[0] != 0xe9) return 5;
  if (sizeof("é" u8"b") != 4) return 6;
  if (sizeof("a" "é" U"b" "ü") != 20) return 7;
  if (sizeof("\x100" L"a") != 12 || ("\x100" L"a")[0] != 0x100) return 8;
  if (("\x1" L"2")[0] != 1 || ("\x1" L"2")[1] != '2') return 9;
  return 0;
}
