/* Two side effects on one bit-field with no sequence point between them
   (C17 6.5p2). */
struct t { unsigned f : 11; } s;
int main(void) {
  s.f = s.f++ + 1;
  return s.f;
}
