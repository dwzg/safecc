/* A flexible array member with an alignment specifier (C17 6.7.5p6,
   6.7.2.1p18): it is at a multiple of that alignment, which the structure
   has too. */
struct f { char n; _Alignas(8) unsigned char data[]; };
static _Alignas(8) unsigned char room[16];
int main(void) {
  struct f *f = (void *)room;
  f->n = 2; f->data[0] = 5; f->data[7] = 6;
  if (sizeof(struct f) != 8 || _Alignof(struct f) != 8) return 1;
  return (int)(f->data - room) + room[8] + room[15] + f->n;    /* 8 + 5 + 6 + 2 */
}
