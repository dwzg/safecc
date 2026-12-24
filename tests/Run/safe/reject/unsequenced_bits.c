/* i is read to find the structure and modified by the right operand, with no
   sequence point between them (C17 6.5p2), where a bit-field is stored. */
struct t { unsigned f : 11; };
static struct t v[3];
int main(void) {
  int i = 0;
  v[i].f = i++;
  return v[0].f + v[1].f;
}
