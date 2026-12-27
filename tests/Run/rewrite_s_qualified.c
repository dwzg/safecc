/* A block defines a structure or union type in the declaration of a qualified
   object (C17 6.7.3p5: the qualifier is of the object, not of the type), and a
   register pointer is an operand in the operand of & without being the object
   whose address is taken (6.5.3.2p1, p3). */
typedef unsigned char u8;
struct part { int qty; struct part *next; int bin[3]; };

static int little(void) {
  const union { unsigned short u; u8 b[2]; } probe = { 1 };
  return probe.b[0];
}

static int unlink_part(struct part **head, int qty) {
  register struct part **pp;
  int n = 0;
  for (pp = head; *pp; pp = &(*pp)->next, n++)
    if ((*pp)->qty == qty) { *pp = (*pp)->next; return n; }
  return -1;
}

static int third(register int *a, register struct part *p) {
  register int i = 1;
  int *q = &a[i + 1], *r = &(p->bin[i]), *s = &*a;
  return *q * 100 + *r * 10 + *s;
}

int main(void) {
  struct part c = { 3, 0, { 7, 8, 9 } }, b = { 2, &c, { 4, 5, 6 } }, a = { 1, &b, { 1, 2, 3 } }, *head = &a;
  const struct pair { int x, y; } p = { 3, 4 };
  struct pair m = p;                    /* the type itself has no qualifier */
  m.x += 10;
  struct { char c; long l; } const tail = { 'a', 5 };
  typedef const struct { int k[2]; } keys;
  keys ks = { { 20, 30 } };
  int r = little();
  {
    const struct pair { char x[5]; } p = { "abcd" };   /* another type (6.7.2.3p6) */
    const enum { LOW = 2, HIGH } e = HIGH;
    r += (int)sizeof p + (p.x[3] == 'd') + e;
  }
  r += m.x + m.y + (int)tail.l + ks.k[1];               /* 10 + 13 + 4 + 5 + 30 */
  if (unlink_part(&head, 2) != 1 || head->next != &c || unlink_part(&head, 9) != -1) return 1;
  if (third(c.bin, &a) != 927) return 2;
  return r;
}
