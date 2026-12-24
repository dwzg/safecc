/* Assignments to bit-fields of elements of arrays, of parts of structures and
   through pointer parameters (C17 6.5.16p3, 6.5.16.2p3): the structure is
   determined once, also where the bit-field is the index that finds it. */
struct t { unsigned next : 12, w : 4; int s : 5; unsigned wide : 25; };
struct dev { int id; struct t ctrl; struct t tab[4]; unsigned char at; };
static struct t v[8];
static struct dev d;
static unsigned char idx[4] = {2, 0, 3, 1};

static int self(void)
{
	/* the first byte stored changes the index */
	v[v[0].next].next = 6;
	if (v[0].next != 6 || v[6].next != 0) return 1;
	v[1].next = 1;
	v[v[1].next].next = 257;
	if (v[1].next != 257 || v[0].next != 6) return 2;
	v[2].next = 2;
	v[v[2].next].next += 1023;
	if (v[2].next != 1025) return 3;
	v[3].next = 3;
	if (v[v[3].next].next-- != 3 || v[3].next != 2) return 4;
	v[4].next = 4;
	if (++v[v[4].next].next != 5) return 5;
	/* an index from an element, and one from a member */
	v[idx[2]].next = 4095;
	v[idx[idx[1]]].w = 9;
	if (v[3].next != 4095 || v[2].w != 9 || v[2].next != 1025) return 6;
	d.at = 3;
	d.tab[d.at].wide = 0x1234567;
	d.tab[d.at - 1].s -= 7;
	if (d.tab[3].wide != 0x1234567 || d.tab[2].s != -7 || d.at != 3) return 7;
	/* an operand of the index that is not always evaluated */
	v[6].next = 6;
	v[v[6].next == 6 ? v[6].next : idx[0]].next = 1024;
	if (v[6].next != 1024 || v[2].next != 1025) return 8;
	v[v[7].next || idx[0]].next = 511;
	v[(v[1].next == 511 && idx[0]) + v[7].next].next += 512;
	if (v[1].next != 1023) return 9;
	return 0;
}

static void setup(struct t *p, unsigned n)
{
	p->next = n;
	p->next += 256;
	p->w = p->next >> 8;
	p->s = -9;
	p->s++;
	p->wide |= 0x1000001;
}

static unsigned part(struct dev *p, int i)
{
	p->ctrl.next = 300;
	p->tab[i].next = p->ctrl.next + 1;
	p->tab[p->at].wide--;
	p->tab[i + 1].w = 5;
	p->tab[i].w = p->tab[i + 1].w;
	return p->tab[i].next + p->tab[p->at].wide;
}

static int loop(void)
{
	unsigned sum = 0;
	for (int i = 0; i < 8; i++) v[i].next = i * 300;
	for (int i = 0; i < 8; i++) v[i].next ^= v[7 - i].w = i;
	for (int i = 0; i < 8; i++) sum = sum * 3 + v[i].next + v[i].w;
	return sum % 200;
}

int main(void)
{
	int r = self();
	if (r) return r;
	setup(&v[5], 5);
	setup(&d.ctrl, 4000);
	if (v[5].next != 261 || v[5].w != 1 || v[5].s != -8 || v[5].wide != 0x1000001) return 11;
	if (d.ctrl.next != 160 || d.ctrl.w != 0) return 12;
	if (part(&d, 0) != 301 + 0x1234566) return 13;
	if (d.tab[1].w != 5 || d.tab[0].w != 5 || d.ctrl.next != 300) return 14;
	return loop();
}
