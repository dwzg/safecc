/* Bit-fields of structures that are members, elements and what a pointer in
   one of them points to (C17 6.5.2.3p3, p4): read, assigned, updated, with
   their neighbours kept (3.14p2). The structure is determined once
   (6.5.16.2p3), after the right operand or before it (6.5.16p3). */
struct ctrl { unsigned mode : 2, osrs : 3, wide : 11; signed s : 6; };
struct dev { char id; struct ctrl ctrl; struct { unsigned char lo : 4, hi : 4; } nib[3]; struct dev *peer; };
union reg { struct { unsigned en : 1, prio : 4, cnt : 27; } b; unsigned w; };

static unsigned h = 17;
static void mix(unsigned x) { h = h * 31u + x; }

static struct dev devs[3];
static union reg regs[2];
static struct ctrl *tab[2];
static int idx;

static void show(const struct dev *d)
{
	mix(d->ctrl.mode), mix(d->ctrl.osrs), mix(d->ctrl.wide), mix((unsigned)d->ctrl.s);
	for (int i = 0; i < 3; i++) mix(d->nib[i].lo * 16u + d->nib[i].hi);
}

static void init(struct dev *dev, int k)
{
	dev->ctrl.mode = k;
	dev->ctrl.osrs = (unsigned)k + 6u;      /* modulo 8 */
	dev->ctrl.wide = 0x7ff - k;
	dev->ctrl.s = -k - 1;
	for (int i = 0; i < 3; i++) dev->nib[i].lo = i, dev->nib[i].hi = 15 - i * k;
	(*dev).id = 'a';
}

/* the value of the assignment is that of the bit-field (6.5.16p3) */
static int values(struct dev *d, int i)
{
	int r = d->ctrl.mode = 7;
	r = r * 10 + (d->nib[i + 1].hi = 0x25);
	r = r * 10 + (d->ctrl.s = 63);
	r = r * 10 + (int)(d->ctrl.osrs += 9);
	r = r * 10 + (int)d->nib[i].lo++, r += (int)--d->nib[i].lo;
	r = r * 10 + d->ctrl.s--, r += d->ctrl.s;
	return r;
}

/* a call in the right operand that uses the same bit-fields, and one that
   changes other objects than those the left operand reads */
static unsigned bump(void) { devs[1].ctrl.wide -= 5; regs[1].b.cnt++; return 3; }

int main(void)
{
	int i = 1, j = 0;
	struct dev *p = devs;
	for (int k = 0; k < 3; k++) init(&devs[k], k), show(&devs[k]);
	p->peer = &devs[1], devs[1].peer = devs + 2;
	mix((unsigned)values(p, 1)), show(p);

	p[i].ctrl.osrs = 5, (p + i)->ctrl.osrs ^= 2, devs[i + 1].ctrl.mode++;
	p->peer->ctrl.wide = 100, p->peer->peer->nib[j].hi = 9;
	(*(p->peer)).nib[i * 2 - 1].lo |= 8, (&devs[i])->nib[(char)2].hi--;
	show(p + 1), show(&devs[2]);

	regs[j].w = 0, regs[j].b.prio = 9, regs[j].b.cnt = -1, regs[i].b.en = 1;
	regs[i].b.prio += bump(), devs[i].ctrl.wide += bump();
	mix(regs[0].w), mix(regs[1].w), mix(devs[1].ctrl.wide);

	tab[0] = &devs[0].ctrl, tab[1] = &p->peer->ctrl;
	tab[i]->s = tab[j]->s, tab[idx]->mode = 2, tab[idx + 1]->wide -= tab[idx]->mode;
	tab[1]->osrs = tab[0]->osrs = 4;
	show(devs), show(devs + 1);
	mix(devs[tab[0]->mode].nib[tab[0]->mode - 1].hi);

	return (int)(h % 251u);
}
