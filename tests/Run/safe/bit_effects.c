/* Bit-fields and floating objects that are found with a side effect, assigned
   through pointers and subscripts: the object is determined once (C17 6.5.16p3,
   6.5.16.2p3, 6.5.2.4p2), and the side effect is done once. */
struct head { unsigned kind : 3, len : 13; int prio : 6; unsigned long long seq : 40; int next; };
struct ring { struct head slot[4]; unsigned at : 2, lost : 5; double load[3]; };

static struct ring rx;
static struct head table[4];
static int calls;

static unsigned count(unsigned x) { calls++; table[0].kind++; return x; }

/* the fields of a header, as a driver sets them */
static unsigned put(struct ring *r, unsigned len, int prio)
{
	r->slot[r->at].kind = 5;
	r->slot[r->at].len = len;
	r->slot[r->at].prio = prio;
	r->slot[r->at].seq += 1ull << 39;
	r->slot[r->at].seq++;
	r->slot[r->at].next = r->at + 1;
	/* the index is a bit-field of the same structure */
	unsigned n = r->slot[r->at].len ^= 1u;
	r->at++;
	return n;
}

static int fields(struct head *h)
{
	h->len += 1.5;
	h->prio *= 0.5;
	h->seq -= 2.75;
	int low = h->seq & 0xff;
	return low + h->len-- + (h->prio = -h->prio);
}

int main(void)
{
	int i = 0;
	table[i++].len = 300;
	table[i++].len = 301;
	table[i--].len |= 0x1f00;
	if (i != 1 || table[0].len != 300 || table[1].len != 301 || table[2].len != 0x1f00) return 1;
	table[++i].prio--;
	table[i].prio -= 7;
	if (i != 2 || table[2].prio-- != -8 || table[2].prio != -9 || table[1].prio) return 2;
	/* the value of an assignment is the index of another */
	unsigned at = table[3].kind = 2;
	table[(at += 1) - 1].len = 77;
	if (table[3].kind != 2 || table[2].len != 77 || table[2].prio != -9) return 3;
	/* an element is found by a member that changes */
	table[0].next = 1;
	table[table[0].next++].kind = 3;
	table[table[0].next--].len -= 7;
	if (table[0].next != 1 || table[1].kind != 3 || table[2].len != 70) return 11;
	/* the right operand calls a function that assigns bit-fields itself */
	table[1].len = count(9) + 1;
	table[i++].kind = count(4);
	if (calls != 2 || table[0].kind != 2 || table[1].len != 10 || table[2].kind != 4 || i != 3) return 4;
	if (put(&rx, 100, -3) != 101 || put(&rx, 7, 31) != 6 || put(&rx, 0x1fff, -32) != 0x1ffe) return 5;
	if (rx.at != 3 || rx.lost || rx.slot[1].prio != 31 || rx.slot[2].kind != 5 || rx.slot[3].kind) return 6;
	if (rx.slot[0].seq != (1ull << 39) + 1 || rx.slot[2].next != 3) return 7;
	put(&rx, 1, 1);
	if (rx.at != 0 || rx.slot[3].len != 0) return 8;
	if (fields(&rx.slot[1]) != 7 - 15 + 0xfe || rx.slot[1].len != 6) return 9;
	/* floating objects */
	i = 0;
	rx.load[i++] += 1.5;
	rx.load[i++] -= rx.load[0];
	rx.load[i--] = 8;
	rx.load[i + 1] /= 3 + rx.load[i];
	if (i != 1 || rx.load[0] != 1.5 || rx.load[1] != -1.5 || rx.load[2] != 8 / 1.5) return 10;
	double d = rx.load[i--]++;
	d += rx.load[i]--;
	return 40 + i + (int)(d * 4) + (int)(rx.load[0] * 8) + (int)(rx.load[1] * 4);
}
