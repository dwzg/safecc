/*
 *	PARTS.C		Parts inventory
 *
 *	History:
 *	   11-Mar-87  rk   first version, V7 cc on the PDP
 *	   02-Sep-91  rk   MS-DOS port (Turbo C), PROTO macro
 *	   19-Jan-98  jh   Linux, dropped far pointers
 *	   07-May-19  mw   real prototypes, builds as C11/C17, no more stdio
 */

#ifndef TRUE
#define TRUE	1
#define FALSE	0
#endif
#ifndef NULL
#define NULL	((void *) 0)
#endif

#if defined(__STDC__) || defined(__TURBOC__)
#define PROTO(args)	args
#define CONST		const
#else
#define PROTO(args)	()
#define CONST
#endif

#define LOCAL	static
#define VOID	void

typedef int		BOOL;
typedef unsigned char	BYTE;
typedef unsigned int	UWORD;
typedef long		MONEY;		/* cents */

#define PNOLEN		8		/* part number, blank padded */
#define DESCLEN		20
#define HASHSIZE	31
#define MAXPART		40
#define LINESPP		10		/* lines per page of the report */

struct part {
	char		p_no[PNOLEN];
	char		p_desc[DESCLEN + 1];
	int		p_onhand;
	int		p_reorder;
	MONEY		p_cost;
	struct part	*p_hash;	/* next in hash chain */
	struct part	*p_next;	/* next in part number order */
};

LOCAL struct part parts[MAXPART];
LOCAL int nparts = 0;
LOCAL struct part *hashtab[HASHSIZE];
LOCAL struct part *plist = NULL;
LOCAL UWORD repsum = 0;			/* checksum of the printed report */
LOCAL int lineno = 0, pageno = 0;

LOCAL UWORD hash PROTO((CONST char *no));
LOCAL VOID padcpy PROTO((char *to, CONST char *from, int len));
LOCAL int padcmp PROTO((CONST char *a, CONST char *b, int len));
LOCAL struct part *lookup PROTO((CONST char *no));
LOCAL struct part *enter PROTO((CONST char *no, CONST char *desc, MONEY cost, int reorder));
LOCAL BOOL trans PROTO((int code, CONST char *no, int qty));
LOCAL VOID prch PROTO((int c));
LOCAL VOID prstr PROTO((CONST char *s, int width));
LOCAL VOID prmoney PROTO((MONEY m, int width));
LOCAL VOID report PROTO((BOOL low_only));

LOCAL UWORD hash(CONST char *no)
{
	register UWORD h = 0;
	register int i;

	for (i = 0; i < PNOLEN; i++)
		h = (h << 3) + (h >> 13) + (BYTE) no[i];
	return h % HASHSIZE;
}

LOCAL VOID padcpy(char *to, CONST char *from, int len)
{
	while (len > 0 && *from) {
		*to++ = *from++;
		len--;
	}
	while (len-- > 0)
		*to++ = ' ';
}

LOCAL int padcmp(CONST char *a, CONST char *b, int len)
{
	register int d;

	while (len-- > 0)
		if ((d = (BYTE) *a++ - (BYTE) *b++) != 0)
			return d;
	return 0;
}

LOCAL struct part *lookup(CONST char *no)
{
	char key[PNOLEN];
	register struct part *p;

	padcpy(key, no, PNOLEN);
	for (p = hashtab[hash(key)]; p != NULL; p = p->p_hash)
		if (padcmp(p->p_no, key, PNOLEN) == 0)
			break;
	return p;
}

LOCAL struct part *enter(CONST char *no, CONST char *desc, MONEY cost, int reorder)
{
	register struct part *p, **pp;
	UWORD h;

	if (nparts >= MAXPART || lookup(no) != NULL)
		return NULL;
	p = &parts[nparts++];
	padcpy(p->p_no, no, PNOLEN);
	padcpy(p->p_desc, desc, DESCLEN);
	p->p_desc[DESCLEN] = '\0';
	p->p_onhand = 0;
	p->p_reorder = reorder;
	p->p_cost = cost;

	h = hash(p->p_no);
	p->p_hash = hashtab[h];
	hashtab[h] = p;

	for (pp = &plist; *pp != NULL; pp = &(*pp)->p_next)
		if (padcmp((*pp)->p_no, p->p_no, PNOLEN) > 0)
			break;
	p->p_next = *pp;
	*pp = p;
	return p;
}

/* R = receipt, I = issue, C = count (absolute) */
LOCAL BOOL trans(int code, CONST char *no, int qty)
{
	register struct part *p;

	if ((p = lookup(no)) == NULL)
		return FALSE;
	switch (code) {
	case 'R':
		p->p_onhand += qty;
		return TRUE;
	case 'I':
		if (qty > p->p_onhand)
			return FALSE;
		p->p_onhand -= qty;
		return TRUE;
	case 'C':
		p->p_onhand = qty;
		return TRUE;
	}
	return FALSE;
}

/* ------------------------- "printer" ------------------------------ */

LOCAL VOID prch(int c)
{
	repsum = ((repsum << 1) | ((repsum >> 15) & 1)) & 0xffff;
	repsum = (repsum + (UWORD) c) & 0xffff;
	if (c == '\n')
		lineno++;
}

LOCAL VOID prstr(CONST char *s, int width)
{
	while (*s && width > 0) {
		prch(*s++);
		width--;
	}
	while (width-- > 0)
		prch(' ');
}

LOCAL VOID prmoney(MONEY m, int width)
{
	char buf[16];
	register int i = sizeof(buf);

	buf[--i] = '\0';
	buf[--i] = (char) (m % 10 + '0'); m /= 10;
	buf[--i] = (char) (m % 10 + '0'); m /= 10;
	buf[--i] = '.';
	do {
		buf[--i] = (char) (m % 10 + '0');
	} while ((m /= 10) > 0);
	for (width -= (int) sizeof(buf) - 1 - i; width > 0; width--)
		prch('*');			/* check protection */
	while (buf[i])
		prch(buf[i++]);
}

LOCAL VOID report(BOOL low_only)
{
	struct part *p;
	MONEY total = 0L;

	lineno = LINESPP;
	for (p = plist; p; p = p->p_next) {
		if (low_only && p->p_onhand >= p->p_reorder)
			continue;
		if (lineno >= LINESPP) {
			prch('\f');
			prstr("PART NO  DESCRIPTION", 30);
			prch('\n');
			pageno++;
			lineno = 1;
		}
		prstr(p->p_desc, DESCLEN + 2);
		prmoney(p->p_cost * p->p_onhand, 12);
		prch(p->p_onhand < p->p_reorder ? '<' : ' ');
		prch('\n');
		total += p->p_cost * p->p_onhand;
	}
	prmoney(total, 14);
	prch('\n');
}

int main(void)
{
	static CONST char *names[] = {
		"HEX BOLT", "WASHER", "GASKET", "PISTON RING", "V-BELT",
		"BEARING 6203", "OIL SEAL", "COTTER PIN", NULL
	};
	char no[PNOLEN + 1];
	int i, rejected = 0;

	for (i = 0; names[i] != NULL; i++) {
		no[0] = (char) ('H' - i);
		no[1] = '-';
		no[2] = (char) ('0' + i * 3 % 10);
		no[3] = '\0';
		if (enter(no, names[i], 125L + 75L * i, 10) == NULL)
			return 1;
		if (!trans('R', no, 5 * i + 3))
			return 2;
	}
	if (enter("H-0", "DUPLICATE", 1L, 1) != NULL)
		return 3;

	rejected += !trans('I', "G-3", 100);
	rejected += !trans('I', "Z-9", 1);
	rejected += !trans('I', "D-2", 4);
	rejected += !trans('C', "A-1", 250);

	report(FALSE);
	report(TRUE);

	return (int) ((repsum ^ (repsum >> 8)) & 0xff) ^ (pageno * 16 + rejected);
}
