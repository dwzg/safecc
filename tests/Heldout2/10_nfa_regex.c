/*
 * regex: compile to a small instruction set, run all threads in lock step.
 * Syntax: literals . ^ $ [a-z] [^...] ( ) | * + ? \d \w \s and escapes.
 * Submatches are tracked per thread (leftmost, greedy priorities).
 */
#include <stddef.h>
#include <stdint.h>

#define MAXPROG	256
#define MAXSET	16
#define MAXCAP	10

enum op { CHAR, ANY, SET, MATCH, JMP, SPLIT, SAVE, BOL, EOL };

struct inst {
	unsigned char op;
	unsigned char arg;		/* char, set index or save slot */
	short x, y;			/* branch targets */
};

struct regex {
	struct inst prog[MAXPROG];
	int n;
	uint32_t set[MAXSET][8];
	int nset;
	int ncap;
	const char *error;
	/* parser state */
	const char *p;
};

/* A fragment is a contiguous piece of code; the parser moves code to insert
 * the splits in front, which keeps the program small and position dependent
 * operands relative until the end. */

static int emit(struct regex *re, enum op op, int arg, int x, int y)
{
	struct inst *i;

	if (re->n == MAXPROG) {
		re->error = "pattern too large";
		return MAXPROG - 1;
	}
	i = &re->prog[re->n];
	i->op = (unsigned char)op;
	i->arg = (unsigned char)arg;
	i->x = (short)x;
	i->y = (short)y;
	return re->n++;
}

static void insert(struct regex *re, int at, enum op op, int x, int y)
{
	int i;

	emit(re, JMP, 0, 0, 0);
	if (re->error)
		return;
	for (i = re->n - 1; i > at; i--)
		re->prog[i] = re->prog[i - 1];
	re->prog[at].op = (unsigned char)op;
	re->prog[at].arg = 0;
	re->prog[at].x = (short)x;
	re->prog[at].y = (short)y;
}

static void setadd(uint32_t *set, unsigned lo, unsigned hi)
{
	for (; lo <= hi; lo++)
		set[lo >> 5] |= (uint32_t)1 << (lo & 31);
}

static int classadd(uint32_t *set, char c)
{
	switch (c) {
	case 'd':
		setadd(set, '0', '9');
		return 1;
	case 'w':
		setadd(set, 'a', 'z');
		setadd(set, 'A', 'Z');
		setadd(set, '0', '9');
		setadd(set, '_', '_');
		return 1;
	case 's':
		setadd(set, '\t', '\r');
		setadd(set, ' ', ' ');
		return 1;
	}
	return 0;
}

static uint32_t *newset(struct regex *re)
{
	uint32_t *s;
	int i;

	if (re->nset == MAXSET) {
		re->error = "too many classes";
		return re->set[0];
	}
	s = re->set[re->nset++];
	for (i = 0; i < 8; i++)
		s[i] = 0;
	return s;
}

static void alternation(struct regex *re);

static void bracket(struct regex *re)
{
	uint32_t *set = newset(re);
	int i, neg = 0;

	if (*re->p == '^') {
		neg = 1;
		re->p++;
	}
	do {
		unsigned lo, hi;

		if (*re->p == '\0') {
			re->error = "missing ]";
			return;
		}
		if (*re->p == '\\' && classadd(set, re->p[1])) {
			re->p += 2;
			continue;
		}
		if (*re->p == '\\')
			re->p++;
		lo = hi = (unsigned char)*re->p++;
		if (re->p[0] == '-' && re->p[1] != ']' && re->p[1] != '\0') {
			hi = (unsigned char)re->p[1];
			re->p += 2;
		}
		if (lo > hi) {
			re->error = "bad range";
			return;
		}
		setadd(set, lo, hi);
	} while (*re->p != ']');
	re->p++;
	if (neg)
		for (i = 0; i < 8; i++)
			set[i] = ~set[i];
	emit(re, SET, re->nset - 1, 0, 0);
}

static void atom(struct regex *re)
{
	char c = *re->p++;
	int cap;

	switch (c) {
	case '.': emit(re, ANY, 0, 0, 0); break;
	case '^': emit(re, BOL, 0, 0, 0); break;
	case '$': emit(re, EOL, 0, 0, 0); break;
	case '[': bracket(re); break;
	case '(':
		cap = re->ncap++;
		if (cap >= MAXCAP) {
			re->error = "too many groups";
			break;
		}
		emit(re, SAVE, 2 * cap, 0, 0);
		alternation(re);
		if (*re->p != ')') {
			re->error = "missing )";
			break;
		}
		re->p++;
		emit(re, SAVE, 2 * cap + 1, 0, 0);
		break;
	case '*': case '+': case '?':
		re->error = "nothing to repeat";
		break;
	case '\\':
		c = *re->p;
		if (c == '\0') {
			re->error = "trailing backslash";
			break;
		}
		re->p++;
		if (c == 'd' || c == 'w' || c == 's') {
			classadd(newset(re), c);
			emit(re, SET, re->nset - 1, 0, 0);
			break;
		}
		/* fallthrough */
	default:
		emit(re, CHAR, (unsigned char)c, 0, 0);
		break;
	}
}

static void concatenation(struct regex *re)
{
	while (!re->error && *re->p && *re->p != '|' && *re->p != ')') {
		int start = re->n, len;

		atom(re);
		len = re->n - start;
		if (re->error)
			return;
		switch (*re->p) {
		case '*':
			insert(re, start, SPLIT, 1, len + 2);
			emit(re, JMP, 0, -(len + 1), 0);
			re->p++;
			break;
		case '+':
			emit(re, SPLIT, 0, -len, 1);
			re->p++;
			break;
		case '?':
			insert(re, start, SPLIT, 1, len + 1);
			re->p++;
			break;
		}
	}
}

static void alternation(struct regex *re)
{
	int start = re->n, jump;

	concatenation(re);
	if (re->error || *re->p != '|')
		return;
	re->p++;
	insert(re, start, SPLIT, 1, re->n - start + 2);
	jump = emit(re, JMP, 0, 0, 0);
	alternation(re);
	re->prog[jump].x = (short)(re->n - jump);
}

static int regcompile(struct regex *re, const char *pattern)
{
	re->n = re->nset = 0;
	re->ncap = 1;
	re->error = NULL;
	re->p = pattern;
	emit(re, SAVE, 0, 0, 0);
	alternation(re);
	if (!re->error && *re->p == ')')
		re->error = "unmatched )";
	emit(re, SAVE, 1, 0, 0);
	emit(re, MATCH, 0, 0, 0);
	return re->error ? -1 : 0;
}

struct thread { int pc; short cap[2 * MAXCAP]; };
struct list { int n; struct thread t[MAXPROG]; };

static unsigned mark[MAXPROG], gen;

static void addthread(const struct regex *re, struct list *l, int pc,
		      short *cap, const char *text, int pos)
{
	const struct inst *i = &re->prog[pc];
	short old;
	int k;

	if (mark[pc] == gen)
		return;
	mark[pc] = gen;
	switch (i->op) {
	case JMP:
		addthread(re, l, pc + i->x, cap, text, pos);
		break;
	case SPLIT:
		addthread(re, l, pc + i->x, cap, text, pos);
		addthread(re, l, pc + i->y, cap, text, pos);
		break;
	case SAVE:
		old = cap[i->arg];
		cap[i->arg] = (short)pos;
		addthread(re, l, pc + 1, cap, text, pos);
		cap[i->arg] = old;
		break;
	case BOL:
		if (pos == 0)
			addthread(re, l, pc + 1, cap, text, pos);
		break;
	case EOL:
		if (text[pos] == '\0')
			addthread(re, l, pc + 1, cap, text, pos);
		break;
	default:
		l->t[l->n].pc = pc;
		for (k = 0; k < 2 * MAXCAP; k++)
			l->t[l->n].cap[k] = cap[k];
		l->n++;
		break;
	}
}

static int regexec(const struct regex *re, const char *text, short *match)
{
	static struct list a, b;
	struct list *cur = &a, *next = &b, *tmp;
	short cap[2 * MAXCAP];
	int pos, i, k, matched = 0;

	cur->n = 0;
	for (k = 0; k < 2 * MAXCAP; k++)
		cap[k] = -1;
	gen++;
	for (pos = 0;; pos++) {
		unsigned c = (unsigned char)text[pos];

		if (!matched)
			addthread(re, cur, 0, cap, text, pos);
		if (cur->n == 0)
			break;
		gen++;
		next->n = 0;
		for (i = 0; i < cur->n; i++) {
			struct thread *t = &cur->t[i];
			const struct inst *in = &re->prog[t->pc];
			int ok = 0;

			if (in->op == MATCH) {
				for (k = 0; k < 2 * MAXCAP; k++)
					match[k] = t->cap[k];
				matched = 1;
				break;		/* lower priorities lose */
			}
			switch (in->op) {
			case CHAR: ok = c == in->arg; break;
			case ANY:  ok = c != '\n'; break;
			case SET:  ok = re->set[in->arg][c >> 5] >> (c & 31) & 1; break;
			}
			if (ok && c != '\0')
				addthread(re, next, t->pc + 1, t->cap, text, pos + 1);
		}
		tmp = cur;
		cur = next;
		next = tmp;
		if (c == '\0')
			break;
	}
	return matched;
}

static const struct test {
	const char *re, *text;
	int from, to;			/* -1: no match, -2: does not compile */
} tests[] = {
	{ "abc", "xxabcxx", 2, 5 },
	{ "a*b", "caaab", 1, 5 },
	{ "^a.c$", "abc", 0, 3 },
	{ "^a.c$", "abcd", -1, 0 },
	{ "(a|ab)(c|bcd)(d*)", "abcd", 0, 4 },
	{ "[0-9]+\\.[0-9]*", "pi=3.14159;", 3, 10 },
	{ "\\w+@\\w+(\\.\\w+)+", "mail bob_7@mx.example.org now", 5, 25 },
	{ "[^,]*,", "one,two", 0, 4 },
	{ "colou?r", "the colors", 4, 9 },
	{ "(x+x+)+y", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx", -1, 0 },
	{ "", "abc", 0, 0 },
	{ "a|b|", "zz", 0, 0 },
	{ "[]a]+", "b]a]", 1, 4 },
	{ "(foo|bar)*$", "foobarfoo", 0, 9 },
	{ "\\d\\d:\\d\\d(:\\d\\d)?", "at 23:59:07", 3, 11 },
	{ "(a", "a", -2, 0 },
	{ "*a", "a", -2, 0 },
	{ "a)", "a", -2, 0 },
	{ "[z-a]", "a", -2, 0 },
};

int main(void)
{
	static struct regex re;
	short m[2 * MAXCAP];
	uint32_t h = 1;
	int i, k, n = (int)(sizeof tests / sizeof tests[0]);

	for (i = 0; i < n; i++) {
		const struct test *t = &tests[i];

		if (regcompile(&re, t->re) != 0) {
			if (t->from != -2)
				return 230;
			h = h * 257 + (unsigned char)re.error[0];
			continue;
		}
		if (!regexec(&re, t->text, m)) {
			if (t->from != -1)
				return 200 + i;
			h = h * 257 + (uint32_t)re.n;
			continue;
		}
		if (m[0] != t->from || m[1] != t->to)
			return 200 + i;
		for (k = 0; k < 2 * re.ncap; k++)
			h = h * 257 + (uint32_t)(m[k] + 1);
	}
	return (int)(h % 199) + 1;
}
