/* Regular expressions by Thompson's construction; the set of active states is a bit mask. */
#include <stdint.h>
#include <stdbool.h>

enum kind { CHAR, ANY, SPLIT, ACCEPT };
struct state { enum kind kind; char c; int out, out1; };
struct frag { int start, end; };    /* end: a state whose out is still open */

static struct state nfa[64];
static int nstates;
static const char *re;

static struct frag alternation(void);

static int state(enum kind kind, char c, int out, int out1)
{
    nfa[nstates] = (struct state){ kind, c, out, out1 };
    return nstates++;
}

static struct frag atom(void)
{
    if (*re == '(') {
        re++;
        struct frag f = alternation();
        re++;                                   /* ')' */
        return f;
    }
    int end = state(SPLIT, 0, -1, -1);          /* an epsilon state */
    int s = *re == '.' ? state(ANY, 0, end, -1) : state(CHAR, *re, end, -1);
    re++;
    return (struct frag){ s, end };
}

static struct frag repetition(void)
{
    struct frag f = atom();
    for (; *re == '*' || *re == '+' || *re == '?'; re++) {
        int end = state(SPLIT, 0, -1, -1);
        int loop = state(SPLIT, 0, f.start, end);
        nfa[f.end].out = *re == '?' ? end : loop;
        f = (struct frag){ *re == '+' ? f.start : loop, end };
    }
    return f;
}

static struct frag sequence(void)
{
    struct frag f = repetition();
    while (*re && *re != '|' && *re != ')') {
        struct frag g = repetition();
        nfa[f.end].out = g.start;
        f.end = g.end;
    }
    return f;
}

static struct frag alternation(void)
{
    struct frag f = sequence();
    while (*re == '|') {
        re++;
        struct frag g = sequence();
        int end = state(SPLIT, 0, -1, -1);
        nfa[f.end].out = nfa[g.end].out = end;
        f = (struct frag){ state(SPLIT, 0, f.start, g.start), end };
    }
    return f;
}

static uint64_t closure(uint64_t set, int s)
{
    if (s < 0 || set >> s & 1) return set;
    set |= UINT64_C(1) << s;
    if (nfa[s].kind == SPLIT) set = closure(closure(set, nfa[s].out), nfa[s].out1);
    return set;
}

static bool matches(const char *pattern, const char *text)
{
    nstates = 0;
    re = pattern;
    struct frag f = alternation();
    int accept = nfa[f.end].out = state(ACCEPT, 0, -1, -1);
    uint64_t now = closure(0, f.start);
    for (; *text && now; text++) {
        uint64_t next = 0;
        for (int s = 0; s < nstates; s++)
            if (now >> s & 1 && (nfa[s].kind == ANY || (nfa[s].kind == CHAR && nfa[s].c == *text)))
                next = closure(next, nfa[s].out);
        now = next;
    }
    return now >> accept & 1;
}

int main(void)
{
    static const char *const words[] = { "", "a", "ab", "abb", "abab", "aabb", "abba", "babab", "bbbb" };
    static const char *const patterns[] = { "a*b*", "(ab)*", "a.*b", "(a|b)*abb", "a?b?a?", "(a|b)+(bb|ab)" };
    unsigned digest = 0, count = 0;
    for (int p = 0; p < 6; p++)
        for (int w = 0; w < 9; w++) {
            bool m = matches(patterns[p], words[w]);
            count += m;
            digest = (digest * 2 + m) % 65521;
        }
    /* exponential for backtracking matchers, linear here */
    if (!matches("(a*)*(a*)*(a|b)*c", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac")) return 1;
    return (int)(digest % 200 + count);
}
