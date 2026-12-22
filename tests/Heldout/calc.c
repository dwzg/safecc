/* Recursive-descent calculator: integers, variables a-z, + - * / %, unary
 * minus, right-associative ^, comparison, parentheses and assignment.
 * Errors carry a code and a column. */
#include <limits.h>

enum err { OK, E_SYNTAX, E_PAREN, E_DIVZERO, E_OVERFLOW, E_UNDEF };

static const char *base, *cur;
static enum err error;
static int errcol;
static long long vars[26];
static unsigned defined;        /* bit per variable */

static long long expr(void);

static long long fail(enum err e)
{
    if (error == OK) {
        error = e;
        errcol = (int)(cur - base);
    }
    return 0;
}

static int peek(void)
{
    while (*cur == ' ')
        cur++;
    return *cur;
}

static long long clamp(long long v)
{
    return v > INT_MAX || v < INT_MIN ? fail(E_OVERFLOW) : v;
}

static long long primary(void)
{
    int c = peek();
    long long v = 0;

    if (c >= '0' && c <= '9') {
        while (*cur >= '0' && *cur <= '9' && !error)
            v = clamp(v * 10 + (*cur++ - '0'));
        return v;
    }
    if (c >= 'a' && c <= 'z') {
        if (!(defined >> (c - 'a') & 1))
            return fail(E_UNDEF);
        cur++;
        return vars[c - 'a'];
    }
    if (c == '(') {
        cur++;
        v = expr();
        if (peek() != ')')
            return fail(E_PAREN);
        cur++;
        return v;
    }
    return fail(E_SYNTAX);
}

static long long unary(void);

static long long power(void)
{
    long long b = primary(), e, r = 1;

    if (peek() != '^')
        return b;
    cur++;
    e = unary();
    if (e < 0)
        return fail(E_SYNTAX);
    if (b == 0 || b == 1)
        return e ? b : 1;
    while (e-- > 0 && !error)
        r = clamp(r * b);
    return r;
}

static long long unary(void)
{
    if (peek() == '-') {
        cur++;
        return clamp(-unary());
    }
    return power();
}

static long long term(void)
{
    long long v = unary(), r;
    int op;

    while (!error && ((op = peek()) == '*' || op == '/' || op == '%')) {
        cur++;
        r = unary();
        if (op == '*')
            v = clamp(v * r);
        else if (r == 0)
            return fail(E_DIVZERO);
        else
            v = op == '/' ? clamp(v / r) : v % r;
    }
    return v;
}

static long long sum(void)
{
    long long v = term();
    int op;

    while (!error && ((op = peek()) == '+' || op == '-')) {
        cur++;
        v = clamp(op == '+' ? v + term() : v - term());
    }
    return v;
}

static long long expr(void)
{
    long long v = sum();

    for (;;) {
        switch (error ? 0 : peek()) {
        case '<': cur++; v = v < sum();  break;
        case '>': cur++; v = v > sum();  break;
        default:  return v;
        }
    }
}

static enum err run(const char *line, int *out)
{
    const char *save;
    int c;
    long long v;

    base = cur = line;
    error = OK;
    c = peek();
    save = cur;
    if (c >= 'a' && c <= 'z' && (cur++, peek() == '=')) {
        cur++;
        v = expr();
    } else {
        cur = save;
        c = 0;
        v = expr();
    }
    if (!error && peek() != '\0')
        fail(E_SYNTAX);
    if (!error && c) {
        vars[c - 'a'] = v;
        defined |= 1u << (c - 'a');
    }
    *out = (int)v;
    return error;
}

static const struct {
    const char *line;
    int value;
    enum err err;
    int col;
} tests[] = {
    { "(1 + 2) * 3",            9,      OK, 0 },
    { "2 ^ 3 ^ 2",              512,    OK, 0 },
    { "-2 ^ 2",                 -4,     OK, 0 },
    { "x = 17",                 17,     OK, 0 },
    { "y = x * x - 1",          288,    OK, 0 },
    { "y / 7 % 10",             1,      OK, 0 },
    { "-y / 7",                 -41,    OK, 0 },
    { "2 ^ 3 + (3 < 4)",        9,      OK, 0 },
    { "1 +",                    0,      E_SYNTAX, 3 },
    { "(1 + 2",                 0,      E_PAREN, 6 },
    { "5 / (x - 17)",           0,      E_DIVZERO, 12 },
    { "99999 * 99999",          0,      E_OVERFLOW, 13 },
    { "q + 1",                  0,      E_UNDEF, 0 },
    { "3 4",                    0,      E_SYNTAX, 2 },
    { "-2147483647 - 1",        INT_MIN, OK, 0 },
};

int main(void)
{
    unsigned digest = 0;
    int i, v;

    for (i = 0; i < (int)(sizeof tests / sizeof tests[0]); i++) {
        v = 0;
        if (run(tests[i].line, &v) != tests[i].err)
            return 100 + i;
        if (tests[i].err ? errcol != tests[i].col : v != tests[i].value)
            return 60 + i;
        digest = digest * 33 + (unsigned)v + (unsigned)error;
    }
    return (int)(digest % 59);
}
