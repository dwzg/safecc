/* Brainfuck interpreter.  The source is compiled to a compact form with run
 * lengths and a precomputed jump table before being run. */

enum { TAPE = 512, CODE = 512, OUT = 128 };

typedef struct { char op; int arg; } insn;

static insn code[CODE];
static unsigned char tape[TAPE];
static char out[OUT];
static int nout;
static long steps;

static int is_run(char c)
{
    return c == '+' || c == '-' || c == '<' || c == '>';
}

/* Returns the program length, or -1 for unbalanced brackets. */
static int compile(const char *src)
{
    int stack[32], depth = 0, n = 0;

    for (; *src; src++) {
        char c = *src;
        if (is_run(c)) {
            int sign = c == '+' || c == '>' ? 1 : -1;
            char op = c == '+' || c == '-' ? 'a' : 'm';
            if (n && code[n - 1].op == op)
                code[n - 1].arg += sign;
            else
                code[n++] = (insn){ op, sign };
        } else if (c == '.' || c == ',') {
            code[n++] = (insn){ c, 0 };
        } else if (c == '[') {
            if (depth == 32)
                return -1;
            stack[depth++] = n;
            code[n++] = (insn){ c, 0 };
        } else if (c == ']') {
            if (depth-- == 0)
                return -1;
            int open = stack[depth];
            if (n == open + 2 && code[n - 1].op == 'a' && code[n - 1].arg == -1) {
                n = open;                   /* [-] clears the cell */
                code[n++] = (insn){ 'z', 0 };
            } else {
                code[open].arg = n;
                code[n++] = (insn){ c, open };
            }
        }
        if (n >= CODE - 1)
            return -1;
    }
    return depth ? -1 : n;
}

/* Returns 0 on success, 1 if the pointer leaves the tape, 2 on full output,
 * 3 when the step limit is hit. */
static int execute(int n, const char *in)
{
    int p = 0;

    for (int i = 0; i < TAPE; i++)
        tape[i] = 0;
    nout = 0;
    for (int pc = 0; pc < n; pc++) {
        int arg = code[pc].arg;
        if (++steps > 200000)
            return 3;
        switch (code[pc].op) {
        case 'a': tape[p] = (unsigned char)(tape[p] + arg); break;
        case 'm':
            p += arg;
            if (p < 0 || p >= TAPE)
                return 1;
            break;
        case 'z': tape[p] = 0; break;
        case '[': if (!tape[p]) pc = arg; break;
        case ']': if (tape[p]) pc = arg; break;
        case ',': tape[p] = *in ? (unsigned char)*in++ : 0; break;
        case '.':
            if (nout == OUT - 1)
                return 2;
            out[nout++] = (char)tape[p];
            break;
        }
    }
    out[nout] = '\0';
    return 0;
}

static int same(const char *a, const char *b)
{
    while (*a && *a == *b)
        a++, b++;
    return *a == *b;
}

static const struct {
    const char *src, *in, *want;
} progs[] = {
    /* 8 * 9 = 72 'H', then 'i' */
    { "++++++++[>+++++++++<-]>.>+++++++[<+++++>-]<--.", "", "Hi" },
    /* echo the input reversed */
    { ">,[>,]<[.<]", "stressed", "desserts" },
    /* ROT-1 of every character */
    { ",[+.,]", "HAL", "IBM" },
    /* a triangle of stars, four rows */
    { "++++++[>+++++++<-]++++>>++++++++++<<"
      "[[>>>+>+<<<<-]>>>>[<<<<+>>>>-]<[<<.>>-]<.<<-]", "", "****\n***\n**\n*\n" },
    /* unary addition of two digits: '3' + '4' - '0' */
    { ",>,<[>+<-]>>++++++[<-------->-]<.", "34", "7" },
};

int main(void)
{
    unsigned h = 17;
    int i, n;

    for (i = 0; i < (int)(sizeof progs / sizeof progs[0]); i++) {
        n = compile(progs[i].src);
        if (n < 0)
            return 1 + i;
        if (execute(n, progs[i].in) != 0)
            return 11 + i;
        if (!same(out, progs[i].want))
            return 21 + i;
        for (n = 0; n < nout; n++)
            h = h * 31 + (unsigned char)out[n];
    }

    if (compile("[[]") != -1 || compile("]") != -1)
        return 31;
    if (execute(compile("+[<+]"), "") != 1)
        return 32;
    if (execute(compile("+[]"), "") != 3)
        return 33;
    return (int)((h ^ (unsigned)steps) % 90) + 34;
}
