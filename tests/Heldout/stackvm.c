/* Stack virtual machine with calls and local frames, plus an assembler that
 * resolves labels.  Runs a recursive Fibonacci and a GCD loop, and checks
 * that faults are caught. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define OPCODES(X)                                                      \
    X(HALT, 0) X(PUSH, 1) X(DUP, 0) X(SWAP, 0)                          \
    X(ADD, 0) X(SUB, 0) X(MUL, 0) X(MOD, 0) X(LT, 0)                    \
    X(JMP, 1) X(JZ, 1) X(CALL, 1) X(RET, 0) X(ARG, 0) X(LOAD, 0) X(STORE, 0)

enum opcode {
#define X(name, operands) OP_##name,
    OPCODES(X)
#undef X
    OP_COUNT
};

static const struct { const char *name; int operands; } optab[OP_COUNT] = {
#define X(name, operands) [OP_##name] = { #name, operands },
    OPCODES(X)
#undef X
};

enum { CODE_MAX = 128, STACK_MAX = 64, MEM_MAX = 64, FUEL = 20000 };
enum fault { F_NONE, F_UNDERFLOW, F_OVERFLOW, F_BADOP, F_BOUNDS, F_DIV, F_FUEL };

struct vm {
    int32_t  stack[STACK_MAX], mem[MEM_MAX];
    int      sp, fp;            /* fp indexes the saved return address */
    unsigned steps;
};

/* ---- assembler: "label:" definitions, "NAME [number|label]" ---- */

struct token { char s[8]; int len; };
struct label { struct token name; int at; };

static struct token next_token(const char **src)
{
    const char *p = *src;
    while (*p == ' ' || *p == '\n') p++;
    struct token t = { "", 0 };
    for (; *p && *p != ' ' && *p != '\n'; p++)
        if (t.len < 7)
            t.s[t.len++] = *p;
    *src = p;
    return t;
}

static bool streq(const char *a, const char *b)
{
    while (*a && *a == *b) a++, b++;
    return *a == *b;
}

static int assemble(const char *src, int32_t *code)
{
    struct label labels[16], fixups[32];
    int nlabels = 0, nfix = 0, n = 0;

    for (struct token t; (t = next_token(&src)).len > 0; ) {
        if (t.s[t.len - 1] == ':') {
            t.s[t.len - 1] = '\0';
            labels[nlabels++] = (struct label){ t, n };
            continue;
        }
        int op = 0;
        while (op < OP_COUNT && !streq(t.s, optab[op].name))
            op++;
        if (op == OP_COUNT || n + 2 > CODE_MAX)
            return -1;
        code[n++] = op;
        if (!optab[op].operands)
            continue;
        t = next_token(&src);
        code[n] = 0;
        if (t.s[0] < '0' || t.s[0] > '9')
            fixups[nfix++] = (struct label){ t, n };
        else for (const char *d = t.s; *d; d++)
            code[n] = code[n] * 10 + (*d - '0');
        n++;
    }
    while (nfix--) {
        int i = 0;
        while (i < nlabels && !streq(fixups[nfix].name.s, labels[i].name.s))
            i++;
        if (i == nlabels)
            return -1;
        code[fixups[nfix].at] = labels[i].at;
    }
    return n;
}

#define TOP    s[vm->sp - 1]
#define SECOND s[vm->sp - 2]
#define NEED(n) do { if (vm->sp < (n)) return F_UNDERFLOW; } while (0)
#define CHECK_ADDR(a) do { if ((a) < 0 || (a) >= MEM_MAX) return F_BOUNDS; } while (0)
#define BINARY(expr) do {                                               \
        NEED(2);                                                        \
        int32_t a = SECOND, b = TOP;                                    \
        vm->sp--;                                                       \
        TOP = (expr);                                                   \
    } while (0)

static enum fault run(struct vm *vm, const int32_t *code, int ncode)
{
    int32_t *s = vm->stack;
    int pc = 0;

    vm->sp = vm->fp = 0;
    for (vm->steps = 0; vm->steps < FUEL; vm->steps++) {
        if (pc < 0 || pc >= ncode)
            return F_BOUNDS;
        if (vm->sp + 2 > STACK_MAX)
            return F_OVERFLOW;
        int32_t op = code[pc++];
        switch (op) {
        case OP_HALT:  return F_NONE;
        case OP_PUSH:  s[vm->sp++] = code[pc++]; break;
        case OP_DUP:   NEED(1); s[vm->sp] = TOP; vm->sp++; break;
        case OP_SWAP: {
            NEED(2);
            int32_t t = TOP; TOP = SECOND; SECOND = t;
            break;
        }
        case OP_ADD:   BINARY((int32_t)((int64_t)a + b)); break;
        case OP_SUB:   BINARY((int32_t)((int64_t)a - b)); break;
        case OP_MUL:   BINARY((int32_t)((int64_t)a * b)); break;
        case OP_LT:    BINARY(a < b); break;
        case OP_MOD:
            NEED(2);
            if (TOP <= 0) return F_DIV;
            BINARY(a % b); break;
        case OP_JMP:   pc = code[pc]; break;
        case OP_JZ:    NEED(1); pc = s[--vm->sp] ? pc + 1 : code[pc]; break;
        case OP_CALL:                   /* arg -> arg ret oldfp */
            NEED(1);
            vm->sp += 2;
            SECOND = pc + 1;
            TOP = vm->fp;
            vm->fp = vm->sp - 2;
            pc = code[pc];
            break;
        case OP_RET: {                  /* arg ret oldfp ... v -> v */
            NEED(vm->fp ? vm->fp + 3 : STACK_MAX);
            int32_t v = TOP;
            vm->sp = vm->fp;
            pc = s[vm->sp];
            vm->fp = s[vm->sp + 1];
            TOP = v;
            break;
        }
        case OP_ARG:   NEED(vm->fp ? 3 : STACK_MAX); s[vm->sp++] = s[vm->fp - 1]; break;
        case OP_LOAD:  NEED(1); CHECK_ADDR(TOP); TOP = vm->mem[TOP]; break;
        case OP_STORE:                  /* value addr -> */
            NEED(2); CHECK_ADDR(TOP);
            vm->mem[TOP] = SECOND;
            vm->sp -= 2;
            break;
        default:
            return F_BADOP;
        }
    }
    return F_FUEL;
}

static const struct { const char *src; enum fault fault; int32_t top; } progs[] = {
    { "PUSH 12 CALL fib HALT\n"
      "fib: ARG PUSH 2 LT JZ rec ARG RET\n"
      "rec: ARG PUSH 1 SUB CALL fib ARG PUSH 2 SUB CALL fib ADD RET", F_NONE, 144 },
    { "PUSH 1071 PUSH 0 STORE PUSH 462 PUSH 1 STORE\n"
      "loop: PUSH 1 LOAD JZ done PUSH 1 LOAD DUP PUSH 0 LOAD SWAP MOD\n"
      "PUSH 1 STORE PUSH 0 STORE JMP loop done: PUSH 0 LOAD HALT", F_NONE, 21 },
    { "PUSH 1 ADD HALT", F_UNDERFLOW, 0 },
    { "a: PUSH 1 CALL a", F_OVERFLOW, 0 },
    { "PUSH 5 PUSH 0 MOD", F_DIV, 0 },
    { "a: JMP a", F_FUEL, 0 },
    { "PUSH 1 PUSH 64 STORE", F_BOUNDS, 0 },
};

int main(void)
{
    static struct vm vm;
    int32_t code[CODE_MAX];
    unsigned steps = 0;

    for (size_t i = 0; i < sizeof progs / sizeof progs[0]; i++) {
        int n = assemble(progs[i].src, code);
        if (n < 0 || run(&vm, code, n) != progs[i].fault)
            return 1 + (int)i;
        if (!progs[i].fault && (vm.sp != 1 || vm.stack[0] != progs[i].top))
            return 11 + (int)i;
        steps = steps * 3 + vm.steps;
    }
    if (assemble("JMP nowhere", code) != -1 || assemble("FROB", code) != -1)
        return 20;
    return (int)(steps % 100) + 21;
}
