/* calc: a small expression language compiled to bytecode.
 *
 *   program := { stmt }
 *   stmt    := name '=' expr ';' | 'while' '(' expr ')' stmt
 *            | 'if' '(' expr ')' stmt [ 'else' stmt ] | '{' { stmt } '}'
 *            | 'print' expr ';'
 */
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#define OPCODES(X)                                                      \
    X(HALT, 0, 0)  X(CONST, 2, 1) X(LOAD, 1, 1)  X(STORE, 1, -1)        \
    X(ADD, 0, -1)  X(SUB, 0, -1)  X(MUL, 0, -1)  X(DIV, 0, -1)          \
    X(MOD, 0, -1)  X(LT, 0, -1)   X(LE, 0, -1)   X(EQ, 0, -1)           \
    X(NE, 0, -1)   X(NEG, 0, 0)   X(NOT, 0, 0)   X(SHL, 0, -1)          \
    X(XOR, 0, -1)  X(JMP, 2, 0)   X(JZ, 2, -1)   X(JZK, 2, 0)           \
    X(JNZK, 2, 0)  X(POP, 0, -1)  X(PRINT, 0, -1)

#define X(name, operands, effect) OP_##name,
typedef enum { OPCODES(X) OP_COUNT } Opcode;
#undef X

typedef struct { uint8_t operands; int8_t effect; } OpInfo;
#define X(name, operands, effect) [OP_##name] = { operands, effect },
static const OpInfo op_info[OP_COUNT] = { OPCODES(X) };
#undef X

typedef enum {
    TK_EOF, TK_NUM, TK_NAME, TK_WHILE, TK_IF, TK_ELSE, TK_PRINT,
    TK_LE, TK_GE, TK_EQ, TK_NE, TK_AND, TK_OR, TK_SHL, TK_ERROR
    /* single characters stand for themselves, plus 128 */
} TokenKind;
#define CH(c) (128 + (c))

enum { MAX_CODE = 512, MAX_CONST = 64, MAX_VARS = 26, MAX_STACK = 32 };

typedef struct {
    uint8_t code[MAX_CODE];
    int len;
    int32_t consts[MAX_CONST];
    int nconsts;
    char names[MAX_VARS][8];
    int nvars;
    int max_depth;
} Chunk;

typedef struct {
    const char *p;
    int kind;
    int32_t num;
    char name[8];
    Chunk *out;
    int depth;
    const char *error;
} Compiler;

/* ---- lexer ---- */

static bool alpha(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
static bool digit(char c) { return c >= '0' && c <= '9'; }

static bool str_eq(const char *a, const char *b)
{
    while (*a && *a == *b) { a++; b++; }
    return *a == *b;
}

static void error(Compiler *c, const char *msg)
{
    if (!c->error) c->error = msg;
    c->kind = TK_EOF;
}

static void next(Compiler *c)
{
    static const struct { char text[3]; uint8_t kind; } two[] = {
        { "<=", TK_LE }, { ">=", TK_GE }, { "==", TK_EQ }, { "!=", TK_NE },
        { "&&", TK_AND }, { "||", TK_OR }, { "<<", TK_SHL },
    };
    static const struct { const char *text; uint8_t kind; } words[] = {
        { "while", TK_WHILE }, { "if", TK_IF }, { "else", TK_ELSE }, { "print", TK_PRINT },
    };

    if (c->error) return;
    while (*c->p == ' ' || *c->p == '\n' || *c->p == '\t') c->p++;
    if (*c->p == '\0') { c->kind = TK_EOF; return; }
    if (digit(*c->p)) {
        int32_t v = 0;
        while (digit(*c->p)) {
            if (v > 99999999) { error(c, "number too large"); return; }
            v = v * 10 + (*c->p++ - '0');
        }
        c->num = v;
        c->kind = TK_NUM;
        return;
    }
    if (alpha(*c->p)) {
        size_t n = 0;
        while (alpha(*c->p) || digit(*c->p)) {
            if (n == sizeof c->name - 1) { error(c, "name too long"); return; }
            c->name[n++] = *c->p++;
        }
        c->name[n] = '\0';
        c->kind = TK_NAME;
        for (size_t i = 0; i < sizeof words / sizeof *words; i++)
            if (str_eq(c->name, words[i].text)) c->kind = words[i].kind;
        return;
    }
    for (size_t i = 0; i < sizeof two / sizeof *two; i++)
        if (c->p[0] == two[i].text[0] && c->p[1] == two[i].text[1]) {
            c->p += 2;
            c->kind = two[i].kind;
            return;
        }
    c->kind = CH((unsigned char)*c->p++);
}

static bool accept(Compiler *c, int kind)
{
    if (c->kind != kind) return false;
    next(c);
    return true;
}

static void expect(Compiler *c, int kind, const char *msg)
{
    if (!accept(c, kind)) error(c, msg);
}

/* ---- code generation ---- */

static int emit(Compiler *c, Opcode op, int operand)
{
    Chunk *k = c->out;
    int at = k->len, n = op_info[op].operands;

    if (k->len + 1 + n > MAX_CODE) { error(c, "program too large"); return 0; }
    k->code[k->len++] = (uint8_t)op;
    for (int i = 0; i < n; i++) k->code[k->len++] = (uint8_t)(operand >> (8 * i));
    c->depth += op_info[op].effect;
    if (c->depth > k->max_depth) k->max_depth = c->depth;
    return at;
}

static void patch(Compiler *c, int at)
{
    Chunk *k = c->out;
    k->code[at + 1] = (uint8_t)k->len;
    k->code[at + 2] = (uint8_t)(k->len >> 8);
}

static int constant(Compiler *c, int32_t v)
{
    Chunk *k = c->out;
    for (int i = 0; i < k->nconsts; i++)
        if (k->consts[i] == v) return i;
    if (k->nconsts == MAX_CONST) { error(c, "too many constants"); return 0; }
    k->consts[k->nconsts] = v;
    return k->nconsts++;
}

static int variable(Compiler *c, bool create)
{
    Chunk *k = c->out;
    for (int i = 0; i < k->nvars; i++)
        if (str_eq(k->names[i], c->name)) return i;
    if (!create || k->nvars == MAX_VARS) { error(c, "undefined variable"); return 0; }
    for (size_t i = 0; i < sizeof c->name; i++) k->names[k->nvars][i] = c->name[i];
    return k->nvars++;
}

/* ---- expressions: precedence climbing ---- */

typedef struct { int kind; int prec; Opcode op; bool negate; } BinOp;
static const BinOp binops[] = {
    { TK_OR, 1, OP_JNZK, false }, { TK_AND, 2, OP_JZK, false },
    { CH('^'), 3, OP_XOR, false },
    { TK_EQ, 4, OP_EQ, false }, { TK_NE, 4, OP_NE, false },
    { CH('<'), 5, OP_LT, false }, { TK_LE, 5, OP_LE, false },
    { CH('>'), 5, OP_LE, true }, { TK_GE, 5, OP_LT, true },
    { TK_SHL, 6, OP_SHL, false },
    { CH('+'), 7, OP_ADD, false }, { CH('-'), 7, OP_SUB, false },
    { CH('*'), 8, OP_MUL, false }, { CH('/'), 8, OP_DIV, false }, { CH('%'), 8, OP_MOD, false },
};

static void expression(Compiler *c, int min_prec);

static void primary(Compiler *c)
{
    if (c->kind == TK_NUM) {
        emit(c, OP_CONST, constant(c, c->num));
        next(c);
    } else if (c->kind == TK_NAME) {
        emit(c, OP_LOAD, variable(c, false));
        next(c);
    } else if (accept(c, CH('('))) {
        expression(c, 1);
        expect(c, CH(')'), "expected )");
    } else if (accept(c, CH('-'))) {
        primary(c);
        emit(c, OP_NEG, 0);
    } else if (accept(c, CH('!'))) {
        primary(c);
        emit(c, OP_NOT, 0);
    } else {
        error(c, "expected expression");
    }
}

static const BinOp *find_binop(int kind)
{
    for (size_t i = 0; i < sizeof binops / sizeof *binops; i++)
        if (binops[i].kind == kind) return &binops[i];
    return NULL;
}

static void expression(Compiler *c, int min_prec)
{
    const BinOp *b;

    primary(c);
    while ((b = find_binop(c->kind)) != NULL && b->prec >= min_prec) {
        next(c);
        if (b->op == OP_JZK || b->op == OP_JNZK) {      /* short circuit */
            int j = emit(c, b->op, 0);
            emit(c, OP_POP, 0);
            expression(c, b->prec + 1);
            patch(c, j);
        } else {
            expression(c, b->prec + 1);
            emit(c, b->op, 0);
            if (b->negate) emit(c, OP_NOT, 0);
        }
    }
}

static void statement(Compiler *c)
{
    if (accept(c, CH('{'))) {
        while (c->kind != CH('}') && c->kind != TK_EOF) statement(c);
        expect(c, CH('}'), "expected }");
    } else if (accept(c, TK_WHILE)) {
        int top = c->out->len;
        expect(c, CH('('), "expected (");
        expression(c, 1);
        expect(c, CH(')'), "expected )");
        int out = emit(c, OP_JZ, 0);
        statement(c);
        emit(c, OP_JMP, top);
        patch(c, out);
    } else if (accept(c, TK_IF)) {
        expect(c, CH('('), "expected (");
        expression(c, 1);
        expect(c, CH(')'), "expected )");
        int other = emit(c, OP_JZ, 0);
        statement(c);
        if (accept(c, TK_ELSE)) {
            int end = emit(c, OP_JMP, 0);
            patch(c, other);
            statement(c);
            patch(c, end);
        } else {
            patch(c, other);
        }
    } else if (accept(c, TK_PRINT)) {
        expression(c, 1);
        emit(c, OP_PRINT, 0);
        expect(c, CH(';'), "expected ;");
    } else if (c->kind == TK_NAME) {
        int slot = variable(c, true);
        next(c);
        expect(c, CH('='), "expected =");
        expression(c, 1);
        emit(c, OP_STORE, slot);
        expect(c, CH(';'), "expected ;");
    } else {
        error(c, "expected statement");
    }
}

static const char *compile(const char *text, Chunk *out)
{
    Compiler c = { .p = text, .out = out };

    out->len = out->nconsts = out->nvars = out->max_depth = 0;
    next(&c);
    while (c.kind != TK_EOF) statement(&c);
    if (c.error) return c.error;
    emit(&c, OP_HALT, 0);
    if (out->max_depth > MAX_STACK) return "expression too deep";
    return c.error;
}

/* ---- virtual machine ---- */

typedef struct { uint32_t hash; int prints; uint32_t steps; } Output;

static int32_t wrap(uint32_t u) { return u <= INT32_MAX ? (int32_t)u : -(int32_t)(UINT32_MAX - u) - 1; }

/* Returns NULL, or a message for a runtime error. */
static const char *run(const Chunk *k, Output *out)
{
    int32_t stack[MAX_STACK + 1], vars[MAX_VARS] = { 0 };
    int32_t *sp = stack;                /* first free slot */
    const uint8_t *ip = k->code;

#define TARGET() (k->code + (ip[0] | ip[1] << 8))
#define BINARY(expr) do { int32_t b = *--sp, a = sp[-1]; sp[-1] = (expr); } while (0)
    for (;;) {
        if (++out->steps > 200000u) return "step limit";
        switch ((Opcode)*ip++) {
        case OP_HALT:  return NULL;
        case OP_CONST: *sp++ = k->consts[ip[0] | ip[1] << 8]; ip += 2; break;
        case OP_LOAD:  *sp++ = vars[*ip++]; break;
        case OP_STORE: vars[*ip++] = *--sp; break;
        case OP_ADD:   BINARY(wrap((uint32_t)a + (uint32_t)b)); break;
        case OP_SUB:   BINARY(wrap((uint32_t)a - (uint32_t)b)); break;
        case OP_MUL:   BINARY(wrap((uint32_t)a * (uint32_t)b)); break;
        case OP_DIV:
        case OP_MOD:
            if (sp[-1] == 0) return "division by zero";
            if (sp[-1] == -1) sp[-1] = 1, sp[-2] = ip[-1] == OP_DIV ? wrap(0u - (uint32_t)sp[-2]) : 0;
            if (ip[-1] == OP_DIV) BINARY(a / b); else BINARY(a % b);
            break;
        case OP_LT:    BINARY(a < b); break;
        case OP_LE:    BINARY(a <= b); break;
        case OP_EQ:    BINARY(a == b); break;
        case OP_NE:    BINARY(a != b); break;
        case OP_XOR:   BINARY(wrap((uint32_t)a ^ (uint32_t)b)); break;
        case OP_SHL:   BINARY(wrap((uint32_t)a << (b & 31))); break;
        case OP_NEG:   sp[-1] = wrap(0u - (uint32_t)sp[-1]); break;
        case OP_NOT:   sp[-1] = !sp[-1]; break;
        case OP_JMP:   ip = TARGET(); break;
        case OP_JZ:    ip = *--sp ? ip + 2 : TARGET(); break;
        case OP_JZK:   ip = sp[-1] ? ip + 2 : TARGET(); break;
        case OP_JNZK:  ip = sp[-1] ? TARGET() : ip + 2; break;
        case OP_POP:   sp--; break;
        case OP_PRINT:
            out->hash = (out->hash ^ (uint32_t)*--sp) * 16777619u;
            out->prints++;
            break;
        case OP_COUNT: return "bad opcode";
        }
    }
#undef BINARY
#undef TARGET
}

static const struct { const char *text; int prints; const char *error; } programs[] = {
    { "a = 2 + 3 * 4 - -1; print a; print (2 + 3) * 4 % 7; print 1 << 4 ^ 3;", 3, NULL },
    { "n = 2; while (n < 200) { d = 2; p = 1;"
      "  while (d * d <= n && p) { if (n % d == 0) p = 0; d = d + 1; }"
      "  if (p) print n; n = n + 1; }", 46, NULL },
    { "x = 27; s = 0; while (x != 1) { if (x % 2) x = 3 * x + 1; else x = x / 2; s = s + 1; } print s;", 1, NULL },
    { "a = 0; b = 1; i = 0; while (i < 60) { t = a + b; a = b; b = t; i = i + 1; } print a;", 1, NULL },
    { "m = -2147483647 - 1;", 0, "number too large" },
    { "m = -99999999 * 21 - 47483648 - 21; print m; print m / -1; print m % -1; print !m || m > 0;", 4, NULL },
    { "z = 0; print z != 0 && 1 / z; print 5 / z;", 1, "division by zero" },
    { "print y;", 0, "undefined variable" },
    { "a = (1 + 2;", 0, "expected )" },
    { "while (1) { }", 0, "step limit" },
    { "s = 7; i = 0; while (i < 500) { s = s * 69069 + 1; i = i + 1; } print s;", 1, NULL },
};

int main(void)
{
    static Chunk chunk;
    Output out = { 2166136261u, 0, 0 };
    uint32_t total = 0;

    for (size_t i = 0; i < sizeof programs / sizeof *programs; i++) {
        out.prints = 0;
        out.steps = 0;
        const char *err = compile(programs[i].text, &chunk);
        if (!err) err = run(&chunk, &out);
        if (out.prints != programs[i].prints) return 201 + (int)i;
        if (!err != !programs[i].error) return 221 + (int)i;
        if (err && !str_eq(err, programs[i].error)) return 241;
        total = total * 31 + out.steps + (uint32_t)chunk.len;
    }
    return 1 + (int)((out.hash ^ total) % 200u);
}
