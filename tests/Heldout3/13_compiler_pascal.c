/*
 * CS 4120 project: compiler for "Mini", a toy language
 *
 *   program  = { "func" name "(" [ names ] ")" block }
 *   block    = "{" { stmt } "}"
 *   stmt     = "var" name [ "=" expr ] ";" | name "=" expr ";"
 *            | "if" expr block [ "else" block ] | "while" expr block
 *            | "return" expr ";" | "print" expr ";" | expr ";"
 *   expr     = binary operators with precedence climbing
 *
 * One pass: the parser emits stack code directly, jumps are patched later.
 */

#include <stddef.h>

enum token {
    T_EOF, T_NUM, T_NAME,
    T_FUNC, T_VAR, T_IF, T_ELSE, T_WHILE, T_RETURN, T_PRINT,
    T_LPAREN, T_RPAREN, T_LBRACE, T_RBRACE, T_COMMA, T_SEMI, T_ASSIGN,
    T_OR, T_AND, T_EQ, T_NE, T_LT, T_LE, T_GT, T_GE,
    T_PLUS, T_MINUS, T_STAR, T_SLASH, T_PERCENT, T_NOT, T_BAD
};

enum opcode {
    OP_PUSH, OP_LOAD, OP_STORE, OP_POP,
    OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_MOD, OP_NEG, OP_NOT,
    OP_EQ, OP_NE, OP_LT, OP_LE, OP_GT, OP_GE,
    OP_JMP, OP_JZ, OP_JZ_KEEP, OP_JNZ_KEEP,
    OP_CALL, OP_ENTER, OP_RET, OP_PRINT, OP_HALT
};

#define MAX_CODE   1024
#define MAX_NAMES  32
#define NAME_LEN   16
#define STACK_SIZE 2048

/* ---------------------------------------------------------------- lexer */

static const char *src;
static enum token tok;
static int tok_num;
static char tok_name[NAME_LEN];
static int line;
static int error_line;          /* 0 means no error so far */

static const struct { const char *word; enum token tok; } keywords[] = {
    { "func", T_FUNC }, { "var", T_VAR }, { "if", T_IF }, { "else", T_ELSE },
    { "while", T_WHILE }, { "return", T_RETURN }, { "print", T_PRINT }
};

static void error(void)
{
    if (error_line == 0)
        error_line = line;
    tok = T_EOF;                /* makes all loops in the parser stop */
    src = "";
}

static int same(const char *a, const char *b)
{
    while (*a != '\0' && *a == *b)
        a++, b++;
    return *a == *b;
}

#define is_alpha(c) (((c) >= 'a' && (c) <= 'z') || ((c) >= 'A' && (c) <= 'Z') || (c) == '_')
#define is_digit(c) ((c) >= '0' && (c) <= '9')

static enum token two(char second, enum token yes, enum token no)
{
    if (*src != second)
        return no;
    src++;
    return yes;
}

static void next(void)
{
    char c;
    for (;;) {
        while (*src == ' ' || *src == '\n') {
            if (*src == '\n')
                line++;
            src++;
        }
        if (*src != '#')
            break;
        while (*src != '\0' && *src != '\n')
            src++;
    }

    if (is_digit(*src)) {
        tok_num = 0;
        while (is_digit(*src))
            tok_num = tok_num * 10 + (*src++ - '0');
        tok = T_NUM;
        return;
    }
    if (is_alpha(*src)) {
        size_t i;
        int n = 0;
        while (is_alpha(*src) || is_digit(*src)) {
            if (n < NAME_LEN - 1)
                tok_name[n++] = *src;
            src++;
        }
        tok_name[n] = '\0';
        tok = T_NAME;
        for (i = 0; i < sizeof keywords / sizeof *keywords; i++)
            if (same(tok_name, keywords[i].word))
                tok = keywords[i].tok;
        return;
    }

    if ((c = *src) == '\0') { tok = T_EOF; return; }
    src++;
    switch (c) {
    case '(': tok = T_LPAREN;  break;
    case ')': tok = T_RPAREN;  break;
    case '{': tok = T_LBRACE;  break;
    case '}': tok = T_RBRACE;  break;
    case ',': tok = T_COMMA;   break;
    case ';': tok = T_SEMI;    break;
    case '+': tok = T_PLUS;    break;
    case '-': tok = T_MINUS;   break;
    case '*': tok = T_STAR;    break;
    case '/': tok = T_SLASH;   break;
    case '%': tok = T_PERCENT; break;
    case '=': tok = two('=', T_EQ, T_ASSIGN); break;
    case '!': tok = two('=', T_NE, T_NOT);    break;
    case '<': tok = two('=', T_LE, T_LT);     break;
    case '>': tok = two('=', T_GE, T_GT);     break;
    case '|': tok = two('|', T_OR, T_BAD);    break;
    case '&': tok = two('&', T_AND, T_BAD);   break;
    default:  tok = T_BAD;     break;
    }
    if (tok == T_BAD)
        error();
}

static void expect(enum token t)
{
    if (tok == t) next(); else error();
}

/* ------------------------------------------------- symbols and code */

struct func {
    char name[NAME_LEN];
    int addr;
    int nparams;
};

static struct func funcs[MAX_NAMES];
static int nfuncs;
static char locals[MAX_NAMES][NAME_LEN];
static int nlocals;

static int code[MAX_CODE];
static int ncode;

static int emit(int x)
{
    if (ncode == MAX_CODE) { error(); return 0; }
    code[ncode] = x;
    return ncode++;
}

static int emit2(int op, int arg) { emit(op); return emit(arg); }

static void copy_name(char *to, const char *from)
{
    while ((*to++ = *from++) != '\0');
}

static int find_local(const char *name)
{
    int i = nlocals - 1;
    while (i >= 0 && !same(locals[i], name)) i--;
    return i;
}

static int add_local(const char *name)
{
    if (nlocals == MAX_NAMES || find_local(name) >= 0) { error(); return 0; }
    copy_name(locals[nlocals], name);
    return nlocals++;
}

static struct func *find_func(const char *name)
{
    int i;
    for (i = 0; i < nfuncs; i++)
        if (same(funcs[i].name, name))
            return &funcs[i];
    return NULL;
}

/* --------------------------------------------------------------- parser */

static void expression(int min_prec);

static void call(const char *name)
{
    struct func *f = find_func(name);
    int nargs = 0;
    expect(T_LPAREN);
    while (tok != T_RPAREN && tok != T_EOF) {
        expression(1);
        nargs++;
        if (tok != T_COMMA) break;
        next();
    }
    expect(T_RPAREN);
    if (f == NULL || f->nparams != nargs) { error(); return; }
    emit2(OP_CALL, (int)(f - funcs));
}

static void primary(void)
{
    char name[NAME_LEN];
    int i;
    switch (tok) {
    case T_NUM:
        emit2(OP_PUSH, tok_num);
        next();
        break;
    case T_NAME:
        copy_name(name, tok_name);
        next();
        if (tok == T_LPAREN) {
            call(name);
        } else if ((i = find_local(name)) >= 0) {
            emit2(OP_LOAD, i);
        } else
            error();
        break;
    case T_LPAREN:
        next();
        expression(1);
        expect(T_RPAREN);
        break;
    case T_MINUS:
    case T_NOT:
        i = tok == T_MINUS ? OP_NEG : OP_NOT;
        next();
        primary();
        emit(i);
        break;
    default:
        error();
    }
}

static int precedence(enum token t)
{
    switch (t) {
    case T_OR:                                   return 1;
    case T_AND:                                  return 2;
    case T_EQ: case T_NE:                        return 3;
    case T_LT: case T_LE: case T_GT: case T_GE:  return 4;
    case T_PLUS: case T_MINUS:                   return 5;
    case T_STAR: case T_SLASH: case T_PERCENT:   return 6;
    default:                                     return 0;
    }
}

static void expression(int min_prec)
{
    static const int ops[] = {
        [T_EQ] = OP_EQ, [T_NE] = OP_NE, [T_LT] = OP_LT, [T_LE] = OP_LE,
        [T_GT] = OP_GT, [T_GE] = OP_GE, [T_PLUS] = OP_ADD, [T_MINUS] = OP_SUB,
        [T_STAR] = OP_MUL, [T_SLASH] = OP_DIV, [T_PERCENT] = OP_MOD
    };

    primary();
    while (precedence(tok) >= min_prec) {
        enum token op = tok;
        int patch = 0;

        next();
        if (op == T_AND || op == T_OR) {
            patch = emit2(op == T_AND ? OP_JZ_KEEP : OP_JNZ_KEEP, 0);
            emit(OP_POP);
        }
        expression(precedence(op) + 1);
        if (op == T_AND || op == T_OR)
            code[patch] = ncode;
        else
            emit(ops[op]);
    }
}

static void block(void);

static void statement(void)
{
    int slot, patch, patch2, top;
    switch (tok) {
    case T_VAR:
        next();
        slot = add_local(tok_name);
        expect(T_NAME);
        if (tok == T_ASSIGN) { next(); expression(1); }
        else emit2(OP_PUSH, 0);
        emit2(OP_STORE, slot);
        expect(T_SEMI);
        break;
    case T_IF:
        next();
        expression(1);
        patch = emit2(OP_JZ, 0);
        block();
        if (tok == T_ELSE) {
            next();
            patch2 = emit2(OP_JMP, 0);
            code[patch] = ncode;
            block();
            patch = patch2;
        }
        code[patch] = ncode;
        break;
    case T_WHILE:
        next();
        top = ncode;
        expression(1);
        patch = emit2(OP_JZ, 0);
        block();
        emit2(OP_JMP, top);
        code[patch] = ncode;
        break;
    case T_RETURN:
    case T_PRINT:
        patch = tok == T_RETURN ? OP_RET : OP_PRINT;
        next();
        expression(1);
        emit(patch);
        expect(T_SEMI);
        break;
    case T_NAME:
        slot = find_local(tok_name);
        if (slot >= 0) {
            next(); expect(T_ASSIGN); expression(1); emit2(OP_STORE, slot);
        } else {
            expression(1); emit(OP_POP);
        }
        expect(T_SEMI);
        break;
    default:
        error();
    }
}

static void block(void)
{
    int outer = nlocals;
    expect(T_LBRACE);
    while (tok != T_RBRACE && tok != T_EOF)
        statement();
    expect(T_RBRACE);
    nlocals = outer;            /* names of the block go out of scope */
}

static void function(void)
{
    struct func *f;
    expect(T_FUNC);
    if (tok != T_NAME || nfuncs == MAX_NAMES || find_func(tok_name)) { error(); return; }
    f = &funcs[nfuncs++];
    copy_name(f->name, tok_name);
    f->addr = ncode;
    f->nparams = 0;
    nlocals = 0;
    next();
    expect(T_LPAREN);
    while (tok == T_NAME) {
        add_local(tok_name);
        f->nparams++;
        next();
        if (tok != T_COMMA) break;
        next();
    }
    expect(T_RPAREN);
    emit(OP_ENTER);
    block();
    emit2(OP_PUSH, 0);
    emit(OP_RET);
}

/* returns 0 if the program is fine, else the line of the first error */
static int compile(const char *text)
{
    src = text;
    line = 1;
    error_line = nfuncs = nlocals = ncode = 0;
    next();
    while (tok != T_EOF)
        function();
    return error_line;
}

/* ------------------------------------------------------- virtual machine */

static int stack[STACK_SIZE];
static unsigned long steps;
static int printed;

/* frame: arguments and variables, MAX_NAMES cells, then pc, fp */
static int run(const char *entry)
{
    struct func *f = find_func(entry);
    int sp = 0, fp = 0, pc, a;
    if (f == NULL)
        return -1;
    stack[sp++] = -1;
    stack[sp++] = 0;
    pc = f->addr;
    steps = 0;
    printed = 0;
    for (;;) {
        if (++steps > 2000000 || sp > STACK_SIZE - MAX_NAMES - 8)
            return -2;
        switch (code[pc++]) {
        case OP_PUSH:  stack[sp++] = code[pc++]; break;
        case OP_LOAD:  stack[sp++] = stack[fp + code[pc++]]; break;
        case OP_STORE: stack[fp + code[pc++]] = stack[--sp]; break;
        case OP_POP:   sp--; break;
#define BINARY(OP, EXPR) case OP: a = stack[--sp]; stack[sp - 1] = (EXPR); break
        BINARY(OP_ADD, stack[sp - 1] + a);
        BINARY(OP_SUB, stack[sp - 1] - a);
        BINARY(OP_MUL, stack[sp - 1] * a);
        BINARY(OP_DIV, a ? stack[sp - 1] / a : 0);
        BINARY(OP_MOD, a ? stack[sp - 1] % a : 0);
        BINARY(OP_EQ, stack[sp - 1] == a);
        BINARY(OP_NE, stack[sp - 1] != a);
        BINARY(OP_LT, stack[sp - 1] < a);
        BINARY(OP_LE, stack[sp - 1] <= a);
        BINARY(OP_GT, stack[sp - 1] > a);
        BINARY(OP_GE, stack[sp - 1] >= a);
        case OP_NEG:   stack[sp - 1] = -stack[sp - 1]; break;
        case OP_NOT:   stack[sp - 1] = !stack[sp - 1]; break;
        case OP_JMP:   pc = code[pc]; break;
        case OP_JZ:    pc = stack[--sp] ? pc + 1 : code[pc]; break;
        case OP_JZ_KEEP:  pc = stack[sp - 1] ? pc + 1 : code[pc]; break;
        case OP_JNZ_KEEP: pc = stack[sp - 1] ? code[pc] : pc + 1; break;
        case OP_CALL:
            f = &funcs[code[pc++]];
            /* move the arguments up to make room for the return data */
            sp -= f->nparams;
            for (a = f->nparams - 1; a >= 0; a--)
                stack[sp + 2 + a] = stack[sp + a];
            stack[sp++] = pc;
            stack[sp++] = fp;
            pc = f->addr;
            break;
        case OP_ENTER: fp = sp; sp += MAX_NAMES; break;
        case OP_RET:
            a = stack[--sp];
            sp = fp - 2;
            pc = stack[sp];
            fp = stack[sp + 1];
            if (pc < 0)
                return a;
            stack[sp++] = a;
            break;
        case OP_PRINT: printed = printed * 7 + stack[--sp]; break;
        default:       return -3;
        }
    }
}

/* ----------------------------------------------------------------- tests */

static const char *program1 =
    "# greatest common divisor, primes and recursion\n"
    "func gcd(a, b) {\n"
    "  while b != 0 { var t = a % b; a = b; b = t; }\n"
    "  return a;\n"
    "}\n"
    "func fib(n) { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }\n"
    "func prime(n) {\n"
    "  var d = 2;\n"
    "  while d * d <= n && n % d != 0 { d = d + 1; }\n"
    "  return n > 1 && d * d > n;\n"
    "}\n"
    "func main() {\n"
    "  var i = 0; var count = 0;\n"
    "  while i < 100 {\n"
    "    if prime(i) { count = count + 1; } else { }\n"
    "    i = i + 1;\n"
    "  }\n"
    "  print gcd(462, 1071);\n"
    "  print count;\n"
    "  print -(3 - 5 - 7) * 2;\n"
    "  return fib(13) + (1 || gcd(0, 0));\n"
    "}\n";

static const struct { const char *text; int line; } bad[] = {
    { "func f() { return 1 }", 1 },
    { "func f() {\n return x;\n}", 2 },
    { "func f(a) { return a; }\nfunc g() {\n return\n f(1, 2);\n}", 4 },
    { "func f() { }\n\nfunc f() { }", 3 },
    { "func f() { var a = 3 $ 4; }", 1 }
};

int main(void)
{
    int result, i, nbad = sizeof bad / sizeof bad[0];
    if (compile(program1) != 0)
        return 1;
    result = run("main");
    if (result != 233 + 1)
        return 2;
    result += printed + (int)(steps % 1000) + ncode;

    for (i = 0; i < nbad; i++)
        if (compile(bad[i].text) != bad[i].line)
            return 10 + i;

    return result % 256;
}
