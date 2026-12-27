/* A small Scheme-flavoured Lisp: lexical scope, closures, proper tail calls.
 *
 * Everything is a cell in one big array, and a value is a pointer to a cell.
 * There is no collector: each program starts with an empty heap above the
 * builtins, which is plenty for programs of this size.
 */
#include <stddef.h>
#include <stdint.h>

typedef struct cell *obj;
typedef obj (*prim)(obj args);

struct cell {
    enum { NUM, SYM, CONS, PRIM, CLOSURE, SPECIAL } tag;
    union {
        int32_t num;
        const char *name;
        struct { obj car, cdr; } c;             /* CONS */
        prim fn;
        struct { obj code, env; } f;            /* CLOSURE: code = (params . body) */
    } u;
};

#define HEAP 60000
static struct cell heap[HEAP];
static size_t hp;
static char names[1024];
static size_t np;
static obj symbols;                             /* list of all symbols */
static const char *trouble;                     /* first error, or NULL */

static struct cell nil_cell = { SPECIAL, { .name = "()" } };
static struct cell true_cell = { SPECIAL, { .name = "#t" } };
static struct cell false_cell = { SPECIAL, { .name = "#f" } };
#define nil    (&nil_cell)
#define yes    (&true_cell)
#define no     (&false_cell)
#define car(x) ((x)->u.c.car)
#define cdr(x) ((x)->u.c.cdr)
#define is(x, t) ((x)->tag == (t))

static obj oops(const char *msg)
{
    if (!trouble) trouble = msg;
    return nil;
}

static obj cell(int tag)
{
    static struct cell scratch;
    obj x = &scratch;
    if (hp < HEAP) x = &heap[hp++]; else oops("out of cells");
    x->tag = tag;
    return x;
}

static obj cons(obj a, obj d) { obj x = cell(CONS); car(x) = a; cdr(x) = d; return x; }
static obj number(int32_t n)  { obj x = cell(NUM); x->u.num = n; return x; }

/* ---- symbols and environments ---- */

static int eq_name(const char *a, const char *b, size_t n)
{
    size_t i = 0;
    while (i < n && a[i] == b[i]) i++;
    return i == n && a[i] == '\0';
}

static obj intern(const char *s, size_t n)
{
    obj l, x;
    for (l = symbols; l != nil; l = cdr(l))
        if (eq_name(car(l)->u.name, s, n)) return car(l);
    if (np + n + 1 > sizeof names) return oops("too many symbols");
    x = cell(SYM);
    x->u.name = &names[np];
    for (size_t i = 0; i < n; i++) names[np++] = s[i];
    names[np++] = '\0';
    symbols = cons(x, symbols);
    return x;
}

static obj sym(const char *s) { size_t n = 0; while (s[n]) n++; return intern(s, n); }

/* an environment is a list of frames, a frame is (dummy . ((name . value) ...)) */
static obj global;

static obj binding(obj name, obj env)
{
    for (; env != nil; env = cdr(env))
        for (obj b = cdr(car(env)); b != nil; b = cdr(b))
            if (car(car(b)) == name) return car(b);
    return NULL;
}

static void define(obj name, obj value, obj env)
{
    obj frame = car(env);
    for (obj b = cdr(frame); b != nil; b = cdr(b))
        if (car(car(b)) == name) { cdr(car(b)) = value; return; }
    cdr(frame) = cons(cons(name, value), cdr(frame));
}

/* ---- reader ---- */

static const char *in;

static int blank(char c) { return c == ' ' || c == '\n' || c == '\t'; }

static void skip(void)
{
    for (;; in++) {
        if (*in == ';') while (*in && *in != '\n') in++;
        if (!blank(*in)) return;
    }
}

static obj read(void)
{
    const char *start;
    skip();
    if (*in == '\0') return oops("unexpected end");
    if (*in == ')') { in++; return oops("unexpected )"); }
    if (*in == '\'') {
        in++;
        obj x = read();
        return cons(sym("quote"), cons(x, nil));
    }
    if (*in == '(') {
        obj head = nil, last = nil;
        in++;
        for (skip(); *in != ')'; skip()) {
            if (*in == '.' && blank(in[1]) && last != nil) {
                in++;
                cdr(last) = read();
                skip();
                if (*in != ')') return oops("bad dotted list");
                break;
            }
            obj x = cons(read(), nil);
            if (trouble) return nil;
            if (head == nil) head = x; else cdr(last) = x;
            last = x;
        }
        in++;
        return head;
    }
    start = in;
    while (*in && !blank(*in) && *in != '(' && *in != ')') in++;
    {
        const char *p = start + (*start == '-' && in - start > 1);
        int32_t n = 0;
        while (p < in && *p >= '0' && *p <= '9') n = n * 10 + (*p++ - '0');
        if (p == in) return number(*start == '-' ? -n : n);
    }
    return intern(start, (size_t)(in - start));
}

/* ---- printer ---- */

static char out[256];
static size_t outn;

static void putch(char c) { if (outn < sizeof out - 1) out[outn++] = c; }
static void puts_(const char *s) { while (*s) putch(*s++); }

static void print(obj x)
{
    switch (x->tag) {
    case NUM: {
        char t[12];
        int n = 0;
        uint32_t v = x->u.num < 0 ? 0u - (uint32_t)x->u.num : (uint32_t)x->u.num;
        if (x->u.num < 0) putch('-');
        do t[n++] = (char)('0' + v % 10); while (v /= 10);
        while (n) putch(t[--n]);
        break;
    }
    case SYM:
    case SPECIAL: puts_(x->u.name); break;
    case PRIM:    puts_("#<builtin>"); break;
    case CLOSURE: puts_("#<closure>"); break;
    case CONS:
        putch('(');
        for (;; x = cdr(x)) {
            print(car(x));
            if (!is(cdr(x), CONS)) break;
            putch(' ');
        }
        if (cdr(x) != nil) { puts_(" . "); print(cdr(x)); }
        putch(')');
        break;
    }
}

/* ---- evaluator ---- */

static obj s_quote, s_if, s_define, s_set, s_lambda, s_let, s_begin, s_cond, s_else;

static obj eval(obj x, obj env);

static int length(obj l) { int n = 0; for (; is(l, CONS); l = cdr(l)) n++; return n; }

static obj eval_list(obj l, obj env)
{
    obj head = nil, last = nil;
    for (; is(l, CONS); l = cdr(l)) {
        obj x = cons(eval(car(l), env), nil);
        if (head == nil) head = x; else cdr(last) = x;
        last = x;
    }
    return head;
}

static obj closure(obj code, obj env)
{
    obj f = cell(CLOSURE);
    f->u.f.code = code;
    f->u.f.env = env;
    return f;
}

static obj bind(obj params, obj args, obj env)
{
    obj frame = cons(nil, nil);
    for (; is(params, CONS); params = cdr(params), args = cdr(args)) {
        if (!is(args, CONS)) { oops("too few arguments"); return env; }
        cdr(frame) = cons(cons(car(params), car(args)), cdr(frame));
    }
    if (params != nil) cdr(frame) = cons(cons(params, args), cdr(frame));   /* rest */
    else if (args != nil) oops("too many arguments");
    return cons(frame, env);
}

/* all but the last form of a body; returns the last for the tail call */
static obj progn(obj body, obj env)
{
    if (!is(body, CONS)) return nil;
    for (; is(cdr(body), CONS); body = cdr(body)) eval(car(body), env);
    return car(body);
}

static obj eval(obj x, obj env)
{
    static int depth;
    obj op, f, args, b, result = nil;

    if (depth > 800) return oops("recursion too deep");
    depth++;
    while (!trouble) {
        if (is(x, SYM)) {
            b = binding(x, env);
            result = b ? cdr(b) : oops("unbound variable");
            break;
        }
        if (!is(x, CONS)) { result = x; break; }

        op = car(x);
        args = cdr(x);
        if (op == s_quote) { result = car(args); break; }
        if (op == s_if) {
            obj rest = cdr(args);
            x = eval(car(args), env) != no ? car(rest) : cdr(rest) != nil ? car(cdr(rest)) : nil;
            continue;
        }
        if (op == s_cond) {
            for (x = nil; args != nil; args = cdr(args))
                if (car(car(args)) == s_else || eval(car(car(args)), env) != no) {
                    x = progn(cdr(car(args)), env);
                    break;
                }
            continue;
        }
        if (op == s_lambda) { result = closure(args, env); break; }
        if (op == s_begin) { x = progn(args, env); continue; }
        if (op == s_define) {
            if (is(car(args), CONS))            /* (define (f . params) body) */
                define(car(car(args)), closure(cons(cdr(car(args)), cdr(args)), env), env);
            else
                define(car(args), eval(car(cdr(args)), env), env);
            break;
        }
        if (op == s_set) {
            obj value = eval(car(cdr(args)), env);
            b = binding(car(args), env);
            if (b) cdr(b) = value; else oops("set! of an unbound variable");
            break;
        }
        if (op == s_let) {
            obj frame = cons(nil, nil);
            for (b = car(args); b != nil; b = cdr(b))
                cdr(frame) = cons(cons(car(car(b)), eval(car(cdr(car(b))), env)), cdr(frame));
            env = cons(frame, env);
            x = progn(cdr(args), env);
            continue;
        }

        f = eval(op, env);
        args = eval_list(args, env);
        if (trouble) break;
        if (is(f, PRIM)) { result = f->u.fn(args); break; }
        if (!is(f, CLOSURE)) { oops("not a function"); break; }
        env = bind(car(f->u.f.code), args, f->u.f.env);
        x = progn(cdr(f->u.f.code), env);
    }
    depth--;
    return result;
}

/* ---- builtins ---- */

static int32_t int_arg(obj args, int k)
{
    while (k-- > 0 && is(args, CONS)) args = cdr(args);
    if (is(args, CONS) && is(car(args), NUM)) return car(args)->u.num;
    oops("number expected");
    return 1;
}

static obj cons_arg(obj args)
{
    if (length(args) == 1 && is(car(args), CONS)) return car(args);
    oops("pair expected");
    return NULL;
}

static obj p_add(obj a) { int32_t s = 0; for (; a != nil; a = cdr(a)) s += int_arg(a, 0); return number(s); }
static obj p_mul(obj a) { int32_t s = 1; for (; a != nil; a = cdr(a)) s *= int_arg(a, 0); return number(s); }
static obj p_sub(obj a)
{
    int32_t s = int_arg(a, 0);
    if (length(a) == 1) return number(-s);
    while (is(a, CONS) && (a = cdr(a)) != nil) s -= int_arg(a, 0);
    return number(s);
}
static obj p_mod(obj a)
{
    int32_t d = int_arg(a, 1);
    return d ? number(int_arg(a, 0) % d) : oops("division by zero");
}
static obj p_lt(obj a)   { return int_arg(a, 0) < int_arg(a, 1) ? yes : no; }
static obj p_eq(obj a)
{
    if (length(a) != 2) return oops("eq? takes two arguments");
    obj x = car(a), y = car(cdr(a));
    return x == y || (is(x, NUM) && is(y, NUM) && x->u.num == y->u.num) ? yes : no;
}
static obj p_cons(obj a) { return length(a) == 2 ? cons(car(a), car(cdr(a))) : oops("cons takes two arguments"); }
static obj p_car(obj a)  { obj p = cons_arg(a); return p ? car(p) : nil; }
static obj p_cdr(obj a)  { obj p = cons_arg(a); return p ? cdr(p) : nil; }
static obj p_null(obj a) { return length(a) == 1 && car(a) == nil ? yes : no; }
static obj p_list(obj a) { return a; }

static const struct { const char *name; prim fn; } prims[] = {
    { "+", p_add }, { "-", p_sub }, { "*", p_mul }, { "mod", p_mod }, { "<", p_lt },
    { "eq?", p_eq }, { "=", p_eq }, { "cons", p_cons }, { "car", p_car }, { "cdr", p_cdr },
    { "null?", p_null }, { "list", p_list }
};

static void boot(void)
{
    hp = np = outn = 0;
    trouble = NULL;
    symbols = nil;
    global = cons(cons(nil, nil), nil);
    s_quote = sym("quote");   s_if = sym("if");         s_define = sym("define");
    s_set = sym("set!");      s_lambda = sym("lambda"); s_let = sym("let");
    s_begin = sym("begin");   s_cond = sym("cond");     s_else = sym("else");
    for (size_t i = 0; i < sizeof prims / sizeof *prims; i++) {
        obj p = cell(PRIM);
        p->u.fn = prims[i].fn;
        define(sym(prims[i].name), p, global);
    }
}

/* evaluates all forms of a program, prints the value of the last one */
static const char *run(const char *text)
{
    obj v = nil;
    boot();
    in = text;
    for (skip(); *in && !trouble; skip()) v = eval(read(), global);
    if (trouble) puts_(trouble); else print(v);
    out[outn] = '\0';
    return out;
}

/* ---- examples ---- */

#define LIB "(define (map f l) (if (null? l) '() (cons (f (car l)) (map f (cdr l)))))" \
            "(define (fold f a l) (if (null? l) a (fold f (f a (car l)) (cdr l))))"     \
            "(define (iota a b) (if (< a b) (cons a (iota (+ a 1) b)) '()))"

static const struct { const char *text, *want; } examples[] = {
    { "(define (fact n) (if (< n 2) 1 (* n (fact (- n 1))))) (fact 12)", "479001600" },
    { LIB "(map (lambda (x) (* x x)) (iota 0 8))", "(0 1 4 9 16 25 36 49)" },
    { LIB "(fold (lambda (a x) (cons x a)) '() '(a (b c) 3))", "(3 (b c) a)" },
    { "(define (counter) (let ((n 0)) (lambda () (set! n (+ n 1)) n)))"
      "(define a (counter)) (define b (counter)) (a) (a) (b) (list (a) (b))", "(3 2)" },
    { "(define (loop i s) (if (= i 0) s (loop (- i 1) (+ s i)))) (loop 2000 0) ; tail call",
      "2001000" },
    { "(define (gcd a b) (cond ((= b 0) a) (else (gcd b (mod a b))))) (gcd 3024 1320)", "24" },
    { "((lambda (x . rest) (cons rest x)) 1 2 3)", "((2 3) . 1)" },
    { "(define (f n) (+ 1 (f n))) (f 0)", "recursion too deep" },
    { "(car 5)", "pair expected" },
    { "(list 1 (undefined 2))", "unbound variable" },
    { "(cons 1 (cons 2 3", "unexpected end" },
};

int main(void)
{
    uint32_t h = 5381;
    size_t used = 0;

    for (size_t i = 0; i < sizeof examples / sizeof *examples; i++) {
        const char *got = run(examples[i].text), *want = examples[i].want;
        size_t k = 0;
        while (got[k] && got[k] == want[k]) { h = h * 33 + (unsigned char)got[k]; k++; }
        if (got[k] != want[k]) return 1 + (int)i;
        used += hp;
    }
    return (int)((h ^ h >> 15) % 200 + used % 41 + 13);
}
