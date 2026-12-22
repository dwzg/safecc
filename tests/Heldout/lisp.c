/* A tiny Lisp: reader and evaluator over tagged-union cells from a fixed
 * pool.  Supports quote, if, define, lambda with lexical scope, and a few
 * integer and list primitives. */
#include <stdbool.h>
#include <stddef.h>

enum tag { NIL, INT, SYM, CONS, PRIM, LAMBDA };

typedef struct cell cell;
typedef cell *(*prim_fn)(cell *args);

struct cell {
    enum tag tag;
    union {
        long num;
        char name[8];
        prim_fn prim;
        struct { cell *car, *cdr; };
        struct { cell *params, *body, *env; } fn;
    };
};

#define NCELLS 8000
static cell pool[NCELLS], spare;
static int used;
static cell nil_cell = { .tag = NIL };
#define nil (&nil_cell)

static cell *symbols = nil, *globals = nil;
static const char *src;
static bool failed;
static cell *error(void) { failed = true; return nil; }

static cell *make(cell contents)
{
    cell *c = used < NCELLS ? &pool[used++] : (error(), &spare);
    *c = contents;
    return c;
}

static cell *mkint(long n) { return make((cell){ .tag = INT, .num = n }); }
static cell *cons(cell *a, cell *d)
{
    return make((cell){ .tag = CONS, .car = a, .cdr = d });
}

static cell *car(cell *c) { return c->tag == CONS ? c->car : error(); }
static cell *cdr(cell *c) { return c->tag == CONS ? c->cdr : error(); }
static cell *cadr(cell *c) { return car(cdr(c)); }
static long num(cell *c) { return c->tag == INT ? c->num : (error(), 0); }

static bool streq(const char *a, const char *b)
{
    while (*a && *a == *b)
        a++, b++;
    return *a == *b;
}

static cell *intern(const char *name)
{
    for (cell *l = symbols; l != nil; l = l->cdr)
        if (streq(l->car->name, name))
            return l->car;
    cell *c = make((cell){ .tag = SYM });
    for (int i = 0; (c->name[i] = name[i]) != '\0'; i++)
        ;
    symbols = cons(c, symbols);
    return c;
}

static char peek(void)
{
    while (*src == ' ' || *src == '\n')
        src++;
    return *src;
}

static cell *read(void)
{
    char c = peek(), name[8];
    int len = 0;
    long n = 0;
    bool number = true;

    if (c == '(') {
        cell *list = nil, **tail = &list;
        for (src++; (c = peek()) != ')' && c != '\0'; tail = &(*tail)->cdr)
            *tail = cons(read(), nil);
        return *src ? (src++, list) : error();
    }
    if (c == '\'') {
        src++;
        cell *quoted = read();
        return cons(intern("quote"), cons(quoted, nil));
    }
    while ((c = *src) != '\0' && c != ' ' && c != '\n' && c != '(' && c != ')') {
        if (len == 7)
            return error();
        name[len++] = c;
        number = number && c >= '0' && c <= '9';
        if (number)
            n = n * 10 + (c - '0');
        src++;
    }
    name[len] = '\0';
    return len == 0 ? error() : number ? mkint(n) : intern(name);
}

static cell *lookup(cell *sym, cell *env)
{
    for (int pass = 0; pass < 2; pass++, env = globals)
        for (; env != nil; env = env->cdr)
            if (env->car->car == sym)
                return env->car->cdr;
    return error();
}

static cell *eval(cell *x, cell *env)
{
    while (!failed) {
        if (x->tag == SYM)
            return lookup(x, env);
        if (x->tag != CONS)
            return x;

        cell *op = x->car, *rest = x->cdr;
        const char *form = op->tag == SYM ? op->name : "";
        if (streq(form, "quote"))
            return car(rest);
        if (streq(form, "if")) {
            bool taken = eval(car(rest), env)->tag != NIL;
            x = taken ? cadr(rest) : cadr(cdr(rest));
            continue;
        }
        if (streq(form, "define")) {
            cell *v = eval(cadr(rest), env);
            globals = cons(cons(car(rest), v), globals);
            return v;
        }
        if (streq(form, "lambda"))
            return make((cell){ .tag = LAMBDA, .fn = { car(rest), cadr(rest), env } });

        cell *f = eval(op, env), *args = nil, **tail = &args;
        for (; rest->tag == CONS; rest = rest->cdr, tail = &(*tail)->cdr)
            *tail = cons(eval(rest->car, env), nil);
        if (f->tag == PRIM)
            return f->prim(args);
        if (f->tag != LAMBDA)
            return error();
        env = f->fn.env;
        for (cell *p = f->fn.params; p->tag == CONS; p = p->cdr, args = cdr(args))
            env = cons(cons(p->car, car(args)), env);
        x = f->fn.body;             /* tail call */
    }
    return nil;
}

static cell *truth(bool b) { return b ? intern("t") : nil; }
static cell *p_add(cell *a) { return mkint(num(car(a)) + num(cadr(a))); }
static cell *p_sub(cell *a) { return mkint(num(car(a)) - num(cadr(a))); }
static cell *p_mul(cell *a) { return mkint(num(car(a)) * num(cadr(a))); }
static cell *p_less(cell *a) { return truth(num(car(a)) < num(cadr(a))); }
static cell *p_cons(cell *a) { return cons(car(a), cadr(a)); }
static cell *p_car(cell *a) { return car(car(a)); }
static cell *p_cdr(cell *a) { return cdr(car(a)); }
static cell *p_null(cell *a) { return truth(car(a)->tag == NIL); }

static const struct { const char *name; prim_fn fn; } prims[] = {
    { "+", p_add }, { "-", p_sub }, { "*", p_mul }, { "<", p_less },
    { "cons", p_cons }, { "car", p_car }, { "cdr", p_cdr }, { "null", p_null },
};

static long run(const char *text)
{
    cell *r = nil;
    failed = false;
    for (src = text; *src && !failed; )
        r = eval(read(), nil);
    return failed ? -1 : num(r);
}

int main(void)
{
    for (size_t i = 0; i < sizeof prims / sizeof prims[0]; i++) {
        cell *p = make((cell){ .tag = PRIM, .prim = prims[i].fn });
        globals = cons(cons(intern(prims[i].name), p), globals);
    }

    if (run("(define fact (lambda (n) (if (< n 2) 1 (* n (fact (- n 1)))))) (fact 10)") != 3628800)
        return 1;
    if (run("(define map (lambda (f l) (if (null l) '() (cons (f (car l)) (map f (cdr l))))))"
            "(define sum (lambda (l a) (if (null l) a (sum (cdr l) (+ a (car l))))))"
            "(define adder (lambda (k) (lambda (x) (+ x k))))"
            "(sum (map (adder 10) '(1 2 3 4)) 0)") != 50)
        return 2;
    if (run("(car 5)") != -1 || run("(+ 1 unknown)") != -1 || run("(+ 1") != -1)
        return 3;
    long v = run("(define loop (lambda (n a) (if (< n 1) a (loop (- n 1) (+ a n))))) (loop 100 0)");
    return v == 5050 ? (int)((v + used) % 120) + 5 : 4;
}
