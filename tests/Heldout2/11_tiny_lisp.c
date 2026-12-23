/* A very small Lisp: reader, evaluator with lexical closures, mark & sweep. */

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct Obj Obj;
typedef Obj *(*Primitive)(Obj *args);
typedef enum { T_FREE, T_INT, T_SYMBOL, T_CONS, T_PRIM, T_LAMBDA, T_SPECIAL } Type;
struct Obj {
    uint8_t type, mark;
    union {
        int32_t num;
        char name[12];
        struct { Obj *car, *cdr, *env; } c;     /* lambda: parameters, body, scope */
        Primitive prim;
        Obj *next_free;
    } u;
};

enum { HEAP_SIZE = 1800, ROOTS_MAX = 1200 };
static Obj heap[HEAP_SIZE];
static Obj *free_list;
static Obj *roots[ROOTS_MAX];           /* shadow stack for the collector */
static int root_top;
static Obj *symbols, *global_env;
static Obj nil_obj = { T_SPECIAL, 1, { 0 } };
static Obj true_obj = { T_SPECIAL, 1, { 0 } };
#define NIL  (&nil_obj)
#define TRUE (&true_obj)

static const char *error_message;
static const char *src;                 /* reader position */
static int gc_runs, gc_freed;

static Obj *sym_quote, *sym_if, *sym_lambda, *sym_define;

#define car(o) ((o)->u.c.car)
#define cdr(o) ((o)->u.c.cdr)
#define is_cons(o) ((o)->type == T_CONS)
#define RESTORE(n) (root_top = (n))
static Obj *fail(const char *msg)
{
    if (!error_message)
        error_message = msg;
    return NIL;
}

static Obj *PUSH(Obj *o)
{
    if (root_top == ROOTS_MAX)
        return fail("stack overflow");
    return roots[root_top++] = o;
}

static void mark(Obj *o)
{
    while (!o->mark) {
        o->mark = 1;
        if (o->type == T_CONS || o->type == T_LAMBDA) {
            mark(car(o));
            mark(o->u.c.env);
            o = cdr(o);
        }
    }
}

static void collect(void)
{
    gc_runs++;
    mark(symbols);
    mark(global_env);
    for (int i = 0; i < root_top; i++)
        mark(roots[i]);
    free_list = NULL;
    for (int i = HEAP_SIZE; i-- > 0; ) {
        Obj *o = &heap[i];
        if (!o->mark) {
            gc_freed += o->type != T_FREE;
            o->type = T_FREE;
            o->u.next_free = free_list;
            free_list = o;
        }
        o->mark = 0;
    }
}

static Obj *alloc(Type type)
{
    if (!free_list)
        collect();
    if (!free_list) {                   /* the program is over; hand out a dummy */
        static Obj scratch;
        fail("out of memory");
        return &scratch;
    }
    Obj *o = free_list;
    free_list = o->u.next_free;
    o->type = (uint8_t)type;
    return o;
}

static Obj *cell(Type type, Obj *a, Obj *d, Obj *env)
{
    int top = root_top;
    PUSH(a);
    PUSH(d);
    PUSH(env);
    Obj *o = alloc(type);
    RESTORE(top);
    car(o) = a;
    cdr(o) = d;
    o->u.c.env = env;
    return o;
}

static Obj *cons(Obj *a, Obj *d) { return cell(T_CONS, a, d, NIL); }

static Obj *number(int32_t n)
{
    Obj *o = alloc(T_INT);
    o->u.num = n;
    return o;
}

static bool same_name(const char *a, const char *b, size_t n)
{
    for (; n > 0 && *a == *b; n--)
        a++, b++;
    return n == 0 && *a == '\0';
}

static Obj *intern(const char *s, size_t n)
{
    for (Obj *l = symbols; l != NIL; l = cdr(l))
        if (same_name(car(l)->u.name, s, n))
            return car(l);
    if (n >= sizeof symbols->u.name)
        return fail("symbol too long");
    Obj *o = alloc(T_SYMBOL);
    for (size_t i = 0; i < n; i++)
        o->u.name[i] = s[i];
    o->u.name[n] = '\0';
    Obj *extended = cons(o, symbols);
    return error_message ? NIL : car(symbols = extended);
}

static void skip_blank(void)
{
    for (bool comment = false; *src; src++) {
        if (*src == ';')
            comment = true;
        else if (*src == '\n')
            comment = false;
        else if (!comment && *src != ' ' && *src != '\t')
            return;
    }
}

static Obj *read_expr(void);
static Obj *read_list(void)
{
    skip_blank();
    if (*src == ')')
        return src++, NIL;
    if (*src == '\0')
        return fail("unexpected end of input");
    int top = root_top;
    Obj *head = PUSH(read_expr());
    Obj *list = error_message ? NIL : cons(head, PUSH(read_list()));
    RESTORE(top);
    return list;
}

static Obj *read_expr(void)
{
    skip_blank();
    if (*src == '(')
        return src++, read_list();
    if (*src == '\'')
        return src++, cons(sym_quote, cons(read_expr(), NIL));
    const char *start = src, *p = src;
    while (*src && *src != ' ' && *src != '\n' && *src != '\t' && *src != '(' && *src != ')')
        src++;
    int32_t n = 0;
    bool neg = *p == '-' && src - p > 1;
    p += neg;
    while (p < src && *p >= '0' && *p <= '9' && n < 100000000)
        n = n * 10 + (*p++ - '0');
    if (p == src && p > start)
        return number(neg ? -n : n);
    if (src == start)
        return fail("unexpected character");
    return intern(start, (size_t)(src - start));
}

static Obj *lookup(Obj *sym, Obj *env)
{
    for (int pass = 0; pass < 2; pass++)
        for (Obj *e = pass ? global_env : env; e != NIL; e = cdr(e))
            if (car(car(e)) == sym)
                return cdr(car(e));
    return fail("unbound symbol");
}

static Obj *eval(Obj *x, Obj *env);
static Obj *eval_list(Obj *l, Obj *env)
{
    if (!is_cons(l) || error_message)
        return NIL;
    int top = root_top;
    Obj *head = PUSH(eval(car(l), env));
    Obj *r = cons(head, PUSH(eval_list(cdr(l), env)));
    RESTORE(top);
    return r;
}

static Obj *bind(Obj *params, Obj *args, Obj *env)
{
    int top = root_top;
    for (; is_cons(params); params = cdr(params), args = cdr(args)) {
        if (!is_cons(args))
            return fail("too few arguments");
        env = cons(PUSH(cons(car(params), car(args))), PUSH(env));
        RESTORE(top);
        PUSH(env);
    }
    RESTORE(top);
    return env;
}

static Obj *eval_loop(Obj *x, Obj *env)         /* tail calls loop here */
{
    for (int top = root_top; !error_message; RESTORE(top)) {
        PUSH(x);
        PUSH(env);
        if (x->type == T_SYMBOL)
            return lookup(x, env);
        if (!is_cons(x))
            return x;

        Obj *op = car(x), *rest = cdr(x);
        if (op == sym_quote)
            return car(rest);
        if (op == sym_lambda)
            return cell(T_LAMBDA, car(rest), cdr(rest), env);
        if (op == sym_define) {
            Obj *v = PUSH(eval(car(cdr(rest)), env));
            Obj *extended = cons(PUSH(cons(car(rest), v)), global_env);
            if (!error_message)
                global_env = extended;
            return v;
        }
        if (op == sym_if) {
            Obj *branches = cdr(rest);
            if (eval(car(rest), env) == NIL)
                branches = cdr(branches);
            if (!is_cons(branches))
                return NIL;
            x = car(branches);
            continue;
        }
        /* application */
        Obj *f = PUSH(eval(op, env));
        Obj *args = PUSH(eval_list(rest, env));
        if (error_message)
            return NIL;
        if (f->type == T_PRIM)
            return f->u.prim(args);
        if (f->type != T_LAMBDA)
            return fail("not a function");
        env = PUSH(bind(car(f), args, f->u.c.env));
        rest = cdr(f);
        if (!is_cons(rest))
            return NIL;
        for (; is_cons(cdr(rest)); rest = cdr(rest))
            eval(car(rest), env);
        x = car(rest);
    }
    return NIL;
}

static Obj *eval(Obj *x, Obj *env)
{
    int top = root_top;
    Obj *r = eval_loop(x, env);
    RESTORE(top);
    return error_message ? NIL : r;
}

static int32_t arg(Obj **args)
{
    Obj *a = is_cons(*args) ? car(*args) : NIL;
    if (a->type != T_INT)
        return fail("number expected"), 1;
    *args = cdr(*args);
    return a->u.num;
}

#define ARITH(fname, expr)                              \
    static Obj *fname(Obj *l)                           \
    {                                                   \
        int32_t a = arg(&l), b = arg(&l);               \
        return expr;                                    \
    }
ARITH(p_add, number((int32_t)(((int64_t)a + b) % 1000000007)))
ARITH(p_sub, number((int32_t)(((int64_t)a - b) % 1000000007)))
ARITH(p_mul, number((int32_t)((int64_t)a * b % 1000000007)))
ARITH(p_div, b == 0 ? fail("division by zero") : number(a / b))
ARITH(p_rem, b == 0 ? fail("division by zero") : number(a % b))
ARITH(p_less, a < b ? TRUE : NIL)
ARITH(p_eq, a == b ? TRUE : NIL)

static Obj *p_cons(Obj *l) { return is_cons(l) && is_cons(cdr(l)) ? cons(car(l), car(cdr(l))) : fail("arity"); }
static Obj *p_car(Obj *l) { return is_cons(l) && is_cons(car(l)) ? car(car(l)) : fail("list expected"); }
static Obj *p_cdr(Obj *l) { return is_cons(l) && is_cons(car(l)) ? cdr(car(l)) : fail("list expected"); }

static Obj *symbol(const char *s)
{
    size_t n = 0;
    while (s[n]) n++;
    return intern(s, n);
}

static void define(const char *name, Obj *value)
{
    global_env = cons(cons(symbol(name), value), global_env);
}

static void init(void)
{
    static const struct { const char *name; Primitive fn; } prims[] = {
        { "+", p_add }, { "-", p_sub }, { "*", p_mul }, { "/", p_div }, { "rem", p_rem },
        { "<", p_less }, { "=", p_eq }, { "cons", p_cons }, { "car", p_car }, { "cdr", p_cdr },
    };
    symbols = global_env = NIL;
    collect();
    sym_quote = symbol("quote");
    sym_if = symbol("if");
    sym_lambda = symbol("lambda");
    sym_define = symbol("define");
    for (size_t i = 0; i < sizeof prims / sizeof prims[0]; i++) {
        Obj *o = alloc(T_PRIM);
        o->u.prim = prims[i].fn;
        define(prims[i].name, o);
    }
    define("t", TRUE);
    define("nil", NIL);
}

static int32_t run(const char *text)
{
    Obj *r = NIL;
    error_message = NULL;
    for (src = text, skip_blank(); *src && !error_message; skip_blank()) {
        root_top = 0;
        r = eval(PUSH(read_expr()), NIL);
    }
    return !error_message && r->type == T_INT ? r->u.num : -1;
}

static const char library[] =
    "(define map (lambda (f l) (if l (cons (f (car l)) (map f (cdr l))))))\n"
    "(define fold (lambda (f a l) (if l (fold f (f a (car l)) (cdr l)) a)))\n"
    "(define range (lambda (a b) (if (< a b) (cons a (range (+ a 1) b)) nil)))\n"
    "(define filter (lambda (p l) (if l\n"
    "  (if (p (car l)) (cons (car l) (filter p (cdr l))) (filter p (cdr l))))))\n"
    "(define append (lambda (a b) (if a (cons (car a) (append (cdr a) b)) b)))\n"
    "(define qsort (lambda (l) (if l ((lambda (p r)\n"
    "  (append (qsort (filter (lambda (x) (< x p)) r))\n"
    "          (cons p (qsort (filter (lambda (x) (if (< x p) nil t)) r))))) (car l) (cdr l)))))\n";

int main(void)
{
    static const struct { const char *text; int32_t want; } tests[] = {
        { "(define fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1)))))) (fact 10)", 3628800 },
        { "(define fib (lambda (n) (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))) (fib 15)", 610 },
        { "; tail call\n(define loop (lambda (n a) (if (= n 0) a (loop (- n 1) (+ a n))))) (loop 5000 0)", 12502500 },
        { "(fold + 0 (map (lambda (x) (* x x)) (range 0 20)))", 2470 },
        { "(define adder (lambda (n) (lambda (x) (+ x n)))) ((adder 40) 2)", 42 },
        { "(fold (lambda (a x) (rem (+ (* a 31) x) 65521)) 7 (qsort '(5 -3 9 1 1 12 0 7 -8 3)))", 41269 },
        { "((lambda (x y) (define z (* x y)) (+ z 1)) 3 4)", 13 },
        { "(car 5)", -1 }, { "(1 2)", -1 }, { "(foo)", -1 }, { "(+ 1", -1 }, { "(/ 4 0)", -1 },
        { "(define grow (lambda (l) (grow (cons 1 l)))) (grow nil)", -1 },
        { "(- 100 58)", 42 },
    };
    uint32_t h = 0;
    int passed = 0, n = (int)(sizeof tests / sizeof tests[0]);

    init();
    run(library);
    for (int i = 0; i < n; i++) {
        int32_t got = run(tests[i].text);
        passed += got == tests[i].want;
        h = h * 101 + (uint32_t)got + (error_message ? (unsigned char)error_message[0] : 0);
    }
    if (passed != n || gc_runs < 5)
        return passed + 1;
    return 20 + (int)((h + (uint32_t)gc_runs * 7 + (uint32_t)gc_freed) % 230);
}
