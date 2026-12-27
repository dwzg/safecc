/* DPLL with unit propagation and pure literal elimination.
   Literals are +v and -v, clauses end with 0, formulas with a second 0. */
#include <stdbool.h>

#define MAXVAR 40
#define MAXLIT 2048

typedef enum { UNDEF, TRUE, FALSE } Value;

static int cnf[MAXLIT];
static int len, nvars;
static long decisions, propagations;

static Value lit_value(const Value *a, int lit)
{
    Value v = a[lit < 0 ? -lit : lit];
    return v == UNDEF ? UNDEF : (v == TRUE) == (lit > 0) ? TRUE : FALSE;
}

static void assign(Value *a, int lit) { if (lit > 0) a[lit] = TRUE; else a[-lit] = FALSE; }

/* one pass over all clauses; false on a conflict, *open counts unsatisfied ones */
static bool propagate(Value *a, bool *changed, int *open, int *polarity)
{
    *changed = false;
    *open = 0;
    for (int v = 1; v <= nvars; v++) polarity[v] = 0;
    for (int start = 0, i; start < len; start = i + 1) {
        int unit = 0, free_lits = 0;
        bool sat = false;
        for (i = start; cnf[i]; i++) {
            Value v = lit_value(a, cnf[i]);
            if (v == TRUE) sat = true;
            if (v == UNDEF) { unit = cnf[i]; free_lits++; }
        }
        if (sat) continue;
        if (free_lits == 0) return false;
        if (free_lits == 1) { assign(a, unit); propagations++; *changed = true; continue; }
        ++*open;
        for (int k = start; k < i; k++)
            if (lit_value(a, cnf[k]) == UNDEF) polarity[cnf[k] < 0 ? -cnf[k] : cnf[k]] |= cnf[k] > 0 ? 1 : 2;
    }
    return true;
}

static bool dpll(Value *a)
{
    int polarity[MAXVAR + 1], open, branch = 0;
    bool changed;

    do {
        if (!propagate(a, &changed, &open, polarity)) return false;
        if (!changed)
            for (int v = 1; v <= nvars; v++)
                if (a[v] == UNDEF && (polarity[v] == 1 || polarity[v] == 2)) {
                    a[v] = polarity[v] == 1 ? TRUE : FALSE;
                    changed = true;
                }
    } while (changed);
    if (open == 0) return true;

    for (int v = nvars; v > 0; v--) if (a[v] == UNDEF && polarity[v]) branch = v;
    for (int sign = 1; sign >= -1; sign -= 2) {
        Value copy[MAXVAR + 1];
        for (int v = 0; v <= nvars; v++) copy[v] = a[v];
        decisions++;
        assign(copy, sign * branch);
        if (dpll(copy)) {
            for (int v = 0; v <= nvars; v++) a[v] = copy[v];
            return true;
        }
    }
    return false;
}

static void begin(int n) { len = 0; nvars = n; }
static void lit(int l) { cnf[len++] = l; }

static int solve(Value *model)
{
    for (int v = 0; v <= nvars; v++) model[v] = UNDEF;
    if (!dpll(model)) return 0;
    for (int i = 0, ok = 0; i < len; i++) {         /* never trust a solver */
        if (cnf[i] == 0) { if (!ok) return -1; ok = 0; }
        else ok |= lit_value(model, cnf[i]) == TRUE;
    }
    return 1;
}

static void pigeonhole(int holes)
{
#define P(i, j) ((i) * holes + (j) + 1)
    begin((holes + 1) * holes);
    for (int i = 0; i <= holes; i++) { for (int j = 0; j < holes; j++) lit(P(i, j)); lit(0); }
    for (int j = 0; j < holes; j++)
        for (int i = 0; i <= holes; i++)
            for (int k = i + 1; k <= holes; k++) { lit(-P(i, j)); lit(-P(k, j)); lit(0); }
}

static void petersen_colouring(int colours)
{
    static const int e[15][2] = { {0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{1,6},{2,7},{3,8},{4,9},
                                  {5,7},{7,9},{9,6},{6,8},{8,5} };
    begin(10 * colours);
    for (int v = 0; v < 10; v++) { for (int c = 1; c <= colours; c++) lit(v * colours + c); lit(0); }
    for (int i = 0; i < 15; i++)
        for (int c = 1; c <= colours; c++) { lit(-(e[i][0] * colours + c)); lit(-(e[i][1] * colours + c)); lit(0); }
}

int main(void)
{
    Value m[MAXVAR + 1];
    int colours = 0;

    pigeonhole(4);
    if (solve(m) != 0) return 1;
    petersen_colouring(2);
    if (solve(m) != 0) return 2;
    petersen_colouring(3);
    if (solve(m) != 1) return 3;
    for (int v = 1; v <= nvars; v++) colours = (colours * 3 + (int)m[v]) % 1009;
    return (int)((decisions * 7 + propagations + colours) % 256);
}
