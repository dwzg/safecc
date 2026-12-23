/*
 * Loan servicing in integer cents: annuity schedule with round-half-even
 * interest, posted into a double-entry ledger whose books must balance.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

typedef int64_t Money;              /* cents */
typedef int32_t RatePpm;            /* parts per million per year */

typedef enum MoneyStatus { MONEY_OK, MONEY_OVERFLOW, MONEY_SYNTAX } MoneyStatus;

/* ----- money arithmetic ------------------------------------------------ */

/* n / d, d > 0, ties to the even quotient */
static int64_t DivRoundHalfEven(int64_t n, int64_t d)
{
    int64_t q = n / d, r = n % d;
    int64_t twice = (r < 0 ? -r : r) * 2;

    if (twice > d || (twice == d && (q & 1) != 0))
        q += n < 0 ? -1 : 1;
    return q;
}

static bool MoneyAdd(Money a, Money b, Money *sum)
{
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b))
        return false;
    *sum = a + b;
    return true;
}

/* Interest for `days` on `principal`, actual/365. */
static Money Interest(Money principal, RatePpm rate, int days)
{
    /* principal is limited to 10^10 cents, so the product fits */
    return DivRoundHalfEven(principal * rate / 100 * days, (int64_t)365 * 10000);
}

/* Accepts "1,234.56", "-0.05", "12". */
static MoneyStatus MoneyParse(const char *s, Money *out)
{
    bool neg = false, any = false;
    int64_t v = 0;
    int decimals = -1;

    if (*s == '-') {
        neg = true;
        s++;
    }
    for (; *s; s++) {
        if (*s == ',' && decimals < 0 && any)
            continue;
        if (*s == '.' && decimals < 0) {
            decimals = 0;
            continue;
        }
        if (*s < '0' || *s > '9' || decimals == 2)
            return MONEY_SYNTAX;
        if (v > (INT64_MAX - 9) / 10)
            return MONEY_OVERFLOW;
        v = v * 10 + (*s - '0');
        any = true;
        if (decimals >= 0)
            decimals++;
    }
    if (!any || decimals == 0)
        return MONEY_SYNTAX;
    for (int k = decimals < 0 ? 0 : decimals; k < 2; k++) {
        if (v > INT64_MAX / 10)
            return MONEY_OVERFLOW;
        v *= 10;
    }
    *out = neg ? -v : v;
    return MONEY_OK;
}

/* Formats with thousands separators; returns the length. */
static int MoneyFormat(Money m, char *buf, int cap)
{
    char tmp[40];
    int n = 0, digits = 0, len = 0;
    uint64_t u = m < 0 ? 0u - (uint64_t)m : (uint64_t)m;

    do {
        if (digits == 2)
            tmp[n++] = '.';
        else if (digits > 2 && (digits - 2) % 3 == 0)
            tmp[n++] = ',';
        tmp[n++] = (char)('0' + (int)(u % 10));
        u /= 10;
        digits++;
    } while (u != 0 || digits < 3);
    if (m < 0)
        tmp[n++] = '-';
    while (n > 0 && len + 1 < cap)
        buf[len++] = tmp[--n];
    buf[len] = '\0';
    return len;
}

/* ----- ledger ------------------------------------------------------------ */

enum Account { ACC_CASH, ACC_LOANS, ACC_INTEREST_INCOME, ACC_FEES, ACC_SUSPENSE, ACC_COUNT };

typedef struct Posting {
    int32_t entry;                  /* postings with the same entry balance */
    uint8_t account;
    Money   amount;                 /* debit > 0, credit < 0 */
} Posting;

typedef struct Ledger {
    Posting rows[512];
    int     count;
    int32_t entries;
    Money   balance[ACC_COUNT];
} Ledger;

typedef struct Line { enum Account account; Money amount; } Line;

/* All or nothing: refuses entries that do not balance. */
static bool LedgerPost(Ledger *l, const Line *lines, int n)
{
    Money sum = 0, balances[ACC_COUNT];

    if (l->count + n > (int)(sizeof l->rows / sizeof l->rows[0]))
        return false;
    for (int i = 0; i < ACC_COUNT; i++)
        balances[i] = l->balance[i];
    for (int i = 0; i < n; i++) {
        if (!MoneyAdd(sum, lines[i].amount, &sum))
            return false;
        if (!MoneyAdd(balances[lines[i].account], lines[i].amount, &balances[lines[i].account]))
            return false;
    }
    if (sum != 0)
        return false;
    l->entries++;
    for (int i = 0; i < n; i++) {
        if (lines[i].amount != 0)
            l->rows[l->count++] = (Posting){ l->entries, (uint8_t)lines[i].account, lines[i].amount };
    }
    for (int i = 0; i < ACC_COUNT; i++)
        l->balance[i] = balances[i];
    return true;
}

static Money LedgerRecompute(const Ledger *l, enum Account a)
{
    Money sum = 0;
    for (int i = 0; i < l->count; i++)
        if (l->rows[i].account == a)
            sum += l->rows[i].amount;
    return sum;
}

/* ----- loan ----------------------------------------------------------------- */

typedef struct Loan {
    Money   principal;
    RatePpm rate;
    int     months;
    int     first_month;            /* 0 = January; non-leap calendar */
    Money   payment;
} Loan;

static int DaysInMonth(int m)
{
    static const uint8_t days[12] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    return days[m % 12];
}

/* Balance after paying `payment` every month; may go below zero. */
static Money Residual(const Loan *loan, Money payment)
{
    Money p = loan->principal;
    for (int i = 0; i < loan->months; i++) {
        p += Interest(p, loan->rate, DaysInMonth(loan->first_month + i));
        p -= payment;
        if (p <= 0)
            return p - (Money)(loan->months - 1 - i) * payment;
    }
    return p;
}

/* Smallest level payment that retires the loan on time, by bisection. */
static Money LevelPayment(const Loan *loan)
{
    Money lo = 0, hi = loan->principal * 2;
    while (hi - lo > 1) {
        Money mid = lo + (hi - lo) / 2;
        if (Residual(loan, mid) <= 0)
            hi = mid;
        else
            lo = mid;
    }
    return hi;
}

typedef struct Totals { Money interest, principal, fees; int payments; } Totals;

/* Services the loan; every `late_every`-th instalment attracts a fee. */
static bool ServiceLoan(Ledger *books, Loan *loan, int late_every, Money late_fee, Totals *t)
{
    Money open = loan->principal;

    *t = (Totals){ 0, 0, 0, 0 };
    loan->payment = LevelPayment(loan);
    if (!LedgerPost(books, (Line[]){ { ACC_LOANS, open }, { ACC_CASH, -open } }, 2))
        return false;
    for (int i = 0; open > 0; i++) {
        Money interest = Interest(open, loan->rate, DaysInMonth(loan->first_month + i));
        Money due = open + interest < loan->payment ? open + interest : loan->payment;
        Money fee = late_every != 0 && i % late_every == late_every - 1 ? late_fee : 0;
        const Line entry[] = {
            { ACC_CASH, due + fee },
            { ACC_INTEREST_INCOME, -interest },
            { ACC_FEES, -fee },
            { ACC_LOANS, -(due - interest) },
        };
        if (!LedgerPost(books, entry, 4))
            return false;
        open -= due - interest;
        t->interest += interest;
        t->principal += due - interest;
        t->fees += fee;
        t->payments++;
    }
    return true;
}

static uint32_t HashText(uint32_t h, const char *s)
{
    for (; *s; s++)
        h = (h ^ (uint32_t)(unsigned char)*s) * 16777619u;
    return h;
}

static bool TextIs(const char *a, const char *b)
{
    while (*a && *a == *b) {
        a++;
        b++;
    }
    return *a == *b;
}

int main(void)
{
    static const struct { const char *in; MoneyStatus st; const char *out; } texts[] = {
        { "1,234.56", MONEY_OK, "1,234.56" }, { "-0.05", MONEY_OK, "-0.05" },
        { "1000000", MONEY_OK, "1,000,000.00" }, { "7.5", MONEY_OK, "7.50" },
        { "1.234", MONEY_SYNTAX, NULL }, { "", MONEY_SYNTAX, NULL }, { "12a", MONEY_SYNTAX, NULL },
        { "5.", MONEY_SYNTAX, NULL }, { "92,233,720,368,547,758.07", MONEY_OVERFLOW, NULL },
        { "9223372036854775", MONEY_OK, "9,223,372,036,854,775.00" },
    };
    static const struct { int64_t n, d, q; } rounding[] = {
        { 5, 2, 2 }, { 7, 2, 4 }, { -5, 2, -2 }, { -7, 2, -4 }, { 29, 10, 3 }, { -24, 10, -2 }, { 25, 10, 2 },
    };
    static Loan loans[] = {
        { 25000000, 39000, 120, 2, 0 },
        { 1200000, 85000, 36, 7, 0 },
        { 50000, 0, 5, 0, 0 },
    };
    static Ledger books;
    char buf[40];
    uint32_t h = 2166136261u;
    Money cash = 0;

    for (size_t i = 0; i < sizeof texts / sizeof texts[0]; i++) {
        Money m = 0;
        if (MoneyParse(texts[i].in, &m) != texts[i].st)
            return 1;
        if (texts[i].st == MONEY_OK) {
            MoneyFormat(m, buf, (int)sizeof buf);
            if (!TextIs(buf, texts[i].out))
                return 2;
        }
    }
    for (size_t i = 0; i < sizeof rounding / sizeof rounding[0]; i++)
        if (DivRoundHalfEven(rounding[i].n, rounding[i].d) != rounding[i].q)
            return 3;

    /* refused: unbalanced, and overflowing */
    if (LedgerPost(&books, (Line[]){ { ACC_CASH, 100 }, { ACC_SUSPENSE, -99 } }, 2)
        || LedgerPost(&books, (Line[]){ { ACC_CASH, INT64_MAX }, { ACC_CASH, 1 }, { ACC_CASH, INT64_MIN } }, 3)
        || books.count != 0)
        return 4;

    for (int i = 0; i < 3; i++) {
        Totals t;
        if (!ServiceLoan(&books, &loans[i], i == 1 ? 5 : 0, 2550, &t))
            return 5;
        if (t.principal != loans[i].principal || t.payments != loans[i].months
            || books.balance[ACC_LOANS] != 0)
            return 6;
        cash += t.interest + t.fees;
        MoneyFormat(loans[i].payment, buf, (int)sizeof buf);
        h = HashText(h, buf);
        MoneyFormat(t.interest, buf, (int)sizeof buf);
        h = HashText(h, buf);
    }
    Money trial = 0;
    for (int a = 0; a < ACC_COUNT; a++) {
        if (LedgerRecompute(&books, (enum Account)a) != books.balance[a])
            return 7;
        trial += books.balance[a];
        MoneyFormat(books.balance[a], buf, (int)sizeof buf);
        h = HashText(h, buf);
    }
    if (trial != 0 || books.balance[ACC_CASH] != cash || loans[2].payment != 10000)
        return 8;
    h = (h ^ (uint32_t)books.count) * 16777619u;
    return 9 + (int)((h ^ h >> 16) % 241u);
}
