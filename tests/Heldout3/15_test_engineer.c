/*
 * Unit tests for the calendar module.
 *
 * Structure: 1. mini test framework, 2. module under test, 3. test cases,
 * 4. runner. The exit status is a digest of the passed checks so that CI
 * notices tests that silently disappear.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ------------------------------ 1. framework ----------------------------- */

typedef struct TestContext {
    const char *currentTest;
    const char *firstFailure;
    int firstFailureLine;
    int checks;
    int failures;
    bool abortTest;
} TestContext;

typedef void (*TestFn)(TestContext *tc);

typedef struct TestCase {
    const char *name;
    TestFn fn;
    bool enabled;
} TestCase;

static bool checkImpl(TestContext *tc, bool ok, int line)
{
    tc->checks++;
    if (!ok) {
        if (tc->failures == 0) {
            tc->firstFailure = tc->currentTest;
            tc->firstFailureLine = line;
        }
        tc->failures++;
    }
    return ok;
}

#define EXPECT_TRUE(cond)   ((void)checkImpl(tc, (cond), __LINE__))
#define EXPECT_EQ(a, b)     EXPECT_TRUE((a) == (b))
#define ASSERT_TRUE(cond)                        \
    do {                                         \
        if (!checkImpl(tc, (cond), __LINE__)) {  \
            tc->abortTest = true;                \
            return;                              \
        }                                        \
    } while (0)

#define TEST(name) static void name(TestContext *tc)
#define CASE(name) { #name, name, true }

/* -------------------------- 2. module under test ------------------------- */

typedef struct Date {
    int year;
    int month;
    int day;
} Date;

typedef enum Weekday { MON, TUE, WED, THU, FRI, SAT, SUN } Weekday;

static bool Date_isLeap(int year)
{
    return (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
}

static int Date_daysInMonth(int year, int month)
{
    static const int days[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    if (month < 1 || month > 12) {
        return 0;
    }
    return days[month - 1] + (month == 2 && Date_isLeap(year) ? 1 : 0);
}

static bool Date_isValid(Date d)
{
    return d.year >= 1 && d.day >= 1 && d.day <= Date_daysInMonth(d.year, d.month);
}

/* Days since 0001-01-01, which is day 0. */
static int32_t Date_toOrdinal(Date d)
{
    int32_t y = d.year - 1;
    int32_t n = y * 365 + y / 4 - y / 100 + y / 400;
    for (int m = 1; m < d.month; m++) {
        n += Date_daysInMonth(d.year, m);
    }
    return n + d.day - 1;
}

static Date Date_fromOrdinal(int32_t n)
{
    Date d = {1, 1, 1};
    d.year += 400 * (n / 146097);
    n %= 146097;
    while (n >= (Date_isLeap(d.year) ? 366 : 365)) {
        n -= Date_isLeap(d.year) ? 366 : 365;
        d.year++;
    }
    while (n >= Date_daysInMonth(d.year, d.month)) {
        n -= Date_daysInMonth(d.year, d.month);
        d.month++;
    }
    d.day += n;
    return d;
}

static Weekday Date_weekday(Date d)
{
    return (Weekday)(Date_toOrdinal(d) % 7);
}

static int Date_isoWeek(Date d)
{
    /* The week belongs to the year of its Thursday. */
    int32_t n = Date_toOrdinal(d);
    Date thursday = Date_fromOrdinal(n - n % 7 + THU);
    Date newYear = {thursday.year, 1, 1};
    return (Date_toOrdinal(thursday) - Date_toOrdinal(newYear)) / 7 + 1;
}

/* ------------------------------ 3. test cases ---------------------------- */

TEST(leapYears)
{
    static const struct { int year; bool leap; } table[] = {
        {1900, false}, {1996, true}, {1999, false}, {2000, true},
        {2023, false}, {2024, true}, {2100, false}, {2400, true},
    };
    for (size_t i = 0; i < sizeof table / sizeof table[0]; i++) {
        EXPECT_EQ(Date_isLeap(table[i].year), table[i].leap);
    }
}

TEST(validation)
{
    EXPECT_TRUE(Date_isValid((Date){2024, 2, 29}));
    EXPECT_TRUE(!Date_isValid((Date){2023, 2, 29}));
    EXPECT_TRUE(!Date_isValid((Date){2023, 13, 1}));
    EXPECT_TRUE(!Date_isValid((Date){2023, 0, 1}));
    EXPECT_TRUE(!Date_isValid((Date){2023, 4, 31}));
    EXPECT_TRUE(!Date_isValid((Date){0, 1, 1}));
}

TEST(knownOrdinals)
{
    EXPECT_EQ(Date_toOrdinal((Date){1, 1, 1}), 0);
    EXPECT_EQ(Date_toOrdinal((Date){1970, 1, 1}), 719162);
    EXPECT_EQ(Date_toOrdinal((Date){2000, 3, 1}) - Date_toOrdinal((Date){2000, 2, 28}), 2);
}

TEST(roundTrip)
{
    for (int32_t n = 0; n < 1000000; n += 9973) {
        Date d = Date_fromOrdinal(n);
        ASSERT_TRUE(Date_isValid(d));
        ASSERT_TRUE(Date_toOrdinal(d) == n);
    }
}

TEST(weekdays)
{
    static const struct { Date date; Weekday day; } table[] = {
        {{1969, 7, 20}, SUN}, {{1970, 1, 1}, THU},
        {{2000, 1, 1}, SAT},  {{2024, 2, 29}, THU},
    };
    for (size_t i = 0; i < sizeof table / sizeof table[0]; i++) {
        EXPECT_EQ(Date_weekday(table[i].date), table[i].day);
    }
}

TEST(isoWeeks)
{
    EXPECT_EQ(Date_isoWeek((Date){2021, 1, 3}), 53);
    EXPECT_EQ(Date_isoWeek((Date){2021, 1, 4}), 1);
    EXPECT_EQ(Date_isoWeek((Date){2018, 12, 31}), 1);
    EXPECT_EQ(Date_isoWeek((Date){2024, 7, 1}), 27);
}

/* The framework has to notice failures, otherwise green means nothing. */
TEST(frameworkSelfTest)
{
    TestContext inner = {.currentTest = "inner"};
    checkImpl(&inner, true, 10);
    checkImpl(&inner, false, 11);
    checkImpl(&inner, false, 12);
    EXPECT_EQ(inner.checks, 3);
    EXPECT_EQ(inner.failures, 2);
    EXPECT_EQ(inner.firstFailureLine, 11);
}

/* ------------------------------- 4. runner ------------------------------- */

static const TestCase suite[] = {
    CASE(leapYears),
    CASE(validation),
    CASE(knownOrdinals),
    CASE(roundTrip),
    CASE(weekdays),
    CASE(isoWeeks),
    CASE(frameworkSelfTest),
    {"negativeYears", NULL, false},     /* not specified yet, see ticket */
};

int main(void)
{
    TestContext ctx = {0};
    int run = 0;
    int skipped = 0;
    unsigned digest = 0;

    for (size_t i = 0; i < sizeof suite / sizeof suite[0]; i++) {
        const TestCase *t = &suite[i];
        if (!t->enabled || t->fn == NULL) {
            skipped++;
            continue;
        }
        int before = ctx.checks;
        ctx.currentTest = t->name;
        ctx.abortTest = false;
        t->fn(&ctx);
        run++;
        for (const char *p = t->name; *p != '\0'; p++) {
            digest = digest * 31u + (unsigned char)*p;
        }
        digest += (unsigned)(ctx.checks - before);
    }

    if (ctx.failures > 0) {
        return ctx.failures > 9 ? 9 : ctx.failures;
    }
    return (int)(10u + (digest ^ (digest >> 11)) % 200u) + run + skipped;
}
