/* Civil dates: proleptic Gregorian calendar, ISO 8601 weeks, movable feasts,
 * business days and simple recurrence rules. */
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

typedef struct date { int year; int month; int day; } date;     /* month 1..12 */
typedef long daynum;                                            /* 0 = 1970-01-01 */

enum weekday { MON, TUE, WED, THU, FRI, SAT, SUN };

static long floor_div(long a, long b)
{
    long q = a / b;
    return (a % b != 0 && (a < 0) != (b < 0)) ? q - 1 : q;
}

static long floor_mod(long a, long b) { return a - floor_div(a, b) * b; }

static bool is_leap(int y) { return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0; }

static int days_in_month(int y, int m)
{
    static const unsigned char len[] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    return len[m - 1] + (m == 2 && is_leap(y));
}

static bool date_valid(date d)
{
    return d.month >= 1 && d.month <= 12 && d.day >= 1 && d.day <= days_in_month(d.year, d.month);
}

/* Years start in March here, so that the leap day comes last. */
static daynum to_days(date d)
{
    long y = d.year - (d.month <= 2);
    long era = floor_div(y, 400);
    long yoe = y - era * 400;
    long mp = (d.month + 9) % 12;
    long doy = (153 * mp + 2) / 5 + d.day - 1;
    long doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    return era * 146097 + doe - 719468;
}

static date from_days(daynum n)
{
    date d;
    n += 719468;
    long era = floor_div(n, 146097);
    long doe = n - era * 146097;
    long yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    long doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    long mp = (5 * doy + 2) / 153;
    d.day = (int)(doy - (153 * mp + 2) / 5 + 1);
    d.month = (int)(mp < 10 ? mp + 3 : mp - 9);
    d.year = (int)(yoe + era * 400 + (d.month <= 2));
    return d;
}

static enum weekday weekday_of(daynum n) { return (enum weekday)floor_mod(n + 3, 7); }

static date add_months(date d, int months)
{
    long m = d.year * 12L + (d.month - 1) + months;
    d.year = (int)floor_div(m, 12);
    d.month = (int)floor_mod(m, 12) + 1;
    int last = days_in_month(d.year, d.month);
    if (d.day > last)
        d.day = last;
    return d;
}

typedef struct iso_week { int year, week, weekday; } iso_week;

static iso_week iso_week_of(daynum n)
{
    /* a week belongs to the year that contains its Thursday */
    daynum thursday = n - (long)weekday_of(n) + 3;
    date t = from_days(thursday);
    iso_week w = {
        .year = t.year,
        .week = (int)((thursday - to_days((date){ t.year, 1, 1 })) / 7) + 1,
        .weekday = (int)weekday_of(n) + 1,
    };
    return w;
}

/* Anonymous Gregorian computus */
static daynum easter(int year)
{
    int a = year % 19, b = year / 100, c = year % 100;
    int d = b / 4, e = b % 4, g = (8 * b + 13) / 25;
    int h = (19 * a + b - d - g + 15) % 30;
    int i = c / 4, k = c % 4;
    int l = (32 + 2 * e + 2 * i - h - k) % 7;
    int m = (a + 11 * h + 22 * l) / 451;
    int month = (h + l - 7 * m + 114) / 31;
    int day = (h + l - 7 * m + 114) % 31 + 1;
    return to_days((date){ year, month, day });
}

/* n-th given weekday of a month; n < 0 counts from the end */
static daynum nth_weekday(int year, int month, enum weekday wd, int n)
{
    if (n > 0) {
        daynum first = to_days((date){ year, month, 1 });
        return first + floor_mod((long)wd - (long)weekday_of(first), 7) + 7L * (n - 1);
    }
    daynum last = to_days((date){ year, month, days_in_month(year, month) });
    return last - floor_mod((long)weekday_of(last) - (long)wd, 7) + 7L * (n + 1);
}

/* ---- holidays ----------------------------------------------------------- */

typedef struct holiday_rule {
    enum { FIXED, EASTER_OFFSET, NTH_WEEKDAY } kind;
    int a, b, c;
} holiday_rule;

static const holiday_rule rules[] = {
    { FIXED, 1, 1, 0 },   { EASTER_OFFSET, -2, 0, 0 }, { EASTER_OFFSET, 1, 0, 0 },
    { FIXED, 5, 1, 0 },   { EASTER_OFFSET, 39, 0, 0 }, { EASTER_OFFSET, 50, 0, 0 },
    { FIXED, 10, 3, 0 },  { FIXED, 12, 25, 0 },        { FIXED, 12, 26, 0 },
    { NTH_WEEKDAY, 11, THU, 4 },
};

static bool is_holiday(daynum n)
{
    int year = from_days(n).year;
    for (size_t i = 0; i < sizeof rules / sizeof rules[0]; i++) {
        const holiday_rule *r = &rules[i];
        daynum when = 0;
        switch (r->kind) {
        case FIXED:         when = to_days((date){ year, r->a, r->b }); break;
        case EASTER_OFFSET: when = easter(year) + r->a; break;
        case NTH_WEEKDAY:   when = nth_weekday(year, r->a, (enum weekday)r->b, r->c); break;
        }
        if (when == n)
            return true;
    }
    return false;
}

static bool is_business_day(daynum n) { return weekday_of(n) < SAT && !is_holiday(n); }

static daynum add_business_days(daynum n, int count)
{
    int step = count < 0 ? -1 : 1;
    while (count != 0) {
        n += step;
        if (is_business_day(n))
            count -= step;
    }
    return n;
}

/* ---- recurrences ---------------------------------------------------------- */

typedef struct recurrence {
    enum { DAILY, WEEKLY, MONTHLY_DAY, MONTHLY_WEEKDAY } freq;
    int interval;
    unsigned weekdays;          /* WEEKLY: bit per weekday */
    int nth;                    /* MONTHLY_WEEKDAY */
    date start;
} recurrence;

/* Writes up to `max` occurrences, in order; returns their number. */
static int expand(const recurrence *r, daynum until, daynum *out, int max)
{
    daynum start = to_days(r->start), day;
    int n = 0;

    for (int k = 0; n < max; k += r->interval) {
        switch (r->freq) {
        case DAILY:
            day = start + k;
            break;
        case WEEKLY: {
            daynum monday = start - (long)weekday_of(start) + 7L * k;
            if (monday > until)
                return n;
            for (int w = 0; w < 7; w++) {
                day = monday + w;
                if ((r->weekdays >> w & 1) && day >= start && day <= until && n < max)
                    out[n++] = day;
            }
            continue;
        }
        case MONTHLY_DAY:           /* always from the start: the 31st comes back */
            day = to_days(add_months(r->start, k));
            break;
        case MONTHLY_WEEKDAY: {
            date m = add_months((date){ r->start.year, r->start.month, 1 }, k);
            day = nth_weekday(m.year, m.month, weekday_of(start), r->nth);
            break;
        }
        default:
            return n;
        }
        if (day > until)
            break;
        if (day >= start)
            out[n++] = day;
    }
    return n;
}

/* ---------------------------------------------------------------------------- */

static bool same(date a, date b) { return a.year == b.year && a.month == b.month && a.day == b.day; }

int main(void)
{
    static const struct { date d; daynum n; enum weekday wd; int iso_year, iso_week; } known[] = {
        { { 1970, 1, 1 }, 0, THU, 1970, 1 },
        { { 2000, 2, 29 }, 11016, TUE, 2000, 9 },
        { { 2021, 1, 3 }, 18630, SUN, 2020, 53 },
        { { 2024, 12, 30 }, 20087, MON, 2025, 1 },
        { { 1900, 3, 1 }, -25508, THU, 1900, 9 },
        { { 1600, 12, 31 }, -134775, SUN, 1600, 52 },
    };
    static const recurrence rec[] = {
        { DAILY, 45, 0, 0, { 2023, 12, 20 } },
        { WEEKLY, 2, 1u << MON | 1u << WED | 1u << SUN, 0, { 2024, 1, 3 } },
        { MONTHLY_DAY, 1, 0, 0, { 2023, 10, 31 } },
        { MONTHLY_WEEKDAY, 3, 0, -1, { 2023, 11, 24 } },
        { MONTHLY_WEEKDAY, 1, 0, 2, { 2024, 1, 9 } },
    };
    uint32_t h = 0;

    for (size_t i = 0; i < sizeof known / sizeof known[0]; i++) {
        iso_week w = iso_week_of(known[i].n);
        if (to_days(known[i].d) != known[i].n || !same(from_days(known[i].n), known[i].d)
            || weekday_of(known[i].n) != known[i].wd
            || w.year != known[i].iso_year || w.week != known[i].iso_week)
            return 1 + (int)i;
    }
    for (daynum n = -200000; n < 200000; n += 97) {
        date d = from_days(n);
        if (!date_valid(d) || to_days(d) != n)
            return 10;
        iso_week w = iso_week_of(n);
        h = h * 33 + (uint32_t)(w.week * 8 + w.weekday);
    }
    if (!same(from_days(easter(2024)), (date){ 2024, 3, 31 })
        || !same(from_days(easter(1943)), (date){ 1943, 4, 25 })
        || !same(from_days(easter(2038)), (date){ 2038, 4, 25 }))
        return 11;
    if (date_valid((date){ 2023, 2, 29 }) || !date_valid((date){ 2400, 2, 29 }))
        return 12;

    /* ten business days across Christmas, and back again */
    daynum from = to_days((date){ 2023, 12, 20 });
    daynum due = add_business_days(from, 10);
    if (!same(from_days(due), (date){ 2024, 1, 8 }) || add_business_days(due, -10) != from)
        return 13;

    for (size_t i = 0; i < sizeof rec / sizeof rec[0]; i++) {
        daynum when[40];
        int n = expand(&rec[i], to_days((date){ 2024, 12, 31 }), when, 40);
        for (int j = 0; j < n; j++) {
            date d = from_days(when[j]);
            if (j > 0 && when[j] <= when[j - 1])
                return 14;
            h = h * 33 + (uint32_t)(d.month * 32 + d.day);
        }
        if (i == 2 && (n != 15 || from_days(when[4]).day != 29 || from_days(when[5]).day != 31))
            return 15;
        h = h * 33 + (uint32_t)n;
    }
    int working = 0;
    for (daynum n = to_days((date){ 2024, 1, 1 }); n <= to_days((date){ 2024, 12, 31 }); n++)
        working += is_business_day(n);
    if (working != 252)
        return 16;
    return 20 + (int)((h ^ h >> 16) % 230u);
}
