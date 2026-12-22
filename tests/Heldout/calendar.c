/*
 * Calendar arithmetic on the proleptic Gregorian calendar: day numbers, leap
 * years, weekdays, ISO weeks, ISO 8601 text, month addition with clamping,
 * and simple recurrence rules ("second Tuesday of every month").
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum weekday { MON, TUE, WED, THU, FRI, SAT, SUN };

struct date {
    int year;
    int month;      /* 1..12 */
    int day;        /* 1..31 */
};

static bool is_leap(int y)
{
    return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
}

static int days_in_month(int y, int m)
{
    static const uint8_t len[] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    return len[m - 1] + (m == 2 && is_leap(y));
}

static bool valid(struct date d)
{
    return d.year >= 1 && d.year <= 9999 && d.month >= 1 && d.month <= 12
        && d.day >= 1 && d.day <= days_in_month(d.year, d.month);
}

/* Days since 0001-01-01, which is day 0 and a Monday. */
static int32_t to_days(struct date d)
{
    int32_t y = d.year - 1;
    int32_t n = y * 365 + y / 4 - y / 100 + y / 400;

    for (int m = 1; m < d.month; m++)
        n += days_in_month(d.year, m);
    return n + d.day - 1;
}

static struct date from_days(int32_t n)
{
    struct date d;
    int32_t c400 = n / 146097;  n %= 146097;
    int32_t c100 = n / 36524;   if (c100 == 4) c100 = 3;
    n -= c100 * 36524;
    int32_t c4 = n / 1461;      n %= 1461;
    int32_t c1 = n / 365;       if (c1 == 4) c1 = 3;
    n -= c1 * 365;

    d.year = (int)(400 * c400 + 100 * c100 + 4 * c4 + c1) + 1;
    for (d.month = 1; n >= days_in_month(d.year, d.month); d.month++)
        n -= days_in_month(d.year, d.month);
    d.day = (int)n + 1;
    return d;
}

static enum weekday weekday_of(struct date d)
{
    return (enum weekday)(to_days(d) % 7);
}

static struct date add_months(struct date d, int months)
{
    int total = d.year * 12 + (d.month - 1) + months;

    d.year = total / 12;
    d.month = total % 12 + 1;
    int last = days_in_month(d.year, d.month);
    if (d.day > last)
        d.day = last;
    return d;
}

/* ISO 8601 week number: week 1 holds the year's first Thursday. */
static int iso_week(struct date d, int *iso_year)
{
    int32_t thursday = to_days(d) - weekday_of(d) + THU;
    struct date t = from_days(thursday);

    if (iso_year)
        *iso_year = t.year;
    return (int)(thursday - to_days((struct date){ t.year, 1, 1 })) / 7 + 1;
}

static void format_iso(struct date d, char out[static 11])
{
    const int parts[3] = { d.year, d.month, d.day };
    static const int widths[3] = { 4, 2, 2 };
    char *p = out;

    for (int i = 0; i < 3; i++) {
        int v = parts[i];
        for (int k = widths[i]; k-- > 0; v /= 10)
            p[k] = (char)('0' + v % 10);
        p += widths[i];
        *p++ = i < 2 ? '-' : '\0';
    }
}

static bool parse_iso(const char *s, struct date *out)
{
    int v[3] = { 0, 0, 0 };

    for (int i = 0; i < 10; i++) {
        if (i == 4 || i == 7) {
            if (s[i] != '-')
                return false;
            continue;
        }
        if (s[i] < '0' || s[i] > '9')
            return false;
        int part = i < 4 ? 0 : i < 7 ? 1 : 2;
        v[part] = v[part] * 10 + (s[i] - '0');
    }
    *out = (struct date){ v[0], v[1], v[2] };
    return s[10] == '\0' && valid(*out);
}

/* nth (1..5) given weekday of a month, or the last one if nth is -1. */
static struct date nth_weekday(int year, int month, enum weekday wd, int nth)
{
    struct date d = { year, month, 1 };

    if (nth > 0) {
        d.day += ((int)wd - (int)weekday_of(d) + 7) % 7 + 7 * (nth - 1);
    } else {
        d.day = days_in_month(year, month);
        d.day -= ((int)weekday_of(d) - (int)wd + 7) % 7;
    }
    return d;
}

int main(void)
{
    static const char *const invalid[] = {
        "2023-02-29", "1900-02-29", "2024-13-01", "2024-00-10", "2024-1-01", "2024-04-31", "2024-04-3", "",
    };
    struct date d;
    char text[11];
    int wy, digest = 0;

    for (int32_t n = 0; n < 3652059; n += 97) {         /* all of 0001..9999 */
        d = from_days(n);
        if (!valid(d) || to_days(d) != n)
            return 1;
    }
    if (to_days((struct date){ 1970, 1, 1 }) != 719162)
        return 2;
    if (!parse_iso("2000-02-29", &d) || weekday_of(d) != TUE)
        return 3;
    for (size_t i = 0; i < sizeof invalid / sizeof invalid[0]; i++)
        if (parse_iso(invalid[i], &d))
            return 4;

    if (iso_week((struct date){ 2021, 1, 3 }, &wy) != 53 || wy != 2020)
        return 5;
    if (iso_week((struct date){ 2024, 12, 30 }, &wy) != 1 || wy != 2025)
        return 6;

    d = add_months((struct date){ 2023, 10, 31 }, 4);
    format_iso(d, text);
    if (d.day != 29 || text[6] != '2' || text[9] != '9' || add_months(d, -12).day != 28)
        return 7;

    /* Second Tuesdays and last Fridays of 2024, folded into a checksum. */
    for (int m = 1; m <= 12; m++) {
        struct date a = nth_weekday(2024, m, TUE, 2), b = nth_weekday(2024, m, FRI, -1);
        if (weekday_of(a) != TUE || a.day < 8 || a.day > 14)
            return 8;
        if (weekday_of(b) != FRI || b.day + 7 <= days_in_month(2024, m))
            return 9;
        format_iso(b, text);
        for (const char *p = text; *p; p++)
            digest = (digest * 13 + *p + a.day) % 30011;
    }
    return digest % 116 + 10;
}
