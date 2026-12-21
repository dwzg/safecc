/* Calendar arithmetic: leap years, days in a month, the day of the week
   by Zeller's congruence and the number of days between two dates. */
struct date { int year, month, day; };

static int is_leap(int y) { return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0; }

static int days_in_month(int y, int m) {
  static const int days[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  return m == 2 && is_leap(y) ? 29 : days[m - 1];
}

/* 0 = Saturday, 1 = Sunday, ..., 6 = Friday */
static int zeller(struct date d) {
  int m = d.month, y = d.year;
  if (m < 3) { m += 12; y--; }
  int k = y % 100, j = y / 100;
  return (d.day + 13 * (m + 1) / 5 + k + k / 4 + j / 4 + 5 * j) % 7;
}

static long day_number(struct date d) {
  long n = 0;
  for (int y = 1970; y < d.year; y++) n += is_leap(y) ? 366 : 365;
  for (int m = 1; m < d.month; m++) n += days_in_month(d.year, m);
  return n + d.day - 1;
}

int main(void) {
  struct date a = {2000, 1, 1}, b = {2024, 2, 29};
  if (zeller(a) != 0) return 1;          /* a Saturday */
  if (!is_leap(2000) || is_leap(1900)) return 2;
  long between = day_number(b) - day_number(a);
  if (between != 8825) return 3;
  return zeller(b) * 10 + days_in_month(2023, 2) % 10;
}
