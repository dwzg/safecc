/* String functions written by hand: length, copy, compare, reverse,
   conversion from and to decimal. */
static int my_strlen(const char *s) {
  int n = 0;
  while (s[n] != '\0') n++;
  return n;
}

static void my_strcpy(char *dst, const char *src) {
  while ((*dst++ = *src++) != '\0')
    ;
}

static int my_strcmp(const char *a, const char *b) {
  while (*a != '\0' && *a == *b) {
    a++;
    b++;
  }
  return (unsigned char)*a - (unsigned char)*b;
}

static void my_reverse(char *s) {
  int i = 0, j = my_strlen(s) - 1;
  while (i < j) {
    char t = s[i];
    s[i] = s[j];
    s[j] = t;
    i++;
    j--;
  }
}

static int my_atoi(const char *s) {
  int sign = 1, v = 0;
  while (*s == ' ') s++;
  if (*s == '-') { sign = -1; s++; } else if (*s == '+') s++;
  while (*s >= '0' && *s <= '9') v = v * 10 + (*s++ - '0');
  return sign * v;
}

static void my_itoa(int v, char *out) {
  int neg = v < 0, i = 0;
  unsigned u = neg ? 0u - (unsigned)v : (unsigned)v;
  do {
    out[i++] = (char)('0' + u % 10);
    u /= 10;
  } while (u != 0);
  if (neg) out[i++] = '-';
  out[i] = '\0';
  my_reverse(out);
}

int main(void) {
  char buf[32];
  my_strcpy(buf, "hello, world");
  if (my_strlen(buf) != 12) return 1;
  my_reverse(buf);
  if (my_strcmp(buf, "dlrow ,olleh") != 0) return 2;
  if (my_strcmp("abc", "abd") >= 0) return 3;
  int v = my_atoi("  -1234");
  my_itoa(v * 2, buf);
  if (my_strcmp(buf, "-2468") != 0) return 4;
  return my_atoi("+42") + my_strlen(buf);
}
