/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* A stand-in for the little of <stdio.h>, <stdlib.h> and <string.h> that the
   programs of c-testsuite use (scripts/difftest-c-testsuite.py). Nothing is
   written: each character of the output is compared with the expected one.
   The script takes the parts, which begin with a comment of one name, that a
   program names and does not define. */
/*- base */
static unsigned long want_at_, want_bad_;
static char *into_; /* where sprintf writes */
static int put_(int c) {
  if (into_) { *into_++ = (char)c; return (unsigned char)c; }
  if (want_at_ >= sizeof want_ - 1 || want_[want_at_] != (unsigned char)c) want_bad_ = 1;
  want_at_++;
  return (unsigned char)c;
}
/*- NULL */
#define NULL ((void *)0)
/*- FILE */
typedef struct { int number; } FILE;
static FILE files_[2] = { { 1 }, { 2 } };
#define stdout (&files_[0])
#define stderr (&files_[1])
/*- vprintf_ */
static int pad_(int n, int c) { int k = 0; while (n-- > 0) { put_(c); k++; } return k; }
static int field_(const char *s, int n, int width, int left, int zero) {
  int k = 0;
  if (zero && n && *s == '-') { put_(*s++); n--; width--; k++; }
  if (!left) k += pad_(width - n, zero ? '0' : ' ');
  for (int i = 0; i < n; i++) put_(s[i]);
  if (left) k += pad_(width - n, ' ');
  return k + n;
}
static int digits_(char *b, unsigned long long v, unsigned base, int upper) {
  char t[32]; int n = 0, k = 0;
  do { unsigned d = (unsigned)(v % base); t[n++] = (char)(d < 10 ? '0' + d : (upper ? 'A' : 'a') + d - 10); v /= base; } while (v);
  while (n) b[k++] = t[--n];
  return k;
}
static int vprintf_(const char *f, va_list ap) {
  int total = 0;
  for (; *f; f++) {
    char b[64]; int n = 0, left = 0, zero = 0, width = 0, prec = -1, l = 0, big = 0;
    if (*f != '%') { put_(*f); total++; continue; }
    for (f++; *f == '-' || *f == '0'; f++) { if (*f == '-') left = 1; else zero = 1; }
    for (; *f >= '0' && *f <= '9'; f++) width = width * 10 + (*f - '0');
    if (*f == '.') for (prec = 0, f++; *f >= '0' && *f <= '9'; f++) prec = prec * 10 + (*f - '0');
    for (; *f == 'l' || *f == 'h' || *f == 'L'; f++) { if (*f == 'l') l++; if (*f == 'L') big = 1; }
    switch (*f) {
    case '%': put_('%'); total++; break;
    case 'c': b[0] = (char)va_arg(ap, int); total += field_(b, 1, width, left, 0); break;
    case 's': {
      const char *s = va_arg(ap, const char *);
      while ((prec < 0 || n < prec) && s[n]) n++;
      total += field_(s, n, width, left, 0);
      break;
    }
    case 'd': case 'i': {
      long long v = l > 1 ? va_arg(ap, long long) : l ? va_arg(ap, long) : va_arg(ap, int);
      if (v < 0) b[n++] = '-';
      n += digits_(b + n, v < 0 ? 0 - (unsigned long long)v : (unsigned long long)v, 10, 0);
      total += field_(b, n, width, left, zero);
      break;
    }
    case 'u': case 'x': case 'X': {
      unsigned long long v = l > 1 ? va_arg(ap, unsigned long long)
        : l ? va_arg(ap, unsigned long) : va_arg(ap, unsigned);
      n = digits_(b, v, *f == 'u' ? 10 : 16, *f == 'X');
      total += field_(b, n, width, left, zero);
      break;
    }
    case 'f': {
      double v = big ? (double)va_arg(ap, long double) : va_arg(ap, double);
      unsigned long long scale = 1, w;
      if (prec < 0) prec = 6;
      for (int i = 0; i < prec; i++) scale *= 10;
      if (v < 0) { b[n++] = '-'; v = -v; }
      w = (unsigned long long)(v * (double)scale + 0.5);
      n += digits_(b + n, w / scale, 10, 0);
      if (prec) {
        b[n++] = '.';
        for (unsigned long long s = scale / 10; s; s /= 10) b[n++] = (char)('0' + w / s % 10);
      }
      total += field_(b, n, width, left, zero);
      break;
    }
    default: want_bad_ = 1;
    }
  }
  return total;
}
/*- printf */
int printf(const char *f, ...) {
  va_list ap; va_start(ap, f);
  int n = vprintf_(f, ap);
  va_end(ap);
  return n;
}
/*- sprintf */
int sprintf(char *s, const char *f, ...) {
  va_list ap; va_start(ap, f);
  into_ = s; int n = vprintf_(f, ap); put_(0); into_ = 0;
  va_end(ap);
  return n;
}
/*- fprintf */
int fprintf(FILE *o, const char *f, ...) {
  va_list ap; va_start(ap, f);
  int n = o == stdout ? vprintf_(f, ap) : 0;
  va_end(ap);
  return n;
}
/*- putchar */
int putchar(int c) { return put_(c); }
/*- puts */
int puts(const char *s) { while (*s) put_(*s++); put_('\n'); return 1; }
/*- abort */
void abort(void) { for (;;) ; }
/*- calloc */
static _Alignas(16) char heap_[65536];
static unsigned long heap_at_;
void *calloc(unsigned long n, unsigned long k) {
  void *p = heap_ + heap_at_; heap_at_ += (n * k + 15) / 16 * 16; return p;
}
/*- malloc */
static _Alignas(16) char heapm_[65536];
static unsigned long heapm_at_;
void *malloc(unsigned long n) { void *p = heapm_ + heapm_at_; heapm_at_ += (n + 15) / 16 * 16; return p; }
/*- free */
void free(void *p) { (void)p; }
/*- memcpy */
void *memcpy(void *d, const void *s, unsigned long n) {
  char *a = d; const char *b = s; while (n--) *a++ = *b++; return d;
}
/*- memset */
void *memset(void *d, int c, unsigned long n) { char *a = d; while (n--) *a++ = (char)c; return d; }
/*- memcmp */
int memcmp(const void *d, const void *s, unsigned long n) {
  const unsigned char *a = d, *b = s;
  for (; n--; a++, b++) if (*a != *b) return *a - *b;
  return 0;
}
/*- strlen */
unsigned long strlen(const char *s) { unsigned long n = 0; while (s[n]) n++; return n; }
/*- strcpy */
char *strcpy(char *d, const char *s) { char *r = d; while ((*d++ = *s++)) ; return r; }
/*- strncpy */
char *strncpy(char *d, const char *s, unsigned long n) {
  char *r = d; for (; n; n--) { *d++ = *s; if (*s) s++; } return r;
}
/*- strcat */
char *strcat(char *d, const char *s) { char *r = d; while (*d) d++; while ((*d++ = *s++)) ; return r; }
/*- strcmp */
int strcmp(const char *a, const char *b) {
  while (*a && *a == *b) { a++; b++; }
  return (unsigned char)*a - (unsigned char)*b;
}
/*- strncmp */
int strncmp(const char *a, const char *b, unsigned long n) {
  for (; n && *a && *a == *b; n--) { a++; b++; }
  return n ? (unsigned char)*a - (unsigned char)*b : 0;
}
/*- strchr */
char *strchr(const char *s, int c) { for (; *s != (char)c; s++) if (!*s) return 0; return (char *)s; }
/*- strrchr */
char *strrchr(const char *s, int c) {
  const char *r = 0; do if (*s == (char)c) r = s; while (*s++); return (char *)r;
}
