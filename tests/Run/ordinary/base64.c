/* Base64 encoding (RFC 4648) of a few strings, compared with the
   expected text. */
static const char alphabet[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static int encode(const unsigned char *in, int n, char *out) {
  int o = 0;
  for (int i = 0; i < n; i += 3) {
    unsigned v = (unsigned)in[i] << 16;
    if (i + 1 < n) v |= (unsigned)in[i + 1] << 8;
    if (i + 2 < n) v |= in[i + 2];
    out[o++] = alphabet[(v >> 18) & 63];
    out[o++] = alphabet[(v >> 12) & 63];
    out[o++] = i + 1 < n ? alphabet[(v >> 6) & 63] : '=';
    out[o++] = i + 2 < n ? alphabet[v & 63] : '=';
  }
  out[o] = '\0';
  return o;
}

static int same(const char *a, const char *b) {
  while (*a && *a == *b) { a++; b++; }
  return *a == *b;
}

static int length(const char *s) {
  int n = 0;
  while (s[n]) n++;
  return n;
}

int main(void) {
  static const char *inputs[3] = {"Man", "hello", "safecc!"};
  static const char *expected[3] = {"TWFu", "aGVsbG8=", "c2FmZWNjIQ=="};
  char out[32];
  int total = 0;
  for (int i = 0; i < 3; i++) {
    total += encode((const unsigned char *)inputs[i], length(inputs[i]), out);
    if (!same(out, expected[i])) return i + 1;
  }
  return total;
}
