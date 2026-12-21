/* A tokenizer written as a finite state machine: counts numbers, words
   and operators in a line, and sums the numbers. */
enum state { START, IN_NUMBER, IN_WORD };

struct counts {
  int numbers, words, operators;
  long sum;
};

static int is_digit(char c) { return c >= '0' && c <= '9'; }
static int is_alpha(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
static int is_op(char c) { return c == '+' || c == '-' || c == '*' || c == '/' || c == '='; }

static void scan(const char *s, struct counts *c) {
  enum state st = START;
  long value = 0;
  c->numbers = c->words = c->operators = 0;
  c->sum = 0;
  for (;; s++) {
    char ch = *s;
    switch (st) {
    case IN_NUMBER:
      if (is_digit(ch)) { value = value * 10 + (ch - '0'); continue; }
      c->numbers++;
      c->sum += value;
      st = START;
      break;
    case IN_WORD:
      if (is_alpha(ch) || is_digit(ch)) continue;
      c->words++;
      st = START;
      break;
    case START:
      break;
    }
    if (ch == '\0') return;
    if (is_digit(ch)) { st = IN_NUMBER; value = ch - '0'; }
    else if (is_alpha(ch)) st = IN_WORD;
    else if (is_op(ch)) c->operators++;
  }
}

int main(void) {
  struct counts c;
  scan("total = price * 12 + tax_2 - 300 / rate + 7", &c);
  if (c.numbers != 3 || c.words != 4 || c.operators != 6) return 1;
  return (int)(c.sum % 256);
}
