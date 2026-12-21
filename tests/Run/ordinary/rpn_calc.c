/* A calculator for expressions in reverse Polish notation, with a stack
   of integers. */
#define STACK 16

struct stack {
  long items[STACK];
  int top;
};

static int push(struct stack *s, long v) {
  if (s->top == STACK) return 0;
  s->items[s->top++] = v;
  return 1;
}

static int pop(struct stack *s, long *v) {
  if (s->top == 0) return 0;
  *v = s->items[--s->top];
  return 1;
}

static int eval(const char *p, long *result) {
  struct stack s;
  s.top = 0;
  while (*p) {
    if (*p == ' ') { p++; continue; }
    if (*p >= '0' && *p <= '9') {
      long v = 0;
      while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0');
      if (!push(&s, v)) return 0;
      continue;
    }
    long a, b;
    if (!pop(&s, &b) || !pop(&s, &a)) return 0;
    switch (*p) {
    case '+': a = a + b; break;
    case '-': a = a - b; break;
    case '*': a = a * b; break;
    case '/': if (b == 0) return 0; a = a / b; break;
    default: return 0;
    }
    push(&s, a);
    p++;
  }
  return s.top == 1 && pop(&s, result);
}

int main(void) {
  long r;
  if (!eval("3 4 + 2 *", &r) || r != 14) return 1;
  if (eval("1 +", &r)) return 2;
  if (!eval("100 7 / 5 3 - *", &r)) return 3;
  return (int)r;
}
