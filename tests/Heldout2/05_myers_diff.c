// Line-oriented diff (Myers, "An O(ND) Difference Algorithm and Its
// Variations"), producing an edit script which is applied again as a patch.

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

enum { kMaxLines = 64, kMaxD = 2 * kMaxLines, kMaxText = 4096 };

typedef struct {
  const char* ptr;
  size_t len;
  uint32_t hash;
} Line;

typedef struct {
  Line lines[kMaxLines];
  int count;
} Document;

typedef enum { OP_KEEP, OP_DELETE, OP_INSERT } OpKind;

typedef struct {
  OpKind kind;
  int a;  // line in the old document (KEEP, DELETE)
  int b;  // line in the new document (KEEP, INSERT)
} EditOp;

typedef struct {
  EditOp ops[2 * kMaxLines];
  int count;
  int distance;
} EditScript;

static uint32_t HashBytes(const char* p, size_t n) {
  uint32_t h = 2166136261u;
  for (size_t i = 0; i < n; ++i) {
    h ^= (unsigned char)p[i];
    h *= 16777619u;
  }
  return h;
}

static bool SplitLines(const char* text, Document* doc) {
  doc->count = 0;
  while (*text != '\0') {
    if (doc->count == kMaxLines) return false;
    const char* end = text;
    while (*end != '\0' && *end != '\n') ++end;
    Line* line = &doc->lines[doc->count++];
    line->ptr = text;
    line->len = (size_t)(end - text);
    line->hash = HashBytes(text, line->len);
    text = *end == '\n' ? end + 1 : end;
  }
  return true;
}

static bool LineEqual(const Line* x, const Line* y) {
  if (x->hash != y->hash || x->len != y->len) return false;
  for (size_t i = 0; i < x->len; ++i)
    if (x->ptr[i] != y->ptr[i]) return false;
  return true;
}

// Furthest reaching x for every diagonal, one row per edit distance, kept for
// the backtracking pass.
static int16_t trace[kMaxD + 1][2 * kMaxD + 3];

static void ReverseOps(EditOp* ops, int n) {
  for (int i = 0, j = n - 1; i < j; ++i, --j) {
    EditOp t = ops[i];
    ops[i] = ops[j];
    ops[j] = t;
  }
}

static bool Diff(const Document* a, const Document* b, EditScript* out) {
  const int n = a->count, m = b->count, max = n + m;
  const int off = kMaxD + 1;
  static int16_t v[2 * kMaxD + 3];
  int d, k, x = 0, y = 0;
  bool found = false;

  for (size_t i = 0; i < sizeof v / sizeof v[0]; ++i) v[i] = 0;
  for (d = 0; d <= max; ++d) {
    for (k = -d; k <= d; k += 2) {
      if (k == -d || (k != d && v[off + k - 1] < v[off + k + 1]))
        x = v[off + k + 1];
      else
        x = v[off + k - 1] + 1;
      y = x - k;
      while (x < n && y < m && LineEqual(&a->lines[x], &b->lines[y])) ++x, ++y;
      v[off + k] = (int16_t)x;
      if (x >= n && y >= m) {
        found = true;
        break;
      }
    }
    for (int i = off - d - 1; i <= off + d + 1; ++i) trace[d][i] = v[i];
    if (found) break;
  }
  if (!found) return false;

  out->count = 0;
  out->distance = d;
  x = n;
  y = m;
  for (; d > 0; --d) {
    const int16_t* prev = trace[d - 1];
    k = x - y;
    // cells outside the previous row's range are never consulted
    bool down = k == -d || (k != d && prev[off + k - 1] < prev[off + k + 1]);
    int pk = down ? k + 1 : k - 1;
    int snake_start = prev[off + pk] + (down ? 0 : 1);
    while (x > snake_start) {
      --x, --y;
      out->ops[out->count++] = (EditOp){OP_KEEP, x, y};
    }
    if (down)
      out->ops[out->count++] = (EditOp){OP_INSERT, -1, --y};
    else
      out->ops[out->count++] = (EditOp){OP_DELETE, --x, -1};
  }
  while (x > 0) {
    --x, --y;
    out->ops[out->count++] = (EditOp){OP_KEEP, x, y};
  }
  ReverseOps(out->ops, out->count);
  return true;
}

// Rebuilds the new text from the old document and the inserted lines.
static size_t ApplyPatch(const Document* a, const Document* b,
                         const EditScript* s, char* out, size_t cap) {
  size_t n = 0;
  int at = 0;
  for (int i = 0; i < s->count; ++i) {
    const EditOp* op = &s->ops[i];
    const Line* line;
    if (op->kind == OP_INSERT) {
      line = &b->lines[op->b];
    } else {
      if (op->a != at++) return 0;
      if (op->kind == OP_DELETE) continue;
      line = &a->lines[op->a];
    }
    if (n + line->len + 1 >= cap) return 0;
    for (size_t j = 0; j < line->len; ++j) out[n++] = line->ptr[j];
    out[n++] = '\n';
  }
  out[n] = '\0';
  return n;
}

// Counts the hunks a unified diff with `context` lines would print.
static int CountHunks(const EditScript* s, int context) {
  int hunks = 0, gap = 1 << 20;
  for (int i = 0; i < s->count; ++i) {
    if (s->ops[i].kind == OP_KEEP) {
      ++gap;
    } else {
      if (gap > 2 * context) ++hunks;
      gap = 0;
    }
  }
  return hunks;
}

static bool TextEqual(const char* a, const char* b) {
  while (*a != '\0' && *a == *b) ++a, ++b;
  return *a == *b;
}

static const char kOld[] =
    "#include <stdio.h>\n"
    "\n"
    "// Frobs foo heartily\n"
    "int frobnitz(int foo)\n"
    "{\n"
    "    int i;\n"
    "    for(i = 0; i < 10; i++)\n"
    "    {\n"
    "        printf(\"Your answer is: \");\n"
    "        printf(\"%d\\n\", foo);\n"
    "    }\n"
    "}\n"
    "\n"
    "int fact(int n)\n"
    "{\n"
    "    if(n > 1)\n"
    "    {\n"
    "        return fact(n-1) * n;\n"
    "    }\n"
    "    return 1;\n"
    "}\n"
    "\n"
    "int main(int argc, char **argv)\n"
    "{\n"
    "    frobnitz(fact(10));\n"
    "}\n";

static const char kNew[] =
    "#include <stdio.h>\n"
    "\n"
    "int fib(int n)\n"
    "{\n"
    "    if(n > 2)\n"
    "    {\n"
    "        return fib(n-1) + fib(n-2);\n"
    "    }\n"
    "    return 1;\n"
    "}\n"
    "\n"
    "// Frobs foo heartily\n"
    "int frobnitz(int foo)\n"
    "{\n"
    "    int i;\n"
    "    for(i = 0; i < 10; i++)\n"
    "    {\n"
    "        printf(\"%d\\n\", foo);\n"
    "    }\n"
    "}\n"
    "\n"
    "int main(int argc, char **argv)\n"
    "{\n"
    "    frobnitz(fib(10));\n"
    "}\n";

static const struct {
  const char *a, *b;
  int distance;
} kCases[] = {
    {"a\nb\nc\na\nb\nb\na\n", "c\nb\na\nb\na\nc\n", 5},
    {"", "x\ny\n", 2},
    {"x\ny\n", "", 2},
    {"same\nlines\n", "same\nlines\n", 0},
    {"one\ntwo\nthree\nfour\n", "zero\none\nthree\nfour\nfive\n", 3},
    {kOld, kNew, -1},
    {kNew, kOld, -1},
};

int main(void) {
  static Document a, b;
  static EditScript script;
  static char patched[kMaxText];
  uint32_t digest = 0;
  int last_distance = -1;

  for (size_t c = 0; c < sizeof kCases / sizeof kCases[0]; ++c) {
    if (!SplitLines(kCases[c].a, &a) || !SplitLines(kCases[c].b, &b)) return 201;
    if (!Diff(&a, &b, &script)) return 202;
    if (kCases[c].distance >= 0 && script.distance != kCases[c].distance)
      return 203;
    ApplyPatch(&a, &b, &script, patched, sizeof patched);
    if (!TextEqual(patched, kCases[c].b)) return 210 + (int)c;

    int edits = 0;
    for (int i = 0; i < script.count; ++i) {
      const EditOp* op = &script.ops[i];
      if (op->kind != OP_KEEP) ++edits;
      digest = digest * 131u + (uint32_t)op->kind;
      digest = digest * 131u + (uint32_t)(op->a + 1);
      digest = digest * 131u + (uint32_t)(op->b + 1);
    }
    if (edits != script.distance) return 204;
    digest = digest * 131u + (uint32_t)CountHunks(&script, 1);
    if (kCases[c].distance < 0) {
      // the distance is symmetric
      if (last_distance >= 0 && script.distance != last_distance) return 205;
      last_distance = script.distance;
    }
  }
  return 1 + (int)(digest % 199u);
}
