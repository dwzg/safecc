/* A hash table with open addressing and linear probing, keyed by strings
   with the djb2 hash, counting the words of a text. */
#include <stddef.h>

#define SLOTS 64
#define WORDLEN 16

struct entry {
  char key[WORDLEN];
  int count;
  int used;
};

static struct entry table[SLOTS];

static unsigned long djb2(const char *s) {
  unsigned long h = 5381;
  while (*s) h = h * 33 + (unsigned char)*s++;
  return h;
}

static int streq(const char *a, const char *b) {
  while (*a && *a == *b) { a++; b++; }
  return *a == *b;
}

static struct entry *lookup(const char *key) {
  size_t i = djb2(key) % SLOTS;
  for (int n = 0; n < SLOTS; n++) {
    struct entry *e = &table[i];
    if (!e->used) {
      int k = 0;
      while (key[k] && k < WORDLEN - 1) { e->key[k] = key[k]; k++; }
      e->key[k] = '\0';
      e->used = 1;
      return e;
    }
    if (streq(e->key, key)) return e;
    i = (i + 1) % SLOTS;
  }
  return NULL;
}

int main(void) {
  const char *text = "the quick brown fox jumps over the lazy dog the fox";
  char word[WORDLEN];
  int distinct = 0;
  while (*text) {
    int n = 0;
    while (*text == ' ') text++;
    while (*text && *text != ' ' && n < WORDLEN - 1) word[n++] = *text++;
    word[n] = '\0';
    if (n == 0) continue;
    struct entry *e = lookup(word);
    if (e == NULL) return 1;
    if (e->count++ == 0) distinct++;
  }
  struct entry *the = lookup("the"), *fox = lookup("fox");
  return distinct * 10 + the->count + fox->count;
}
