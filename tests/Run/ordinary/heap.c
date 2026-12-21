/* A binary min-heap as a priority queue of tasks, and heapsort with it. */
#define CAP 32

struct heap {
  int keys[CAP];
  int size;
};

static void swap(int *a, int *b) {
  int t = *a;
  *a = *b;
  *b = t;
}

static void heap_push(struct heap *h, int key) {
  int i = h->size++;
  h->keys[i] = key;
  while (i > 0 && h->keys[(i - 1) / 2] > h->keys[i]) {
    swap(&h->keys[(i - 1) / 2], &h->keys[i]);
    i = (i - 1) / 2;
  }
}

static int heap_pop(struct heap *h) {
  int top = h->keys[0];
  h->keys[0] = h->keys[--h->size];
  int i = 0;
  for (;;) {
    int l = 2 * i + 1, r = l + 1, m = i;
    if (l < h->size && h->keys[l] < h->keys[m]) m = l;
    if (r < h->size && h->keys[r] < h->keys[m]) m = r;
    if (m == i) break;
    swap(&h->keys[i], &h->keys[m]);
    i = m;
  }
  return top;
}

int main(void) {
  struct heap h;
  h.size = 0;
  int seed = 17;
  for (int i = 0; i < 20; i++) {
    seed = (seed * 75 + 74) % 257;
    heap_push(&h, seed);
  }
  int prev = -1, check = 0;
  while (h.size > 0) {
    int k = heap_pop(&h);
    if (k < prev) return 1;
    prev = k;
    check = (check * 7 + k) % 1000;
  }
  return check % 256;
}
