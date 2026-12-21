/* A binary search tree with nodes from a static array: insert, search,
   in-order traversal into an array, height and minimum. */
#include <stddef.h>

struct tree {
  int key;
  struct tree *left, *right;
};

static struct tree nodes[64];
static int used;

static struct tree *insert(struct tree *t, int key) {
  if (t == NULL) {
    struct tree *n = &nodes[used++];
    n->key = key;
    n->left = n->right = NULL;
    return n;
  }
  if (key < t->key) t->left = insert(t->left, key);
  else if (key > t->key) t->right = insert(t->right, key);
  return t;
}

static int contains(const struct tree *t, int key) {
  while (t != NULL) {
    if (key == t->key) return 1;
    t = key < t->key ? t->left : t->right;
  }
  return 0;
}

static int height(const struct tree *t) {
  if (t == NULL) return 0;
  int l = height(t->left), r = height(t->right);
  return 1 + (l > r ? l : r);
}

static int inorder(const struct tree *t, int *out, int n) {
  if (t == NULL) return n;
  n = inorder(t->left, out, n);
  out[n++] = t->key;
  return inorder(t->right, out, n);
}

int main(void) {
  static const int keys[] = {50, 30, 70, 20, 40, 60, 80, 35, 45, 65, 30, 50};
  struct tree *root = NULL;
  for (int i = 0; i < 12; i++) root = insert(root, keys[i]);
  int sorted[64];
  int n = inorder(root, sorted, 0);
  for (int i = 1; i < n; i++)
    if (sorted[i - 1] >= sorted[i]) return 1;
  if (!contains(root, 45) || contains(root, 55)) return 2;
  return n * 10 + height(root);
}
