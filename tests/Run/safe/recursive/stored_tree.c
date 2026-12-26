/* A binary search tree over a static array of nodes (C17 6.7.2.1p3): the
   links are assigned what calls return (6.8.6.4p3), inside expressions
   too (6.5.16p3), and parameters that only ever get pointers to objects
   of static storage duration are stored. */
struct node { int key, height; struct node *left, *right; };
static struct node pool[16];
static struct node *root;
static int n;

static int height(const struct node *t) { return t ? t->height : 0; }
static void update(struct node *t) {
  int l = height(t->left), r = height(t->right);
  t->height = 1 + (l > r ? l : r);
}
static struct node *turn_right(struct node *y) {
  struct node *x = y->left;
  y->left = x->right;
  x->right = y;
  update(y);
  update(x);
  return x;
}
static struct node *turn_left(struct node *x) {
  struct node *y = x->right;
  x->right = y->left;
  y->left = x;
  update(x);
  update(y);
  return y;
}
static struct node *insert(struct node *t, int key) {
  if (!t) {
    t = &pool[n++];
    t->key = key;
    t->height = 1;
    t->left = t->right = 0;
    return t;
  }
  if (key < t->key) t->left = insert(t->left, key);
  else t->right = insert(t->right, key);
  update(t);
  int b = height(t->left) - height(t->right);
  if (b > 1) {
    if (height(t->left->left) < height(t->left->right)) t->left = turn_left(t->left);
    return turn_right(t);
  }
  if (b < -1) {
    if (height(t->right->right) < height(t->right->left)) t->right = turn_right(t->right);
    return turn_left(t);
  }
  return t;
}
static int check(const struct node *t, int *prev) {
  if (!t) return 1;
  if (!check(t->left, prev) || t->key < *prev) return 0;
  *prev = t->key;
  return check(t->right, prev);
}
int main(void) {
  for (int i = 0; i < 16; i++) root = insert(root, i * 7 % 16);
  int prev = -1;
  if (!check(root, &prev)) return 1;
  return prev == 15 && root->height == 5 ? 42 : 2;
}
