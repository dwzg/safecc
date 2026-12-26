/* Structures with pointers as values (C17 6.5.16.1p2, 6.5.2.2p4,
   6.8.6.4p3), and structures and arrays of automatic storage duration
   that hold pointers to objects of static storage duration. */
struct item { int w; };
struct pair { struct item *first, *second; int n; };
static struct item items[4] = {{1}, {2}, {4}, {8}};
static struct pair saved[2];

static struct pair make(int i, int j) {
  struct pair p;
  p.first = &items[i];
  p.second = &items[j];
  p.n = i + j;
  return p;
}
static struct pair swap(struct pair p) {
  struct item *t = p.first;
  p.first = p.second;
  p.second = t;
  return p;
}
static int weight(const struct pair *p) { return p->first->w * 10 + p->second->w; }

int main(void) {
  struct pair p = make(1, 3), q;
  if (weight(&p) != 28) return 1;
  q = swap(p);
  if (weight(&q) != 82 || q.first == p.first || q.first != p.second) return 2;
  saved[1] = q;
  saved[0] = saved[1];
  saved[0].first->w = 5;
  if (items[3].w != 5 || weight(&saved[1]) != 52) return 3;
  struct item *row[3] = {&items[0], saved[0].second};
  row[2] = row[1];
  int s = 0;
  for (int i = 0; i < 3; i++) s += row[i]->w;
  (row[1] = &items[3]), row[1]->w += 30;
  p = make(0, 1);
  return s + items[3].w + p.second->w;
}
