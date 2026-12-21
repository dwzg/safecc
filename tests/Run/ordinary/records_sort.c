/* Sorting records by a key with a comparison function passed as a
   pointer, as with qsort: a shell sort of student records. */
struct student {
  int id;
  int grade;
};

typedef int (*compare_fn)(const struct student *, const struct student *);

static int by_grade_desc(const struct student *a, const struct student *b) {
  if (a->grade != b->grade) return b->grade - a->grade;
  return a->id - b->id;
}

static int by_id(const struct student *a, const struct student *b) { return a->id - b->id; }

static void shell_sort(struct student *v, int n, compare_fn cmp) {
  for (int gap = n / 2; gap > 0; gap /= 2)
    for (int i = gap; i < n; i++)
      for (int j = i - gap; j >= 0 && cmp(&v[j], &v[j + gap]) > 0; j -= gap) {
        struct student t = v[j];
        v[j] = v[j + gap];
        v[j + gap] = t;
      }
}

int main(void) {
  struct student s[8] = {{7, 81}, {3, 95}, {5, 67}, {1, 95}, {8, 74}, {2, 88}, {6, 81}, {4, 59}};
  shell_sort(s, 8, by_grade_desc);
  if (s[0].id != 1 || s[1].id != 3 || s[7].grade != 59) return 1;
  int rank = 0;
  for (int i = 0; i < 8; i++) rank = rank * 3 + s[i].id;
  shell_sort(s, 8, by_id);
  for (int i = 0; i < 8; i++)
    if (s[i].id != i + 1) return 2;
  return rank % 256;
}
