/* Insertion sort and selection sort of an array of integers, as in a
   first course on algorithms; the result is checked to be sorted. */
#define N 16

static void insertion_sort(int a[], int n) {
  for (int i = 1; i < n; i++) {
    int key = a[i];
    int j = i - 1;
    while (j >= 0 && a[j] > key) {
      a[j + 1] = a[j];
      j--;
    }
    a[j + 1] = key;
  }
}

static void selection_sort(int a[], int n) {
  for (int i = 0; i < n - 1; i++) {
    int min = i;
    for (int j = i + 1; j < n; j++)
      if (a[j] < a[min]) min = j;
    if (min != i) {
      int t = a[i];
      a[i] = a[min];
      a[min] = t;
    }
  }
}

static int is_sorted(const int a[], int n) {
  for (int i = 1; i < n; i++)
    if (a[i - 1] > a[i]) return 0;
  return 1;
}

int main(void) {
  int a[N] = {42, -7, 13, 0, 99, 5, 5, -20, 64, 3, 17, 8, 1, 77, -1, 30};
  int b[N];
  for (int i = 0; i < N; i++) b[i] = a[N - 1 - i] * 3 % 50;
  insertion_sort(a, N);
  selection_sort(b, N);
  if (!is_sorted(a, N) || !is_sorted(b, N)) return 1;
  int sum = 0;
  for (int i = 0; i < N; i++) sum += (i + 1) * (a[i] + b[i]);
  return sum % 200;
}
