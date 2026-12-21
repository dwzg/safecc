/* Integer matrices: product, transpose, trace and the determinant of a
   3 by 3 matrix by cofactors. */
#define N 3

static void mat_mul(int a[N][N], int b[N][N], int c[N][N]) {
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      int s = 0;
      for (int k = 0; k < N; k++) s += a[i][k] * b[k][j];
      c[i][j] = s;
    }
}

static void transpose(int a[N][N]) {
  for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++) {
      int t = a[i][j];
      a[i][j] = a[j][i];
      a[j][i] = t;
    }
}

static int trace(int a[N][N]) {
  int t = 0;
  for (int i = 0; i < N; i++) t += a[i][i];
  return t;
}

static int det3(int m[N][N]) {
  return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
       - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
       + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
}

int main(void) {
  int a[N][N] = {{2, 0, 1}, {1, 3, 2}, {1, 1, 1}};
  int b[N][N] = {{1, 2, 0}, {0, 1, 4}, {5, 0, 1}};
  int c[N][N];
  mat_mul(a, b, c);
  int d = det3(c);
  if (d != det3(a) * det3(b)) return 1;
  transpose(c);
  return trace(c) + d;
}
