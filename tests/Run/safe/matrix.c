/* Arrays of arrays (C17 6.5.2.1p3, 6.7.9p20): every index is checked for
   its array. */
static int a[3][4] = {{1, 2, 3, 4}, {5, 6, 7, 8}, {9, 10, 11, 12}};
static int t[4][3];
static const unsigned char id[2][2] = {{1, 0}, {0, 1}};

static int trace(void) {
    int s = 0;
    for (int i = 0; i < 3; i++) s += a[i][i];
    return s;
}

int main(void) {
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 4; j++) t[j][i] = a[i][j];
    int p[2][2] = {{0, 0}, {0, 0}};
    int q[2][2] = {{1, 2}, {3, 4}};
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            for (int k = 0; k < 2; k++) p[i][j] += q[i][k] * id[k][j];
    int c[2][2][2];
    c[0][0][0] = 1; c[0][0][1] = 2; c[0][1][0] = 3; c[0][1][1] = 4;
    c[1][0][0] = 5; c[1][0][1] = 6; c[1][1][0] = 7; c[1][1][1] = 8;
    int n = 1;
    c[n][n][0] += c[0][n][n];
    /* 18 + 7 + 4 + 11 + (int)sizeof a / (int)sizeof a[0] = 43 */
    return trace() + t[2][1] + p[1][1] + c[1][1][0] + (int)(sizeof a / sizeof a[0]);
}
