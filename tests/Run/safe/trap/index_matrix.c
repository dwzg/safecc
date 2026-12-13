/* The second index is outside its row, although the element is inside
   the array of arrays (C17 6.5.2.1p2, 6.5.6p8, J.2: `a[1][7]` for
   `int a[4][5]`). */
static int m[2][3] = {{1, 2, 3}, {4, 5, 6}};
int main(void) {
    int s = 0;
    for (int j = 0; j < 4; j++) s += m[0][j];
    return s;
}
