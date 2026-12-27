/* nw.c: global alignment (Needleman-Wunsch) with affine gaps after Gotoh */
#define MAXLEN 64
#define NEG (-100000)
#define MAX2(a,b) ((a) > (b) ? (a) : (b))
#define MAX3(a,b,c) MAX2(MAX2(a,b),c)

static int M[MAXLEN+1][MAXLEN+1], X[MAXLEN+1][MAXLEN+1], Y[MAXLEN+1][MAXLEN+1];
static const int gap_open = -5, gap_extend = -1;

/*                                A   C   G   T   transitions cost less */
static const int score[4][4] = { {  2, -3, -1, -3 },
                                 { -3,  2, -3, -1 },
                                 { -1, -3,  2, -3 },
                                 { -3, -1, -3,  2 } };

struct alignment {
    char a[2*MAXLEN+1], b[2*MAXLEN+1];
    int len, score, matches, gaps;
};

static int base_index(char c)
{
    switch (c) {
    case 'A': return 0;
    case 'C': return 1;
    case 'G': return 2;
    default:  return 3;
    }
}

static void align(const char *s, const char *t, struct alignment *out)
{
    int n = 0, m = 0, i, j, k;
    char state;

    while (s[n]) n++;
    while (t[m]) m++;

    M[0][0] = 0; X[0][0] = Y[0][0] = NEG;
    for (i = 1; i <= n; i++) { M[i][0] = Y[i][0] = NEG; X[i][0] = gap_open + (i-1)*gap_extend; }
    for (j = 1; j <= m; j++) { M[0][j] = X[0][j] = NEG; Y[0][j] = gap_open + (j-1)*gap_extend; }
    for (i = 1; i <= n; i++)
        for (j = 1; j <= m; j++) {
            int sub = score[base_index(s[i-1])][base_index(t[j-1])];
            M[i][j] = sub + MAX3(M[i-1][j-1], X[i-1][j-1], Y[i-1][j-1]);
            X[i][j] = MAX3(M[i-1][j] + gap_open, X[i-1][j] + gap_extend, Y[i-1][j] + gap_open);
            Y[i][j] = MAX3(M[i][j-1] + gap_open, Y[i][j-1] + gap_extend, X[i][j-1] + gap_open);
        }

    /* traceback from the end, reversed afterwards */
    out->score = MAX3(M[n][m], X[n][m], Y[n][m]);
    state = out->score == M[n][m] ? 'M' : out->score == X[n][m] ? 'X' : 'Y';
    out->len = out->matches = out->gaps = 0;
    for (i = n, j = m; i > 0 || j > 0; out->len++) {
        k = out->len;
        if (state == 'M') {
            int prev = M[i][j] - score[base_index(s[i-1])][base_index(t[j-1])];
            i--; j--;
            out->a[k] = s[i]; out->b[k] = t[j];
            out->matches += s[i] == t[j];
            state = prev == M[i][j] ? 'M' : prev == X[i][j] ? 'X' : 'Y';
        } else if (state == 'X') {
            int here = X[i][j];
            i--;
            out->a[k] = s[i]; out->b[k] = '-'; out->gaps++;
            state = here == M[i][j] + gap_open ? 'M' : here == X[i][j] + gap_extend ? 'X' : 'Y';
        } else {
            int here = Y[i][j];
            j--;
            out->a[k] = '-'; out->b[k] = t[j]; out->gaps++;
            state = here == M[i][j] + gap_open ? 'M' : here == Y[i][j] + gap_extend ? 'Y' : 'X';
        }
    }
    for (i = 0, j = out->len - 1; i < j; i++, j--) {
        char c = out->a[i]; out->a[i] = out->a[j]; out->a[j] = c;
        c = out->b[i]; out->b[i] = out->b[j]; out->b[j] = c;
    }
    out->a[out->len] = out->b[out->len] = '\0';
}

int main(void)
{
    static const char *ref = "ACGTTAGCCATGGATTACAGGCTTAACGT";
    static const char *reads[] = { "ACGTTAGCCATGGATTACAGGCTTAACGT", "ACGTTAGCGGATTACAGGCTAACGT",
                                   "ATGTTAACCATGGATCACAGGTTTAAGT", "GATTACA" };
    static struct alignment al;
    unsigned h = 7;

    for (int r = 0; r < 4; r++) {
        align(ref, reads[r], &al);
        if (r == 0 && (al.score != 58 || al.matches != 29 || al.gaps != 0)) return 1;
        h = h * 31 + (unsigned)(al.score + 200) + (unsigned)al.matches * 3 + (unsigned)al.gaps;
        for (int k = 0; k < al.len; k++)
            h = (h * 5 + (unsigned)al.b[k]) % 1000003;
    }
    return (int)(h % 256);
}
