/* Exercises from chapter 1 and 2, all in one program */

#define LOWER 0
#define UPPER 300
#define STEP  20
#define YES 1
#define NO  0

int nl, nw, nc;                 /* lines, words, chars */
int ndigit[10];
char line[100];
char text[] = "now is the time\nfor all good men 1 2 3\nto come to the aid 1989\n";

int length(s)
char s[];
{
    int i;

    i = 0;
    while (s[i] != '\0')
        ++i;
    return i;
}

/* reverse the string s in place */
void reverse(s)
char s[];
{
    int c, i, j;

    for (i = 0, j = length(s) - 1; i < j; i++, j--) {
        c = s[i];
        s[i] = s[j];
        s[j] = c;
    }
}

/* convert n to characters in s */
void itoa10(n, s)
int n;
char s[];
{
    int i, sign;

    if ((sign = n) < 0)
        n = -n;
    i = 0;
    do {
        s[i++] = n % 10 + '0';
    } while ((n /= 10) > 0);
    if (sign < 0)
        s[i++] = '-';
    s[i] = '\0';
    reverse(s);
}

void count(void)
{
    int i, c, inword;

    inword = NO;
    nl = nw = nc = 0;
    for (i = 0; (c = text[i]) != '\0'; ++i) {
        ++nc;
        if (c == '\n')
            ++nl;
        if (c >= '0' && c <= '9')
            ++ndigit[c - '0'];
        if (c == ' ' || c == '\n' || c == '\t')
            inword = NO;
        else if (inword == NO) {
            inword = YES;
            ++nw;
        }
    }
}

int main(void)
{
    int fahr, celsius, sum, i;

    sum = 0;
    for (fahr = LOWER; fahr <= UPPER; fahr = fahr + STEP) {
        celsius = 5 * (fahr - 32) / 9;
        itoa10(celsius, line);
        sum = sum + length(line);       /* width of the table */
    }

    count();
    for (i = 0; i < 10; ++i)
        sum = sum + i * ndigit[i];

    itoa10(-472, line);
    if (line[0] != '-' || line[3] != '2' || line[4] != '\0')
        return 1;

    return sum + nl + nw + nc;
}
