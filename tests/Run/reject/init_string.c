/* C17 6.7.9p2: a string literal longer than the array */
int main(void) { char a[2] = "abc"; return a[0]; }
