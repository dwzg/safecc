/* A function of another type in a table (C17 6.3.2.3p8): a call through the
   pointer would be undefined. */
static int one(int x) { return x; }
static int (*const table[1])(void) = {(int (*)(void))one};
int main(void) { return table[0](); }
