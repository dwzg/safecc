/* A string literal used as a pointer (C17 6.4.5p6, 6.3.2.1p3): pointers
   are not in the profile. */
int main(void) {
    const char *s = "abc";
    return s[1];
}
