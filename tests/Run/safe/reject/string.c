/* A string literal is an array of static storage duration (C17 6.4.5p6),
   so a pointer of the function may point to its first character
   (6.3.2.1p3); but such a pointer points to one object, and a subscript
   of it (6.5.2.1p2) is not in the profile. */
int main(void) {
    const char *s = "abc";
    return s[1];
}
