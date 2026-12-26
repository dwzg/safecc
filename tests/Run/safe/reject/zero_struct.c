/* A structure whose address is not taken and that is assigned in part (C17 6.3.2.1p2). */
struct s { int a, b; };
static int f(struct s s) { return s.a; }
int main(void) {
    struct s s;
    s.a = 1;
    return f(s);
}
