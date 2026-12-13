/* An index outside an array that is a member: the next member is not an
   element of it (C17 6.5.6p8). */
struct s { int v[2]; int next; };
int main(void) {
    struct s a = {{1, 2}, 3};
    int i = 2;
    a.v[i] = 5;
    return a.next;
}
