/* The tag that the first declaration of f declares has the scope of the prototype (C17 6.2.1p4, 6.7p4). */
int f(struct n (*p)[2]); struct n { int a; }; int f(struct n (*p)[2]) { return 0; } int main(void) { struct n v[2]; return f(&v); }
