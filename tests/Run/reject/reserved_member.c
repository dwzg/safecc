/* C17 7.1.3p1, p2: a member with a name of the implementation */
struct s { int __safecc_a; }; int main(void) { struct s s = {0}; return s.__safecc_a; }
