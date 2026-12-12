/* C17 6.7.9p2: more initializers than the compound literal has elements */
int main(void) { return (int[2]){ 1, 2, 3 }[0]; }
