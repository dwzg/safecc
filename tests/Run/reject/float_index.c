/* C17 6.5.2.1p1: a subscript has integer type */
int main(void) { int t[4] = { 0 }; double i = 1; return t[i]; }
