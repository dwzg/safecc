/* C17 6.7.6.3p2: the only storage-class specifier of a parameter is register */
void g(_Thread_local int a);
int main(void) { return 0; }
