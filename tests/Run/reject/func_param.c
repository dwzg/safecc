/* C17 7.1.3p2: a declaration of __func__, which 6.4.2.2p1 reserves */
int f(int __func__) { return 0; }
int main(void) { return f(0); }
