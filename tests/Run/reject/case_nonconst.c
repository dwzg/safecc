/* C17 6.8.4.2p3: a case label that is not an integer constant expression */
int main(void) { int n = 1; switch (1) { case n: return 0; } return 1; }
