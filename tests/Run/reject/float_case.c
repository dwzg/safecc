/* C17 6.8.4.2p3: a case label has an integer constant expression */
int main(void) { int x = 1; switch (x) { case 1.0: return 1; } return 0; }
