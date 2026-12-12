/* C17 6.8.5p3: the declaration of a for statement declares auto or register objects */
int main(void) { for (static int i = 0; i < 2; i++) { } return 0; }
