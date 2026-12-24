/* main returns a negative value: the exit status is its low 8 bits, 251
   (C17 5.1.2.2.3; wait on Linux). */
int main(void) { return -5; }
