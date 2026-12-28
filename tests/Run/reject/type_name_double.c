/* A cast from a floating type to a pointer to a function (C17 6.5.4p4). */
int main(void) { return (int (*)(int))1.0 != 0; }
