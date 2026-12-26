/* C17 6.8.5p3: the declaration of a for statement declares objects with auto or register */
int main(void) { for (static _Thread_local int i = 0; i < 1; i++) ; return 0; }
