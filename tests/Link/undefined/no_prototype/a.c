/* C17 6.7.6.3p15: a type without a prototype is not compatible with one
whose parameter type is changed by the default argument promotions. */
int f();
int main(void) { return f(1); }
