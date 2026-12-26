/* C17 6.7.1p2: one storage-class specifier, but for _Thread_local with static or extern */
void f(void) { register _Thread_local int y; } int main(void) { return 0; }
