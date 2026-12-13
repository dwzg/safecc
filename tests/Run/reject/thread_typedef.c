/* C17 6.7.1p2: one storage-class specifier, but for _Thread_local with static or extern */
typedef _Thread_local int T;
int main(void) { return 0; }
