/* C17 6.7.1p3: in a block _Thread_local comes with static or extern */
void f(void) { _Thread_local int x; }
int main(void) { return 0; }
