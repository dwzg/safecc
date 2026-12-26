/* C17 6.7.1p4: _Thread_local is not for a function */
typedef int F(void); _Thread_local F f; int main(void) { return 0; }
