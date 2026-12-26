/* C17 6.4.4.4p9: the same in a directive (6.10.1p4). */
#if L'\x123456789\n' == 10
int main(void) { return 0; }
#endif
