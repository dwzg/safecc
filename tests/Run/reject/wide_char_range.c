/* C17 6.4.4.4p9: an escape sequence out of the range of wchar_t, before another character. */
int main(void) { return L'\x123456789\n'; }
