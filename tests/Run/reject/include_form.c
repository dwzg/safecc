/* C17 6.10.2p4: a line with the form of a header name is not macro-replaced; a " in it is undefined (6.4.7p3) */
#define F(x) stddef.h
#include <F("a")>
int main(void) { return 0; }
