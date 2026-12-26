/* C17 6.4.7p3: a " between the < and the first > is undefined, whatever is behind the >, so that the line is not
   macro-replaced (6.10.2p4) */
#define F(x) stddef.h
#include <F("b>c")>
int main(void) { return 0; }
