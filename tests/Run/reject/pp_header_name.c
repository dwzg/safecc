/* C17 6.4.7p3: a header name with // in it, which is undefined */
#include "sub//empty.h"
int main(void) { return 0; }
