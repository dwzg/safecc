/* C17 6.4.7p3: so is a slash with a star; phase 3 looks for the header name first (6.4p4) */
#define a stddef.h>
#include <a/*b>*/
int main(void) { return 0; }
