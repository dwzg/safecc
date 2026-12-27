/* C17 7.1.3p1, p2: a tag of the implementation, which has a structure of this name for 64-bit integers on RV32 */
struct __safecc_ll { int a; }; int main(void) { struct __safecc_ll s = {0}; return s.a; }
