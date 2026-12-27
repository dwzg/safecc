/* C17 7.1.3p1, p2: the implementation has objects of such names; this program also reads and modifies one unsequenced (6.5p2) */
int main(void) { int __safecc_tmp = 1; return __safecc_tmp++ + __safecc_tmp; }
