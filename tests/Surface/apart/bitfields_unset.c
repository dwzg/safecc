/* The value of a bit-field that has none (C17 6.3.2.1p2, 6.7.9p10): undefined,
   as the object could have been declared with register. */
struct reg { unsigned en : 1, div : 7; };
int main(void) { struct reg r; r.en = 1; return r.div; }
