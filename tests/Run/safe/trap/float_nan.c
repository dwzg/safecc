/* A conversion to an integer type that does not have the value (C17 6.3.1.4p1). */
int main(void) { double z = 0; float q = z / z; return (short)q; }
