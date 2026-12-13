/* A function that reads the object a parameter points to before it
   assigns it is no out-parameter: the address of an object that is not
   assigned is not passed to it (C17 6.3.2.1p2). */
static void inc(int *p) { *p = *p + 1; }
int main(void) {
    int x;
    inc(&x);
    return x;
}
