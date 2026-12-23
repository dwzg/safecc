union { int i; char c; } u; int main(void){ return (u.i = 1) + u.c; }
