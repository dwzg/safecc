/* A union whose members overlap in part (C17 6.7.2.1p16): the int is
   half of the long long, so a store to one leaves part of the other as
   it was. */
union u { long long l; int i; };
int main(void) { union u v; v.i = 1; return (int)v.l; }
