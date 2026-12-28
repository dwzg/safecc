/* 6.7.6.3p15, 6.7p4: the prototype asks for a type that is not a promoted one,
   which a definition with an identifier list does not agree with. */
int f(char c);
int f(c) char c; { return c; }
int main(void) { return f(1); }
