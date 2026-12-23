struct s { unsigned a : 3, b : 3; } s; int main(void){ return (s.a = 1) + (s.a = 2); }
