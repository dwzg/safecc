struct b { unsigned n : 12; } v[3]; int main(void) { return v[v[0].n].n = v[0].n++; }
