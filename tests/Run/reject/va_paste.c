/* C17 6.10.3p5: __VA_ARGS__ made by ## */
#define C(a, b) a ## b
#define S(x) #x
#define T(x) S(x)
int main(void) { return sizeof T(C(__VA_, ARGS__)) - 12; }
