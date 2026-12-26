/* C17 6.10.1p6: in a group that is skipped only the names of the directives count, so __VA_ARGS__ may
   stand anywhere (6.10.3p5 is for what is processed). */
#if 0
#pragma __VA_ARGS__
#define __VA_ARGS__ 1
#undef __VA_ARGS__
#ifdef __VA_ARGS__
#elif __VA_ARGS__
#endif
#line __VA_ARGS__
#include __VA_ARGS__
#error __VA_ARGS__
__VA_ARGS__
#else
#define V(...) (0, __VA_ARGS__)
#endif
int main(void) { return V(1, 2) - 2; }
