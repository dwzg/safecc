/* Inline functions (C17 6.7.4). */
#ifndef SQ_H
#define SQ_H

/* an inline definition in every unit that includes this (6.7.4p7) */
inline int square(int x) { return x * x; }

/* internal linkage: a function of each unit */
static inline int inc(int x) { return x + 1; }

int use_square(int x);
int (*square_address(void))(int);

#endif
