/* Linkage (C17 6.2.2): what the three translation units share. */
#ifndef COMMON_H
#define COMMON_H

typedef int (*fn)(void);

/* external linkage: one object, one function for the program */
extern int shared;
extern const char *const word;
int next(void);
fn address_of_next(void);
int first_value(void);
int second_value(void);
int third_value(void);

/* internal linkage: an object and a function of each unit */
static int calls;
static int count(void) { static int n; calls++; return ++n; }

#endif
