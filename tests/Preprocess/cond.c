/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Conditional inclusion (C17 6.10.1): nesting, skipped groups, #if arithmetic. */
#define ONE 1
#define EMPTY
#define F(x) (x + 1)
#if 0
#garbage directive in a skipped group
#if 1
nested_skipped
#else
nested_skipped_else
#endif
#elif ONE
a1
#  if F(1) == 2
a2
#  elif 1/0
#  endif
#else
a3
#endif
#ifndef ONE
b1
#elif defined ONE && defined(ONE) && !defined(TWO)
b2
#endif
#if -1 < 0u
c1_wrong
#else
c1
#endif
#if (0u - 1) == 18446744073709551615u && ~0u == 0xffffffffffffffff
c2
#endif
#if (1 ? -1 : 0u) > 0 && (0 ? 1u : -1) > 0
c3
#endif
#if 0 && (1 / 0) || 1
c4
#endif
#if 1 || (1 % 0)
c5
#endif
#if 7 / -2 == -3 && 7 % -2 == 1 && -7 >> 1 == -4 && (1u << 63) == 0x8000000000000000
c6
#endif
#if 'a' == 97 && '\n' == 10 && '\377' == 255 && L'\x41' == 65 && '\0' == 0
c7
#endif
#if 0x7fffffffffffffff + 0 > 0 && 0xffffffffffffffff > 0 && 0777 == 511 && 10ull == 10
c8
#endif
#if undefined_identifier == 0 && EMPTY 1
c9
#endif
#if (2 || 3) == 1 && (2 && 3) == 1 && (5 & 3) == 1 && (5 | 3) == 7 && (5 ^ 3) == 6
c10
#endif
#if 1
# if 0
# elif 0
# elif 1
d1
# elif 1
d_wrong
# else
d_wrong
# endif
#endif
#
EMPTY # define NOT_A_DIRECTIVE 1
NOT_A_DIRECTIVE
/* a comma where nothing is evaluated (C17 6.6p3), and types (6.10.1p4) */
#if (1 || (2, 3)) && (1 ? 1 : (2, 3)) && (0 ? 1, 2 : 3)
e1
#endif
#if (u'a' - 98) > 0 && (U'a' - 98) > 0 && L'\xffffffff' < 0
e2
#endif
#if 1 + 2 * 3 == 7 && 1 | 2 ^ 3 & 1 && (10 - 3 - 2) == 5 && (1 << 2 + 1) == 8 && 1 < 2 == 1 && - - 1 == 1 && !~-1
e3
#endif
#if __LINE__ == 85 && defined __LINE__ && defined ( __FILE__ ) && !defined ( \
  __VA_OPT__)
e4
#endif
#if 0
# if 1
#  else junk
# endif junk
# ifdef 3
# else
# elif_not 3
# define
# include
# 77
# endif
#endif
e5
#if 0 ? 1/0 : 2 ? 3 : 1/0
e6
#endif
#if 1 ? 0 ? 0 : 1 : 0
e7
#endif
#if 0
This isn't C, and " is no string; it's skipped.
#error can't happen
#if don't
#endif
#elif 1
quotes1
#elif won't
#else
isn't
#endif
