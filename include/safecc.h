/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* <safecc.h> for other compilers. `__counted_by(n)` is a keyword of
   safecc, which has this header built in; for another compiler it is a
   macro that expands to nothing, and a program with it is a program of
   the standard. */
#ifndef __safecc__
#ifndef __counted_by
#define __counted_by(n)
#endif
#endif
