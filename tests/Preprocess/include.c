/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* #include (C17 6.10.2): quoted names, include guards, computed names. */
#include "inc.h"
#include "inc.h"
#define HDR "inc.h"
#include HDR
int x = FROM_HEADER; const char *g = __FILE__; int l = __LINE__;
