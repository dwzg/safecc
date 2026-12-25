/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* #include (C17 6.10.2): quoted names, include guards, computed names. */
#include "inc.h"
#include "inc.h"
#define HDR "inc.h"
#include HDR
int x = FROM_HEADER; const char *g = __FILE__; int l = __LINE__;
/* the file is searched for beside the one that has the directive, whatever
   name #line gives (6.10.2p3) */
#line 3 "sub/other.c"
#include "inc.h"
#include "sub/first.h" /* c */ // d
const char *k = __FILE__;
#define ident(x) #x
#define header(x) ident(x.h)
#include header(inc)
