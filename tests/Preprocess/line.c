/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* __LINE__ and __FILE__ (C17 6.10.8.1), with line splices and #line (6.10.4). */
int a = __LINE__;
int b = \
__LINE__;
/* a comment
   over lines */ int c = __LINE__;
#line 100
int d = __LINE__;
#line 200 "renamed.c"
int e = __LINE__; const char *f = __FILE__;
#define L __LINE__
#define LINE_NO 300
#line LINE_NO
int g = L;
#line 010
int h = __LINE__;
#line 50 "a\\b\"c.c"
int i = __LINE__; const char *j = __FILE__;
