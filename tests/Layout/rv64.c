/* The layout of structures and unions with bit-fields (C17 6.7.2.1p11,
   implementation-defined) on RV64 (LP64): sizes, alignments and the offsets of
   the members that are no bit-fields, as the RISC-V psABI has them. The
   numbers are those of clang for this target, which scripts/difftest-run.sh
   checks again where clang has the target. Written by
   scripts/gen-layout-tests.py. */
#include <stddef.h>
struct s0 {
  unsigned long m0;
  long b1 : 25;
  unsigned char m2;
  long b3 : 13;
};
_Static_assert(sizeof(struct s0) == 16, "size s0");
_Static_assert(_Alignof(struct s0) == 8, "align s0");
_Static_assert(offsetof(struct s0, m0) == 0, "off s0.m0");
_Static_assert(offsetof(struct s0, m2) == 12, "off s0.m2");
struct s1 {
  signed char b0 : 1;
  long long m1;
};
_Static_assert(sizeof(struct s1) == 16, "size s1");
_Static_assert(_Alignof(struct s1) == 8, "align s1");
_Static_assert(offsetof(struct s1, m1) == 8, "off s1.m1");
struct s2 {
  _Bool  : 1;
  unsigned long  : 0;
  short b2 : 11;
  long  : 30;
  unsigned long long  : 0;
  signed char b5 : 2;
};
_Static_assert(sizeof(struct s2) == 18, "size s2");
_Static_assert(_Alignof(struct s2) == 2, "align s2");
struct s3 {
  short  : 0;
  long long m1;
  unsigned b2 : 5;
};
_Static_assert(sizeof(struct s3) == 16, "size s3");
_Static_assert(_Alignof(struct s3) == 8, "align s3");
_Static_assert(offsetof(struct s3, m1) == 0, "off s3.m1");
struct s4 {
  unsigned long long  : 7;
  long b1 : 54;
  signed char  : 5;
  int b3 : 27;
  signed char b4 : 1;
  char b5 : 4;
  long b6 : 17;
};
_Static_assert(sizeof(struct s4) == 16, "size s4");
_Static_assert(_Alignof(struct s4) == 8, "align s4");
union s5 {
  signed char b0 : 1;
  unsigned short m1;
  long long b2 : 27;
  unsigned char b3 : 2;
};
_Static_assert(sizeof(union s5) == 8, "size s5");
_Static_assert(_Alignof(union s5) == 8, "align s5");
_Static_assert(offsetof(union s5, m1) == 0, "off s5.m1");
union s6 {
  short  : 0;
  long long b1 : 10;
};
_Static_assert(sizeof(union s6) == 8, "size s6");
_Static_assert(_Alignof(union s6) == 8, "align s6");
struct s7 {
  long long  : 0;
  int b1 : 31;
};
_Static_assert(sizeof(struct s7) == 4, "size s7");
_Static_assert(_Alignof(struct s7) == 4, "align s7");
struct s8 {
  unsigned  : 15;
  long long  : 26;
  char z;
};
_Static_assert(sizeof(struct s8) == 7, "size s8");
_Static_assert(_Alignof(struct s8) == 1, "align s8");
_Static_assert(offsetof(struct s8, z) == 6, "off s8.z");
struct s9 {
  long b0 : 14;
  signed char b1 : 4;
  _Bool m2;
  unsigned short b3 : 16;
};
_Static_assert(sizeof(struct s9) == 8, "size s9");
_Static_assert(_Alignof(struct s9) == 8, "align s9");
_Static_assert(offsetof(struct s9, m2) == 3, "off s9.m2");
struct s10 {
  _Bool m0;
  unsigned char b1 : 2;
};
_Static_assert(sizeof(struct s10) == 2, "size s10");
_Static_assert(_Alignof(struct s10) == 1, "align s10");
_Static_assert(offsetof(struct s10, m0) == 0, "off s10.m0");
struct s11 {
  _Bool b0 : 1;
  short  : 12;
};
_Static_assert(sizeof(struct s11) == 2, "size s11");
_Static_assert(_Alignof(struct s11) == 1, "align s11");
struct s12 {
  signed char b0 : 6;
  unsigned long long m1;
};
_Static_assert(sizeof(struct s12) == 16, "size s12");
_Static_assert(_Alignof(struct s12) == 8, "align s12");
_Static_assert(offsetof(struct s12, m1) == 8, "off s12.m1");
struct s13 {
  long long  : 0;
  int m1;
};
_Static_assert(sizeof(struct s13) == 4, "size s13");
_Static_assert(_Alignof(struct s13) == 4, "align s13");
_Static_assert(offsetof(struct s13, m1) == 0, "off s13.m1");
struct s14 {
  long long b0 : 40;
};
_Static_assert(sizeof(struct s14) == 8, "size s14");
_Static_assert(_Alignof(struct s14) == 8, "align s14");
struct s15 {
  signed char b0 : 1;
};
_Static_assert(sizeof(struct s15) == 1, "size s15");
_Static_assert(_Alignof(struct s15) == 1, "align s15");
union s16 {
  _Bool m0;
  int b1 : 5;
  unsigned m2;
  char m3;
  long long b4 : 49;
  long long  : 0;
};
_Static_assert(sizeof(union s16) == 8, "size s16");
_Static_assert(_Alignof(union s16) == 8, "align s16");
_Static_assert(offsetof(union s16, m0) == 0, "off s16.m0");
_Static_assert(offsetof(union s16, m2) == 0, "off s16.m2");
_Static_assert(offsetof(union s16, m3) == 0, "off s16.m3");
struct s17 {
  unsigned short m0;
};
_Static_assert(sizeof(struct s17) == 2, "size s17");
_Static_assert(_Alignof(struct s17) == 2, "align s17");
_Static_assert(offsetof(struct s17, m0) == 0, "off s17.m0");
union s18 {
  _Bool m0;
  long b1 : 11;
  unsigned long m2;
  char  : 0;
};
_Static_assert(sizeof(union s18) == 8, "size s18");
_Static_assert(_Alignof(union s18) == 8, "align s18");
_Static_assert(offsetof(union s18, m0) == 0, "off s18.m0");
_Static_assert(offsetof(union s18, m2) == 0, "off s18.m2");
struct s19 {
  signed char b0 : 8;
  unsigned short m1;
  int b2 : 13;
  unsigned long b3 : 57;
  long m4;
  int b5 : 28;
};
_Static_assert(sizeof(struct s19) == 32, "size s19");
_Static_assert(_Alignof(struct s19) == 8, "align s19");
_Static_assert(offsetof(struct s19, m1) == 2, "off s19.m1");
_Static_assert(offsetof(struct s19, m4) == 16, "off s19.m4");
struct s20 {
  short m0;
  unsigned b1 : 14;
  unsigned char b2 : 1;
  _Bool b3 : 1;
  signed char b4 : 4;
  unsigned b5 : 21;
  _Bool m6;
};
_Static_assert(sizeof(struct s20) == 12, "size s20");
_Static_assert(_Alignof(struct s20) == 4, "align s20");
_Static_assert(offsetof(struct s20, m0) == 0, "off s20.m0");
_Static_assert(offsetof(struct s20, m6) == 8, "off s20.m6");
struct s21 {
  int  : 0;
  long long b1 : 46;
  unsigned short b2 : 5;
  unsigned  : 0;
};
_Static_assert(sizeof(struct s21) == 8, "size s21");
_Static_assert(_Alignof(struct s21) == 8, "align s21");
struct s22 {
  unsigned char m0;
  unsigned long long  : 0;
};
_Static_assert(sizeof(struct s22) == 8, "size s22");
_Static_assert(_Alignof(struct s22) == 1, "align s22");
_Static_assert(offsetof(struct s22, m0) == 0, "off s22.m0");
struct s23 {
  int m0;
  unsigned long long b1 : 33;
  unsigned char m2;
  long  : 0;
  short b4 : 6;
  unsigned m5;
};
_Static_assert(sizeof(struct s23) == 24, "size s23");
_Static_assert(_Alignof(struct s23) == 8, "align s23");
_Static_assert(offsetof(struct s23, m0) == 0, "off s23.m0");
_Static_assert(offsetof(struct s23, m2) == 13, "off s23.m2");
_Static_assert(offsetof(struct s23, m5) == 20, "off s23.m5");
struct s24 {
  signed char b0 : 7;
  unsigned char  : 1;
};
_Static_assert(sizeof(struct s24) == 1, "size s24");
_Static_assert(_Alignof(struct s24) == 1, "align s24");
struct s25 {
  unsigned long long m0;
  int b1 : 14;
  signed char m2;
  unsigned long long m3;
  signed char b4 : 2;
};
_Static_assert(sizeof(struct s25) == 32, "size s25");
_Static_assert(_Alignof(struct s25) == 8, "align s25");
_Static_assert(offsetof(struct s25, m0) == 0, "off s25.m0");
_Static_assert(offsetof(struct s25, m2) == 10, "off s25.m2");
_Static_assert(offsetof(struct s25, m3) == 16, "off s25.m3");
struct s26 {
  int b0 : 2;
  int  : 0;
  int b2 : 32;
  char b3 : 7;
  char b4 : 3;
};
_Static_assert(sizeof(struct s26) == 12, "size s26");
_Static_assert(_Alignof(struct s26) == 4, "align s26");
struct s27 {
  _Bool b0 : 1;
  long b1 : 29;
  long b2 : 22;
  unsigned long b3 : 33;
  unsigned short m4;
};
_Static_assert(sizeof(struct s27) == 16, "size s27");
_Static_assert(_Alignof(struct s27) == 8, "align s27");
_Static_assert(offsetof(struct s27, m4) == 14, "off s27.m4");
struct s28 {
  long long b0 : 35;
  long long b1 : 15;
  unsigned long b2 : 6;
  unsigned long m3;
  unsigned long m4;
  long long  : 0;
  unsigned char b6 : 7;
};
_Static_assert(sizeof(struct s28) == 32, "size s28");
_Static_assert(_Alignof(struct s28) == 8, "align s28");
_Static_assert(offsetof(struct s28, m3) == 8, "off s28.m3");
_Static_assert(offsetof(struct s28, m4) == 16, "off s28.m4");
struct s29 {
  unsigned b0 : 9;
  int b1 : 31;
  unsigned long  : 4;
  unsigned short b3 : 1;
  char  : 5;
  int m5;
  short  : 0;
};
_Static_assert(sizeof(struct s29) == 16, "size s29");
_Static_assert(_Alignof(struct s29) == 4, "align s29");
_Static_assert(offsetof(struct s29, m5) == 12, "off s29.m5");
union s30 {
  unsigned long b0 : 56;
};
_Static_assert(sizeof(union s30) == 8, "size s30");
_Static_assert(_Alignof(union s30) == 8, "align s30");
struct s31 {
  unsigned m0;
  long long  : 28;
  unsigned long b2 : 18;
  short m3;
  unsigned long long m4;
  unsigned char b5 : 4;
};
_Static_assert(sizeof(struct s31) == 32, "size s31");
_Static_assert(_Alignof(struct s31) == 8, "align s31");
_Static_assert(offsetof(struct s31, m0) == 0, "off s31.m0");
_Static_assert(offsetof(struct s31, m3) == 12, "off s31.m3");
_Static_assert(offsetof(struct s31, m4) == 16, "off s31.m4");
struct s32 {
  signed char  : 2;
  unsigned short b1 : 14;
};
_Static_assert(sizeof(struct s32) == 2, "size s32");
_Static_assert(_Alignof(struct s32) == 2, "align s32");
struct s33 {
  unsigned char b0 : 1;
  signed char b1 : 6;
  signed char m2;
  unsigned long long m3;
  unsigned long m4;
  short m5;
};
_Static_assert(sizeof(struct s33) == 32, "size s33");
_Static_assert(_Alignof(struct s33) == 8, "align s33");
_Static_assert(offsetof(struct s33, m2) == 1, "off s33.m2");
_Static_assert(offsetof(struct s33, m3) == 8, "off s33.m3");
_Static_assert(offsetof(struct s33, m4) == 16, "off s33.m4");
_Static_assert(offsetof(struct s33, m5) == 24, "off s33.m5");
struct s34 {
  char m0;
};
_Static_assert(sizeof(struct s34) == 1, "size s34");
_Static_assert(_Alignof(struct s34) == 1, "align s34");
_Static_assert(offsetof(struct s34, m0) == 0, "off s34.m0");
struct s35 {
  long  : 27;
  unsigned char m1;
  unsigned short m2;
  signed char  : 8;
  signed char m4;
};
_Static_assert(sizeof(struct s35) == 10, "size s35");
_Static_assert(_Alignof(struct s35) == 2, "align s35");
_Static_assert(offsetof(struct s35, m1) == 4, "off s35.m1");
_Static_assert(offsetof(struct s35, m2) == 6, "off s35.m2");
_Static_assert(offsetof(struct s35, m4) == 9, "off s35.m4");
struct s36 {
  unsigned b0 : 24;
  char  : 0;
  short b2 : 12;
  unsigned m3;
};
_Static_assert(sizeof(struct s36) == 12, "size s36");
_Static_assert(_Alignof(struct s36) == 4, "align s36");
_Static_assert(offsetof(struct s36, m3) == 8, "off s36.m3");
struct s37 {
  unsigned long m0;
};
_Static_assert(sizeof(struct s37) == 8, "size s37");
_Static_assert(_Alignof(struct s37) == 8, "align s37");
_Static_assert(offsetof(struct s37, m0) == 0, "off s37.m0");
struct s38 {
  _Bool m0;
};
_Static_assert(sizeof(struct s38) == 1, "size s38");
_Static_assert(_Alignof(struct s38) == 1, "align s38");
_Static_assert(offsetof(struct s38, m0) == 0, "off s38.m0");
struct s39 {
  long long b0 : 44;
  unsigned short  : 0;
  _Bool m2;
  unsigned b3 : 24;
};
_Static_assert(sizeof(struct s39) == 16, "size s39");
_Static_assert(_Alignof(struct s39) == 8, "align s39");
_Static_assert(offsetof(struct s39, m2) == 6, "off s39.m2");
struct s40 {
  unsigned char b0 : 2;
  int  : 0;
  int m2;
  long long b3 : 39;
  int b4 : 12;
  unsigned long b5 : 64;
  unsigned long long  : 0;
};
_Static_assert(sizeof(struct s40) == 24, "size s40");
_Static_assert(_Alignof(struct s40) == 8, "align s40");
_Static_assert(offsetof(struct s40, m2) == 4, "off s40.m2");
struct s41 {
  char  : 0;
  short b1 : 2;
  short  : 0;
  unsigned short b3 : 14;
  unsigned long b4 : 57;
};
_Static_assert(sizeof(struct s41) == 16, "size s41");
_Static_assert(_Alignof(struct s41) == 8, "align s41");
struct s42 {
  unsigned long b0 : 6;
};
_Static_assert(sizeof(struct s42) == 8, "size s42");
_Static_assert(_Alignof(struct s42) == 8, "align s42");
struct s43 {
  unsigned  : 32;
  unsigned long  : 0;
  char z;
};
_Static_assert(sizeof(struct s43) == 9, "size s43");
_Static_assert(_Alignof(struct s43) == 1, "align s43");
_Static_assert(offsetof(struct s43, z) == 8, "off s43.z");
struct s44 {
  unsigned short b0 : 12;
  unsigned long b1 : 37;
  unsigned long long m2;
  unsigned short b3 : 2;
};
_Static_assert(sizeof(struct s44) == 24, "size s44");
_Static_assert(_Alignof(struct s44) == 8, "align s44");
_Static_assert(offsetof(struct s44, m2) == 8, "off s44.m2");
union s45 {
  unsigned long long b0 : 51;
  char b1 : 6;
  signed char m2;
  short b3 : 8;
};
_Static_assert(sizeof(union s45) == 8, "size s45");
_Static_assert(_Alignof(union s45) == 8, "align s45");
_Static_assert(offsetof(union s45, m2) == 0, "off s45.m2");
union s46 {
  _Bool m0;
};
_Static_assert(sizeof(union s46) == 1, "size s46");
_Static_assert(_Alignof(union s46) == 1, "align s46");
_Static_assert(offsetof(union s46, m0) == 0, "off s46.m0");
struct s47 {
  short  : 0;
  long long  : 0;
  char  : 6;
  long b3 : 34;
  unsigned long long b4 : 18;
  unsigned short m5;
  short b6 : 10;
};
_Static_assert(sizeof(struct s47) == 16, "size s47");
_Static_assert(_Alignof(struct s47) == 8, "align s47");
_Static_assert(offsetof(struct s47, m5) == 8, "off s47.m5");
struct s48 {
  int b0 : 13;
  unsigned long long  : 32;
  unsigned long m2;
  short m3;
  char  : 0;
};
_Static_assert(sizeof(struct s48) == 24, "size s48");
_Static_assert(_Alignof(struct s48) == 8, "align s48");
_Static_assert(offsetof(struct s48, m2) == 8, "off s48.m2");
_Static_assert(offsetof(struct s48, m3) == 16, "off s48.m3");
union s49 {
  long long  : 36;
  char z;
};
_Static_assert(sizeof(union s49) == 5, "size s49");
_Static_assert(_Alignof(union s49) == 1, "align s49");
_Static_assert(offsetof(union s49, z) == 0, "off s49.z");
struct s50 {
  unsigned long long  : 48;
  char z;
};
_Static_assert(sizeof(struct s50) == 7, "size s50");
_Static_assert(_Alignof(struct s50) == 1, "align s50");
_Static_assert(offsetof(struct s50, z) == 6, "off s50.z");
struct s51 {
  short b0 : 5;
  signed char m1;
  long m2;
};
_Static_assert(sizeof(struct s51) == 16, "size s51");
_Static_assert(_Alignof(struct s51) == 8, "align s51");
_Static_assert(offsetof(struct s51, m1) == 1, "off s51.m1");
_Static_assert(offsetof(struct s51, m2) == 8, "off s51.m2");
union s52 {
  short b0 : 13;
  unsigned char b1 : 6;
  unsigned short b2 : 6;
  unsigned m3;
  long long b4 : 11;
  unsigned long b5 : 63;
  unsigned long long b6 : 2;
};
_Static_assert(sizeof(union s52) == 8, "size s52");
_Static_assert(_Alignof(union s52) == 8, "align s52");
_Static_assert(offsetof(union s52, m3) == 0, "off s52.m3");
struct s53 {
  unsigned long long b0 : 64;
  _Bool m1;
};
_Static_assert(sizeof(struct s53) == 16, "size s53");
_Static_assert(_Alignof(struct s53) == 8, "align s53");
_Static_assert(offsetof(struct s53, m1) == 8, "off s53.m1");
struct s54 {
  short b0 : 12;
  signed char b1 : 5;
};
_Static_assert(sizeof(struct s54) == 4, "size s54");
_Static_assert(_Alignof(struct s54) == 2, "align s54");
struct s55 {
  unsigned short  : 8;
  signed char b1 : 6;
  unsigned long long b2 : 25;
  _Bool b3 : 1;
  long long  : 59;
  unsigned short m5;
  short b6 : 10;
};
_Static_assert(sizeof(struct s55) == 24, "size s55");
_Static_assert(_Alignof(struct s55) == 8, "align s55");
_Static_assert(offsetof(struct s55, m5) == 16, "off s55.m5");
struct s56 {
  unsigned b0 : 6;
  int b1 : 21;
  signed char b2 : 2;
  _Bool m3;
  unsigned  : 22;
  long b5 : 43;
};
_Static_assert(sizeof(struct s56) == 16, "size s56");
_Static_assert(_Alignof(struct s56) == 8, "align s56");
_Static_assert(offsetof(struct s56, m3) == 4, "off s56.m3");
struct s57 {
  long b0 : 6;
  unsigned m1;
  unsigned long long  : 0;
  unsigned m3;
};
_Static_assert(sizeof(struct s57) == 16, "size s57");
_Static_assert(_Alignof(struct s57) == 8, "align s57");
_Static_assert(offsetof(struct s57, m1) == 4, "off s57.m1");
_Static_assert(offsetof(struct s57, m3) == 8, "off s57.m3");
struct s58 {
  unsigned long long b0 : 2;
  signed char b1 : 3;
  short m2;
  unsigned long long  : 27;
  unsigned b4 : 4;
};
_Static_assert(sizeof(struct s58) == 8, "size s58");
_Static_assert(_Alignof(struct s58) == 8, "align s58");
_Static_assert(offsetof(struct s58, m2) == 2, "off s58.m2");
struct s59 {
  signed char  : 3;
  char m1;
  char b2 : 1;
  int  : 14;
  long long b4 : 29;
  long b5 : 23;
};
_Static_assert(sizeof(struct s59) == 16, "size s59");
_Static_assert(_Alignof(struct s59) == 8, "align s59");
_Static_assert(offsetof(struct s59, m1) == 1, "off s59.m1");
struct s60 {
  unsigned long long b0 : 62;
  unsigned short b1 : 11;
  unsigned long long b2 : 62;
};
_Static_assert(sizeof(struct s60) == 24, "size s60");
_Static_assert(_Alignof(struct s60) == 8, "align s60");
struct s61 {
  char  : 7;
  unsigned long m1;
  unsigned short m2;
  char m3;
};
_Static_assert(sizeof(struct s61) == 24, "size s61");
_Static_assert(_Alignof(struct s61) == 8, "align s61");
_Static_assert(offsetof(struct s61, m1) == 8, "off s61.m1");
_Static_assert(offsetof(struct s61, m2) == 16, "off s61.m2");
_Static_assert(offsetof(struct s61, m3) == 18, "off s61.m3");
struct s62 {
  long m0;
};
_Static_assert(sizeof(struct s62) == 8, "size s62");
_Static_assert(_Alignof(struct s62) == 8, "align s62");
_Static_assert(offsetof(struct s62, m0) == 0, "off s62.m0");
union s63 {
  _Bool b0 : 1;
  unsigned char m1;
};
_Static_assert(sizeof(union s63) == 1, "size s63");
_Static_assert(_Alignof(union s63) == 1, "align s63");
_Static_assert(offsetof(union s63, m1) == 0, "off s63.m1");
struct s64 {
  unsigned long b0 : 35;
  unsigned long  : 23;
  char b2 : 3;
  unsigned char b3 : 2;
  long m4;
  signed char m5;
  long long b6 : 3;
};
_Static_assert(sizeof(struct s64) == 24, "size s64");
_Static_assert(_Alignof(struct s64) == 8, "align s64");
_Static_assert(offsetof(struct s64, m4) == 8, "off s64.m4");
_Static_assert(offsetof(struct s64, m5) == 16, "off s64.m5");
struct s65 {
  short m0;
  signed char m1;
  long b2 : 64;
  unsigned char m3;
};
_Static_assert(sizeof(struct s65) == 24, "size s65");
_Static_assert(_Alignof(struct s65) == 8, "align s65");
_Static_assert(offsetof(struct s65, m0) == 0, "off s65.m0");
_Static_assert(offsetof(struct s65, m1) == 2, "off s65.m1");
_Static_assert(offsetof(struct s65, m3) == 16, "off s65.m3");
struct s66 {
  unsigned short b0 : 15;
  unsigned long long m1;
  int  : 26;
};
_Static_assert(sizeof(struct s66) == 24, "size s66");
_Static_assert(_Alignof(struct s66) == 8, "align s66");
_Static_assert(offsetof(struct s66, m1) == 8, "off s66.m1");
struct s67 {
  signed char m0;
  char m1;
  _Bool m2;
  short  : 0;
  char m4;
  _Bool b5 : 1;
};
_Static_assert(sizeof(struct s67) == 6, "size s67");
_Static_assert(_Alignof(struct s67) == 1, "align s67");
_Static_assert(offsetof(struct s67, m0) == 0, "off s67.m0");
_Static_assert(offsetof(struct s67, m1) == 1, "off s67.m1");
_Static_assert(offsetof(struct s67, m2) == 2, "off s67.m2");
_Static_assert(offsetof(struct s67, m4) == 4, "off s67.m4");
union s68 {
  _Bool b0 : 1;
  unsigned long m1;
  unsigned short b2 : 4;
  int b3 : 31;
  _Bool b4 : 1;
};
_Static_assert(sizeof(union s68) == 8, "size s68");
_Static_assert(_Alignof(union s68) == 8, "align s68");
_Static_assert(offsetof(union s68, m1) == 0, "off s68.m1");
struct s69 {
  long long b0 : 23;
  unsigned char  : 0;
};
_Static_assert(sizeof(struct s69) == 8, "size s69");
_Static_assert(_Alignof(struct s69) == 8, "align s69");
struct s70 {
  signed char  : 0;
  signed char b1 : 6;
  unsigned m2;
  unsigned char b3 : 7;
  long b4 : 2;
  _Bool b5 : 1;
};
_Static_assert(sizeof(struct s70) == 16, "size s70");
_Static_assert(_Alignof(struct s70) == 8, "align s70");
_Static_assert(offsetof(struct s70, m2) == 4, "off s70.m2");
struct s71 {
  unsigned long b0 : 44;
  unsigned short m1;
  signed char  : 6;
  unsigned short m3;
  long long m4;
};
_Static_assert(sizeof(struct s71) == 24, "size s71");
_Static_assert(_Alignof(struct s71) == 8, "align s71");
_Static_assert(offsetof(struct s71, m1) == 6, "off s71.m1");
_Static_assert(offsetof(struct s71, m3) == 10, "off s71.m3");
_Static_assert(offsetof(struct s71, m4) == 16, "off s71.m4");
struct s72 {
  unsigned short b0 : 5;
  long long m1;
  unsigned long m2;
  _Bool m3;
  short  : 0;
};
_Static_assert(sizeof(struct s72) == 32, "size s72");
_Static_assert(_Alignof(struct s72) == 8, "align s72");
_Static_assert(offsetof(struct s72, m1) == 8, "off s72.m1");
_Static_assert(offsetof(struct s72, m2) == 16, "off s72.m2");
_Static_assert(offsetof(struct s72, m3) == 24, "off s72.m3");
struct s73 {
  signed char b0 : 7;
  _Bool  : 0;
  int b2 : 29;
  _Bool b3 : 1;
  unsigned long m4;
  unsigned char m5;
  int  : 1;
};
_Static_assert(sizeof(struct s73) == 24, "size s73");
_Static_assert(_Alignof(struct s73) == 8, "align s73");
_Static_assert(offsetof(struct s73, m4) == 8, "off s73.m4");
_Static_assert(offsetof(struct s73, m5) == 16, "off s73.m5");
union s74 {
  short m0;
  int m1;
  unsigned char b2 : 8;
};
_Static_assert(sizeof(union s74) == 4, "size s74");
_Static_assert(_Alignof(union s74) == 4, "align s74");
_Static_assert(offsetof(union s74, m0) == 0, "off s74.m0");
_Static_assert(offsetof(union s74, m1) == 0, "off s74.m1");
union s75 {
  unsigned long long b0 : 49;
  long long b1 : 3;
};
_Static_assert(sizeof(union s75) == 8, "size s75");
_Static_assert(_Alignof(union s75) == 8, "align s75");
struct s76 {
  long b0 : 16;
  long long b1 : 17;
  unsigned short b2 : 2;
  unsigned long long m3;
};
_Static_assert(sizeof(struct s76) == 16, "size s76");
_Static_assert(_Alignof(struct s76) == 8, "align s76");
_Static_assert(offsetof(struct s76, m3) == 8, "off s76.m3");
struct s77 {
  unsigned char b0 : 2;
  long b1 : 53;
  unsigned short b2 : 14;
  unsigned  : 0;
  unsigned long b4 : 54;
  char  : 0;
  _Bool b6 : 1;
};
_Static_assert(sizeof(struct s77) == 24, "size s77");
_Static_assert(_Alignof(struct s77) == 8, "align s77");
struct s78 {
  unsigned short m0;
  signed char b1 : 4;
  unsigned long m2;
  char  : 0;
  short b4 : 8;
  signed char m5;
  _Bool m6;
};
_Static_assert(sizeof(struct s78) == 24, "size s78");
_Static_assert(_Alignof(struct s78) == 8, "align s78");
_Static_assert(offsetof(struct s78, m0) == 0, "off s78.m0");
_Static_assert(offsetof(struct s78, m2) == 8, "off s78.m2");
_Static_assert(offsetof(struct s78, m5) == 17, "off s78.m5");
_Static_assert(offsetof(struct s78, m6) == 18, "off s78.m6");
struct s79 {
  unsigned long b0 : 29;
  unsigned long long m1;
  long long  : 0;
  unsigned long m3;
  signed char m4;
  long long m5;
  char b6 : 1;
};
_Static_assert(sizeof(struct s79) == 48, "size s79");
_Static_assert(_Alignof(struct s79) == 8, "align s79");
_Static_assert(offsetof(struct s79, m1) == 8, "off s79.m1");
_Static_assert(offsetof(struct s79, m3) == 16, "off s79.m3");
_Static_assert(offsetof(struct s79, m4) == 24, "off s79.m4");
_Static_assert(offsetof(struct s79, m5) == 32, "off s79.m5");
struct s80 {
  long m0;
};
_Static_assert(sizeof(struct s80) == 8, "size s80");
_Static_assert(_Alignof(struct s80) == 8, "align s80");
_Static_assert(offsetof(struct s80, m0) == 0, "off s80.m0");
union s81 {
  unsigned char b0 : 1;
  unsigned short b1 : 10;
  int b2 : 31;
  short b3 : 2;
};
_Static_assert(sizeof(union s81) == 4, "size s81");
_Static_assert(_Alignof(union s81) == 4, "align s81");
struct s82 {
  int m0;
  char b1 : 4;
  unsigned long  : 7;
  unsigned long long b3 : 41;
  unsigned short m4;
  _Bool m5;
  int m6;
};
_Static_assert(sizeof(struct s82) == 24, "size s82");
_Static_assert(_Alignof(struct s82) == 8, "align s82");
_Static_assert(offsetof(struct s82, m0) == 0, "off s82.m0");
_Static_assert(offsetof(struct s82, m4) == 14, "off s82.m4");
_Static_assert(offsetof(struct s82, m5) == 16, "off s82.m5");
_Static_assert(offsetof(struct s82, m6) == 20, "off s82.m6");
struct s83 {
  unsigned  : 20;
  signed char m1;
  short b2 : 10;
  unsigned short b3 : 4;
};
_Static_assert(sizeof(struct s83) == 6, "size s83");
_Static_assert(_Alignof(struct s83) == 2, "align s83");
_Static_assert(offsetof(struct s83, m1) == 3, "off s83.m1");
struct s84 {
  unsigned short m0;
  unsigned char m1;
};
_Static_assert(sizeof(struct s84) == 4, "size s84");
_Static_assert(_Alignof(struct s84) == 2, "align s84");
_Static_assert(offsetof(struct s84, m0) == 0, "off s84.m0");
_Static_assert(offsetof(struct s84, m1) == 2, "off s84.m1");
union s85 {
  unsigned long long b0 : 57;
  unsigned long b1 : 1;
  long long b2 : 55;
  long long b3 : 25;
  short b4 : 1;
  unsigned char m5;
};
_Static_assert(sizeof(union s85) == 8, "size s85");
_Static_assert(_Alignof(union s85) == 8, "align s85");
_Static_assert(offsetof(union s85, m5) == 0, "off s85.m5");
union s86 {
  long long b0 : 50;
};
_Static_assert(sizeof(union s86) == 8, "size s86");
_Static_assert(_Alignof(union s86) == 8, "align s86");
union s87 {
  char b0 : 6;
  int m1;
  char b2 : 3;
  long long m3;
};
_Static_assert(sizeof(union s87) == 8, "size s87");
_Static_assert(_Alignof(union s87) == 8, "align s87");
_Static_assert(offsetof(union s87, m1) == 0, "off s87.m1");
_Static_assert(offsetof(union s87, m3) == 0, "off s87.m3");
union s88 {
  unsigned b0 : 17;
  _Bool m1;
  short b2 : 16;
  unsigned short b3 : 2;
  long long b4 : 42;
};
_Static_assert(sizeof(union s88) == 8, "size s88");
_Static_assert(_Alignof(union s88) == 8, "align s88");
_Static_assert(offsetof(union s88, m1) == 0, "off s88.m1");
struct s89 {
  long long b0 : 57;
};
_Static_assert(sizeof(struct s89) == 8, "size s89");
_Static_assert(_Alignof(struct s89) == 8, "align s89");
union s90 {
  char b0 : 4;
  long long b1 : 6;
  _Bool b2 : 1;
  long long b3 : 22;
  unsigned  : 30;
  char b5 : 4;
  _Bool m6;
};
_Static_assert(sizeof(union s90) == 8, "size s90");
_Static_assert(_Alignof(union s90) == 8, "align s90");
_Static_assert(offsetof(union s90, m6) == 0, "off s90.m6");
union s91 {
  long long m0;
  unsigned char m1;
  unsigned long m2;
  char b3 : 3;
};
_Static_assert(sizeof(union s91) == 8, "size s91");
_Static_assert(_Alignof(union s91) == 8, "align s91");
_Static_assert(offsetof(union s91, m0) == 0, "off s91.m0");
_Static_assert(offsetof(union s91, m1) == 0, "off s91.m1");
_Static_assert(offsetof(union s91, m2) == 0, "off s91.m2");
struct s92 {
  unsigned short b0 : 2;
  unsigned long long m1;
  _Bool b2 : 1;
  unsigned long m3;
  unsigned b4 : 24;
};
_Static_assert(sizeof(struct s92) == 40, "size s92");
_Static_assert(_Alignof(struct s92) == 8, "align s92");
_Static_assert(offsetof(struct s92, m1) == 8, "off s92.m1");
_Static_assert(offsetof(struct s92, m3) == 24, "off s92.m3");
struct s93 {
  short b0 : 2;
  _Bool b1 : 1;
  long m2;
  short b3 : 7;
  unsigned  : 11;
};
_Static_assert(sizeof(struct s93) == 24, "size s93");
_Static_assert(_Alignof(struct s93) == 8, "align s93");
_Static_assert(offsetof(struct s93, m2) == 8, "off s93.m2");
struct s94 {
  short b0 : 16;
  long b1 : 24;
  long b2 : 10;
  char m3;
};
_Static_assert(sizeof(struct s94) == 8, "size s94");
_Static_assert(_Alignof(struct s94) == 8, "align s94");
_Static_assert(offsetof(struct s94, m3) == 7, "off s94.m3");
struct s95 {
  long long  : 34;
  unsigned long b1 : 28;
  unsigned short  : 0;
};
_Static_assert(sizeof(struct s95) == 8, "size s95");
_Static_assert(_Alignof(struct s95) == 8, "align s95");
struct s96 {
  int  : 8;
  char m1;
  unsigned b2 : 25;
  int b3 : 4;
  unsigned short  : 2;
  short b5 : 2;
  short b6 : 5;
};
_Static_assert(sizeof(struct s96) == 12, "size s96");
_Static_assert(_Alignof(struct s96) == 4, "align s96");
_Static_assert(offsetof(struct s96, m1) == 1, "off s96.m1");
union s97 {
  unsigned short b0 : 13;
  unsigned char m1;
  unsigned short b2 : 5;
  unsigned b3 : 7;
  unsigned short b4 : 5;
};
_Static_assert(sizeof(union s97) == 4, "size s97");
_Static_assert(_Alignof(union s97) == 4, "align s97");
_Static_assert(offsetof(union s97, m1) == 0, "off s97.m1");
struct s98 {
  _Bool b0 : 1;
};
_Static_assert(sizeof(struct s98) == 1, "size s98");
_Static_assert(_Alignof(struct s98) == 1, "align s98");
struct s99 {
  short b0 : 4;
};
_Static_assert(sizeof(struct s99) == 2, "size s99");
_Static_assert(_Alignof(struct s99) == 2, "align s99");
struct s100 {
  int b0 : 6;
  unsigned b1 : 32;
  unsigned m2;
  unsigned short b3 : 6;
  unsigned b4 : 23;
  unsigned long long m5;
  unsigned long b6 : 55;
};
_Static_assert(sizeof(struct s100) == 32, "size s100");
_Static_assert(_Alignof(struct s100) == 8, "align s100");
_Static_assert(offsetof(struct s100, m2) == 8, "off s100.m2");
_Static_assert(offsetof(struct s100, m5) == 16, "off s100.m5");
struct s101 {
  long long b0 : 40;
  _Bool m1;
  unsigned b2 : 26;
  unsigned short b3 : 10;
};
_Static_assert(sizeof(struct s101) == 16, "size s101");
_Static_assert(_Alignof(struct s101) == 8, "align s101");
_Static_assert(offsetof(struct s101, m1) == 5, "off s101.m1");
struct s102 {
  unsigned short  : 0;
  int m1;
  long long b2 : 24;
};
_Static_assert(sizeof(struct s102) == 8, "size s102");
_Static_assert(_Alignof(struct s102) == 8, "align s102");
_Static_assert(offsetof(struct s102, m1) == 0, "off s102.m1");
union s103 {
  long long b0 : 4;
  long long m1;
  short m2;
  unsigned long long b3 : 54;
};
_Static_assert(sizeof(union s103) == 8, "size s103");
_Static_assert(_Alignof(union s103) == 8, "align s103");
_Static_assert(offsetof(union s103, m1) == 0, "off s103.m1");
_Static_assert(offsetof(union s103, m2) == 0, "off s103.m2");
struct s104 {
  long m0;
};
_Static_assert(sizeof(struct s104) == 8, "size s104");
_Static_assert(_Alignof(struct s104) == 8, "align s104");
_Static_assert(offsetof(struct s104, m0) == 0, "off s104.m0");
struct s105 {
  char m0;
  unsigned long long b1 : 47;
  long m2;
  unsigned char b3 : 5;
};
_Static_assert(sizeof(struct s105) == 24, "size s105");
_Static_assert(_Alignof(struct s105) == 8, "align s105");
_Static_assert(offsetof(struct s105, m0) == 0, "off s105.m0");
_Static_assert(offsetof(struct s105, m2) == 8, "off s105.m2");
struct s106 {
  unsigned long b0 : 51;
  char b1 : 2;
};
_Static_assert(sizeof(struct s106) == 8, "size s106");
_Static_assert(_Alignof(struct s106) == 8, "align s106");
struct s107 {
  _Bool m0;
  int  : 0;
  char b2 : 7;
  unsigned long long  : 21;
  unsigned char b4 : 5;
};
_Static_assert(sizeof(struct s107) == 9, "size s107");
_Static_assert(_Alignof(struct s107) == 1, "align s107");
_Static_assert(offsetof(struct s107, m0) == 0, "off s107.m0");
struct s108 {
  int m0;
  unsigned long b1 : 47;
  int m2;
};
_Static_assert(sizeof(struct s108) == 24, "size s108");
_Static_assert(_Alignof(struct s108) == 8, "align s108");
_Static_assert(offsetof(struct s108, m0) == 0, "off s108.m0");
_Static_assert(offsetof(struct s108, m2) == 16, "off s108.m2");
struct s109 {
  unsigned char m0;
  signed char m1;
  _Bool b2 : 1;
  char b3 : 8;
  char b4 : 7;
  unsigned short m5;
};
_Static_assert(sizeof(struct s109) == 8, "size s109");
_Static_assert(_Alignof(struct s109) == 2, "align s109");
_Static_assert(offsetof(struct s109, m0) == 0, "off s109.m0");
_Static_assert(offsetof(struct s109, m1) == 1, "off s109.m1");
_Static_assert(offsetof(struct s109, m5) == 6, "off s109.m5");
union s110 {
  unsigned long long b0 : 27;
  long long m1;
  long long m2;
  unsigned long long m3;
  long long m4;
  unsigned short m5;
};
_Static_assert(sizeof(union s110) == 8, "size s110");
_Static_assert(_Alignof(union s110) == 8, "align s110");
_Static_assert(offsetof(union s110, m1) == 0, "off s110.m1");
_Static_assert(offsetof(union s110, m2) == 0, "off s110.m2");
_Static_assert(offsetof(union s110, m3) == 0, "off s110.m3");
_Static_assert(offsetof(union s110, m4) == 0, "off s110.m4");
_Static_assert(offsetof(union s110, m5) == 0, "off s110.m5");
struct s111 {
  long long m0;
  short m1;
  char b2 : 3;
  unsigned short m3;
};
_Static_assert(sizeof(struct s111) == 16, "size s111");
_Static_assert(_Alignof(struct s111) == 8, "align s111");
_Static_assert(offsetof(struct s111, m0) == 0, "off s111.m0");
_Static_assert(offsetof(struct s111, m1) == 8, "off s111.m1");
_Static_assert(offsetof(struct s111, m3) == 12, "off s111.m3");
struct s112 {
  unsigned long long b0 : 18;
  char b1 : 1;
  short b2 : 4;
  unsigned  : 0;
  unsigned long m4;
  unsigned char b5 : 5;
};
_Static_assert(sizeof(struct s112) == 24, "size s112");
_Static_assert(_Alignof(struct s112) == 8, "align s112");
_Static_assert(offsetof(struct s112, m4) == 8, "off s112.m4");
struct s113 {
  long long  : 50;
  unsigned long long m1;
  unsigned long b2 : 57;
  unsigned char m3;
  unsigned long m4;
  unsigned short m5;
};
_Static_assert(sizeof(struct s113) == 48, "size s113");
_Static_assert(_Alignof(struct s113) == 8, "align s113");
_Static_assert(offsetof(struct s113, m1) == 8, "off s113.m1");
_Static_assert(offsetof(struct s113, m3) == 24, "off s113.m3");
_Static_assert(offsetof(struct s113, m4) == 32, "off s113.m4");
_Static_assert(offsetof(struct s113, m5) == 40, "off s113.m5");
struct s114 {
  int m0;
  unsigned short  : 13;
};
_Static_assert(sizeof(struct s114) == 8, "size s114");
_Static_assert(_Alignof(struct s114) == 4, "align s114");
_Static_assert(offsetof(struct s114, m0) == 0, "off s114.m0");
struct s115 {
  signed char b0 : 5;
  unsigned long  : 0;
};
_Static_assert(sizeof(struct s115) == 8, "size s115");
_Static_assert(_Alignof(struct s115) == 1, "align s115");
struct s116 {
  unsigned long long  : 62;
  unsigned char m1;
  short m2;
};
_Static_assert(sizeof(struct s116) == 12, "size s116");
_Static_assert(_Alignof(struct s116) == 2, "align s116");
_Static_assert(offsetof(struct s116, m1) == 8, "off s116.m1");
_Static_assert(offsetof(struct s116, m2) == 10, "off s116.m2");
struct s117 {
  unsigned b0 : 4;
};
_Static_assert(sizeof(struct s117) == 4, "size s117");
_Static_assert(_Alignof(struct s117) == 4, "align s117");
struct s118 {
  unsigned long long m0;
  unsigned short b1 : 8;
  long b2 : 7;
  unsigned char m3;
  unsigned char b4 : 5;
};
_Static_assert(sizeof(struct s118) == 16, "size s118");
_Static_assert(_Alignof(struct s118) == 8, "align s118");
_Static_assert(offsetof(struct s118, m0) == 0, "off s118.m0");
_Static_assert(offsetof(struct s118, m3) == 10, "off s118.m3");
struct s119 {
  unsigned long b0 : 2;
  short b1 : 9;
  short m2;
  _Bool b3 : 1;
  long b4 : 33;
  long long b5 : 30;
  int b6 : 18;
};
_Static_assert(sizeof(struct s119) == 24, "size s119");
_Static_assert(_Alignof(struct s119) == 8, "align s119");
_Static_assert(offsetof(struct s119, m2) == 2, "off s119.m2");
struct s120 {
  unsigned long long b0 : 36;
  signed char m1;
  int b2 : 14;
};
_Static_assert(sizeof(struct s120) == 8, "size s120");
_Static_assert(_Alignof(struct s120) == 8, "align s120");
_Static_assert(offsetof(struct s120, m1) == 5, "off s120.m1");
union s121 {
  char m0;
  unsigned long  : 45;
};
_Static_assert(sizeof(union s121) == 6, "size s121");
_Static_assert(_Alignof(union s121) == 1, "align s121");
_Static_assert(offsetof(union s121, m0) == 0, "off s121.m0");
struct s122 {
  int b0 : 1;
  unsigned b1 : 21;
};
_Static_assert(sizeof(struct s122) == 4, "size s122");
_Static_assert(_Alignof(struct s122) == 4, "align s122");
union s123 {
  short  : 3;
  long long b1 : 56;
  long m2;
  short b3 : 6;
  unsigned short b4 : 11;
  unsigned char m5;
  unsigned long m6;
};
_Static_assert(sizeof(union s123) == 8, "size s123");
_Static_assert(_Alignof(union s123) == 8, "align s123");
_Static_assert(offsetof(union s123, m2) == 0, "off s123.m2");
_Static_assert(offsetof(union s123, m5) == 0, "off s123.m5");
_Static_assert(offsetof(union s123, m6) == 0, "off s123.m6");
struct s124 {
  unsigned long long b0 : 28;
  long long b1 : 55;
  unsigned long m2;
  signed char b3 : 8;
  unsigned m4;
  unsigned m5;
};
_Static_assert(sizeof(struct s124) == 40, "size s124");
_Static_assert(_Alignof(struct s124) == 8, "align s124");
_Static_assert(offsetof(struct s124, m2) == 16, "off s124.m2");
_Static_assert(offsetof(struct s124, m4) == 28, "off s124.m4");
_Static_assert(offsetof(struct s124, m5) == 32, "off s124.m5");
struct s125 {
  long long  : 0;
  char b1 : 5;
  long long  : 0;
  int b3 : 17;
};
_Static_assert(sizeof(struct s125) == 12, "size s125");
_Static_assert(_Alignof(struct s125) == 4, "align s125");
struct s126 {
  short m0;
  unsigned long b1 : 17;
  long  : 19;
};
_Static_assert(sizeof(struct s126) == 8, "size s126");
_Static_assert(_Alignof(struct s126) == 8, "align s126");
_Static_assert(offsetof(struct s126, m0) == 0, "off s126.m0");
struct s127 {
  signed char b0 : 2;
  unsigned char m1;
  _Bool b2 : 1;
  long  : 0;
  unsigned b4 : 16;
  signed char b5 : 8;
  short b6 : 2;
};
_Static_assert(sizeof(struct s127) == 12, "size s127");
_Static_assert(_Alignof(struct s127) == 4, "align s127");
_Static_assert(offsetof(struct s127, m1) == 1, "off s127.m1");
union s128 {
  signed char m0;
  unsigned char m1;
  unsigned char  : 0;
  int m3;
  short m4;
};
_Static_assert(sizeof(union s128) == 4, "size s128");
_Static_assert(_Alignof(union s128) == 4, "align s128");
_Static_assert(offsetof(union s128, m0) == 0, "off s128.m0");
_Static_assert(offsetof(union s128, m1) == 0, "off s128.m1");
_Static_assert(offsetof(union s128, m3) == 0, "off s128.m3");
_Static_assert(offsetof(union s128, m4) == 0, "off s128.m4");
struct s129 {
  long long b0 : 60;
  long b1 : 27;
};
_Static_assert(sizeof(struct s129) == 16, "size s129");
_Static_assert(_Alignof(struct s129) == 8, "align s129");
struct s130 {
  _Bool m0;
  unsigned long m1;
  unsigned b2 : 21;
};
_Static_assert(sizeof(struct s130) == 24, "size s130");
_Static_assert(_Alignof(struct s130) == 8, "align s130");
_Static_assert(offsetof(struct s130, m0) == 0, "off s130.m0");
_Static_assert(offsetof(struct s130, m1) == 8, "off s130.m1");
struct s131 {
  unsigned long long b0 : 24;
  unsigned char b1 : 1;
  unsigned char b2 : 6;
};
_Static_assert(sizeof(struct s131) == 8, "size s131");
_Static_assert(_Alignof(struct s131) == 8, "align s131");
struct s132 {
  unsigned short b0 : 7;
  _Bool m1;
  unsigned short m2;
};
_Static_assert(sizeof(struct s132) == 4, "size s132");
_Static_assert(_Alignof(struct s132) == 2, "align s132");
_Static_assert(offsetof(struct s132, m1) == 1, "off s132.m1");
_Static_assert(offsetof(struct s132, m2) == 2, "off s132.m2");
struct s133 {
  unsigned long long b0 : 53;
};
_Static_assert(sizeof(struct s133) == 8, "size s133");
_Static_assert(_Alignof(struct s133) == 8, "align s133");
struct s134 {
  unsigned long  : 0;
  unsigned long m1;
};
_Static_assert(sizeof(struct s134) == 8, "size s134");
_Static_assert(_Alignof(struct s134) == 8, "align s134");
_Static_assert(offsetof(struct s134, m1) == 0, "off s134.m1");
struct s135 {
  signed char b0 : 5;
  signed char m1;
  long b2 : 26;
  _Bool  : 1;
  int b4 : 29;
};
_Static_assert(sizeof(struct s135) == 16, "size s135");
_Static_assert(_Alignof(struct s135) == 8, "align s135");
_Static_assert(offsetof(struct s135, m1) == 1, "off s135.m1");
struct s136 {
  unsigned short m0;
  char m1;
  short b2 : 9;
};
_Static_assert(sizeof(struct s136) == 6, "size s136");
_Static_assert(_Alignof(struct s136) == 2, "align s136");
_Static_assert(offsetof(struct s136, m0) == 0, "off s136.m0");
_Static_assert(offsetof(struct s136, m1) == 2, "off s136.m1");
union s137 {
  int b0 : 7;
  unsigned long m1;
  long m2;
};
_Static_assert(sizeof(union s137) == 8, "size s137");
_Static_assert(_Alignof(union s137) == 8, "align s137");
_Static_assert(offsetof(union s137, m1) == 0, "off s137.m1");
_Static_assert(offsetof(union s137, m2) == 0, "off s137.m2");
struct s138 {
  char b0 : 6;
  char m1;
  unsigned char b2 : 8;
};
_Static_assert(sizeof(struct s138) == 3, "size s138");
_Static_assert(_Alignof(struct s138) == 1, "align s138");
_Static_assert(offsetof(struct s138, m1) == 1, "off s138.m1");
struct s139 {
  unsigned long long m0;
  char m1;
  char m2;
  unsigned  : 8;
};
_Static_assert(sizeof(struct s139) == 16, "size s139");
_Static_assert(_Alignof(struct s139) == 8, "align s139");
_Static_assert(offsetof(struct s139, m0) == 0, "off s139.m0");
_Static_assert(offsetof(struct s139, m1) == 8, "off s139.m1");
_Static_assert(offsetof(struct s139, m2) == 9, "off s139.m2");
struct s140 {
  long m0;
};
_Static_assert(sizeof(struct s140) == 8, "size s140");
_Static_assert(_Alignof(struct s140) == 8, "align s140");
_Static_assert(offsetof(struct s140, m0) == 0, "off s140.m0");
union s141 {
  unsigned long m0;
  short b1 : 13;
};
_Static_assert(sizeof(union s141) == 8, "size s141");
_Static_assert(_Alignof(union s141) == 8, "align s141");
_Static_assert(offsetof(union s141, m0) == 0, "off s141.m0");
struct s142 {
  signed char b0 : 5;
  unsigned long long m1;
  _Bool b2 : 1;
  long b3 : 47;
  char b4 : 2;
  signed char b5 : 2;
  signed char  : 2;
};
_Static_assert(sizeof(struct s142) == 24, "size s142");
_Static_assert(_Alignof(struct s142) == 8, "align s142");
_Static_assert(offsetof(struct s142, m1) == 8, "off s142.m1");
struct s143 {
  unsigned short  : 14;
  long  : 58;
  unsigned char b2 : 2;
};
_Static_assert(sizeof(struct s143) == 16, "size s143");
_Static_assert(_Alignof(struct s143) == 1, "align s143");
union s144 {
  unsigned char b0 : 3;
  unsigned b1 : 8;
  unsigned m2;
  short b3 : 13;
  unsigned char b4 : 7;
};
_Static_assert(sizeof(union s144) == 4, "size s144");
_Static_assert(_Alignof(union s144) == 4, "align s144");
_Static_assert(offsetof(union s144, m2) == 0, "off s144.m2");
struct s145 {
  unsigned long b0 : 6;
  unsigned  : 0;
  unsigned short b2 : 14;
};
_Static_assert(sizeof(struct s145) == 8, "size s145");
_Static_assert(_Alignof(struct s145) == 8, "align s145");
struct s146 {
  short m0;
  unsigned long m1;
  long long m2;
  signed char b3 : 5;
};
_Static_assert(sizeof(struct s146) == 32, "size s146");
_Static_assert(_Alignof(struct s146) == 8, "align s146");
_Static_assert(offsetof(struct s146, m0) == 0, "off s146.m0");
_Static_assert(offsetof(struct s146, m1) == 8, "off s146.m1");
_Static_assert(offsetof(struct s146, m2) == 16, "off s146.m2");
struct s147 {
  unsigned m0;
};
_Static_assert(sizeof(struct s147) == 4, "size s147");
_Static_assert(_Alignof(struct s147) == 4, "align s147");
_Static_assert(offsetof(struct s147, m0) == 0, "off s147.m0");
struct s148 {
  unsigned  : 0;
  unsigned short m1;
  char b2 : 6;
  unsigned m3;
  unsigned long long b4 : 41;
  int  : 32;
};
_Static_assert(sizeof(struct s148) == 24, "size s148");
_Static_assert(_Alignof(struct s148) == 8, "align s148");
_Static_assert(offsetof(struct s148, m1) == 0, "off s148.m1");
_Static_assert(offsetof(struct s148, m3) == 4, "off s148.m3");
struct s149 {
  unsigned  : 0;
  _Bool b1 : 1;
  long long m2;
};
_Static_assert(sizeof(struct s149) == 16, "size s149");
_Static_assert(_Alignof(struct s149) == 8, "align s149");
_Static_assert(offsetof(struct s149, m2) == 8, "off s149.m2");
int main(void) { return 0; }
