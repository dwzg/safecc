/* The layout of structures and unions with bit-fields (C17 6.7.2.1p11,
   implementation-defined) on RV32 (ILP32): sizes, alignments and the offsets of
   the members that are no bit-fields, as the RISC-V psABI has them. The
   numbers are those of clang for this target, which scripts/difftest-run.sh
   checks again where clang has the target. Written by
   scripts/gen-layout-tests.py. */
#include <stddef.h>
struct s0 {
  unsigned short m0;
  unsigned long long b1 : 48;
  long b2 : 15;
  unsigned long b3 : 29;
};
_Static_assert(sizeof(struct s0) == 16, "size s0");
_Static_assert(_Alignof(struct s0) == 8, "align s0");
_Static_assert(offsetof(struct s0, m0) == 0, "off s0.m0");
struct s1 {
  short b0 : 3;
  unsigned long m1;
  int m2;
};
_Static_assert(sizeof(struct s1) == 12, "size s1");
_Static_assert(_Alignof(struct s1) == 4, "align s1");
_Static_assert(offsetof(struct s1, m1) == 4, "off s1.m1");
_Static_assert(offsetof(struct s1, m2) == 8, "off s1.m2");
struct s2 {
  char m0;
};
_Static_assert(sizeof(struct s2) == 1, "size s2");
_Static_assert(_Alignof(struct s2) == 1, "align s2");
_Static_assert(offsetof(struct s2, m0) == 0, "off s2.m0");
struct s3 {
  unsigned long b0 : 28;
  long b1 : 9;
  unsigned long b2 : 11;
  _Bool m3;
  unsigned long b4 : 26;
  long long b5 : 62;
};
_Static_assert(sizeof(struct s3) == 24, "size s3");
_Static_assert(_Alignof(struct s3) == 8, "align s3");
_Static_assert(offsetof(struct s3, m3) == 7, "off s3.m3");
union s4 {
  char  : 0;
  short m1;
  unsigned long long b2 : 50;
  unsigned long long b3 : 43;
  int b4 : 12;
};
_Static_assert(sizeof(union s4) == 8, "size s4");
_Static_assert(_Alignof(union s4) == 8, "align s4");
_Static_assert(offsetof(union s4, m1) == 0, "off s4.m1");
struct s5 {
  unsigned  : 0;
  unsigned long long b1 : 14;
  unsigned long  : 0;
  unsigned short b3 : 12;
  long long  : 0;
  long b5 : 30;
  long m6;
};
_Static_assert(sizeof(struct s5) == 16, "size s5");
_Static_assert(_Alignof(struct s5) == 8, "align s5");
_Static_assert(offsetof(struct s5, m6) == 12, "off s5.m6");
struct s6 {
  unsigned char b0 : 3;
  short m1;
};
_Static_assert(sizeof(struct s6) == 4, "size s6");
_Static_assert(_Alignof(struct s6) == 2, "align s6");
_Static_assert(offsetof(struct s6, m1) == 2, "off s6.m1");
struct s7 {
  char m0;
  int b1 : 3;
  short b2 : 5;
  char m3;
  unsigned long long m4;
};
_Static_assert(sizeof(struct s7) == 16, "size s7");
_Static_assert(_Alignof(struct s7) == 8, "align s7");
_Static_assert(offsetof(struct s7, m0) == 0, "off s7.m0");
_Static_assert(offsetof(struct s7, m3) == 2, "off s7.m3");
_Static_assert(offsetof(struct s7, m4) == 8, "off s7.m4");
struct s8 {
  unsigned long b0 : 23;
  unsigned short m1;
};
_Static_assert(sizeof(struct s8) == 8, "size s8");
_Static_assert(_Alignof(struct s8) == 4, "align s8");
_Static_assert(offsetof(struct s8, m1) == 4, "off s8.m1");
struct s9 {
  unsigned char b0 : 1;
  unsigned short b1 : 15;
  _Bool m2;
  _Bool b3 : 1;
  _Bool b4 : 1;
  unsigned  : 31;
};
_Static_assert(sizeof(struct s9) == 8, "size s9");
_Static_assert(_Alignof(struct s9) == 2, "align s9");
_Static_assert(offsetof(struct s9, m2) == 2, "off s9.m2");
struct s10 {
  long long b0 : 34;
  char b1 : 7;
  short b2 : 12;
  unsigned long long m3;
  long long b4 : 20;
};
_Static_assert(sizeof(struct s10) == 24, "size s10");
_Static_assert(_Alignof(struct s10) == 8, "align s10");
_Static_assert(offsetof(struct s10, m3) == 8, "off s10.m3");
union s11 {
  char m0;
  unsigned b1 : 25;
  signed char m2;
  short b3 : 16;
  long long  : 51;
  long long b5 : 42;
  signed char m6;
};
_Static_assert(sizeof(union s11) == 8, "size s11");
_Static_assert(_Alignof(union s11) == 8, "align s11");
_Static_assert(offsetof(union s11, m0) == 0, "off s11.m0");
_Static_assert(offsetof(union s11, m2) == 0, "off s11.m2");
_Static_assert(offsetof(union s11, m6) == 0, "off s11.m6");
struct s12 {
  _Bool b0 : 1;
};
_Static_assert(sizeof(struct s12) == 1, "size s12");
_Static_assert(_Alignof(struct s12) == 1, "align s12");
union s13 {
  short b0 : 6;
};
_Static_assert(sizeof(union s13) == 2, "size s13");
_Static_assert(_Alignof(union s13) == 2, "align s13");
struct s14 {
  int b0 : 7;
  short b1 : 9;
  short m2;
  unsigned short b3 : 11;
  unsigned char b4 : 4;
};
_Static_assert(sizeof(struct s14) == 8, "size s14");
_Static_assert(_Alignof(struct s14) == 4, "align s14");
_Static_assert(offsetof(struct s14, m2) == 2, "off s14.m2");
struct s15 {
  char m0;
  short b1 : 13;
  unsigned long m2;
  unsigned long long  : 0;
  long long m4;
  int m5;
  char b6 : 6;
};
_Static_assert(sizeof(struct s15) == 24, "size s15");
_Static_assert(_Alignof(struct s15) == 8, "align s15");
_Static_assert(offsetof(struct s15, m0) == 0, "off s15.m0");
_Static_assert(offsetof(struct s15, m2) == 4, "off s15.m2");
_Static_assert(offsetof(struct s15, m4) == 8, "off s15.m4");
_Static_assert(offsetof(struct s15, m5) == 16, "off s15.m5");
struct s16 {
  unsigned char b0 : 3;
  unsigned short b1 : 12;
};
_Static_assert(sizeof(struct s16) == 2, "size s16");
_Static_assert(_Alignof(struct s16) == 2, "align s16");
struct s17 {
  long long b0 : 42;
  unsigned char b1 : 7;
  unsigned b2 : 22;
  unsigned m3;
  long b4 : 12;
  unsigned char m5;
};
_Static_assert(sizeof(struct s17) == 24, "size s17");
_Static_assert(_Alignof(struct s17) == 8, "align s17");
_Static_assert(offsetof(struct s17, m3) == 12, "off s17.m3");
_Static_assert(offsetof(struct s17, m5) == 18, "off s17.m5");
struct s18 {
  unsigned short  : 0;
  char z;
};
_Static_assert(sizeof(struct s18) == 1, "size s18");
_Static_assert(_Alignof(struct s18) == 1, "align s18");
_Static_assert(offsetof(struct s18, z) == 0, "off s18.z");
struct s19 {
  _Bool m0;
  int m1;
  unsigned short m2;
  unsigned short m3;
  short m4;
  char  : 0;
  unsigned char  : 5;
};
_Static_assert(sizeof(struct s19) == 16, "size s19");
_Static_assert(_Alignof(struct s19) == 4, "align s19");
_Static_assert(offsetof(struct s19, m0) == 0, "off s19.m0");
_Static_assert(offsetof(struct s19, m1) == 4, "off s19.m1");
_Static_assert(offsetof(struct s19, m2) == 8, "off s19.m2");
_Static_assert(offsetof(struct s19, m3) == 10, "off s19.m3");
_Static_assert(offsetof(struct s19, m4) == 12, "off s19.m4");
struct s20 {
  unsigned short  : 0;
  signed char b1 : 4;
};
_Static_assert(sizeof(struct s20) == 1, "size s20");
_Static_assert(_Alignof(struct s20) == 1, "align s20");
struct s21 {
  char m0;
  unsigned b1 : 30;
  int b2 : 27;
  unsigned long b3 : 2;
  unsigned char b4 : 2;
};
_Static_assert(sizeof(struct s21) == 12, "size s21");
_Static_assert(_Alignof(struct s21) == 4, "align s21");
_Static_assert(offsetof(struct s21, m0) == 0, "off s21.m0");
struct s22 {
  unsigned b0 : 24;
  signed char m1;
  unsigned char  : 7;
  signed char m3;
  char m4;
  char b5 : 1;
};
_Static_assert(sizeof(struct s22) == 8, "size s22");
_Static_assert(_Alignof(struct s22) == 4, "align s22");
_Static_assert(offsetof(struct s22, m1) == 3, "off s22.m1");
_Static_assert(offsetof(struct s22, m3) == 5, "off s22.m3");
_Static_assert(offsetof(struct s22, m4) == 6, "off s22.m4");
struct s23 {
  long b0 : 22;
  unsigned b1 : 16;
  unsigned b2 : 4;
  unsigned long long m3;
  int  : 32;
};
_Static_assert(sizeof(struct s23) == 24, "size s23");
_Static_assert(_Alignof(struct s23) == 8, "align s23");
_Static_assert(offsetof(struct s23, m3) == 8, "off s23.m3");
struct s24 {
  unsigned short  : 16;
  unsigned m1;
  unsigned m2;
  int b3 : 32;
  int b4 : 24;
  signed char b5 : 3;
};
_Static_assert(sizeof(struct s24) == 20, "size s24");
_Static_assert(_Alignof(struct s24) == 4, "align s24");
_Static_assert(offsetof(struct s24, m1) == 4, "off s24.m1");
_Static_assert(offsetof(struct s24, m2) == 8, "off s24.m2");
struct s25 {
  long m0;
  unsigned short b1 : 4;
  _Bool b2 : 1;
  unsigned long b3 : 18;
  unsigned b4 : 22;
  unsigned long  : 0;
};
_Static_assert(sizeof(struct s25) == 12, "size s25");
_Static_assert(_Alignof(struct s25) == 4, "align s25");
_Static_assert(offsetof(struct s25, m0) == 0, "off s25.m0");
union s26 {
  int b0 : 10;
  unsigned short b1 : 13;
};
_Static_assert(sizeof(union s26) == 4, "size s26");
_Static_assert(_Alignof(union s26) == 4, "align s26");
struct s27 {
  unsigned long long b0 : 13;
  unsigned short b1 : 3;
  unsigned long long b2 : 30;
};
_Static_assert(sizeof(struct s27) == 8, "size s27");
_Static_assert(_Alignof(struct s27) == 8, "align s27");
struct s28 {
  _Bool  : 1;
  unsigned long long  : 40;
  long b2 : 29;
  long b3 : 13;
  short b4 : 16;
  unsigned long m5;
  _Bool b6 : 1;
};
_Static_assert(sizeof(struct s28) == 24, "size s28");
_Static_assert(_Alignof(struct s28) == 4, "align s28");
_Static_assert(offsetof(struct s28, m5) == 16, "off s28.m5");
struct s29 {
  char b0 : 5;
  unsigned m1;
};
_Static_assert(sizeof(struct s29) == 8, "size s29");
_Static_assert(_Alignof(struct s29) == 4, "align s29");
_Static_assert(offsetof(struct s29, m1) == 4, "off s29.m1");
union s30 {
  unsigned char m0;
  unsigned long b1 : 17;
  unsigned  : 0;
  char b3 : 4;
};
_Static_assert(sizeof(union s30) == 4, "size s30");
_Static_assert(_Alignof(union s30) == 4, "align s30");
_Static_assert(offsetof(union s30, m0) == 0, "off s30.m0");
struct s31 {
  unsigned long b0 : 6;
};
_Static_assert(sizeof(struct s31) == 4, "size s31");
_Static_assert(_Alignof(struct s31) == 4, "align s31");
struct s32 {
  short b0 : 9;
  unsigned long m1;
};
_Static_assert(sizeof(struct s32) == 8, "size s32");
_Static_assert(_Alignof(struct s32) == 4, "align s32");
_Static_assert(offsetof(struct s32, m1) == 4, "off s32.m1");
struct s33 {
  short m0;
  unsigned long  : 3;
};
_Static_assert(sizeof(struct s33) == 4, "size s33");
_Static_assert(_Alignof(struct s33) == 2, "align s33");
_Static_assert(offsetof(struct s33, m0) == 0, "off s33.m0");
struct s34 {
  signed char b0 : 1;
  unsigned b1 : 25;
  int m2;
  signed char b3 : 8;
};
_Static_assert(sizeof(struct s34) == 12, "size s34");
_Static_assert(_Alignof(struct s34) == 4, "align s34");
_Static_assert(offsetof(struct s34, m2) == 4, "off s34.m2");
struct s35 {
  unsigned long  : 0;
  unsigned long b1 : 2;
  int m2;
  unsigned long m3;
  unsigned short m4;
  short b5 : 13;
  unsigned long b6 : 3;
};
_Static_assert(sizeof(struct s35) == 16, "size s35");
_Static_assert(_Alignof(struct s35) == 4, "align s35");
_Static_assert(offsetof(struct s35, m2) == 4, "off s35.m2");
_Static_assert(offsetof(struct s35, m3) == 8, "off s35.m3");
_Static_assert(offsetof(struct s35, m4) == 12, "off s35.m4");
union s36 {
  int m0;
  int  : 3;
  signed char m2;
  unsigned char  : 3;
  unsigned char b4 : 6;
  short m5;
};
_Static_assert(sizeof(union s36) == 4, "size s36");
_Static_assert(_Alignof(union s36) == 4, "align s36");
_Static_assert(offsetof(union s36, m0) == 0, "off s36.m0");
_Static_assert(offsetof(union s36, m2) == 0, "off s36.m2");
_Static_assert(offsetof(union s36, m5) == 0, "off s36.m5");
struct s37 {
  unsigned short b0 : 11;
  unsigned char m1;
};
_Static_assert(sizeof(struct s37) == 4, "size s37");
_Static_assert(_Alignof(struct s37) == 2, "align s37");
_Static_assert(offsetof(struct s37, m1) == 2, "off s37.m1");
struct s38 {
  unsigned m0;
  unsigned b1 : 23;
  int b2 : 24;
};
_Static_assert(sizeof(struct s38) == 12, "size s38");
_Static_assert(_Alignof(struct s38) == 4, "align s38");
_Static_assert(offsetof(struct s38, m0) == 0, "off s38.m0");
struct s39 {
  char b0 : 1;
  unsigned short b1 : 5;
  char m2;
};
_Static_assert(sizeof(struct s39) == 2, "size s39");
_Static_assert(_Alignof(struct s39) == 2, "align s39");
_Static_assert(offsetof(struct s39, m2) == 1, "off s39.m2");
struct s40 {
  unsigned long long m0;
  short m1;
  signed char m2;
  signed char b3 : 6;
  unsigned short m4;
};
_Static_assert(sizeof(struct s40) == 16, "size s40");
_Static_assert(_Alignof(struct s40) == 8, "align s40");
_Static_assert(offsetof(struct s40, m0) == 0, "off s40.m0");
_Static_assert(offsetof(struct s40, m1) == 8, "off s40.m1");
_Static_assert(offsetof(struct s40, m2) == 10, "off s40.m2");
_Static_assert(offsetof(struct s40, m4) == 12, "off s40.m4");
struct s41 {
  int b0 : 21;
  unsigned long long m1;
  short m2;
};
_Static_assert(sizeof(struct s41) == 24, "size s41");
_Static_assert(_Alignof(struct s41) == 8, "align s41");
_Static_assert(offsetof(struct s41, m1) == 8, "off s41.m1");
_Static_assert(offsetof(struct s41, m2) == 16, "off s41.m2");
union s42 {
  signed char m0;
  long m1;
  unsigned char b2 : 8;
  unsigned long m3;
  _Bool  : 1;
  long long m5;
  unsigned long b6 : 10;
};
_Static_assert(sizeof(union s42) == 8, "size s42");
_Static_assert(_Alignof(union s42) == 8, "align s42");
_Static_assert(offsetof(union s42, m0) == 0, "off s42.m0");
_Static_assert(offsetof(union s42, m1) == 0, "off s42.m1");
_Static_assert(offsetof(union s42, m3) == 0, "off s42.m3");
_Static_assert(offsetof(union s42, m5) == 0, "off s42.m5");
struct s43 {
  unsigned b0 : 5;
  int b1 : 29;
  unsigned long b2 : 13;
  unsigned char m3;
  long long m4;
  unsigned long long  : 0;
};
_Static_assert(sizeof(struct s43) == 24, "size s43");
_Static_assert(_Alignof(struct s43) == 8, "align s43");
_Static_assert(offsetof(struct s43, m3) == 10, "off s43.m3");
_Static_assert(offsetof(struct s43, m4) == 16, "off s43.m4");
struct s44 {
  int b0 : 3;
  short b1 : 5;
  unsigned char m2;
  long b3 : 15;
  unsigned char m4;
  long m5;
};
_Static_assert(sizeof(struct s44) == 12, "size s44");
_Static_assert(_Alignof(struct s44) == 4, "align s44");
_Static_assert(offsetof(struct s44, m2) == 1, "off s44.m2");
_Static_assert(offsetof(struct s44, m4) == 4, "off s44.m4");
_Static_assert(offsetof(struct s44, m5) == 8, "off s44.m5");
struct s45 {
  unsigned long  : 17;
  unsigned short  : 9;
  unsigned long m2;
};
_Static_assert(sizeof(struct s45) == 8, "size s45");
_Static_assert(_Alignof(struct s45) == 4, "align s45");
_Static_assert(offsetof(struct s45, m2) == 4, "off s45.m2");
union s46 {
  long long b0 : 17;
  short b1 : 6;
  unsigned long long b2 : 2;
  signed char m3;
};
_Static_assert(sizeof(union s46) == 8, "size s46");
_Static_assert(_Alignof(union s46) == 8, "align s46");
_Static_assert(offsetof(union s46, m3) == 0, "off s46.m3");
union s47 {
  unsigned long b0 : 6;
  unsigned long b1 : 11;
  unsigned b2 : 1;
};
_Static_assert(sizeof(union s47) == 4, "size s47");
_Static_assert(_Alignof(union s47) == 4, "align s47");
struct s48 {
  char b0 : 5;
};
_Static_assert(sizeof(struct s48) == 1, "size s48");
_Static_assert(_Alignof(struct s48) == 1, "align s48");
struct s49 {
  signed char m0;
  long long b1 : 13;
  _Bool b2 : 1;
};
_Static_assert(sizeof(struct s49) == 8, "size s49");
_Static_assert(_Alignof(struct s49) == 8, "align s49");
_Static_assert(offsetof(struct s49, m0) == 0, "off s49.m0");
struct s50 {
  int m0;
  signed char  : 6;
  unsigned short m2;
};
_Static_assert(sizeof(struct s50) == 8, "size s50");
_Static_assert(_Alignof(struct s50) == 4, "align s50");
_Static_assert(offsetof(struct s50, m0) == 0, "off s50.m0");
_Static_assert(offsetof(struct s50, m2) == 6, "off s50.m2");
struct s51 {
  char b0 : 3;
  short b1 : 13;
  _Bool m2;
};
_Static_assert(sizeof(struct s51) == 4, "size s51");
_Static_assert(_Alignof(struct s51) == 2, "align s51");
_Static_assert(offsetof(struct s51, m2) == 2, "off s51.m2");
struct s52 {
  signed char m0;
};
_Static_assert(sizeof(struct s52) == 1, "size s52");
_Static_assert(_Alignof(struct s52) == 1, "align s52");
_Static_assert(offsetof(struct s52, m0) == 0, "off s52.m0");
struct s53 {
  long b0 : 29;
  unsigned short b1 : 8;
  char  : 8;
  unsigned b3 : 12;
  unsigned char m4;
};
_Static_assert(sizeof(struct s53) == 12, "size s53");
_Static_assert(_Alignof(struct s53) == 4, "align s53");
_Static_assert(offsetof(struct s53, m4) == 8, "off s53.m4");
struct s54 {
  long long b0 : 41;
};
_Static_assert(sizeof(struct s54) == 8, "size s54");
_Static_assert(_Alignof(struct s54) == 8, "align s54");
struct s55 {
  signed char b0 : 2;
  int b1 : 4;
  unsigned b2 : 1;
};
_Static_assert(sizeof(struct s55) == 4, "size s55");
_Static_assert(_Alignof(struct s55) == 4, "align s55");
struct s56 {
  unsigned short b0 : 5;
  char m1;
};
_Static_assert(sizeof(struct s56) == 2, "size s56");
_Static_assert(_Alignof(struct s56) == 2, "align s56");
_Static_assert(offsetof(struct s56, m1) == 1, "off s56.m1");
union s57 {
  int b0 : 8;
};
_Static_assert(sizeof(union s57) == 4, "size s57");
_Static_assert(_Alignof(union s57) == 4, "align s57");
struct s58 {
  unsigned long b0 : 9;
};
_Static_assert(sizeof(struct s58) == 4, "size s58");
_Static_assert(_Alignof(struct s58) == 4, "align s58");
struct s59 {
  long  : 0;
  _Bool b1 : 1;
  char  : 0;
  unsigned long m3;
  int m4;
  unsigned short b5 : 14;
};
_Static_assert(sizeof(struct s59) == 16, "size s59");
_Static_assert(_Alignof(struct s59) == 4, "align s59");
_Static_assert(offsetof(struct s59, m3) == 4, "off s59.m3");
_Static_assert(offsetof(struct s59, m4) == 8, "off s59.m4");
struct s60 {
  signed char b0 : 2;
  char b1 : 7;
  long long b2 : 64;
};
_Static_assert(sizeof(struct s60) == 16, "size s60");
_Static_assert(_Alignof(struct s60) == 8, "align s60");
struct s61 {
  short b0 : 7;
  long long b1 : 43;
  unsigned char m2;
  short m3;
  unsigned short b4 : 3;
};
_Static_assert(sizeof(struct s61) == 16, "size s61");
_Static_assert(_Alignof(struct s61) == 8, "align s61");
_Static_assert(offsetof(struct s61, m2) == 7, "off s61.m2");
_Static_assert(offsetof(struct s61, m3) == 8, "off s61.m3");
struct s62 {
  unsigned char m0;
  char b1 : 7;
  short m2;
  _Bool b3 : 1;
  unsigned long long m4;
  unsigned long b5 : 29;
  unsigned char b6 : 2;
};
_Static_assert(sizeof(struct s62) == 24, "size s62");
_Static_assert(_Alignof(struct s62) == 8, "align s62");
_Static_assert(offsetof(struct s62, m0) == 0, "off s62.m0");
_Static_assert(offsetof(struct s62, m2) == 2, "off s62.m2");
_Static_assert(offsetof(struct s62, m4) == 8, "off s62.m4");
struct s63 {
  long long b0 : 37;
  long b1 : 28;
};
_Static_assert(sizeof(struct s63) == 16, "size s63");
_Static_assert(_Alignof(struct s63) == 8, "align s63");
struct s64 {
  long long b0 : 16;
  unsigned long  : 0;
  short b2 : 1;
  signed char b3 : 1;
  long long b4 : 50;
  char  : 0;
};
_Static_assert(sizeof(struct s64) == 16, "size s64");
_Static_assert(_Alignof(struct s64) == 8, "align s64");
struct s65 {
  unsigned short m0;
};
_Static_assert(sizeof(struct s65) == 2, "size s65");
_Static_assert(_Alignof(struct s65) == 2, "align s65");
_Static_assert(offsetof(struct s65, m0) == 0, "off s65.m0");
struct s66 {
  unsigned b0 : 14;
  int b1 : 14;
  _Bool b2 : 1;
};
_Static_assert(sizeof(struct s66) == 4, "size s66");
_Static_assert(_Alignof(struct s66) == 4, "align s66");
struct s67 {
  signed char  : 0;
  long long b1 : 49;
  int b2 : 32;
  long long m3;
  char m4;
  unsigned char b5 : 2;
};
_Static_assert(sizeof(struct s67) == 32, "size s67");
_Static_assert(_Alignof(struct s67) == 8, "align s67");
_Static_assert(offsetof(struct s67, m3) == 16, "off s67.m3");
_Static_assert(offsetof(struct s67, m4) == 24, "off s67.m4");
union s68 {
  int  : 27;
  long long  : 5;
  unsigned m2;
  unsigned long m3;
  unsigned short  : 1;
  long long m5;
  _Bool b6 : 1;
};
_Static_assert(sizeof(union s68) == 8, "size s68");
_Static_assert(_Alignof(union s68) == 8, "align s68");
_Static_assert(offsetof(union s68, m2) == 0, "off s68.m2");
_Static_assert(offsetof(union s68, m3) == 0, "off s68.m3");
_Static_assert(offsetof(union s68, m5) == 0, "off s68.m5");
struct s69 {
  signed char  : 0;
  unsigned short b1 : 16;
  unsigned char b2 : 1;
};
_Static_assert(sizeof(struct s69) == 4, "size s69");
_Static_assert(_Alignof(struct s69) == 2, "align s69");
struct s70 {
  long b0 : 26;
};
_Static_assert(sizeof(struct s70) == 4, "size s70");
_Static_assert(_Alignof(struct s70) == 4, "align s70");
struct s71 {
  long long b0 : 41;
  signed char b1 : 7;
  unsigned short b2 : 5;
  signed char m3;
  short  : 5;
  long long b5 : 15;
  _Bool b6 : 1;
};
_Static_assert(sizeof(struct s71) == 16, "size s71");
_Static_assert(_Alignof(struct s71) == 8, "align s71");
_Static_assert(offsetof(struct s71, m3) == 7, "off s71.m3");
struct s72 {
  unsigned long long  : 54;
  short m1;
  _Bool b2 : 1;
  unsigned long b3 : 17;
  unsigned short b4 : 9;
};
_Static_assert(sizeof(struct s72) == 16, "size s72");
_Static_assert(_Alignof(struct s72) == 4, "align s72");
_Static_assert(offsetof(struct s72, m1) == 8, "off s72.m1");
struct s73 {
  unsigned char m0;
  unsigned long b1 : 13;
  long long  : 0;
};
_Static_assert(sizeof(struct s73) == 8, "size s73");
_Static_assert(_Alignof(struct s73) == 4, "align s73");
_Static_assert(offsetof(struct s73, m0) == 0, "off s73.m0");
struct s74 {
  long long b0 : 16;
  long b1 : 24;
  long m2;
  long long m3;
  _Bool b4 : 1;
  unsigned long b5 : 27;
  long b6 : 30;
};
_Static_assert(sizeof(struct s74) == 32, "size s74");
_Static_assert(_Alignof(struct s74) == 8, "align s74");
_Static_assert(offsetof(struct s74, m2) == 8, "off s74.m2");
_Static_assert(offsetof(struct s74, m3) == 16, "off s74.m3");
struct s75 {
  _Bool b0 : 1;
  long m1;
  long long b2 : 45;
  unsigned long  : 24;
  unsigned char b4 : 6;
  signed char b5 : 3;
};
_Static_assert(sizeof(struct s75) == 24, "size s75");
_Static_assert(_Alignof(struct s75) == 8, "align s75");
_Static_assert(offsetof(struct s75, m1) == 4, "off s75.m1");
struct s76 {
  long long b0 : 12;
  short m1;
  unsigned m2;
  long  : 0;
  _Bool b4 : 1;
  int  : 7;
};
_Static_assert(sizeof(struct s76) == 16, "size s76");
_Static_assert(_Alignof(struct s76) == 8, "align s76");
_Static_assert(offsetof(struct s76, m1) == 2, "off s76.m1");
_Static_assert(offsetof(struct s76, m2) == 4, "off s76.m2");
struct s77 {
  unsigned long long  : 0;
  long m1;
  unsigned  : 0;
  unsigned long b3 : 28;
  long long  : 31;
  short m5;
  long b6 : 27;
};
_Static_assert(sizeof(struct s77) == 20, "size s77");
_Static_assert(_Alignof(struct s77) == 4, "align s77");
_Static_assert(offsetof(struct s77, m1) == 0, "off s77.m1");
_Static_assert(offsetof(struct s77, m5) == 12, "off s77.m5");
struct s78 {
  long long m0;
  long long m1;
  signed char m2;
};
_Static_assert(sizeof(struct s78) == 24, "size s78");
_Static_assert(_Alignof(struct s78) == 8, "align s78");
_Static_assert(offsetof(struct s78, m0) == 0, "off s78.m0");
_Static_assert(offsetof(struct s78, m1) == 8, "off s78.m1");
_Static_assert(offsetof(struct s78, m2) == 16, "off s78.m2");
struct s79 {
  unsigned b0 : 14;
  signed char  : 0;
  unsigned long m2;
  short m3;
  unsigned long long m4;
  char m5;
};
_Static_assert(sizeof(struct s79) == 32, "size s79");
_Static_assert(_Alignof(struct s79) == 8, "align s79");
_Static_assert(offsetof(struct s79, m2) == 4, "off s79.m2");
_Static_assert(offsetof(struct s79, m3) == 8, "off s79.m3");
_Static_assert(offsetof(struct s79, m4) == 16, "off s79.m4");
_Static_assert(offsetof(struct s79, m5) == 24, "off s79.m5");
struct s80 {
  short m0;
  unsigned short m1;
  unsigned long b2 : 1;
  unsigned  : 1;
  int m4;
  int b5 : 23;
  unsigned long long b6 : 59;
};
_Static_assert(sizeof(struct s80) == 24, "size s80");
_Static_assert(_Alignof(struct s80) == 8, "align s80");
_Static_assert(offsetof(struct s80, m0) == 0, "off s80.m0");
_Static_assert(offsetof(struct s80, m1) == 2, "off s80.m1");
_Static_assert(offsetof(struct s80, m4) == 8, "off s80.m4");
struct s81 {
  unsigned long m0;
  unsigned short b1 : 15;
  unsigned long b2 : 26;
  unsigned long m3;
};
_Static_assert(sizeof(struct s81) == 16, "size s81");
_Static_assert(_Alignof(struct s81) == 4, "align s81");
_Static_assert(offsetof(struct s81, m0) == 0, "off s81.m0");
_Static_assert(offsetof(struct s81, m3) == 12, "off s81.m3");
union s82 {
  int b0 : 9;
  unsigned long b1 : 14;
};
_Static_assert(sizeof(union s82) == 4, "size s82");
_Static_assert(_Alignof(union s82) == 4, "align s82");
struct s83 {
  unsigned short b0 : 6;
  char b1 : 2;
  unsigned char b2 : 2;
  unsigned b3 : 17;
  signed char m4;
};
_Static_assert(sizeof(struct s83) == 8, "size s83");
_Static_assert(_Alignof(struct s83) == 4, "align s83");
_Static_assert(offsetof(struct s83, m4) == 4, "off s83.m4");
struct s84 {
  long long b0 : 10;
  unsigned long b1 : 11;
  int b2 : 3;
  unsigned long m3;
  unsigned long m4;
  long long b5 : 13;
};
_Static_assert(sizeof(struct s84) == 16, "size s84");
_Static_assert(_Alignof(struct s84) == 8, "align s84");
_Static_assert(offsetof(struct s84, m3) == 4, "off s84.m3");
_Static_assert(offsetof(struct s84, m4) == 8, "off s84.m4");
struct s85 {
  unsigned short m0;
  _Bool m1;
  char b2 : 6;
};
_Static_assert(sizeof(struct s85) == 4, "size s85");
_Static_assert(_Alignof(struct s85) == 2, "align s85");
_Static_assert(offsetof(struct s85, m0) == 0, "off s85.m0");
_Static_assert(offsetof(struct s85, m1) == 2, "off s85.m1");
union s86 {
  signed char b0 : 6;
  signed char b1 : 8;
  signed char m2;
  signed char b3 : 1;
};
_Static_assert(sizeof(union s86) == 1, "size s86");
_Static_assert(_Alignof(union s86) == 1, "align s86");
_Static_assert(offsetof(union s86, m2) == 0, "off s86.m2");
struct s87 {
  char m0;
  int  : 5;
  unsigned char  : 6;
  long m3;
};
_Static_assert(sizeof(struct s87) == 8, "size s87");
_Static_assert(_Alignof(struct s87) == 4, "align s87");
_Static_assert(offsetof(struct s87, m0) == 0, "off s87.m0");
_Static_assert(offsetof(struct s87, m3) == 4, "off s87.m3");
struct s88 {
  unsigned char b0 : 2;
  short b1 : 2;
  signed char b2 : 4;
};
_Static_assert(sizeof(struct s88) == 2, "size s88");
_Static_assert(_Alignof(struct s88) == 2, "align s88");
union s89 {
  unsigned short b0 : 2;
};
_Static_assert(sizeof(union s89) == 2, "size s89");
_Static_assert(_Alignof(union s89) == 2, "align s89");
struct s90 {
  signed char m0;
  short b1 : 10;
  unsigned long long m2;
};
_Static_assert(sizeof(struct s90) == 16, "size s90");
_Static_assert(_Alignof(struct s90) == 8, "align s90");
_Static_assert(offsetof(struct s90, m0) == 0, "off s90.m0");
_Static_assert(offsetof(struct s90, m2) == 8, "off s90.m2");
union s91 {
  int  : 4;
  unsigned m1;
  signed char b2 : 2;
  unsigned char b3 : 5;
  long long b4 : 33;
  short b5 : 8;
};
_Static_assert(sizeof(union s91) == 8, "size s91");
_Static_assert(_Alignof(union s91) == 8, "align s91");
_Static_assert(offsetof(union s91, m1) == 0, "off s91.m1");
struct s92 {
  unsigned long long b0 : 42;
};
_Static_assert(sizeof(struct s92) == 8, "size s92");
_Static_assert(_Alignof(struct s92) == 8, "align s92");
struct s93 {
  char b0 : 1;
  long  : 18;
  unsigned b2 : 30;
  unsigned char b3 : 3;
};
_Static_assert(sizeof(struct s93) == 12, "size s93");
_Static_assert(_Alignof(struct s93) == 4, "align s93");
struct s94 {
  unsigned short  : 0;
  signed char b1 : 5;
  long long  : 0;
};
_Static_assert(sizeof(struct s94) == 8, "size s94");
_Static_assert(_Alignof(struct s94) == 1, "align s94");
struct s95 {
  unsigned long  : 22;
  char z;
};
_Static_assert(sizeof(struct s95) == 4, "size s95");
_Static_assert(_Alignof(struct s95) == 1, "align s95");
_Static_assert(offsetof(struct s95, z) == 3, "off s95.z");
struct s96 {
  unsigned short b0 : 7;
  short m1;
  unsigned  : 27;
};
_Static_assert(sizeof(struct s96) == 8, "size s96");
_Static_assert(_Alignof(struct s96) == 2, "align s96");
_Static_assert(offsetof(struct s96, m1) == 2, "off s96.m1");
union s97 {
  unsigned long b0 : 25;
  long  : 10;
};
_Static_assert(sizeof(union s97) == 4, "size s97");
_Static_assert(_Alignof(union s97) == 4, "align s97");
union s98 {
  unsigned long m0;
};
_Static_assert(sizeof(union s98) == 4, "size s98");
_Static_assert(_Alignof(union s98) == 4, "align s98");
_Static_assert(offsetof(union s98, m0) == 0, "off s98.m0");
struct s99 {
  short b0 : 15;
  unsigned char b1 : 5;
  unsigned long long b2 : 13;
};
_Static_assert(sizeof(struct s99) == 8, "size s99");
_Static_assert(_Alignof(struct s99) == 8, "align s99");
struct s100 {
  long long  : 0;
  long m1;
  unsigned short b2 : 10;
  unsigned short b3 : 1;
  int  : 13;
};
_Static_assert(sizeof(struct s100) == 8, "size s100");
_Static_assert(_Alignof(struct s100) == 4, "align s100");
_Static_assert(offsetof(struct s100, m1) == 0, "off s100.m1");
union s101 {
  long  : 4;
  unsigned long long b1 : 33;
  long long m2;
  short m3;
  unsigned char m4;
  char  : 8;
  unsigned char m6;
};
_Static_assert(sizeof(union s101) == 8, "size s101");
_Static_assert(_Alignof(union s101) == 8, "align s101");
_Static_assert(offsetof(union s101, m2) == 0, "off s101.m2");
_Static_assert(offsetof(union s101, m3) == 0, "off s101.m3");
_Static_assert(offsetof(union s101, m4) == 0, "off s101.m4");
_Static_assert(offsetof(union s101, m6) == 0, "off s101.m6");
union s102 {
  long b0 : 8;
  unsigned char m1;
};
_Static_assert(sizeof(union s102) == 4, "size s102");
_Static_assert(_Alignof(union s102) == 4, "align s102");
_Static_assert(offsetof(union s102, m1) == 0, "off s102.m1");
struct s103 {
  int b0 : 12;
  int m1;
  int b2 : 11;
};
_Static_assert(sizeof(struct s103) == 12, "size s103");
_Static_assert(_Alignof(struct s103) == 4, "align s103");
_Static_assert(offsetof(struct s103, m1) == 4, "off s103.m1");
struct s104 {
  unsigned long long m0;
  short b1 : 5;
};
_Static_assert(sizeof(struct s104) == 16, "size s104");
_Static_assert(_Alignof(struct s104) == 8, "align s104");
_Static_assert(offsetof(struct s104, m0) == 0, "off s104.m0");
struct s105 {
  signed char b0 : 1;
  unsigned long b1 : 1;
  int m2;
};
_Static_assert(sizeof(struct s105) == 8, "size s105");
_Static_assert(_Alignof(struct s105) == 4, "align s105");
_Static_assert(offsetof(struct s105, m2) == 4, "off s105.m2");
union s106 {
  _Bool b0 : 1;
  unsigned char b1 : 6;
  long  : 19;
  long long m3;
  unsigned short m4;
};
_Static_assert(sizeof(union s106) == 8, "size s106");
_Static_assert(_Alignof(union s106) == 8, "align s106");
_Static_assert(offsetof(union s106, m3) == 0, "off s106.m3");
_Static_assert(offsetof(union s106, m4) == 0, "off s106.m4");
struct s107 {
  signed char m0;
  unsigned long b1 : 27;
  unsigned char b2 : 4;
};
_Static_assert(sizeof(struct s107) == 8, "size s107");
_Static_assert(_Alignof(struct s107) == 4, "align s107");
_Static_assert(offsetof(struct s107, m0) == 0, "off s107.m0");
struct s108 {
  unsigned short b0 : 10;
  unsigned long b1 : 17;
};
_Static_assert(sizeof(struct s108) == 4, "size s108");
_Static_assert(_Alignof(struct s108) == 4, "align s108");
struct s109 {
  char b0 : 5;
  unsigned long long m1;
  long long m2;
  signed char b3 : 3;
  signed char b4 : 6;
};
_Static_assert(sizeof(struct s109) == 32, "size s109");
_Static_assert(_Alignof(struct s109) == 8, "align s109");
_Static_assert(offsetof(struct s109, m1) == 8, "off s109.m1");
_Static_assert(offsetof(struct s109, m2) == 16, "off s109.m2");
struct s110 {
  unsigned long long b0 : 50;
  signed char m1;
  short m2;
  unsigned long long b3 : 31;
  int m4;
};
_Static_assert(sizeof(struct s110) == 24, "size s110");
_Static_assert(_Alignof(struct s110) == 8, "align s110");
_Static_assert(offsetof(struct s110, m1) == 7, "off s110.m1");
_Static_assert(offsetof(struct s110, m2) == 8, "off s110.m2");
_Static_assert(offsetof(struct s110, m4) == 16, "off s110.m4");
struct s111 {
  unsigned  : 0;
  unsigned char m1;
};
_Static_assert(sizeof(struct s111) == 1, "size s111");
_Static_assert(_Alignof(struct s111) == 1, "align s111");
_Static_assert(offsetof(struct s111, m1) == 0, "off s111.m1");
struct s112 {
  long long b0 : 2;
  unsigned long long b1 : 1;
  unsigned m2;
  signed char  : 5;
  unsigned char b4 : 2;
  long long b5 : 22;
};
_Static_assert(sizeof(struct s112) == 16, "size s112");
_Static_assert(_Alignof(struct s112) == 8, "align s112");
_Static_assert(offsetof(struct s112, m2) == 4, "off s112.m2");
struct s113 {
  unsigned m0;
  short b1 : 10;
  char m2;
  unsigned char  : 4;
};
_Static_assert(sizeof(struct s113) == 8, "size s113");
_Static_assert(_Alignof(struct s113) == 4, "align s113");
_Static_assert(offsetof(struct s113, m0) == 0, "off s113.m0");
_Static_assert(offsetof(struct s113, m2) == 6, "off s113.m2");
struct s114 {
  short m0;
};
_Static_assert(sizeof(struct s114) == 2, "size s114");
_Static_assert(_Alignof(struct s114) == 2, "align s114");
_Static_assert(offsetof(struct s114, m0) == 0, "off s114.m0");
struct s115 {
  long m0;
  short  : 9;
  unsigned long long  : 36;
};
_Static_assert(sizeof(struct s115) == 16, "size s115");
_Static_assert(_Alignof(struct s115) == 4, "align s115");
_Static_assert(offsetof(struct s115, m0) == 0, "off s115.m0");
struct s116 {
  int  : 4;
  long m1;
  short m2;
};
_Static_assert(sizeof(struct s116) == 12, "size s116");
_Static_assert(_Alignof(struct s116) == 4, "align s116");
_Static_assert(offsetof(struct s116, m1) == 4, "off s116.m1");
_Static_assert(offsetof(struct s116, m2) == 8, "off s116.m2");
union s117 {
  unsigned long m0;
  long long b1 : 55;
  unsigned short  : 8;
  unsigned b3 : 3;
  unsigned long b4 : 5;
  unsigned long long m5;
};
_Static_assert(sizeof(union s117) == 8, "size s117");
_Static_assert(_Alignof(union s117) == 8, "align s117");
_Static_assert(offsetof(union s117, m0) == 0, "off s117.m0");
_Static_assert(offsetof(union s117, m5) == 0, "off s117.m5");
struct s118 {
  char b0 : 2;
  char b1 : 1;
};
_Static_assert(sizeof(struct s118) == 1, "size s118");
_Static_assert(_Alignof(struct s118) == 1, "align s118");
struct s119 {
  int b0 : 29;
  unsigned long long  : 52;
  signed char m2;
};
_Static_assert(sizeof(struct s119) == 16, "size s119");
_Static_assert(_Alignof(struct s119) == 4, "align s119");
_Static_assert(offsetof(struct s119, m2) == 15, "off s119.m2");
struct s120 {
  long  : 11;
  short m1;
  unsigned long m2;
  char b3 : 7;
  long m4;
};
_Static_assert(sizeof(struct s120) == 16, "size s120");
_Static_assert(_Alignof(struct s120) == 4, "align s120");
_Static_assert(offsetof(struct s120, m1) == 2, "off s120.m1");
_Static_assert(offsetof(struct s120, m2) == 4, "off s120.m2");
_Static_assert(offsetof(struct s120, m4) == 12, "off s120.m4");
struct s121 {
  unsigned long m0;
  unsigned m1;
  _Bool  : 1;
  unsigned char b3 : 3;
  unsigned char b4 : 4;
  _Bool b5 : 1;
};
_Static_assert(sizeof(struct s121) == 12, "size s121");
_Static_assert(_Alignof(struct s121) == 4, "align s121");
_Static_assert(offsetof(struct s121, m0) == 0, "off s121.m0");
_Static_assert(offsetof(struct s121, m1) == 4, "off s121.m1");
union s122 {
  char  : 5;
  char z;
};
_Static_assert(sizeof(union s122) == 1, "size s122");
_Static_assert(_Alignof(union s122) == 1, "align s122");
_Static_assert(offsetof(union s122, z) == 0, "off s122.z");
struct s123 {
  short b0 : 2;
  unsigned char m1;
  int m2;
  char m3;
  signed char m4;
  unsigned long long b5 : 34;
};
_Static_assert(sizeof(struct s123) == 16, "size s123");
_Static_assert(_Alignof(struct s123) == 8, "align s123");
_Static_assert(offsetof(struct s123, m1) == 1, "off s123.m1");
_Static_assert(offsetof(struct s123, m2) == 4, "off s123.m2");
_Static_assert(offsetof(struct s123, m3) == 8, "off s123.m3");
_Static_assert(offsetof(struct s123, m4) == 9, "off s123.m4");
struct s124 {
  unsigned long b0 : 7;
  char b1 : 3;
  unsigned  : 0;
};
_Static_assert(sizeof(struct s124) == 4, "size s124");
_Static_assert(_Alignof(struct s124) == 4, "align s124");
union s125 {
  long long b0 : 59;
  unsigned m1;
  unsigned short  : 9;
  signed char b3 : 3;
  char m4;
};
_Static_assert(sizeof(union s125) == 8, "size s125");
_Static_assert(_Alignof(union s125) == 8, "align s125");
_Static_assert(offsetof(union s125, m1) == 0, "off s125.m1");
_Static_assert(offsetof(union s125, m4) == 0, "off s125.m4");
union s126 {
  unsigned long  : 26;
  int m1;
};
_Static_assert(sizeof(union s126) == 4, "size s126");
_Static_assert(_Alignof(union s126) == 4, "align s126");
_Static_assert(offsetof(union s126, m1) == 0, "off s126.m1");
struct s127 {
  unsigned long long b0 : 52;
  signed char b1 : 4;
};
_Static_assert(sizeof(struct s127) == 8, "size s127");
_Static_assert(_Alignof(struct s127) == 8, "align s127");
union s128 {
  unsigned b0 : 6;
  unsigned char  : 7;
  unsigned char  : 2;
  short  : 0;
  unsigned char b4 : 7;
};
_Static_assert(sizeof(union s128) == 4, "size s128");
_Static_assert(_Alignof(union s128) == 4, "align s128");
struct s129 {
  long b0 : 12;
  unsigned long long b1 : 21;
};
_Static_assert(sizeof(struct s129) == 8, "size s129");
_Static_assert(_Alignof(struct s129) == 8, "align s129");
struct s130 {
  unsigned long long b0 : 40;
};
_Static_assert(sizeof(struct s130) == 8, "size s130");
_Static_assert(_Alignof(struct s130) == 8, "align s130");
struct s131 {
  long long b0 : 6;
};
_Static_assert(sizeof(struct s131) == 8, "size s131");
_Static_assert(_Alignof(struct s131) == 8, "align s131");
struct s132 {
  unsigned long long  : 42;
  unsigned long m1;
  unsigned short m2;
};
_Static_assert(sizeof(struct s132) == 16, "size s132");
_Static_assert(_Alignof(struct s132) == 4, "align s132");
_Static_assert(offsetof(struct s132, m1) == 8, "off s132.m1");
_Static_assert(offsetof(struct s132, m2) == 12, "off s132.m2");
struct s133 {
  _Bool m0;
};
_Static_assert(sizeof(struct s133) == 1, "size s133");
_Static_assert(_Alignof(struct s133) == 1, "align s133");
_Static_assert(offsetof(struct s133, m0) == 0, "off s133.m0");
struct s134 {
  unsigned long m0;
  unsigned short  : 0;
  unsigned long long b2 : 57;
  _Bool b3 : 1;
  unsigned char b4 : 6;
};
_Static_assert(sizeof(struct s134) == 16, "size s134");
_Static_assert(_Alignof(struct s134) == 8, "align s134");
_Static_assert(offsetof(struct s134, m0) == 0, "off s134.m0");
struct s135 {
  signed char b0 : 7;
  signed char m1;
  long long b2 : 10;
  short m3;
};
_Static_assert(sizeof(struct s135) == 8, "size s135");
_Static_assert(_Alignof(struct s135) == 8, "align s135");
_Static_assert(offsetof(struct s135, m1) == 1, "off s135.m1");
_Static_assert(offsetof(struct s135, m3) == 4, "off s135.m3");
struct s136 {
  long m0;
  int b1 : 16;
  int b2 : 24;
};
_Static_assert(sizeof(struct s136) == 12, "size s136");
_Static_assert(_Alignof(struct s136) == 4, "align s136");
_Static_assert(offsetof(struct s136, m0) == 0, "off s136.m0");
struct s137 {
  long long m0;
  signed char b1 : 4;
};
_Static_assert(sizeof(struct s137) == 16, "size s137");
_Static_assert(_Alignof(struct s137) == 8, "align s137");
_Static_assert(offsetof(struct s137, m0) == 0, "off s137.m0");
struct s138 {
  unsigned long m0;
  short m1;
  unsigned char m2;
  _Bool b3 : 1;
  unsigned m4;
  unsigned long long b5 : 6;
};
_Static_assert(sizeof(struct s138) == 16, "size s138");
_Static_assert(_Alignof(struct s138) == 8, "align s138");
_Static_assert(offsetof(struct s138, m0) == 0, "off s138.m0");
_Static_assert(offsetof(struct s138, m1) == 4, "off s138.m1");
_Static_assert(offsetof(struct s138, m2) == 6, "off s138.m2");
_Static_assert(offsetof(struct s138, m4) == 8, "off s138.m4");
struct s139 {
  short b0 : 6;
};
_Static_assert(sizeof(struct s139) == 2, "size s139");
_Static_assert(_Alignof(struct s139) == 2, "align s139");
struct s140 {
  long b0 : 20;
};
_Static_assert(sizeof(struct s140) == 4, "size s140");
_Static_assert(_Alignof(struct s140) == 4, "align s140");
struct s141 {
  _Bool b0 : 1;
  long long m1;
  unsigned long  : 3;
  unsigned short m3;
  unsigned char b4 : 4;
  signed char  : 0;
};
_Static_assert(sizeof(struct s141) == 24, "size s141");
_Static_assert(_Alignof(struct s141) == 8, "align s141");
_Static_assert(offsetof(struct s141, m1) == 8, "off s141.m1");
_Static_assert(offsetof(struct s141, m3) == 18, "off s141.m3");
struct s142 {
  unsigned long long b0 : 14;
  unsigned long long b1 : 27;
  long m2;
};
_Static_assert(sizeof(struct s142) == 16, "size s142");
_Static_assert(_Alignof(struct s142) == 8, "align s142");
_Static_assert(offsetof(struct s142, m2) == 8, "off s142.m2");
union s143 {
  int  : 32;
  long b1 : 25;
  unsigned short  : 0;
};
_Static_assert(sizeof(union s143) == 4, "size s143");
_Static_assert(_Alignof(union s143) == 4, "align s143");
union s144 {
  long m0;
};
_Static_assert(sizeof(union s144) == 4, "size s144");
_Static_assert(_Alignof(union s144) == 4, "align s144");
_Static_assert(offsetof(union s144, m0) == 0, "off s144.m0");
struct s145 {
  long m0;
  unsigned short b1 : 1;
  unsigned short m2;
  unsigned char b3 : 2;
};
_Static_assert(sizeof(struct s145) == 12, "size s145");
_Static_assert(_Alignof(struct s145) == 4, "align s145");
_Static_assert(offsetof(struct s145, m0) == 0, "off s145.m0");
_Static_assert(offsetof(struct s145, m2) == 6, "off s145.m2");
struct s146 {
  char b0 : 5;
  signed char b1 : 6;
};
_Static_assert(sizeof(struct s146) == 2, "size s146");
_Static_assert(_Alignof(struct s146) == 1, "align s146");
struct s147 {
  int  : 0;
  char z;
};
_Static_assert(sizeof(struct s147) == 1, "size s147");
_Static_assert(_Alignof(struct s147) == 1, "align s147");
_Static_assert(offsetof(struct s147, z) == 0, "off s147.z");
struct s148 {
  short m0;
  char m1;
};
_Static_assert(sizeof(struct s148) == 4, "size s148");
_Static_assert(_Alignof(struct s148) == 2, "align s148");
_Static_assert(offsetof(struct s148, m0) == 0, "off s148.m0");
_Static_assert(offsetof(struct s148, m1) == 2, "off s148.m1");
struct s149 {
  int  : 19;
  short  : 0;
  char z;
};
_Static_assert(sizeof(struct s149) == 5, "size s149");
_Static_assert(_Alignof(struct s149) == 1, "align s149");
_Static_assert(offsetof(struct s149, z) == 4, "off s149.z");
int main(void) { return 0; }
