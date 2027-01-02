-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax

/-!
# The functions on 64-bit integers for RV32

The functions of `safecc.Front.Wide.helpers` as terms of the core
language: what `Wide.lower` adds to a program. Written by
`scripts/fp-helpers.lean` (argument `wide`) from their C text, which says
what they are; `safecc_tests/WideHelpers.lean` checks that these are the
terms the elaborator gives for it. Do not edit.
-/

namespace safecc.Front.Wide.Core

open safecc.C

/-- `__safecc_ll_mk`. -/
def mk : FunDef where
  name := "__safecc_ll_mk"
  ret := (.composite .struct "__safecc_ll")
  params := [("lo", (.int .uint)), ("hi", (.int .uint))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.load (.int
        .uint) (.var "lo")))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.load (.int
        .uint) (.var "hi")))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_lo`. -/
def lo : FunDef where
  name := "__safecc_ll_lo"
  ret := (.int .uint)
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")))

/-- `__safecc_ll_nz`. -/
def nz : FunDef where
  name := "__safecc_ll_nz"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cmp .ne .uint (.binop .bor .uint (.load (.int .uint) (.member (.var "a")
        .struct "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "hi"))) (.cast (.int .int) (.int .uint) (.intConst .int 0))))

/-- `__safecc_ll_sext`. -/
def sext : FunDef where
  name := "__safecc_ll_sext"
  ret := (.composite .struct "__safecc_ll")
  params := [("x", (.int .int))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.cast (.int
        .int) (.int .uint) (.load (.int .int) (.var "x"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.cond (.cmp
        .lt .int (.load (.int .int) (.var "x")) (.intConst .int 0)) (.unop .bnot .uint (.intConst
        .uint 0)) (.intConst .uint 0)))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_zext`. -/
def zext : FunDef where
  name := "__safecc_ll_zext"
  ret := (.composite .struct "__safecc_ll")
  params := [("x", (.int .uint))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.load (.int
        .uint) (.var "x")))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.cast (.int
        .int) (.int .uint) (.intConst .int 0)))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_add`. -/
def add : FunDef where
  name := "__safecc_ll_add"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .add
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .add
        .uint (.binop .add .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "hi")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))) (.cast (.int
        .int) (.int .uint) (.cmp .lt .uint (.load (.int .uint) (.member (.var "r") .struct
        "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "lo"))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_sub`. -/
def sub : FunDef where
  name := "__safecc_ll_sub"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .sub
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .sub
        .uint (.binop .sub .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "hi")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))) (.cast (.int
        .int) (.int .uint) (.cmp .lt .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll"
        "lo"))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_mul`. -/
def mul : FunDef where
  name := "__safecc_ll_mul"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("a0", (.int .uint)), ("a1", (.int .uint)), ("b0", (.int .uint)), ("b1", (.int
      .uint)), ("p00", (.int .uint)), ("p01", (.int .uint)), ("p10", (.int .uint)), ("p11", (.int
      .uint)), ("mid", (.int .uint)), ("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.expr (.assign (.int .uint) (.var "a0") (.binop .band .uint (.load (.int .uint) (.member
        (.var "a") .struct "__safecc_ll" "lo")) (.intConst .uint 65535)))) <|
    .seq (.expr (.assign (.int .uint) (.var "a1") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "a") .struct "__safecc_ll" "lo")) (.intConst .int 16)))) <|
    .seq (.expr (.assign (.int .uint) (.var "b0") (.binop .band .uint (.load (.int .uint) (.member
        (.var "b") .struct "__safecc_ll" "lo")) (.intConst .uint 65535)))) <|
    .seq (.expr (.assign (.int .uint) (.var "b1") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "b") .struct "__safecc_ll" "lo")) (.intConst .int 16)))) <|
    .seq (.expr (.assign (.int .uint) (.var "p00") (.binop .mul .uint (.load (.int .uint) (.var
        "a0")) (.load (.int .uint) (.var "b0"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "p01") (.binop .mul .uint (.load (.int .uint) (.var
        "a0")) (.load (.int .uint) (.var "b1"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "p10") (.binop .mul .uint (.load (.int .uint) (.var
        "a1")) (.load (.int .uint) (.var "b0"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "p11") (.binop .mul .uint (.load (.int .uint) (.var
        "a1")) (.load (.int .uint) (.var "b1"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "mid") (.binop .add .uint (.binop .add .uint (.binop
        .shr .uint (.load (.int .uint) (.var "p00")) (.intConst .int 16)) (.binop .band .uint
        (.load (.int .uint) (.var "p01")) (.intConst .uint 65535))) (.binop .band .uint (.load
        (.int .uint) (.var "p10")) (.intConst .uint 65535))))) <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .bor
        .uint (.binop .band .uint (.load (.int .uint) (.var "p00")) (.intConst .uint 65535))
        (.binop .shl .uint (.load (.int .uint) (.var "mid")) (.intConst .int 16))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .add
        .uint (.binop .add .uint (.binop .add .uint (.binop .add .uint (.binop .add .uint (.load
        (.int .uint) (.var "p11")) (.binop .shr .uint (.load (.int .uint) (.var "p01")) (.intConst
        .int 16))) (.binop .shr .uint (.load (.int .uint) (.var "p10")) (.intConst .int 16)))
        (.binop .shr .uint (.load (.int .uint) (.var "mid")) (.intConst .int 16))) (.binop .mul
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "hi")))) (.binop .mul .uint (.load (.int
        .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int .uint) (.member (.var
        "b") .struct "__safecc_ll" "lo")))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_band`. -/
def band : FunDef where
  name := "__safecc_ll_band"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .band
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .band
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_bor`. -/
def bor : FunDef where
  name := "__safecc_ll_bor"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .bor
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .bor
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_bxor`. -/
def bxor : FunDef where
  name := "__safecc_ll_bxor"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .bxor
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .bxor
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_neg`. -/
def neg : FunDef where
  name := "__safecc_ll_neg"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .sub
        .uint (.intConst .uint 0) (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .add
        .uint (.unop .bnot .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "hi"))) (.cast (.int .int) (.int .uint) (.cmp .eq .uint (.load (.int .uint) (.member (.var
        "a") .struct "__safecc_ll" "lo")) (.cast (.int .int) (.int .uint) (.intConst .int 0)))))))
        <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_bnot`. -/
def bnot : FunDef where
  name := "__safecc_ll_bnot"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.unop .bnot
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.unop .bnot
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi"))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_shl`. -/
def shl : FunDef where
  name := "__safecc_ll_shl"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("n", (.int .uint))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.load (.composite .struct "__safecc_ll") (.var "a"))))
       (.skip)) <|
    .seq (.ite (.cmp .ge .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 32)))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.cast
           (.int .int) (.int .uint) (.intConst .int 0)))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .shl
            .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.binop .sub
            .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint) (.intConst .int
            32))))))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .shl .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load
           (.int .uint) (.var "n"))))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .bor
            .uint (.binop .shl .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
            "hi")) (.load (.int .uint) (.var "n"))) (.binop .shr .uint (.load (.int .uint) (.member
            (.var "a") .struct "__safecc_ll" "lo")) (.binop .sub .uint (.cast (.int .int) (.int
            .uint) (.intConst .int 32)) (.load (.int .uint) (.var "n")))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_shr`. -/
def shr : FunDef where
  name := "__safecc_ll_shr"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("n", (.int .uint))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.load (.composite .struct "__safecc_ll") (.var "a"))))
       (.skip)) <|
    .seq (.ite (.cmp .ge .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 32)))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .shr .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.binop
           .sub .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint) (.intConst
           .int 32)))))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.cast (.int
            .int) (.int .uint) (.intConst .int 0))))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .bor .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
           "__safecc_ll" "lo")) (.load (.int .uint) (.var "n"))) (.binop .shl .uint (.load (.int
           .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.binop .sub .uint (.cast (.int
           .int) (.int .uint) (.intConst .int 32)) (.load (.int .uint) (.var "n"))))))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .shr
            .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int
            .uint) (.var "n")))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_sar`. -/
def sar : FunDef where
  name := "__safecc_ll_sar"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("n", (.int .uint))]
  body := .block [("r", (.composite .struct "__safecc_ll")), ("s", (.int .uint))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.var "s") (.cond (.binop .shr .uint (.load (.int .uint)
        (.member (.var "a") .struct "__safecc_ll" "hi")) (.intConst .int 31)) (.unop .bnot .uint
        (.intConst .uint 0)) (.intConst .uint 0)))) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.load (.composite .struct "__safecc_ll") (.var "a"))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 32)))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.load
           (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.load (.int
            .uint) (.var "s"))))
       (.ite (.cmp .gt .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
           (.intConst .int 32)))
          (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo")
              (.binop .bor .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
              "__safecc_ll" "hi")) (.binop .sub .uint (.load (.int .uint) (.var "n")) (.cast (.int
              .int) (.int .uint) (.intConst .int 32)))) (.binop .shl .uint (.load (.int .uint)
              (.var "s")) (.binop .sub .uint (.cast (.int .int) (.int .uint) (.intConst .int 64))
              (.load (.int .uint) (.var "n"))))))) <|
           .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.load (.int
               .uint) (.var "s"))))
          (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo")
              (.binop .bor .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
              "__safecc_ll" "lo")) (.load (.int .uint) (.var "n"))) (.binop .shl .uint (.load (.int
              .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.binop .sub .uint (.cast
              (.int .int) (.int .uint) (.intConst .int 32)) (.load (.int .uint) (.var "n"))))))) <|
           .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .bor
               .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
               "__safecc_ll" "hi")) (.load (.int .uint) (.var "n"))) (.binop .shl .uint (.load
               (.int .uint) (.var "s")) (.binop .sub .uint (.cast (.int .int) (.int .uint)
               (.intConst .int 32)) (.load (.int .uint) (.var "n"))))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_eq`. -/
def eq : FunDef where
  name := "__safecc_ll_eq"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.logAnd (.cmp .eq .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "lo")))
        (.cmp .eq .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load
        (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi")))))

/-- `__safecc_ll_ne`. -/
def ne : FunDef where
  name := "__safecc_ll_ne"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.logOr (.cmp .ne .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "lo")))
        (.cmp .ne .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load
        (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi")))))

/-- `__safecc_ll_ltu`. -/
def ltu : FunDef where
  name := "__safecc_ll_ltu"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.logOr (.cmp .lt .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "hi")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi")))
        (.logAnd (.cmp .eq .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "hi")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))) (.cmp .lt
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))))

/-- `__safecc_ll_leu`. -/
def leu : FunDef where
  name := "__safecc_ll_leu"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.lnot (.call (.function (.int .int) [(.composite .struct "__safecc_ll"),
        (.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_ltu") [(.load
        (.composite .struct "__safecc_ll") (.var "b")), (.load (.composite .struct "__safecc_ll")
        (.var "a"))])))

/-- `__safecc_ll_gtu`. -/
def gtu : FunDef where
  name := "__safecc_ll_gtu"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.call (.function (.int .int) [(.composite .struct "__safecc_ll"), (.composite
        .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_ltu") [(.load (.composite .struct
        "__safecc_ll") (.var "b")), (.load (.composite .struct "__safecc_ll") (.var "a"))]))

/-- `__safecc_ll_geu`. -/
def geu : FunDef where
  name := "__safecc_ll_geu"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.lnot (.call (.function (.int .int) [(.composite .struct "__safecc_ll"),
        (.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_ltu") [(.load
        (.composite .struct "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll")
        (.var "b"))])))

/-- `__safecc_ll_lts`. -/
def lts : FunDef where
  name := "__safecc_ll_lts"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("x", (.int .uint)), ("y", (.int .uint))] <|
    .seq (.expr (.assign (.int .uint) (.var "x") (.binop .bxor .uint (.load (.int .uint) (.member
        (.var "a") .struct "__safecc_ll" "hi")) (.intConst .uint 2147483648)))) <|
    .seq (.expr (.assign (.int .uint) (.var "y") (.binop .bxor .uint (.load (.int .uint) (.member
        (.var "b") .struct "__safecc_ll" "hi")) (.intConst .uint 2147483648)))) <|
    .return (some (.logOr (.cmp .lt .uint (.load (.int .uint) (.var "x")) (.load (.int .uint) (.var
        "y"))) (.logAnd (.cmp .eq .uint (.load (.int .uint) (.var "x")) (.load (.int .uint) (.var
        "y"))) (.cmp .lt .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo"))
        (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))))

/-- `__safecc_ll_les`. -/
def les : FunDef where
  name := "__safecc_ll_les"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.lnot (.call (.function (.int .int) [(.composite .struct "__safecc_ll"),
        (.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_lts") [(.load
        (.composite .struct "__safecc_ll") (.var "b")), (.load (.composite .struct "__safecc_ll")
        (.var "a"))])))

/-- `__safecc_ll_gts`. -/
def gts : FunDef where
  name := "__safecc_ll_gts"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.call (.function (.int .int) [(.composite .struct "__safecc_ll"), (.composite
        .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_lts") [(.load (.composite .struct
        "__safecc_ll") (.var "b")), (.load (.composite .struct "__safecc_ll") (.var "a"))]))

/-- `__safecc_ll_ges`. -/
def ges : FunDef where
  name := "__safecc_ll_ges"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.lnot (.call (.function (.int .int) [(.composite .struct "__safecc_ll"),
        (.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_lts") [(.load
        (.composite .struct "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll")
        (.var "b"))])))

/-- `__safecc_ll_divu`. -/
def divu : FunDef where
  name := "__safecc_ll_divu"
  ret := (.composite .struct "__safecc_ll")
  params := [("n", (.composite .struct "__safecc_ll")), ("d", (.composite .struct "__safecc_ll"))]
  body := .block [("r0", (.int .uint)), ("r1", (.int .uint)), ("x", (.int .uint)), ("y", (.int
      .uint)), ("x0", (.int .uint)), ("x1", (.int .uint)), ("a", (.int .uint)), ("b", (.int
      .uint)), ("e", (.int .uint)), ("e0", (.int .uint)), ("e1", (.int .uint)), ("s", (.int
      .uint)), ("t", (.int .uint)), ("u", (.int .uint)), ("q", (.composite .struct "__safecc_ll"))]
      <|
    .seq (.expr (.assign (.int .uint) (.var "r0") (.load (.int .uint) (.member (.var "n") .struct
        "__safecc_ll" "lo")))) <|
    .seq (.expr (.assign (.int .uint) (.var "r1") (.load (.int .uint) (.member (.var "n") .struct
        "__safecc_ll" "hi")))) <|
    .seq (.expr (.assign (.int .uint) (.var "x") (.load (.int .uint) (.member (.var "d") .struct
        "__safecc_ll" "lo")))) <|
    .seq (.expr (.assign (.int .uint) (.var "y") (.load (.int .uint) (.member (.var "d") .struct
        "__safecc_ll" "hi")))) <|
    .seq (.expr (.assign (.int .uint) (.var "x0") (.binop .band .uint (.load (.int .uint) (.var
        "x")) (.intConst .uint 65535)))) <|
    .seq (.expr (.assign (.int .uint) (.var "x1") (.binop .shr .uint (.load (.int .uint) (.var
        "x")) (.intConst .int 16)))) <|
    .seq (.expr (.assign (.int .uint) (.var "a") (.intConst .uint 0))) <|
    .seq (.expr (.assign (.int .uint) (.var "b") (.intConst .uint 0))) <|
    .seq (.uninit "e" (.int .uint)) <|
    .seq (.uninit "e0" (.int .uint)) <|
    .seq (.uninit "e1" (.int .uint)) <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "u" (.int .uint)) <|
    .seq (.uninit "q" (.composite .struct "__safecc_ll")) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "y")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "r1")) (.cast (.int .int) (.int .uint)
           (.intConst .int 0)))
           (.seq (.expr (.assign (.int .uint) (.member (.var "q") .struct "__safecc_ll" "lo")
               (.binop .div .uint (.load (.int .uint) (.var "r0")) (.load (.int .uint) (.var
               "x"))))) <|
            .seq (.expr (.assign (.int .uint) (.member (.var "q") .struct "__safecc_ll" "hi")
                (.intConst .uint 0))) <|
            .return (some (.load (.composite .struct "__safecc_ll") (.var "q"))))
           (.skip)) <|
        .seq (.expr (.assign (.int .uint) (.var "b") (.binop .div .uint (.load (.int .uint) (.var
            "r1")) (.load (.int .uint) (.var "x"))))) <|
        .seq (.expr (.assign (.int .uint) (.var "r1") (.binop .rem .uint (.load (.int .uint) (.var
            "r1")) (.load (.int .uint) (.var "x"))))) <|
        .ite (.cmp .eq .uint (.load (.int .uint) (.var "x1")) (.cast (.int .int) (.int .uint)
            (.intConst .int 0)))
          (.seq (.expr (.assign (.int .uint) (.var "t") (.binop .bor .uint (.binop .shl .uint
              (.load (.int .uint) (.var "r1")) (.intConst .int 16)) (.binop .shr .uint (.load (.int
              .uint) (.var "r0")) (.intConst .int 16))))) <|
           .seq (.expr (.assign (.int .uint) (.var "u") (.binop .bor .uint (.binop .shl .uint
               (.binop .rem .uint (.load (.int .uint) (.var "t")) (.load (.int .uint) (.var "x")))
               (.intConst .int 16)) (.binop .band .uint (.load (.int .uint) (.var "r0")) (.intConst
               .uint 65535))))) <|
           .seq (.expr (.assign (.int .uint) (.member (.var "q") .struct "__safecc_ll" "lo")
               (.binop .bor .uint (.binop .shl .uint (.binop .div .uint (.load (.int .uint) (.var
               "t")) (.load (.int .uint) (.var "x"))) (.intConst .int 16)) (.binop .div .uint
               (.load (.int .uint) (.var "u")) (.load (.int .uint) (.var "x")))))) <|
           .seq (.expr (.assign (.int .uint) (.member (.var "q") .struct "__safecc_ll" "hi") (.load
               (.int .uint) (.var "b")))) <|
           .return (some (.load (.composite .struct "__safecc_ll") (.var "q"))))
          (.skip))
       (.skip)) <|
    .seq (.for (some (.logOr (.cmp .gt .uint (.load (.int .uint) (.var "r1")) (.load (.int .uint)
        (.var "y"))) (.logAnd (.cmp .eq .uint (.load (.int .uint) (.var "r1")) (.load (.int .uint)
        (.var "y"))) (.cmp .ge .uint (.load (.int .uint) (.var "r0")) (.load (.int .uint) (.var
        "x")))))) (some (.assignOp .uint .add .uint false (.var "a") (.load (.int .uint) (.var
        "e"))))
       (.seq (.ite (.cmp .ne .uint (.load (.int .uint) (.var "y")) (.cast (.int .int) (.int .uint)
           (.intConst .int 0)))
           (.expr (.assign (.int .uint) (.var "e") (.cond (.cmp .gt .uint (.load (.int .uint) (.var
               "r1")) (.load (.int .uint) (.var "y"))) (.binop .div .uint (.load (.int .uint) (.var
               "r1")) (.binop .add .uint (.load (.int .uint) (.var "y")) (.intConst .uint 1)))
               (.intConst .uint 1))))
           (.expr (.assign (.int .uint) (.var "e") (.cond (.cmp .eq .uint (.load (.int .uint) (.var
               "r1")) (.cast (.int .int) (.int .uint) (.intConst .int 0))) (.binop .div .uint
               (.load (.int .uint) (.var "r0")) (.load (.int .uint) (.var "x"))) (.cond (.cmp .gt
               .uint (.load (.int .uint) (.var "r1")) (.load (.int .uint) (.var "x1"))) (.binop
               .shl .uint (.binop .div .uint (.load (.int .uint) (.var "r1")) (.binop .add .uint
               (.load (.int .uint) (.var "x1")) (.intConst .uint 1))) (.intConst .int 16)) (.binop
               .div .uint (.binop .bor .uint (.binop .shl .uint (.load (.int .uint) (.var "r1"))
               (.intConst .int 16)) (.binop .shr .uint (.load (.int .uint) (.var "r0")) (.intConst
               .int 16))) (.binop .add .uint (.load (.int .uint) (.var "x1")) (.intConst .uint
               1)))))))) <|
        .seq (.expr (.assign (.int .uint) (.var "e0") (.binop .band .uint (.load (.int .uint) (.var
            "e")) (.intConst .uint 65535)))) <|
        .seq (.expr (.assign (.int .uint) (.var "e1") (.binop .shr .uint (.load (.int .uint) (.var
            "e")) (.intConst .int 16)))) <|
        .seq (.expr (.assign (.int .uint) (.var "s") (.binop .mul .uint (.load (.int .uint) (.var
            "e0")) (.load (.int .uint) (.var "x1"))))) <|
        .seq (.expr (.assign (.int .uint) (.var "t") (.binop .mul .uint (.load (.int .uint) (.var
            "e1")) (.load (.int .uint) (.var "x0"))))) <|
        .seq (.expr (.assign (.int .uint) (.var "u") (.binop .add .uint (.binop .add .uint (.binop
            .shr .uint (.binop .mul .uint (.load (.int .uint) (.var "e0")) (.load (.int .uint)
            (.var "x0"))) (.intConst .int 16)) (.binop .band .uint (.load (.int .uint) (.var "s"))
            (.intConst .uint 65535))) (.binop .band .uint (.load (.int .uint) (.var "t"))
            (.intConst .uint 65535))))) <|
        .seq (.expr (.assign (.int .uint) (.var "s") (.binop .add .uint (.binop .add .uint (.binop
            .add .uint (.binop .mul .uint (.load (.int .uint) (.var "e1")) (.load (.int .uint)
            (.var "x1"))) (.binop .shr .uint (.load (.int .uint) (.var "s")) (.intConst .int 16)))
            (.binop .shr .uint (.load (.int .uint) (.var "t")) (.intConst .int 16))) (.binop .shr
            .uint (.load (.int .uint) (.var "u")) (.intConst .int 16))))) <|
        .seq (.expr (.assign (.int .uint) (.var "t") (.binop .mul .uint (.load (.int .uint) (.var
            "e")) (.load (.int .uint) (.var "x"))))) <|
        .seq (.expr (.assign (.int .uint) (.var "r1") (.binop .sub .uint (.binop .sub .uint (.binop
            .sub .uint (.load (.int .uint) (.var "r1")) (.load (.int .uint) (.var "s"))) (.binop
            .mul .uint (.load (.int .uint) (.var "e")) (.load (.int .uint) (.var "y")))) (.cast
            (.int .int) (.int .uint) (.cmp .lt .uint (.load (.int .uint) (.var "r0")) (.load (.int
            .uint) (.var "t"))))))) <|
        .expr (.assign (.int .uint) (.var "r0") (.binop .sub .uint (.load (.int .uint) (.var "r0"))
            (.load (.int .uint) (.var "t")))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "q") .struct "__safecc_ll" "lo") (.load (.int
        .uint) (.var "a")))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "q") .struct "__safecc_ll" "hi") (.load (.int
        .uint) (.var "b")))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "q")))

/-- `__safecc_ll_remu`. -/
def remu : FunDef where
  name := "__safecc_ll_remu"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.ite (.logAnd (.logAnd (.cmp .eq .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "hi")) (.cast (.int .int) (.int .uint) (.intConst .int 0))) (.cmp .eq .uint
        (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi")) (.cast (.int .int)
        (.int .uint) (.intConst .int 0)))) (.cmp .ne .uint (.load (.int .uint) (.member (.var "b")
        .struct "__safecc_ll" "lo")) (.cast (.int .int) (.int .uint) (.intConst .int 0))))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .rem .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load
           (.int .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
        .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.cast
            (.int .int) (.int .uint) (.intConst .int 0)))) <|
        .return (some (.load (.composite .struct "__safecc_ll") (.var "r"))))
       (.skip)) <|
    .return (some (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct
        "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_sub")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.call (.function (.composite
        .struct "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct
        "__safecc_ll")] false) (.funcAddr "__safecc_ll_mul") [(.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_divu") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]), (.load (.composite .struct
        "__safecc_ll") (.var "b"))])]))

/-- `__safecc_ll_divs`. -/
def divs : FunDef where
  name := "__safecc_ll_divs"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("na", (.int .uint)), ("nb", (.int .uint))] <|
    .seq (.expr (.assign (.int .uint) (.var "na") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "a") .struct "__safecc_ll" "hi")) (.intConst .int 31)))) <|
    .seq (.expr (.assign (.int .uint) (.var "nb") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "b") .struct "__safecc_ll" "hi")) (.intConst .int 31)))) <|
    .seq (.ite (.load (.int .uint) (.var "na"))
       (.expr (.assign (.composite .struct "__safecc_ll") (.var "a") (.call (.function (.composite
           .struct "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr
           "__safecc_ll_neg") [(.load (.composite .struct "__safecc_ll") (.var "a"))])))
       (.skip)) <|
    .seq (.ite (.load (.int .uint) (.var "nb"))
       (.expr (.assign (.composite .struct "__safecc_ll") (.var "b") (.call (.function (.composite
           .struct "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr
           "__safecc_ll_neg") [(.load (.composite .struct "__safecc_ll") (.var "b"))])))
       (.skip)) <|
    .seq (.expr (.assign (.composite .struct "__safecc_ll") (.var "a") (.call (.function
        (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct
        "__safecc_ll")] false) (.funcAddr "__safecc_ll_divu") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]))) <|
    .return (some (.cond (.cmp .ne .uint (.load (.int .uint) (.var "na")) (.load (.int .uint) (.var
        "nb"))) (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct
        "__safecc_ll")] false) (.funcAddr "__safecc_ll_neg") [(.load (.composite .struct
        "__safecc_ll") (.var "a"))]) (.load (.composite .struct "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_rems`. -/
def rems : FunDef where
  name := "__safecc_ll_rems"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("na", (.int .uint))] <|
    .seq (.expr (.assign (.int .uint) (.var "na") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "a") .struct "__safecc_ll" "hi")) (.intConst .int 31)))) <|
    .seq (.ite (.load (.int .uint) (.var "na"))
       (.expr (.assign (.composite .struct "__safecc_ll") (.var "a") (.call (.function (.composite
           .struct "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr
           "__safecc_ll_neg") [(.load (.composite .struct "__safecc_ll") (.var "a"))])))
       (.skip)) <|
    .seq (.ite (.binop .shr .uint (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll"
        "hi")) (.intConst .int 31))
       (.expr (.assign (.composite .struct "__safecc_ll") (.var "b") (.call (.function (.composite
           .struct "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr
           "__safecc_ll_neg") [(.load (.composite .struct "__safecc_ll") (.var "b"))])))
       (.skip)) <|
    .seq (.expr (.assign (.composite .struct "__safecc_ll") (.var "a") (.call (.function
        (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct
        "__safecc_ll")] false) (.funcAddr "__safecc_ll_remu") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]))) <|
    .return (some (.cond (.load (.int .uint) (.var "na")) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_neg")
        [(.load (.composite .struct "__safecc_ll") (.var "a"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_count`. -/
def count : FunDef where
  name := "__safecc_ll_count"
  ret := (.int .uint)
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi"))
        (.intConst .uint 64) (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo"))))

/-- `__safecc_ll_okadd`. -/
def okadd : FunDef where
  name := "__safecc_ll_okadd"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.composite .struct "__safecc_ll") (.var "r") (.call (.function
        (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct
        "__safecc_ll")] false) (.funcAddr "__safecc_ll_add") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]))) <|
    .return (some (.lnot (.binop .shr .uint (.binop .band .uint (.unop .bnot .uint (.binop .bxor
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "hi")))) (.binop .bxor .uint (.load (.int
        .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int .uint) (.member (.var
        "r") .struct "__safecc_ll" "hi")))) (.intConst .int 31))))

/-- `__safecc_ll_oksub`. -/
def oksub : FunDef where
  name := "__safecc_ll_oksub"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.composite .struct "__safecc_ll") (.var "r") (.call (.function
        (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct
        "__safecc_ll")] false) (.funcAddr "__safecc_ll_sub") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]))) <|
    .return (some (.lnot (.binop .shr .uint (.binop .band .uint (.unop .bnot .uint (.binop .bxor
        .uint (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi")) (.load (.int
        .uint) (.member (.var "r") .struct "__safecc_ll" "hi")))) (.binop .bxor .uint (.load (.int
        .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int .uint) (.member (.var
        "b") .struct "__safecc_ll" "hi")))) (.intConst .int 31))))

/-- `__safecc_ll_okneg`. -/
def okneg : FunDef where
  name := "__safecc_ll_okneg"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.logOr (.cmp .ne .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "hi")) (.intConst .uint 2147483648)) (.cmp .ne .uint (.load (.int .uint)
        (.member (.var "a") .struct "__safecc_ll" "lo")) (.cast (.int .int) (.int .uint) (.intConst
        .int 0)))))

/-- `__safecc_ll_okdivu`. -/
def okdivu : FunDef where
  name := "__safecc_ll_okdivu"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cmp .ne .uint (.binop .bor .uint (.load (.int .uint) (.member (.var "b")
        .struct "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll"
        "hi"))) (.cast (.int .int) (.int .uint) (.intConst .int 0))))

/-- `__safecc_ll_okdivs`. -/
def okdivs : FunDef where
  name := "__safecc_ll_okdivs"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.logAnd (.cmp .ne .uint (.binop .bor .uint (.load (.int .uint) (.member (.var
        "b") .struct "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "b") .struct
        "__safecc_ll" "hi"))) (.cast (.int .int) (.int .uint) (.intConst .int 0))) (.lnot (.logAnd
        (.logAnd (.logAnd (.cmp .eq .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "hi")) (.intConst .uint 2147483648)) (.cmp .eq .uint (.load (.int .uint)
        (.member (.var "a") .struct "__safecc_ll" "lo")) (.cast (.int .int) (.int .uint) (.intConst
        .int 0)))) (.cmp .eq .uint (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll"
        "lo")) (.unop .bnot .uint (.intConst .uint 0)))) (.cmp .eq .uint (.load (.int .uint)
        (.member (.var "b") .struct "__safecc_ll" "hi")) (.unop .bnot .uint (.intConst .uint
        0)))))))

/-- `__safecc_ll_wmul`. -/
def wmul : FunDef where
  name := "__safecc_ll_wmul"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [("a0", (.int .uint)), ("a1", (.int .uint)), ("b0", (.int .uint)), ("b1", (.int
      .uint)), ("p00", (.int .uint)), ("p01", (.int .uint)), ("p10", (.int .uint)), ("p11", (.int
      .uint)), ("mid", (.int .uint)), ("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.expr (.assign (.int .uint) (.var "a0") (.binop .band .uint (.load (.int .uint) (.var
        "a")) (.intConst .uint 65535)))) <|
    .seq (.expr (.assign (.int .uint) (.var "a1") (.binop .shr .uint (.load (.int .uint) (.var
        "a")) (.intConst .int 16)))) <|
    .seq (.expr (.assign (.int .uint) (.var "b0") (.binop .band .uint (.load (.int .uint) (.var
        "b")) (.intConst .uint 65535)))) <|
    .seq (.expr (.assign (.int .uint) (.var "b1") (.binop .shr .uint (.load (.int .uint) (.var
        "b")) (.intConst .int 16)))) <|
    .seq (.expr (.assign (.int .uint) (.var "p00") (.binop .mul .uint (.load (.int .uint) (.var
        "a0")) (.load (.int .uint) (.var "b0"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "p01") (.binop .mul .uint (.load (.int .uint) (.var
        "a0")) (.load (.int .uint) (.var "b1"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "p10") (.binop .mul .uint (.load (.int .uint) (.var
        "a1")) (.load (.int .uint) (.var "b0"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "p11") (.binop .mul .uint (.load (.int .uint) (.var
        "a1")) (.load (.int .uint) (.var "b1"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "mid") (.binop .add .uint (.binop .add .uint (.binop
        .shr .uint (.load (.int .uint) (.var "p00")) (.intConst .int 16)) (.binop .band .uint
        (.load (.int .uint) (.var "p01")) (.intConst .uint 65535))) (.binop .band .uint (.load
        (.int .uint) (.var "p10")) (.intConst .uint 65535))))) <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .bor
        .uint (.binop .band .uint (.load (.int .uint) (.var "p00")) (.intConst .uint 65535))
        (.binop .shl .uint (.load (.int .uint) (.var "mid")) (.intConst .int 16))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .add
        .uint (.binop .add .uint (.binop .add .uint (.load (.int .uint) (.var "p11")) (.binop .shr
        .uint (.load (.int .uint) (.var "p01")) (.intConst .int 16))) (.binop .shr .uint (.load
        (.int .uint) (.var "p10")) (.intConst .int 16))) (.binop .shr .uint (.load (.int .uint)
        (.var "mid")) (.intConst .int 16))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_okmag`. -/
def okmag : FunDef where
  name := "__safecc_ll_okmag"
  ret := (.int .int)
  params := [("x", (.composite .struct "__safecc_ll")), ("y", (.composite .struct "__safecc_ll")),
      ("d", (.int .uint))]
  body := .block [("c", (.composite .struct "__safecc_ll")), ("p", (.composite .struct
      "__safecc_ll")), ("h", (.int .uint))] <|
    .seq (.uninit "c" (.composite .struct "__safecc_ll")) <|
    .seq (.uninit "p" (.composite .struct "__safecc_ll")) <|
    .seq (.uninit "h" (.int .uint)) <|
    .seq (.ite (.logAnd (.cmp .ne .uint (.load (.int .uint) (.member (.var "x") .struct
        "__safecc_ll" "hi")) (.cast (.int .int) (.int .uint) (.intConst .int 0))) (.cmp .ne .uint
        (.load (.int .uint) (.member (.var "y") .struct "__safecc_ll" "hi")) (.cast (.int .int)
        (.int .uint) (.intConst .int 0))))
       (.return (some (.intConst .int 0)))
       (.skip)) <|
    .seq (.expr (.assign (.composite .struct "__safecc_ll") (.var "c") (.call (.function
        (.composite .struct "__safecc_ll") [(.int .uint), (.int .uint)] false) (.funcAddr
        "__safecc_ll_wmul") [(.cond (.load (.int .uint) (.member (.var "x") .struct "__safecc_ll"
        "hi")) (.load (.int .uint) (.member (.var "x") .struct "__safecc_ll" "hi")) (.load (.int
        .uint) (.member (.var "y") .struct "__safecc_ll" "hi"))), (.cond (.load (.int .uint)
        (.member (.var "x") .struct "__safecc_ll" "hi")) (.load (.int .uint) (.member (.var "y")
        .struct "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "x") .struct "__safecc_ll"
        "lo")))]))) <|
    .seq (.expr (.assign (.composite .struct "__safecc_ll") (.var "p") (.call (.function
        (.composite .struct "__safecc_ll") [(.int .uint), (.int .uint)] false) (.funcAddr
        "__safecc_ll_wmul") [(.load (.int .uint) (.member (.var "x") .struct "__safecc_ll" "lo")),
        (.load (.int .uint) (.member (.var "y") .struct "__safecc_ll" "lo"))]))) <|
    .seq (.expr (.assign (.int .uint) (.var "h") (.binop .add .uint (.load (.int .uint) (.member
        (.var "p") .struct "__safecc_ll" "hi")) (.load (.int .uint) (.member (.var "c") .struct
        "__safecc_ll" "lo"))))) <|
    .return (some (.logAnd (.logAnd (.cmp .eq .uint (.load (.int .uint) (.member (.var "c") .struct
        "__safecc_ll" "hi")) (.cast (.int .int) (.int .uint) (.intConst .int 0))) (.cmp .ge .uint
        (.load (.int .uint) (.var "h")) (.load (.int .uint) (.member (.var "p") .struct
        "__safecc_ll" "hi")))) (.logOr (.cmp .lt .uint (.load (.int .uint) (.var "h")) (.intConst
        .uint 2147483648)) (.logAnd (.logAnd (.cmp .ne .uint (.load (.int .uint) (.var "d")) (.cast
        (.int .int) (.int .uint) (.intConst .int 0))) (.cmp .eq .uint (.load (.int .uint) (.var
        "h")) (.intConst .uint 2147483648))) (.cmp .eq .uint (.load (.int .uint) (.member (.var
        "p") .struct "__safecc_ll" "lo")) (.cast (.int .int) (.int .uint) (.intConst .int 0)))))))

/-- `__safecc_ll_okmul`. -/
def okmul : FunDef where
  name := "__safecc_ll_okmul"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [("na", (.int .uint)), ("nb", (.int .uint))] <|
    .seq (.expr (.assign (.int .uint) (.var "na") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "a") .struct "__safecc_ll" "hi")) (.intConst .int 31)))) <|
    .seq (.expr (.assign (.int .uint) (.var "nb") (.binop .shr .uint (.load (.int .uint) (.member
        (.var "b") .struct "__safecc_ll" "hi")) (.intConst .int 31)))) <|
    .seq (.ite (.load (.int .uint) (.var "na"))
       (.expr (.assign (.composite .struct "__safecc_ll") (.var "a") (.call (.function (.composite
           .struct "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr
           "__safecc_ll_neg") [(.load (.composite .struct "__safecc_ll") (.var "a"))])))
       (.skip)) <|
    .seq (.ite (.load (.int .uint) (.var "nb"))
       (.expr (.assign (.composite .struct "__safecc_ll") (.var "b") (.call (.function (.composite
           .struct "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr
           "__safecc_ll_neg") [(.load (.composite .struct "__safecc_ll") (.var "b"))])))
       (.skip)) <|
    .return (some (.call (.function (.int .int) [(.composite .struct "__safecc_ll"), (.composite
        .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okmag") [(.load
        (.composite .struct "__safecc_ll") (.var "a")), (.load (.composite .struct "__safecc_ll")
        (.var "b")), (.binop .bxor .uint (.load (.int .uint) (.var "na")) (.load (.int .uint) (.var
        "nb")))]))

/-- `__safecc_ll_okshift`. -/
def okshift : FunDef where
  name := "__safecc_ll_okshift"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .lt .uint (.load (.int .uint) (.var "b")) (.cast (.int .int) (.int .uint)
        (.intConst .int 64))))

/-- `__safecc_ll_okshl`. -/
def okshl : FunDef where
  name := "__safecc_ll_okshl"
  ret := (.int .int)
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.int .uint))]
  body := .block [] <|
    .seq (.ite (.logOr (.cmp .ge .uint (.load (.int .uint) (.var "b")) (.cast (.int .int) (.int
        .uint) (.intConst .int 64))) (.binop .shr .uint (.load (.int .uint) (.member (.var "a")
        .struct "__safecc_ll" "hi")) (.intConst .int 31)))
       (.return (some (.intConst .int 0)))
       (.skip)) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "b")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.intConst .int 1)))
       (.skip)) <|
    .return (some (.lnot (.call (.function (.int .int) [(.composite .struct "__safecc_ll")] false)
        (.funcAddr "__safecc_ll_nz") [(.call (.function (.composite .struct "__safecc_ll")
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_shr")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.binop .sub .uint (.cast (.int
        .int) (.int .uint) (.intConst .int 63)) (.load (.int .uint) (.var "b")))])])))

/-- `__safecc_ll_cnegs`. -/
def cnegs : FunDef where
  name := "__safecc_ll_cnegs"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_okneg") [(.load
        (.composite .struct "__safecc_ll") (.var "a"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll")] false) (.funcAddr "__safecc_ll_neg")
        [(.load (.composite .struct "__safecc_ll") (.var "a"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cadds`. -/
def cadds : FunDef where
  name := "__safecc_ll_cadds"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_okadd") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_add") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_csubs`. -/
def csubs : FunDef where
  name := "__safecc_ll_csubs"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_oksub") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_sub") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cmuls`. -/
def cmuls : FunDef where
  name := "__safecc_ll_cmuls"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_okmul") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_mul") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cdivu`. -/
def cdivu : FunDef where
  name := "__safecc_ll_cdivu"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_okdivu") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_divu") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cremu`. -/
def cremu : FunDef where
  name := "__safecc_ll_cremu"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_okdivu") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_remu") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cdivs`. -/
def cdivs : FunDef where
  name := "__safecc_ll_cdivs"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_okdivs") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_divs") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_crems`. -/
def crems : FunDef where
  name := "__safecc_ll_crems"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_okdivs") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_rems") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cshlu`. -/
def cshlu : FunDef where
  name := "__safecc_ll_cshlu"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshift")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_shl") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cshru`. -/
def cshru : FunDef where
  name := "__safecc_ll_cshru"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshift")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_shr") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_csars`. -/
def csars : FunDef where
  name := "__safecc_ll_csars"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshift")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_sar") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_cshls`. -/
def cshls : FunDef where
  name := "__safecc_ll_cshls"
  ret := (.composite .struct "__safecc_ll")
  params := [("a", (.composite .struct "__safecc_ll")), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshl")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_shl") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_rsub`. -/
def rsub : FunDef where
  name := "__safecc_ll_rsub"
  ret := (.composite .struct "__safecc_ll")
  params := [("b", (.composite .struct "__safecc_ll")), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop .sub
        .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load (.int
        .uint) (.member (.var "b") .struct "__safecc_ll" "lo"))))) <|
    .seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .sub
        .uint (.binop .sub .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
        "hi")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll" "hi"))) (.cast (.int
        .int) (.int .uint) (.cmp .lt .uint (.load (.int .uint) (.member (.var "a") .struct
        "__safecc_ll" "lo")) (.load (.int .uint) (.member (.var "b") .struct "__safecc_ll"
        "lo"))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_crsubs`. -/
def crsubs : FunDef where
  name := "__safecc_ll_crsubs"
  ret := (.composite .struct "__safecc_ll")
  params := [("b", (.composite .struct "__safecc_ll")), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")] false) (.funcAddr
        "__safecc_ll_oksub") [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load
        (.composite .struct "__safecc_ll") (.var "b"))])) (.call (.function (.composite .struct
        "__safecc_ll") [(.composite .struct "__safecc_ll"), (.composite .struct "__safecc_ll")]
        false) (.funcAddr "__safecc_ll_sub") [(.load (.composite .struct "__safecc_ll") (.var
        "a")), (.load (.composite .struct "__safecc_ll") (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_rshl`. -/
def rshl : FunDef where
  name := "__safecc_ll_rshl"
  ret := (.composite .struct "__safecc_ll")
  params := [("n", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.load (.composite .struct "__safecc_ll") (.var "a"))))
       (.skip)) <|
    .seq (.ite (.cmp .ge .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 32)))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.cast
           (.int .int) (.int .uint) (.intConst .int 0)))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .shl
            .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.binop .sub
            .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint) (.intConst .int
            32))))))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .shl .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "lo")) (.load
           (.int .uint) (.var "n"))))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .bor
            .uint (.binop .shl .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll"
            "hi")) (.load (.int .uint) (.var "n"))) (.binop .shr .uint (.load (.int .uint) (.member
            (.var "a") .struct "__safecc_ll" "lo")) (.binop .sub .uint (.cast (.int .int) (.int
            .uint) (.intConst .int 32)) (.load (.int .uint) (.var "n")))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_rshr`. -/
def rshr : FunDef where
  name := "__safecc_ll_rshr"
  ret := (.composite .struct "__safecc_ll")
  params := [("n", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll"))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.load (.composite .struct "__safecc_ll") (.var "a"))))
       (.skip)) <|
    .seq (.ite (.cmp .ge .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 32)))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .shr .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.binop
           .sub .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint) (.intConst
           .int 32)))))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.cast (.int
            .int) (.int .uint) (.intConst .int 0))))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.binop
           .bor .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
           "__safecc_ll" "lo")) (.load (.int .uint) (.var "n"))) (.binop .shl .uint (.load (.int
           .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.binop .sub .uint (.cast (.int
           .int) (.int .uint) (.intConst .int 32)) (.load (.int .uint) (.var "n"))))))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .shr
            .uint (.load (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.load (.int
            .uint) (.var "n")))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_rsar`. -/
def rsar : FunDef where
  name := "__safecc_ll_rsar"
  ret := (.composite .struct "__safecc_ll")
  params := [("n", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [("r", (.composite .struct "__safecc_ll")), ("s", (.int .uint))] <|
    .seq (.uninit "r" (.composite .struct "__safecc_ll")) <|
    .seq (.expr (.assign (.int .uint) (.var "s") (.cond (.binop .shr .uint (.load (.int .uint)
        (.member (.var "a") .struct "__safecc_ll" "hi")) (.intConst .int 31)) (.unop .bnot .uint
        (.intConst .uint 0)) (.intConst .uint 0)))) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 0)))
       (.return (some (.load (.composite .struct "__safecc_ll") (.var "a"))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
        (.intConst .int 32)))
       (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo") (.load
           (.int .uint) (.member (.var "a") .struct "__safecc_ll" "hi")))) <|
        .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.load (.int
            .uint) (.var "s"))))
       (.ite (.cmp .gt .uint (.load (.int .uint) (.var "n")) (.cast (.int .int) (.int .uint)
           (.intConst .int 32)))
          (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo")
              (.binop .bor .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
              "__safecc_ll" "hi")) (.binop .sub .uint (.load (.int .uint) (.var "n")) (.cast (.int
              .int) (.int .uint) (.intConst .int 32)))) (.binop .shl .uint (.load (.int .uint)
              (.var "s")) (.binop .sub .uint (.cast (.int .int) (.int .uint) (.intConst .int 64))
              (.load (.int .uint) (.var "n"))))))) <|
           .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.load (.int
               .uint) (.var "s"))))
          (.seq (.expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "lo")
              (.binop .bor .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
              "__safecc_ll" "lo")) (.load (.int .uint) (.var "n"))) (.binop .shl .uint (.load (.int
              .uint) (.member (.var "a") .struct "__safecc_ll" "hi")) (.binop .sub .uint (.cast
              (.int .int) (.int .uint) (.intConst .int 32)) (.load (.int .uint) (.var "n"))))))) <|
           .expr (.assign (.int .uint) (.member (.var "r") .struct "__safecc_ll" "hi") (.binop .bor
               .uint (.binop .shr .uint (.load (.int .uint) (.member (.var "a") .struct
               "__safecc_ll" "hi")) (.load (.int .uint) (.var "n"))) (.binop .shl .uint (.load
               (.int .uint) (.var "s")) (.binop .sub .uint (.cast (.int .int) (.int .uint)
               (.intConst .int 32)) (.load (.int .uint) (.var "n"))))))))) <|
    .return (some (.load (.composite .struct "__safecc_ll") (.var "r")))

/-- `__safecc_ll_crshlu`. -/
def crshlu : FunDef where
  name := "__safecc_ll_crshlu"
  ret := (.composite .struct "__safecc_ll")
  params := [("b", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshift")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_shl") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_crshru`. -/
def crshru : FunDef where
  name := "__safecc_ll_crshru"
  ret := (.composite .struct "__safecc_ll")
  params := [("b", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshift")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_shr") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_crsars`. -/
def crsars : FunDef where
  name := "__safecc_ll_crsars"
  ret := (.composite .struct "__safecc_ll")
  params := [("b", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshift")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_sar") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- `__safecc_ll_crshls`. -/
def crshls : FunDef where
  name := "__safecc_ll_crshls"
  ret := (.composite .struct "__safecc_ll")
  params := [("b", (.int .uint)), ("a", (.composite .struct "__safecc_ll"))]
  body := .block [] <|
    .return (some (.cond (.binop .div .int (.intConst .int 1) (.call (.function (.int .int)
        [(.composite .struct "__safecc_ll"), (.int .uint)] false) (.funcAddr "__safecc_ll_okshl")
        [(.load (.composite .struct "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]))
        (.call (.function (.composite .struct "__safecc_ll") [(.composite .struct "__safecc_ll"),
        (.int .uint)] false) (.funcAddr "__safecc_ll_shl") [(.load (.composite .struct
        "__safecc_ll") (.var "a")), (.load (.int .uint) (.var "b"))]) (.load (.composite .struct
        "__safecc_ll") (.var "a"))))

/-- The functions, each after those it calls. -/
def funs : List FunDef := [mk, lo, nz, sext, zext, add, sub, mul, band, bor, bxor, neg, bnot, shl,
    shr, sar, eq, ne, ltu, leu, gtu, geu, lts, les, gts, ges, divu, remu, divs, rems, count, okadd,
    oksub, okneg, okdivu, okdivs, wmul, okmag, okmul, okshift, okshl, cnegs, cadds, csubs, cmuls,
    cdivu, cremu, cdivs, crems, cshlu, cshru, csars, cshls, rsub, crsubs, rshl, rshr, rsar, crshlu,
    crshru, crsars, crshls]

end safecc.Front.Wide.Core
