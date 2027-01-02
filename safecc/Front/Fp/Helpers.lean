-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax

/-!
# The functions for floating-point arithmetic

The functions of `safecc.Front.Elab.Fp.helpers` as terms of the core
language: what `elabProgram` adds to a program (`safecc.Front.Fp.Link`).
Written by `scripts/fp-helpers.lean` from their C text, which says what
they are; `safecc_tests/FpHelpers.lean` checks that these are the terms
the elaborator gives for it. Do not edit.
-/

namespace safecc.Front.Fp.Core

open safecc.C

/-- `__safecc_fp_unpack`. -/
def unpack : FunDef where
  name := "__safecc_fp_unpack"
  ret := (.int .int)
  params := [("b", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int)), ("neg", (.pointer {}
      (.int .uint))), ("m", (.pointer {} (.int .ullong))), ("e", (.pointer {} (.int .int)))]
  body := .block [("emask", (.int .int)), ("bias", (.int .int)), ("ex", (.int .int)), ("fr", (.int
      .ullong))] <|
    .seq (.expr (.assign (.int .int) (.var "emask") (.binop .sub .int (.binop .shl .int (.intConst
        .int 1) (.load (.int .int) (.var "eb"))) (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .int) (.var "bias") (.binop .shr .int (.load (.int .int) (.var
        "emask")) (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .int) (.var "ex") (.binop .band .int (.cast (.int .ullong) (.int
        .int) (.binop .shr .ullong (.load (.int .ullong) (.var "b")) (.load (.int .int) (.var
        "mb")))) (.load (.int .int) (.var "emask"))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "fr") (.binop .band .ullong (.load (.int .ullong)
        (.var "b")) (.binop .sub .ullong (.binop .shl .ullong (.intConst .ullong 1) (.load (.int
        .int) (.var "mb"))) (.cast (.int .int) (.int .ullong) (.intConst .int 1)))))) <|
    .seq (.expr (.assign (.int .uint) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
        .ne (.load (.pointer {} (.int .uint)) (.var "neg")) (.nullPtr (.pointer {} (.int .uint)))))
        (.load (.pointer {} (.int .uint)) (.var "neg")))) (.binop .band .uint (.cast (.int .ullong)
        (.int .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "b")) (.binop .add .int
        (.load (.int .int) (.var "mb")) (.load (.int .int) (.var "eb"))))) (.intConst .uint 1)))) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ex")) (.intConst .int 0)) (.cmp .eq
        .int (.load (.int .int) (.var "ex")) (.load (.int .int) (.var "emask"))))
       (.seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
           (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "m")) (.nullPtr (.pointer {}
           (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "m")))) (.load (.int
           .ullong) (.var "fr")))) <|
        .expr (.assign (.int .int) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
            .ne (.load (.pointer {} (.int .int)) (.var "e")) (.nullPtr (.pointer {} (.int .int)))))
            (.load (.pointer {} (.int .int)) (.var "e")))) (.binop .sub .int (.binop .sub .int
            (.intConst .int 1) (.load (.int .int) (.var "bias"))) (.load (.int .int) (.var "mb")))))
       (.seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
           (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "m")) (.nullPtr (.pointer {}
           (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "m")))) (.binop .bor
           .ullong (.load (.int .ullong) (.var "fr")) (.binop .shl .ullong (.intConst .ullong 1)
           (.load (.int .int) (.var "mb")))))) <|
        .expr (.assign (.int .int) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
            .ne (.load (.pointer {} (.int .int)) (.var "e")) (.nullPtr (.pointer {} (.int .int)))))
            (.load (.pointer {} (.int .int)) (.var "e")))) (.binop .sub .int (.binop .sub .int
            (.load (.int .int) (.var "ex")) (.load (.int .int) (.var "bias"))) (.load (.int .int)
            (.var "mb")))))) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "ex")) (.load (.int .int) (.var "emask")))
       (.return (some (.cond (.load (.int .ullong) (.var "fr")) (.intConst .int 2) (.intConst .int
           1))))
       (.skip)) <|
    .return (some (.intConst .int 0))

/-- `__safecc_fp_len`. -/
def len : FunDef where
  name := "__safecc_fp_len"
  ret := (.int .int)
  params := [("m", (.int .ullong))]
  body := .block [("n", (.int .int))] <|
    .seq (.expr (.assign (.int .int) (.var "n") (.intConst .int 0))) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 32))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int 32))) <|
        .expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 32)))
       (.skip)) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 16))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int 16))) <|
        .expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 16)))
       (.skip)) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 8))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int 8))) <|
        .expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 8)))
       (.skip)) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 4))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int 4))) <|
        .expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 4)))
       (.skip)) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 2))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int 2))) <|
        .expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 2)))
       (.skip)) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 1))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int 1))) <|
        .expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 1)))
       (.skip)) <|
    .return (some (.binop .add .int (.load (.int .int) (.var "n")) (.cast (.int .ullong) (.int
        .int) (.load (.int .ullong) (.var "m")))))

/-- `__safecc_fp_round`. -/
def round : FunDef where
  name := "__safecc_fp_round"
  ret := (.int .ullong)
  params := [("neg", (.int .uint)), ("m", (.int .ullong)), ("e", (.int .int)), ("mb", (.int .int)),
      ("eb", (.int .int))]
  body := .block [("emask", (.int .int)), ("bias", (.int .int)), ("emin", (.int .int)), ("lead",
      (.int .int)), ("top", (.int .int)), ("q", (.int .int)), ("d", (.int .int)), ("mant", (.int
      .ullong)), ("r", (.int .ullong)), ("h", (.int .ullong)), ("sign", (.int .ullong)), ("inf",
      (.int .ullong))] <|
    .seq (.expr (.assign (.int .int) (.var "emask") (.binop .sub .int (.binop .shl .int (.intConst
        .int 1) (.load (.int .int) (.var "eb"))) (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .int) (.var "bias") (.binop .shr .int (.load (.int .int) (.var
        "emask")) (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .int) (.var "emin") (.binop .sub .int (.intConst .int 1) (.load
        (.int .int) (.var "bias"))))) <|
    .seq (.uninit "lead" (.int .int)) <|
    .seq (.uninit "top" (.int .int)) <|
    .seq (.uninit "q" (.int .int)) <|
    .seq (.uninit "d" (.int .int)) <|
    .seq (.uninit "mant" (.int .ullong)) <|
    .seq (.uninit "r" (.int .ullong)) <|
    .seq (.uninit "h" (.int .ullong)) <|
    .seq (.expr (.assign (.int .ullong) (.var "sign") (.binop .shl .ullong (.cast (.int .uint)
        (.int .ullong) (.load (.int .uint) (.var "neg"))) (.binop .add .int (.load (.int .int)
        (.var "mb")) (.load (.int .int) (.var "eb")))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.load (.int .int) (.var "emask"))) (.load (.int .int) (.var "mb"))))) <|
    .seq (.ite (.cmp .eq .ullong (.load (.int .ullong) (.var "m")) (.cast (.int .int) (.int
        .ullong) (.intConst .int 0)))
       (.return (some (.load (.int .ullong) (.var "sign"))))
       (.skip)) <|
    .seq (.expr (.assign (.int .int) (.var "lead") (.binop .sub .int (.binop .add .int (.load (.int
        .int) (.var "e")) (.call (.function (.int .int) [(.int .ullong)] false) (.funcAddr
        "__safecc_fp_len") [(.load (.int .ullong) (.var "m"))])) (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .int) (.var "top") (.cond (.cmp .gt .int (.load (.int .int) (.var
        "lead")) (.load (.int .int) (.var "emin"))) (.load (.int .int) (.var "lead")) (.load (.int
        .int) (.var "emin"))))) <|
    .seq (.expr (.assign (.int .int) (.var "q") (.binop .sub .int (.load (.int .int) (.var "top"))
        (.load (.int .int) (.var "mb"))))) <|
    .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var "q")))
       (.expr (.assign (.int .ullong) (.var "mant") (.binop .shl .ullong (.load (.int .ullong)
           (.var "m")) (.binop .sub .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var
           "q"))))))
       (.seq (.expr (.assign (.int .int) (.var "d") (.binop .sub .int (.load (.int .int) (.var
           "q")) (.load (.int .int) (.var "e"))))) <|
        .ite (.cmp .gt .int (.load (.int .int) (.var "d")) (.intConst .int 64))
          (.expr (.assign (.int .ullong) (.var "mant") (.cast (.int .int) (.int .ullong) (.intConst
              .int 0))))
          (.ite (.cmp .eq .int (.load (.int .int) (.var "d")) (.intConst .int 64))
             (.expr (.assign (.int .ullong) (.var "mant") (.cast (.int .int) (.int .ullong) (.cmp
                 .gt .ullong (.load (.int .ullong) (.var "m")) (.binop .shl .ullong (.intConst
                 .ullong 1) (.intConst .int 63))))))
             (.seq (.expr (.assign (.int .ullong) (.var "mant") (.binop .shr .ullong (.load (.int
                 .ullong) (.var "m")) (.load (.int .int) (.var "d"))))) <|
              .seq (.expr (.assign (.int .ullong) (.var "r") (.binop .band .ullong (.load (.int
                  .ullong) (.var "m")) (.binop .sub .ullong (.binop .shl .ullong (.intConst .ullong
                  1) (.load (.int .int) (.var "d"))) (.cast (.int .int) (.int .ullong) (.intConst
                  .int 1)))))) <|
              .seq (.expr (.assign (.int .ullong) (.var "h") (.binop .shl .ullong (.intConst
                  .ullong 1) (.binop .sub .int (.load (.int .int) (.var "d")) (.intConst .int
                  1))))) <|
              .ite (.logOr (.cmp .gt .ullong (.load (.int .ullong) (.var "r")) (.load (.int
                  .ullong) (.var "h"))) (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var
                  "r")) (.load (.int .ullong) (.var "h"))) (.binop .band .ullong (.load (.int
                  .ullong) (.var "mant")) (.cast (.int .int) (.int .ullong) (.intConst .int 1)))))
                (.expr (.assignOp .ullong .add .ullong true (.var "mant") (.cast (.int .int) (.int
                    .ullong) (.intConst .int 1))))
                (.skip))))) <|
    .seq (.ite (.cmp .ge .int (.binop .sub .int (.binop .add .int (.load (.int .int) (.var "top"))
        (.load (.int .int) (.var "bias"))) (.intConst .int 1)) (.load (.int .int) (.var "emask")))
       (.return (some (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load (.int
           .ullong) (.var "inf")))))
       (.skip)) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "mant") (.binop .shl .ullong (.cast
        (.int .int) (.int .ullong) (.binop .sub .int (.binop .add .int (.load (.int .int) (.var
        "top")) (.load (.int .int) (.var "bias"))) (.intConst .int 1))) (.load (.int .int) (.var
        "mb"))))) <|
    .return (some (.cond (.cmp .ge .ullong (.load (.int .ullong) (.var "mant")) (.load (.int
        .ullong) (.var "inf"))) (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load
        (.int .ullong) (.var "inf"))) (.binop .bor .ullong (.load (.int .ullong) (.var "sign"))
        (.load (.int .ullong) (.var "mant")))))

/-- `__safecc_fp_add`. -/
def add : FunDef where
  name := "__safecc_fp_add"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("w", (.int .uint)), ("m", (.int
      .ullong)), ("n", (.int .ullong)), ("x", (.int .ullong)), ("e", (.int .int)), ("k", (.int
      .int)), ("d", (.int .int)), ("inf", (.int .ullong)), ("nan", (.int .ullong)), ("ca", (.int
      .int)), ("cb", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "w" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "n" (.int .ullong)) <|
    .seq (.uninit "x" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "k" (.int .int)) <|
    .seq (.uninit "d" (.int .int)) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.binop .sub .int (.binop .shl .int (.intConst .int 1) (.load (.int .int) (.var
        "eb"))) (.intConst .int 1))) (.load (.int .int) (.var "mb"))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "nan") (.binop .bor .ullong (.load (.int .ullong)
        (.var "inf")) (.binop .shl .ullong (.intConst .ullong 1) (.binop .sub .int (.load (.int
        .int) (.var "mb")) (.intConst .int 1)))))) <|
    .seq (.expr (.assign (.int .int) (.var "ca") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "a")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "s")), (.addrOf (.var "m")), (.addrOf (.var "e"))]))) <|
    .seq (.expr (.assign (.int .int) (.var "cb") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "b")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "t")), (.addrOf (.var "n")), (.addrOf (.var "k"))]))) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 2)) (.cmp .eq
        .int (.load (.int .int) (.var "cb")) (.intConst .int 2)))
       (.return (some (.load (.int .ullong) (.var "nan"))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 1))
       (.return (some (.cond (.logAnd (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst
           .int 1)) (.cmp .ne .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var
           "t")))) (.load (.int .ullong) (.var "nan")) (.load (.int .ullong) (.var "a")))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 1))
       (.return (some (.load (.int .ullong) (.var "b"))))
       (.skip)) <|
    .seq (.ite (.cmp .lt .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var "k")))
       (.seq (.expr (.assign (.int .ullong) (.var "x") (.load (.int .ullong) (.var "m")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "m") (.load (.int .ullong) (.var "n")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "n") (.load (.int .ullong) (.var "x")))) <|
        .seq (.expr (.assign (.int .int) (.var "d") (.load (.int .int) (.var "e")))) <|
        .seq (.expr (.assign (.int .int) (.var "e") (.load (.int .int) (.var "k")))) <|
        .seq (.expr (.assign (.int .int) (.var "k") (.load (.int .int) (.var "d")))) <|
        .seq (.expr (.assign (.int .uint) (.var "w") (.load (.int .uint) (.var "s")))) <|
        .seq (.expr (.assign (.int .uint) (.var "s") (.load (.int .uint) (.var "t")))) <|
        .expr (.assign (.int .uint) (.var "t") (.load (.int .uint) (.var "w"))))
       (.skip)) <|
    .seq (.expr (.assignOp .ullong .shl .ullong false (.var "m") (.intConst .int 3))) <|
    .seq (.expr (.assignOp .ullong .shl .ullong false (.var "n") (.intConst .int 3))) <|
    .seq (.expr (.assignOp .int .sub .int false (.var "e") (.intConst .int 3))) <|
    .seq (.expr (.assign (.int .int) (.var "d") (.binop .sub .int (.binop .add .int (.load (.int
        .int) (.var "e")) (.intConst .int 3)) (.load (.int .int) (.var "k"))))) <|
    .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "d")) (.intConst .int 64))
       (.expr (.assign (.int .ullong) (.var "n") (.cast (.int .int) (.int .ullong) (.cmp .ne
           .ullong (.load (.int .ullong) (.var "n")) (.cast (.int .int) (.int .ullong) (.intConst
           .int 0))))))
       (.ite (.cmp .gt .int (.load (.int .int) (.var "d")) (.intConst .int 0))
          (.expr (.assign (.int .ullong) (.var "n") (.binop .bor .ullong (.binop .shr .ullong
              (.load (.int .ullong) (.var "n")) (.load (.int .int) (.var "d"))) (.cast (.int .int)
              (.int .ullong) (.cmp .ne .ullong (.binop .band .ullong (.load (.int .ullong) (.var
              "n")) (.binop .sub .ullong (.binop .shl .ullong (.intConst .ullong 1) (.load (.int
              .int) (.var "d"))) (.cast (.int .int) (.int .ullong) (.intConst .int 1)))) (.cast
              (.int .int) (.int .ullong) (.intConst .int 0)))))))
          (.skip))) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t")))
       (.return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
           (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.load (.int .uint)
           (.var "s")), (.binop .add .ullong (.load (.int .ullong) (.var "m")) (.load (.int
           .ullong) (.var "n"))), (.load (.int .int) (.var "e")), (.load (.int .int) (.var "mb")),
           (.load (.int .int) (.var "eb"))])))
       (.skip)) <|
    .seq (.ite (.cmp .gt .ullong (.load (.int .ullong) (.var "m")) (.load (.int .ullong) (.var
        "n")))
       (.return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
           (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.load (.int .uint)
           (.var "s")), (.binop .sub .ullong (.load (.int .ullong) (.var "m")) (.load (.int
           .ullong) (.var "n"))), (.load (.int .int) (.var "e")), (.load (.int .int) (.var "mb")),
           (.load (.int .int) (.var "eb"))])))
       (.skip)) <|
    .seq (.ite (.cmp .lt .ullong (.load (.int .ullong) (.var "m")) (.load (.int .ullong) (.var
        "n")))
       (.return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
           (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.load (.int .uint)
           (.var "t")), (.binop .sub .ullong (.load (.int .ullong) (.var "n")) (.load (.int
           .ullong) (.var "m"))), (.load (.int .int) (.var "e")), (.load (.int .int) (.var "mb")),
           (.load (.int .int) (.var "eb"))])))
       (.skip)) <|
    .return (some (.cast (.int .int) (.int .ullong) (.intConst .int 0)))

/-- `__safecc_fp_mul`. -/
def mul : FunDef where
  name := "__safecc_fp_mul"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("m", (.int .ullong)), ("n", (.int
      .ullong)), ("hi", (.int .ullong)), ("lo", (.int .ullong)), ("p0", (.int .ullong)), ("p1",
      (.int .ullong)), ("p2", (.int .ullong)), ("p3", (.int .ullong)), ("mid", (.int .ullong)),
      ("e", (.int .int)), ("k", (.int .int)), ("l", (.int .int)), ("inf", (.int .ullong)), ("nan",
      (.int .ullong)), ("sign", (.int .ullong)), ("ca", (.int .int)), ("cb", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "n" (.int .ullong)) <|
    .seq (.uninit "hi" (.int .ullong)) <|
    .seq (.uninit "lo" (.int .ullong)) <|
    .seq (.uninit "p0" (.int .ullong)) <|
    .seq (.uninit "p1" (.int .ullong)) <|
    .seq (.uninit "p2" (.int .ullong)) <|
    .seq (.uninit "p3" (.int .ullong)) <|
    .seq (.uninit "mid" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "k" (.int .int)) <|
    .seq (.uninit "l" (.int .int)) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.binop .sub .int (.binop .shl .int (.intConst .int 1) (.load (.int .int) (.var
        "eb"))) (.intConst .int 1))) (.load (.int .int) (.var "mb"))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "nan") (.binop .bor .ullong (.load (.int .ullong)
        (.var "inf")) (.binop .shl .ullong (.intConst .ullong 1) (.binop .sub .int (.load (.int
        .int) (.var "mb")) (.intConst .int 1)))))) <|
    .seq (.uninit "sign" (.int .ullong)) <|
    .seq (.expr (.assign (.int .int) (.var "ca") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "a")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "s")), (.addrOf (.var "m")), (.addrOf (.var "e"))]))) <|
    .seq (.expr (.assign (.int .int) (.var "cb") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "b")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "t")), (.addrOf (.var "n")), (.addrOf (.var "k"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "sign") (.binop .shl .ullong (.cast (.int .uint)
        (.int .ullong) (.binop .bxor .uint (.load (.int .uint) (.var "s")) (.load (.int .uint)
        (.var "t")))) (.binop .add .int (.load (.int .int) (.var "mb")) (.load (.int .int) (.var
        "eb")))))) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 2)) (.cmp .eq
        .int (.load (.int .int) (.var "cb")) (.intConst .int 2)))
       (.return (some (.load (.int .ullong) (.var "nan"))))
       (.skip)) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 1)) (.cmp .eq
        .int (.load (.int .int) (.var "cb")) (.intConst .int 1)))
       (.return (some (.cond (.logOr (.logAnd (.cmp .eq .int (.load (.int .int) (.var "ca"))
           (.intConst .int 0)) (.cmp .eq .ullong (.load (.int .ullong) (.var "m")) (.cast (.int
           .int) (.int .ullong) (.intConst .int 0)))) (.logAnd (.cmp .eq .int (.load (.int .int)
           (.var "cb")) (.intConst .int 0)) (.cmp .eq .ullong (.load (.int .ullong) (.var "n"))
           (.cast (.int .int) (.int .ullong) (.intConst .int 0))))) (.load (.int .ullong) (.var
           "nan")) (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load (.int .ullong)
           (.var "inf"))))))
       (.skip)) <|
    .seq (.expr (.assign (.int .ullong) (.var "p0") (.binop .mul .ullong (.binop .band .ullong
        (.load (.int .ullong) (.var "m")) (.intConst .ullong 4294967295)) (.binop .band .ullong
        (.load (.int .ullong) (.var "n")) (.intConst .ullong 4294967295))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p1") (.binop .mul .ullong (.binop .band .ullong
        (.load (.int .ullong) (.var "m")) (.intConst .ullong 4294967295)) (.binop .shr .ullong
        (.load (.int .ullong) (.var "n")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p2") (.binop .mul .ullong (.binop .shr .ullong
        (.load (.int .ullong) (.var "m")) (.intConst .int 32)) (.binop .band .ullong (.load (.int
        .ullong) (.var "n")) (.intConst .ullong 4294967295))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p3") (.binop .mul .ullong (.binop .shr .ullong
        (.load (.int .ullong) (.var "m")) (.intConst .int 32)) (.binop .shr .ullong (.load (.int
        .ullong) (.var "n")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "mid") (.binop .add .ullong (.binop .add .ullong
        (.binop .shr .ullong (.load (.int .ullong) (.var "p0")) (.intConst .int 32)) (.binop .band
        .ullong (.load (.int .ullong) (.var "p1")) (.intConst .ullong 4294967295))) (.binop .band
        .ullong (.load (.int .ullong) (.var "p2")) (.intConst .ullong 4294967295))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "lo") (.binop .bor .ullong (.binop .band .ullong
        (.load (.int .ullong) (.var "p0")) (.intConst .ullong 4294967295)) (.binop .shl .ullong
        (.load (.int .ullong) (.var "mid")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "hi") (.binop .add .ullong (.binop .add .ullong
        (.binop .add .ullong (.load (.int .ullong) (.var "p3")) (.binop .shr .ullong (.load (.int
        .ullong) (.var "p1")) (.intConst .int 32))) (.binop .shr .ullong (.load (.int .ullong)
        (.var "p2")) (.intConst .int 32))) (.binop .shr .ullong (.load (.int .ullong) (.var "mid"))
        (.intConst .int 32))))) <|
    .seq (.expr (.assignOp .int .add .int false (.var "e") (.load (.int .int) (.var "k")))) <|
    .seq (.ite (.load (.int .ullong) (.var "hi"))
       (.seq (.expr (.assign (.int .int) (.var "l") (.call (.function (.int .int) [(.int .ullong)]
           false) (.funcAddr "__safecc_fp_len") [(.load (.int .ullong) (.var "hi"))]))) <|
        .seq (.expr (.assign (.int .ullong) (.var "lo") (.cond (.cmp .eq .int (.load (.int .int)
            (.var "l")) (.intConst .int 64)) (.binop .bor .ullong (.load (.int .ullong) (.var
            "hi")) (.cast (.int .int) (.int .ullong) (.cmp .ne .ullong (.load (.int .ullong) (.var
            "lo")) (.cast (.int .int) (.int .ullong) (.intConst .int 0))))) (.binop .bor .ullong
            (.binop .bor .ullong (.binop .shl .ullong (.load (.int .ullong) (.var "hi")) (.binop
            .sub .int (.intConst .int 64) (.load (.int .int) (.var "l")))) (.binop .shr .ullong
            (.load (.int .ullong) (.var "lo")) (.load (.int .int) (.var "l")))) (.cast (.int .int)
            (.int .ullong) (.cmp .ne .ullong (.binop .band .ullong (.load (.int .ullong) (.var
            "lo")) (.binop .sub .ullong (.binop .shl .ullong (.intConst .ullong 1) (.load (.int
            .int) (.var "l"))) (.cast (.int .int) (.int .ullong) (.intConst .int 1)))) (.cast (.int
            .int) (.int .ullong) (.intConst .int 0)))))))) <|
        .expr (.assignOp .int .add .int false (.var "e") (.load (.int .int) (.var "l"))))
       (.skip)) <|
    .return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.binop .bxor .uint
        (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t"))), (.load (.int .ullong)
        (.var "lo")), (.load (.int .int) (.var "e")), (.load (.int .int) (.var "mb")), (.load (.int
        .int) (.var "eb"))]))

/-- `__safecc_fp_div`. -/
def div : FunDef where
  name := "__safecc_fp_div"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("m", (.int .ullong)), ("n", (.int
      .ullong)), ("q", (.int .ullong)), ("e", (.int .int)), ("k", (.int .int)), ("i", (.int .int)),
      ("l", (.int .int)), ("inf", (.int .ullong)), ("nan", (.int .ullong)), ("sign", (.int
      .ullong)), ("ca", (.int .int)), ("cb", (.int .int)), ("d", (.int .ullong))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "n" (.int .ullong)) <|
    .seq (.uninit "q" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "k" (.int .int)) <|
    .seq (.uninit "i" (.int .int)) <|
    .seq (.uninit "l" (.int .int)) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.binop .sub .int (.binop .shl .int (.intConst .int 1) (.load (.int .int) (.var
        "eb"))) (.intConst .int 1))) (.load (.int .int) (.var "mb"))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "nan") (.binop .bor .ullong (.load (.int .ullong)
        (.var "inf")) (.binop .shl .ullong (.intConst .ullong 1) (.binop .sub .int (.load (.int
        .int) (.var "mb")) (.intConst .int 1)))))) <|
    .seq (.uninit "sign" (.int .ullong)) <|
    .seq (.expr (.assign (.int .int) (.var "ca") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "a")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "s")), (.addrOf (.var "m")), (.addrOf (.var "e"))]))) <|
    .seq (.expr (.assign (.int .int) (.var "cb") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "b")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "t")), (.addrOf (.var "n")), (.addrOf (.var "k"))]))) <|
    .seq (.uninit "d" (.int .ullong)) <|
    .seq (.expr (.assign (.int .ullong) (.var "sign") (.binop .shl .ullong (.cast (.int .uint)
        (.int .ullong) (.binop .bxor .uint (.load (.int .uint) (.var "s")) (.load (.int .uint)
        (.var "t")))) (.binop .add .int (.load (.int .int) (.var "mb")) (.load (.int .int) (.var
        "eb")))))) <|
    .seq (.ite (.logOr (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 2))
        (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 2))) (.logAnd (.cmp .eq .int
        (.load (.int .int) (.var "ca")) (.intConst .int 1)) (.cmp .eq .int (.load (.int .int) (.var
        "cb")) (.intConst .int 1))))
       (.return (some (.load (.int .ullong) (.var "nan"))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 1))
       (.return (some (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load (.int
           .ullong) (.var "inf")))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 1))
       (.return (some (.load (.int .ullong) (.var "sign"))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .ullong (.load (.int .ullong) (.var "n")) (.cast (.int .int) (.int
        .ullong) (.intConst .int 0)))
       (.return (some (.cond (.cmp .eq .ullong (.load (.int .ullong) (.var "m")) (.cast (.int .int)
           (.int .ullong) (.intConst .int 0))) (.load (.int .ullong) (.var "nan")) (.binop .bor
           .ullong (.load (.int .ullong) (.var "sign")) (.load (.int .ullong) (.var "inf"))))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .ullong (.load (.int .ullong) (.var "m")) (.cast (.int .int) (.int
        .ullong) (.intConst .int 0)))
       (.return (some (.load (.int .ullong) (.var "sign"))))
       (.skip)) <|
    .seq (.expr (.assign (.int .int) (.var "l") (.binop .sub .int (.intConst .int 53) (.call
        (.function (.int .int) [(.int .ullong)] false) (.funcAddr "__safecc_fp_len") [(.load (.int
        .ullong) (.var "m"))])))) <|
    .seq (.expr (.assignOp .ullong .shl .ullong false (.var "m") (.load (.int .int) (.var "l")))) <|
    .seq (.expr (.assignOp .int .sub .int false (.var "e") (.load (.int .int) (.var "l")))) <|
    .seq (.expr (.assign (.int .int) (.var "l") (.binop .sub .int (.intConst .int 53) (.call
        (.function (.int .int) [(.int .ullong)] false) (.funcAddr "__safecc_fp_len") [(.load (.int
        .ullong) (.var "n"))])))) <|
    .seq (.expr (.assignOp .ullong .shl .ullong false (.var "n") (.load (.int .int) (.var "l")))) <|
    .seq (.expr (.assignOp .int .sub .int false (.var "k") (.load (.int .int) (.var "l")))) <|
    .seq (.expr (.assign (.int .ullong) (.var "q") (.cast (.int .int) (.int .ullong) (.intConst
        .int 0)))) <|
    .seq (.ite (.cmp .ge .ullong (.load (.int .ullong) (.var "m")) (.load (.int .ullong) (.var
        "n")))
       (.seq (.expr (.assignOp .ullong .sub .ullong false (.var "m") (.load (.int .ullong) (.var
           "n")))) <|
        .expr (.assign (.int .ullong) (.var "q") (.cast (.int .int) (.int .ullong) (.intConst .int
            1))))
       (.skip)) <|
    .seq (.seq (.expr (.assign (.int .int) (.var "i") (.intConst .int 0))) <|
     .for (some (.cmp .lt .int (.load (.int .int) (.var "i")) (.intConst .int 5))) (some (.assignOp
         .int .add .int true (.var "i") (.intConst .int 1)))
       (.seq (.expr (.assignOp .ullong .shl .ullong false (.var "m") (.intConst .int 11))) <|
        .seq (.expr (.assign (.int .ullong) (.var "d") (.binop .div .ullong (.load (.int .ullong)
            (.var "m")) (.load (.int .ullong) (.var "n"))))) <|
        .seq (.expr (.assignOp .ullong .sub .ullong false (.var "m") (.binop .mul .ullong (.load
            (.int .ullong) (.var "d")) (.load (.int .ullong) (.var "n"))))) <|
        .expr (.assign (.int .ullong) (.var "q") (.binop .add .ullong (.binop .shl .ullong (.load
            (.int .ullong) (.var "q")) (.intConst .int 11)) (.load (.int .ullong) (.var "d")))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "q") (.binop .bor .ullong (.binop .shl .ullong (.load
        (.int .ullong) (.var "q")) (.intConst .int 1)) (.cast (.int .int) (.int .ullong) (.cmp .ne
        .ullong (.load (.int .ullong) (.var "m")) (.cast (.int .int) (.int .ullong) (.intConst .int
        0))))))) <|
    .return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.binop .bxor .uint
        (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t"))), (.load (.int .ullong)
        (.var "q")), (.binop .sub .int (.binop .sub .int (.load (.int .int) (.var "e")) (.load
        (.int .int) (.var "k"))) (.intConst .int 56)), (.load (.int .int) (.var "mb")), (.load
        (.int .int) (.var "eb"))]))

/-- `__safecc_fp_cmp`. -/
def cmp : FunDef where
  name := "__safecc_fp_cmp"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("inf", (.int .ullong)), ("mag", (.int .ullong)), ("s", (.int .uint)), ("t",
      (.int .uint))] <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.binop .sub .int (.binop .shl .int (.intConst .int 1) (.load (.int .int) (.var
        "eb"))) (.intConst .int 1))) (.load (.int .int) (.var "mb"))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "mag") (.binop .sub .ullong (.binop .shl .ullong
        (.intConst .ullong 1) (.binop .add .int (.load (.int .int) (.var "mb")) (.load (.int .int)
        (.var "eb")))) (.cast (.int .int) (.int .ullong) (.intConst .int 1))))) <|
    .seq (.expr (.assign (.int .uint) (.var "s") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "a")) (.binop .add .int (.load
        (.int .int) (.var "mb")) (.load (.int .int) (.var "eb"))))) (.intConst .uint 1)))) <|
    .seq (.expr (.assign (.int .uint) (.var "t") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "b")) (.binop .add .int (.load
        (.int .int) (.var "mb")) (.load (.int .int) (.var "eb"))))) (.intConst .uint 1)))) <|
    .seq (.expr (.assignOp .ullong .band .ullong false (.var "a") (.load (.int .ullong) (.var
        "mag")))) <|
    .seq (.expr (.assignOp .ullong .band .ullong false (.var "b") (.load (.int .ullong) (.var
        "mag")))) <|
    .seq (.ite (.logOr (.cmp .gt .ullong (.load (.int .ullong) (.var "a")) (.load (.int .ullong)
        (.var "inf"))) (.cmp .gt .ullong (.load (.int .ullong) (.var "b")) (.load (.int .ullong)
        (.var "inf"))))
       (.return (some (.intConst .int 2)))
       (.skip)) <|
    .seq (.ite (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var "a")) (.cast (.int .int)
        (.int .ullong) (.intConst .int 0))) (.cmp .eq .ullong (.load (.int .ullong) (.var "b"))
        (.cast (.int .int) (.int .ullong) (.intConst .int 0))))
       (.return (some (.intConst .int 0)))
       (.skip)) <|
    .seq (.ite (.cmp .ne .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t")))
       (.return (some (.cond (.load (.int .uint) (.var "s")) (.unop .neg .int (.intConst .int 1))
           (.intConst .int 1))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .ullong (.load (.int .ullong) (.var "a")) (.load (.int .ullong) (.var
        "b")))
       (.return (some (.intConst .int 0)))
       (.skip)) <|
    .return (some (.cond (.cmp .ne .uint (.cast (.int .int) (.int .uint) (.cmp .lt .ullong (.load
        (.int .ullong) (.var "a")) (.load (.int .ullong) (.var "b")))) (.load (.int .uint) (.var
        "s"))) (.unop .neg .int (.intConst .int 1)) (.intConst .int 1)))

/-- `__safecc_fp_conv`. -/
def conv : FunDef where
  name := "__safecc_fp_conv"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int)), ("mb2", (.int .int)),
      ("eb2", (.int .int))]
  body := .block [("s", (.int .uint)), ("m", (.int .ullong)), ("e", (.int .int)), ("inf", (.int
      .ullong)), ("c", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.binop .sub .int (.binop .shl .int (.intConst .int 1) (.load (.int .int) (.var
        "eb2"))) (.intConst .int 1))) (.load (.int .int) (.var "mb2"))))) <|
    .seq (.expr (.assign (.int .int) (.var "c") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "a")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "s")), (.addrOf (.var "m")), (.addrOf (.var "e"))]))) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 2))
       (.return (some (.binop .bor .ullong (.load (.int .ullong) (.var "inf")) (.binop .shl .ullong
           (.intConst .ullong 1) (.binop .sub .int (.load (.int .int) (.var "mb2")) (.intConst .int
           1))))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 1))
       (.return (some (.binop .bor .ullong (.binop .shl .ullong (.cast (.int .uint) (.int .ullong)
           (.load (.int .uint) (.var "s"))) (.binop .add .int (.load (.int .int) (.var "mb2"))
           (.load (.int .int) (.var "eb2")))) (.load (.int .ullong) (.var "inf")))))
       (.skip)) <|
    .return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.load (.int .uint) (.var
        "s")), (.load (.int .ullong) (.var "m")), (.load (.int .int) (.var "e")), (.load (.int
        .int) (.var "mb2")), (.load (.int .int) (.var "eb2"))]))

/-- `__safecc_fp_toint`. -/
def toint : FunDef where
  name := "__safecc_fp_toint"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("s", (.int .uint)), ("m", (.int .ullong)), ("e", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.ite (.call (.function (.int .int) [(.int .ullong), (.int .int), (.int .int), (.pointer
        {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int .int))] false)
        (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong) (.var "a")), (.load (.int .int)
        (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf (.var "s")), (.addrOf (.var "m")),
        (.addrOf (.var "e"))])
       (.return (some (.cast (.int .int) (.int .ullong) (.intConst .int 0))))
       (.skip)) <|
    .seq (.ite (.logOr (.cmp .ge .int (.load (.int .int) (.var "e")) (.intConst .int 64)) (.cmp .le
        .int (.load (.int .int) (.var "e")) (.unop .neg .int (.intConst .int 64))))
       (.expr (.assign (.int .ullong) (.var "m") (.cast (.int .int) (.int .ullong) (.intConst .int
           0))))
       (.ite (.cmp .ge .int (.load (.int .int) (.var "e")) (.intConst .int 0))
          (.expr (.assignOp .ullong .shl .ullong false (.var "m") (.load (.int .int) (.var "e"))))
          (.expr (.assignOp .ullong .shr .ullong false (.var "m") (.unop .neg .int (.load (.int
              .int) (.var "e"))))))) <|
    .return (some (.cond (.load (.int .uint) (.var "s")) (.binop .sub .ullong (.cast (.int .int)
        (.int .ullong) (.intConst .int 0)) (.load (.int .ullong) (.var "m"))) (.load (.int .ullong)
        (.var "m"))))

/-- `__safecc_fp_ofint`. -/
def ofint : FunDef where
  name := "__safecc_fp_ofint"
  ret := (.int .ullong)
  params := [("v", (.int .llong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [] <|
    .return (some (.cond (.cmp .lt .llong (.load (.int .llong) (.var "v")) (.cast (.int .int) (.int
        .llong) (.intConst .int 0))) (.call (.function (.int .ullong) [(.int .uint), (.int
        .ullong), (.int .int), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round")
        [(.cast (.int .int) (.int .uint) (.intConst .int 1)), (.binop .sub .ullong (.cast (.int
        .int) (.int .ullong) (.intConst .int 0)) (.cast (.int .llong) (.int .ullong) (.load (.int
        .llong) (.var "v")))), (.intConst .int 0), (.load (.int .int) (.var "mb")), (.load (.int
        .int) (.var "eb"))]) (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int
        .int), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.cast (.int .int)
        (.int .uint) (.intConst .int 0)), (.cast (.int .llong) (.int .ullong) (.load (.int .llong)
        (.var "v"))), (.intConst .int 0), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var
        "eb"))])))

/-- `__safecc_fp_add32`. -/
def add32 : FunDef where
  name := "__safecc_fp_add32"
  ret := (.int .uint)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_add")
        [(.cast (.int .uint) (.int .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint)
        (.int .ullong) (.load (.int .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_sub32`. -/
def sub32 : FunDef where
  name := "__safecc_fp_sub32"
  ret := (.int .uint)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_add")
        [(.cast (.int .uint) (.int .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint)
        (.int .ullong) (.binop .bxor .uint (.load (.int .uint) (.var "b")) (.intConst .uint
        2147483648))), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_mul32`. -/
def mul32 : FunDef where
  name := "__safecc_fp_mul32"
  ret := (.int .uint)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_mul")
        [(.cast (.int .uint) (.int .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint)
        (.int .ullong) (.load (.int .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_div32`. -/
def div32 : FunDef where
  name := "__safecc_fp_div32"
  ret := (.int .uint)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_div")
        [(.cast (.int .uint) (.int .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint)
        (.int .ullong) (.load (.int .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_add64`. -/
def add64 : FunDef where
  name := "__safecc_fp_add64"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("e", (.int .uint)), ("k", (.int
      .uint)), ("m", (.int .ullong)), ("n", (.int .ullong)), ("d", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "e" (.int .uint)) <|
    .seq (.uninit "k" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "n" (.int .ullong)) <|
    .seq (.uninit "d" (.int .int)) <|
    .seq (.ite (.cmp .lt .ullong (.binop .band .ullong (.load (.int .ullong) (.var "a")) (.intConst
        .ullong 9223372036854775807)) (.binop .band .ullong (.load (.int .ullong) (.var "b"))
        (.intConst .ullong 9223372036854775807)))
       (.seq (.expr (.assign (.int .ullong) (.var "m") (.load (.int .ullong) (.var "a")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "a") (.load (.int .ullong) (.var "b")))) <|
        .expr (.assign (.int .ullong) (.var "b") (.load (.int .ullong) (.var "m"))))
       (.skip)) <|
    .seq (.expr (.assign (.int .uint) (.var "s") (.cast (.int .ullong) (.int .uint) (.binop .shr
        .ullong (.load (.int .ullong) (.var "a")) (.intConst .int 63))))) <|
    .seq (.expr (.assign (.int .uint) (.var "t") (.cast (.int .ullong) (.int .uint) (.binop .shr
        .ullong (.load (.int .ullong) (.var "b")) (.intConst .int 63))))) <|
    .seq (.expr (.assign (.int .uint) (.var "e") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "a")) (.intConst .int 52)))
        (.intConst .uint 2047)))) <|
    .seq (.expr (.assign (.int .uint) (.var "k") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "b")) (.intConst .int 52)))
        (.intConst .uint 2047)))) <|
    .seq (.ite (.logOr (.cmp .eq .uint (.load (.int .uint) (.var "k")) (.cast (.int .int) (.int
        .uint) (.intConst .int 0))) (.cmp .gt .uint (.load (.int .uint) (.var "e")) (.intConst
        .uint 2045)))
       (.return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .ullong), (.int
           .int), (.int .int)] false) (.funcAddr "__safecc_fp_add") [(.load (.int .ullong) (.var
           "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)])))
       (.skip)) <|
    .seq (.expr (.assign (.int .ullong) (.var "m") (.binop .shl .ullong (.binop .bor .ullong
        (.binop .band .ullong (.load (.int .ullong) (.var "a")) (.intConst .ullong
        4503599627370495)) (.intConst .ullong 4503599627370496)) (.intConst .int 3)))) <|
    .seq (.expr (.assign (.int .ullong) (.var "n") (.binop .shl .ullong (.binop .bor .ullong
        (.binop .band .ullong (.load (.int .ullong) (.var "b")) (.intConst .ullong
        4503599627370495)) (.intConst .ullong 4503599627370496)) (.intConst .int 3)))) <|
    .seq (.expr (.assign (.int .int) (.var "d") (.cast (.int .uint) (.int .int) (.binop .sub .uint
        (.load (.int .uint) (.var "e")) (.load (.int .uint) (.var "k")))))) <|
    .seq (.ite (.cmp .gt .int (.load (.int .int) (.var "d")) (.intConst .int 56))
       (.expr (.assign (.int .ullong) (.var "n") (.cast (.int .int) (.int .ullong) (.intConst .int
           1))))
       (.ite (.cmp .ne .int (.load (.int .int) (.var "d")) (.intConst .int 0))
          (.expr (.assign (.int .ullong) (.var "n") (.binop .bor .ullong (.binop .shr .ullong
              (.load (.int .ullong) (.var "n")) (.load (.int .int) (.var "d"))) (.cast (.int .int)
              (.int .ullong) (.cmp .ne .ullong (.binop .band .ullong (.load (.int .ullong) (.var
              "n")) (.binop .sub .ullong (.binop .shl .ullong (.intConst .ullong 1) (.load (.int
              .int) (.var "d"))) (.cast (.int .int) (.int .ullong) (.intConst .int 1)))) (.cast
              (.int .int) (.int .ullong) (.intConst .int 0)))))))
          (.skip))) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t")))
       (.seq (.expr (.assignOp .ullong .add .ullong false (.var "m") (.load (.int .ullong) (.var
           "n")))) <|
        .ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 56))
          (.seq (.expr (.assign (.int .ullong) (.var "m") (.binop .bor .ullong (.binop .shr .ullong
              (.load (.int .ullong) (.var "m")) (.intConst .int 1)) (.binop .band .ullong (.load
              (.int .ullong) (.var "m")) (.cast (.int .int) (.int .ullong) (.intConst .int 1))))))
              <|
           .expr (.assignOp .uint .add .uint true (.var "e") (.cast (.int .int) (.int .uint)
               (.intConst .int 1))))
          (.skip))
       (.seq (.expr (.assignOp .ullong .sub .ullong false (.var "m") (.load (.int .ullong) (.var
           "n")))) <|
        .ite (.cmp .eq .ullong (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst
            .int 55)) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))
          (.seq (.ite (.logOr (.cmp .eq .ullong (.binop .shr .ullong (.load (.int .ullong) (.var
              "m")) (.intConst .int 54)) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))
              (.cmp .eq .uint (.load (.int .uint) (.var "e")) (.cast (.int .int) (.int .uint)
              (.intConst .int 1))))
              (.return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .ullong),
                  (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_add") [(.load (.int
                  .ullong) (.var "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52),
                  (.intConst .int 11)])))
              (.skip)) <|
           .seq (.expr (.assignOp .ullong .shl .ullong false (.var "m") (.intConst .int 1))) <|
           .expr (.assignOp .uint .sub .uint true (.var "e") (.cast (.int .int) (.int .uint)
               (.intConst .int 1))))
          (.skip))) <|
    .seq (.expr (.assign (.int .uint) (.var "k") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.load (.int .ullong) (.var "m"))) (.intConst .uint 15)))) <|
    .seq (.expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 3))) <|
    .seq (.ite (.logOr (.cmp .gt .uint (.load (.int .uint) (.var "k")) (.intConst .uint 11)) (.cmp
        .gt .uint (.binop .band .uint (.load (.int .uint) (.var "k")) (.intConst .uint 7))
        (.intConst .uint 4)))
       (.expr (.assignOp .ullong .add .ullong true (.var "m") (.cast (.int .int) (.int .ullong)
           (.intConst .int 1))))
       (.skip)) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "m") (.binop .shl .ullong (.cast (.int
        .uint) (.int .ullong) (.binop .add .uint (.binop .mul .uint (.load (.int .uint) (.var "s"))
        (.intConst .uint 2048)) (.binop .sub .uint (.load (.int .uint) (.var "e")) (.intConst .uint
        1)))) (.intConst .int 52)))) <|
    .return (some (.load (.int .ullong) (.var "m")))

/-- `__safecc_fp_sub64`. -/
def sub64 : FunDef where
  name := "__safecc_fp_sub64"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .ullong)] false)
        (.funcAddr "__safecc_fp_add64") [(.load (.int .ullong) (.var "a")), (.binop .bxor .ullong
        (.load (.int .ullong) (.var "b")) (.binop .shl .ullong (.intConst .ullong 1) (.intConst
        .int 63)))]))

/-- `__safecc_fp_mul64`. -/
def mul64 : FunDef where
  name := "__safecc_fp_mul64"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [("s", (.int .uint)), ("e", (.int .uint)), ("k", (.int .uint)), ("x", (.int
      .uint)), ("y", (.int .uint)), ("v", (.int .uint)), ("w", (.int .uint)), ("m", (.int
      .ullong)), ("p", (.int .ullong)), ("q", (.int .ullong)), ("r", (.int .ullong))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "e" (.int .uint)) <|
    .seq (.uninit "k" (.int .uint)) <|
    .seq (.uninit "x" (.int .uint)) <|
    .seq (.uninit "y" (.int .uint)) <|
    .seq (.uninit "v" (.int .uint)) <|
    .seq (.uninit "w" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "p" (.int .ullong)) <|
    .seq (.uninit "q" (.int .ullong)) <|
    .seq (.uninit "r" (.int .ullong)) <|
    .seq (.expr (.assign (.int .uint) (.var "e") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "a")) (.intConst .int 52)))
        (.intConst .uint 2047)))) <|
    .seq (.expr (.assign (.int .uint) (.var "k") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "b")) (.intConst .int 52)))
        (.intConst .uint 2047)))) <|
    .seq (.ite (.logOr (.logOr (.logOr (.logOr (.logOr (.cmp .eq .uint (.load (.int .uint) (.var
        "e")) (.cast (.int .int) (.int .uint) (.intConst .int 0))) (.cmp .eq .uint (.load (.int
        .uint) (.var "k")) (.cast (.int .int) (.int .uint) (.intConst .int 0)))) (.cmp .eq .uint
        (.load (.int .uint) (.var "e")) (.intConst .uint 2047))) (.cmp .eq .uint (.load (.int
        .uint) (.var "k")) (.intConst .uint 2047))) (.cmp .lt .uint (.binop .add .uint (.load (.int
        .uint) (.var "e")) (.load (.int .uint) (.var "k"))) (.intConst .uint 1024))) (.cmp .gt
        .uint (.binop .add .uint (.load (.int .uint) (.var "e")) (.load (.int .uint) (.var "k")))
        (.intConst .uint 3068)))
       (.return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .ullong), (.int
           .int), (.int .int)] false) (.funcAddr "__safecc_fp_mul") [(.load (.int .ullong) (.var
           "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)])))
       (.skip)) <|
    .seq (.expr (.assign (.int .uint) (.var "s") (.binop .bxor .uint (.cast (.int .ullong) (.int
        .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "a")) (.intConst .int 63))) (.cast
        (.int .ullong) (.int .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "b"))
        (.intConst .int 63)))))) <|
    .seq (.expr (.assign (.int .uint) (.var "e") (.binop .sub .uint (.binop .add .uint (.load (.int
        .uint) (.var "e")) (.load (.int .uint) (.var "k"))) (.intConst .uint 1023)))) <|
    .seq (.expr (.assign (.int .uint) (.var "x") (.cast (.int .ullong) (.int .uint) (.load (.int
        .ullong) (.var "a"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "y") (.binop .bor .uint (.binop .band .uint (.cast
        (.int .ullong) (.int .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "a"))
        (.intConst .int 32))) (.intConst .uint 1048575)) (.intConst .uint 1048576)))) <|
    .seq (.expr (.assign (.int .uint) (.var "v") (.cast (.int .ullong) (.int .uint) (.load (.int
        .ullong) (.var "b"))))) <|
    .seq (.expr (.assign (.int .uint) (.var "w") (.binop .bor .uint (.binop .band .uint (.cast
        (.int .ullong) (.int .uint) (.binop .shr .ullong (.load (.int .ullong) (.var "b"))
        (.intConst .int 32))) (.intConst .uint 1048575)) (.intConst .uint 1048576)))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p") (.binop .mul .ullong (.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "x"))) (.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "v")))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "q") (.binop .add .ullong (.binop .mul .ullong (.cast
        (.int .uint) (.int .ullong) (.load (.int .uint) (.var "x"))) (.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "w")))) (.binop .shr .ullong (.load (.int .ullong) (.var
        "p")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "r") (.binop .add .ullong (.binop .mul .ullong (.cast
        (.int .uint) (.int .ullong) (.load (.int .uint) (.var "y"))) (.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "v")))) (.cast (.int .uint) (.int .ullong) (.cast (.int
        .ullong) (.int .uint) (.load (.int .ullong) (.var "q"))))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "m") (.binop .add .ullong (.binop .add .ullong
        (.binop .mul .ullong (.cast (.int .uint) (.int .ullong) (.load (.int .uint) (.var "y")))
        (.cast (.int .uint) (.int .ullong) (.load (.int .uint) (.var "w")))) (.binop .shr .ullong
        (.load (.int .ullong) (.var "q")) (.intConst .int 32))) (.binop .shr .ullong (.load (.int
        .ullong) (.var "r")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "m") (.binop .bor .ullong (.binop .shl .ullong (.load
        (.int .ullong) (.var "m")) (.intConst .int 15)) (.binop .band .ullong (.binop .shr .ullong
        (.load (.int .ullong) (.var "r")) (.intConst .int 17)) (.intConst .ullong 32767))))) <|
    .seq (.ite (.logOr (.cmp .ne .uint (.binop .band .uint (.cast (.int .ullong) (.int .uint)
        (.load (.int .ullong) (.var "r"))) (.intConst .uint 131071)) (.cast (.int .int) (.int
        .uint) (.intConst .int 0))) (.cmp .ne .uint (.cast (.int .ullong) (.int .uint) (.load (.int
        .ullong) (.var "p"))) (.cast (.int .int) (.int .uint) (.intConst .int 0))))
       (.expr (.assignOp .ullong .bor .ullong false (.var "m") (.cast (.int .int) (.int .ullong)
           (.intConst .int 1))))
       (.skip)) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int 56))
       (.seq (.expr (.assign (.int .ullong) (.var "m") (.binop .bor .ullong (.binop .shr .ullong
           (.load (.int .ullong) (.var "m")) (.intConst .int 1)) (.binop .band .ullong (.load (.int
           .ullong) (.var "m")) (.cast (.int .int) (.int .ullong) (.intConst .int 1)))))) <|
        .expr (.assignOp .uint .add .uint true (.var "e") (.cast (.int .int) (.int .uint)
            (.intConst .int 1))))
       (.skip)) <|
    .seq (.expr (.assign (.int .uint) (.var "k") (.binop .band .uint (.cast (.int .ullong) (.int
        .uint) (.load (.int .ullong) (.var "m"))) (.intConst .uint 15)))) <|
    .seq (.expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int 3))) <|
    .seq (.ite (.logOr (.cmp .gt .uint (.load (.int .uint) (.var "k")) (.intConst .uint 11)) (.cmp
        .gt .uint (.binop .band .uint (.load (.int .uint) (.var "k")) (.intConst .uint 7))
        (.intConst .uint 4)))
       (.expr (.assignOp .ullong .add .ullong true (.var "m") (.cast (.int .int) (.int .ullong)
           (.intConst .int 1))))
       (.skip)) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "m") (.binop .shl .ullong (.cast (.int
        .uint) (.int .ullong) (.binop .add .uint (.binop .mul .uint (.load (.int .uint) (.var "s"))
        (.intConst .uint 2048)) (.binop .sub .uint (.load (.int .uint) (.var "e")) (.intConst .uint
        1)))) (.intConst .int 52)))) <|
    .return (some (.load (.int .ullong) (.var "m")))

/-- `__safecc_fp_div64`. -/
def div64 : FunDef where
  name := "__safecc_fp_div64"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .ullong), (.int .int),
        (.int .int)] false) (.funcAddr "__safecc_fp_div") [(.load (.int .ullong) (.var "a")),
        (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)]))

/-- `__safecc_fp_eq32`. -/
def eq32 : FunDef where
  name := "__safecc_fp_eq32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)]) (.intConst .int 0)))

/-- `__safecc_fp_ne32`. -/
def ne32 : FunDef where
  name := "__safecc_fp_ne32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .ne .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)]) (.intConst .int 0)))

/-- `__safecc_fp_lt32`. -/
def lt32 : FunDef where
  name := "__safecc_fp_lt32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)]) (.unop .neg .int (.intConst
        .int 1))))

/-- `__safecc_fp_le32`. -/
def le32 : FunDef where
  name := "__safecc_fp_le32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .le .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)]) (.intConst .int 0)))

/-- `__safecc_fp_gt32`. -/
def gt32 : FunDef where
  name := "__safecc_fp_gt32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)]) (.intConst .int 1)))

/-- `__safecc_fp_ge32`. -/
def ge32 : FunDef where
  name := "__safecc_fp_ge32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("b", (.int .uint))]
  body := .block [("c", (.int .int))] <|
    .seq (.expr (.assign (.int .int) (.var "c") (.call (.function (.int .int) [(.int .ullong),
        (.int .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.cast
        (.int .uint) (.int .ullong) (.load (.int .uint) (.var "a"))), (.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "b"))), (.intConst .int 23), (.intConst .int 8)]))) <|
    .return (some (.logOr (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 0)) (.cmp
        .eq .int (.load (.int .int) (.var "c")) (.intConst .int 1))))

/-- `__safecc_fp_eq64`. -/
def eq64 : FunDef where
  name := "__safecc_fp_eq64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.load (.int .ullong) (.var
        "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)])
        (.intConst .int 0)))

/-- `__safecc_fp_ne64`. -/
def ne64 : FunDef where
  name := "__safecc_fp_ne64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .ne .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.load (.int .ullong) (.var
        "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)])
        (.intConst .int 0)))

/-- `__safecc_fp_lt64`. -/
def lt64 : FunDef where
  name := "__safecc_fp_lt64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.load (.int .ullong) (.var
        "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)]) (.unop
        .neg .int (.intConst .int 1))))

/-- `__safecc_fp_le64`. -/
def le64 : FunDef where
  name := "__safecc_fp_le64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .le .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.load (.int .ullong) (.var
        "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)])
        (.intConst .int 0)))

/-- `__safecc_fp_gt64`. -/
def gt64 : FunDef where
  name := "__safecc_fp_gt64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.int .ullong), (.int .ullong),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.load (.int .ullong) (.var
        "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52), (.intConst .int 11)])
        (.intConst .int 1)))

/-- `__safecc_fp_ge64`. -/
def ge64 : FunDef where
  name := "__safecc_fp_ge64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("b", (.int .ullong))]
  body := .block [("c", (.int .int))] <|
    .seq (.expr (.assign (.int .int) (.var "c") (.call (.function (.int .int) [(.int .ullong),
        (.int .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_cmp") [(.load
        (.int .ullong) (.var "a")), (.load (.int .ullong) (.var "b")), (.intConst .int 52),
        (.intConst .int 11)]))) <|
    .return (some (.logOr (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 0)) (.cmp
        .eq .int (.load (.int .int) (.var "c")) (.intConst .int 1))))

/-- `__safecc_fp_nz32`. -/
def nz32 : FunDef where
  name := "__safecc_fp_nz32"
  ret := (.int .int)
  params := [("a", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .ne .uint (.binop .band .uint (.load (.int .uint) (.var "a")) (.intConst
        .uint 2147483647)) (.cast (.int .int) (.int .uint) (.intConst .int 0))))

/-- `__safecc_fp_nz64`. -/
def nz64 : FunDef where
  name := "__safecc_fp_nz64"
  ret := (.int .int)
  params := [("a", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .ne .ullong (.binop .band .ullong (.load (.int .ullong) (.var "a"))
        (.intConst .ullong 9223372036854775807)) (.cast (.int .int) (.int .ullong) (.intConst .int
        0))))

/-- `__safecc_fp_f2d`. -/
def f2d : FunDef where
  name := "__safecc_fp_f2d"
  ret := (.int .ullong)
  params := [("a", (.int .uint))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .int), (.int .int), (.int
        .int), (.int .int)] false) (.funcAddr "__safecc_fp_conv") [(.cast (.int .uint) (.int
        .ullong) (.load (.int .uint) (.var "a"))), (.intConst .int 23), (.intConst .int 8),
        (.intConst .int 52), (.intConst .int 11)]))

/-- `__safecc_fp_d2f`. -/
def d2f : FunDef where
  name := "__safecc_fp_d2f"
  ret := (.int .uint)
  params := [("a", (.int .ullong))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .int), (.int .int), (.int .int), (.int .int)] false) (.funcAddr
        "__safecc_fp_conv") [(.load (.int .ullong) (.var "a")), (.intConst .int 52), (.intConst
        .int 11), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_f2i`. -/
def f2i : FunDef where
  name := "__safecc_fp_f2i"
  ret := (.int .llong)
  params := [("a", (.int .uint))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .llong) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_toint") [(.cast (.int
        .uint) (.int .ullong) (.load (.int .uint) (.var "a"))), (.intConst .int 23), (.intConst
        .int 8)])))

/-- `__safecc_fp_f2u`. -/
def f2u : FunDef where
  name := "__safecc_fp_f2u"
  ret := (.int .ullong)
  params := [("a", (.int .uint))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .int), (.int .int)]
        false) (.funcAddr "__safecc_fp_toint") [(.cast (.int .uint) (.int .ullong) (.load (.int
        .uint) (.var "a"))), (.intConst .int 23), (.intConst .int 8)]))

/-- `__safecc_fp_d2i`. -/
def d2i : FunDef where
  name := "__safecc_fp_d2i"
  ret := (.int .llong)
  params := [("a", (.int .ullong))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .llong) (.call (.function (.int .ullong) [(.int
        .ullong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_toint") [(.load (.int
        .ullong) (.var "a")), (.intConst .int 52), (.intConst .int 11)])))

/-- `__safecc_fp_d2u`. -/
def d2u : FunDef where
  name := "__safecc_fp_d2u"
  ret := (.int .ullong)
  params := [("a", (.int .ullong))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .ullong), (.int .int), (.int .int)]
        false) (.funcAddr "__safecc_fp_toint") [(.load (.int .ullong) (.var "a")), (.intConst .int
        52), (.intConst .int 11)]))

/-- `__safecc_fp_i2f`. -/
def i2f : FunDef where
  name := "__safecc_fp_i2f"
  ret := (.int .uint)
  params := [("v", (.int .llong))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .llong), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_ofint") [(.load (.int
        .llong) (.var "v")), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_u2f`. -/
def u2f : FunDef where
  name := "__safecc_fp_u2f"
  ret := (.int .uint)
  params := [("v", (.int .ullong))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.int
        .uint), (.int .ullong), (.int .int), (.int .int), (.int .int)] false) (.funcAddr
        "__safecc_fp_round") [(.cast (.int .int) (.int .uint) (.intConst .int 0)), (.load (.int
        .ullong) (.var "v")), (.intConst .int 0), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_i2d`. -/
def i2d : FunDef where
  name := "__safecc_fp_i2d"
  ret := (.int .ullong)
  params := [("v", (.int .llong))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .llong), (.int .int), (.int .int)] false)
        (.funcAddr "__safecc_fp_ofint") [(.load (.int .llong) (.var "v")), (.intConst .int 52),
        (.intConst .int 11)]))

/-- `__safecc_fp_u2d`. -/
def u2d : FunDef where
  name := "__safecc_fp_u2d"
  ret := (.int .ullong)
  params := [("v", (.int .ullong))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.cast (.int .int) (.int
        .uint) (.intConst .int 0)), (.load (.int .ullong) (.var "v")), (.intConst .int 0),
        (.intConst .int 52), (.intConst .int 11)]))

/-- `__safecc_fp_chk`. -/
def chk : FunDef where
  name := "__safecc_fp_chk"
  ret := (.int .int)
  params := [("ok", (.int .int))]
  body := .block [] <|
    .return (some (.binop .div .int (.intConst .int 1) (.load (.int .int) (.var "ok"))))

/-- `__safecc_fp_in32`. -/
def in32 : FunDef where
  name := "__safecc_fp_in32"
  ret := (.int .int)
  params := [("a", (.int .uint)), ("pos", (.int .uint)), ("neg", (.int .uint))]
  body := .block [] <|
    .return (some (.cmp .lt .uint (.binop .band .uint (.load (.int .uint) (.var "a")) (.intConst
        .uint 2147483647)) (.cond (.cmp .gt .uint (.load (.int .uint) (.var "a")) (.intConst .uint
        2147483647)) (.load (.int .uint) (.var "neg")) (.load (.int .uint) (.var "pos")))))

/-- `__safecc_fp_in64`. -/
def in64 : FunDef where
  name := "__safecc_fp_in64"
  ret := (.int .int)
  params := [("a", (.int .ullong)), ("pos", (.int .ullong)), ("neg", (.int .ullong))]
  body := .block [] <|
    .return (some (.cmp .lt .ullong (.binop .band .ullong (.load (.int .ullong) (.var "a"))
        (.intConst .ullong 9223372036854775807)) (.cond (.cmp .gt .ullong (.load (.int .ullong)
        (.var "a")) (.intConst .ullong 9223372036854775807)) (.load (.int .ullong) (.var "neg"))
        (.load (.int .ullong) (.var "pos")))))

/-- `__safecc_fp_f2ic`. -/
def f2ic : FunDef where
  name := "__safecc_fp_f2ic"
  ret := (.int .llong)
  params := [("a", (.int .uint)), ("pos", (.int .uint)), ("neg", (.int .uint))]
  body := .block [] <|
    .seq (.expr (.call (.function (.int .int) [(.int .int)] false) (.funcAddr "__safecc_fp_chk")
        [(.call (.function (.int .int) [(.int .uint), (.int .uint), (.int .uint)] false) (.funcAddr
        "__safecc_fp_in32") [(.load (.int .uint) (.var "a")), (.load (.int .uint) (.var "pos")),
        (.load (.int .uint) (.var "neg"))])])) <|
    .return (some (.call (.function (.int .llong) [(.int .uint)] false) (.funcAddr
        "__safecc_fp_f2i") [(.load (.int .uint) (.var "a"))]))

/-- `__safecc_fp_f2uc`. -/
def f2uc : FunDef where
  name := "__safecc_fp_f2uc"
  ret := (.int .ullong)
  params := [("a", (.int .uint)), ("pos", (.int .uint)), ("neg", (.int .uint))]
  body := .block [] <|
    .seq (.expr (.call (.function (.int .int) [(.int .int)] false) (.funcAddr "__safecc_fp_chk")
        [(.call (.function (.int .int) [(.int .uint), (.int .uint), (.int .uint)] false) (.funcAddr
        "__safecc_fp_in32") [(.load (.int .uint) (.var "a")), (.load (.int .uint) (.var "pos")),
        (.load (.int .uint) (.var "neg"))])])) <|
    .return (some (.call (.function (.int .ullong) [(.int .uint)] false) (.funcAddr
        "__safecc_fp_f2u") [(.load (.int .uint) (.var "a"))]))

/-- `__safecc_fp_d2ic`. -/
def d2ic : FunDef where
  name := "__safecc_fp_d2ic"
  ret := (.int .llong)
  params := [("a", (.int .ullong)), ("pos", (.int .ullong)), ("neg", (.int .ullong))]
  body := .block [] <|
    .seq (.expr (.call (.function (.int .int) [(.int .int)] false) (.funcAddr "__safecc_fp_chk")
        [(.call (.function (.int .int) [(.int .ullong), (.int .ullong), (.int .ullong)] false)
        (.funcAddr "__safecc_fp_in64") [(.load (.int .ullong) (.var "a")), (.load (.int .ullong)
        (.var "pos")), (.load (.int .ullong) (.var "neg"))])])) <|
    .return (some (.call (.function (.int .llong) [(.int .ullong)] false) (.funcAddr
        "__safecc_fp_d2i") [(.load (.int .ullong) (.var "a"))]))

/-- `__safecc_fp_d2uc`. -/
def d2uc : FunDef where
  name := "__safecc_fp_d2uc"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("pos", (.int .ullong)), ("neg", (.int .ullong))]
  body := .block [] <|
    .seq (.expr (.call (.function (.int .int) [(.int .int)] false) (.funcAddr "__safecc_fp_chk")
        [(.call (.function (.int .int) [(.int .ullong), (.int .ullong), (.int .ullong)] false)
        (.funcAddr "__safecc_fp_in64") [(.load (.int .ullong) (.var "a")), (.load (.int .ullong)
        (.var "pos")), (.load (.int .ullong) (.var "neg"))])])) <|
    .return (some (.call (.function (.int .ullong) [(.int .ullong)] false) (.funcAddr
        "__safecc_fp_d2u") [(.load (.int .ullong) (.var "a"))]))

/-- `__safecc_fp_mk128`. -/
def mk128 : FunDef where
  name := "__safecc_fp_mk128"
  ret := (.composite .struct ".ld")
  params := [("lo", (.int .ullong)), ("hi", (.int .ullong))]
  body := .block [("r", (.composite .struct ".ld"))] <|
    .seq (.uninit "r" (.composite .struct ".ld")) <|
    .seq (.expr (.assign (.int .ullong) (.member (.var "r") .struct ".ld" "lo") (.load (.int
        .ullong) (.var "lo")))) <|
    .seq (.expr (.assign (.int .ullong) (.member (.var "r") .struct ".ld" "hi") (.load (.int
        .ullong) (.var "hi")))) <|
    .return (some (.load (.composite .struct ".ld") (.var "r")))

/-- `__safecc_fp_lo128`. -/
def lo128 : FunDef where
  name := "__safecc_fp_lo128"
  ret := (.int .ullong)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.load (.int .ullong) (.member (.var "a") .struct ".ld" "lo")))

/-- `__safecc_fp_hi128`. -/
def hi128 : FunDef where
  name := "__safecc_fp_hi128"
  ret := (.int .ullong)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.load (.int .ullong) (.member (.var "a") .struct ".ld" "hi")))

/-- `__safecc_fp_unpackq`. -/
def unpackq : FunDef where
  name := "__safecc_fp_unpackq"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("neg", (.pointer {} (.int .uint))), ("mh",
      (.pointer {} (.int .ullong))), ("ml", (.pointer {} (.int .ullong))), ("e", (.pointer {} (.int
      .int)))]
  body := .block [("lo", (.int .ullong)), ("hi", (.int .ullong)), ("fr", (.int .ullong)), ("ex",
      (.int .int))] <|
    .seq (.expr (.assign (.int .ullong) (.var "lo") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_lo128") [(.load (.composite .struct ".ld")
        (.var "a"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "hi") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_hi128") [(.load (.composite .struct ".ld")
        (.var "a"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "fr") (.binop .band .ullong (.load (.int .ullong)
        (.var "hi")) (.intConst .ullong 281474976710655)))) <|
    .seq (.expr (.assign (.int .int) (.var "ex") (.binop .band .int (.cast (.int .ullong) (.int
        .int) (.binop .shr .ullong (.load (.int .ullong) (.var "hi")) (.intConst .int 48)))
        (.intConst .int 32767)))) <|
    .seq (.expr (.assign (.int .uint) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
        .ne (.load (.pointer {} (.int .uint)) (.var "neg")) (.nullPtr (.pointer {} (.int .uint)))))
        (.load (.pointer {} (.int .uint)) (.var "neg")))) (.cast (.int .ullong) (.int .uint)
        (.binop .shr .ullong (.load (.int .ullong) (.var "hi")) (.intConst .int 63))))) <|
    .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
        (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "mh")) (.nullPtr (.pointer {} (.int
        .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "mh")))) (.load (.int .ullong) (.var
        "fr")))) <|
    .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
        (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "ml")) (.nullPtr (.pointer {} (.int
        .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "ml")))) (.load (.int .ullong) (.var
        "lo")))) <|
    .seq (.expr (.assign (.int .int) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
        .ne (.load (.pointer {} (.int .int)) (.var "e")) (.nullPtr (.pointer {} (.int .int)))))
        (.load (.pointer {} (.int .int)) (.var "e")))) (.unop .neg .int (.intConst .int 16494)))) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "ex")) (.intConst .int 32767))
       (.return (some (.cond (.binop .bor .ullong (.load (.int .ullong) (.var "fr")) (.load (.int
           .ullong) (.var "lo"))) (.intConst .int 2) (.intConst .int 1))))
       (.skip)) <|
    .seq (.ite (.cmp .ne .int (.load (.int .int) (.var "ex")) (.intConst .int 0))
       (.seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
           (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "mh")) (.nullPtr (.pointer {}
           (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "mh")))) (.binop .bor
           .ullong (.load (.int .ullong) (.var "fr")) (.binop .shl .ullong (.intConst .ullong 1)
           (.intConst .int 48))))) <|
        .expr (.assign (.int .int) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
            .ne (.load (.pointer {} (.int .int)) (.var "e")) (.nullPtr (.pointer {} (.int .int)))))
            (.load (.pointer {} (.int .int)) (.var "e")))) (.binop .sub .int (.load (.int .int)
            (.var "ex")) (.intConst .int 16495))))
       (.skip)) <|
    .return (some (.intConst .int 0))

/-- `__safecc_fp_shlq`. -/
def shlq : FunDef where
  name := "__safecc_fp_shlq"
  ret := .void
  params := [("h", (.pointer {} (.int .ullong))), ("l", (.pointer {} (.int .ullong))), ("n", (.int
      .int))]
  body := .block [] <|
    .ite (.cmp .ge .int (.load (.int .int) (.var "n")) (.intConst .int 64))
      (.seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
          (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {} (.int
          .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "h")))) (.binop .shl .ullong
          (.load (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne
          (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {} (.int .ullong)))))
          (.load (.pointer {} (.int .ullong)) (.var "l"))))) (.binop .sub .int (.load (.int .int)
          (.var "n")) (.intConst .int 64))))) <|
       .expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
           .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {} (.int
           .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l")))) (.cast (.int .int) (.int
           .ullong) (.intConst .int 0))))
      (.ite (.cmp .gt .int (.load (.int .int) (.var "n")) (.intConst .int 0))
         (.seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
             (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {}
             (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "h")))) (.binop .bor
             .ullong (.binop .shl .ullong (.load (.int .ullong) (.deref (.comma (.binop .div .int
             (.intConst .int 1) (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "h"))
             (.nullPtr (.pointer {} (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var
             "h"))))) (.load (.int .int) (.var "n"))) (.binop .shr .ullong (.load (.int .ullong)
             (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load (.pointer {}
             (.int .ullong)) (.var "l")) (.nullPtr (.pointer {} (.int .ullong))))) (.load (.pointer
             {} (.int .ullong)) (.var "l"))))) (.binop .sub .int (.intConst .int 64) (.load (.int
             .int) (.var "n"))))))) <|
          .expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
              (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {}
              (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l")))) (.binop .shl
              .ullong (.load (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
              (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {}
              (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l"))))) (.load (.int
              .int) (.var "n")))))
         (.skip))

/-- `__safecc_fp_shrq`. -/
def shrq : FunDef where
  name := "__safecc_fp_shrq"
  ret := (.int .int)
  params := [("h", (.pointer {} (.int .ullong))), ("l", (.pointer {} (.int .ullong))), ("n", (.int
      .int))]
  body := .block [("st", (.int .int))] <|
    .seq (.expr (.assign (.int .int) (.var "st") (.intConst .int 0))) <|
    .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "n")) (.intConst .int 128))
       (.seq (.expr (.assign (.int .int) (.var "st") (.cmp .ne .ullong (.binop .bor .ullong (.load
           (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load
           (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {} (.int .ullong)))))
           (.load (.pointer {} (.int .ullong)) (.var "h"))))) (.load (.int .ullong) (.deref (.comma
           (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load (.pointer {} (.int .ullong))
           (.var "l")) (.nullPtr (.pointer {} (.int .ullong))))) (.load (.pointer {} (.int
           .ullong)) (.var "l")))))) (.cast (.int .int) (.int .ullong) (.intConst .int 0))))) <|
        .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
            (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {}
            (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "h")))) (.cast (.int .int)
            (.int .ullong) (.intConst .int 0)))) <|
        .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
            (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {}
            (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l")))) (.cast (.int .int)
            (.int .ullong) (.intConst .int 0)))) <|
        .return (some (.load (.int .int) (.var "st"))))
       (.skip)) <|
    .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "n")) (.intConst .int 64))
       (.seq (.expr (.assign (.int .int) (.var "st") (.cmp .ne .ullong (.load (.int .ullong)
           (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load (.pointer {}
           (.int .ullong)) (.var "l")) (.nullPtr (.pointer {} (.int .ullong))))) (.load (.pointer
           {} (.int .ullong)) (.var "l"))))) (.cast (.int .int) (.int .ullong) (.intConst .int
           0))))) <|
        .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
            (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {}
            (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l")))) (.load (.int
            .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load
            (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {} (.int .ullong)))))
            (.load (.pointer {} (.int .ullong)) (.var "h"))))))) <|
        .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
            (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {}
            (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "h")))) (.cast (.int .int)
            (.int .ullong) (.intConst .int 0)))) <|
        .expr (.assignOp .int .sub .int false (.var "n") (.intConst .int 64)))
       (.skip)) <|
    .seq (.ite (.cmp .gt .int (.load (.int .int) (.var "n")) (.intConst .int 0))
       (.seq (.expr (.assignOp .int .bor .int false (.var "st") (.cmp .ne .ullong (.binop .band
           .ullong (.load (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
           (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {}
           (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l"))))) (.binop .sub
           .ullong (.binop .shl .ullong (.intConst .ullong 1) (.load (.int .int) (.var "n")))
           (.cast (.int .int) (.int .ullong) (.intConst .int 1)))) (.cast (.int .int) (.int
           .ullong) (.intConst .int 0))))) <|
        .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
            (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l")) (.nullPtr (.pointer {}
            (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "l")))) (.binop .bor
            .ullong (.binop .shr .ullong (.load (.int .ullong) (.deref (.comma (.binop .div .int
            (.intConst .int 1) (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "l"))
            (.nullPtr (.pointer {} (.int .ullong))))) (.load (.pointer {} (.int .ullong)) (.var
            "l"))))) (.load (.int .int) (.var "n"))) (.binop .shl .ullong (.load (.int .ullong)
            (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load (.pointer {}
            (.int .ullong)) (.var "h")) (.nullPtr (.pointer {} (.int .ullong))))) (.load (.pointer
            {} (.int .ullong)) (.var "h"))))) (.binop .sub .int (.intConst .int 64) (.load (.int
            .int) (.var "n"))))))) <|
        .expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp
            .ne (.load (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {} (.int
            .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "h")))) (.binop .shr .ullong
            (.load (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne
            (.load (.pointer {} (.int .ullong)) (.var "h")) (.nullPtr (.pointer {} (.int
            .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "h"))))) (.load (.int .int)
            (.var "n")))))
       (.skip)) <|
    .return (some (.load (.int .int) (.var "st")))

/-- `__safecc_fp_lenq`. -/
def lenq : FunDef where
  name := "__safecc_fp_lenq"
  ret := (.int .int)
  params := [("h", (.int .ullong)), ("l", (.int .ullong))]
  body := .block [] <|
    .return (some (.cond (.load (.int .ullong) (.var "h")) (.binop .add .int (.intConst .int 64)
        (.call (.function (.int .int) [(.int .ullong)] false) (.funcAddr "__safecc_fp_len") [(.load
        (.int .ullong) (.var "h"))])) (.call (.function (.int .int) [(.int .ullong)] false)
        (.funcAddr "__safecc_fp_len") [(.load (.int .ullong) (.var "l"))])))

/-- `__safecc_fp_roundq`. -/
def roundq : FunDef where
  name := "__safecc_fp_roundq"
  ret := (.composite .struct ".ld")
  params := [("neg", (.int .uint)), ("mh", (.int .ullong)), ("ml", (.int .ullong)), ("e", (.int
      .int))]
  body := .block [("lead", (.int .int)), ("top", (.int .int)), ("q", (.int .int)), ("st", (.int
      .int)), ("g", (.int .int)), ("sign", (.int .ullong)), ("inf", (.int .ullong))] <|
    .seq (.uninit "lead" (.int .int)) <|
    .seq (.uninit "top" (.int .int)) <|
    .seq (.uninit "q" (.int .int)) <|
    .seq (.uninit "st" (.int .int)) <|
    .seq (.uninit "g" (.int .int)) <|
    .seq (.expr (.assign (.int .ullong) (.var "sign") (.binop .shl .ullong (.cast (.int .uint)
        (.int .ullong) (.load (.int .uint) (.var "neg"))) (.intConst .int 63)))) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.intConst .ullong 32767)
        (.intConst .int 48)))) <|
    .seq (.ite (.cmp .eq .ullong (.binop .bor .ullong (.load (.int .ullong) (.var "mh")) (.load
        (.int .ullong) (.var "ml"))) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.load (.int .ullong) (.var "sign"))])))
       (.skip)) <|
    .seq (.expr (.assign (.int .int) (.var "lead") (.binop .sub .int (.binop .add .int (.load (.int
        .int) (.var "e")) (.call (.function (.int .int) [(.int .ullong), (.int .ullong)] false)
        (.funcAddr "__safecc_fp_lenq") [(.load (.int .ullong) (.var "mh")), (.load (.int .ullong)
        (.var "ml"))])) (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .int) (.var "top") (.cond (.cmp .gt .int (.load (.int .int) (.var
        "lead")) (.unop .neg .int (.intConst .int 16382))) (.load (.int .int) (.var "lead")) (.unop
        .neg .int (.intConst .int 16382))))) <|
    .seq (.expr (.assign (.int .int) (.var "q") (.binop .sub .int (.load (.int .int) (.var "top"))
        (.intConst .int 112)))) <|
    .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var "q")))
       (.expr (.call (.function .void [(.pointer {} (.int .ullong)), (.pointer {} (.int .ullong)),
           (.int .int)] false) (.funcAddr "__safecc_fp_shlq") [(.addrOf (.var "mh")), (.addrOf
           (.var "ml")), (.binop .sub .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var
           "q")))]))
       (.seq (.expr (.assign (.int .int) (.var "st") (.call (.function (.int .int) [(.pointer {}
           (.int .ullong)), (.pointer {} (.int .ullong)), (.int .int)] false) (.funcAddr
           "__safecc_fp_shrq") [(.addrOf (.var "mh")), (.addrOf (.var "ml")), (.binop .sub .int
           (.binop .sub .int (.load (.int .int) (.var "q")) (.load (.int .int) (.var "e")))
           (.intConst .int 1))]))) <|
        .seq (.expr (.assign (.int .int) (.var "g") (.cast (.int .ullong) (.int .int) (.binop .band
            .ullong (.load (.int .ullong) (.var "ml")) (.cast (.int .int) (.int .ullong) (.intConst
            .int 1)))))) <|
        .seq (.expr (.call (.function (.int .int) [(.pointer {} (.int .ullong)), (.pointer {} (.int
            .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shrq") [(.addrOf (.var "mh")),
            (.addrOf (.var "ml")), (.intConst .int 1)])) <|
        .ite (.logAnd (.load (.int .int) (.var "g")) (.logOr (.load (.int .int) (.var "st"))
            (.binop .band .ullong (.load (.int .ullong) (.var "ml")) (.cast (.int .int) (.int
            .ullong) (.intConst .int 1)))))
          (.seq (.expr (.assignOp .ullong .add .ullong true (.var "ml") (.cast (.int .int) (.int
              .ullong) (.intConst .int 1)))) <|
           .ite (.cmp .eq .ullong (.load (.int .ullong) (.var "ml")) (.cast (.int .int) (.int
               .ullong) (.intConst .int 0)))
             (.expr (.assignOp .ullong .add .ullong true (.var "mh") (.cast (.int .int) (.int
                 .ullong) (.intConst .int 1))))
             (.skip))
          (.skip))) <|
    .seq (.ite (.cmp .ge .int (.binop .add .int (.load (.int .int) (.var "top")) (.intConst .int
        16382)) (.intConst .int 32767))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load (.int
           .ullong) (.var "inf")))])))
       (.skip)) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "mh") (.binop .shl .ullong (.cast (.int
        .int) (.int .ullong) (.binop .add .int (.load (.int .int) (.var "top")) (.intConst .int
        16382))) (.intConst .int 48)))) <|
    .return (some (.cond (.cmp .ge .ullong (.load (.int .ullong) (.var "mh")) (.load (.int .ullong)
        (.var "inf"))) (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int
        .ullong)] false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong)
        (.intConst .int 0)), (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load (.int
        .ullong) (.var "inf")))]) (.call (.function (.composite .struct ".ld") [(.int .ullong),
        (.int .ullong)] false) (.funcAddr "__safecc_fp_mk128") [(.load (.int .ullong) (.var "ml")),
        (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.load (.int .ullong) (.var
        "mh")))])))

/-- `__safecc_fp_neg128`. -/
def neg128 : FunDef where
  name := "__safecc_fp_neg128"
  ret := (.composite .struct ".ld")
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
        false) (.funcAddr "__safecc_fp_mk128") [(.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_lo128") [(.load (.composite .struct ".ld")
        (.var "a"))]), (.binop .bxor .ullong (.call (.function (.int .ullong) [(.composite .struct
        ".ld")] false) (.funcAddr "__safecc_fp_hi128") [(.load (.composite .struct ".ld") (.var
        "a"))]) (.binop .shl .ullong (.intConst .ullong 1) (.intConst .int 63)))]))

/-- `__safecc_fp_add128`. -/
def add128 : FunDef where
  name := "__safecc_fp_add128"
  ret := (.composite .struct ".ld")
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("w", (.int .uint)), ("mh", (.int
      .ullong)), ("ml", (.int .ullong)), ("nh", (.int .ullong)), ("nl", (.int .ullong)), ("x",
      (.int .ullong)), ("e", (.int .int)), ("k", (.int .int)), ("d", (.int .int)), ("ca", (.int
      .int)), ("cb", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "w" (.int .uint)) <|
    .seq (.uninit "mh" (.int .ullong)) <|
    .seq (.uninit "ml" (.int .ullong)) <|
    .seq (.uninit "nh" (.int .ullong)) <|
    .seq (.uninit "nl" (.int .ullong)) <|
    .seq (.uninit "x" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "k" (.int .int)) <|
    .seq (.uninit "d" (.int .int)) <|
    .seq (.expr (.assign (.int .int) (.var "ca") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "a")), (.addrOf (.var "s")), (.addrOf (.var "mh")),
        (.addrOf (.var "ml")), (.addrOf (.var "e"))]))) <|
    .seq (.expr (.assign (.int .int) (.var "cb") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "b")), (.addrOf (.var "t")), (.addrOf (.var "nh")),
        (.addrOf (.var "nl")), (.addrOf (.var "k"))]))) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 2)) (.cmp .eq
        .int (.load (.int .int) (.var "cb")) (.intConst .int 2)))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))])))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 1))
       (.return (some (.cond (.logAnd (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst
           .int 1)) (.cmp .ne .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var
           "t")))) (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))]) (.load
           (.composite .struct ".ld") (.var "a")))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 1))
       (.return (some (.load (.composite .struct ".ld") (.var "b"))))
       (.skip)) <|
    .seq (.ite (.cmp .lt .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var "k")))
       (.seq (.expr (.assign (.int .ullong) (.var "x") (.load (.int .ullong) (.var "mh")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "mh") (.load (.int .ullong) (.var "nh")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "nh") (.load (.int .ullong) (.var "x")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "x") (.load (.int .ullong) (.var "ml")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "ml") (.load (.int .ullong) (.var "nl")))) <|
        .seq (.expr (.assign (.int .ullong) (.var "nl") (.load (.int .ullong) (.var "x")))) <|
        .seq (.expr (.assign (.int .int) (.var "d") (.load (.int .int) (.var "e")))) <|
        .seq (.expr (.assign (.int .int) (.var "e") (.load (.int .int) (.var "k")))) <|
        .seq (.expr (.assign (.int .int) (.var "k") (.load (.int .int) (.var "d")))) <|
        .seq (.expr (.assign (.int .uint) (.var "w") (.load (.int .uint) (.var "s")))) <|
        .seq (.expr (.assign (.int .uint) (.var "s") (.load (.int .uint) (.var "t")))) <|
        .expr (.assign (.int .uint) (.var "t") (.load (.int .uint) (.var "w"))))
       (.skip)) <|
    .seq (.expr (.call (.function .void [(.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shlq") [(.addrOf (.var "mh")),
        (.addrOf (.var "ml")), (.intConst .int 3)])) <|
    .seq (.expr (.call (.function .void [(.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shlq") [(.addrOf (.var "nh")),
        (.addrOf (.var "nl")), (.intConst .int 3)])) <|
    .seq (.ite (.logAnd (.cmp .gt .int (.load (.int .int) (.var "e")) (.load (.int .int) (.var
        "k"))) (.call (.function (.int .int) [(.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shrq") [(.addrOf (.var "nh")),
        (.addrOf (.var "nl")), (.binop .sub .int (.load (.int .int) (.var "e")) (.load (.int .int)
        (.var "k")))]))
       (.expr (.assignOp .ullong .bor .ullong false (.var "nl") (.cast (.int .int) (.int .ullong)
           (.intConst .int 1))))
       (.skip)) <|
    .seq (.expr (.assignOp .int .sub .int false (.var "e") (.intConst .int 3))) <|
    .seq (.ite (.cmp .eq .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t")))
       (.seq (.expr (.assignOp .ullong .add .ullong false (.var "ml") (.load (.int .ullong) (.var
           "nl")))) <|
        .seq (.expr (.assignOp .ullong .add .ullong false (.var "mh") (.binop .add .ullong (.load
            (.int .ullong) (.var "nh")) (.cast (.int .int) (.int .ullong) (.cmp .lt .ullong (.load
            (.int .ullong) (.var "ml")) (.load (.int .ullong) (.var "nl"))))))) <|
        .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong),
            (.int .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.load (.int
            .uint) (.var "s")), (.load (.int .ullong) (.var "mh")), (.load (.int .ullong) (.var
            "ml")), (.load (.int .int) (.var "e"))])))
       (.skip)) <|
    .seq (.ite (.logOr (.cmp .gt .ullong (.load (.int .ullong) (.var "mh")) (.load (.int .ullong)
        (.var "nh"))) (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var "mh")) (.load (.int
        .ullong) (.var "nh"))) (.cmp .gt .ullong (.load (.int .ullong) (.var "ml")) (.load (.int
        .ullong) (.var "nl")))))
       (.seq (.expr (.assignOp .ullong .sub .ullong false (.var "mh") (.binop .add .ullong (.load
           (.int .ullong) (.var "nh")) (.cast (.int .int) (.int .ullong) (.cmp .lt .ullong (.load
           (.int .ullong) (.var "ml")) (.load (.int .ullong) (.var "nl"))))))) <|
        .seq (.expr (.assignOp .ullong .sub .ullong false (.var "ml") (.load (.int .ullong) (.var
            "nl")))) <|
        .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong),
            (.int .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.load (.int
            .uint) (.var "s")), (.load (.int .ullong) (.var "mh")), (.load (.int .ullong) (.var
            "ml")), (.load (.int .int) (.var "e"))])))
       (.skip)) <|
    .seq (.ite (.logOr (.cmp .lt .ullong (.load (.int .ullong) (.var "mh")) (.load (.int .ullong)
        (.var "nh"))) (.cmp .lt .ullong (.load (.int .ullong) (.var "ml")) (.load (.int .ullong)
        (.var "nl"))))
       (.seq (.expr (.assignOp .ullong .sub .ullong false (.var "nh") (.binop .add .ullong (.load
           (.int .ullong) (.var "mh")) (.cast (.int .int) (.int .ullong) (.cmp .lt .ullong (.load
           (.int .ullong) (.var "nl")) (.load (.int .ullong) (.var "ml"))))))) <|
        .seq (.expr (.assignOp .ullong .sub .ullong false (.var "nl") (.load (.int .ullong) (.var
            "ml")))) <|
        .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong),
            (.int .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.load (.int
            .uint) (.var "t")), (.load (.int .ullong) (.var "nh")), (.load (.int .ullong) (.var
            "nl")), (.load (.int .int) (.var "e"))])))
       (.skip)) <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
        false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst .int
        0)), (.cast (.int .int) (.int .ullong) (.intConst .int 0))]))

/-- `__safecc_fp_sub128`. -/
def sub128 : FunDef where
  name := "__safecc_fp_sub128"
  ret := (.composite .struct ".ld")
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.call (.function (.composite .struct ".ld") [(.composite .struct ".ld"),
        (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_add128") [(.load (.composite
        .struct ".ld") (.var "a")), (.call (.function (.composite .struct ".ld") [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_neg128") [(.load (.composite .struct ".ld")
        (.var "b"))])]))

/-- `__safecc_fp_mulw`. -/
def mulw : FunDef where
  name := "__safecc_fp_mulw"
  ret := (.int .ullong)
  params := [("a", (.int .ullong)), ("b", (.int .ullong)), ("hi", (.pointer {} (.int .ullong)))]
  body := .block [("p0", (.int .ullong)), ("p1", (.int .ullong)), ("p2", (.int .ullong)), ("p3",
      (.int .ullong)), ("mid", (.int .ullong))] <|
    .seq (.expr (.assign (.int .ullong) (.var "p0") (.binop .mul .ullong (.binop .band .ullong
        (.load (.int .ullong) (.var "a")) (.intConst .ullong 4294967295)) (.binop .band .ullong
        (.load (.int .ullong) (.var "b")) (.intConst .ullong 4294967295))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p1") (.binop .mul .ullong (.binop .band .ullong
        (.load (.int .ullong) (.var "a")) (.intConst .ullong 4294967295)) (.binop .shr .ullong
        (.load (.int .ullong) (.var "b")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p2") (.binop .mul .ullong (.binop .shr .ullong
        (.load (.int .ullong) (.var "a")) (.intConst .int 32)) (.binop .band .ullong (.load (.int
        .ullong) (.var "b")) (.intConst .ullong 4294967295))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "p3") (.binop .mul .ullong (.binop .shr .ullong
        (.load (.int .ullong) (.var "a")) (.intConst .int 32)) (.binop .shr .ullong (.load (.int
        .ullong) (.var "b")) (.intConst .int 32))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "mid") (.binop .add .ullong (.binop .add .ullong
        (.binop .shr .ullong (.load (.int .ullong) (.var "p0")) (.intConst .int 32)) (.binop .band
        .ullong (.load (.int .ullong) (.var "p1")) (.intConst .ullong 4294967295))) (.binop .band
        .ullong (.load (.int .ullong) (.var "p2")) (.intConst .ullong 4294967295))))) <|
    .seq (.expr (.assign (.int .ullong) (.deref (.comma (.binop .div .int (.intConst .int 1)
        (.ptrCmp .ne (.load (.pointer {} (.int .ullong)) (.var "hi")) (.nullPtr (.pointer {} (.int
        .ullong))))) (.load (.pointer {} (.int .ullong)) (.var "hi")))) (.binop .add .ullong
        (.binop .add .ullong (.binop .add .ullong (.load (.int .ullong) (.var "p3")) (.binop .shr
        .ullong (.load (.int .ullong) (.var "p1")) (.intConst .int 32))) (.binop .shr .ullong
        (.load (.int .ullong) (.var "p2")) (.intConst .int 32))) (.binop .shr .ullong (.load (.int
        .ullong) (.var "mid")) (.intConst .int 32))))) <|
    .return (some (.binop .bor .ullong (.binop .band .ullong (.load (.int .ullong) (.var "p0"))
        (.intConst .ullong 4294967295)) (.binop .shl .ullong (.load (.int .ullong) (.var "mid"))
        (.intConst .int 32))))

/-- `__safecc_fp_mul128`. -/
def mul128 : FunDef where
  name := "__safecc_fp_mul128"
  ret := (.composite .struct ".ld")
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("mh", (.int .ullong)), ("ml", (.int
      .ullong)), ("nh", (.int .ullong)), ("nl", (.int .ullong)), ("w0", (.int .ullong)), ("w1",
      (.int .ullong)), ("w2", (.int .ullong)), ("w3", (.int .ullong)), ("x", (.int .ullong)), ("y",
      (.int .ullong)), ("sign", (.int .ullong)), ("e", (.int .int)), ("k", (.int .int)), ("l",
      (.int .int)), ("st", (.int .int)), ("ca", (.int .int)), ("cb", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "mh" (.int .ullong)) <|
    .seq (.uninit "ml" (.int .ullong)) <|
    .seq (.uninit "nh" (.int .ullong)) <|
    .seq (.uninit "nl" (.int .ullong)) <|
    .seq (.uninit "w0" (.int .ullong)) <|
    .seq (.uninit "w1" (.int .ullong)) <|
    .seq (.uninit "w2" (.int .ullong)) <|
    .seq (.uninit "w3" (.int .ullong)) <|
    .seq (.uninit "x" (.int .ullong)) <|
    .seq (.uninit "y" (.int .ullong)) <|
    .seq (.uninit "sign" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "k" (.int .int)) <|
    .seq (.uninit "l" (.int .int)) <|
    .seq (.expr (.assign (.int .int) (.var "st") (.intConst .int 0))) <|
    .seq (.expr (.assign (.int .int) (.var "ca") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "a")), (.addrOf (.var "s")), (.addrOf (.var "mh")),
        (.addrOf (.var "ml")), (.addrOf (.var "e"))]))) <|
    .seq (.expr (.assign (.int .int) (.var "cb") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "b")), (.addrOf (.var "t")), (.addrOf (.var "nh")),
        (.addrOf (.var "nl")), (.addrOf (.var "k"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "sign") (.binop .shl .ullong (.cast (.int .uint)
        (.int .ullong) (.binop .bxor .uint (.load (.int .uint) (.var "s")) (.load (.int .uint)
        (.var "t")))) (.intConst .int 63)))) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 2)) (.cmp .eq
        .int (.load (.int .int) (.var "cb")) (.intConst .int 2)))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))])))
       (.skip)) <|
    .seq (.ite (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 1)) (.cmp .eq
        .int (.load (.int .int) (.var "cb")) (.intConst .int 1)))
       (.return (some (.cond (.logOr (.logAnd (.cmp .eq .int (.load (.int .int) (.var "ca"))
           (.intConst .int 0)) (.cmp .eq .ullong (.binop .bor .ullong (.load (.int .ullong) (.var
           "mh")) (.load (.int .ullong) (.var "ml"))) (.cast (.int .int) (.int .ullong) (.intConst
           .int 0)))) (.logAnd (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 0))
           (.cmp .eq .ullong (.binop .bor .ullong (.load (.int .ullong) (.var "nh")) (.load (.int
           .ullong) (.var "nl"))) (.cast (.int .int) (.int .ullong) (.intConst .int 0))))) (.call
           (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)] false) (.funcAddr
           "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst .int 0)), (.binop
           .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))]) (.call (.function
           (.composite .struct ".ld") [(.int .ullong), (.int .ullong)] false) (.funcAddr
           "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst .int 0)), (.binop
           .bor .ullong (.load (.int .ullong) (.var "sign")) (.binop .shl .ullong (.intConst
           .ullong 32767) (.intConst .int 48)))]))))
       (.skip)) <|
    .seq (.expr (.assign (.int .ullong) (.var "w0") (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.pointer {} (.int .ullong))] false) (.funcAddr
        "__safecc_fp_mulw") [(.load (.int .ullong) (.var "ml")), (.load (.int .ullong) (.var
        "nl")), (.addrOf (.var "w1"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "x") (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.pointer {} (.int .ullong))] false) (.funcAddr
        "__safecc_fp_mulw") [(.load (.int .ullong) (.var "ml")), (.load (.int .ullong) (.var
        "nh")), (.addrOf (.var "y"))]))) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "w1") (.load (.int .ullong) (.var
        "x")))) <|
    .seq (.expr (.assign (.int .ullong) (.var "w2") (.binop .add .ullong (.load (.int .ullong)
        (.var "y")) (.cast (.int .int) (.int .ullong) (.cmp .lt .ullong (.load (.int .ullong) (.var
        "w1")) (.load (.int .ullong) (.var "x"))))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "x") (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.pointer {} (.int .ullong))] false) (.funcAddr
        "__safecc_fp_mulw") [(.load (.int .ullong) (.var "mh")), (.load (.int .ullong) (.var
        "nl")), (.addrOf (.var "y"))]))) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "w1") (.load (.int .ullong) (.var
        "x")))) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "w2") (.binop .add .ullong (.load (.int
        .ullong) (.var "y")) (.cast (.int .int) (.int .ullong) (.cmp .lt .ullong (.load (.int
        .ullong) (.var "w1")) (.load (.int .ullong) (.var "x"))))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "x") (.call (.function (.int .ullong) [(.int
        .ullong), (.int .ullong), (.pointer {} (.int .ullong))] false) (.funcAddr
        "__safecc_fp_mulw") [(.load (.int .ullong) (.var "mh")), (.load (.int .ullong) (.var
        "nh")), (.addrOf (.var "y"))]))) <|
    .seq (.expr (.assignOp .ullong .add .ullong false (.var "w2") (.load (.int .ullong) (.var
        "x")))) <|
    .seq (.expr (.assign (.int .ullong) (.var "w3") (.binop .add .ullong (.load (.int .ullong)
        (.var "y")) (.cast (.int .int) (.int .ullong) (.cmp .lt .ullong (.load (.int .ullong) (.var
        "w2")) (.load (.int .ullong) (.var "x"))))))) <|
    .seq (.expr (.assignOp .int .add .int false (.var "e") (.load (.int .int) (.var "k")))) <|
    .seq (.ite (.binop .bor .ullong (.load (.int .ullong) (.var "w2")) (.load (.int .ullong) (.var
        "w3")))
       (.seq (.expr (.assign (.int .int) (.var "l") (.call (.function (.int .int) [(.int .ullong),
           (.int .ullong)] false) (.funcAddr "__safecc_fp_lenq") [(.load (.int .ullong) (.var
           "w3")), (.load (.int .ullong) (.var "w2"))]))) <|
        .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "l")) (.intConst .int 64))
           (.seq (.expr (.assign (.int .int) (.var "st") (.cmp .ne .ullong (.load (.int .ullong)
               (.var "w0")) (.cast (.int .int) (.int .ullong) (.intConst .int 0))))) <|
            .seq (.expr (.assign (.int .ullong) (.var "w0") (.load (.int .ullong) (.var "w1")))) <|
            .seq (.expr (.assign (.int .ullong) (.var "w1") (.load (.int .ullong) (.var "w2")))) <|
            .seq (.expr (.assign (.int .ullong) (.var "w2") (.load (.int .ullong) (.var "w3")))) <|
            .seq (.expr (.assignOp .int .sub .int false (.var "l") (.intConst .int 64))) <|
            .expr (.assignOp .int .add .int false (.var "e") (.intConst .int 64)))
           (.skip)) <|
        .seq (.ite (.cmp .gt .int (.load (.int .int) (.var "l")) (.intConst .int 0))
           (.seq (.expr (.assignOp .int .bor .int false (.var "st") (.cmp .ne .ullong (.binop .band
               .ullong (.load (.int .ullong) (.var "w0")) (.binop .sub .ullong (.binop .shl .ullong
               (.intConst .ullong 1) (.load (.int .int) (.var "l"))) (.cast (.int .int) (.int
               .ullong) (.intConst .int 1)))) (.cast (.int .int) (.int .ullong) (.intConst .int
               0))))) <|
            .seq (.expr (.assign (.int .ullong) (.var "w0") (.binop .bor .ullong (.binop .shr
                .ullong (.load (.int .ullong) (.var "w0")) (.load (.int .int) (.var "l"))) (.binop
                .shl .ullong (.load (.int .ullong) (.var "w1")) (.binop .sub .int (.intConst .int
                64) (.load (.int .int) (.var "l"))))))) <|
            .seq (.expr (.assign (.int .ullong) (.var "w1") (.binop .bor .ullong (.binop .shr
                .ullong (.load (.int .ullong) (.var "w1")) (.load (.int .int) (.var "l"))) (.binop
                .shl .ullong (.load (.int .ullong) (.var "w2")) (.binop .sub .int (.intConst .int
                64) (.load (.int .int) (.var "l"))))))) <|
            .expr (.assignOp .int .add .int false (.var "e") (.load (.int .int) (.var "l"))))
           (.skip)) <|
        .expr (.assignOp .ullong .bor .ullong false (.var "w0") (.cast (.int .int) (.int .ullong)
            (.load (.int .int) (.var "st")))))
       (.skip)) <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong), (.int
        .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.binop .bxor .uint (.load
        (.int .uint) (.var "s")) (.load (.int .uint) (.var "t"))), (.load (.int .ullong) (.var
        "w1")), (.load (.int .ullong) (.var "w0")), (.load (.int .int) (.var "e"))]))

/-- `__safecc_fp_div128`. -/
def div128 : FunDef where
  name := "__safecc_fp_div128"
  ret := (.composite .struct ".ld")
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [("s", (.int .uint)), ("t", (.int .uint)), ("mh", (.int .ullong)), ("ml", (.int
      .ullong)), ("nh", (.int .ullong)), ("nl", (.int .ullong)), ("qh", (.int .ullong)), ("ql",
      (.int .ullong)), ("sign", (.int .ullong)), ("e", (.int .int)), ("k", (.int .int)), ("i",
      (.int .int)), ("l", (.int .int)), ("ca", (.int .int)), ("cb", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "t" (.int .uint)) <|
    .seq (.uninit "mh" (.int .ullong)) <|
    .seq (.uninit "ml" (.int .ullong)) <|
    .seq (.uninit "nh" (.int .ullong)) <|
    .seq (.uninit "nl" (.int .ullong)) <|
    .seq (.expr (.assign (.int .ullong) (.var "qh") (.cast (.int .int) (.int .ullong) (.intConst
        .int 0)))) <|
    .seq (.expr (.assign (.int .ullong) (.var "ql") (.cast (.int .int) (.int .ullong) (.intConst
        .int 0)))) <|
    .seq (.uninit "sign" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "k" (.int .int)) <|
    .seq (.uninit "i" (.int .int)) <|
    .seq (.uninit "l" (.int .int)) <|
    .seq (.expr (.assign (.int .int) (.var "ca") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "a")), (.addrOf (.var "s")), (.addrOf (.var "mh")),
        (.addrOf (.var "ml")), (.addrOf (.var "e"))]))) <|
    .seq (.expr (.assign (.int .int) (.var "cb") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "b")), (.addrOf (.var "t")), (.addrOf (.var "nh")),
        (.addrOf (.var "nl")), (.addrOf (.var "k"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "sign") (.binop .shl .ullong (.cast (.int .uint)
        (.int .ullong) (.binop .bxor .uint (.load (.int .uint) (.var "s")) (.load (.int .uint)
        (.var "t")))) (.intConst .int 63)))) <|
    .seq (.ite (.logOr (.logOr (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 2))
        (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 2))) (.logAnd (.cmp .eq .int
        (.load (.int .int) (.var "ca")) (.intConst .int 1)) (.cmp .eq .int (.load (.int .int) (.var
        "cb")) (.intConst .int 1))))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))])))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "ca")) (.intConst .int 1))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .bor .ullong (.load (.int .ullong) (.var "sign")) (.binop .shl .ullong
           (.intConst .ullong 32767) (.intConst .int 48)))])))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "cb")) (.intConst .int 1))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.load (.int .ullong) (.var "sign"))])))
       (.skip)) <|
    .seq (.ite (.cmp .eq .ullong (.binop .bor .ullong (.load (.int .ullong) (.var "nh")) (.load
        (.int .ullong) (.var "nl"))) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))
       (.return (some (.cond (.cmp .eq .ullong (.binop .bor .ullong (.load (.int .ullong) (.var
           "mh")) (.load (.int .ullong) (.var "ml"))) (.cast (.int .int) (.int .ullong) (.intConst
           .int 0))) (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))]) (.call
           (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)] false) (.funcAddr
           "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst .int 0)), (.binop
           .bor .ullong (.load (.int .ullong) (.var "sign")) (.binop .shl .ullong (.intConst
           .ullong 32767) (.intConst .int 48)))]))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .ullong (.binop .bor .ullong (.load (.int .ullong) (.var "mh")) (.load
        (.int .ullong) (.var "ml"))) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.load (.int .ullong) (.var "sign"))])))
       (.skip)) <|
    .seq (.expr (.assign (.int .int) (.var "l") (.binop .sub .int (.intConst .int 127) (.call
        (.function (.int .int) [(.int .ullong), (.int .ullong)] false) (.funcAddr
        "__safecc_fp_lenq") [(.load (.int .ullong) (.var "mh")), (.load (.int .ullong) (.var
        "ml"))])))) <|
    .seq (.expr (.call (.function .void [(.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shlq") [(.addrOf (.var "mh")),
        (.addrOf (.var "ml")), (.load (.int .int) (.var "l"))])) <|
    .seq (.expr (.assignOp .int .sub .int false (.var "e") (.load (.int .int) (.var "l")))) <|
    .seq (.expr (.assign (.int .int) (.var "l") (.binop .sub .int (.intConst .int 127) (.call
        (.function (.int .int) [(.int .ullong), (.int .ullong)] false) (.funcAddr
        "__safecc_fp_lenq") [(.load (.int .ullong) (.var "nh")), (.load (.int .ullong) (.var
        "nl"))])))) <|
    .seq (.expr (.call (.function .void [(.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shlq") [(.addrOf (.var "nh")),
        (.addrOf (.var "nl")), (.load (.int .int) (.var "l"))])) <|
    .seq (.expr (.assignOp .int .sub .int false (.var "k") (.load (.int .int) (.var "l")))) <|
    .seq (.seq (.expr (.assign (.int .int) (.var "i") (.intConst .int 0))) <|
     .for (some (.cmp .lt .int (.load (.int .int) (.var "i")) (.intConst .int 116))) (some
         (.assignOp .int .add .int true (.var "i") (.intConst .int 1)))
       (.seq (.expr (.assign (.int .ullong) (.var "qh") (.binop .bor .ullong (.binop .shl .ullong
           (.load (.int .ullong) (.var "qh")) (.intConst .int 1)) (.binop .shr .ullong (.load (.int
           .ullong) (.var "ql")) (.intConst .int 63))))) <|
        .seq (.expr (.assignOp .ullong .shl .ullong false (.var "ql") (.intConst .int 1))) <|
        .seq (.ite (.logOr (.cmp .gt .ullong (.load (.int .ullong) (.var "mh")) (.load (.int
            .ullong) (.var "nh"))) (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var "mh"))
            (.load (.int .ullong) (.var "nh"))) (.cmp .ge .ullong (.load (.int .ullong) (.var
            "ml")) (.load (.int .ullong) (.var "nl")))))
           (.seq (.expr (.assignOp .ullong .sub .ullong false (.var "mh") (.binop .add .ullong
               (.load (.int .ullong) (.var "nh")) (.cast (.int .int) (.int .ullong) (.cmp .lt
               .ullong (.load (.int .ullong) (.var "ml")) (.load (.int .ullong) (.var "nl"))))))) <|
            .seq (.expr (.assignOp .ullong .sub .ullong false (.var "ml") (.load (.int .ullong)
                (.var "nl")))) <|
            .expr (.assignOp .ullong .bor .ullong false (.var "ql") (.cast (.int .int) (.int
                .ullong) (.intConst .int 1))))
           (.skip)) <|
        .seq (.expr (.assign (.int .ullong) (.var "mh") (.binop .bor .ullong (.binop .shl .ullong
            (.load (.int .ullong) (.var "mh")) (.intConst .int 1)) (.binop .shr .ullong (.load
            (.int .ullong) (.var "ml")) (.intConst .int 63))))) <|
        .expr (.assignOp .ullong .shl .ullong false (.var "ml") (.intConst .int 1)))) <|
    .seq (.expr (.assign (.int .ullong) (.var "qh") (.binop .bor .ullong (.binop .shl .ullong
        (.load (.int .ullong) (.var "qh")) (.intConst .int 1)) (.binop .shr .ullong (.load (.int
        .ullong) (.var "ql")) (.intConst .int 63))))) <|
    .seq (.expr (.assign (.int .ullong) (.var "ql") (.binop .bor .ullong (.binop .shl .ullong
        (.load (.int .ullong) (.var "ql")) (.intConst .int 1)) (.cast (.int .int) (.int .ullong)
        (.cmp .ne .ullong (.binop .bor .ullong (.load (.int .ullong) (.var "mh")) (.load (.int
        .ullong) (.var "ml"))) (.cast (.int .int) (.int .ullong) (.intConst .int 0))))))) <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong), (.int
        .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.binop .bxor .uint (.load
        (.int .uint) (.var "s")) (.load (.int .uint) (.var "t"))), (.load (.int .ullong) (.var
        "qh")), (.load (.int .ullong) (.var "ql")), (.binop .sub .int (.binop .sub .int (.load
        (.int .int) (.var "e")) (.load (.int .int) (.var "k"))) (.intConst .int 116))]))

/-- `__safecc_fp_cmp128`. -/
def cmp128 : FunDef where
  name := "__safecc_fp_cmp128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [("al", (.int .ullong)), ("ah", (.int .ullong)), ("bl", (.int .ullong)), ("bh",
      (.int .ullong)), ("inf", (.int .ullong)), ("s", (.int .uint)), ("t", (.int .uint))] <|
    .seq (.expr (.assign (.int .ullong) (.var "al") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_lo128") [(.load (.composite .struct ".ld")
        (.var "a"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "ah") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_hi128") [(.load (.composite .struct ".ld")
        (.var "a"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "bl") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_lo128") [(.load (.composite .struct ".ld")
        (.var "b"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "bh") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_hi128") [(.load (.composite .struct ".ld")
        (.var "b"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.intConst .ullong 32767)
        (.intConst .int 48)))) <|
    .seq (.expr (.assign (.int .uint) (.var "s") (.cast (.int .ullong) (.int .uint) (.binop .shr
        .ullong (.load (.int .ullong) (.var "ah")) (.intConst .int 63))))) <|
    .seq (.expr (.assign (.int .uint) (.var "t") (.cast (.int .ullong) (.int .uint) (.binop .shr
        .ullong (.load (.int .ullong) (.var "bh")) (.intConst .int 63))))) <|
    .seq (.expr (.assignOp .ullong .band .ullong false (.var "ah") (.intConst .ullong
        9223372036854775807))) <|
    .seq (.expr (.assignOp .ullong .band .ullong false (.var "bh") (.intConst .ullong
        9223372036854775807))) <|
    .seq (.ite (.logOr (.logOr (.logOr (.cmp .gt .ullong (.load (.int .ullong) (.var "ah")) (.load
        (.int .ullong) (.var "inf"))) (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var "ah"))
        (.load (.int .ullong) (.var "inf"))) (.cmp .ne .ullong (.load (.int .ullong) (.var "al"))
        (.cast (.int .int) (.int .ullong) (.intConst .int 0))))) (.cmp .gt .ullong (.load (.int
        .ullong) (.var "bh")) (.load (.int .ullong) (.var "inf")))) (.logAnd (.cmp .eq .ullong
        (.load (.int .ullong) (.var "bh")) (.load (.int .ullong) (.var "inf"))) (.cmp .ne .ullong
        (.load (.int .ullong) (.var "bl")) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))))
       (.return (some (.intConst .int 2)))
       (.skip)) <|
    .seq (.ite (.cmp .eq .ullong (.binop .bor .ullong (.binop .bor .ullong (.binop .bor .ullong
        (.load (.int .ullong) (.var "ah")) (.load (.int .ullong) (.var "al"))) (.load (.int
        .ullong) (.var "bh"))) (.load (.int .ullong) (.var "bl"))) (.cast (.int .int) (.int
        .ullong) (.intConst .int 0)))
       (.return (some (.intConst .int 0)))
       (.skip)) <|
    .seq (.ite (.cmp .ne .uint (.load (.int .uint) (.var "s")) (.load (.int .uint) (.var "t")))
       (.return (some (.cond (.load (.int .uint) (.var "s")) (.unop .neg .int (.intConst .int 1))
           (.intConst .int 1))))
       (.skip)) <|
    .seq (.ite (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var "ah")) (.load (.int .ullong)
        (.var "bh"))) (.cmp .eq .ullong (.load (.int .ullong) (.var "al")) (.load (.int .ullong)
        (.var "bl"))))
       (.return (some (.intConst .int 0)))
       (.skip)) <|
    .return (some (.cond (.cmp .ne .uint (.cast (.int .int) (.int .uint) (.logOr (.cmp .lt .ullong
        (.load (.int .ullong) (.var "ah")) (.load (.int .ullong) (.var "bh"))) (.logAnd (.cmp .eq
        .ullong (.load (.int .ullong) (.var "ah")) (.load (.int .ullong) (.var "bh"))) (.cmp .lt
        .ullong (.load (.int .ullong) (.var "al")) (.load (.int .ullong) (.var "bl")))))) (.load
        (.int .uint) (.var "s"))) (.unop .neg .int (.intConst .int 1)) (.intConst .int 1)))

/-- `__safecc_fp_eq128`. -/
def eq128 : FunDef where
  name := "__safecc_fp_eq128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.composite .struct ".ld"),
        (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_cmp128") [(.load (.composite
        .struct ".ld") (.var "a")), (.load (.composite .struct ".ld") (.var "b"))]) (.intConst .int
        0)))

/-- `__safecc_fp_ne128`. -/
def ne128 : FunDef where
  name := "__safecc_fp_ne128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cmp .ne .int (.call (.function (.int .int) [(.composite .struct ".ld"),
        (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_cmp128") [(.load (.composite
        .struct ".ld") (.var "a")), (.load (.composite .struct ".ld") (.var "b"))]) (.intConst .int
        0)))

/-- `__safecc_fp_lt128`. -/
def lt128 : FunDef where
  name := "__safecc_fp_lt128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.composite .struct ".ld"),
        (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_cmp128") [(.load (.composite
        .struct ".ld") (.var "a")), (.load (.composite .struct ".ld") (.var "b"))]) (.unop .neg
        .int (.intConst .int 1))))

/-- `__safecc_fp_le128`. -/
def le128 : FunDef where
  name := "__safecc_fp_le128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cmp .le .int (.call (.function (.int .int) [(.composite .struct ".ld"),
        (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_cmp128") [(.load (.composite
        .struct ".ld") (.var "a")), (.load (.composite .struct ".ld") (.var "b"))]) (.intConst .int
        0)))

/-- `__safecc_fp_gt128`. -/
def gt128 : FunDef where
  name := "__safecc_fp_gt128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cmp .eq .int (.call (.function (.int .int) [(.composite .struct ".ld"),
        (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_cmp128") [(.load (.composite
        .struct ".ld") (.var "a")), (.load (.composite .struct ".ld") (.var "b"))]) (.intConst .int
        1)))

/-- `__safecc_fp_ge128`. -/
def ge128 : FunDef where
  name := "__safecc_fp_ge128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("b", (.composite .struct ".ld"))]
  body := .block [("c", (.int .int))] <|
    .seq (.expr (.assign (.int .int) (.var "c") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_cmp128") [(.load
        (.composite .struct ".ld") (.var "a")), (.load (.composite .struct ".ld") (.var "b"))]))) <|
    .return (some (.logOr (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 0)) (.cmp
        .eq .int (.load (.int .int) (.var "c")) (.intConst .int 1))))

/-- `__safecc_fp_nz128`. -/
def nz128 : FunDef where
  name := "__safecc_fp_nz128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cmp .ne .ullong (.binop .bor .ullong (.binop .band .ullong (.call (.function
        (.int .ullong) [(.composite .struct ".ld")] false) (.funcAddr "__safecc_fp_hi128") [(.load
        (.composite .struct ".ld") (.var "a"))]) (.intConst .ullong 9223372036854775807)) (.call
        (.function (.int .ullong) [(.composite .struct ".ld")] false) (.funcAddr
        "__safecc_fp_lo128") [(.load (.composite .struct ".ld") (.var "a"))])) (.cast (.int .int)
        (.int .ullong) (.intConst .int 0))))

/-- `__safecc_fp_widen`. -/
def widen : FunDef where
  name := "__safecc_fp_widen"
  ret := (.composite .struct ".ld")
  params := [("a", (.int .ullong)), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("s", (.int .uint)), ("m", (.int .ullong)), ("e", (.int .int)), ("c", (.int
      .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "m" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.expr (.assign (.int .int) (.var "c") (.call (.function (.int .int) [(.int .ullong),
        (.int .int), (.int .int), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)),
        (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpack") [(.load (.int .ullong)
        (.var "a")), (.load (.int .int) (.var "mb")), (.load (.int .int) (.var "eb")), (.addrOf
        (.var "s")), (.addrOf (.var "m")), (.addrOf (.var "e"))]))) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 2))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .shl .ullong (.intConst .ullong 524280) (.intConst .int 44))])))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 1))
       (.return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .ullong)]
           false) (.funcAddr "__safecc_fp_mk128") [(.cast (.int .int) (.int .ullong) (.intConst
           .int 0)), (.binop .bor .ullong (.binop .shl .ullong (.cast (.int .uint) (.int .ullong)
           (.load (.int .uint) (.var "s"))) (.intConst .int 63)) (.binop .shl .ullong (.intConst
           .ullong 32767) (.intConst .int 48)))])))
       (.skip)) <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong), (.int
        .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.load (.int .uint) (.var
        "s")), (.cast (.int .int) (.int .ullong) (.intConst .int 0)), (.load (.int .ullong) (.var
        "m")), (.load (.int .int) (.var "e"))]))

/-- `__safecc_fp_narrow`. -/
def narrow : FunDef where
  name := "__safecc_fp_narrow"
  ret := (.int .ullong)
  params := [("a", (.composite .struct ".ld")), ("mb", (.int .int)), ("eb", (.int .int))]
  body := .block [("s", (.int .uint)), ("mh", (.int .ullong)), ("ml", (.int .ullong)), ("e", (.int
      .int)), ("l", (.int .int)), ("inf", (.int .ullong)), ("c", (.int .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "mh" (.int .ullong)) <|
    .seq (.uninit "ml" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.uninit "l" (.int .int)) <|
    .seq (.expr (.assign (.int .ullong) (.var "inf") (.binop .shl .ullong (.cast (.int .int) (.int
        .ullong) (.binop .sub .int (.binop .shl .int (.intConst .int 1) (.load (.int .int) (.var
        "eb"))) (.intConst .int 1))) (.load (.int .int) (.var "mb"))))) <|
    .seq (.expr (.assign (.int .int) (.var "c") (.call (.function (.int .int) [(.composite .struct
        ".ld"), (.pointer {} (.int .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .ullong)), (.pointer {} (.int .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load
        (.composite .struct ".ld") (.var "a")), (.addrOf (.var "s")), (.addrOf (.var "mh")),
        (.addrOf (.var "ml")), (.addrOf (.var "e"))]))) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 2))
       (.return (some (.binop .bor .ullong (.load (.int .ullong) (.var "inf")) (.binop .shl .ullong
           (.intConst .ullong 1) (.binop .sub .int (.load (.int .int) (.var "mb")) (.intConst .int
           1))))))
       (.skip)) <|
    .seq (.ite (.cmp .eq .int (.load (.int .int) (.var "c")) (.intConst .int 1))
       (.return (some (.binop .bor .ullong (.binop .shl .ullong (.cast (.int .uint) (.int .ullong)
           (.load (.int .uint) (.var "s"))) (.binop .add .int (.load (.int .int) (.var "mb"))
           (.load (.int .int) (.var "eb")))) (.load (.int .ullong) (.var "inf")))))
       (.skip)) <|
    .seq (.ite (.load (.int .ullong) (.var "mh"))
       (.seq (.expr (.assign (.int .int) (.var "l") (.call (.function (.int .int) [(.int .ullong)]
           false) (.funcAddr "__safecc_fp_len") [(.load (.int .ullong) (.var "mh"))]))) <|
        .seq (.ite (.call (.function (.int .int) [(.pointer {} (.int .ullong)), (.pointer {} (.int
            .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shrq") [(.addrOf (.var "mh")),
            (.addrOf (.var "ml")), (.load (.int .int) (.var "l"))])
           (.expr (.assignOp .ullong .bor .ullong false (.var "ml") (.cast (.int .int) (.int
               .ullong) (.intConst .int 1))))
           (.skip)) <|
        .expr (.assignOp .int .add .int false (.var "e") (.load (.int .int) (.var "l"))))
       (.skip)) <|
    .return (some (.call (.function (.int .ullong) [(.int .uint), (.int .ullong), (.int .int),
        (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_round") [(.load (.int .uint) (.var
        "s")), (.load (.int .ullong) (.var "ml")), (.load (.int .int) (.var "e")), (.load (.int
        .int) (.var "mb")), (.load (.int .int) (.var "eb"))]))

/-- `__safecc_fp_f2q`. -/
def f2q : FunDef where
  name := "__safecc_fp_f2q"
  ret := (.composite .struct ".ld")
  params := [("a", (.int .uint))]
  body := .block [] <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .int), (.int
        .int)] false) (.funcAddr "__safecc_fp_widen") [(.cast (.int .uint) (.int .ullong) (.load
        (.int .uint) (.var "a"))), (.intConst .int 23), (.intConst .int 8)]))

/-- `__safecc_fp_d2q`. -/
def d2q : FunDef where
  name := "__safecc_fp_d2q"
  ret := (.composite .struct ".ld")
  params := [("a", (.int .ullong))]
  body := .block [] <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .ullong), (.int .int), (.int
        .int)] false) (.funcAddr "__safecc_fp_widen") [(.load (.int .ullong) (.var "a")),
        (.intConst .int 52), (.intConst .int 11)]))

/-- `__safecc_fp_q2f`. -/
def q2f : FunDef where
  name := "__safecc_fp_q2f"
  ret := (.int .uint)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .uint) (.call (.function (.int .ullong) [(.composite
        .struct ".ld"), (.int .int), (.int .int)] false) (.funcAddr "__safecc_fp_narrow") [(.load
        (.composite .struct ".ld") (.var "a")), (.intConst .int 23), (.intConst .int 8)])))

/-- `__safecc_fp_q2d`. -/
def q2d : FunDef where
  name := "__safecc_fp_q2d"
  ret := (.int .ullong)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.call (.function (.int .ullong) [(.composite .struct ".ld"), (.int .int), (.int
        .int)] false) (.funcAddr "__safecc_fp_narrow") [(.load (.composite .struct ".ld") (.var
        "a")), (.intConst .int 52), (.intConst .int 11)]))

/-- `__safecc_fp_q2u`. -/
def q2u : FunDef where
  name := "__safecc_fp_q2u"
  ret := (.int .ullong)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [("s", (.int .uint)), ("mh", (.int .ullong)), ("ml", (.int .ullong)), ("e", (.int
      .int))] <|
    .seq (.uninit "s" (.int .uint)) <|
    .seq (.uninit "mh" (.int .ullong)) <|
    .seq (.uninit "ml" (.int .ullong)) <|
    .seq (.uninit "e" (.int .int)) <|
    .seq (.ite (.call (.function (.int .int) [(.composite .struct ".ld"), (.pointer {} (.int
        .uint)), (.pointer {} (.int .ullong)), (.pointer {} (.int .ullong)), (.pointer {} (.int
        .int))] false) (.funcAddr "__safecc_fp_unpackq") [(.load (.composite .struct ".ld") (.var
        "a")), (.addrOf (.var "s")), (.addrOf (.var "mh")), (.addrOf (.var "ml")), (.addrOf (.var
        "e"))])
       (.return (some (.cast (.int .int) (.int .ullong) (.intConst .int 0))))
       (.skip)) <|
    .seq (.ite (.cmp .ge .int (.load (.int .int) (.var "e")) (.intConst .int 0))
       (.expr (.assign (.int .ullong) (.var "ml") (.cond (.cmp .lt .int (.load (.int .int) (.var
           "e")) (.intConst .int 64)) (.binop .shl .ullong (.load (.int .ullong) (.var "ml"))
           (.load (.int .int) (.var "e"))) (.cast (.int .int) (.int .ullong) (.intConst .int 0)))))
       (.expr (.call (.function (.int .int) [(.pointer {} (.int .ullong)), (.pointer {} (.int
           .ullong)), (.int .int)] false) (.funcAddr "__safecc_fp_shrq") [(.addrOf (.var "mh")),
           (.addrOf (.var "ml")), (.unop .neg .int (.load (.int .int) (.var "e")))]))) <|
    .return (some (.cond (.load (.int .uint) (.var "s")) (.binop .sub .ullong (.cast (.int .int)
        (.int .ullong) (.intConst .int 0)) (.load (.int .ullong) (.var "ml"))) (.load (.int
        .ullong) (.var "ml"))))

/-- `__safecc_fp_q2i`. -/
def q2i : FunDef where
  name := "__safecc_fp_q2i"
  ret := (.int .llong)
  params := [("a", (.composite .struct ".ld"))]
  body := .block [] <|
    .return (some (.cast (.int .ullong) (.int .llong) (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_q2u") [(.load (.composite .struct ".ld")
        (.var "a"))])))

/-- `__safecc_fp_in128`. -/
def in128 : FunDef where
  name := "__safecc_fp_in128"
  ret := (.int .int)
  params := [("a", (.composite .struct ".ld")), ("ph", (.int .ullong)), ("nh", (.int .ullong)),
      ("nl", (.int .ullong))]
  body := .block [("l", (.int .ullong)), ("h", (.int .ullong)), ("m", (.int .ullong))] <|
    .seq (.expr (.assign (.int .ullong) (.var "l") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_lo128") [(.load (.composite .struct ".ld")
        (.var "a"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "h") (.call (.function (.int .ullong) [(.composite
        .struct ".ld")] false) (.funcAddr "__safecc_fp_hi128") [(.load (.composite .struct ".ld")
        (.var "a"))]))) <|
    .seq (.expr (.assign (.int .ullong) (.var "m") (.binop .band .ullong (.load (.int .ullong)
        (.var "h")) (.intConst .ullong 9223372036854775807)))) <|
    .seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "h")) (.intConst .int 63))
       (.return (some (.logOr (.cmp .lt .ullong (.load (.int .ullong) (.var "m")) (.load (.int
           .ullong) (.var "nh"))) (.logAnd (.cmp .eq .ullong (.load (.int .ullong) (.var "m"))
           (.load (.int .ullong) (.var "nh"))) (.cmp .lt .ullong (.load (.int .ullong) (.var "l"))
           (.load (.int .ullong) (.var "nl")))))))
       (.skip)) <|
    .return (some (.cmp .lt .ullong (.load (.int .ullong) (.var "m")) (.load (.int .ullong) (.var
        "ph"))))

/-- `__safecc_fp_q2ic`. -/
def q2ic : FunDef where
  name := "__safecc_fp_q2ic"
  ret := (.int .llong)
  params := [("a", (.composite .struct ".ld")), ("ph", (.int .ullong)), ("nh", (.int .ullong)),
      ("nl", (.int .ullong))]
  body := .block [] <|
    .seq (.expr (.call (.function (.int .int) [(.int .int)] false) (.funcAddr "__safecc_fp_chk")
        [(.call (.function (.int .int) [(.composite .struct ".ld"), (.int .ullong), (.int .ullong),
        (.int .ullong)] false) (.funcAddr "__safecc_fp_in128") [(.load (.composite .struct ".ld")
        (.var "a")), (.load (.int .ullong) (.var "ph")), (.load (.int .ullong) (.var "nh")), (.load
        (.int .ullong) (.var "nl"))])])) <|
    .return (some (.call (.function (.int .llong) [(.composite .struct ".ld")] false) (.funcAddr
        "__safecc_fp_q2i") [(.load (.composite .struct ".ld") (.var "a"))]))

/-- `__safecc_fp_q2uc`. -/
def q2uc : FunDef where
  name := "__safecc_fp_q2uc"
  ret := (.int .ullong)
  params := [("a", (.composite .struct ".ld")), ("ph", (.int .ullong)), ("nh", (.int .ullong)),
      ("nl", (.int .ullong))]
  body := .block [] <|
    .seq (.expr (.call (.function (.int .int) [(.int .int)] false) (.funcAddr "__safecc_fp_chk")
        [(.call (.function (.int .int) [(.composite .struct ".ld"), (.int .ullong), (.int .ullong),
        (.int .ullong)] false) (.funcAddr "__safecc_fp_in128") [(.load (.composite .struct ".ld")
        (.var "a")), (.load (.int .ullong) (.var "ph")), (.load (.int .ullong) (.var "nh")), (.load
        (.int .ullong) (.var "nl"))])])) <|
    .return (some (.call (.function (.int .ullong) [(.composite .struct ".ld")] false) (.funcAddr
        "__safecc_fp_q2u") [(.load (.composite .struct ".ld") (.var "a"))]))

/-- `__safecc_fp_u2q`. -/
def u2q : FunDef where
  name := "__safecc_fp_u2q"
  ret := (.composite .struct ".ld")
  params := [("v", (.int .ullong))]
  body := .block [] <|
    .return (some (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong), (.int
        .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.cast (.int .int) (.int
        .uint) (.intConst .int 0)), (.cast (.int .int) (.int .ullong) (.intConst .int 0)), (.load
        (.int .ullong) (.var "v")), (.intConst .int 0)]))

/-- `__safecc_fp_i2q`. -/
def i2q : FunDef where
  name := "__safecc_fp_i2q"
  ret := (.composite .struct ".ld")
  params := [("v", (.int .llong))]
  body := .block [] <|
    .return (some (.cond (.cmp .lt .llong (.load (.int .llong) (.var "v")) (.cast (.int .int) (.int
        .llong) (.intConst .int 0))) (.call (.function (.composite .struct ".ld") [(.int .uint),
        (.int .ullong), (.int .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq")
        [(.cast (.int .int) (.int .uint) (.intConst .int 1)), (.cast (.int .int) (.int .ullong)
        (.intConst .int 0)), (.binop .sub .ullong (.cast (.int .int) (.int .ullong) (.intConst .int
        0)) (.cast (.int .llong) (.int .ullong) (.load (.int .llong) (.var "v")))), (.intConst .int
        0)]) (.call (.function (.composite .struct ".ld") [(.int .uint), (.int .ullong), (.int
        .ullong), (.int .int)] false) (.funcAddr "__safecc_fp_roundq") [(.cast (.int .int) (.int
        .uint) (.intConst .int 0)), (.cast (.int .int) (.int .ullong) (.intConst .int 0)), (.cast
        (.int .llong) (.int .ullong) (.load (.int .llong) (.var "v"))), (.intConst .int 0)])))

/-- The functions, each after those it calls. -/
def funs : List FunDef := [unpack, len, round, add, mul, div, cmp, conv, toint, ofint, add32,
    sub32, mul32, div32, add64, sub64, mul64, div64, eq32, ne32, lt32, le32, gt32, ge32, eq64,
    ne64, lt64, le64, gt64, ge64, nz32, nz64, f2d, d2f, f2i, f2u, d2i, d2u, i2f, u2f, i2d, u2d,
    chk, in32, in64, f2ic, f2uc, d2ic, d2uc, mk128, lo128, hi128, unpackq, shlq, shrq, lenq,
    roundq, neg128, add128, sub128, mulw, mul128, div128, cmp128, eq128, ne128, lt128, le128,
    gt128, ge128, nz128, widen, narrow, f2q, d2q, q2f, q2d, q2u, q2i, in128, q2ic, q2uc, u2q, i2q]

end safecc.Front.Fp.Core
