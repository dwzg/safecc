-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc

/-!
# Differential test corpus

Core-language programs with their expected outcome. Each defined program
returns an exit status, computed by the interpreter and compared with the
programs compiled by GCC and Clang (`scripts/difftest-run.sh`). Each UB
program must be reported as UB by the interpreter, and where a sanitizer can
detect that UB, the sanitized GCC build must fail as well.

The corpus is written with the small DSL below. Until the front end exists,
these ASTs are hand-elaborated: the conversions C would insert appear
explicitly.
-/

open safecc.C

namespace Difftest.DSL

def tInt : CType := .int .int
def tLong : CType := .int .long
def tUInt : CType := .int .uint
def tChar : CType := .int .char
def ptr (t : CType) : CType := .pointer {} t

def i (v : Int) : Expr := .intConst .int v
def u (v : Int) : Expr := .intConst .uint v
/-- Read a variable of type `t` (lvalue conversion). -/
def rd (x : Ident) (t : CType := tInt) : Expr := .load t (.var x)
def add (a b : Expr) (k : IntKind := .int) : Expr := .binop .add k a b
def sub (a b : Expr) (k : IntKind := .int) : Expr := .binop .sub k a b
def mul (a b : Expr) (k : IntKind := .int) : Expr := .binop .mul k a b
def div (a b : Expr) (k : IntKind := .int) : Expr := .binop .div k a b
def rem (a b : Expr) (k : IntKind := .int) : Expr := .binop .rem k a b
def lt (a b : Expr) : Expr := .cmp .lt .int a b
def le (a b : Expr) : Expr := .cmp .le .int a b
def eq (a b : Expr) : Expr := .cmp .eq .int a b
def ne (a b : Expr) : Expr := .cmp .ne .int a b
/-- `x = e` as a statement. -/
def set (x : Ident) (e : Expr) (t : CType := tInt) : Stmt := .expr (.assign t (.var x) e)
/-- `x += e` (int). -/
def addTo (x : Ident) (e : Expr) : Stmt := .expr (.assignOp .int .add .int false (.var x) e)
/-- `x++` (int). -/
def incr (x : Ident) : Expr := .assignOp .int .add .int true (.var x) (i 1)
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)
def ret (e : Expr) : Stmt := .return (some e)
/-- Element `idx` of array variable `a` with element type `t`, as an lvalue. -/
def elem (a : Ident) (idx : Expr) (t : CType := tInt) : Expr :=
  .deref (.ptrAdd t (.decay (.var a)) idx)
/-- `int f(params) { body }`-style definition. -/
def fn (name : Ident) (r : CType) (ps : List (Ident × CType)) (body : Stmt) : FunDef :=
  { name, ret := r, params := ps, body }
def callF (f : Ident) (r : CType) (ps : List CType) (args : List Expr) : Expr :=
  .call (.function r ps false) (.funcAddr f) args
def mainFn (decls : List (Ident × CType)) (body : Stmt) : FunDef :=
  fn "main" tInt [] (.block decls body)
def gt (a b : Expr) : Expr := .cmp .gt .int a b
def lbl (l : Ident) (s : Stmt) : Stmt := .labeled (.named l) s
def caseL (v : Int) (s : Stmt) : Stmt := .labeled (.caseOf v) s
def dflt (s : Stmt) : Stmt := .labeled .defaultCase s
def switchI (e : Expr) (body : Stmt) : Stmt := .switch .int e body

end Difftest.DSL

namespace Difftest

open DSL

/-- Expected outcome of a test program. -/
inductive Expect where
  /-- The program exits with this status (taken modulo 256 for the process). -/
  | exit (code : Int)
  /-- The program has this UB. `sanitizer` says whether GCC's
  `-fsanitize=address,undefined` is expected to detect it. -/
  | ub (u : UB) (sanitizer : Bool)

structure Test where
  name : String
  prog : Program
  expect : Expect

/-- Sum of 1..100 with a `for` loop. -/
def sum100 : Test := ⟨"sum100", { funs := [mainFn [("s", tInt), ("k", tInt)] (seqs [
    set "s" (i 0), set "k" (i 1),
    .for (some (le (rd "k") (i 100))) (some (incr "k")) (addTo "s" (rd "k")),
    ret (rem (rd "s") (i 251))])] }, .exit (5050 % 251)⟩

/-- Recursive factorial. -/
def factorial : Test := ⟨"factorial", { funs := [
    fn "fact" tInt [("n", tInt)] (seqs [
      .ite (le (rd "n") (i 1)) (ret (i 1)) .skip,
      ret (mul (rd "n") (callF "fact" tInt [tInt] [sub (rd "n") (i 1)]))]),
    mainFn [] (ret (rem (callF "fact" tInt [tInt] [i 10]) (i 251)))] },
  .exit (3628800 % 251)⟩

/-- Fill an array by index, sum it by walking a pointer. -/
def arrayWalk : Test := ⟨"array_walk", { funs := [
    mainFn [("a", .array tInt 10), ("k", tInt), ("p", ptr tInt), ("s", tInt)] (seqs [
      set "k" (i 0),
      .while (lt (rd "k") (i 10)) (seqs [
        .expr (.assign tInt (elem "a" (rd "k")) (mul (rd "k") (rd "k"))),
        .expr (incr "k")]),
      set "s" (i 0),
      .expr (.assign (ptr tInt) (.var "p") (.decay (.var "a"))),
      .for (some (.ptrCmp .lt (rd "p" (ptr tInt)) (.ptrAdd tInt (.decay (.var "a")) (i 10))))
        (some (.ptrAssignAdd tInt true (.var "p") (i 1)))
        (addTo "s" (.load tInt (.deref (rd "p" (ptr tInt))))),
      ret (rem (rd "s") (i 256))])] },
  .exit (285 % 256)⟩

def structP : CompositeDef :=
  { kind := .struct, tag := "P",
    members := [⟨"x", tInt⟩, ⟨"y", tLong⟩, ⟨"c", tChar⟩] }
def tP : CType := .composite .struct "P"
def mem (e : Expr) (f : String) : Expr := .member e .struct "P" f

/-- Pass a struct by value. -/
def structByValue : Test := ⟨"struct_by_value", {
    composites := [structP],
    funs := [
      fn "f" tLong [("p", tP)] (ret
        (add (add (.cast tInt tLong (.load tInt (mem (.var "p") "x")))
                  (.load tLong (mem (.var "p") "y")) .long)
             (.cast tChar tLong (.load tChar (mem (.var "p") "c"))) .long)),
      mainFn [("q", tP)] (seqs [
        .expr (.assign tInt (mem (.var "q") "x") (i 1)),
        .expr (.assign tLong (mem (.var "q") "y") (.cast tInt tLong (i 2))),
        .expr (.assign tChar (mem (.var "q") "c") (.cast tInt tChar (i 3))),
        ret (.cast tLong tInt (callF "f" tLong [tP] [.load tP (.var "q")]))])] },
  .exit 6⟩

/-- Return a struct by value, assign it and pass it on: the struct values
travel through registers, parameters and results (§6.5.16.1p2, §6.8.6.4p3). -/
def structReturn : Test := ⟨"struct_return", {
    composites := [structP],
    funs := [
      fn "mk" tP [("a", tInt), ("b", tLong)] (.block [("r", tP)] (seqs [
        .expr (.assign tInt (mem (.var "r") "x") (rd "a")),
        .expr (.assign tLong (mem (.var "r") "y") (rd "b" tLong)),
        .expr (.assign tChar (mem (.var "r") "c") (.cast tInt tChar (i 7))),
        ret (.load tP (.var "r"))])),
      fn "bump" tP [("p", tP), ("k", tInt)] (seqs [
        .expr (.assign tInt (mem (.var "p") "x") (add (.load tInt (mem (.var "p") "x")) (rd "k"))),
        ret (.load tP (.var "p"))]),
      fn "sum" tLong [("p", tP), ("q", tP)] (ret
        (add (add (.cast tInt tLong (.load tInt (mem (.var "p") "x")))
                  (.load tLong (mem (.var "q") "y")) .long)
             (.cast tChar tLong (.load tChar (mem (.var "q") "c"))) .long)),
      mainFn [("a", tP), ("b", tP), ("k", tInt)] (seqs [
        .expr (.assign tP (.var "a") (callF "mk" tP [tInt, tLong] [i 3, .cast tInt tLong (i 40)])),
        .expr (.assign tP (.var "b") (.load tP (.var "a"))),
        set "k" (i 0),
        .while (lt (rd "k") (i 5)) (seqs [
          .expr (.assign tP (.var "b") (callF "bump" tP [tP, tInt] [.load tP (.var "b"), rd "k"])),
          .expr (incr "k")]),
        .expr (.assign tInt (mem (.var "a") "x") (i 100)),
        ret (.cast tLong tInt (callF "sum" tLong [tP, tP] [.load tP (.var "b"), .load tP (.var "a")]))])] },
  .exit (13 + 40 + 7)⟩

/-- Unsigned wrap-around and narrowing conversions. -/
def conversions : Test := ⟨"conversions", { funs := [
    mainFn [("v", tUInt), ("c", .int .uchar), ("sc", .int .schar)] (seqs [
      set "v" (u 0) tUInt,
      set "v" (sub (rd "v" tUInt) (u 1) .uint) tUInt,
      set "c" (.cast tUInt (.int .uchar) (rd "v" tUInt)) (.int .uchar),
      set "sc" (.cast tInt (.int .schar) (i 200)) (.int .schar),
      ret (add (add (.cast (.int .uchar) tInt (rd "c" (.int .uchar)))
                    (.cast tUInt tInt (.binop .shr .uint (rd "v" tUInt) (i 28))))
               (.cast (.int .schar) tInt (rd "sc" (.int .schar))))])] },
  .exit (255 + 15 - 56)⟩

/-- Swap through pointers. -/
def swap : Test := ⟨"swap", { funs := [
    fn "swap" .void [("a", ptr tInt), ("b", ptr tInt)] (.block [("t", tInt)] (seqs [
      set "t" (.load tInt (.deref (rd "a" (ptr tInt)))),
      .expr (.assign tInt (.deref (rd "a" (ptr tInt))) (.load tInt (.deref (rd "b" (ptr tInt))))),
      .expr (.assign tInt (.deref (rd "b" (ptr tInt))) (rd "t"))])),
    mainFn [("x", tInt), ("y", tInt)] (seqs [
      set "x" (i 3), set "y" (i 7),
      .expr (callF "swap" .void [ptr tInt, ptr tInt] [.addrOf (.var "x"), .addrOf (.var "y")]),
      ret (add (mul (rd "x") (i 10)) (rd "y"))])] },
  .exit 73⟩

/-- Globals with initialisers, including a pointer to a global. -/
def globals : Test := ⟨"globals", {
    globals := [
      { name := "g", ty := tInt, init := [.int 0 .int 5] },
      { name := "arr", ty := .array tInt 4, init := [.int 0 .int 1, .int 8 .int 3] },
      { name := "gp", ty := ptr tInt, init := [.addr 0 "g" 0] }],
    funs := [mainFn [] (seqs [
      .expr (.assign tInt (.deref (rd "gp" (ptr tInt)))
        (add (add (.load tInt (.deref (rd "gp" (ptr tInt)))) (.load tInt (elem "arr" (i 2))))
             (.load tInt (elem "arr" (i 1))))),
      ret (rd "g")])] },
  .exit 8⟩

/-- Count primes below 50 with nested loops, `break`, `continue` and
`do`-`while`. -/
def primes : Test := ⟨"primes", { funs := [
    mainFn [("n", tInt), ("d", tInt), ("isp", tInt), ("count", tInt), ("w", tInt)] (seqs [
      set "count" (i 0), set "n" (i 1),
      .while (lt (rd "n") (i 50)) (seqs [
        .expr (incr "n"),
        .ite (eq (rd "n") (i 50)) .break .skip,
        set "isp" (i 1), set "d" (i 2),
        .while (le (mul (rd "d") (rd "d")) (rd "n")) (seqs [
          .ite (eq (rem (rd "n") (rd "d")) (i 0)) (seqs [set "isp" (i 0), .break]) .skip,
          .expr (incr "d")]),
        .ite (eq (rd "isp") (i 0)) .continue .skip,
        .expr (incr "count")]),
      set "w" (i 0),
      .doWhile (.expr (incr "w")) (lt (rd "w") (i 5)),
      ret (add (mul (rd "count") (i 10)) (rd "w"))])] },
  .exit (15 * 10 + 5)⟩

/-- Short-circuit evaluation and the conditional operator. -/
def shortCircuit : Test := ⟨"short_circuit", {
    globals := [{ name := "c", ty := tInt }],
    funs := [
      fn "f" tInt [] (seqs [.expr (incr "c"), ret (i 1)]),
      mainFn [("r", tInt)] (seqs [
        set "r" (add (add (.logAnd (i 0) (callF "f" tInt [] []))
                         (.logOr (i 1) (callF "f" tInt [] [])))
                    (.cond (rd "c") (i 10) (i 20))),
        .expr (.logAnd (i 1) (callF "f" tInt [] [])),
        ret (add (rd "r") (mul (rd "c") (i 100)))])] },
  .exit 121⟩

def structN : CompositeDef :=
  { kind := .struct, tag := "N",
    members := [⟨"v", tInt⟩, ⟨"next", ptr (.composite .struct "N")⟩] }
def tN : CType := .composite .struct "N"
def nmem (e : Expr) (f : String) : Expr := .member e .struct "N" f

/-- A linked list of stack-allocated nodes. -/
def linkedList : Test := ⟨"linked_list", {
    composites := [structN],
    funs := [mainFn [("a", tN), ("b", tN), ("c", tN), ("p", ptr tN), ("s", tInt)] (seqs [
      .expr (.assign tInt (nmem (.var "a") "v") (i 1)),
      .expr (.assign tInt (nmem (.var "b") "v") (i 20)),
      .expr (.assign tInt (nmem (.var "c") "v") (i 300)),
      .expr (.assign (ptr tN) (nmem (.var "a") "next") (.addrOf (.var "b"))),
      .expr (.assign (ptr tN) (nmem (.var "b") "next") (.addrOf (.var "c"))),
      .expr (.assign (ptr tN) (nmem (.var "c") "next") (.nullPtr (ptr tN))),
      set "s" (i 0),
      .expr (.assign (ptr tN) (.var "p") (.addrOf (.var "a"))),
      .while (.ptrCmp .ne (rd "p" (ptr tN)) (.nullPtr (ptr tN))) (seqs [
        addTo "s" (.load tInt (nmem (.deref (rd "p" (ptr tN))) "v")),
        .expr (.assign (ptr tN) (.var "p") (.load (ptr tN) (nmem (.deref (rd "p" (ptr tN))) "next")))]),
      ret (rem (rd "s") (i 256))])] },
  .exit (321 % 256)⟩

/-- Bubble sort. -/
def bubbleSort : Test := ⟨"bubble_sort", {
    globals := [{ name := "a", ty := .array tInt 8,
                  init := [.int 0 .int 5, .int 4 .int (-3), .int 8 .int 9, .int 12 .int 0,
                           .int 16 .int 7, .int 20 .int (-8), .int 24 .int 2, .int 28 .int 6] }],
    funs := [mainFn [("x", tInt), ("y", tInt), ("t", tInt)] (seqs [
      set "x" (i 0),
      .while (lt (rd "x") (i 8)) (seqs [
        set "y" (i 0),
        .while (lt (rd "y") (sub (i 7) (rd "x"))) (seqs [
          .ite (.cmp .gt .int (.load tInt (elem "a" (rd "y"))) (.load tInt (elem "a" (add (rd "y") (i 1)))))
            (seqs [
              set "t" (.load tInt (elem "a" (rd "y"))),
              .expr (.assign tInt (elem "a" (rd "y")) (.load tInt (elem "a" (add (rd "y") (i 1))))),
              .expr (.assign tInt (elem "a" (add (rd "y") (i 1))) (rd "t"))])
            .skip,
          .expr (incr "y")]),
        .expr (incr "x")]),
      -- sorted: -8 -3 0 2 5 6 7 9
      ret (add (add (mul (.load tInt (elem "a" (i 0))) (i 10)) (.load tInt (elem "a" (i 7))))
               (mul (.load tInt (elem "a" (i 3))) (i 100)))])] },
  .exit (-80 + 9 + 200)⟩

/-- Euclid's algorithm. -/
def gcd : Test := ⟨"gcd", { funs := [
    fn "gcd" tInt [("a", tInt), ("b", tInt)] (.block [("t", tInt)] (seqs [
      .while (ne (rd "b") (i 0)) (seqs [
        set "t" (rem (rd "a") (rd "b")), set "a" (rd "b"), set "b" (rd "t")]),
      ret (rd "a")])),
    mainFn [] (ret (callF "gcd" tInt [tInt, tInt] [i 1071, i 462]))] },
  .exit 21⟩

/-- `switch` with fall-through, `break`, `continue` and `default`. -/
def switchBasic : Test := ⟨"switch_basic", { funs := [
    mainFn [("s", tInt), ("k", tInt)] (seqs [
      set "s" (i 0), set "k" (i 0),
      .for (some (lt (rd "k") (i 10))) (some (incr "k")) (seqs [
        switchI (rem (rd "k") (i 4)) (seqs [
          caseL 0 (addTo "s" (i 1)),
          caseL 1 (seqs [addTo "s" (i 10), .break]),
          caseL 2 (seqs [addTo "s" (i 100), .continue]),
          dflt (addTo "s" (i 1000))]),
        addTo "s" (i 5)]),
      ret (rem (rd "s") (i 251))])] },
  .exit (2303 % 251)⟩

/-- A `switch` without a matching label skips its body; negative `case`
values. -/
def switchNoMatch : Test := ⟨"switch_no_match", { funs := [
    mainFn [("x", tInt), ("v", tInt)] (seqs [
      set "x" (i 5),
      switchI (i 7) (caseL 1 (set "x" (i 1))),
      set "v" (i (-3)),
      switchI (rd "v") (seqs [
        caseL 3 (set "x" (i 0)),
        caseL (-3) (seqs [addTo "x" (i 20), .break]),
        dflt (set "x" (i 0))]),
      ret (rd "x")])] },
  .exit 25⟩

/-- `*to++ = *from++`. -/
def copyStep : Stmt :=
  .expr (.assign tInt (.deref (.ptrAssignAdd tInt true (.var "to") (i 1)))
    (.load tInt (.deref (.ptrAssignAdd tInt true (.var "from") (i 1)))))

/-- Duff's device: `case` labels inside a `do`-`while` inside a `switch`. -/
def duff : Test := ⟨"duff", { funs := [
    mainFn [("src", .array tInt 13), ("dst", .array tInt 13), ("k", tInt), ("n", tInt),
            ("count", tInt), ("to", ptr tInt), ("from", ptr tInt), ("s", tInt)] (seqs [
      set "k" (i 0),
      .while (lt (rd "k") (i 13)) (seqs [
        .expr (.assign tInt (elem "src" (rd "k")) (add (mul (rd "k") (i 3)) (i 1))),
        .expr (incr "k")]),
      set "count" (i 13),
      .expr (.assign (ptr tInt) (.var "to") (.decay (.var "dst"))),
      .expr (.assign (ptr tInt) (.var "from") (.decay (.var "src"))),
      set "n" (div (add (rd "count") (i 3)) (i 4)),
      switchI (rem (rd "count") (i 4))
        (.doWhile (seqs [caseL 0 copyStep, caseL 3 copyStep, caseL 2 copyStep, caseL 1 copyStep])
          (gt (.assignOp .int .sub .int false (.var "n") (i 1)) (i 0))),
      set "s" (i 0), set "k" (i 0),
      .while (lt (rd "k") (i 13)) (seqs [
        addTo "s" (.load tInt (elem "dst" (rd "k"))), .expr (incr "k")]),
      ret (rem (rd "s") (i 256))])] },
  .exit 247⟩

/-- A backward `goto` loop, and a `goto` out of two nested loops. -/
def gotoLoops : Test := ⟨"goto_loops", { funs := [
    mainFn [("n", tInt), ("s", tInt), ("a", tInt), ("b", tInt)] (seqs [
      set "n" (i 0), set "s" (i 0),
      lbl "again" (addTo "s" (rd "n")),
      .expr (incr "n"),
      .ite (lt (rd "n") (i 10)) (.goto "again") .skip,
      set "a" (i 0),
      .for (some (lt (rd "a") (i 10))) (some (incr "a")) (seqs [
        set "b" (i 0),
        .for (some (lt (rd "b") (i 10))) (some (incr "b"))
          (.ite (eq (mul (rd "a") (rd "b")) (i 42)) (.goto "found") .skip)]),
      ret (i 0),
      lbl "found" (ret (add (rd "s") (add (mul (rd "a") (i 10)) (rd "b"))))])] },
  .exit (45 + 67)⟩

/-- `goto` into a block (skipping an assignment) and into a `switch` body. -/
def gotoIntoBlock : Test := ⟨"goto_into_block", { funs := [
    mainFn [("r", tInt), ("x", tInt)] (seqs [
      set "r" (i 0),
      .goto "inside",
      .block [("y", tInt)] (seqs [
        set "y" (i 100),
        lbl "inside" (set "y" (i 7)),
        set "r" (rd "y")]),
      set "x" (i 1),
      .goto "mid",
      switchI (rd "x") (seqs [
        caseL 1 (set "r" (i 1000)),
        lbl "mid" (addTo "r" (i 30)),
        .break,
        dflt (set "r" (i 0))]),
      ret (rd "r")])] },
  .exit 37⟩

/-- Volatile reads and writes of an ordinary object. -/
def volatileCounter : Test := ⟨"volatile_counter", { funs := [
    mainFn [("v", tInt), ("k", tInt)] (seqs [
      .expr (.vstore (.int .int) (.var "v") (i 0)),
      set "k" (i 0),
      .while (lt (rd "k") (i 10)) (seqs [
        .expr (.vstore (.int .int) (.var "v") (add (.vload (.int .int) (.var "v")) (rd "k"))),
        .expr (incr "k")]),
      ret (.vload (.int .int) (.var "v"))])] },
  .exit 45⟩

/-- Thirty variables live across a call and across each other: more than
the registers, so register allocation (pass 5) puts some in stack slots
and keeps the rest in callee-saved registers. -/
def pressure : Test :=
  let names := (List.range 30).map fun k => s!"v{k}"
  ⟨"pressure", { funs := [
    fn "twice" tInt [("n", tInt)] (ret (mul (rd "n") (i 2))),
    mainFn ((names.map fun x => (x, tInt)) ++ [("s", tInt)]) (seqs (
      ((List.range 30).map fun k => set s!"v{k}" (add (i ((k * k : Nat) : Int)) (i 1))) ++
      [set "s" (callF "twice" tInt [tInt] [i 5])] ++
      (names.map fun x => addTo "s" (rd x)) ++
      [ret (rem (rd "s") (i 256))]))] },
  .exit 147⟩

/-! ## Programs with undefined behaviour -/

/-- Integer arithmetic at every width and signedness: unsigned
wrap-around, signed division and remainder, both right shifts, unsigned
comparisons, narrowing conversions, `long` and `unsigned long` arithmetic,
and pointer differences and comparisons. Each result is folded into the
`unsigned` hash `h` (`h = h * 31 + e`, wrapping). -/
def intOps : Test :=
  let tULong : CType := .int .ulong
  let tUChar : CType := .int .uchar
  let tSChar : CType := .int .schar
  let mix (e : Expr) : Stmt := set "h" (add (mul (rd "h" tUInt) (u 31) .uint) e .uint) tUInt
  let toU (t : CType) (e : Expr) : Expr := .cast t tUInt e
  let lng (v : Int) : Expr := .intConst .long v
  ⟨"int_ops", { funs := [
    mainFn [("h", tUInt), ("u", tUInt), ("s", tInt), ("l", tLong), ("ul", tULong),
            ("c", tUChar), ("sc", tSChar), ("a", .array tInt 4), ("p", ptr tInt)] (seqs [
      set "h" (u 7) tUInt,
      set "u" (u 4000000000) tUInt,
      set "u" (add (rd "u" tUInt) (rd "u" tUInt) .uint) tUInt,
      mix (rd "u" tUInt),
      set "s" (.unop .neg .int (i 7)),
      mix (toU tInt (div (rd "s") (i 2))),
      mix (toU tInt (rem (rd "s") (i 2))),
      mix (toU tInt (.binop .shr .int (rd "s") (i 1))),
      mix (.binop .shr .uint (rd "u" tUInt) (i 3)),
      mix (toU tInt (.cmp .gt .uint (rd "u" tUInt) (u 5))),
      mix (toU tInt (lt (rd "s") (i 0))),
      mix (div (rd "u" tUInt) (u 7) .uint),
      mix (rem (rd "u" tUInt) (u 7) .uint),
      set "l" (mul (.cast tInt tLong (rd "s")) (lng 1000000000000) .long) tLong,
      mix (toU tLong (.binop .shr .long (rd "l" tLong) (i 20))),
      mix (toU tLong (div (rd "l" tLong) (lng 3) .long)),
      set "ul" (.cast tLong tULong (rd "l" tLong)) tULong,
      mix (toU tULong (.binop .shr .ulong (rd "ul" tULong) (i 40))),
      mix (toU tInt (.cmp .gt .ulong (rd "ul" tULong) (.intConst .ulong 5))),
      set "c" (.cast tInt tUChar (i 300)) tUChar,
      .expr (.assignOp .uchar .add .int false (.var "c") (i 250)),
      mix (toU tUChar (rd "c" tUChar)),
      set "sc" (.cast tInt tSChar (i 200)) tSChar,
      mix (toU tInt (.cast tSChar tInt (rd "sc" tSChar))),
      mix (.unop .bnot .uint (rd "u" tUInt)),
      mix (toU tInt (.unop .neg .int (rd "s"))),
      mix (.binop .shl .uint (rd "u" tUInt) (i 4)),
      set "p" (.ptrAdd tInt (.decay (.var "a")) (i 3)) (ptr tInt),
      mix (toU tLong (.ptrDiff tInt (rd "p" (ptr tInt)) (.decay (.var "a")))),
      mix (toU tULong (sub (.cast (ptr tInt) tULong (rd "p" (ptr tInt)))
                           (.cast (ptr tInt) tULong (.decay (.var "a"))) .ulong)),
      mix (toU tInt (.ptrCmp .gt (rd "p" (ptr tInt)) (.decay (.var "a")))),
      switchI (rd "s") (seqs [
        caseL (-7) (seqs [mix (u 1), .break]),
        dflt (mix (u 2))]),
      ret (.cast tUInt tInt (rem (rd "h" tUInt) (u 251) .uint))])] },
  .exit 45⟩

def ubOverflow : Test := ⟨"ub_signed_overflow", { funs := [
    mainFn [("x", tInt)] (seqs [set "x" (i 2147483647), set "x" (add (rd "x") (i 1)), ret (i 0)])] },
  .ub .signedOverflow true⟩

def ubOutOfBounds : Test := ⟨"ub_out_of_bounds", { funs := [
    mainFn [("a", .array tInt 4), ("k", tInt)] (seqs [
      set "k" (i 0),
      .while (lt (rd "k") (i 4)) (seqs [
        .expr (.assign tInt (elem "a" (rd "k")) (i 0)), .expr (incr "k")]),
      ret (.load tInt (elem "a" (rd "k")))])] },
  .ub .outOfBounds true⟩

def ubDangling : Test := ⟨"ub_dangling", { funs := [
    fn "f" (ptr tInt) [] (.block [("x", tInt)] (seqs [set "x" (i 1), ret (.addrOf (.var "x"))])),
    mainFn [("p", ptr tInt)] (seqs [
      .expr (.assign (ptr tInt) (.var "p") (callF "f" (ptr tInt) [] [])),
      ret (.load tInt (.deref (rd "p" (ptr tInt))))])] },
  -- returning the address of a local is not reliably detected by the sanitizers
  .ub .deadObject false⟩

def ubDivZero : Test := ⟨"ub_div_zero", { funs := [
    mainFn [("z", tInt)] (seqs [set "z" (i 0), ret (div (i 10) (rd "z"))])] },
  .ub .divByZero true⟩

def ubUninit : Test := ⟨"ub_uninitialized", { funs := [
    mainFn [("x", tInt)] (ret (rd "x"))] },
  .ub .uninitialized false⟩

def ubShift : Test := ⟨"ub_shift", { funs := [
    mainFn [("s", tInt)] (seqs [set "s" (i 33), ret (.binop .shl .int (i 1) (rd "s"))])] },
  .ub .shiftCount true⟩

def ubPtrArith : Test := ⟨"ub_pointer_arith", { funs := [
    mainFn [("a", .array tInt 2), ("p", ptr tInt)] (seqs [
      .expr (.assign (ptr tInt) (.var "p") (.ptrAdd tInt (.decay (.var "a")) (i 2))),
      .expr (.assign (ptr tInt) (.var "p") (.ptrAdd tInt (rd "p" (ptr tInt)) (i 1))),
      ret (i 0)])] },
  -- forming a pointer two past the end is not detected by the sanitizers
  .ub .outOfBounds false⟩

/-- Jumping back over a declaration without initialiser makes the object
indeterminate again (§6.2.4p6). -/
def ubGotoUninit : Test := ⟨"ub_goto_uninit", { funs := [
    mainFn [("n", tInt)] (seqs [
      set "n" (i 0),
      .block [("x", tInt)] (seqs [
        lbl "back" .skip,
        .uninit "x" tInt,
        .ite (eq (rd "n") (i 1)) (ret (rd "x")) .skip,
        set "x" (i 5), set "n" (i 1),
        .goto "back"])])] },
  .ub .uninitialized false⟩

def all : List Test :=
  [sum100, factorial, arrayWalk, structByValue, structReturn, conversions, swap, globals, primes,
   shortCircuit, linkedList, bubbleSort, gcd,
   switchBasic, switchNoMatch, duff, gotoLoops, gotoIntoBlock, volatileCounter, intOps, pressure,
   ubOverflow, ubOutOfBounds, ubDangling, ubDivZero, ubUninit, ubShift, ubPtrArith,
   ubGotoUninit]

end Difftest
