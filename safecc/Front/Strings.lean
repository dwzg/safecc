-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Split

/-!
# The arrays of the string literals of a translation unit

A character string literal designates an array with static storage
duration, initialized with its characters and a terminating null
character (§6.4.5p6). Whether identical literals designate the same
array is unspecified (§6.4.5p7); safecc gives each distinct literal of a
translation unit one array. The elaborator and the surface semantics
take those arrays as declarations of the unit, before its own
(`strDecls`): for the characters `vs`, the declaration

    static const char NAME[] = "…";

of the name `Elab.strName .char vs`, which is no identifier of the source
(§6.4.2.1), with internal linkage (§6.2.2p3), so that each unit of a
program has its own. The array is `const`, so the implementation may
place it in read-only storage, as it may an object a program must not
modify (§6.4.5p7: modifying it is undefined); the literal itself has the
type `char [N]`, not `const`-qualified (§6.4.5p6). A literal with the prefix
`L`, `u` or `U` is an array of `wchar_t`, `char16_t` or `char32_t` (§6.4.5p6),
declared in the same way with that type.

Only the literals the elaborator reads in expressions are collected
(`strsE`); one it does not reach here, as in the name of a type, is
elaborated as an array of its own where it is.
-/

namespace safecc.Front.Ast

open safecc.C (IntKind)

mutual
/-- The character string literals of an expression, in the order of the
source (§6.4.5), with the fuel `n` for the depth of the tree. -/
def strsE : Nat → Expr → List (IntKind × List Nat)
  | 0, _ => []
  | _ + 1, .string (.str k vs) => [(k, vs)]
  | _ + 1, .ident _ | _ + 1, .const _ | _ + 1, .string _ | _ + 1, .sizeofT _
  | _ + 1, .alignofT _ => []
  | n + 1, .paren e | n + 1, .member e _ _ | n + 1, .postfix _ e | n + 1, .prefix _ e
  | n + 1, .unary _ e | n + 1, .sizeofE e | n + 1, .cast _ e => strsE n e
  | n + 1, .generic c as => strsE n c ++ strsL n (as.map fun | .mk _ e => e)
  | n + 1, .index a b | n + 1, .binary _ a b | n + 1, .assign _ a b | n + 1, .comma a b =>
    strsE n a ++ strsE n b
  | n + 1, .call f as => strsE n f ++ strsL n as
  | n + 1, .compound _ items _ => strsItems n items
  | n + 1, .trailing _ as => strsL n as
  | n + 1, .cond c a b => strsE n c ++ strsE n a ++ strsE n b

/-- The character string literals of a list of expressions. -/
def strsL : Nat → List Expr → List (IntKind × List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, e :: es => strsE n e ++ strsL n es

/-- The character string literals of an initializer (§6.7.9). -/
def strsI : Nat → Init → List (IntKind × List Nat)
  | 0, _ => []
  | n + 1, .expr e => strsE n e
  | n + 1, .list items _ => strsItems n items

/-- The character string literals of the initializers of a list. -/
def strsItems : Nat → List InitItem → List (IntKind × List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, .mk _ i :: rest => strsI n i ++ strsItems n rest
end

/-- The character string literals of the initializers of a declaration
(§6.7). -/
def strsD (n : Nat) : Decl → List (IntKind × List Nat)
  | .decl _ ds => ds.flatMap fun d => (d.init.map (strsI n)).getD []
  | .assert .. => []

/-- The character string literals of an optional expression. -/
def strsO (n : Nat) : Option Expr → List (IntKind × List Nat)
  | some e => strsE n e
  | none => []

mutual
/-- The character string literals of a statement (§6.8). -/
def strsS : Nat → Stmt → List (IntKind × List Nat)
  | 0, _ => []
  | n + 1, .labeled _ s | n + 1, .default s => strsS n s
  | n + 1, .case e s | n + 1, .ifThen e s | n + 1, .switch e s | n + 1, .while e s
  | n + 1, .doWhile s e => strsE n e ++ strsS n s
  | n + 1, .compound items => strsB n items
  | n + 1, .expr e | n + 1, .return e => strsO n e
  | n + 1, .ifElse c t e => strsE n c ++ strsS n t ++ strsS n e
  | n + 1, .for i c st s => strsO n i ++ strsO n c ++ strsO n st ++ strsS n s
  | n + 1, .forDecl d c st s => strsD n d ++ strsO n c ++ strsO n st ++ strsS n s
  | _ + 1, .goto _ | _ + 1, .continue | _ + 1, .break => []

/-- The character string literals of block items (§6.8.2). -/
def strsB : Nat → List BlockItem → List (IntKind × List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, .decl _ d :: rest => strsD n d ++ strsB n rest
  | n + 1, .stmt _ s :: rest => strsS n s ++ strsB n rest
end

/-- Fuel for the depth of the syntax trees of `strsE`, `strsS`: more
than their depth. -/
def strFuel : Nat := 100000

/-- The distinct character string literals of a translation unit, in the
order of their first occurrence (§6.4.5p6, p7). -/
def unitStrs (tu : TransUnit) : List (IntKind × List Nat) :=
  (tu.flatMap fun
    | .fn _ _ _ _ body => strsB strFuel body
    | .decl _ d => strsD strFuel d).eraseDups

/-- The declaration of the array of the string literal of the characters
`vs` of the type `k` (§6.4.5p6): `static const char NAME[] = "…";` for `char`, of the name
`Elab.strName k vs`, with internal linkage (§6.2.2p3). -/
def strDecl (k : IntKind) (vs : List Nat) : ExtDecl :=
  .decl 0 (.decl ([.storage "static", .qual "const"] ++ (Elab.kindSpecs k).map .prim)
    [⟨.mk [] (.array (.ident (Elab.strName k vs)) [] none), some (.expr (.string (.str k vs)))⟩])

/-- The declarations of the arrays of the string literals of a
translation unit (`unitStrs`), which come before its own. -/
def strDecls (tu : TransUnit) : TransUnit := (unitStrs tu).map fun s => strDecl s.1 s.2

end safecc.Front.Ast
