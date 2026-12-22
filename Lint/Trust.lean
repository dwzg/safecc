-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Lint.Axioms
import safecc
/-!
# Trust linter

This tool enforces the coding discipline of the verified library. For every
declaration defined in a module under the given root (default `safecc`), it
checks:

* it is not `unsafe`;
* it is not `opaque` (which includes `partial def`, as Lean compiles those to
  an opaque constant implemented by unsafe code);
* it is not an `axiom`;
* it carries neither `@[extern]` nor `@[implemented_by]`;
* the only axioms it depends on, transitively, are `propext`,
  `Classical.choice` and `Quot.sound`. This rules out `sorry` (`sorryAx`) and
  `native_decide` (`Lean.ofReduceBool` and the auxiliary axioms it
  generates).

Usage: `lake exe trustlint [ROOT ...]` (run `lake build` first). It exits
with 0 if there are no violations and 1 otherwise.

The linter itself is meta code and is not verified; it is part of the
review process, not of the trusted base of compiled programs.
-/

open Lean

namespace trustlint

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Violation where
  decl : Name
  reason : String

/-- Whether `decl` was defined in a module whose name has `root` as a prefix. -/
def definedUnder (env : Environment) (root : Name) (decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some idx =>
    match env.allImportedModuleNames[idx.toNat]? with
    | some mod => root.isPrefixOf mod
    | none => false
  | none => false

/-- Whether `ind` is an inductive type declared in the same module as `decl`. -/
def isSiblingInductive (env : Environment) (ind decl : Name) : Bool :=
  match env.find? ind with
  | some (.inductInfo _) => env.getModuleIdxFor? ind == env.getModuleIdxFor? decl
  | _ => false

/-- Compiler-generated declarations whose unchecked implementation belongs to
Lean's code generator, which is already in our trusted base (see the safety
manual). This exemption is deliberately narrow:

* `I.ctorIdx`, for an inductive `I` from the same module, implemented by
  exactly `I.ctorIdx._impl`;
* `I.ctorIdx._impl` itself (the `unsafe` constructor-index implementation).

Anything else with these names is still reported. -/
def isCompilerGenerated (env : Environment) (name : Name) : Bool :=
  match name with
  | .str (.str ind "ctorIdx") "_impl" => isSiblingInductive env ind name
  | .str ind "ctorIdx" =>
    isSiblingInductive env ind name &&
      Compiler.getImplementedBy? env name == some (name.str "_impl")
  | _ => false

/-- The violations of the declaration `name`, which depends on the axioms
`axs`. -/
def checkDecl (env : Environment) (name : Name) (info : ConstantInfo) (axs : Array Name) :
    Array Violation := Id.run do
  let mut vs : Array Violation := #[]
  if isCompilerGenerated env name then
    return vs
  if info.isUnsafe then
    vs := vs.push ⟨name, "is `unsafe`"⟩
  match info with
  | .opaqueInfo _ => vs := vs.push ⟨name, "is `opaque` (or a `partial def`)"⟩
  | .axiomInfo _ => vs := vs.push ⟨name, "is an `axiom`"⟩
  | _ => pure ()
  if isExtern env name then
    vs := vs.push ⟨name, "has `@[extern]`"⟩
  if let some impl := Compiler.getImplementedBy? env name then
    vs := vs.push ⟨name, s!"has `@[implemented_by {impl}]`"⟩
  unless info.isUnsafe do
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    -- An `axiom` declaration in scope is already reported above.
    let bad := bad.filter (· != name)
    unless bad.isEmpty do
      vs := vs.push ⟨name, s!"depends on disallowed axioms {bad.toList}"⟩
  return vs

def lintRoot (env : Environment) (root : Name) : Nat × Array Violation := Id.run do
  let decls := env.constants.map₁.fold (init := #[]) fun acc n info =>
    if definedUnder env root n then acc.push (n, info) else acc
  let decls := decls.qsort (fun a b => Name.quickLt a.1 b.1)
  let mut vs := #[]
  let axs := axiomwalk.axiomsOf env (decls.map (·.1))
  for (n, info) in decls, a in axs do
    vs := vs ++ checkDecl env n info a
  return (decls.size, vs)

end trustlint

open trustlint in
def main (args : List String) : IO UInt32 := do
  let roots : List Name := if args.isEmpty then [`safecc] else args.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map fun r => ({ module := r } : Import)).toArray {}
  let mut failed := false
  for root in roots do
    let (count, vs) := lintRoot env root
    if vs.isEmpty then
      IO.println s!"trustlint: {root}: {count} declarations checked, no violations"
    else
      failed := true
      for v in vs do
        IO.eprintln s!"trustlint: {v.decl}: {v.reason}"
      IO.eprintln s!"trustlint: {root}: {vs.size} violation(s) in {count} declarations"
  return if failed then 1 else 0
