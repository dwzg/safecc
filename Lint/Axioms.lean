-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
/-!
# The axioms a constant depends on

Shared by the trust linter (`Lint/Trust.lean`) and the statement lock
(`Lint/Statements.lean`): one walk over the constants, which visits each
once however many are asked for. Meta code, not verified; the self-tests
of both tools (`scripts/check-lint-fixtures.sh`,
`scripts/check-statements-fixtures.sh`) go through it.
-/

open Lean

namespace axiomwalk

/-- The constants a constant refers to: in its type, its body, and, for an
inductive type, its constructors. -/
def succs (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some info => info.type.getUsedConstants
  | none => #[]

/-- State of Tarjan's strongly-connected-components algorithm. -/
structure Walk where
  next : Nat := 0
  index : NameMap Nat := {}
  low : NameMap Nat := {}
  stack : Array Name := #[]
  onStack : NameSet := {}
  axioms : NameMap NameSet := {}

/-- Walk the constants reachable from `v` (Tarjan's algorithm), and
record, for each, the axioms it depends on, transitively. The constants
of a strongly connected component (an inductive type and its
constructors) depend on the same axioms; components are finished after
the ones they refer to. The cache is shared by all the constants asked
for, as the proofs share most of their lemmas. Unlike
`Lean.collectAxioms`, this walks every body itself, instead of using the
axiom lists that Lean stores in `.olean` files. -/
partial def visit (env : Environment) (v : Name) : StateM Walk Unit := do
  let i := (← get).next
  modify fun s => { s with
    next := i + 1
    index := s.index.insert v i
    low := s.low.insert v i
    stack := s.stack.push v
    onStack := s.onStack.insert v }
  for w in succs env v do
    if !(← get).index.contains w then
      visit env w
      modify fun s => { s with low := s.low.insert v (min ((s.low.get? v).getD 0) ((s.low.get? w).getD 0)) }
    else if (← get).onStack.contains w then
      modify fun s => { s with low := s.low.insert v (min ((s.low.get? v).getD 0) ((s.index.get? w).getD 0)) }
  let s ← get
  if (s.low.get? v).getD 0 == i then
    -- `v` is the root of a component: its members are on the stack above it.
    let some pos := s.stack.findIdx? (· == v) | return
    let comp := s.stack.extract pos s.stack.size
    let inComp : NameSet := comp.foldl (·.insert ·) {}
    let mut axs : NameSet := {}
    for m in comp do
      if let some (.axiomInfo _) := env.find? m then axs := axs.insert m
      for w in succs env m do
        unless inComp.contains w do
          axs := axs.union ((s.axioms.get? w).getD {})
    let found := axs
    set { s with
      stack := s.stack.extract 0 pos
      onStack := comp.foldl (·.erase ·) s.onStack
      axioms := comp.foldl (·.insert · found) s.axioms }

/-- The axioms each of the constants `names` depends on, transitively. -/
def axiomsOf (env : Environment) (names : Array Name) : Array (Array Name) :=
  let go : StateM Walk (Array (Array Name)) := names.mapM fun n => do
    let s : Walk ← get
    unless s.index.contains n do visit env n
    let s : Walk ← get
    return ((s.axioms.get? n).getD {}).toArray
  go.run' {}

end axiomwalk
