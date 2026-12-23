-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Types

/-!
# The qualifiers of an object

The type qualifiers of the fragment (§6.7.3): whether the type of an
object, a member or what a typedef name names is `const`-qualified and
whether it is `volatile`-qualified. `restrict` qualifies pointers only
(§6.7.3p2), does not change the meaning of a program (§6.7.3p8), and is
not of the fragment.
-/

namespace safecc.Front.Sem

open safecc.C

/-- The qualifiers of the type of an object (§6.7.3p1, p5): whether it is
`const`-qualified, and whether it is `volatile`-qualified. -/
structure Qual where
  const : Bool := false
  volatile : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The qualifiers of both (§6.7.3p5, §6.5.2.3p3, §6.5.15p6): those of a
type named with the qualifiers `a`, of which another specifier, the type
of the structure an object is a member of, or the type of the other
operand has the qualifiers `b`. -/
def Qual.or (a b : Qual) : Qual := ⟨a.const || b.const, a.volatile || b.volatile⟩

/-- The qualifiers `c` of the type a pointer points to (§6.7.6.1p2). -/
abbrev Qual.quals (c : Qual) : Quals := { const := c.const, volatile := c.volatile }

/-- The qualifiers of the object that a pointer to a type with the
qualifiers `q` points to (§6.5.3.2p4, §6.7.6.1p2). -/
abbrev Qual.of (q : Quals) : Qual := ⟨q.const, q.volatile⟩

@[simp] theorem Qual.or_const (a b : Qual) : (a.or b).const = (a.const || b.const) := rfl
@[simp] theorem Qual.or_volatile (a b : Qual) : (a.or b).volatile = (a.volatile || b.volatile) := rfl
@[simp] theorem Qual.or_none (a : Qual) : a.or {} = a := by cases a; simp [Qual.or]
@[simp] theorem Qual.none_or (a : Qual) : Qual.or {} a = a := by cases a; simp [Qual.or]

theorem Qual.or_assoc (a b c : Qual) : (a.or b).or c = a.or (b.or c) := by
  simp [Qual.or, Bool.or_assoc]

end safecc.Front.Sem
