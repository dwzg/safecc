-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Raw

/-!
# The frames of the raw machine's calls

A call takes the frame the platform gives its function (`Platform.frame`,
`Raw.pushFrame`) and gives it back when it returns (`Raw.popFrame`): only
the memory's count of the bytes in use (`Mem.frames`) changes. These are
the facts the proofs of the passes need about it.
-/

namespace safecc.Compiler.Raw

open safecc.C (Ctx Fun)

variable {B : Type} (ctx : Ctx B)

/-- The memory after the frame of a call of `f` is taken. -/
def framed (f : Fun B) (M : Mem) : Mem :=
  { M with frames := M.frames + ctx.platform.frame f.name }

/-- The memory after the frame of a call of `f` is given back. -/
def unframed (f : Fun B) (M : Mem) : Mem :=
  { M with frames := M.frames - ctx.platform.frame f.name }

/-- The frame of a call fits the room for frames. -/
def FrameFits (f : Fun B) (M : Mem) : Prop :=
  M.frames + ctx.platform.frame f.name ≤ ctx.platform.frameRoom

variable {ctx}

theorem bind_eq {α β : Type} (x : Act α) (g : α → Act β) (M : Mem) :
    (x >>= g) M = (match x M with
      | .ok (a, M1) => g a M1
      | .error e => .error e) := by
  show (do let (a, M1) ← x M; g a M1) = _
  cases x M <;> rfl

theorem pushFrame_ok {f : Fun B} {M M' : Mem} {u : Unit} (h : pushFrame ctx f M = .ok (u, M')) :
    FrameFits ctx f M ∧ M' = framed ctx f M := by
  unfold pushFrame at h
  have e : ∀ {β : Type} (g : Mem → Act β), (get >>= g) M = g M M := fun _ => rfl
  rw [e] at h
  by_cases hc : ctx.platform.frameRoom < M.frames + ctx.platform.frame f.name
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h
    cases h
    exact ⟨Nat.le_of_not_lt hc, rfl⟩

theorem pushFrame_of {f : Fun B} {M : Mem} (h : FrameFits ctx f M) :
    pushFrame ctx f M = .ok ((), framed ctx f M) := by
  unfold pushFrame
  have e : ∀ {β : Type} (g : Mem → Act β), (get >>= g) M = g M M := fun _ => rfl
  rw [e]
  simp only [show ¬ctx.platform.frameRoom < M.frames + ctx.platform.frame f.name from
    Nat.not_lt_of_le h, ↓reduceIte]
  rfl

theorem popFrame_eq (f : Fun B) (M : Mem) : popFrame ctx f M = .ok ((), unframed ctx f M) := rfl

/-- What a successful `lookupFun` found: the function of the slot at the
address, whose frame fits. -/
theorem lookupFun_ok {a : Nat} {M M' : Mem} {f : Fun B} (h : lookupFun ctx a M = .ok (f, M')) :
    ∃ id, ctx.funcs.find? (fun x => (M.slots[x.1]?.map (·.base)) == some a) = some (id, f) ∧
      FrameFits ctx f M ∧ M' = framed ctx f M := by
  unfold lookupFun at h
  have e : ∀ {β : Type} (g : Mem → Act β), (get >>= g) M = g M M := fun _ => rfl
  rw [e] at h
  revert h
  cases hl : ctx.funcs.find? (fun x => (M.slots[x.1]?.map (·.base)) == some a) with
  | none => intro h; cases h
  | some e =>
    obtain ⟨id, g⟩ := e
    intro h
    dsimp only at h
    rw [bind_eq] at h
    revert h
    cases hp : pushFrame ctx g M with
    | error x => intro h; cases h
    | ok p =>
      obtain ⟨u, M1⟩ := p
      intro h
      cases h
      obtain ⟨hc, rfl⟩ := pushFrame_ok hp
      exact ⟨id, rfl, hc, rfl⟩

/-- `lookupFun` when the search finds `f` and its frame fits. -/
theorem lookupFun_of {a : Nat} {M : Mem} {id : Nat} {f : Fun B}
    (h : ctx.funcs.find? (fun x => (M.slots[x.1]?.map (·.base)) == some a) = some (id, f))
    (hc : FrameFits ctx f M) : lookupFun ctx a M = .ok (f, framed ctx f M) := by
  unfold lookupFun
  have e : ∀ {β : Type} (g : Mem → Act β), (get >>= g) M = g M M := fun _ => rfl
  rw [e]
  simp only [h]
  rw [bind_eq, pushFrame_of hc]
  rfl

end safecc.Compiler.Raw
