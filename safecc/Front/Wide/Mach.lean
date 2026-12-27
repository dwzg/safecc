-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.GenCall
import safecc.Compiler.Source
import safecc.C.MachineEquiv

/-!
# Runs of the lowered program on the C machine

What the simulation on the C machine (`safecc.Front.Wide.MachSim`) needs of the
lowered program: runs of one step or more (`Go`), what the frames that the
lowering puts on a continuation do with a value (`Thru`), and the calls of the
functions on 64-bit integers.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont)

/-! ## Runs -/

/-- `b` is reached from `a` by any number of steps. -/
def Go0 (c : Ctx Stmt) (a b : State × Mem) : Prop := ∃ n, (cLTS c).run n a = .ok b
/-- `b` is reached from `a` by one step or more. -/
def Go (c : Ctx Stmt) (a b : State × Mem) : Prop := ∃ n, (cLTS c).run (n + 1) a = .ok b

section
variable {c : Ctx Stmt} {a b d : State × Mem}

theorem Go0.refl : Go0 c a a := ⟨0, rfl⟩
theorem Go.go0 (h : Go c a b) : Go0 c a b := let ⟨n, h⟩ := h; ⟨n + 1, h⟩
theorem Go0.trans (h : Go0 c a b) (h' : Go0 c b d) : Go0 c a d := by
  obtain ⟨n, h⟩ := h
  obtain ⟨k, h'⟩ := h'
  exact ⟨n + k, by rw [LTS.run_add_ok h, h']⟩
theorem Go.trans (h : Go c a b) (h' : Go0 c b d) : Go c a d := by
  obtain ⟨n, h⟩ := h
  obtain ⟨k, h'⟩ := h'
  exact ⟨n + k, by rw [show n + k + 1 = n + 1 + k by omega, LTS.run_add_ok h, h']⟩
theorem Go0.then (h : Go0 c a b) (h' : Go c b d) : Go c a d := by
  obtain ⟨n, h⟩ := h
  obtain ⟨k, h'⟩ := h'
  exact ⟨n + k, by rw [Nat.add_assoc, LTS.run_add_ok h, h']⟩

/-- One step. -/
theorem Go.one {s s' : State} {m m' : Mem} (h : Machine.step c s m = .ok (s', m'))
    (hf : s.isFinal = false := by rfl) : Go c (s, m) (s', m') := by
  have hn : (cLTS c).final (s, m) = none := by
    cases s with
    | retRv v k =>
      cases k with
      | nil => cases hf
      | cons f k => rfl
    | _ => rfl
  exact ⟨0, by rw [LTS.run_succ hn (show (cLTS c).step (s, m) = .ok (s', m') from h)]; rfl⟩

/-- A run of `Machine.run`. -/
theorem Go0.ofRun : ∀ {n : Nat} {s s' : State} {m m' : Mem}, Machine.run c n s m = .ok (s', m') → Go0 c (s, m) (s', m')
  | 0, _, _, _, _, h => by cases h; exact .refl
  | n + 1, s, s', m, m', h => by
    rw [Machine.run] at h
    split at h
    · cases h; exact .refl
    · rename_i hf
      split at h
      · rename_i s1 m1 hs
        exact (Go.one hs (by simpa using hf)).go0.trans (Go0.ofRun h)
      · cases h

/-- What the interpreter gives, the machine reaches. -/
theorem Go.ofRun {α : Type} {d : Nat → M α} {s : State} {post : α → State}
    (hs : ∀ n, Machine.Sim c n (d n) s post) (hne : ∀ a, s ≠ post a) {m : Mem} {P : α → Mem → Prop}
    (h : Run False d m P) : ∃ a m', Go c (s, m) (post a, m') ∧ P a m' := by
  obtain ⟨N, ⟨hL, -⟩ | ⟨a, m', h, hp⟩⟩ := h
  · exact hL.elim
  · obtain ⟨n, hn⟩ := (hs N m).1 a m' (h N (Nat.le_refl N))
    obtain ⟨k, hk⟩ := Go0.ofRun hn
    refine ⟨a, m', ?_, hp⟩
    cases k with
    | zero => cases hk; exact absurd rfl (hne a)
    | succ k => exact ⟨k, hk⟩

theorem Go.rv {env : Env} {e : Expr} {m : Mem} {P : Value → Mem → Prop} (h : Ev False c env e m P) (k : Cont) :
    ∃ v m', Go c (.rv env e k, m) (.retRv v k, m') ∧ P v m' :=
  Go.ofRun (fun n => (Machine.simAll n).rv env e k) nofun h
theorem Go.lv {env : Env} {e : Expr} {m : Mem} {P : Pointer → Mem → Prop}
    (h : Run False (fun f => evalLv c env f e) m P) (k : Cont) :
    ∃ p m', Go c (.lv env e k, m) (.retLv p k, m') ∧ P p m' :=
  Go.ofRun (fun n => (Machine.simAll n).lv env e k) nofun h
theorem Go.call {fty : CType} {fv : Value} {vs : List Value} {m : Mem} {P : Value → Mem → Prop}
    (h : Run False (fun f => callFun c f fty fv vs) m P) (k : Cont) :
    ∃ v m', Go c (.call fty fv vs k, m) (.retRv v k, m') ∧ P v m' :=
  Go.ofRun (fun n => (Machine.simAll n).call fty fv vs k) nofun h

end

/-- What an action gives that cannot stop at a limit. -/
theorem Does.out {α : Type} {x : Act α} {m : Mem} {P : α → Mem → Prop} (h : Does False x m P) :
    ∃ a m', x m = .ok (a, m') ∧ P a m' := h.elim (·.1.elim) id

/-! ## Frames that take a value -/

/-- Given the value `w` in the memory `m`, the frames `fs` give a value and a memory as `P` says. -/
def Thru (c : Ctx Stmt) (fs : List Frame) (w : Value) (m : Mem) (P : Value → Mem → Prop) : Prop :=
  ∀ k, ∃ w' m', Go0 c (.retRv w (fs ++ k), m) (.retRv w' k, m') ∧ P w' m'

section
variable {c : Ctx Stmt} {fs fs' : List Frame} {w : Value} {m : Mem} {P Q : Value → Mem → Prop}

theorem Thru.nil (h : P w m) : Thru c [] w m P := fun _ => ⟨w, m, .refl, h⟩

theorem Thru.mono (h : Thru c fs w m P) (hpq : ∀ w' m', P w' m' → Q w' m') : Thru c fs w m Q := fun k => by
  obtain ⟨w', m', h1, h2⟩ := h k
  exact ⟨w', m', h1, hpq _ _ h2⟩

theorem Thru.append (h : Thru c fs w m P) (h' : ∀ w' m', P w' m' → Thru c fs' w' m' Q) :
    Thru c (fs ++ fs') w m Q := fun k => by
  obtain ⟨w', m', h1, h2⟩ := h (fs' ++ k)
  obtain ⟨w2, m2, h3, h4⟩ := h' w' m' h2 k
  exact ⟨w2, m2, by rw [List.append_assoc]; exact h1.trans h3, h4⟩

/-- A frame whose action gives a value. -/
theorem Thru.act {fr : Frame} {x : Act Value}
    (hs : ∀ k, Machine.step c (.retRv w (fr :: k)) = (do return .retRv (← x) k)) (h : Does False x m P) :
    Thru c [fr] w m P := fun k => by
  obtain ⟨w', m', h1, h2⟩ := h.out
  exact ⟨w', m', (Go.one (by
    show Machine.step c (.retRv w (fr :: k)) m = _
    rw [hs]; simp only [bind, StateT.bind, h1, Except.bind]; rfl)).go0, h2⟩

theorem Thru.cast {t : CType} (h : Does False (castVal c t w) m P) : Thru c [.castF t] w m P :=
  .act (fun _ => rfl) h

/-- The frames of the only argument of a call. -/
def arg1 (env : Env) (fty : CType) (p : Pointer) : List Frame := [.arg1F env [], .call2F fty (.ptr p)]
/-- The frames of the second of two arguments, the first being `w`. -/
def arg2 (env : Env) (fty : CType) (p : Pointer) (w : Value) : List Frame :=
  [.arg1F env [], .arg2F w, .call2F fty (.ptr p)]

theorem Thru.arg1 {env : Env} {fty : CType} {p : Pointer} (h : Run False (fun f => callFun c f fty (.ptr p) [w]) m P) :
    Thru c (arg1 env fty p) w m P := fun k => by
  obtain ⟨w', m', h1, h2⟩ := Go.call h k
  exact ⟨w', m', ((Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <|
    (Go.one rfl).go0.trans h1.go0), h2⟩

theorem Thru.arg2 {env : Env} {fty : CType} {p : Pointer} {w0 : Value}
    (h : Run False (fun f => callFun c f fty (.ptr p) [w0, w]) m P) :
    Thru c (arg2 env fty p w0) w m P := fun k => by
  obtain ⟨w', m', h1, h2⟩ := Go.call h k
  exact ⟨w', m', ((Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <|
    (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans h1.go0), h2⟩

end

end safecc.Front.Wide
