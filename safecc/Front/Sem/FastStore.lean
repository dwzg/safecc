-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.FastMem

/-!
# The storage of the operations on floating types, on a fast memory

The semantics has a function that gives what each operation on a floating type
leaves in the memory (`PEnv.fst`). The evaluator on an `FMem` takes one that
gives the memory after the operation (`FStore`), so that it needs no `Mem` for
it. `StEq` says that the two are the same.
-/

namespace safecc.Front.Sem.Fast

open safecc.C

/-- The memory after an operation on a floating type, or nothing if there is no
room (`FpStore`). -/
def FStore := FOp → FMem → Option FMem

/-- The storage of `PEnv.atStart`: none is needed. -/
def FStore.start : FStore := fun _ m => some m

/-- The storage of `cstStore`. -/
def FStore.cst (dm : DataModel) (st : FStore) : FStore := fun o m =>
  match o.val dm with
  | some (.flt .longDouble b) => st (.ldc b) m
  | _ => some m

/-- The storage of `PEnv.fpAt`. -/
def FStore.fpAt (dm : DataModel) (st : FStore) (e : Ast.Expr) : FStore := if (fcVal dm e).isSome then st.cst dm else st

/-- The storage of `PEnv.trAt`. -/
def FStore.trAt (dm : DataModel) (σ : PEnv) (st : FStore) (t : CType) (e : Ast.Expr) : FStore :=
  if (trCst dm σ.ecs t e).isSome then .start else st

/-- The fast storage `fs` is `st`. -/
class StEq (fs : FStore) (st : FpStore) : Prop where
  eq : ∀ o m, (fs o m).map FMem.mem = (st o m.mem).map (leave m.mem)

variable {dm : DataModel} {fs : FStore} {σ : PEnv}

instance : StEq .start (fun _ _ => some []) := ⟨fun _ m => by simp [FStore.start, leave]⟩

instance StEq.cst {st : FpStore} [h : StEq fs st] : StEq (fs.cst dm) (cstStore dm st) := ⟨fun o m => by
  unfold FStore.cst cstStore
  rcases o.val dm with _ | (_ | ⟨(_ | _ | _), b⟩) <;> first | exact h.eq _ m | simp [leave]⟩

instance StEq.fpAt [h : StEq fs σ.fst] (e : Ast.Expr) : StEq (fs.fpAt dm e) (σ.fpAt dm e).fst := by
  unfold FStore.fpAt PEnv.fpAt
  dsimp only
  split
  · exact StEq.cst
  · exact h

instance StEq.atStart : StEq .start σ.atStart.fst := inferInstanceAs (StEq .start (fun _ _ => some []))

instance StEq.trAt [h : StEq fs σ.fst] (t : CType) (e : Ast.Expr) : StEq (fs.trAt dm σ t e) (σ.trAt dm t e).fst := by
  unfold FStore.trAt PEnv.trAt
  split
  · exact StEq.atStart
  · exact h

/-- The storage in the initializers of objects with static storage duration that
are not computed at translation: there are no operations in them (§6.7.9p4). -/
def FStore.no : FStore := fun _ _ => none

instance : StEq .no (fun _ _ => none) := ⟨fun _ _ => rfl⟩

theorem StEq.of {σ' : PEnv} [h : StEq fs σ.fst] (e : σ'.fst = σ.fst) : StEq fs σ'.fst := by rw [e]; exact h

instance StEq.tagsS [StEq fs σ.fst] (s : Ast.Stmt) : StEq fs (tagsS dm σ s).fst := StEq.of (σ := σ) (by rw [tagsS_eq]; rfl)

instance StEq.fwdTag [StEq fs σ.fst] (k : CompositeKind) (x : String) : StEq fs (σ.fwdTag k x).fst :=
  StEq.of (σ := σ) (by rw [PEnv.fwdTag_eq]; rfl)

instance StEq.bind [h : StEq fs σ.fst] (x : String) (d : PDen) : StEq fs (σ.bind x d).fst := h

instance StEq.enter [h : StEq fs σ.fst] : StEq fs σ.enter.fst := h

end safecc.Front.Sem.Fast
