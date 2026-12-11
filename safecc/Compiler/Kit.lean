-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# Proof kit shared by the compiler passes

* Lemmas for running primitive actions (`Act`).
* Programs whose function bodies are translated (`mapProg`): they start up
  exactly as the original program, with the context mapped (`mapCtx`), and
  every primitive action that does not look up a function body behaves the
  same in both contexts.
-/

namespace safecc.Compiler.Kit

open safecc.C
open safecc.C.Interp

/-! ## Actions -/

theorem Act_bind_apply {α β : Type} (x : Act α) (d : α → Act β) (m : Mem) :
    (x >>= d) m =
      (match x m with
       | .ok (a, m') => d a m'
       | .error f => .error f) := by
  show (do let (a, m') ← x m; d a m') = _
  cases x m <;> rfl

theorem bind_ok {α β : Type} {x : Act α} {f : α → Act β} {m m' : Mem} {b : β}
    (h : (x >>= f) m = .ok (b, m')) : ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m') := by
  rw [Act_bind_apply] at h
  revert h
  cases x m with
  | error e => intro h; cases h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem bind_ok_of {α β : Type} {x : Act α} {f : α → Act β} {m m1 m' : Mem} {a : α} {b : β}
    (h1 : x m = .ok (a, m1)) (h2 : f a m1 = .ok (b, m')) : (x >>= f) m = .ok (b, m') := by
  rw [Act_bind_apply, h1]; exact h2

theorem pure_ok {α : Type} {a b : α} {m m' : Mem} (h : (pure a : Act α) m = .ok (b, m')) :
    a = b ∧ m = m' := by
  cases h; exact ⟨rfl, rfl⟩

theorem asInt_ok {v : Value} {a : Int} {m m' : Mem} (h : asInt v m = .ok (a, m')) :
    (∃ k, v = .int k a) ∧ m = m' := by
  cases v with
  | int k x => cases h; exact ⟨⟨k, rfl⟩, rfl⟩
  | _ => cases h

/-! ## Translated function bodies -/

/-- What a successful `pushFrame` did: the frame fits and is counted. -/
theorem pushFrame_ok {B : Type} {ctx : Ctx B} {f : Fun B} {m m' : Mem} {u : Unit}
    (h : pushFrame ctx f m = .ok (u, m')) :
    m.frames + ctx.platform.frame f.name ≤ ctx.platform.frameRoom ∧
      m' = { m with frames := m.frames + ctx.platform.frame f.name } := by
  unfold pushFrame at h
  have e : ∀ {β : Type} (k : Mem → Act β), (get >>= k) m = k m m := fun _ => rfl
  rw [e] at h
  by_cases hc : ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h
    cases h
    exact ⟨Nat.le_of_not_lt hc, rfl⟩

section
variable {A B : Type} (g : A → B)

/-- A function with its body translated. -/
def mapFun (f : Fun A) : Fun B := { f with body := g f.body }

/-- The context of a program with translated function bodies. -/
def mapCtx (ctx : Ctx A) : Ctx B :=
  { ctx with funcs := ctx.funcs.map fun (id, f) => (id, mapFun g f) }

/-- A program with translated function bodies. -/
def mapProg (p : Prog A) : Prog B := { p with funs := p.funs.map (mapFun g) }

variable (ctx : Ctx A)

/-! The primitive actions that do not look up functions do not depend on
the function bodies. -/

@[simp] theorem constVal_map : constVal (mapCtx g ctx) = constVal ctx := rfl
@[simp] theorem lookupVar_map : lookupVar (mapCtx g ctx) = lookupVar ctx := rfl
@[simp] theorem funcVal_map : funcVal (mapCtx g ctx) = funcVal ctx := rfl
@[simp] theorem memberPtr_map : memberPtr (mapCtx g ctx) = memberPtr ctx := rfl
@[simp] theorem loadVal_map : loadVal (mapCtx g ctx) = loadVal ctx := rfl
@[simp] theorem unopVal_map : unopVal (mapCtx g ctx) = unopVal ctx := rfl
@[simp] theorem castVal_map : castVal (mapCtx g ctx) = castVal ctx := rfl
@[simp] theorem binopVal_map : binopVal (mapCtx g ctx) = binopVal ctx := rfl
@[simp] theorem ptrAddVal_map : ptrAddVal (mapCtx g ctx) = ptrAddVal ctx := rfl
@[simp] theorem ptrDiffVal_map : ptrDiffVal (mapCtx g ctx) = ptrDiffVal ctx := rfl
@[simp] theorem assignVal_map : assignVal (mapCtx g ctx) = assignVal ctx := rfl
@[simp] theorem loadInt_map : Interp.loadInt (mapCtx g ctx) = Interp.loadInt ctx := rfl
@[simp] theorem loadPtr_map : Interp.loadPtr (mapCtx g ctx) = Interp.loadPtr ctx := rfl
@[simp] theorem assignOpVal_map : assignOpVal (mapCtx g ctx) = assignOpVal ctx := rfl
@[simp] theorem ptrAssignAddVal_map : ptrAssignAddVal (mapCtx g ctx) = ptrAssignAddVal ctx := rfl
@[simp] theorem volatileLoad_map : volatileLoad (mapCtx g ctx) = volatileLoad ctx := rfl
@[simp] theorem volatileStore_map : volatileStore (mapCtx g ctx) = volatileStore ctx := rfl
@[simp] theorem allocObjects_map : allocObjects (mapCtx g ctx) = allocObjects ctx := rfl
@[simp] theorem uninitVar_map : uninitVar (mapCtx g ctx) = uninitVar ctx := rfl

theorem leaveFun_map (fd : Fun A) : leaveFun (mapCtx g ctx) (mapFun g fd) = leaveFun ctx fd := rfl

theorem lookup_map_mapFun (l : List (AllocId × Fun A)) (id : AllocId) :
    (l.map fun (i, f) => (i, mapFun g f)).lookup id = (l.lookup id).map (mapFun g) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i, f⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    cases h : id == i <;> simp [ih]

theorem lookupFun_map {p : Pointer} {m m' : Mem} {fd : Fun A}
    (h : lookupFun ctx p m = .ok (fd, m')) :
    lookupFun (mapCtx g ctx) p m = .ok (mapFun g fd, m') := by
  unfold lookupFun at h ⊢
  cases hp : p.prov with
  | empty => simp [hp] at h; cases h
  | alloc id =>
    simp only [hp] at h ⊢
    simp only [mapCtx, lookup_map_mapFun]
    cases hf : ctx.funcs.lookup id <;> cases ha : m.allocs[id]? <;>
      simp [hf, ha, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h ⊢
    all_goals (split at h <;> simp_all)
    · obtain ⟨u, m1, h1, h2⟩ := bind_ok (x := pushFrame ctx _) h
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      exact bind_ok_of (x := pushFrame ctx _) h1 rfl
    · cases h

theorem enterFun_map {fty : CType} {fv : Value} {vs : List Value} {m m' : Mem}
    {r : Fun A × Env × List AllocId} (h : enterFun ctx fty fv vs m = .ok (r, m')) :
    enterFun (mapCtx g ctx) fty fv vs m = .ok ((mapFun g r.1, r.2.1, r.2.2), m') := by
  unfold enterFun at h ⊢
  obtain ⟨p, m1, h1, h⟩ := bind_ok h
  obtain ⟨fd, m2, h2, h⟩ := bind_ok h
  obtain ⟨r', m3, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact bind_ok_of h1 (bind_ok_of (lookupFun_map g ctx h2) (bind_ok_of h3 rfl))

end

theorem funcs_map {A B : Type} (g : A → B) (ids : List AllocId) (fs : List (Fun A)) :
    (ids.zip fs.reverse).map (fun x => (x.1, mapFun g x.2)) =
      ids.zip (fs.map (mapFun g)).reverse := by
  rw [← List.map_reverse, List.zip_map_right]
  rfl

/-- A program with translated bodies starts up exactly as the original:
the same memory and addresses, and the mapped context. -/
theorem startProgram_map {A B : Type} (g : A → B) (t : safecc.Target) (prog : Prog A)
    (pf : Platform) :
    startProgram t (mapProg g prog) pf =
      (fun (r : Ctx A × Mem × Pointer) => (mapCtx g r.1, r.2.1, r.2.2)) <$>
        startProgram t prog pf := by
  have hn : (prog.funs.map (mapFun g)).map (·.name) = prog.funs.map (·.name) := by
    simp [mapFun, Function.comp_def]
  have h1 : (mapProg g prog).composites = prog.composites := rfl
  have h2 : (mapProg g prog).globals = prog.globals := rfl
  have h3 : (mapProg g prog).main = prog.main := rfl
  have h4 : (mapProg g prog).funs = prog.funs.map (mapFun g) := rfl
  simp only [startProgram, initProgram, hn, h1, h2, h3, h4]
  cases startup t.dataModel t.xlen prog.composites prog.globals (prog.funs.map (·.name)) pf with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    simp only [mapCtx]
    split <;> simp only [funcs_map]

end safecc.Compiler.Kit
