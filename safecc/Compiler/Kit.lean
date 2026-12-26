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
    v.num? = some a ∧ m = m' := by
  cases v with
  | int k x => cases h; exact ⟨rfl, rfl⟩
  | byte k x t =>
    cases t with
    | prov id => cases h; exact ⟨rfl, rfl⟩
    | indet => cases h
  | _ => cases h

theorem asPromInt_ok {v : Value} {a : Int} {m m' : Mem} (h : asPromInt v m = .ok (a, m')) :
    (∃ k, v = .int k a) ∧ m' = m := by
  cases v with
  | int k x => cases h; exact ⟨⟨k, rfl⟩, rfl⟩
  | _ => cases h

theorem asIntFor_int (k k' : IntKind) (x : Int) : asIntFor k (.int k' x) = pure x := by
  unfold asIntFor; split <;> rfl

theorem opLeft_ok {dm : DataModel} {ck : IntKind} {v : Value} {a : Int} {m m' : Mem}
    (h : opLeft dm ck v m = .ok (a, m')) : opLeft? dm ck v = some a ∧ m' = m := by
  unfold opLeft at h
  cases hx : opLeft? dm ck v with
  | some x => rw [hx] at h; cases h; exact ⟨rfl, rfl⟩
  | none =>
    rw [hx] at h
    cases v with
    | byte k x t => cases t <;> cases h
    | _ => cases h

theorem opLeft_of {dm : DataModel} {ck : IntKind} {v : Value} {a : Int}
    (h : opLeft? dm ck v = some a) (m : Mem) : opLeft dm ck v m = .ok (a, m) := by
  unfold opLeft
  rw [h]; rfl

/-- The operand converted by a cast is the integer that the operation takes. -/
theorem castVal_opLeft {B : Type} (ctx : Ctx B) {ck : IntKind} {v : Value} {a : Int}
    (h : opLeft? ctx.dm ck v = some a) (m : Mem) :
    castVal ctx (.int ck) v m = .ok (.int ck a, m) := by
  cases v with
  | int k x => cases h; cases ck <;> rfl
  | byte k x t =>
    cases t with
    | indet => cases h
    | prov i =>
      simp only [opLeft?] at h
      split at h
      · cases h
      · rename_i hc
        cases h
        cases ck <;> first | rfl | exact absurd rfl hc
  | _ => cases h

/-- The number of a value, if it has one, is what `asInt` gives. -/
theorem asInt_num {v : Value} {a : Int} (h : v.num? = some a) (m : Mem) : asInt v m = .ok (a, m) := by
  cases v with
  | int k x => cases h; rfl
  | byte k x t =>
    cases t with
    | prov id => cases h; rfl
    | indet => cases h
  | _ => cases h

/-- And `truth` its comparison with 0 (§6.8.4.1p2). -/
theorem truth_num {v : Value} {a : Int} (h : v.num? = some a) (m : Mem) : truth v m = .ok (a != 0, m) := by
  cases v with
  | int k x => cases h; rfl
  | byte k x t =>
    cases t with
    | prov id => cases h; rfl
    | indet => cases h
  | _ => cases h

theorem castVal_num {B : Type} {ctx : Ctx B} {k : IntKind} (hk : k.isChar = false) {v : Value} {a : Int}
    (h : v.num? = some a) (m : Mem) : castVal ctx (.int k) v m = .ok (.int k (ctx.dm.convert k a), m) := by
  cases v with
  | int ks x => cases h; cases k <;> rfl
  | byte ks x t =>
    cases t with
    | prov id => cases h; cases k <;> first | rfl | cases hk
    | indet => cases h
  | _ => cases h

/-! ## Integers read from bytes -/

/-- What an integer read from bytes is: a plain one, or one of character type
that carries its byte. -/
theorem decodeIntVal_ok {dm : DataModel} {k : IntKind} {bs : List MemByte} {v : Value}
    (h : decodeIntVal dm k bs = .ok v) :
    (∃ x, v = .int k x ∧ Mem.decodeInt dm k bs = .ok x) ∨
      ∃ x t, v = .byte k x t ∧ k.isChar = true ∧ Mem.byteTag dm k bs = some (x, t) := by
  unfold decodeIntVal at h
  split at h
  · rename_i x t ht
    cases h
    split at ht
    · rename_i hc
      exact .inr ⟨x, t, rfl, hc, ht⟩
    · cases ht
  · cases hd : Mem.decodeInt dm k bs with
    | error e => rw [hd] at h; cases h
    | ok x => rw [hd] at h; cases h; exact .inl ⟨x, rfl, rfl⟩

/-- What a character type reads from a byte that a value carries, as a number
(`Mem.byteTag`, §6.2.6.2). -/
theorem decodeInt_tag {dm : DataModel} {k : IntKind} (hk : k.isChar = true) {bs : List MemByte} {x : Int}
    {t : ByteTag} (h : Mem.byteTag dm k bs = some (x, t)) :
    t = .indet ∧ Mem.decodeInt dm k bs = .error .uninitialized ∨
      ∃ i, t = .prov i ∧ Mem.decodeInt dm k bs = .ok x := by
  have hb : k ≠ .bool := by rintro rfl; cases hk
  unfold Mem.byteTag at h
  split at h
  · rename_i v i
    cases h
    exact .inr ⟨i, rfl, by
      simp [Mem.decodeInt, Mem.byteValues, bind, Except.bind, pure, Except.pure, hb, Mem.leValue]⟩
  · cases h
    exact .inl ⟨rfl, rfl⟩
  · cases h

/-- Whether a value is an integer of kind `k`, with or without a byte. -/
def _root_.safecc.C.Value.hasKind (v : Value) (k : IntKind) : Prop :=
  (∃ x, v = .int k x) ∨ ∃ x t, v = .byte k x t

theorem castVal_int_byte {B : Type} {ctx : Ctx B} {k k' : IntKind} {x : Int} {t : ByteTag} :
    castVal ctx (.int k) (.byte k' x t) = (if k.isChar then pure (.byte k (ctx.dm.convert k x) t)
      else tagInt x t >>= fun x => pure (.int k (ctx.dm.convert k x))) := by
  cases k <;> rfl

theorem decodeIntVal_encodeInt (dm : DataModel) (k : IntKind) (s : Nat) (x : Int) :
    decodeIntVal dm k (Mem.encodeInt s x) = .int k <$> Mem.decodeInt dm k (Mem.encodeInt s x) := by
  unfold decodeIntVal
  rw [Mem.byteTag_encodeInt, ite_self]

/-- An integer of no character type is its number (`Interp.decodeIntVal`). -/
theorem decodeIntVal_num {dm : DataModel} {k : IntKind} {bs : List MemByte} (h : k.isChar = false) :
    decodeIntVal dm k bs = .int k <$> Mem.decodeInt dm k bs := by
  unfold decodeIntVal
  rw [h]; rfl

/-- A stored byte carries something (`Mem.tagByte`), and a read of character
type gets it. -/
theorem decodeIntVal_tagByte {dm : DataModel} {k : IntKind} (hk : k.isChar = true)
    (x : Int) (t : ByteTag) : ∃ y, decodeIntVal dm k [Mem.tagByte x t] = .ok (.byte k y t) := by
  unfold decodeIntVal
  rw [ite_eq_left hk]
  cases t <;> exact ⟨_, rfl⟩

/-- Reading an integer from a byte that has not been stored to is undefined
(§6.3.2.1p2). -/
theorem decodeIntVal_uninit (dm : DataModel) (k : IntKind) (rest : List MemByte) :
    decodeIntVal dm k (.uninit :: rest) = .error .uninitialized := by
  have h : Mem.byteTag dm k (.uninit :: rest) = none := by
    unfold Mem.byteTag; split <;> simp_all
  unfold decodeIntVal
  rw [h, ite_self]
  simp [Mem.decodeInt, Mem.byteValues, bind, Except.bind, Functor.map, Except.map]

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
@[simp] theorem volatileRead_map : volatileRead (mapCtx g ctx) = volatileRead ctx := rfl
@[simp] theorem volatileWrite_map : volatileWrite (mapCtx g ctx) = volatileWrite ctx := rfl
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
