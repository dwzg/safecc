-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Entry

/-!
# The safe profile: the check is sound for the interpreter

A program the check accepts stops only for a reason the profile permits
(`BenignS`): out of fuel, out of room, or at an arithmetic operator
applied where it is undefined. The proof follows the interpreter, by
induction on its fuel (`SoundAll`): an expression of type `τ` checked in a
scope that holds evaluates to a value of type `τ` in a memory of which the
scope the check returns holds; a statement leaves by a way the check
foresaw, with that way's scope; a call returns a value of the function's
return type and leaves every object there was an object of its type, with
what was assigned still assigned. An argument for a parameter of pointer
type evaluates to a pointer to an object of the caller (`sound_ptr`,
`PtrOK`), which is assigned where the function is called (`argOK_valOK`).
An argument for a parameter declared with `__counted_by` evaluates to a
pointer that is good for every count the check's bound allows (`PtrArg`),
and the argument for the count to a value within that bound, so the
function is called with as many elements as its count says (`CntArgs`);
in it, a subscript of the pointer with an index checked against the count
designates one of them (`sound_lv`).
A value of a structure type is the bytes of an object of the type with an
integer in every integer object (`HasTy`, `AggVal`): what a read of an
assigned structure gives, and what a store, a parameter and a `return`
take.
An access to a device register that the check allows is one to a device
of the platform (`DevOK`): no allocation is exposed (`Hid`, part of
`FunMem`), so the pointer made from the constant has no provenance
(§6.3.2.3p5) and the access reaches the device (`volatileLoad_dev`,
`volatileStore_dev`); it changes only the trace of the memory.
A loop the check follows iteration by iteration (`sound_unroll`) is
proved by induction on the check's budget: in each iteration the
counter's allocation is hidden from the typing (`Typing.hide`), so the
body keeps it and the counter still holds the value the check knows.
A `goto` leaves a statement with a scope the check recorded (`OutOK`,
`Out.gotos`); the statement that catches it runs again from the label,
which it reaches with at least the label's entry (`sound_catch`), and a
statement entered at one of its labels with that entry ends as the
check says (`SoundAll.goto`, `sound_goto`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

theorem exc_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem exc_map {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

/-- The address of an object as an argument for a parameter that is not an
out-parameter, as `chkArgs` checks it: as `chkPtr` does. -/
theorem inAddr_eq (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope)
    (dev : Nat → Nat → Bool) (outs : Sig) (Γ : Scope) (q : Quals) (U : CType)
    (nd : Option Bound) (lv : Expr) :
    (if nd ≠ none ∧ (constElem lv).isSome = true then
      match lv with
      | .deref (.ptrAdd te (.decay lv) (.intConst k K)) => do
        let r ← chkLv dm tenv funs G dev outs Γ lv
        (tailPlace dm q U nd te k K r.1 r.2).map fun r => (r.1, r.2, ([] : Fills))
      | _ => .error "an argument for a pointer that is not in the profile"
    else if Bound.one nd = true then
      match lv with
      | .var x => (addrVar Γ q U x).map fun r => (r.1, r.2, ([] : Fills))
      | lv => do
        let r ← chkLv dm tenv funs G dev outs Γ lv
        (addrPlace q U r.1 r.2).map fun r => (r.1, r.2, ([] : Fills))
    else .error "the address of one object is passed for more elements than one") =
      (chkPtr dm tenv funs G dev outs Γ q U nd (.addrOf lv)).map fun r => (r.1, r.2, []) := by
  unfold chkPtr
  split
  · split
    · simp only [bind, Except.bind]
      split <;> rfl
    · rename_i hn
      split
      · exact (hn _ _ _ _ rfl).elim
      · rfl
  split
  · cases lv <;> try rfl
    all_goals
      simp only [bind, Except.bind]
      split <;> rfl
  · rfl

/-- An argument loaded for a parameter that is not filled: as `chkPtr`
checks it. -/
theorem argLoad_eq (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope)
    (dev : Nat → Nat → Bool) (outs : Sig) (Γ : Scope) (q qx : Quals) (U Ux : CType)
    (nd : Option Bound) (x : Ident) :
    (passPtr dm tenv Γ q U nd x).map (fun r => (r.1, r.2, ([] : Fills))) =
      (chkPtr dm tenv funs G dev outs Γ q U nd (.load (.pointer qx Ux) (.var x))).map
        fun r => (r.1, r.2, []) := by
  unfold chkPtr
  rfl

/-! ## Values and types -/

/-- `q` is a null pointer (§6.3.2.3p3), or it points to a subobject of
type `U` (`Sub`) of an object of static storage duration (§6.2.4p3): the
one at position `i` of the objects of static storage duration of the
program, `G` as the check has them and `ctx.globals` as start-up has
allocated them, an object that is not of pointer type and that the
program assigns from its start; writable unless `c`. What a function
returns as a pointer (`Ty.ptr`): it says nothing of the memory, which the
caller looks at where it holds the pointer (`StaticP.pointee`). -/
def StaticP (ctx : Ctx Stmt) (G : Scope) (U : CType) (c : Bool) (q : Pointer) : Prop :=
  q = Pointer.null ∨ ∃ (i : Nat) (w : Var) (x : Ident) (id : AllocId) (base o : Nat), G[i]? = some w ∧
    ctx.globals[i]? = some (x, ⟨.alloc id, base⟩) ∧ isPtr w.ty = false ∧ w.hidden = false ∧
    w.init = true ∧ w.adr = none ∧ Sub ctx.dm ctx.tenv w.ty o U ∧ q = ⟨.alloc id, base + o⟩ ∧
    (c = false → w.ro = false)

/-- The value `v` has the type `τ` of the profile: an integer of the
kind, the bytes of a value of the structure type (`AggVal`), or a pointer
that is null or to an object of static storage duration (`StaticP`). -/
def HasTy (ctx : Ctx Stmt) (G : Scope) : Ty → Value → Prop
  | .int k, v => ∃ x, v = .int k x
  | .void, _ => True
  | .agg T, v => ∃ bs, v = .agg bs ∧ AggVal ctx.dm ctx.tenv T bs
  | .ptr q U, v => ∃ qv, v = .ptr qv ∧ StaticP ctx G U q.const qv

theorem HasTy.mk_int {ctx : Ctx Stmt} {G : Scope} (k : IntKind) (x : Int) :
    HasTy ctx G (.int k) (.int k x) :=
  show ∃ y, Value.int k x = .int k y from ⟨x, rfl⟩

theorem HasTy.elim_int {ctx : Ctx Stmt} {G : Scope} {k : IntKind} {v : Value}
    (h : HasTy ctx G (.int k) v) :
    ∃ x, v = .int k x := h

theorem HasTy.int {ctx : Ctx Stmt} {G : Scope} {τ : Ty} {v : Value} (h : HasTy ctx G τ v)
    (hi : τ.isInt = true) : ∃ k x, v = .int k x := by
  cases τ with
  | int k => exact ⟨k, h⟩
  | void => cases hi
  | agg T => cases hi
  | ptr q U => cases hi

theorem ofCType_cases {t : CType} {τ : Ty} (h : Ty.ofCType t = some τ) :
    (∃ k, t = .int k ∧ τ = .int k) ∨ (t = .void ∧ τ = .void) ∨
      (∃ tag, t = .composite .struct tag ∧ τ = .agg (.composite .struct tag)) ∨
      ∃ q U, t = .pointer q U ∧ τ = .ptr q U := by
  cases t with
  | int k => cases h; exact .inl ⟨k, rfl, rfl⟩
  | void => cases h; exact .inr (.inl ⟨rfl, rfl⟩)
  | composite ck tag =>
    cases ck with
    | struct => cases h; exact .inr (.inr (.inl ⟨tag, rfl, rfl⟩))
    | union => simp [Ty.ofCType] at h
  | pointer q U => cases h; exact .inr (.inr (.inr ⟨q, U, rfl, rfl⟩))
  | _ => simp [Ty.ofCType] at h

/-- What the check of a function establishes (§6.9.1). -/
theorem chkFun_ok {dm : DataModel} {tenv : TypeEnv} {funs : List FunDef} {G : Scope}
    {dev : Nat → Nat → Bool} {outs : Sig} {main : Ident} {fd : FunDef}
    (h : chkFun dm tenv funs G dev outs main fd = .ok ()) :
    ∃ ret ps o, Ty.ofCType fd.ret = some ret ∧ (fd.params.map (·.1)).Nodup ∧
      declVars dm tenv true fd.params = .ok ps ∧
      countsOk fd.counts (ps.map (Var.count fd.counts)) = true ∧
      outsOk dm tenv (outs fd.name) (ps.map (Var.count fd.counts)) = true ∧
      chkStmt dm tenv funs G dev outs ret []
        (Scope.placeLin (moveParams fd.counts fd.body
          ((ps.map (Var.count fd.counts)).map (Var.outify (outs fd.name))) ++ G)) fd.body = .ok o ∧
      o.brk = none ∧ o.cont = none ∧ o.gotos = [] ∧
      (∀ Δ, o.norm = some Δ → Scope.globsOk G Δ = true ∧ Scope.outsDone dm tenv (outs fd.name) Δ = true ∧
        (ret = .void ∨ (fd.name = main ∧ ret = .int .int))) ∧
      (∀ Δ, Δ ∈ o.rets → Scope.outsDone dm tenv (outs fd.name) Δ = true) := by
  unfold chkFun at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i ret hret
    split at h
    · cases h
    · rename_i hnd
      cases hps : declVars dm tenv true fd.params with
      | error e => simp [Except.mapError, hps] at h
      | ok ps =>
        cases hco : countsOk fd.counts (ps.map (Var.count fd.counts)) with
        | false => simp [Except.mapError, hps, hco] at h
        | true =>
        cases hos : outsOk dm tenv (outs fd.name) (ps.map (Var.count fd.counts)) with
        | false => simp [Except.mapError, hps, hco, hos] at h
        | true =>
        cases hb : chkStmt dm tenv funs G dev outs ret []
          (Scope.placeLin (moveParams fd.counts fd.body
            ((ps.map (Var.count fd.counts)).map (Var.outify (outs fd.name))) ++ G)) fd.body with
        | error e =>
          simp only [Except.mapError, hps, hco, hos, hb] at h
          simp at h
        | ok o =>
          simp only [Except.mapError, hps, hco, hos, hb, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at h
          split at h
          · cases h
          · rename_i hbc
            split at h
            · cases h
            · rename_i hgo
              split at h
              · cases h
              · rename_i hend
                split at h
                · cases h
                · rename_i hfull
                  split at h
                  · cases h
                  · rename_i hn
                    have hfa : (o.norm.all (Scope.outsDone dm tenv (outs fd.name)) &&
                        o.rets.all (Scope.outsDone dm tenv (outs fd.name))) = true := by simpa using hfull
                    obtain ⟨hf1, hf2⟩ := Bool.and_eq_true _ _ ▸ hfa
                    refine ⟨ret, ps, o, hret, by simpa using hnd, rfl, hco, hos,
                      hb, ?_, ?_,
                      by simpa using hgo, fun Δ hΔ => ⟨?_, ?_, ?_⟩, fun Δ hΔ => ?_⟩
                    · cases hbr : o.brk with
                      | none => rfl
                      | some _ => simp [hbr] at hbc
                    · cases hco : o.cont with
                      | none => rfl
                      | some _ => simp [hco] at hbc
                    · simpa [hΔ, chkEnd] using hend
                    · simpa [hΔ] using hf1
                    · by_cases hv : ret = .void
                      · exact .inl hv
                      · exact .inr (by simpa [hΔ, hv] using hn)
                    · exact List.all_eq_true.1 hf2 Δ hΔ
  · cases h

/-! ## The statement of soundness -/

/-- The accesses to device registers that the check allows (`dev`) are
accesses to device registers of the platform (`inDevice`). -/
def DevOK (ctx : Ctx Stmt) (dev : Nat → Nat → Bool) : Prop :=
  ∀ a s, dev a s = true → inDevice ctx.platform a s = true

section

variable (ctx : Ctx Stmt) (funs : List FunDef) (G : Scope) (dev : Nat → Nat → Bool)
  (outs : Sig)

/-- After an expression of type `τ`: its value has the type, the scope
the check returned holds, and what the function did not allocate itself
is as it was (`Frame`). -/
abbrev RvPost (Θ : Typing) (n : Nat) (env : Env) (m : Mem) (τ : Ty) (Γ' : Scope) (v : Value)
    (m' : Mem) : Prop :=
  HasTy ctx G τ v ∧ Good ctx funs Θ n m' Γ' env ∧ Frame ctx.dm ctx.tenv Θ n m m'

/-- A statement left by a way the check foresaw: completing, by `break`,
by `continue`, by a `goto` or by a `return` with that way's scope, the
`return` with a value of the function's type (§6.8.6.4p1). -/
def OutOK (Θ : Typing) (n : Nat) (ret : Ty) (o : Out) (env : Env) (out : Outcome) (m : Mem) :
    Prop :=
  match out with
  | .normal => ∃ Δ, o.norm = some Δ ∧ Good ctx funs Θ n m Δ env
  | .brk => ∃ Δ, o.brk = some Δ ∧ Good ctx funs Θ n m Δ env
  | .cont => ∃ Δ, o.cont = some Δ ∧ Good ctx funs Θ n m Δ env
  | .ret none => ret = .void ∧ ∃ Δ, Δ ∈ o.rets ∧ Good ctx funs Θ n m Δ env
  | .ret (some v) => (ret ≠ .void ∧ HasTy ctx G ret v) ∧ ∃ Δ, Δ ∈ o.rets ∧ Good ctx funs Θ n m Δ env
  | .goto l => ∃ Δ, (l, Δ) ∈ o.gotos ∧ Good ctx funs Θ n m Δ env

abbrev StmtPost (Θ : Typing) (n : Nat) (env : Env) (m : Mem) (ret : Ty) (o : Out)
    (out : Outcome) (m' : Mem) : Prop :=
  FrameS ctx.dm ctx.tenv Θ n m m' ∧ OutOK ctx funs G Θ n ret o env out m'

variable {ctx funs G dev outs}
variable {Θ : Typing} {N : Nat}

theorem OutOK.normal {ret : Ty} {o : Out} {env : Env} {m : Mem} {Δ : Scope} (h : o.norm = some Δ)
    (hg : Good ctx funs Θ N m Δ env) : OutOK ctx funs G Θ N ret o env .normal m :=
  show ∃ Δ, o.norm = some Δ ∧ Good ctx funs Θ N m Δ env from ⟨Δ, h, hg⟩

theorem OutOK.brk {ret : Ty} {o : Out} {env : Env} {m : Mem} {Δ : Scope} (h : o.brk = some Δ)
    (hg : Good ctx funs Θ N m Δ env) : OutOK ctx funs G Θ N ret o env .brk m :=
  show ∃ Δ, o.brk = some Δ ∧ Good ctx funs Θ N m Δ env from ⟨Δ, h, hg⟩

theorem OutOK.cont {ret : Ty} {o : Out} {env : Env} {m : Mem} {Δ : Scope} (h : o.cont = some Δ)
    (hg : Good ctx funs Θ N m Δ env) : OutOK ctx funs G Θ N ret o env .cont m :=
  show ∃ Δ, o.cont = some Δ ∧ Good ctx funs Θ N m Δ env from ⟨Δ, h, hg⟩

theorem OutOK.goto {ret : Ty} {o : Out} {env : Env} {m : Mem} {l : Ident} {Δ : Scope}
    (h : (l, Δ) ∈ o.gotos) (hg : Good ctx funs Θ N m Δ env) :
    OutOK ctx funs G Θ N ret o env (.goto l) m :=
  show ∃ Δ, (l, Δ) ∈ o.gotos ∧ Good ctx funs Θ N m Δ env from ⟨Δ, h, hg⟩

/-- What a `return` gives back: nothing in a function that returns
`void`, a value of the function's type in another (§6.8.6.4p1). -/
def RetOK (ctx : Ctx Stmt) (G : Scope) (ret : Ty) : Option Value → Prop
  | none => ret = .void
  | some v => ret ≠ .void ∧ HasTy ctx G ret v

theorem OutOK.ret_iff {ret : Ty} {o : Out} {env : Env} {m : Mem} {v : Option Value} :
    OutOK ctx funs G Θ N ret o env (.ret v) m ↔
      RetOK ctx G ret v ∧ ∃ Δ, Δ ∈ o.rets ∧ Good ctx funs Θ N m Δ env := by
  cases v <;> exact Iff.rfl

theorem OutOK.ret {ret : Ty} {o : Out} {env : Env} {m : Mem} {v : Option Value} {Δ : Scope}
    (h : RetOK ctx G ret v) (hΔ : Δ ∈ o.rets) (hg : Good ctx funs Θ N m Δ env) :
    OutOK ctx funs G Θ N ret o env (.ret v) m :=
  OutOK.ret_iff.2 ⟨h, Δ, hΔ, hg⟩

/-- The outcome under another summary that foresees it. -/
theorem OutOK.mono {ret : Ty} {o o' : Out} {env : Env} {out : Outcome} {m : Mem}
    (h : OutOK ctx funs G Θ N ret o env out m)
    (hn : out = .normal → ∀ Δ, o.norm = some Δ → ∃ M, o'.norm = some M ∧ Le M Δ)
    (hb : out = .brk → ∀ Δ, o.brk = some Δ → ∃ M, o'.brk = some M ∧ Le M Δ)
    (hc : out = .cont → ∀ Δ, o.cont = some Δ → ∃ M, o'.cont = some M ∧ Le M Δ)
    (hg : ∀ l, out = .goto l → ∀ Δ, (l, Δ) ∈ o.gotos → ∃ M, (l, M) ∈ o'.gotos ∧ Le M Δ)
    (hr : ∀ v, out = .ret v → ∀ Δ, Δ ∈ o.rets → ∃ M, M ∈ o'.rets ∧ Le M Δ) :
    OutOK ctx funs G Θ N ret o' env out m := by
  cases out with
  | normal =>
    obtain ⟨Δ, h1, h2⟩ := h
    obtain ⟨M, hM, hl⟩ := hn rfl Δ h1
    exact OutOK.normal hM (h2.weaken hl)
  | brk =>
    obtain ⟨Δ, h1, h2⟩ := h
    obtain ⟨M, hM, hl⟩ := hb rfl Δ h1
    exact OutOK.brk hM (h2.weaken hl)
  | cont =>
    obtain ⟨Δ, h1, h2⟩ := h
    obtain ⟨M, hM, hl⟩ := hc rfl Δ h1
    exact OutOK.cont hM (h2.weaken hl)
  | ret v =>
    obtain ⟨hv, Δ, h1, h2⟩ := OutOK.ret_iff.1 h
    obtain ⟨M, hM, hl⟩ := hr v rfl Δ h1
    exact OutOK.ret hv hM (h2.weaken hl)
  | goto l =>
    obtain ⟨Δ, h1, h2⟩ := h
    obtain ⟨M, hM, hl⟩ := hg l rfl Δ h1
    exact OutOK.goto hM (h2.weaken hl)

/-- The outcome under a summary with more `goto`s, and the same other ways. -/
theorem OutOK.sub {ret : Ty} {o o' : Out} {env : Env} {out : Outcome} {m : Mem}
    (h : OutOK ctx funs G Θ N ret o env out m) (hs : o.Sub o') :
    OutOK ctx funs G Θ N ret o' env out m :=
  h.mono (fun _ => hs.1) (fun _ => hs.2.1) (fun _ => hs.2.2.1) (fun l _ => hs.2.2.2.1 l)
    (fun _ _ => hs.2.2.2.2)

variable (ctx)

/-- The pointer an argument gives for a parameter of the type pointer to
`U` qualified `q`: a pointer to an assigned object allocated before the
function's own objects (`Pointee`); or the address of a subobject of an
object the caller names, one of `roots` (§6.5.3.2p3), which the check
looks at where the function is called (`Scope.rootsOk`). -/
def PtrOK (Θ : Typing) (n : Nat) (env : Env) (m : Mem) (roots : Roots) (q : Quals) (U : CType)
    (qv : Pointer) : Prop :=
  Pointee ctx.dm ctx.tenv Θ n m U q.const qv ∨
    ∃ x id base o, (x, q.const) ∈ roots ∧
      (env ++ ctx.globals).lookup x = some ⟨.alloc id, base⟩ ∧
      Sub ctx.dm ctx.tenv (Θ id) o U ∧ qv = ⟨.alloc id, base + o⟩

/-- What an argument for a parameter of the type pointer to `U` qualified
`q` gives: a null pointer or a pointer to an object (`PtrOK`); or, where
the parameter is declared with `__counted_by` and the check knows its
count as `nd`, the first of as many objects as any count that bound
allows (§6.5.6p8), a pointer that may point one past the last element of
an array where the count is zero; it is null or points into an object that lives
where the function is called, or one past it (`Lives`). It is aligned for `U` all the same
(§6.2.8p1). -/
def PtrArg (Θ : Typing) (n : Nat) (env : Env) (m : Mem) (roots : Roots) (q : Quals) (U : CType)
    (nd : Option Bound) (qv : Pointer) : Prop :=
  (nd = none → qv = Pointer.null ∨ PtrOK ctx Θ n env m roots q U qv) ∧
    ∀ b, nd = some b → qv.addr < 2 ^ (8 * ctx.dm.sizeofPointer) ∧
      Lives ctx Θ n m (env ++ ctx.globals) qv ∧
      ∃ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) ∧ qv.addr % al = 0 ∧
      ∀ K, b.le Θ K → ∀ i : Nat, (i : Int) < K →
        PtrOK ctx Θ n env m roots q U ⟨qv.prov, qv.addr + i * s⟩

/-- The value of an argument for a parameter of type `t` (§6.5.2.2p4),
with what `__counted_by` asks of it (`argNeed`): the argument for a count,
converted to the type of the parameter (§6.5.2.2p7), has the bound; the
argument for a pointer to a function points to a function of the program
of that type (`FunOK`). -/
def ArgOK (funs : List FunDef) (Θ : Typing) (n : Nat) (env : Env) (m : Mem) (roots : Roots) :
    CType × Option Bound → Value → Prop
  | (.pointer q U, nd), v => ∃ qv, v = .ptr qv ∧
    if isFn U then FunOK ctx funs U qv else PtrArg ctx Θ n env m roots q U nd qv
  | (.composite .struct tag, _), v =>
    ∃ bs, v = .agg bs ∧ AggVal ctx.dm ctx.tenv (.composite .struct tag) bs
  | (.int kc, nd), v =>
    ∃ k y, v = Value.int k y ∧ ∀ b, nd = some b → b.le Θ (ctx.dm.convert kc y)
  | _, v => ∃ k y, v = Value.int k y

/-- What an argument for an out-parameter of the type `t` gives (`Var.out`,
`Fills`): the address of the subobject of type `f.2.2` of the object the
caller names `f.1`, at the offset `f.2.1` if the check knows it
(§6.5.3.2p3). Or, where `f.1` names an out-parameter of the calling
function (`Var.out`), the pointer it holds (`Typing.op`), a null pointer
or one to an object with that subobject. -/
def FillAt (Θ : Typing) (env : Env) (f : Ident × Option Nat × CType) (t : CType) (v : Value) :
    Prop :=
  ∃ q qv id base, t = .pointer q f.2.2 ∧ v = .ptr qv ∧
    (env ++ ctx.globals).lookup f.1 = some ⟨.alloc id, base⟩ ∧
    ((isPtr (Θ id) = false ∧ ∃ o, Sub ctx.dm ctx.tenv (Θ id) o f.2.2 ∧
      qv = ⟨.alloc id, base + o⟩ ∧ ∀ c, f.2.1 = some c → o = c) ∨
     (∃ q' U', Θ id = .pointer q' U' ∧ ((Θ.op id = Pointer.null ∧ qv = Pointer.null) ∨
      ∃ idt b o, Θ.op id = ⟨.alloc idt, b⟩ ∧ Sub ctx.dm ctx.tenv U' o f.2.2 ∧
        qv = ⟨.alloc idt, b + o⟩ ∧ ∀ c, f.2.1 = some c → o = c)))

variable {ctx}

theorem PtrOK.frame {env : Env} {m m' : Mem} {roots roots' : Roots} {q : Quals} {U : CType}
    {qv : Pointer} (h : PtrOK ctx Θ N env m roots q U qv) (hf : Frame ctx.dm ctx.tenv Θ N m m')
    (hr : ∀ r ∈ roots, r ∈ roots') : PtrOK ctx Θ N env m' roots' q U qv := by
  rcases h with h | ⟨x, id, base, o, h1, h2⟩
  · exact .inl (h.pres hf.pres)
  · exact .inr ⟨x, id, base, o, hr _ h1, h2⟩

theorem PtrArg.frame {env : Env} {m m' : Mem} {roots roots' : Roots} {q : Quals} {U : CType}
    {nd : Option Bound} {qv : Pointer} (h : PtrArg ctx Θ N env m roots q U nd qv)
    (hf : Frame ctx.dm ctx.tenv Θ N m m') (hr : ∀ r ∈ roots, r ∈ roots') :
    PtrArg ctx Θ N env m' roots' q U nd qv := by
  refine ⟨fun hn => (h.1 hn).imp_right fun h => h.frame hf hr, fun b hb => ?_⟩
  obtain ⟨hlt, hvd, s, al, hsz, hal, hall⟩ := h.2 b hb
  exact ⟨hlt, hvd.imp_right fun h => h.imp_left fun h => h.pres hf.pres, s, al, hsz, hal, fun K hK i hi => (hall K hK i hi).frame hf hr⟩

theorem ArgOK.frame {env : Env} {m m' : Mem} {roots roots' : Roots} {t : CType × Option Bound}
    {v : Value} (h : ArgOK ctx funs Θ N env m roots t v) (hf : Frame ctx.dm ctx.tenv Θ N m m')
    (hr : ∀ r ∈ roots, r ∈ roots') : ArgOK ctx funs Θ N env m' roots' t v := by
  unfold ArgOK at h ⊢
  split at h
  · obtain ⟨qv, rfl, hp⟩ := h
    refine ⟨qv, rfl, ?_⟩
    split
    · rename_i hU
      simpa [hU] using hp
    · rename_i hU
      simp only [hU, Bool.false_eq_true, ↓reduceIte] at hp
      exact hp.frame hf hr
  · exact h
  · exact h
  · exact h

/-- What the arguments give the parameters that are pointers to
functions (`Var.fn`): pointers to functions of the program of their type
(`FunOK`), which the typing of the call has for them (`fnOf`). -/
def FnArgs (ctx : Ctx Stmt) (funs : List FunDef) (params : List (Ident × CType)) (args : List Value) :
    Prop :=
  ∀ x q U p, ((x, CType.pointer q U), Value.ptr p) ∈ params.zip args → isFn U = true →
    FunOK ctx funs U p

variable (ctx funs G dev outs)

/-- Soundness of the check for every evaluation function at one fuel,
under every typing of the allocations and for every function's share of
them. A call leaves every allocation there was as an object of its type
(`Frame`, up to the allocations of the memory it starts in). A statement
is not evaluated while the elaborator's object holds an address the check
knows (`Typing.adr`): that is within one expression. -/
structure SoundAll (fuel : Nat) : Prop where
  rv : ∀ (Θ : Typing) (n : Nat) env e m Γ τ Γ', Good ctx funs Θ n m Γ env →
    chkRv ctx.dm ctx.tenv funs G dev outs Γ e = .ok (τ, Γ') →
    OkM (evalRv ctx env fuel e m) (RvPost ctx funs G Θ n env m τ Γ')
  args : ∀ (Θ : Typing) (n : Nat) env es m Γ ts Γ' roots fills, Good ctx funs Θ n m Γ env →
    chkArgs ctx.dm ctx.tenv funs G dev outs Γ ts es = .ok (Γ', roots, fills) →
    OkM (evalArgs ctx env fuel es m) (fun vs m' => vs.length = ts.length ∧
      (∀ e ∈ ts.zip vs, ArgOK ctx funs Θ n env m' roots (e.1.1, e.1.2.1) e.2 ∨
        (e.1.2.2 = true ∧ ∃ f ∈ fills, FillAt ctx Θ env f e.1.1 e.2)) ∧
      (∀ f ∈ fills, ∃ e ∈ ts.zip vs, e.1.2.2 = true ∧ FillAt ctx Θ env f e.1.1 e.2) ∧
      Good ctx funs Θ n m' Γ' env ∧ Frame ctx.dm ctx.tenv Θ n m m')
  call : ∀ (Θ : Typing) (n : Nat) g fd p args m, funs.find? (fun fd => fd.name == g) = some fd →
    ctx.funPtrs.lookup g = some p → FunMem ctx funs m →
    Vars ctx.dm ctx.tenv Θ n m G ctx.globals → n ≤ m.allocs.length →
    m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer) → args.length = fd.params.length →
    (∀ e ∈ fd.params.zip args, ParOK ctx.dm ctx.tenv Θ m.allocs.length m (outs fd.name) fd.counts e.1 e.2) →
    CntArgs ctx.dm ctx.tenv Θ m.allocs.length m fd.params fd.counts args →
    FnArgs ctx funs fd.params args →
    ∀ τ, Ty.ofCType fd.ret = some τ →
    OkM (callFun ctx fuel fd.type (.ptr p) args m) (fun v m' => HasTy ctx G τ v ∧
      Frame ctx.dm ctx.tenv Θ m.allocs.length m m' ∧
      OutPost ctx.dm ctx.tenv Θ m.allocs.length m' (outs fd.name) fd.params args)
  stmt : ∀ (Θ : Typing) (n : Nat) env s m P Γ ret o, Θ.adr = none → Good ctx funs Θ n m Γ env →
    chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s = .ok o →
    OkM (execStmt ctx env fuel s none m) (StmtPost ctx funs G Θ n env m ret o)
  jump : ∀ (Θ : Typing) (n : Nat) env s l m Γ ret o, Θ.adr = none → Good ctx funs Θ n m Γ env →
    namedFree s = true → chkJump ctx.dm ctx.tenv funs G dev outs ret l Γ s = .ok o →
    OkM (execStmt ctx env fuel s (some l) m) (StmtPost ctx funs G Θ n env m ret o)
  /-- A statement entered by a `goto` to one of its labels (§6.8.6.1), with
  what the label asks. -/
  goto : ∀ (Θ : Typing) (n : Nat) env s l m P Γ ret o e, Θ.adr = none → chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s = .ok o →
    s.hasLabel (.named l) = true → o.labs.lookup l = some (some e) → Good ctx funs Θ n m e env →
    OkM (execStmt ctx env fuel s (some (.named l)) m) (StmtPost ctx funs G Θ n env m ret o)

/-- A call of a quiet function (`Sig.quiet`), whose objects of static
storage duration are as `Scope.lock` has them: while the elaborator's object
holds an address. The rest is as in `SoundAll.call`. -/
def QuietOK (ctx : Ctx Stmt) (funs : List FunDef) (G : Scope) (outs : Sig) : Prop :=
  ∀ (fuel : Nat) (Θ : Typing) (n : Nat) (g : Ident) (fd : FunDef) (p : Pointer) (args : List Value)
    (m : Mem), outs.quiet g = true → funs.find? (fun fd => fd.name == g) = some fd →
    ctx.funPtrs.lookup g = some p → FunMem ctx funs m →
    Vars ctx.dm ctx.tenv Θ n m G.lock ctx.globals → n ≤ m.allocs.length →
    m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer) → args.length = fd.params.length →
    (∀ e ∈ fd.params.zip args,
      ParOK ctx.dm ctx.tenv Θ m.allocs.length m (outs fd.name) fd.counts e.1 e.2) →
    ∀ τ, Ty.ofCType fd.ret = some τ →
    OkM (callFun ctx fuel fd.type (.ptr p) args m) (fun v m' => HasTy ctx G τ v ∧
      Frame ctx.dm ctx.tenv Θ m.allocs.length m m' ∧
      OutPost ctx.dm ctx.tenv Θ m.allocs.length m' (outs fd.name) fd.params args)

theorem Scope.lock_length (G : Scope) : G.lock.length = G.length := by simp [Scope.lock]

variable {ctx funs G dev outs}

theorem soundAll_zero : SoundAll ctx funs G dev outs 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => OkM.fuel, fun _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel, fun _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel⟩

/-- The object of an entry is in a live allocation (§6.2.4p2). -/
theorem Slot.liveP {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot ctx.dm ctx.tenv Θ N m v id p) : LiveP m p := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨-, ⟨a, h1, rfl, h3, -⟩, -⟩, -⟩ := (Slot.ptr_iffg hl).1 h
    intro id' e
    cases e
    exact ⟨a, h1, h3⟩
  · obtain ⟨⟨-, a, S, A, h1, rfl, h3, -⟩, -⟩ := (Slot.obj_iffx hnp).1 h
    intro id' e
    cases e
    exact ⟨a, h1, h3⟩

/-- `*p`, for a pointer `p` that the scope knows to hold the address of
the object `y` denotes (`Scope.alias`), designates that object
(§6.5.3.2p4): its evaluation finds the address `y` denotes and changes
nothing, as `y` does (`evalLv_var`). -/
theorem evalLv_alias (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {env : Env} {Γ : Scope} {lv : Expr} {y : Ident} {m : Mem}
    (hg : Good ctx funs Θ N m Γ env) (ha : Γ.alias lv = some y) :
    ∃ a w idy, (env ++ ctx.globals).lookup y = some a ∧ Γ.find y = some w ∧
      Slot ctx.dm ctx.tenv Θ N m w idy a ∧
      ∀ fuel, OkM (evalLv ctx env fuel lv m) (fun q m' => q = a ∧ m' = m) := by
  unfold Scope.alias at ha
  split at ha
  case h_2 =>
    -- the elaborator's object holds the address (`Good.adr`)
    unfold Scope.heldVar at ha
    split at ha
    · rename_i q1 T x _
      split at ha
      · rename_i r hx
        split at ha
        · rename_i k v hty hsc
          split at ha
          case isFalse => cases ha
          rename_i hfz
          cases ha
          unfold Scope.scalar at hsc
          split at hsc
          · rename_i w hw
            split at hsc
            · rename_i hagg
              obtain ⟨idx, px, hl, hcell, hv, q, hadr, hP⟩ := hg.1.find_adr hx
              obtain ⟨q0, o, hroot, hsub, rfl, -⟩ := hg.adr _ _ hadr
              obtain ⟨idw, pw, h1, h2, -⟩ := hg.1.find hw
              have hnp : ∀ q U, w.agg ≠ some (.pointer q U) := fun q U e => by rw [hagg] at e; cases e
              have ho : o = 0 := (hsub.int_inv hty).1
              have hq0 : q0 = pw := by
                obtain ⟨px', idx', h3, h4, h5⟩ := hroot
                rw [h1] at h3
                cases h3
                have e : idx' = idw := by
                  have := h2.prov
                  rw [h4] at this
                  cases this; rfl
                subst e
                rcases h5 with ⟨-, h5⟩ | ⟨hk, -⟩
                · exact h5
                · cases hsc
                  rw [((Slot.obj_iff hnp hfz).1 h2).1] at hk
                  simp [Var.ty, hagg, okType_int] at hk
              subst ho hq0
              refine ⟨q0, w, idw, h1, hw, h2, fun fuel => ?_⟩
              cases fuel with
              | zero => exact OkM.fuel
              | succ F =>
                show OkM ((evalRv ctx env F (.load (.pointer q1 T) (.var x)) >>= fun v => act (asPtr v)) m) _
                refine OkM.bind (evalRv_ptrVar hptr hl hcell hP q1 T F) ?_
                rintro _ m1 ⟨rfl, rfl⟩
                exact OkM.act (OkA.of_eq (a := q0) rfl ⟨rfl, rfl⟩)
            · cases hsc
          · cases hsc
        · cases ha
      · cases ha
    · cases ha
  rename_i y' hb
  cases ha
  cases hd : derefOf lv with
  | none => rw [hd] at hb; cases hb
  | some x =>
    rw [hd] at hb
    obtain ⟨idp, pp, a, w, idy, h1, hcell, hP, h2, hw, hs⟩ := hg.1.target hb
    refine ⟨a, w, idy, h2, hw, hs, fun fuel => ?_⟩
    unfold derefOf at hd
    split at hd
    · rename_i q1 t1 x' t2 q t x0
      split at hd
      · rename_i e
        cases hd
        subst e
        cases fuel with
        | zero => exact OkM.fuel
        | succ F =>
          show OkM ((evalRv ctx env F _ >>= fun v => act (asPtr v)) m) _
          refine OkM.bind (evalRv_nullGuard hpos hptr h1 hcell hP hs.liveP q1 q t1 t2 t F) ?_
          rintro _ m1 ⟨rfl, rfl, -⟩
          exact OkM.act (OkA.of_eq (a := a) rfl ⟨rfl, rfl⟩)
      · cases hd
    · cases hd

/-- `*p` for a pointer the scope knows (`Scope.alias`) designates the
object its name denotes, as the name does (`evalLv_var`). -/
theorem alias_lv (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {env : Env} {Γ : Scope} {lv : Expr} {y : Ident} {m : Mem}
    (hg : Good ctx funs Θ N m Γ env) (ha : Γ.alias lv = some y)
    (fuel : Nat) (a : Pointer) (hl : (env ++ ctx.globals).lookup y = some a) :
    OkM (evalLv ctx env fuel lv m) (fun q m' => q = a ∧ m' = m) := by
  obtain ⟨a', -, -, hl', -, -, hev⟩ := evalLv_alias hpos hptr hg ha
  rw [hl] at hl'
  cases hl'
  exact hev fuel

/-! ## Device registers -/

/-- An integer converted to a pointer (§6.3.2.3p5). -/
theorem castVal_int_ptr (q : Quals) (t : CType) (k : IntKind) (A : Int) (m : Mem) :
    castVal ctx (.pointer q t) (.int k A) m =
      .ok (.ptr (m.intToPtr (ctx.dm.convert .ulong A).toNat), m) := rfl

/-- The lvalue of a device register (`devAddr`) designates its address,
with no provenance, where no object is exposed (`Hid`, §6.3.2.3p5); its
evaluation changes nothing. -/
theorem evalLv_dev {env : Env} {m : Mem} (hh : Hid m) :
    ∀ (fuel : Nat) (lv : Expr) (a : Nat), devAddr ctx.dm ctx.tenv lv = some a →
    OkM (evalLv ctx env fuel lv m) (fun p m' => p = ⟨.empty, a⟩ ∧ m' = m)
  | 0, _, _, _ => OkM.fuel
  | F + 1, lv, a, h => by
    unfold devAddr at h
    split at h
    · rename_i c q t k A
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        show OkM ((evalRv ctx env F (.cast c (.pointer q t) (.intConst k A)) >>= fun v =>
          act (asPtr v)) m) _
        refine OkM.bind (P := fun v m1 =>
          v = .ptr ⟨.empty, (ctx.dm.convert .ulong A).toNat⟩ ∧ m1 = m) ?_ ?_
        · cases F with
          | zero => exact OkM.fuel
          | succ F1 =>
            show OkM ((evalRv ctx env F1 (.intConst k A) >>= fun v =>
              act (castVal ctx (.pointer q t) v)) m) _
            refine OkM.bind (P := fun v m1 => v = .int k A ∧ m1 = m) ?_ ?_
            · cases F1 with
              | zero => exact OkM.fuel
              | succ F2 => exact OkM.act (OkA.of_eq (constVal_ok hc.1 m) ⟨rfl, rfl⟩)
            · rintro _ _ ⟨rfl, rfl⟩
              refine OkM.act (OkA.of_eq (castVal_int_ptr q t k A _) ⟨?_, rfl⟩)
              rw [hh.intToPtr hc.2]
        · rintro _ _ ⟨rfl, rfl⟩
          exact OkM.act (OkA.of_eq rfl ⟨rfl, rfl⟩)
      · cases h
    · rename_i lv' tag f
      split at h
      · rename_i a0 o tm h0 hmo
        cases h
        show OkM ((evalLv ctx env F lv' >>= fun p => act (memberPtr ctx p .struct tag f)) m) _
        refine OkM.bind (evalLv_dev hh F lv' a0 h0) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact OkM.act (OkA.of_eq (by simp [memberPtr, hmo]; rfl) ⟨rfl, rfl⟩)
      · cases h
    · cases h

/-- A read of a device register (§6.7.3p7): the value the platform gives,
recorded as an event (§5.1.2.3p6). -/
theorem volatileLoad_dev {k : IntKind} {a : Nat}
    (hd : inDevice ctx.platform a (ctx.dm.sizeOf k) = true) (hal : a % ctx.dm.sizeOf k = 0)
    (hk : k ≠ .bool) (m : Mem) :
    ∃ x, volatileLoad ctx k ⟨.empty, a⟩ m =
      .ok (.int k x, { m with events := .vread a (ctx.dm.sizeOf k) x :: m.events }) := by
  refine ⟨ctx.dm.convert k (deviceBits ctx.platform m.events.reverse a (ctx.dm.sizeOf k)), ?_⟩
  simp [volatileLoad, sizeAlignOf, sizeAlign, isDeviceAccess, hd, hal, hk, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, emit, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]
  rfl

/-- A write of a device register: the value converted to the kind of the
register (§6.5.16.1p2), recorded as an event (§5.1.2.3p6). -/
theorem volatileStore_dev {k : IntKind} {a : Nat}
    (hd : inDevice ctx.platform a (ctx.dm.sizeOf k) = true) (hal : a % ctx.dm.sizeOf k = 0)
    (k' : IntKind) (y : Int) (m : Mem) :
    volatileStore ctx k ⟨.empty, a⟩ (.int k' y) m =
      .ok (.int k (ctx.dm.convert k y),
        { m with events := .vwrite a (ctx.dm.sizeOf k) (ctx.dm.convert k y) :: m.events }) := by
  simp [volatileStore, sizeAlignOf, sizeAlign, isDeviceAccess, hd, hal, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, emit, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, asInt, asPromInt, asIntFor, convTag]

/-! ## Expressions -/

/-- The aggregate a name denotes (`varPlace`), at the address the name
denotes (§6.5.1p2). -/
theorem sound_varPlace {env : Env} {m : Mem} {Γ Γ1 : Scope} {pl : Place} {x : Ident}
    (hg : Good ctx funs Θ N m Γ env) (hc : varPlace Γ x = .ok (pl, Γ1)) :
    ∃ a, (env ++ ctx.globals).lookup x = some a ∧ LvPost ctx funs Θ N env m pl Γ1 a m := by
  unfold varPlace at hc
  split at hc
  · rename_i v hfind
    split at hc
    · rename_i T hagg
      split at hc
      · rename_i hnp
        cases hc
        have hnp' : isPtr v.ty = false := by simpa only [Var.ty, hagg] using hnp
        obtain ⟨id, base, hl, hty, hh⟩ :=
          hg.1.find_root hfind hnp' (Var.not_hidden_agg hagg)
        exact ⟨_, hl, hg, Frame.refl _ _ _, _, 0, v, hfind,
          (Var.obj_np (Var.not_isPtr_ty hnp')).trans hagg,
          RootPtr.of_obj hl (by rw [hty]; exact hh.ok), Sub.root, rfl,
          fun c hc => by cases hc; rfl⟩
      · cases hc
    · cases hc
  · cases hc

/-- An element that a parameter points to, one whose number of elements the check knows, by an
index that is below that number (§6.5.2.1p2, §6.5.6p8). -/
theorem sized_elem (hptr : 0 < ctx.dm.sizeofPointer) {F : Nat}
    (ihs : ∀ f, f < F → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem} {Γ Γ1 : Scope} {x c : Ident} {v0 v : Var}
    {te Tp : CType} {qp : Quals} {g : Expr} {τi : Ty} (hg : Good ctx funs Θ N m Γ env)
    (hv0 : Γ.find x = some v0) (hp0 : isPtr v0.ty = true) (hobj0 : v0.obj = some te) (hout0 : v0.out = false)
    (hmv0 : v0.mv = none) (hv : Γ1.find x = some v) (hp : isPtr v.ty = true) (hobj : v.obj = some te)
    (hout : v.out = false) (hcnt : v.cnt = some c) (hcn : c ≠ movName)
    (hix : ∀ (f : Nat) (w : Value) (m2 : Mem), evalRv ctx env f g m = .ok (w, m2) → Good ctx funs Θ N m2 Γ1 env →
      ∃ k' xi, w = .int k' xi ∧ 0 ≤ xi ∧ xi < Θ.cnt c)
    (hri : chkRv ctx.dm ctx.tenv funs G dev outs Γ g = .ok (τi, Γ1)) :
    OkM ((evalRv ctx env F (.ptrAdd te (.load (.pointer qp Tp) (.var x)) g) >>= fun v => act (asPtr v)) m)
      (LvPost ctx funs Θ N env m { root := x, ty := te, sub := te, off := some 0 } Γ1) := by
  obtain ⟨id, p, qv, hl, hcell, hP⟩ := hg.1.find_held hv0 hp0 hobj0 hout0 hmv0
  obtain ⟨hlt0, hok0, hnmv0⟩ := hg.1.ptr_cell hv0 hp0 hmv0 hl hcell
  cases F with
  | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
  | succ F1 =>
    show OkM ((evalRv ctx env (F1 + 1)
      (.ptrAdd te (.load (.pointer qp Tp) (.var x)) g) >>= fun v => act (asPtr v)) m) _
    refine OkM.bind (P := fun v m2 => ∃ q, v = .ptr q ∧
      LvPost ctx funs Θ N env m
        { root := x, ty := te, sub := te, off := some 0 } Γ1 q m2) ?_ ?_
    · show OkM ((evalRv ctx env F1 (.load (.pointer qp Tp) (.var x)) >>= fun v1 =>
        act (asPtr v1) >>= fun q =>
        evalRv ctx env F1 g >>= fun v2 => act (ptrAddVal ctx te q v2)) m) _
      refine OkM.bind (P := fun v m1 => v = .ptr qv ∧ m = m1) ?_ ?_
      · cases F1 with
        | zero => exact OkM.fuel
        | succ F2 =>
          show OkM ((evalLv ctx env F2 (.var x) >>= fun p =>
            act (loadVal ctx (.pointer qp Tp) p)) m) _
          refine OkM.bind (evalLv_var hl F2 m) ?_
          rintro _ _ ⟨rfl, rfl⟩
          exact OkM.act (OkA.of_eq (loadVal_ptr hptr qp Tp hcell hP) ⟨rfl, rfl⟩)
      · rintro _ _ ⟨rfl, rfl⟩
        refine OkM.eq_abind (a := qv) (m1 := m) rfl ?_
        refine OkM.bind (((ihs F1 (by omega)).rv _ _ _ _ _ _ _ _ hg hri).and_ok
          fun v m2 h => h) ?_
        rintro v m2 ⟨⟨-, hg2, hf2⟩, he⟩
        obtain ⟨k', xi, rfl, h0, hlt⟩ := hix F1 v m2 he hg2
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        have hi : (i : Int) < Θ.cnt c := by omega
        have hsame := hf2.ptr id hlt0 hok0 hnmv0
        obtain ⟨s, al, hsz, hall⟩ := hg2.1.elems_of hptr hv hp hobj hcnt (.inr hcn) hout hl
          (hcell.of_eq hsame) (hP.of_eq hsame)
        have h0lt : ((0 : Nat) : Int) < Θ.cnt c := by omega
        have hpa := ptrAddVal_elem (hall 0 h0lt).1 (hall i hi).1 hsz k'
        exact OkM.act (OkA.of_eq hpa ⟨_, rfl, hg2, hf2, _, 0, v, hv, hobj,
          (hall i hi).2, Sub.root, rfl, fun c hc => by cases hc; rfl⟩)
    · rintro v m2 ⟨q, rfl, h⟩
      exact OkM.act (OkA.of_eq (a := q) (m' := m2) rfl h)

/-- The subobject that an lvalue of the profile designates. The object a
parameter of pointer type points to is where the pointer it holds points
(§6.5.3.2p4). A member is at its offset in the structure (§6.5.2.3p3,
`memberPtr_sub`). For an element (§6.5.2.1p2: `a[g]` is `*(a + g)`) the
index is evaluated; if it has a value, the value is an index of the array
(`guard_bound`), so the pointer to the element is formed (§6.5.6p8,
`ptrAddVal_sub`). -/
theorem sound_lv (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) :
    ∀ (fuel : Nat),
    (∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) → ∀ (lv : Expr)
    (env : Env) (m : Mem) (Γ Γ1 : Scope) (pl : Place), Good ctx funs Θ N m Γ env →
    chkLv ctx.dm ctx.tenv funs G dev outs Γ lv = .ok (pl, Γ1) →
    OkM (evalLv ctx env fuel lv m) (LvPost ctx funs Θ N env m pl Γ1) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel IH =>
    intro ihs lv env m Γ Γ1 pl hg hc
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      unfold chkLv at hc
      split at hc
      · -- the name of an aggregate
        rename_i x
        obtain ⟨a, hl, hp⟩ := sound_varPlace hg hc
        exact (evalLv_var hl (F + 1) m).mono fun q m' ⟨e1, e2⟩ => e1 ▸ e2 ▸ hp
      · -- the object a pointer points to (§6.5.3.2p4), checked not to be
        -- a null pointer
        rename_i q1 t1 x' t2 qp Tp x
        split at hc
        · -- one the scope knows (`Scope.target`): the object it points to
          rename_i y hy
          obtain ⟨a, hl, hp⟩ := sound_varPlace hg hc
          have ha : Γ.alias (.deref (.comma (.binop .div .int (.intConst .int 1)
              (.ptrCmp .ne (.load (.pointer q1 t1) (.var x')) (.nullPtr t2)))
              (.load (.pointer qp Tp) (.var x)))) = some y := by
            split at hy
            · rename_i e
              simp only [Scope.alias, derefOf, e, ↓reduceIte, Option.bind_some, hy]
            · cases hy
          obtain ⟨a', -, -, hl', -, -, hev⟩ := evalLv_alias hpos hptr hg ha
          rw [hl] at hl'
          cases hl'
          exact (hev (F + 1)).mono fun q m' ⟨e1, e2⟩ => e1 ▸ e2 ▸ hp
        rename_i hnt
        split at hc
        · rename_i v hfind
          split at hc
          · rename_i T hobj
            split at hc
            · rename_i hp
              cases hc
              obtain ⟨hp, rfl, hcn⟩ := hp
              obtain ⟨id, p, qv, hl, hcell, hP, hPt, hroot⟩ : ∃ id p qv,
                  (env ++ ctx.globals).lookup x' = some p ∧ CellP ctx.dm m id p ∧
                  HoldsP ctx.dm m id qv ∧ LiveP m qv ∧
                  (qv ≠ Pointer.null → RootPtr ctx.dm ctx.tenv Θ N (env ++ ctx.globals) m x' qv) := by
                cases hout : v.out
                · obtain ⟨id, p, qv, hl, hcell, hP, hPt, hroot⟩ := hg.1.find_ptr hfind hp hobj hout hcn
                  exact ⟨id, p, qv, hl, hcell, hP, hPt.live, hroot⟩
                · obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
                  obtain ⟨id, p, h1, hcell, hP, hq, hroot⟩ := hg.1.find_out hfind hl hout
                  exact ⟨id, p, _, h1, hcell, hP, hq.elim (fun e => e ▸ LiveP.null m) PointeeO.live,
                    hroot⟩
              show OkM ((evalRv ctx env F _ >>= fun v => act (asPtr v)) m) _
              refine OkM.bind (evalRv_nullGuard hpos hptr hl hcell hP hPt q1 qp t1 t2 Tp F) ?_
              rintro _ m1 ⟨rfl, rfl, hnn⟩
              exact OkM.act (OkA.of_eq (a := qv) rfl
                ⟨hg, Frame.refl _ _ _, qv, 0, v, hfind, hobj, hroot hnn, Sub.root, rfl,
                  fun c hc => by cases hc; rfl⟩)
            · cases hc
          · cases hc
        · cases hc
      · -- `*&lv` (§6.5.3.2p3)
        rename_i lv'
        cases F with
        | zero => exact OkM.fuel (m := m)
        | succ F =>
          show OkM (((evalLv ctx env F lv' >>= fun p => pure (.ptr p)) >>= fun v => act (asPtr v)) m) _
          refine OkM.bind (OkM.bind (Q := fun v m' => ∃ p, v = .ptr p ∧ LvPost ctx funs Θ N env m pl Γ1 p m')
            (IH F (by omega) (fun f hf => ihs f (by omega)) lv' env m Γ _ pl hg hc)
            fun q m1 h => OkM.pure ⟨q, rfl, h⟩) ?_
          rintro _ m1 ⟨q, rfl, h⟩
          exact OkM.act (OkA.of_eq (asPtr_ptr q m1) h)
      · -- a member (§6.5.2.3p3)
        rename_i lv' ck tag f
        obtain ⟨⟨pl0, Γ0⟩, hr, hc⟩ := exc_bind hc
        dsimp only at hc
        split at hc
        · rename_i mo tm hmo
          split at hc
          · rename_i hsub
            cases hc
            show OkM ((evalLv ctx env F lv' >>= fun p => act (memberPtr ctx p ck tag f)) m) _
            refine OkM.bind (IH F (Nat.lt_succ_self F) (fun f hf => ihs f (by omega)) lv' env m Γ _
              pl0 hg hr) ?_
            rintro q m1 ⟨hg1, hf1, q0, o, w, hw, hwa, hroot, hs, rfl, hoff⟩
            rw [hsub] at hs
            obtain ⟨id, base, o0, B, rfl, hs0, hh, -, -⟩ := hg1.1.find_obj hptr hw hwa hroot
            have hmp : memberPtr ctx ⟨.alloc id, base + o0 + o⟩ ck tag f m1 =
                .ok (⟨.alloc id, base + o0 + (o + mo)⟩, m1) := by
              have := memberPtr_sub hh (hs0.trans hs) hmo
              simpa only [Nat.add_assoc] using this
            refine OkM.act (OkA.of_eq hmp
              ⟨hg1, hf1, _, o + mo, w, hw, hwa, hroot, Sub.mem hs hmo, rfl, fun c hc => ?_⟩)
            cases ho : pl0.off with
            | none => simp [ho] at hc
            | some c0 =>
              simp only [ho, Option.map_some, Option.some.injEq] at hc
              rw [hoff c0 ho, hc]
          · cases hc
        · cases hc
      · -- an element of what a pointer declared with `__counted_by` points to,
        -- by an index checked against the count (§6.5.2.1p2, §6.5.6p8)
        rename_i te qp Tp x g
        split at hc
        · -- through a pointer that moves
          rename_i r' hr
          cases hc
          exact mvLv_ok hpos hptr hg hr _
        obtain ⟨⟨τi, Γi⟩, hri, hc⟩ := exc_bind hc
        dsimp only at hc
        split at hc
        · -- a parameter with a constant number of elements
          rename_i hsz
          cases hc
          unfold Scope.sized at hsz
          split at hsz
          case h_2 => cases hsz
          rename_i ub v0 v hgb hv0 hv
          split at hsz
          case h_2 => cases hsz
          rename_i n hz
          simp only [decide_eq_true_eq] at hsz
          obtain ⟨hobj0, hp0, hout0, hmv0, hobj, hp, hout, hub⟩ := hsz
          obtain ⟨c, hcnt, hz⟩ := Option.bind_eq_some_iff.1 hz
          exact sized_elem hptr (fun f hf => ihs f (by omega)) hg hv0 hp0 hobj0 hout0 hmv0 hv hp hobj hout hcnt
            (szOf_ne hz) (fun f w m2 h _ => by
              obtain ⟨k', xi, e, h0, h1⟩ := guard_bound hgb h
              exact ⟨k', xi, e, h0, by unfold Typing.cnt; rw [hz]; dsimp only; omega⟩) hri
        split at hc
        · rename_i c kc v0 v hcg hv0 hv
          split at hc
          · rename_i hcond
            obtain ⟨hobj0, hp0, hout0, hmv0, hcnt, hobj, hp, hout, hbok⟩ := hcond
            cases hc
            refine sized_elem hptr (fun f hf => ihs f (by omega)) hg hv0 hp0 hobj0 hout0 hmv0 hv hp hobj hout hcnt
              (by obtain ⟨_, _, _, _, _, h⟩ := boundOk_cnt hbok; exact h) (fun f w m2 h hg2 => ?_) hri
            obtain ⟨k', xi, e, h0, hx⟩ := cguard_inv hpos hcg h
            obtain ⟨wc, hwc, hfz, hvn, rfl, hcn'⟩ := boundOk_cnt hbok
            obtain ⟨pc, hlc, hldc, hin⟩ := count_load hpos hg2.1 hwc hfz hvn
            have hlt := hx pc _ hlc hldc hin
            simp only [↓reduceIte] at hlt
            exact ⟨k', xi, e, h0, by omega⟩
          · cases hc
        · cases hc
      · -- an element, by a checked index (§6.5.2.1p2)
        rename_i te lv' g
        obtain ⟨⟨pl0, Γ0⟩, hr, hc⟩ := exc_bind hc
        obtain ⟨⟨τi, Γi⟩, hri, hc⟩ := exc_bind hc
        dsimp only at hri hc
        split at hc
        · rename_i te' n ub s al w hsub hub hsz hw
          split at hc
          · rename_i hcond
            obtain ⟨hte, hlt, hwa⟩ := hcond
            subst hte
            cases hc
            cases F with
            | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
            | succ F1 =>
              show OkM ((evalRv ctx env (F1 + 1) (.ptrAdd te' (.decay lv') g) >>= fun v =>
                act (asPtr v)) m) _
              refine OkM.bind (P := fun v m2 => ∃ q, v = .ptr q ∧
                LvPost ctx funs Θ N env m
                  { pl0 with sub := te', off := offElem pl0.off (Γ0.index ctx.dm g) s } Γ1 q m2) ?_ ?_
              · show OkM ((evalRv ctx env F1 (.decay lv') >>= fun v1 => act (asPtr v1) >>= fun q =>
                  evalRv ctx env F1 g >>= fun v2 => act (ptrAddVal ctx te' q v2)) m) _
                refine OkM.bind (P := fun v m1 => ∃ q, v = .ptr q ∧
                  LvPost ctx funs Θ N env m pl0 Γ0 q m1) ?_ ?_
                · cases F1 with
                  | zero => exact OkM.fuel
                  | succ F2 =>
                    show OkM ((evalLv ctx env F2 lv' >>= fun q => pure (Value.ptr q)) m) _
                    refine OkM.bind (IH F2 (by omega) (fun f hf => ihs f (by omega)) lv' env m Γ Γ0
                      pl0 hg hr) ?_
                    intro q m1 h
                    exact OkM.pure ⟨q, rfl, h⟩
                · rintro _ m1 ⟨q, rfl, hg1, hf1, q0, o, w0, hw0, hwa0, hroot, hs, rfl, hoff⟩
                  refine OkM.eq_abind (a := ⟨q0.prov, q0.addr + o⟩) (m1 := m1) rfl ?_
                  refine OkM.bind (((ihs F1 (by omega)).rv _ _ _ _ _ _ _ _ hg1 hri).and_ok
                    fun v m2 h => And.intro (guard_bound hub h)
                      fun (c : Nat) (hc : Γ0.index ctx.dm g = some c) => index_val hpos hg1.1 hc h) ?_
                  rintro v m2 ⟨⟨-, hg2, hf2⟩, ⟨k', x, rfl, h0, hx⟩, hcst⟩
                  rw [hsub] at hs
                  have hroot2 := hroot.frame hf2
                  obtain ⟨id, base, o0, B, rfl, hs0, hh, -, -⟩ :=
                    hg2.1.find_obj hptr hw hwa hroot2
                  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
                  have hi : i < n := by omega
                  have hpa : ptrAddVal ctx te' ⟨.alloc id, base + o0 + o⟩ (.int k' (i : Int)) m2 =
                      .ok (.ptr ⟨.alloc id, base + o0 + (o + i * s)⟩, m2) := by
                    have := ptrAddVal_sub hh (hs0.trans hs) hsz hi k'
                    simpa only [Nat.add_assoc] using this
                  refine OkM.act (OkA.of_eq hpa
                    ⟨_, rfl, hg2, hf1.trans hf2, _, o + i * s, w, hw, hwa, hroot2,
                      Sub.elem hs hsz hi, rfl, fun c hc => ?_⟩)
                  dsimp only [offElem] at hc
                  split at hc
                  · rename_i o0 c0 ho hci
                    cases hc
                    rw [hoff o0 ho]
                    obtain ⟨k'', e⟩ := hcst c0 hci
                    cases e
                    rfl
                  · cases hc
              · rintro v m2 ⟨q, rfl, h⟩
                exact OkM.act (OkA.of_eq (a := q) (m' := m2) rfl h)
          · cases hc
        · cases hc
        · cases hc
      · -- the subobject whose address the elaborator's object holds
        rename_i q1 T x
        split at hc
        · rename_i r hx
          split at hc
          · rename_i w hw
            split at hc
            · rename_i ho
              cases hc
              obtain ⟨id, p, hl, hcell, hv, q, hadr, hP⟩ := hg.1.find_adr hx
              obtain ⟨q0, o, hroot, hsub, rfl, hoff⟩ := hg.adr _ _ hadr
              show OkM ((evalRv ctx env F (.load (.pointer q1 T) (.var x)) >>= fun v => act (asPtr v)) m) _
              refine OkM.bind (evalRv_ptrVar hptr hl hcell hP q1 T F) ?_
              rintro _ m1 ⟨rfl, rfl⟩
              exact OkM.act (OkA.of_eq (a := ⟨q0.prov, q0.addr + o⟩) rfl
                ⟨hg, Frame.refl _ _ _, q0, o, w, hw, ho, hroot, hsub, rfl, hoff⟩)
            · cases hc
          · cases hc
        · exact mvLv_ok hpos hptr hg hc _
      · -- an lvalue after an expression that is evaluated first (§6.5.17p2)
        rename_i e lv'
        obtain ⟨⟨τe, Γe⟩, hre, hc⟩ := exc_bind hc
        dsimp only at hc
        cases F with
        | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
        | succ F1 =>
          show OkM ((evalRv ctx env (F1 + 1) (.comma e (.addrOf lv')) >>= fun v =>
            act (asPtr v)) m) _
          refine OkM.bind (P := fun v m2 => ∃ q, v = .ptr q ∧
            LvPost ctx funs Θ N env m pl Γ1 q m2) ?_ ?_
          · show OkM ((evalRv ctx env F1 e >>= fun _ => evalRv ctx env F1 (.addrOf lv')) m) _
            refine OkM.bind ((ihs F1 (by omega)).rv _ _ _ _ _ _ _ _ hg hre) ?_
            rintro _ m1 ⟨-, hg1, hf1⟩
            cases F1 with
            | zero => exact OkM.fuel
            | succ F2 =>
              show OkM ((evalLv ctx env F2 lv' >>= fun q => pure (Value.ptr q)) m1) _
              refine OkM.bind (IH F2 (by omega) (fun f hf => ihs f (by omega)) lv' env m1 Γe Γ1
                pl hg1 hc) ?_
              rintro q m2 ⟨hg2, hf2, h⟩
              exact OkM.pure ⟨q, rfl, hg2, hf1.trans hf2, h⟩
          · rintro v m2 ⟨q, rfl, h⟩
            exact OkM.act (OkA.of_eq (a := q) (m' := m2) rfl h)
      · -- the same after several such expressions
        rename_i a b e'
        split at hc
        · rename_i r hr
          cases hc
          exact mvLv_ok hpos hptr hg hr _
        obtain ⟨⟨τe, Γe⟩, hre, hc⟩ := exc_bind hc
        dsimp only at hc
        have after : ∀ (e : Expr) (f : Nat), f ≤ F → ∀ (m : Mem) (Γ : Scope), Good ctx funs Θ N m Γ env →
            chkAfter ctx.dm ctx.tenv funs G dev outs Γ e = .ok (pl, Γ1) →
            OkM (evalRv ctx env f e m) (fun v m2 => ∃ q, v = .ptr q ∧ LvPost ctx funs Θ N env m pl Γ1 q m2) := by
          intro e f
          induction f using Nat.strongRecOn generalizing e with
          | _ f ihf =>
            intro hf m Γ hg h
            cases f with
            | zero => exact OkM.fuel
            | succ f =>
              unfold chkAfter at h
              split at h
              · rename_i a e
                obtain ⟨⟨τa, Γa⟩, hra, h⟩ := exc_bind h
                show OkM ((evalRv ctx env f a >>= fun _ => evalRv ctx env f e) m) _
                refine OkM.bind ((ihs f (by omega)).rv _ _ _ _ _ _ _ _ hg hra) ?_
                rintro _ m1 ⟨-, hg1, hf1⟩
                refine (ihf f (Nat.lt_succ_self f) e (by omega) m1 Γa hg1 h).mono ?_
                rintro v m2 ⟨q, rfl, hg2, hf2, h2⟩
                exact ⟨q, rfl, hg2, hf1.trans hf2, h2⟩
              · rename_i lv
                show OkM ((evalLv ctx env f lv >>= fun q => pure (Value.ptr q)) m) _
                refine OkM.bind (IH f (by omega) (fun f' hf' => ihs f' (by omega)) lv env m Γ Γ1 pl hg h) ?_
                rintro q m2 h2
                exact OkM.pure ⟨q, rfl, h2⟩
              · cases h
        show OkM ((evalRv ctx env F (.comma a (.comma b e')) >>= fun v => act (asPtr v)) m) _
        refine OkM.bind (after (.comma a (.comma b e')) F (Nat.le_refl F) m Γ hg (by
          unfold chkAfter
          rw [hre]
          exact hc)) ?_
        rintro v m2 ⟨q, rfl, h⟩
        exact OkM.act (OkA.of_eq (a := q) (m' := m2) rfl h)
      · exact mvLv_ok hpos hptr hg hc _

/-- A pointer an argument gives where the function is called
(§6.5.2.2p4): an object whose address an argument takes is assigned as a
whole and, unless the parameter points to a const-qualified type, one the
program may assign (`Scope.rootsOk`); so the pointer points to an assigned
object allocated before the call. -/
theorem ptrOK_pointee {env : Env} {m : Mem} {Γ : Scope} {roots : Roots} {q : Quals} {U : CType}
    {qv : Pointer} (hg : Good ctx funs Θ N m Γ env) (hr : Γ.rootsOk roots = true)
    (hp : PtrOK ctx Θ N env m roots q U qv) :
    Pointee ctx.dm ctx.tenv Θ m.allocs.length m U q.const qv := by
  rcases hp with hp | ⟨x, id, base, o, hmem, hl, hsub, rfl⟩
  · exact hp.mono_n hg.bound
  · have hx := List.all_eq_true.1 hr _ hmem
    dsimp only at hx
    split at hx
    · rename_i w hw
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hx
      obtain ⟨⟨⟨hnp, hinit⟩, hro⟩, hfz⟩ := hx
      obtain ⟨id', base', hl', hty, hh⟩ := hg.1.find_root hw hnp hfz
      rw [hl] at hl'
      cases hl'
      refine ⟨id, base, o, hh.lt, rfl, hsub, ?_⟩
      rw [hty]
      exact (hh.mono fun j _ _ _ => Var.ini_init hinit j).mono_ro fun e =>
        hro.resolve_left (by rw [e]; exact Bool.false_ne_true)
    · cases hx

/-- The arguments where the function is called (§6.5.2.2p4): values the
parameters take (`ValOK`), for parameters not declared with
`__counted_by`. -/
theorem argOK_valOK {env : Env} {m : Mem} {Γ : Scope} {roots : Roots} {t : CType}
    {nd : Option Bound} {v : Value} {cn : Ident → Int}
    (hg : Good ctx funs Θ N m Γ env) (hr : Γ.rootsOk roots = true)
    (h : ArgOK ctx funs { Θ with cnt0 := cn } N env m roots (t, nd) v) (hnd : isPtr t = true → nd = none)
    (hfn : isFnPtr t = false) :
    ValOK ctx.dm ctx.tenv Θ m.allocs.length m t v := by
  cases t with
  | pointer q U =>
    obtain ⟨qv, rfl, hp⟩ := h
    have hU : isFn U = false := hfn
    simp only [hU, Bool.false_eq_true, ↓reduceIte] at hp
    obtain ⟨hp, -⟩ := hp
    exact ⟨qv, rfl, (hp (hnd rfl)).imp_right (ptrOK_pointee hg hr)⟩
  | composite ck tag => cases ck <;> exact h
  | int k =>
    obtain ⟨k', y, rfl, -⟩ := h
    exact ⟨k', y, rfl⟩
  | _ => exact h

/-- No object is asked for where the count is not greater than zero
(`Bound.zero`). -/
theorem zero_elems {Θ : Typing} {nd : Option Bound} (h0 : Bound.zero nd = true)
    {P : Pointer → Prop} {qv : Pointer} {b : Bound} (hb : nd = some b) (s : Nat) :
    ∀ K, b.le Θ K → ∀ i : Nat, (i : Int) < K → P ⟨qv.prov, qv.addr + i * s⟩ := by
  subst hb
  cases b with
  | any => simp [Bound.zero] at h0
  | lit n =>
    have hn : n ≤ 0 := by simpa [Bound.zero] using h0
    intro K hK i hi
    have hK' : K ≤ n := hK
    omega
  | cnt c k => simp [Bound.zero] at h0
  | sub c k d => simp [Bound.zero] at h0
  | diff c i k u => simp [Bound.zero] at h0

/-- One object will do for a count that is not greater than one
(`Bound.one`). -/
theorem one_elems {Θ : Typing} {nd : Option Bound} (h1 : Bound.one nd = true)
    {P : Pointer → Prop} {qv : Pointer} (h : P qv) {b : Bound} (hb : nd = some b) (s : Nat) :
    ∀ K, b.le Θ K → ∀ i : Nat, (i : Int) < K → P ⟨qv.prov, qv.addr + i * s⟩ := by
  subst hb
  obtain ⟨pr, ad⟩ := qv
  cases b with
  | any => simp [Bound.one] at h1
  | lit n =>
    have hn : n ≤ 1 := by simpa [Bound.one] using h1
    intro K hK i hi
    have hK' : K ≤ n := hK
    have : i = 0 := by omega
    subst this
    simpa using h
  | cnt c k => simp [Bound.one] at h1
  | sub c k d => simp [Bound.one] at h1
  | diff c i k u => simp [Bound.one] at h1

/-- An array of `n` elements will do for a count that is not greater than
`n` (`Bound.fits`). -/
theorem fits_lt {Θ : Typing} {nd : Option Bound} {n : Nat} (h : Bound.fits nd n = true)
    {b : Bound} (hb : nd = some b) {K : Int} (hK : b.le Θ K) {i : Nat} (hi : (i : Int) < K) :
    i < n := by
  subst hb
  cases b with
  | any => simp [Bound.fits] at h
  | lit c =>
    have hc : c ≤ n := by simpa [Bound.fits] using h
    have hK' : K ≤ c := hK
    omega
  | cnt c k => simp [Bound.fits] at h
  | sub c k d => simp [Bound.fits] at h
  | diff c i k u => simp [Bound.fits] at h

theorem lookup_at {x : Ident} {p : Pointer} : ∀ {env : Env}, env.lookup x = some p →
    ∃ k : Nat, env.reverse[k]? = some (x, p) ∧ k < env.length
  | [], h => by cases h
  | (y, q) :: env, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hy
      cases h
      have : x = y := by simpa using hy
      subst this
      exact ⟨env.length, by rw [List.reverse_cons, List.getElem?_append_right (by simp)]; simp, by simp⟩
    · obtain ⟨k, h1, h2⟩ := lookup_at h
      exact ⟨k, by rw [List.reverse_cons, List.getElem?_append_left (by simpa using h2)]; exact h1,
        Nat.lt_succ_of_lt h2⟩

/-- A pointer into an object the program names, or one past it, is valid (`Lives`). -/
theorem valid_own (hpos : 0 < ctx.dm.sizeOf .uchar) {env : Env} {m : Mem} {x : Ident} {id : AllocId}
    {base o S A : Nat} {b : Nat → Bool} {ro : Bool} {T : CType} (hl : env.lookup x = some ⟨.alloc id, base⟩)
    (hty : Θ id = T) (hh : HoldsG ctx.dm ctx.tenv m T b ro id ⟨.alloc id, base⟩)
    (hS : sizeAlign ctx.dm ctx.tenv T = some (S, A)) (ho : o ≤ S) : Lives ctx Θ N m env ⟨.alloc id, base + o⟩ := by
  obtain ⟨k, h1, h2⟩ := lookup_at hl
  subst hty
  exact .inr (.inr ⟨k, x, id, base, S, A, h1, rfl, hh.ok, hh.ne_adr hpos, hS, Nat.le_add_right _ _,
    Nat.add_le_add_left ho _⟩)

/-- The address of the object a name denotes as an argument for a
parameter of pointer type (`addrVar`, §6.5.3.2p3). -/
theorem sound_addrVar (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {Γ Γ1 : Scope} {q : Quals} {U : CType}
    {nd : Option Bound} {r1 : Roots} {x : Ident}
    (hg : Good ctx funs Θ N m Γ env) (hone : Bound.one nd = true)
    (hc : addrVar Γ q U x = .ok (Γ1, r1)) :
    ∃ a, (env ++ ctx.globals).lookup x = some a ∧
      ((∃ qv, Value.ptr a = .ptr qv ∧ PtrArg ctx Θ N env m r1 q U nd qv ∧
        ∀ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) → qv.addr % al = 0) ∧
      Good ctx funs Θ N m Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m) := by
  unfold addrVar at hc
  split at hc
  · rename_i w hw
    split at hc
    · rename_i hcond
      cases hc
      obtain ⟨hty, hnp, hfz⟩ := hcond
      have hnp' : isPtr w.ty = false := by rw [hty]; exact hnp
      obtain ⟨id, base, hl, hΘ, hh⟩ := hg.1.find_root hw hnp' hfz
      rw [hty] at hh hΘ
      have hok : PtrOK ctx Θ N env m [(x, q.const)] q U ⟨.alloc id, base⟩ :=
        .inr ⟨x, id, base, 0, List.mem_singleton.2 rfl, hl,
          by rw [hΘ]; exact Sub.root, rfl⟩
      obtain ⟨s, al, hsz⟩ := hh.wf.size
      have hlt := holdsG_sub_addr_lt hh Sub.root hsz
      exact ⟨_, hl, ⟨_, rfl,
        ⟨fun _ => .inr hok, fun b hb => ⟨by dsimp only; omega, valid_own (hpos _) (o := 0) hl hΘ hh hsz (Nat.zero_le _),
          s, al, hsz, holdsG_sub_aligned hh Sub.root hsz, one_elems hone hok hb s⟩⟩,
        fun s al hU => holdsG_sub_aligned hh Sub.root hU⟩, hg, Frame.refl _ _ _⟩
    · cases hc
  · cases hc

/-- Element `K` of an array an lvalue designates, as an argument
(`decayPlace`): the pointer, which may be one past the last element of the
array where the parameter is declared with `__counted_by` (§6.5.6p8), and
the elements from there on. -/
theorem sound_tail (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m m1 : Mem} {Γl Γ1 : Scope}
    {pl : Place} {q : Quals} {U : CType} {nd : Option Bound} {K : Nat} {r1 : Roots} {p : Pointer}
    (h : LvPost ctx funs Θ N env m pl Γl p m1) (hc : decayPlace q U nd K pl Γl = .ok (Γ1, r1)) :
    ∃ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) ∧
      (∀ k, ptrAddVal ctx U p (.int k (K : Int)) m1 = .ok (.ptr ⟨p.prov, p.addr + K * s⟩, m1)) ∧
      PtrArg ctx Θ N env m1 r1 q U nd ⟨p.prov, p.addr + K * s⟩ ∧
      (∀ s' al', sizeAlign ctx.dm ctx.tenv U = some (s', al') → (p.addr + K * s) % al' = 0) ∧
      Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1 := by
  unfold decayPlace at hc
  split at hc
  · rename_i w te n hw hsub
    split at hc
    · rename_i hcond
      obtain ⟨hte, hobj, hn, hKn, hKo, hfit⟩ := hcond
      obtain ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, -⟩ := h
      rw [hw] at hw'
      cases hw'
      rw [hsub, hte] at hs
      -- the array is part of an object, so it lies below the end of the
      -- address range and is aligned
      obtain ⟨ida, basea, oa, B, hqa, hsa, hha, -, -⟩ := hg1.1.find_obj hptr hw hobj hroot
      have hsA := hsa.trans hs
      obtain ⟨s, al, hsz⟩ := (holdsG_sub_wf hha hsA).elem_size
      have hz : sizeAlign ctx.dm ctx.tenv (.array U n) = some (n * s, al) := by
        simp [sizeAlign, hsz, Nat.ne_of_gt hn]
      have hltA := holdsG_sub_addr_lt hha hsA hz
      have hal0 := holdsG_sub_aligned hha hsA hz
      have hsal : s % al = 0 := by
        cases holdsG_sub_wf hha hsA with
        | arr _ hsz' _ hd =>
          rw [hsz] at hsz'
          cases hsz'
          exact hd
      have hKs : K * s ≤ n * s := Nat.mul_le_mul_right s hKn
      have hlt : q0.addr + o + K * s < 2 ^ (8 * ctx.dm.sizeofPointer) := by
        rw [hqa]
        dsimp only
        omega
      have hal : (q0.addr + o + K * s) % al = 0 := by
        rw [hqa]
        dsimp only
        rw [Nat.add_mod, show basea + oa + o = basea + (oa + o) from Nat.add_assoc .., hal0,
          Nat.mul_mod, hsal]
        simp
      have hadd : ∀ k, ptrAddVal ctx U ⟨q0.prov, q0.addr + o⟩ (.int k (K : Int)) m1 =
          .ok (.ptr ⟨q0.prov, q0.addr + o + K * s⟩, m1) := fun k => by
        rw [hqa]
        have := ptrAddVal_past hha hsA hsz hKn k
        simpa only [Nat.add_assoc] using this
      have haln : ∀ s' al', sizeAlign ctx.dm ctx.tenv U = some (s', al') →
          (q0.addr + o + K * s) % al' = 0 := fun s' al' h => by
        rw [hsz] at h
        cases h
        exact hal
      -- the elements from there on
      have fin : ∀ r, Lives ctx Θ N m1 (env ++ ctx.globals) ⟨q0.prov, q0.addr + o + K * s⟩ →
          (∀ i, i < n → PtrOK ctx Θ N env m1 r q U ⟨q0.prov, q0.addr + o + i * s⟩) →
          PtrArg ctx Θ N env m1 r q U nd ⟨q0.prov, q0.addr + o + K * s⟩ := fun r hvd hel =>
        ⟨fun hnd => .inr (hel K (hKo.resolve_right fun h => h hnd)), fun b hb =>
          ⟨hlt, hvd, s, al, hsz, hal, fun C hC i hi => by
            have hi' := fits_lt hfit hb hC hi
            have := hel (K + i) (by omega)
            rwa [Nat.add_mul, ← Nat.add_assoc] at this⟩⟩
      refine ⟨s, al, hsz, hadd, ?_⟩
      split at hc
      · rename_i hp
        split at hc
        · cases hc
        rename_i hout0
        have hout : w.out = false := by simpa using hout0
        split at hc
        · rename_i hconst
          cases hc
          have hPt := (hg1.1.root_pointee hptr hw hp hobj hout hroot).mono_ro (c' := q.const)
            fun e => hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
          exact ⟨fin _ (.inr (.inl ((hPt.sub hs).inObj hz _ hKs))) fun i hi => .inl (by
            have := hPt.sub (Sub.elem hs hsz hi)
            simpa only [Nat.add_assoc] using this), haln, hg1, hf1⟩
        · cases hc
      · rename_i hp
        cases hc
        have hnp : isPtr w.ty = false := by simpa using hp
        have hfz : w.hidden = false :=
          Var.not_hidden_agg ((Var.obj_np (Var.not_isPtr_ty hnp)).symm.trans hobj)
        obtain ⟨id, base, hl, hΘ, hh⟩ := hg1.1.find_root hw hnp hfz
        rw [Var.ty_of_obj hnp hobj] at hh hΘ
        cases hroot.obj hl (by rw [hΘ]; exact hh.ok)
        obtain ⟨S, A, hS⟩ := hh.wf.size
        obtain ⟨-, s1, a1, hz1, hle1, -, -⟩ := hs.bounds hh.wf hS
        rw [hz] at hz1; cases hz1
        exact ⟨fin _ (by
          rw [Nat.add_assoc]
          exact valid_own (hpos _) hl hΘ hh hS (by omega)) fun i hi => .inr ⟨pl.root, id, base, o + i * s, List.mem_singleton.2 rfl, hl,
          by rw [hΘ]; exact Sub.elem hs hsz hi, by rw [Nat.add_assoc]⟩, haln, hg1, hf1⟩
    · cases hc
  · cases hc
  · cases hc

/-- `a + K`, or `&a[K]`, as an argument (`tailPlace`): the address of the
array is evaluated, and the constant. -/
theorem sound_tailAdd (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {fuel : Nat} (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {m : Mem}
    {Γ Γl Γ1 : Scope} {pl : Place} {q : Quals} {U te : CType} {nd : Option Bound} {k : IntKind}
    {K : Int} {r1 : Roots} {lv : Expr} (hg : Good ctx funs Θ N m Γ env)
    (hrl : chkLv ctx.dm ctx.tenv funs G dev outs Γ lv = .ok (pl, Γl))
    (hc : tailPlace ctx.dm q U nd te k K pl Γl = .ok (Γ1, r1)) :
    OkM (evalRv ctx env fuel (.ptrAdd te (.decay lv) (.intConst k K)) m) (fun v m1 =>
      (∃ qv, v = .ptr qv ∧ PtrArg ctx Θ N env m1 r1 q U nd qv ∧
        ∀ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) → qv.addr % al = 0) ∧
      Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
  unfold tailPlace at hc
  split at hc
  case isFalse => cases hc
  rename_i hcond
  obtain ⟨rfl, h0, hr⟩ := hcond
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F (.decay lv) >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F (.intConst k K) >>= fun v2 => act (ptrAddVal ctx te p v2)) m) _
    cases F with
    | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
    | succ F1 =>
      refine OkM.bind (P := fun v m1 => ∃ p, v = .ptr p ∧
        LvPost ctx funs Θ N env m pl Γl p m1) ?_ ?_
      · show OkM ((evalLv ctx env F1 lv >>= fun q => pure (Value.ptr q)) m) _
        refine OkM.bind (sound_lv hpos hptr F1 (fun f hf => ihs f (by omega)) lv env m Γ Γl pl hg hrl) ?_
        intro q m1 h
        exact OkM.pure ⟨q, rfl, h⟩
      · rintro _ m1 ⟨p, rfl, hp⟩
        refine OkM.eq_abind (a := p) (m1 := m1) rfl ?_
        obtain ⟨s, al, hsz, hadd, h1, h2, h3, h4⟩ := sound_tail hpos hptr hp hc
        rw [Int.toNat_of_nonneg h0] at hadd
        refine OkM.bind (P := fun v m2 => v = .int k K ∧ m2 = m1) ?_ ?_
        · exact OkM.act (OkA.of_eq (constVal_ok hr m1) ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          exact OkM.act (OkA.of_eq (hadd k) ⟨⟨_, rfl, h1, h2⟩, h3, h4⟩)

/-- An argument for a parameter of pointer type (`chkPtr`): the address of
an object or of a subobject of one (§6.5.3.2p3), an array for its first
element (§6.3.2.1p3), or the pointer a parameter holds (§6.3.2.1p2). It is
aligned for the type it points to (§6.2.8p1), so a conversion to the
parameter's type keeps it (§6.3.2.3p7). Where the parameter is declared
with `__counted_by`, it points to the first of as many objects as the
bound of the count allows (`PtrArg`). -/
theorem sound_ptr (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) (e : Expr) (env : Env) (m : Mem) (Γ : Scope)
    (q : Quals) (U : CType) (nd : Option Bound) (Γ1 : Scope) (r1 : Roots)
    (hg : Good ctx funs Θ N m Γ env)
    (hc : chkPtr ctx.dm ctx.tenv funs G dev outs Γ q U nd e = .ok (Γ1, r1)) :
    OkM (evalRv ctx env fuel e m) (fun v m1 =>
      (∃ qv, v = .ptr qv ∧ PtrArg ctx Θ N env m1 r1 q U nd qv ∧
        ∀ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) → qv.addr % al = 0) ∧
      Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    unfold chkPtr at hc
    split at hc
    · -- the address of an object (§6.5.3.2p3)
      rename_i lv
      split at hc
      · -- of an element of an array and those after it
        split at hc
        · rename_i te lv' k K _
          obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
          show OkM ((evalLv ctx env F (.deref (.ptrAdd te (.decay lv') (.intConst k K))) >>= fun p =>
            pure (Value.ptr p)) m) _
          cases F with
          | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
          | succ F1 =>
            refine OkM.bind (P := fun p m1 => (PtrArg ctx Θ N env m1 r1 q U nd p ∧
              ∀ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) → p.addr % al = 0) ∧
              Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) ?_
              fun p m1 h => OkM.pure ⟨⟨p, rfl, h.1⟩, h.2⟩
            show OkM ((evalRv ctx env F1 (.ptrAdd te (.decay lv') (.intConst k K)) >>= fun v =>
              act (asPtr v)) m) _
            refine OkM.bind (sound_tailAdd hpos hptr (fun f hf => ihs f (by omega)) hg hrl hc) ?_
            rintro _ m1 ⟨⟨qv, rfl, h1⟩, h2⟩
            exact OkM.act (OkA.of_eq (a := qv) (m' := m1) rfl ⟨h1, h2⟩)
        · cases hc
      split at hc
      · rename_i hone
        split at hc
        · rename_i x
          obtain ⟨a, hl, hp⟩ := sound_addrVar hpos hg hone hc
          refine OkM.bind (evalLv_var hl F m) ?_
          rintro _ _ ⟨rfl, rfl⟩
          exact OkM.pure hp
        · obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
          dsimp only at hc
          unfold addrPlace at hc
          split at hc
          · rename_i w hw
            split at hc
            · rename_i hcond
              obtain ⟨hsub, hobj⟩ := hcond
              refine OkM.bind (sound_lv hpos hptr F (fun f hf => ihs f (by omega)) _ _ _ _ _ _
                hg hrl) ?_
              rintro p m1 ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, -⟩
              rw [hw] at hw'
              cases hw'
              rw [hsub] at hs
              split at hc
              · rename_i hp
                split at hc
                · cases hc
                rename_i hout0
                have hout : w.out = false := by simpa using hout0
                split at hc
                · rename_i hconst
                  cases hc
                  have hPt := hg1.1.root_pointee hptr hw hp hobj hout hroot
                  have hPt' := (hPt.sub hs).mono_ro (c' := q.const) fun e =>
                    hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
                  obtain ⟨s, al, hsz⟩ := hPt'.wf.size
                  have hok : PtrOK ctx Θ N env m1 [] q U ⟨q0.prov, q0.addr + o⟩ := .inl hPt'
                  exact OkM.pure ⟨⟨_, rfl,
                    ⟨fun _ => .inr hok, fun b hb => ⟨hPt'.addr_lt,
                      .inr (.inl (by simpa using hPt'.inObj hsz 0 (Nat.zero_le _))), s, al, hsz, hPt'.aligned hsz,
                      one_elems hone hok hb s⟩⟩,
                    fun s al hU => hPt'.aligned hU⟩, hg1, hf1⟩
                · cases hc
              · rename_i hp
                cases hc
                have hnp : isPtr w.ty = false := by simpa using hp
                have hfz : w.hidden = false :=
                  Var.not_hidden_agg ((Var.obj_np (Var.not_isPtr_ty hnp)).symm.trans hobj)
                obtain ⟨id, base, hl, hΘ, hh⟩ := hg1.1.find_root hw hnp hfz
                rw [Var.ty_of_obj hnp hobj] at hh hΘ
                cases hroot.obj hl (by rw [hΘ]; exact hh.ok)
                have hok : PtrOK ctx Θ N env m1 [(pl.root, q.const)] q U
                    ⟨.alloc id, base + o⟩ :=
                  .inr ⟨pl.root, id, base, o, List.mem_singleton.2 rfl, hl,
                    by rw [hΘ]; exact hs, rfl⟩
                obtain ⟨s, al, hsz⟩ := (holdsG_sub_wf hh hs).size
                have hlt := holdsG_sub_addr_lt hh hs hsz
                obtain ⟨S, A, hS⟩ := hh.wf.size
                obtain ⟨-, s1, a1, hz1, hle1, -, -⟩ := hs.bounds hh.wf hS
                exact OkM.pure ⟨⟨_, rfl,
                  ⟨fun _ => .inr hok, fun b hb => ⟨by dsimp only; omega,
                    valid_own (hpos _) hl hΘ hh hS (by omega), s, al, hsz,
                    holdsG_sub_aligned hh hs hsz, one_elems hone hok hb s⟩⟩,
                  fun s al hU => holdsG_sub_aligned hh hs hU⟩, hg1, hf1⟩
            · cases hc
          · cases hc
      · cases hc
    · -- a null pointer (§6.3.2.3p3)
      split at hc
      · rename_i hcond
        cases hc
        obtain ⟨hz, hokU⟩ := hcond
        obtain ⟨s, al, hsz⟩ := (okType_wf _ _ hokU).size
        exact OkM.pure ⟨⟨_, rfl, ⟨fun _ => .inl rfl, fun b hb => ⟨Nat.two_pow_pos _, .inl rfl, s, al, hsz,
          Nat.zero_mod _, zero_elems hz hb s⟩⟩,
          fun _ _ _ => Nat.zero_mod _⟩, hg, Frame.refl _ _ _⟩
      · cases hc
    · -- an array, for its first element (§6.3.2.1p3)
      rename_i lv
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      dsimp only at hc
      refine OkM.bind (sound_lv hpos hptr F (fun f hf => ihs f (by omega)) _ _ _ _ _ _
        hg hrl) ?_
      intro p m1 hp
      obtain ⟨s, al, hsz, -, h1, h2, h3, h4⟩ := sound_tail hpos hptr hp hc
      simp only [Nat.zero_mul, Nat.add_zero] at h1 h2
      exact OkM.pure ⟨⟨_, rfl, h1, h2⟩, h3, h4⟩
    · -- an array moved on by a constant (§6.5.6p8)
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      exact sound_tailAdd hpos hptr ihs hg hrl hc
    · -- the pointer a parameter holds
      split at hc
      · rename_i qx Ux x
        unfold passPtr at hc
        split at hc
        · -- one to an object of the function the scope knows (`Scope.target`):
          -- the address of that object
          rename_i y hy
          split at hc
          · rename_i hone
            obtain ⟨a, hl, hp⟩ := sound_addrVar hpos hg hone hc
            obtain ⟨idp, pp, a', w, idy, h1, hcell, hP, h2, -, -⟩ := hg.1.target hy
            rw [hl] at h2
            cases h2
            exact (evalRv_ptrVar hptr h1 hcell hP qx Ux (F + 1)).mono fun v m' ⟨e1, e2⟩ =>
              e1 ▸ e2 ▸ hp
          · cases hc
        rename_i hnt
        split at hc
        · rename_i w hw
          split at hc
          · rename_i hcond
            cases hc
            obtain ⟨hobj, hp, hconst, hpass, hokU, hout, hcn, hwmv⟩ := hcond
            have hro : ∀ {qq : Pointer}, Pointee ctx.dm ctx.tenv Θ N m U w.ro qq →
                Pointee ctx.dm ctx.tenv Θ N m U q.const qq := fun h => h.mono_ro fun e =>
              hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
            obtain ⟨s, al, hsz⟩ := (okType_wf _ _ hokU).size
            -- the pointer the parameter holds: aligned, and a null pointer or
            -- one to an object where it is not declared with `__counted_by`
            obtain ⟨id, p, qv, hl, hcell, hP, hal, hPt, hvd⟩ : ∃ id p qv,
                (env ++ ctx.globals).lookup x = some p ∧ CellP ctx.dm m id p ∧
                HoldsP ctx.dm m id qv ∧ qv.addr % al = 0 ∧
                (w.cnt = none → PointeeN ctx.dm ctx.tenv Θ N m U w.ro qv) ∧
                (qv = Pointer.null ∨ InObj ctx.dm ctx.tenv Θ N m qv) := by
              cases hcw : w.cnt with
              | none =>
                obtain ⟨id, p, qv, hl, hcell, hP, hPt, -⟩ := hg.1.find_ptr hw hp hobj hout hcw
                exact ⟨id, p, qv, hl, hcell, hP, PointeeN.aligned hPt hsz, fun _ => hPt,
                  hPt.imp_right fun h => by simpa using h.inObj hsz 0 (Nat.zero_le _)⟩
              | some c =>
                obtain ⟨id, p, qv, s', al', hl, hcell, hP, hsz', hal, hvd, -⟩ :=
                  hg.1.find_elem hw hp hobj hcw (.inl hwmv) hout
                rw [hsz] at hsz'
                cases hsz'
                exact ⟨id, p, qv, hl, hcell, hP, hal, nofun, hvd⟩
            have hqlt : qv.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
              obtain ⟨_, _, _, h⟩ := hP
              exact h
            have hels : ∀ b, nd = some b → ∀ K, b.le Θ K → ∀ i : Nat, (i : Int) < K →
                PtrOK ctx Θ N env m [] q U ⟨qv.prov, qv.addr + i * s⟩ := by
              intro b hb
              cases b with
              | cnt c k =>
                subst hb
                have hcw : w.cnt = some c := by simpa [Bound.pass] using hpass
                obtain ⟨s', al', hsz', hall⟩ :=
                  hg.1.elems_of hptr hw hp hobj hcw (.inl hwmv) hout hl hcell hP
                rw [hsz] at hsz'
                cases hsz'
                intro K hK i hi
                exact .inl (hro (hall i (Int.lt_of_lt_of_le hi hK)).1)
              | sub c k d =>
                subst hb
                have hp' : w.cnt = some c ∧ 0 ≤ d := by simpa [Bound.pass] using hpass
                obtain ⟨s', al', hsz', hall⟩ :=
                  hg.1.elems_of hptr hw hp hobj hp'.1 (.inl hwmv) hout hl hcell hP
                rw [hsz] at hsz'
                cases hsz'
                intro K hK i hi
                have hK' : K ≤ Θ.cnt c - d := hK
                exact .inl (hro (hall i (by omega)).1)
              | any =>
                exact zero_elems (by subst hb; simpa [Bound.pass] using hpass) hb s
              | diff c i k u =>
                exact zero_elems (by subst hb; simpa [Bound.pass] using hpass) hb s
              | lit n =>
                subst hb
                simp only [Bound.pass, Bool.or_eq_true, decide_eq_true_eq] at hpass
                rcases hpass with hpass | hpass
                · exact zero_elems (by simpa [Bound.zero] using hpass) rfl s
                cases hz : w.cnt.bind szOf with
                | none => rw [hz] at hpass; cases hpass
                | some k =>
                rw [hz] at hpass
                simp only [Option.any_some, decide_eq_true_eq] at hpass
                obtain ⟨c, hcw, hz⟩ := Option.bind_eq_some_iff.1 hz
                obtain ⟨s', al', hsz', hall⟩ :=
                  hg.1.elems_of hptr hw hp hobj hcw (.inl hwmv) hout hl hcell hP
                rw [hsz] at hsz'
                cases hsz'
                intro K hK i hi
                have hK' : K ≤ n := hK
                exact .inl (hro (hall i (by unfold Typing.cnt; rw [hz]; dsimp only; omega)).1)
            refine OkM.bind (evalLv_var hl F m) ?_
            rintro _ _ ⟨rfl, rfl⟩
            exact OkM.act (OkA.of_eq (loadVal_ptr hptr qx Ux hcell hP)
              ⟨⟨qv, rfl, ⟨fun hn => (hPt (hcn.resolve_right fun h => h hn)).imp_right
                  fun h => .inl (hro h), fun b hb => ⟨hqlt, hvd.imp_right .inl, s, al, hsz, hal, hels b hb⟩⟩,
                fun s' al' hU => by rw [hsz] at hU; cases hU; exact hal⟩, hg, Frame.refl _ _ _⟩)
          · cases hc
        · cases hc
      · cases hc
    · -- a parameter declared with `__counted_by` moved on by a constant
      -- checked against its count (§6.5.6p8)
      rename_i te qp Tp x g
      obtain ⟨⟨τi, Γi⟩, hri, hc2⟩ := exc_bind hc
      clear hc
      dsimp only at hc2
      split at hc2
      · rename_i c kc K v0 v hcg hK hv0 hv
        split at hc2
        · rename_i hcond
          cases hc2
          obtain ⟨hobj0, hp0, hout0, hmv0, hcnt, hobj, hp, hout, hbok, rfl, hK1, hconst, hmv⟩ := hcond
          obtain ⟨id, p, qv, hl, hcell, hP⟩ := hg.1.find_held hv0 hp0 hobj0 hout0 hmv0
          obtain ⟨hlt0, hok0, hnmv0⟩ := hg.1.ptr_cell hv0 hp0 hmv0 hl hcell
          show OkM ((evalRv ctx env F (.load (.pointer qp Tp) (.var x)) >>= fun v1 =>
              act (asPtr v1) >>= fun q =>
              evalRv ctx env F g >>= fun v2 => act (ptrAddVal ctx te q v2)) m) _
          refine OkM.bind (evalRv_ptrVar hptr hl hcell hP qp Tp F) ?_
          rintro _ m0 ⟨rfl, hm0⟩
          subst m0
          refine OkM.eq_abind (a := qv) (m1 := m) rfl ?_
          refine OkM.bind (((ihs F (by omega)).rv _ _ _ _ _ _ _ _ hg hri).and_ok
            fun v m2 h => And.intro (cguard_inv hpos hcg h) (cguard_const hcg hK h)) ?_
          rintro _ m2 ⟨⟨-, hg2, hf2⟩, ⟨k', xi, rfl, h0, hx⟩, ⟨k'', hk⟩⟩
          cases hk
          obtain ⟨wc, hwc, hfz, hvn, rfl, hcn'⟩ := boundOk_cnt hbok
          obtain ⟨pc, hlc, hldc, hin⟩ := count_load hpos hg2.1 hwc hfz hvn
          have hle := hx pc _ hlc hldc hin
          simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at hle
          obtain ⟨j, rfl⟩ : ∃ j : Nat, K = ((j + 1 : Nat) : Int) := ⟨K.toNat - 1, by omega⟩
          have hsame := hf2.ptr id hlt0 hok0 hnmv0
          obtain ⟨s, al, hsz, hall⟩ := hg2.1.elems_of hptr hv hp hobj hcnt (.inr hcn') hout hl
            (hcell.of_eq hsame) (hP.of_eq hsame)
          have hlt0' : ((0 : Nat) : Int) < Θ.cnt c := by omega
          have hltj : ((j : Nat) : Int) < Θ.cnt c := by omega
          have hj := (hall j hltj).1
          have hpa := ptrAddVal_upto (hall 0 hlt0').1 hj (Nat.le_refl _) hsz k'
          have hsm := Wf.size_mod hj.wf hsz
          have hmul : (j + 1) * s = j * s + s := Nat.succ_mul j s
          have hend : qv.addr + j * s + s < 2 ^ (8 * ctx.dm.sizeofPointer) := hj.end_lt hsz
          have hal : (qv.addr + (j + 1) * s) % al = 0 := by
            rw [hmul, ← Nat.add_assoc]
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero (hj.aligned hsz))
              (Nat.dvd_of_mod_eq_zero hsm))
          have hro : ∀ {qq : Pointer}, Pointee ctx.dm ctx.tenv Θ N m2 te v.ro qq →
              Pointee ctx.dm ctx.tenv Θ N m2 te q.const qq := fun h => h.mono_ro fun e =>
            hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
          refine OkM.act (OkA.of_eq hpa ⟨⟨_, rfl, ⟨fun hn => ?_, fun b hb => ?_⟩,
            fun s' al' hU => ?_⟩, hg2, hf2⟩)
          · rw [hn] at hmv
            simp [Bound.moved] at hmv
          · rw [hb] at hmv
            cases b with
            | sub c2 k2 d =>
              have hmv' : c2 = c ∧ ((j + 1 : Nat) : Int) ≤ d := by simpa [Bound.moved] using hmv
              obtain ⟨rfl, hd⟩ := hmv'
              refine ⟨by dsimp only; rw [hmul]; omega, .inr (.inl (by
                have := hj.inObj hsz s (Nat.le_refl _)
                rwa [hmul, ← Nat.add_assoc])), s, al, hsz, hal, fun K2 hK2 i hi => .inl ?_⟩
              have hK2' : K2 ≤ Θ.cnt c2 - d := hK2
              have hlt : (((j + 1) + i : Nat) : Int) < Θ.cnt c2 := by omega
              have := hro (hall _ hlt).1
              simpa only [Nat.add_mul, Nat.add_assoc] using this
            | _ => simp [Bound.moved] at hmv
          · rw [hsz] at hU
            cases hU
            exact hal
        · cases hc2
      · cases hc2
    · cases hc

/-- An object of static storage duration that the scope names
(`Scope.isStatic`) was allocated before the function was called
(`Good.glob`). -/
theorem Good.static_lt (hG : G.length = ctx.globals.length) {m : Mem} {Γ : Scope} {env : Env}
    (hg : Good ctx funs Θ N m Γ env) {x : Ident} (hs : Scope.isStatic G Γ x = true)
    {id : AllocId} {base : Nat} (hl : (env ++ ctx.globals).lookup x = some ⟨.alloc id, base⟩) :
    id < N := by
  have hel : Γ.length - G.length = env.length := by
    have := hg.1.length
    rw [List.length_append] at this
    omega
  have hn : List.find? (fun v => v.name == x) (Γ.take env.length) = none := by
    unfold Scope.isStatic at hs
    rwa [hel, Option.isNone_iff_eq_none] at hs
  rw [hg.1.lookup_static hn] at hl
  exact hg.glob id (mem_ids_of_lookup hl)

/-- The address of a subobject of an object of static storage duration
that no object of the function hides, where the scope has the objects
of static storage duration as the check starts each function with. -/
theorem staticP_of {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : G.length = ctx.globals.length) (hgo : Scope.globsOk G Δ = true) {x : Ident} {w : Var}
    (hf : Δ.find x = some w) (hst : Scope.isStatic G Δ x = true) {id : AllocId} {base : Nat}
    (hl : (env ++ ctx.globals).lookup x = some ⟨.alloc id, base⟩) (hnp : isPtr w.ty = false)
    (hfz : w.hidden = false) (hinit : w.init = true) {o : Nat} {U : CType}
    (hs : Sub ctx.dm ctx.tenv w.ty o U) {c : Bool} (hro : c = false → w.ro = false) :
    StaticP ctx G U c ⟨.alloc id, base + o⟩ := by
  have hel : Δ.length - G.length = env.length := by
    have := hg.1.length
    rw [List.length_append] at this
    omega
  have hn : List.find? (fun v => v.name == x) (Δ.take env.length) = none := by
    unfold Scope.isStatic at hst
    rwa [hel, Option.isNone_iff_eq_none] at hst
  have hdrop := hg.1.drop_eq hG hgo
  have hfG : G.find x = some w := by
    rw [← List.take_append_drop env.length Δ, Scope.find_append_none hn, hdrop] at hf
    exact hf
  rw [hg.1.lookup_static hn] at hl
  obtain ⟨i, p, h1, h2, h3⟩ := (hg.1.tail hG hgo).find_pos hfG
  rw [hl] at h3
  cases h3
  exact .inr ⟨i, w, x, id, base, o, h1, h2, hnp, hfz, hinit, Scope.find_adr hf, hs, rfl, hro⟩

/-- A pointer a function returned, where its caller holds it: the
objects of static storage duration are assigned there, so it points to
an object of its type all of which is assigned, allocated before the
function's own (`PointeeN`). -/
theorem StaticP.pointee {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : G.length = ctx.globals.length) (hgo : Scope.globsOk G Δ = true) {U : CType} {c : Bool}
    {q : Pointer} (h : StaticP ctx G U c q) : PointeeN ctx.dm ctx.tenv Θ N m U c q := by
  rcases h with rfl | ⟨i, w, x, id, base, o, h1, h2, hnp, hfz, hinit, hadr, hs, rfl, hro⟩
  · exact .inl rfl
  obtain ⟨id', hslot⟩ := (hg.1.tail hG hgo).slot_at h1 h2 hadr
  obtain ⟨hty, hh⟩ := (Slot.obj_iff (Var.not_isPtr_ty hnp) hfz).1 hslot
  have hid : id' = id := by
    obtain ⟨a, S, A, -, hp, -⟩ := hh
    cases hp; rfl
  subst hid
  refine .inr ⟨id', base, o, hg.glob id' (mem_ids_of_getElem h2), rfl, by rw [hty]; exact hs, ?_⟩
  rw [hty]
  exact (hh.mono fun o _ _ _ => Var.ini_of_init hinit o).mono_ro hro

/-- The address an object of pointer type of the function is assigned
where it is not a pointer the function holds (`chkAddr`): a pointer to an
object of the type `U` allocated before the function was called, all of
it assigned, and writable unless `q` is `const`. An object of static
storage duration lives as long as the execution (§6.2.4p3), and the
objects a pointer of the function points to were allocated before it was
called (`Pointee`). -/
theorem sound_addr (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hG : G.length = ctx.globals.length) (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) (e : Expr) (env : Env) (m : Mem)
    (st : Bool) (Γ : Scope) (q : Quals) (U : CType) (Δ : Scope)
    (hg : Good ctx funs Θ N m Γ env)
    (hc : chkAddr ctx.dm ctx.tenv funs G dev outs st Γ q U e = .ok Δ) :
    OkM (evalRv ctx env fuel e m) (fun v m1 => ∃ qv, v = .ptr qv ∧
      Pointee ctx.dm ctx.tenv Θ N m1 U q.const qv ∧
      Good ctx funs Θ N m1 Δ env ∧ Frame ctx.dm ctx.tenv Θ N m m1 ∧
      (st = true → Scope.globsOk G Δ = true → StaticP ctx G U q.const qv)) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    unfold chkAddr at hc
    split at hc
    · -- the address of an object of static storage duration (§6.5.3.2p3)
      rename_i x
      split at hc
      · rename_i w hw
        split at hc
        · rename_i hcond
          cases hc
          obtain ⟨hty, hnp, hfz, hinit, hconst, hst⟩ := hcond
          have hnp' : isPtr w.ty = false := by rw [hty]; exact hnp
          obtain ⟨id, base, hl, hΘ, hh⟩ := hg.1.find_root hw hnp' hfz
          rw [hty] at hh hΘ
          have hlt := hg.static_lt hG hst hl
          refine OkM.bind (evalLv_var hl F m) ?_
          rintro _ _ ⟨rfl, rfl⟩
          have hro : q.const = false → w.ro = false := fun e =>
            hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
          refine OkM.pure ⟨_, rfl, ⟨id, base, 0, hlt, rfl, by rw [hΘ]; exact Sub.root, ?_⟩,
            hg, Frame.refl _ _ _, fun _ hgo => staticP_of hg hG hgo hw hst hl hnp' hfz hinit
              (o := 0) (by rw [hty]; exact Sub.root) hro⟩
          rw [hΘ]
          exact (hh.mono fun o _ _ _ => Var.ini_of_init hinit o).mono_ro hro
        · cases hc
      · cases hc
    · -- the address of a subobject (§6.5.3.2p3)
      rename_i lv hnv
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i hok
        cases hc
        refine OkM.bind (sound_lv hpos hptr F (fun f hf => ihs f (by omega)) _ _ _ _ _ _
          hg hrl) ?_
        rintro p m1 ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, -⟩
        unfold addrOk at hok
        rw [hw'] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          Bool.or_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨hobj, hsub⟩, hconst⟩, hrest⟩ := hok
        rw [hsub] at hs
        have hro : q.const = false → w'.ro = false := fun e =>
          hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
        split at hrest
        · rename_i hp
          obtain ⟨hst0, hout⟩ : st = false ∧ w'.out = false := by simpa using hrest
          refine OkM.pure ⟨_, rfl, ?_, hg1, hf1, fun h => by rw [hst0] at h; cases h⟩
          exact ((hg1.1.root_pointee hptr hw' hp hobj hout hroot).sub hs).mono_ro hro
        · rename_i hp
          have hnp : isPtr w'.ty = false := by simpa using hp
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨hinit, hst⟩ := hrest
          have hfz : w'.hidden = false :=
            Var.not_hidden_agg ((Var.obj_np (Var.not_isPtr_ty hnp)).symm.trans hobj)
          obtain ⟨id, base, hl, hΘ, hh⟩ := hg1.1.find_root hw' hnp hfz
          rw [Var.ty_of_obj hnp hobj] at hh hΘ
          cases hroot.obj hl (by rw [hΘ]; exact hh.ok)
          refine OkM.pure ⟨_, rfl, ⟨id, base, o, hg1.static_lt hG hst hl, rfl,
            by rw [hΘ]; exact hs, ?_⟩, hg1, hf1, fun _ hgo => staticP_of hg1 hG hgo hw' hst hl hnp
              hfz hinit (by rw [Var.ty_of_obj hnp hobj]; exact hs) hro⟩
          rw [hΘ]
          exact (hh.mono fun o _ _ _ => Var.ini_of_init hinit o).mono_ro hro
      · cases hc
    · -- an array, for its first element (§6.3.2.1p3)
      rename_i lv
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i hok
        cases hc
        refine OkM.bind (sound_lv hpos hptr F (fun f hf => ihs f (by omega)) _ _ _ _ _ _
          hg hrl) ?_
        rintro p m1 ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, -⟩
        unfold addrOk at hok
        rw [hw'] at hok
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          Bool.or_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨hobj, hsub⟩, hconst⟩, hrest⟩ := hok
        obtain ⟨te, n, hsa, rfl, hn⟩ : ∃ te n, pl.sub = .array te n ∧ te = U ∧ 0 < n := by
          revert hsub
          cases pl.sub with
          | array te n =>
            intro h
            simp only [decide_eq_true_eq] at h
            exact ⟨te, n, rfl, h⟩
          | _ => simp
        · rw [hsa] at hs
          have hro : q.const = false → w'.ro = false := fun e =>
            hconst.resolve_left (by rw [e]; exact Bool.false_ne_true)
          split at hrest
          · rename_i hp
            obtain ⟨hst0, hout⟩ : st = false ∧ w'.out = false := by simpa using hrest
            refine OkM.pure ⟨_, rfl, ?_, hg1, hf1, fun h => by rw [hst0] at h; cases h⟩
            have hPt := hg1.1.root_pointee hptr hw' hp hobj hout hroot
            obtain ⟨s, al, hsz⟩ := (hPt.sub hs).wf.elem_size
            have hs0 := Sub.elem hs hsz hn
            simp only [Nat.zero_mul, Nat.add_zero] at hs0
            exact (hPt.sub hs0).mono_ro hro
          · rename_i hp
            have hnp : isPtr w'.ty = false := by simpa using hp
            simp only [Bool.and_eq_true] at hrest
            obtain ⟨hinit, hst⟩ := hrest
            have hfz : w'.hidden = false :=
              Var.not_hidden_agg ((Var.obj_np (Var.not_isPtr_ty hnp)).symm.trans hobj)
            obtain ⟨id, base, hl, hΘ, hh⟩ := hg1.1.find_root hw' hnp hfz
            rw [Var.ty_of_obj hnp hobj] at hh hΘ
            cases hroot.obj hl (by rw [hΘ]; exact hh.ok)
            obtain ⟨s, al, hsz⟩ := (holdsG_sub_wf hh hs).elem_size
            have hs0 := Sub.elem hs hsz hn
            simp only [Nat.zero_mul, Nat.add_zero] at hs0
            refine OkM.pure ⟨_, rfl, ⟨id, base, o, hg1.static_lt hG hst hl, rfl,
              by rw [hΘ]; exact hs0, ?_⟩, hg1, hf1, fun _ hgo => staticP_of hg1 hG hgo hw' hst hl
                hnp hfz hinit (by rw [Var.ty_of_obj hnp hobj]; exact hs0) hro⟩
            rw [hΘ]
            exact (hh.mono fun o _ _ _ => Var.ini_of_init hinit o).mono_ro hro
      · cases hc
    · -- a conversion that adds a `const` (§6.3.2.3p2)
      rename_i src dst e'
      split at hc
      · rename_i hcond
        obtain ⟨rfl, -⟩ := hcond
        refine OkM.bind (sound_addr hpos hptr hG F (fun f hf => ihs f (by omega)) e' env m st Γ q U
          Δ hg hc) ?_
        rintro _ m1 ⟨qv, rfl, hPt, hg1, hf1, hsp⟩
        exact OkM.act (OkA.of_eq (castVal_ptr _ fun s al hU => hPt.aligned hU)
          ⟨qv, rfl, hPt, hg1, hf1, hsp⟩)
      · cases hc
    · cases hc
termination_by e

/-- An address `chkCmpAddr` takes is one `chkAddr` takes for a pointer to
the type of the subobject, `const`. -/
theorem chkCmpAddr_addr {dm : DataModel} {tenv : TypeEnv} {funs : List FunDef} {G : Scope}
    {dev : Nat → Nat → Bool} {outs : Sig} {Γ Δ : Scope} {e : Expr}
    (h : chkCmpAddr dm tenv funs G dev outs Γ e = .ok Δ) :
    ∃ U, chkAddr dm tenv funs G dev outs false Γ { const := true } U e = .ok Δ := by
  unfold chkCmpAddr at h
  split at h
  · rename_i x
    split at h
    · rename_i w hw
      split at h
      · rename_i hc
        cases h
        obtain ⟨h1, h2, h3, h4⟩ := hc
        refine ⟨w.ty, ?_⟩
        simp [chkAddr, hw, h1, h2, h3, h4]
      · cases h
    · cases h
  · rename_i lv hnv
    obtain ⟨⟨pl, Γl⟩, hrl, h⟩ := exc_bind h
    dsimp only at h
    split at h
    · rename_i hok
      cases h
      refine ⟨pl.sub, ?_⟩
      unfold chkAddr
      split
      · rename_i x' e'; cases e'; exact absurd rfl (hnv x')
      · rename_i heq
        cases heq
        simp only [hrl]
        simp [bind, Except.bind, hok]
      all_goals simp_all
    · cases h
  · rename_i lv
    obtain ⟨⟨pl, Γl⟩, hrl, h⟩ := exc_bind h
    dsimp only at h
    split at h
    · rename_i te n hsa
      split at h
      · rename_i hok
        cases h
        exact ⟨te, by simp [chkAddr, hrl, hok, bind, Except.bind]⟩
      · cases h
    · cases h
  · cases h

/-- An operand of an equality of pointers that `chkRv` takes besides a
pointer the function holds: an address `chkCmpAddr` takes, or what a call
returns (`retCmp`), null or to an object of static storage duration that
is assigned, so live (§6.2.4p2). -/
theorem sound_cmpOpd (hpos : ∀ k, 0 < ctx.dm.sizeOf k)
    (hptr : 0 < ctx.dm.sizeofPointer) (hG : G.length = ctx.globals.length) (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {e : Expr} {env : Env} {m : Mem}
    {Γ Δ : Scope} (hg : Good ctx funs Θ N m Γ env)
    (hc : (if isPtrCall e = true then
        chkRv ctx.dm ctx.tenv funs G dev outs Γ e >>= retCmp G
      else chkCmpAddr ctx.dm ctx.tenv funs G dev outs Γ e) = .ok Δ) :
    OkM (evalRv ctx env fuel e m) (fun v m1 => ∃ p, v = .ptr p ∧ LiveP m1 p ∧
      Good ctx funs Θ N m1 Δ env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
  split at hc
  · obtain ⟨⟨τ, Γ1⟩, hr, hc⟩ := exc_bind hc
    unfold retCmp at hc
    dsimp only at hc
    split at hc
    · split at hc
      · rename_i hgo
        cases hc
        refine ((ihs fuel (Nat.le_refl _)).rv _ _ _ _ _ _ _ _ hg hr).mono ?_
        rintro v m1 ⟨hv, hg1, hf1⟩
        obtain ⟨qv, rfl, hsp⟩ := hv
        exact ⟨qv, rfl, (hsp.pointee hg1 hG hgo).live, hg1, hf1⟩
      · cases hc
    · cases hc
  · obtain ⟨U, hU⟩ := chkCmpAddr_addr hc
    exact (sound_addr hpos hptr hG fuel ihs e env m false Γ _ U Δ hg hU).mono
      fun v m1 ⟨qv, hv, hq, hg1, hf1, _⟩ => ⟨qv, hv, PointeeN.live (.inr hq), hg1, hf1⟩

/-- An equality of pointers (§6.5.9p6) of a pointer the function holds or a
null pointer and an address `chkCmpAddr` takes or what a call returns: the pointer is not
indeterminate after the address is evaluated, since it points to an object
allocated before the function's own (`PointeeN`), and the address points
to such an object too (`sound_addr`). -/
theorem sound_ptrCmp_held_addr (hpos : ∀ k, 0 < ctx.dm.sizeOf k)
    (hptr : 0 < ctx.dm.sizeofPointer) (hG : G.length = ctx.globals.length) (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {op : DataModel.CmpOp}
    (hop : op = .eq ∨ op = .ne) {e1 e2 : Expr} {o1 : Option Ident} {env : Env} {m : Mem}
    {Γ Δ : Scope} (hg : Good ctx funs Θ N m Γ env) (h1 : ptrOpd e1 = some o1)
    (hh1 : ptrHeld Γ o1 = true)
    (hc : (if isPtrCall e2 = true then
        chkRv ctx.dm ctx.tenv funs G dev outs Γ e2 >>= retCmp G
      else chkCmpAddr ctx.dm ctx.tenv funs G dev outs Γ e2) = .ok Δ) :
    OkM (evalRv ctx env (fuel + 1) (.ptrCmp op e1 e2) m)
      (fun v m' => (∃ b, v = intVal b) ∧ Good ctx funs Θ N m' Δ env ∧
        Frame ctx.dm ctx.tenv Θ N m m') := by
  show OkM ((evalRv ctx env fuel e1 >>= fun v1 => act (asPtr v1) >>= fun p =>
    evalRv ctx env fuel e2 >>= fun v2 => act (ptrCmpVal op p v2)) m) _
  refine OkM.bind (evalRv_ptrOpd hptr hg.1 h1 hh1 fuel) ?_
  rintro _ _ ⟨p, U1, c1, rfl, hp, rfl⟩
  refine OkM.eq_abind (asPtr_ptr p _) ?_
  refine OkM.bind (sound_cmpOpd hpos hptr hG fuel ihs hg hc) ?_
  rintro _ m1 ⟨qv, rfl, hq, hg1, hf1⟩
  exact (ptrCmp_live hop (PointeeN.live (hp.pres hf1.pres)) hq).mono
    fun v m' h => ⟨h.1, h.2 ▸ hg1, h.2 ▸ hf1⟩

/-- An equality of pointers (§6.5.9p6) of an address `chkCmpAddr` takes and
a pointer the function holds or a null pointer in the scope after it. -/
theorem sound_ptrCmp_addr_held (hpos : ∀ k, 0 < ctx.dm.sizeOf k)
    (hptr : 0 < ctx.dm.sizeofPointer) (hG : G.length = ctx.globals.length) (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {op : DataModel.CmpOp}
    (hop : op = .eq ∨ op = .ne) {e1 e2 : Expr} {o2 : Option Ident} {env : Env} {m : Mem}
    {Γ Δ : Scope} (hg : Good ctx funs Θ N m Γ env)
    (hc : (if isPtrCall e1 = true then
        chkRv ctx.dm ctx.tenv funs G dev outs Γ e1 >>= retCmp G
      else chkCmpAddr ctx.dm ctx.tenv funs G dev outs Γ e1) = .ok Δ) (h2 : ptrOpd e2 = some o2)
    (hh2 : ptrHeld Δ o2 = true) :
    OkM (evalRv ctx env (fuel + 1) (.ptrCmp op e1 e2) m)
      (fun v m' => (∃ b, v = intVal b) ∧ Good ctx funs Θ N m' Δ env ∧
        Frame ctx.dm ctx.tenv Θ N m m') := by
  show OkM ((evalRv ctx env fuel e1 >>= fun v1 => act (asPtr v1) >>= fun p =>
    evalRv ctx env fuel e2 >>= fun v2 => act (ptrCmpVal op p v2)) m) _
  refine OkM.bind (sound_cmpOpd hpos hptr hG fuel ihs hg hc) ?_
  rintro _ m1 ⟨p, rfl, hp, hg1, hf1⟩
  refine OkM.eq_abind (asPtr_ptr p _) ?_
  refine OkM.bind (evalRv_ptrOpd hptr hg1.1 h2 hh2 fuel) ?_
  rintro _ _ ⟨q, U2, c2, rfl, hq, rfl⟩
  exact (ptrCmp_live hop hp (PointeeN.live hq)).mono
    fun v m' h => ⟨h.1, h.2 ▸ hg1, h.2 ▸ hf1⟩

theorem StaticP.mono_ro {U : CType} {c c' : Bool} {q : Pointer} (h : StaticP ctx G U c q)
    (hc : c' = false → c = false) : StaticP ctx G U c' q := by
  rcases h with rfl | ⟨i, w, x, id, base, o, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact .inl rfl
  · exact .inr ⟨i, w, x, id, base, o, h1, h2, h3, h4, h5, h6, h7, h8, fun e => h9 (hc e)⟩

/-- The pointer a call returns (`chkPtrCall`): the function's type says it
is null or points to an object of static storage duration (`Ty.ptr`,
`StaticP`), and the check has seen every object of static storage
duration assigned where the call returns. -/
theorem sound_ptrCall (hptr : 0 < ctx.dm.sizeofPointer) (hG : G.length = ctx.globals.length)
    (fuel : Nat) (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) (e : Expr) (env : Env)
    (m : Mem) (Γ : Scope) (q : Quals) (U : CType) (Δ : Scope) (hg : Good ctx funs Θ N m Γ env)
    (hc : chkPtrCall ctx.dm ctx.tenv funs G dev outs Γ q U e = .ok Δ) :
    OkM (evalRv ctx env fuel e m) (fun v m1 => ∃ qv, v = .ptr qv ∧
      StaticP ctx G U q.const qv ∧ Scope.globsOk G Δ = true ∧
      Good ctx funs Θ N m1 Δ env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
  unfold chkPtrCall at hc
  split at hc
  · rename_i fty f args
    obtain ⟨⟨τ, Γ1⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i q' U' hτ
      split at hc
      · rename_i hcond
        cases hc
        obtain ⟨rfl, hcq, hgo⟩ := hcond
        refine ((ihs fuel (Nat.le_refl _)).rv _ _ _ _ _ _ _ _ hg hr).mono ?_
        rintro v m1 ⟨hv, hg1, hf1⟩
        obtain ⟨qv, rfl, hsp⟩ := hv
        refine ⟨qv, rfl, hsp.mono_ro fun e => ?_, hgo, hg1, hf1⟩
        rcases hcq with h | h
        · exact h
        · rw [e] at h; cases h
      · cases hc
    · cases hc
  · rename_i src dst e'
    split at hc
    · rename_i hcond
      obtain ⟨rfl, -⟩ := hcond
      cases fuel with
      | zero => exact OkM.fuel
      | succ F =>
        refine OkM.bind (sound_ptrCall hptr hG F (fun f hf => ihs f (by omega)) e' env m Γ q U Δ
          hg hc) ?_
        rintro _ m1 ⟨qv, rfl, hsp, hgo, hg1, hf1⟩
        exact OkM.act (OkA.of_eq
          (castVal_ptr _ fun s al hU => (hsp.pointee hg1 hG hgo).aligned hU)
          ⟨qv, rfl, hsp, hgo, hg1, hf1⟩)
    · cases hc
  · cases hc
termination_by e

/-- The pointer a function returns (`chkRetPtr`): null, or to an object
of static storage duration (`StaticP`), where the check has seen every
object of static storage duration assigned. -/
theorem sound_retPtr (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hG : G.length = ctx.globals.length) (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) (e : Expr) (env : Env) (m : Mem)
    (Γ : Scope) (q : Quals) (U : CType) (Δ : Scope) (hg : Good ctx funs Θ N m Γ env)
    (hc : chkRetPtr ctx.dm ctx.tenv funs G dev outs Γ q U e = .ok Δ)
    (hgo : Scope.globsOk G Δ = true) :
    OkM (evalRv ctx env fuel e m) (fun v m1 => HasTy ctx G (.ptr q U) v ∧
      Good ctx funs Θ N m1 Δ env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
  unfold chkRetPtr at hc
  split at hc
  · cases hc
    exact (evalRv_nullPtr _ fuel m).mono fun v m' h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨_, rfl, .inl rfl⟩, hg, Frame.refl _ _ _⟩
  · cases hc
  · split at hc
    · exact (sound_ptrCall hptr hG fuel ihs e env m Γ q U Δ hg hc).mono fun v m1 h => by
        obtain ⟨qv, rfl, hsp, -, hg1, hf1⟩ := h
        exact ⟨⟨qv, rfl, hsp⟩, hg1, hf1⟩
    · exact (sound_addr hpos hptr hG fuel ihs e env m true Γ q U Δ hg hc).mono fun v m1 h => by
        obtain ⟨qv, rfl, -, hg1, hf1, hsp⟩ := h
        exact ⟨⟨qv, rfl, hsp rfl hgo⟩, hg1, hf1⟩

/-- A read of the integer object a name denotes (`loadVar`), through an
lvalue that designates it as the name does (§6.3.2.1p2). -/
theorem sound_loadVar {fuel : Nat} {env : Env} {m : Mem} {Γ Γ' : Scope} {τ : Ty} {k : IntKind}
    {x : Ident} {lv : Expr} (hg : Good ctx funs Θ N m Γ env)
    (hc : loadVar Γ k x = .ok (τ, Γ'))
    (hlv : ∀ a, (env ++ ctx.globals).lookup x = some a →
      OkM (evalLv ctx env fuel lv m) (fun q m' => q = a ∧ m' = m)) :
    OkM (evalRv ctx env (fuel + 1) (.load (.int k) lv) m) (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold loadVar at hc
  split at hc
  · rename_i v hfind
    split at hc
    · rename_i hcond
      cases hc
      obtain ⟨id, p, hl, hh⟩ := hg.1.read_scalar hfind
      obtain ⟨hk, hi⟩ := hcond
      subst hk
      rw [hi] at hh
      obtain ⟨y, hy⟩ := loadVal_r hh
      refine OkM.bind (hlv _ hl) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact OkM.act (OkA.of_eq hy ⟨.mk_int _ y, hg, Frame.refl _ _ _⟩)
    · split at hc <;> cases hc
  · cases hc

/-- An assignment to the integer object a name denotes (`assignVar`),
through an lvalue that designates it as the name does (§6.5.16.1p2). -/
theorem eval_nil {dm : DataModel} (Γ : Scope) (e : Expr) : ∀ {r : IntKind × Int}, Scope.eval dm [] e = some r →
    Scope.eval dm Γ e = some r := by
  fun_induction Scope.eval dm [] e with
  | case1 k c => intro r h; simpa [Scope.eval] using h
  | case2 k x v hf hc => simp [Scope.find] at hf
  | case5 src k e ih =>
    intro r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, h1, rfl⟩ := h
    simp [Scope.eval, ih h1]
  | case6 op k e1 e2 a b h2 h1 r0 hr ih1 ih2 =>
    intro r h
    cases h
    simp [Scope.eval, ih1 h1, ih2 h2, hr]
  | case9 op k e1 e2 a b h2 h1 ih1 ih2 =>
    intro r h
    cases h
    simp [Scope.eval, ih1 h1, ih2 h2]
  | _ => intro r h; cases h

/-- The object an integer object's name denotes that the program may assign. -/
theorem Vars.read_scalar_id {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {v : Var}
    (h : Vars ctx.dm ctx.tenv Θ N m Γ env) (hf : Γ.scalar x = some v) (hro : v.ro = false) :
    ∃ id p, env.lookup x = some p ∧ Holds ctx.dm m v.kind v.init id p ∧ HoldsR ctx.dm m v.kind v.init id p := by
  obtain ⟨h1, h2⟩ := Scope.scalar_iff.1 hf
  obtain ⟨id, p, h3, h4, -⟩ := h.find h1
  exact ⟨id, p, h3, h4.toHolds h2 hro, h4.toR h2⟩

theorem OkA.and_ok {α : Type} {r : Except Fault (α × Mem)} {P Q : α → Mem → Prop} (h : OkA r P)
    (hq : ∀ a m, r = .ok (a, m) → Q a m) : OkA r (fun a m => P a m ∧ Q a m) := by
  cases r with
  | error e => exact h
  | ok p => exact ⟨h, hq p.1 p.2 rfl⟩

/-- The number an operation gives is one of its type (§6.2.5p9). -/
theorem lin_conv {dm : DataModel} {k : IntKind} {z x : Int} (hw : 0 < dm.width k) (hz : z = linVal dm k x)
    (hs : dm.isSigned k = true → dm.inRange k x) : dm.convert k z = z := by
  unfold linVal at hz
  split at hz
  · subst hz; exact dm.convert_of_inRange _ _ hw (hs (by assumption))
  · subst hz; exact convert_idem _ _ _ hw

/-- What a compound assignment makes of the value of its left operand (`stepOf`). -/
theorem stepOf_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m m1 m' : Mem} {Γ : Scope} {env : Env} {fuel : Nat} {lk ck : IntKind}
    {op : DataModel.ArithOp} {post b : Bool} {rhs : Expr} {w r : Value} {id : AllocId} {p : Pointer} {old : Int}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) (he : evalRv ctx env fuel rhs m = .ok (w, m1))
    (hh : Holds ctx.dm m1 lk b id p) (hhr : HoldsR ctx.dm m1 lk true id p) (hold : loadVal ctx (.int lk) p m1 = .ok (.int lk old, m1))
    (h : assignOpVal ctx lk op ck post p (.int lk old) w m1 = .ok (r, m')) :
    WriteOK ctx.dm m1 m' lk id (stepOf ctx.dm lk op ck rhs) := by
  have key : ∀ {k : IntKind} {d : Int}, Scope.eval ctx.dm [] rhs = some (k, d) → k = ck → op.isShift = false → lk = ck →
      ∃ z, ctx.dm.arith op ck old d = .ok z ∧ Fixed ctx.dm m' lk (ctx.dm.convert lk z) id ∧
        ∀ vo, Fixed ctx.dm m1 lk vo id → vo = old := by
    intro k d hev hk hs hlk
    subst hk; subst hlk
    obtain ⟨e, -⟩ := eval_val hpos hv rhs (eval_nil Γ rhs hev) he
    subst e
    have h1 := assignOpVal_int_fixed (fun k => width_pos (hpos k)) (ck := lk) (post := post) (k0 := lk) (old := old) (y := d) hs hh
    rw [h] at h1
    obtain ⟨z, h2, h3⟩ := h1
    have hvo : ∀ vo, Fixed ctx.dm m1 lk vo id → vo = old := by
      rintro vo ⟨a, h4, h5⟩
      have := loadVal_dec (ctx := ctx) hh.toR h4 h5
      rw [hold] at this
      cases this
      rfl
    refine ⟨z, ?_, h3, hvo⟩
    have hin : ctx.dm.inRange lk old := by
      have ⟨a, h4, _, _, _, _, _, _, h5⟩ := hhr
      obtain ⟨y, h6⟩ := h5 rfl
      have h7 := loadVal_dec (ctx := ctx) hhr h4 h6
      rw [hold] at h7
      cases h7
      exact decodeInt_inRange (width_pos (hpos _)) h6.1
    rwa [ctx.dm.convert_of_inRange _ _ (width_pos (hpos _)) hin] at h2
  unfold stepOf
  split
  · rename_i k d hev
    split
    · rename_i hc
      obtain ⟨z, h1, h2, h3⟩ := key hev hc.2 rfl hc.1
      intro vo hvo
      obtain ⟨rfl, -⟩ := hc
      rw [h3 vo hvo, ← arith_add_lin h1]
      rwa [lin_conv (width_pos (hpos _)) (arith_add_lin h1) fun hs => (arith_add_signed hs h1).2] at h2
    · trivial
  · rename_i k d hev
    split
    · rename_i hc
      obtain ⟨z, h1, h2, h3⟩ := key hev hc.2 rfl hc.1
      intro vo hvo
      obtain ⟨rfl, -⟩ := hc
      rw [h3 vo hvo, ← Int.sub_eq_add_neg, ← arith_sub_lin h1]
      rwa [lin_conv (width_pos (hpos _)) (arith_sub_lin h1) fun hs => (arith_sub_signed hs h1).2] at h2
    · trivial
  · trivial

theorem sound_assignVar (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env}
    {m : Mem} {Γ Γ' : Scope} {τ : Ty} {k : IntKind} {x : Ident} {lv rhs : Expr}
    (hg : Good ctx funs Θ N m Γ env)
    {u : Write} (hwr : u = .any ∨ u = writeOf ctx.dm k rhs)
    (hc : assignVar Γ k x u (chkRv ctx.dm ctx.tenv funs G dev outs Γ rhs) = .ok (τ, Γ'))
    (hlv : ∀ a, (env ++ ctx.globals).lookup x = some a →
      OkM (evalLv ctx env fuel lv m) (fun q m' => q = a ∧ m' = m)) :
    OkM (evalRv ctx env (fuel + 1) (.assign (.int k) lv rhs) m)
      (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold assignVar at hc
  split at hc
  · rename_i v0 hfind0
    obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i v hfind
      split at hc
      · rename_i hk
        split at hc
        · rename_i hi
          cases hc
          obtain ⟨hk, hro⟩ := hk
          subst hk
          obtain ⟨_, p, hl, -⟩ := hg.1.read_scalar hfind0
          refine OkM.bind (hlv _ hl) ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine OkM.bind ((ih.rv _ _ _ _ _ _ _ _ hg hr).and_ok fun v m' he => he) ?_
          rintro w m1 ⟨⟨hw, hg1, hf1⟩, he⟩
          obtain ⟨k', y, rfl⟩ := hw.int hi
          obtain ⟨id, p', hl', hh, -⟩ := hg1.1.read_scalar_id hfind hro
          rw [hl] at hl'
          cases hl'
          obtain ⟨z, m2, has, hh2, hu, hfx⟩ := assignVal_int_fixed (k' := k') (width_pos (hpos _)) y hh
          have hwo : WriteOK ctx.dm m1 m2 v.kind id u := by
            rcases hwr with rfl | rfl
            · trivial
            · unfold writeOf
              split
              · rename_i k1 c he'
                obtain ⟨e, -⟩ := eval_val hpos hg.1 rhs (eval_nil Γ rhs he') he
                cases e
                exact hfx
              · trivial
          obtain ⟨hg2, hfr⟩ := hg1.wrote hfind hro hl hh.prov hu hh2 hwo
          exact OkM.act (OkA.of_eq has ⟨.mk_int _ _, hg2, hf1.trans hfr⟩)
        · cases hc
      · split at hc <;> cases hc
    · cases hc
  · cases hc

/-- A compound assignment to the integer object a name denotes
(`assignOpVar`), through an lvalue that designates it as the name does
(§6.5.16.2p3). -/
theorem sound_assignOpVar (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env}
    {m : Mem} {Γ Γ' : Scope} {τ : Ty} {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {x : Ident} {lv rhs : Expr}
    (hg : Good ctx funs Θ N m Γ env)
    {u : Write} (hwr : u = .any ∨ u = stepOf ctx.dm lk op ck rhs)
    (hc : assignOpVar Γ lk op ck x u (chkRv ctx.dm ctx.tenv funs G dev outs Γ rhs) = .ok (τ, Γ'))
    (hlv : ∀ a, (env ++ ctx.globals).lookup x = some a →
      OkM (evalLv ctx env fuel lv m) (fun q m' => q = a ∧ m' = m)) :
    OkM (evalRv ctx env (fuel + 1) (.assignOp lk op ck post lv rhs) m)
      (RvPost ctx funs G Θ N env m τ Γ') := by
  unfold assignOpVar at hc
  split at hc
  · rename_i v0 hfind0
    split at hc
    · rename_i hcond0
      obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i w hfind
        split at hc
        · rename_i hcond
          cases hc
          obtain ⟨hk, hi, hro, hty⟩ := hcond
          subst hk
          obtain ⟨_, p, hl, -⟩ := hg.1.read_scalar hfind0
          refine OkM.bind (hlv _ hl) ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine OkM.bind ((ih.rv _ _ _ _ _ _ _ _ hg hr).and_ok fun v m' he => he) ?_
          rintro w1 m1 ⟨⟨hu1, hg1, hf1⟩, he⟩
          have hop : Operand op ck w1 := by
            rcases hty with rfl | ⟨hs, hi⟩
            · exact .inl hu1.elim_int
            · exact .inr ⟨hs, hu1.int hi⟩
          obtain ⟨id, p1, hl1, hh, hhr⟩ := hg1.1.read_scalar_id hfind hro
          rw [hl] at hl1
          cases hl1
          rw [hi] at hhr
          obtain ⟨old, hold⟩ := loadVal_r hhr
          refine OkM.eq_abind hold ?_
          refine OkM.act ((OkA.and_ok (assignOpVal_int hh rfl hop) (Q := fun _ m' => WriteOK ctx.dm m1 m' w.kind id u) ?_).mono fun r m' h => by
            obtain ⟨⟨⟨y, rfl⟩, hh2, hu⟩, hwo⟩ := h
            obtain ⟨hg2, hfr⟩ := hg1.wrote hfind hro hl hh.prov hu hh2 hwo
            exact ⟨.mk_int _ _, hg2, hf1.trans hfr⟩)
          rcases hwr with rfl | rfl
          · exact fun _ _ _ => trivial
          intro r m' hr'
          exact stepOf_ok hpos hg.1 he hh hhr hold hr'
        · cases hc
      · cases hc
    · cases hc
  · cases hc

/-- The entry a name denotes at a position no lower than `j` is among the
entries above the lowest `j`. -/
theorem Scope.find_take_pos : ∀ {Γ : Scope} {x : Ident} {v : Var} {i j : Nat},
    Γ.find x = some v → Γ.pos x = some i → j ≤ i → Scope.find (Γ.take (Γ.length - j)) x = some v
  | [], _, _, _, _, hf, _, _ => by simp [Scope.find] at hf
  | w :: Γ, x, v, i, j, hf, hp, hj => by
    simp only [Scope.pos] at hp
    split at hp
    · rename_i hwx
      obtain ⟨ha, rfl⟩ := Scope.find_cons_eq hwx hf
      simp only [ha, Option.isNone_none, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have e : (w :: Γ).length - j = (Γ.length - j) + 1 := by simp only [List.length_cons]; omega
      rw [e, List.take_succ_cons]
      simp only [Scope.find, hwx, ha, Option.isNone_none, ↓reduceIte]
    · rename_i hwx
      have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      have hlt := Scope.pos_lt hp
      have e : (w :: Γ).length - j = (Γ.length - j) + 1 := by simp only [List.length_cons]; omega
      rw [e, List.take_succ_cons]
      rw [Scope.find_cons_ne hwx']
      exact Scope.find_take_pos hf hp hj

/-- The address of a subobject (`AdrOf`) is a value of a pointer
(§6.2.5p28): the object lies below the end of the address range. -/
theorem AdrOf.addr_lt (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    {r : Place} {q : Pointer} {w : Var} (hg : Good ctx funs Θ N m Γ env)
    (h : AdrOf ctx.dm ctx.tenv Θ N (env ++ ctx.globals) m r q) (hw : Γ.find r.root = some w)
    (ho : w.obj = some r.ty) : q.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  obtain ⟨q0, o, hroot, hs, rfl, -⟩ := h
  obtain ⟨id, base, o0, B, rfl, hs0, hh, -, -⟩ := hg.1.find_obj hptr hw ho hroot
  have hwf := hh.wf
  obtain ⟨a, S, A, -, hp, -, -, -, -, hS, -, -, -, hlim, -⟩ := hh
  cases hp
  obtain ⟨-, s', a', -, hle, -, -⟩ := (hs0.trans hs).bounds hwf hS
  show a.base + o0 + o < _
  omega

theorem chkRv_comma {Γ : Scope} {e1 e2 : Expr}
    (h : ∀ q T x a, e1 ≠ .assign (.pointer q T) (.var x) a)
    (h2 : ∀ c, e1 = .binop .div .int (.intConst .int 1) c → Γ.assume ctx.dm ctx.tenv c = none) :
    chkRv ctx.dm ctx.tenv funs G dev outs Γ (.comma e1 e2) =
      (chkRv ctx.dm ctx.tenv funs G dev outs Γ e1 >>= fun r1 =>
        chkRv ctx.dm ctx.tenv funs G dev outs r1.2 e2) := by
  by_cases he : ∃ c, e1 = .binop .div .int (.intConst .int 1) c
  · obtain ⟨c, rfl⟩ := he
    rw [chkRv.eq_def]
    simp only [h2 c rfl]
  · rw [chkRv]
    · exact h
    · exact fun c e => he ⟨c, e⟩

theorem chkRv_assume {Γ Δ : Scope} {c e2 : Expr} (h : Γ.assume ctx.dm ctx.tenv c = some Δ) :
    chkRv ctx.dm ctx.tenv funs G dev outs Γ (.comma (.binop .div .int (.intConst .int 1) c) e2) =
      chkRv ctx.dm ctx.tenv funs G dev outs Δ e2 := by
  rw [chkRv.eq_def]
  simp only [h]

/-- After the address of an lvalue, for the elaborator's object: it is the
one of the place the check found (`AdrOf`). -/
abbrev AdrPost (ctx : Ctx Stmt) (funs : List FunDef) (Θ : Typing) (n : Nat) (env : Env) (m : Mem)
    (r : Place) (Γ' : Scope) (q : Pointer) (m' : Mem) : Prop :=
  Good ctx funs Θ n m' Γ' env ∧ Frame ctx.dm ctx.tenv Θ n m m' ∧
    AdrOf ctx.dm ctx.tenv Θ n (env ++ ctx.globals) m' r q ∧
    q.addr < 2 ^ (8 * ctx.dm.sizeofPointer) ∧ ∃ w, Γ'.find r.root = some w

/-- The address of an lvalue (§6.5.3.2p3, §6.3.2.1p3) that the elaborator's
object is assigned: of an integer object (`Scope.varAdr`) or of a subobject
(`chkLv`). -/
theorem sound_adrOf (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {env : Env} {a : Expr} {m : Mem}
    {Γ Γ1 : Scope} {r : Place} (hg : Good ctx funs Θ N m Γ env)
    (hr : (match a with
        | .decay lv => chkLv ctx.dm ctx.tenv funs G dev outs Γ lv
        | .addrOf lv =>
          match Γ.varAdr lv with
          | some r => .ok (r, Γ)
          | none => chkLv ctx.dm ctx.tenv funs G dev outs Γ lv
        | _ => .error "elaboration: an address that is not one of an lvalue") = .ok (r, Γ1)) :
    OkM (evalRv ctx env (fuel + 1) a m) (fun v m1 => ∃ q, v = .ptr q ∧
      AdrPost ctx funs Θ N env m r Γ1 q m1) := by
  have key : ∀ lv, chkLv ctx.dm ctx.tenv funs G dev outs Γ lv = .ok (r, Γ1) →
      OkM ((evalLv ctx env fuel lv >>= fun q => pure (Value.ptr q)) m) (fun v m1 => ∃ q, v = .ptr q ∧
        AdrPost ctx funs Θ N env m r Γ1 q m1) := fun lv h => by
    refine OkM.bind (sound_lv hpos hptr fuel ihs lv env m Γ Γ1 r hg h) ?_
    rintro q m1 ⟨hg1, hf1, q0, o, w, hw, ho, hroot, hs, hq, hoff⟩
    have had : AdrOf ctx.dm ctx.tenv Θ N (env ++ ctx.globals) m1 r q := ⟨q0, o, hroot, hs, hq, hoff⟩
    exact OkM.pure ⟨q, rfl, hg1, hf1, had, had.addr_lt hptr hg1 hw ho, w, hw⟩
  split at hr
  · exact key _ hr
  · rename_i lv
    split at hr
    · rename_i r' hv
      cases hr
      unfold Scope.varAdr at hv
      split at hv
      · rename_i y hy
        split at hv
        · rename_i v hsc
          split at hv
          · rename_i hfz
            cases hv
            unfold Scope.scalar at hsc
            split at hsc
            · rename_i w hw
              split at hsc
              · rename_i hagg
                cases hsc
                have hnp : isPtr v.ty = false := by simp [Var.ty, hagg, isPtr]
                obtain ⟨id, base, hl, hΘ, hh⟩ := hg.1.find_root hw hnp hfz
                have hty : v.ty = .int v.kind := by simp only [Var.ty, hagg]
                have hev : OkM (evalLv ctx env fuel lv m) (fun q m' => q = ⟨.alloc id, base⟩ ∧ m' = m) := by
                  split at hy
                  · cases hy
                    exact evalLv_var hl fuel m
                  · exact alias_lv hpos hptr hg hy fuel _ hl
                refine OkM.bind hev ?_
                rintro _ _ ⟨rfl, rfl⟩
                have hlt : base < 2 ^ (8 * ctx.dm.sizeofPointer) := by
                  obtain ⟨a, S, A, -, hp, -, -, -, -, -, -, -, -, hlim, -⟩ := hh
                  cases hp
                  omega
                exact OkM.pure ⟨_, rfl, hg, Frame.refl _ _ _, ⟨⟨.alloc id, base⟩, 0,
                  RootPtr.of_obj hl (by rw [hΘ]; exact hh.ok), Sub.root, rfl, fun c hc => by cases hc; rfl⟩,
                  hlt, v, hw⟩
              · cases hsc
            · cases hsc
          · cases hv
        · cases hv
      · cases hv
    · exact key _ hr
  · cases hr

theorem chkRv_adr {q1 : Quals} {T : CType} {x : Ident} {a e2 : Expr} {Γ : Scope} :
    chkRv ctx.dm ctx.tenv funs G dev outs Γ (.comma (.assign (.pointer q1 T) (.var x) a) e2) =
      if Γ.findAdr x = some .free then do
        let rl ← (match a with
          | .decay lv => chkLv ctx.dm ctx.tenv funs G dev outs Γ lv
          | .addrOf lv =>
            match Γ.varAdr lv with
            | some r => .ok (r, Γ)
            | none => chkLv ctx.dm ctx.tenv funs G dev outs Γ lv
          | _ => .error "elaboration: an address that is not one of an lvalue")
        if rl.2.findAdr x = some .free ∧ rl.2.noAdr = true then do
          let r ← chkRv ctx.dm ctx.tenv funs G dev outs (rl.2.setAdr x (.held rl.1)) e2
          if r.2.findAdr x = some (.held rl.1) ∧ (r.2.setAdr x .free).noAdr = true then
            .ok (r.1, r.2.setAdr x .free)
          else .error "elaboration: an address is assigned twice"
        else .error "elaboration: an address is assigned twice"
      else .error s!"{x} is a pointer that is assigned inside an expression" := by
  cases a <;> simp only [chkRv]
  rfl

/-- `(P = l, e)` where the elaborator keeps the address of the lvalue `l`
in its own object `P` (`Var.adr`), and `e` takes `*P` for `l`. While `e` is
evaluated the typing has the address (`Typing.hold`), so that nothing
changes `P`; after it `P` holds nothing the check knows. -/
theorem sound_adr (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {fuel : Nat}
    (ih : SoundAll ctx funs G dev outs fuel) (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f)
    {env : Env} {q1 : Quals} {T : CType} {x : Ident} {a e : Expr} {m : Mem} {Γ : Scope} {τ : Ty}
    {Γ' : Scope} (hg : Good ctx funs Θ N m Γ env)
    (hc : chkRv ctx.dm ctx.tenv funs G dev outs Γ
      (.comma (.assign (.pointer q1 T) (.var x) a) e) = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) (.comma (.assign (.pointer q1 T) (.var x) a) e) m)
      (RvPost ctx funs G Θ N env m τ Γ') := by
  rw [chkRv_adr] at hc
  split at hc
  case isFalse => cases hc
  obtain ⟨⟨r, Γ1⟩, hr, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  case isFalse => cases hc
  rename_i hx0 _ hx1
  obtain ⟨hx1, hna1⟩ := hx1
  obtain ⟨⟨τ2, Γ2⟩, he, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  case isFalse => cases hc
  rename_i hx2
  obtain ⟨hx2, hna2⟩ := hx2
  cases hc
  show OkM ((evalRv ctx env fuel (.assign (.pointer q1 T) (.var x) a) >>= fun _ =>
    evalRv ctx env fuel e) m) _
  cases fuel with
  | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
  | succ F =>
    obtain ⟨id, p, hl, hcell0, hty⟩ := hg.1.find_adr hx0
    dsimp only at hty
    obtain ⟨base, rfl⟩ : ∃ base, p = ⟨.alloc id, base⟩ := by
      obtain ⟨a, -, h, -⟩ := hcell0
      exact ⟨_, h⟩
    refine OkM.bind (P := fun _ m2 => ∃ q, Good ctx funs Θ N m2 Γ1 env ∧
      Frame ctx.dm ctx.tenv Θ N m m2 ∧ CellP ctx.dm m2 id ⟨.alloc id, base⟩ ∧ HoldsP ctx.dm m2 id q ∧
      AdrOf ctx.dm ctx.tenv Θ N (env ++ ctx.globals) m2 r q ∧
      ∃ w, Γ1.find r.root = some w) ?_ ?_
    · show OkM ((evalLv ctx env F (.var x) >>= fun p => evalRv ctx env F a >>= fun v =>
        act (assignVal ctx (.pointer q1 T) p v)) m) _
      refine OkM.bind (evalLv_var hl F m) ?_
      rintro p0 m0 ⟨hp0, hm0⟩
      subst p0 m0
      cases F with
      | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
      | succ F1 =>
        refine OkM.bind (sound_adrOf hpos hptr (fun f hf => ihs f (by omega)) hg hr) ?_
        · rintro _ m1 ⟨q, rfl, hg1, hf1, had, hlt, w, hw⟩
          have hcell1 := hf1.cell _ _ hcell0
          obtain ⟨m2, has, hcell2, hP, hu⟩ := assignVal_ptr hptr q1 T hcell1 hlt
          have hpres : ∀ j, Pres ctx.dm ctx.tenv (Θ j) j m1 m2 := fun j => by
            by_cases ej : j = id
            · subst ej
              intro b ro p' hh
              rw [hty] at hh
              exact absurd hh (hcell1.no_obj hptr _ _ _)
            · exact Pres.of_eq (hu.2 j ej)
          have hfr : Frame ctx.dm ctx.tenv Θ N m1 m2 := hu.frame (.inr (hpres id))
            (by rw [hty]; exact okType_adrTy) (by
              obtain ⟨a, ha, -, -, hk, -⟩ := hcell1
              exact ⟨a, ha, hk⟩)
          have hv : Vars ctx.dm ctx.tenv Θ N m2 Γ1 (env ++ ctx.globals) :=
            hg1.1.pres (fun i _ => hpres i) (fun i _ hk => hu.2 i fun ei => by
              rw [ei, hty, okType_adrTy] at hk
              cases hk) (fun j _ => hpres j) (hu.cell ctx.dm)
          exact OkM.act (OkA.of_eq has
            ⟨q, hg1.keep hfr hv (.refl _) (fun i hk _ => hu.2 i fun ei => by
              rw [ei, hty, okType_adrTy] at hk
              cases hk), hf1.trans hfr, hcell2, hP, had.frame hfr, w, hw⟩)
    · rintro _ m2 ⟨q, hg2, hf2, hcell2, hP, ⟨q0, o, hroot, hs, hq, hoff⟩, w, hw⟩
      have hl' := hl
      have hroot' : RootPtr ctx.dm ctx.tenv (Θ.hold id r q) N (env ++ ctx.globals) m2 r.root q0 :=
        hroot.hold hptr hty hcell2 fun px hpx hprov => by
          obtain ⟨idw, pw, h1, h2, -⟩ := hg2.1.find hw
          rw [hpx] at h1
          cases h1
          have e : idw = id := by
            have := h2.prov
            rw [hprov] at this
            cases this; rfl
          subst e
          exact h2.ne_adr hptr hcell2 hty
      have hgh : Good ctx funs (Θ.hold id r q) N m2 (Γ1.setAdr x (.held r)) env :=
        ⟨Vars.set_adr (r' := .held r) (fun j hj => Typing.hold_ne hj) (Agree.hold hptr hty hcell2)
          (fun _ => rfl) rfl rfl ⟨hcell2, Typing.hold_eq _ _ _ _, q, rfl, hP⟩ hg2.1 hx1
          (by rw [Scope.setAdr_none hx1]; exact Scope.noAdr_mem hna1) hl,
          hg2.2, hg2.3, hg2.own, hg2.bound, hg2.glob, hg2.fnp, fun r' q' h => by
            have h : some (r, q) = some (r', q') := h
            cases h
            exact ⟨q0, o, hroot', hs, hq, hoff⟩,
          hg2.mvs.retype (.setAdr _ _ _) rfl rfl (Agree.hold hptr hty hcell2) fun i => by
            by_cases e : i = id
            · subst e; exact .inr ⟨.inl hty, .inr (Typing.hold_eq _ _ _ _)⟩
            · exact .inl (Typing.hold_ne e)⟩
      refine (ih.rv _ _ _ _ _ _ _ _ hgh he).mono fun v m3 ⟨hv, hg3, hf3⟩ => ⟨hv, ?_, ?_⟩
      · have hcell3 := hf3.cell _ _ hcell2
        exact (⟨Vars.set_adr (r' := .free) (fun j hj => (Typing.hold_ne hj).symm) Agree.unhold (fun _ => rfl) rfl rfl
          ⟨hcell3, hty⟩ hg3.1 hx2 (Scope.noAdr_mem hna2) hl,
          hg3.2, hg3.3, hg3.own, hg3.bound, hg3.glob, hg3.fnp, fun r' q' h =>
            (hg2.adr r' q' h).frame (hf3.unhold hptr hty hcell2),
          hg3.mvs.retype (.setAdr _ _ _) rfl rfl Agree.unhold fun i => by
            by_cases e : i = id
            · subst e; exact .inr ⟨.inr (Typing.hold_eq _ _ _ _), .inl hty⟩
            · exact .inl (Typing.hold_ne e).symm⟩ : Good ctx funs Θ N m3 _ env)
      · exact hf2.trans (hf3.unhold hptr hty hcell2)

/-- What `ownAt` accepts: `p = &y`, maybe converted to add a `const`,
for an object `y` deeper in the scope than `p`, or `p = r` for a pointer
`r` that holds the address of one. -/
theorem ownAt_cases {Γ : Scope} {x : Ident} {q : Quals} {U : CType} {rhs : Expr} {y : Ident}
    {k : Nat} (h : ownAt G Γ x q U rhs = some (y, k)) :
    ∃ v i, Γ.find x = some v ∧ Γ.pos x = some i ∧ k < i ∧ G.length ≤ k ∧
      v.agg = some (.pointer q U) ∧
      v.ro = q.const ∧ v.cnt = none ∧ v.out = false ∧ v.fn = false ∧
      ((∃ w, Γ.find y = some w ∧ Γ.pos y = some k ∧ w.ty = U ∧ isPtr U = false ∧
          w.hidden = false ∧
          (rhs = .addrOf (.var y) ∨ rhs = .cast (.pointer {} U) (.pointer q U) (.addrOf (.var y)))) ∨
       (∃ r w q' U', rhs = .load (.pointer q' U') (.var r) ∧ Γ.find r = some w ∧
          w.tgt = some (y, k) ∧ w.init = false ∧ w.out = false ∧ w.agg = some (.pointer q U))) := by
  unfold ownAt at h
  split at h
  · rename_i v i hv hi
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      have haddr : ∀ z, (match Γ.find z, Γ.pos z with
          | some w, some k =>
            if w.ty = U ∧ isPtr U = false ∧ w.hidden = false ∧ (q.const = true ∨ w.ro = false) ∧
                k < i ∧ G.length ≤ k then some (z, k) else none
          | _, _ => none) = some (y, k) →
          k < i ∧ G.length ≤ k ∧ ∃ w, Γ.find y = some w ∧ Γ.pos y = some k ∧ w.ty = U ∧
            isPtr U = false ∧ w.hidden = false ∧ z = y := by
        intro z hz
        split at hz
        · rename_i w k' hw hk'
          split at hz
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2, w, hw, hk', hc.1, hc.2.1, hc.2.2.1, rfl⟩
          · cases hz
        · cases hz
      split at h
      · rename_i z
        obtain ⟨hki, hG, w, hw, hk, hty, hnp, hfz, rfl⟩ := haddr z h
        exact ⟨v, i, hv, hi, hki, hG, h1, h2, h3, h4, h5, .inl ⟨w, hw, hk, hty, hnp, hfz, .inl rfl⟩⟩
      · rename_i src dst z
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain ⟨hki, hG, w, hw, hk, hty, hnp, hfz, rfl⟩ := haddr z h
          exact ⟨v, i, hv, hi, hki, hG, h1, h2, h3, h4, h5,
            .inl ⟨w, hw, hk, hty, hnp, hfz, .inr rfl⟩⟩
        · cases h
      · rename_i q' U' r
        split at h
        · rename_i w hw
          split at h
          · rename_i y' k' htg
            split at h
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨v, i, hv, hi, hc.2.2.2.1, hc.2.2.2.2, h1, h2, h3, h4, h5,
                .inr ⟨r, w, q', U', rfl, hw, htg, hc.1, hc.2.1, hc.2.2.1⟩⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem fits_ok (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope} (hg : Good ctx funs Θ N m Γ env)
    {V : MV} {qv : Pointer} {s al : Nat} {j : Nat} {q : Quals} (hU : sizeAlign ctx.dm ctx.tenv V.U = some (s, al))
    {f : Fact} (h : FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) j V.U V.q.const s qv f) (hf : f ∈ V.facts)
    (hro : q.const = true ∨ V.q.const = false) {n : Int} (hn : f.fits Γ q.const n = true) :
    ∀ i : Nat, (i : Int) < n → PtrOK ctx Θ N env m (V.facts.filterMap fun f => match f with
        | .arr r _ _ _ => some (r.root, q.const)
        | _ => none) q V.U ⟨qv.prov, qv.addr + i * s⟩ := by
  intro i hi
  have fwd : ∀ {K : Int}, Fwd ctx.dm ctx.tenv Θ N m V.U V.q.const s qv K → n ≤ K →
      Pointee ctx.dm ctx.tenv Θ N m V.U q.const ⟨qv.prov, qv.addr + i * s⟩ := fun h1 h2 => ((h1 i (by omega)).mono_ro fun e => hro.resolve_left (by rw [e]; decide))
  cases f with
  | arr r k b e =>
    simp only [Fact.fits, decide_eq_true_eq] at hn
    obtain ⟨id, base, o, n0, i0, -, he, hty, hok, hne, ho, hsub, hS, rfl, hb, hle⟩ := h
    obtain ⟨p, h1, h2⟩ := hg.vars.pos_lookup hn.1
    rw [he] at h2; cases h2
    refine .inr ⟨r.root, id, base, o + (i0 + i) * s, List.mem_filterMap.2 ⟨_, hf, rfl⟩, h1, ?_, ?_⟩
    · rw [hty]; exact Sub.elem hS hU (by omega)
    · simp only [Pointer.mk.injEq, true_and, Nat.add_mul]; omega
  | base x k cn b e =>
    simp only [Fact.fits, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hn
    obtain ⟨p, id, q0, i0, he, hp, ⟨qx, hty⟩, hP, rfl, hb, hle, hF, -⟩ := h
    have hstep : ∀ {c : Bool}, Fwd ctx.dm ctx.tenv Θ N m V.U c s q0 (Θ.cnt cn) →
        Pointee ctx.dm ctx.tenv Θ N m V.U c ⟨q0.prov, q0.addr + i0 * s + i * s⟩ := fun h =>
      (h.step i0) i (by omega)
    rcases hn.2 with hc | hc
    · exact .inl (by rw [hc]; exact hstep hF)
    · split at hc
      · rename_i w hw
        simp only [decide_eq_true_eq] at hc
        obtain ⟨g1, g2, g3, g4, g5⟩ := hc
        obtain ⟨id', p', h1, h2, h3, h4⟩ := hg.vars.at_name hw g1
        rw [he] at h2; cases h2
        have := h4.prov; rw [hp] at this; cases this
        rcases w.ptr_cases with ⟨qw, Uw, hl⟩ | hnp
        · obtain ⟨⟨h9, h10, -⟩, h11⟩ := (Slot.ptr_iffx hl g3).1 h4
          have hU2 : Uw = V.U := by
            rw [hty] at h9
            simp only [Var.ty, hl, CType.pointer.injEq] at h9
            exact h9.2.symm
          subst hU2
          obtain ⟨⟨qv', s', al', a1, a2, -, -, a5⟩, -⟩ := h11.2.1 cn qw V.U g3 g2 hl g4
          cases HoldsP.unique hptr hP a1
          rw [hU] at a2; cases a2
          rw [g5] at a5
          exact .inl ((hstep a5).mono_ro fun _ => rfl)
        · have h9 := ((Slot.obj_iffx hnp).1 h4).1.1
          rw [hty, Var.gty] at h9
          exfalso
          split at h9
          · split at h9 <;> cases h9
          · rw [g3] at h9
            simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h9
            have := Var.not_ptr hnp
            rw [← h9] at this
            cases this
      · cases hc
  | upto x k e z => exact .inl <| fwd (FactOK.fwd rfl h) (by simpa [Fact.fits] using hn)
  | own e => exact .inl <| fwd (FactOK.fwd rfl h) (by simpa [Fact.fits] using hn)
  | lin x k i t d e => exact .inl <| fwd (FactOK.fwd rfl h) (by simpa [Fact.fits] using hn)

/-- A pointer that moves as an argument (`mvArg`, §6.5.2.2p4). -/
theorem sound_mvArg (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hg : Good ctx funs Θ N m Γ env) {q : Quals} {U : CType} {nd : Option Bound} {e : Expr} {roots : Roots}
    (h : mvArg ctx.dm ctx.tenv Γ q U nd e = some roots) (fuel : Nat) :
    isFn U = false ∧ OkM (evalRv ctx env fuel e m) (fun v m' => m' = m ∧ ∃ qv, v = .ptr qv ∧
      PtrArg ctx Θ N env m roots q U nd qv) := by
  unfold mvArg at h
  split at h
  case h_2 => cases h
  rename_i V hV
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨rfl, hok, hro, hen⟩ := hc
  obtain ⟨f, hf, hen⟩ := List.any_eq_true.1 hen
  cases h
  refine ⟨?_, (mvStill_ok hpos hptr Γ e hV hg.vars hg.mvs fuel).mono ?_⟩
  · cases hfn : isFn V.U with
    | false => rfl
    | true => rw [okType_fn hfn] at hok; cases hok
  rintro v m' ⟨rfl, qv, rfl, hq, -⟩
  obtain ⟨s, hpt⟩ := hq.pt
  obtain ⟨al, hU, -, -, hal⟩ := hpt.size
  have hfo := hpt.facts f hf
  have hfit : ∀ {n : Int}, f.fits Γ q.const n = true → ∀ i : Nat, (i : Int) < n → _ :=
    fun hn => fits_ok hptr hg hU hfo hf hro hn
  have hpk : ∀ {K : Int}, Fwd ctx.dm ctx.tenv Θ N m' V.U V.q.const s qv K → ∀ i : Nat, (i : Int) < K →
      PtrOK ctx Θ N env m' (V.facts.filterMap fun f => match f with
        | .arr r _ _ _ => some (r.root, q.const)
        | _ => none) q V.U ⟨qv.prov, qv.addr + i * s⟩ := fun h i hi =>
    .inl ((h i hi).mono_ro fun e => hro.resolve_left (by rw [e]; decide))
  have hcnt : ∀ {x : Ident} {k : IntKind} {p : Nat} {vn : Int}, Γ.boundOk (.cnt x k) = true → Γ.pos x = some p →
      IntAt ctx.dm ctx.tenv Θ m' (env ++ ctx.globals) p x k vn → vn = Θ.cnt x := fun hb hp hi => by
    obtain ⟨wc, hfc, hfz, hvn, rfl, -⟩ := boundOk_cnt hb
    obtain ⟨p1, i1, a1, a2, -, a4, -⟩ := hi
    obtain ⟨p2, i2, b1, b2, -, b4, -⟩ := frozen_intAt hg.vars hp hfc hfz hvn
    rw [a1] at b1; cases b1
    rw [a2] at b2; cases b2
    exact a4.unique b4
  refine ⟨rfl, qv, rfl, fun hn => ?_, fun b hb => ⟨hpt.lt, Valid.lives (ctx := ctx) hpt.valid, s, al, hU, hal, fun K hK i hi => ?_⟩⟩
  · subst hn
    have h := hfit hen 0 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero] at h
    exact .inr h
  · subst hb
    cases b with
    | any => cases hen
    | lit n =>
      have hK' : K ≤ n := hK
      simp only [mvEnough, Bool.or_eq_true, decide_eq_true_eq] at hen
      rcases hen with hen | hen
      · omega
      · exact hfit hen i (by omega)
    | cnt x k =>
      have hK' : K ≤ Θ.cnt x := hK
      simp only [mvEnough, Bool.and_eq_true] at hen
      obtain ⟨hb, hen⟩ := hen
      split at hen
      · rename_i n p t d e'
        simp only [decide_eq_true_eq] at hen
        obtain ⟨rfl, hp, rfl, hd, hds⟩ := hen
        obtain ⟨h0, vn, vi, h1, h2, -, h4⟩ := hfo
        dsimp only at h2
        subst h2
        obtain rfl := hcnt hb hp h1
        refine hpk h4 i (Int.lt_of_lt_of_le hi ?_)
        have hin := h1.inRange hpos
        rcases hds with rfl | hds
        · rw [Int.sub_zero, Int.add_zero, linVal_in (width_pos (hpos _)) hin]; exact hK'
        · simp only [linVal, hds, ↓reduceIte]; omega
      · cases hen
    | sub x k d' =>
      have hK' : K ≤ Θ.cnt x - d' := hK
      simp only [mvEnough, Bool.and_eq_true] at hen
      obtain ⟨hb, hen⟩ := hen
      split at hen
      · rename_i n p t d e'
        simp only [decide_eq_true_eq] at hen
        obtain ⟨rfl, hp, rfl, hd, hds⟩ := hen
        obtain ⟨h0, vn, vi, h1, h2, -, h4⟩ := hfo
        dsimp only at h2
        subst h2
        obtain rfl := hcnt (k := t) hb hp h1
        refine hpk h4 i (Int.lt_of_lt_of_le hi ?_)
        simp only [linVal, hds, ↓reduceIte]; omega
      · cases hen
    | diff x y k mo =>
      simp only [mvEnough, Bool.and_eq_true] at hen
      obtain ⟨hb, hen⟩ := hen
      split at hen
      · rename_i n p y' p' t d e'
        simp only [decide_eq_true_eq] at hen
        obtain ⟨rfl, rfl, hp, hp', rfl, hd, hds, hmo⟩ := hen
        obtain ⟨w, v, g1, g2, g3, g4, g5, g6, g7, g8⟩ := boundOk_diff hb
        obtain ⟨h0, vn, vi, h1, h2, -, h4⟩ := hfo
        dsimp only at h2
        have hval : ∀ {x : Ident} {w : Var} {p : Nat} {vn : Int}, Γ.find x = some w → w.frozen = true → w.val = none →
            Γ.pos x = some p → w.kind = t → IntAt ctx.dm ctx.tenv Θ m' (env ++ ctx.globals) p x t vn → vn = Θ.cnt x := by
          intro x w p vn hfc hfz hvn hp hk hi
          obtain ⟨p1, i1, a1, a2, -, a4, -⟩ := hi
          obtain ⟨p2, i2, b1, b2, -, b4, -⟩ := frozen_intAt hg.vars hp hfc hfz hvn
          rw [a1] at b1; cases b1
          rw [a2] at b2; cases b2
          rw [hk] at b4
          exact a4.unique b4
        obtain rfl := hval g1 g2 g3 hp g4 h1
        obtain rfl := hval g5 g6 g7 hp' g8 h2
        refine hpk h4 i (Int.lt_of_lt_of_le hi ?_)
        cases hs : ctx.dm.isSigned t with
        | true =>
          simp only [hs, ↓reduceIte] at hmo
          subst hmo
          have hK' : K ≤ Θ.cnt n - Θ.cnt y' := hK
          simp only [linVal, hs, ↓reduceIte]; omega
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmo
          subst hmo
          have hK' : K ≤ (Θ.cnt n - Θ.cnt y') % ((2 ^ ctx.dm.width t : Nat) : Int) := hK
          obtain rfl : d = 0 := hds.resolve_right (by rw [hs]; exact Bool.false_ne_true)
          simp only [linVal, hs, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          rw [convert_mod h0 hs]
          simpa using hK'
      · cases hen

/-- What an argument of a call gives (`ArgOK`) in the typing in which the integer objects of
the scope are counts (`Typing.still`). -/
theorem ArgOK.still {env : Env} {m : Mem} {Γ : Scope} {roots : Roots} (hg : Good ctx funs Θ N m Γ env)
    (hr : Γ.rootsOk roots = true) {t : CType × Option Bound} {v : Value}
    (h : ArgOK ctx funs (Θ.still ctx.dm m Γ (env ++ ctx.globals)) N env m roots t v) :
    ArgOK ctx funs { Θ with cnt0 := (Θ.still ctx.dm m Γ (env ++ ctx.globals)).cnt0 } N env m roots t v := by
  have hag : Agree ctx.dm ctx.tenv (Θ.still ctx.dm m Γ (env ++ ctx.globals)) Θ N m := still_agree'
  have hok : ∀ {q : Quals} {U : CType} {qv : Pointer}, PtrOK ctx (Θ.still ctx.dm m Γ (env ++ ctx.globals)) N env m roots q U qv →
      PtrOK ctx Θ N env m roots q U qv := by
    rintro q U qv (h | ⟨x, id, base, o, h1, h2, h3, h4⟩)
    · exact .inl (h.agree hag)
    · refine .inr ⟨x, id, base, o, h1, h2, ?_, h4⟩
      rwa [Typing.still_eq fun hs => ?_] at h3
      have hx := List.all_eq_true.1 hr _ h1
      dsimp only at hx
      split at hx
      · rename_i w hw
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hx
        obtain ⟨⟨⟨hnp, -⟩, -⟩, hfz⟩ := hx
        obtain ⟨id', base', hl', hty, hh⟩ := hg.1.find_root hw hnp hfz
        rw [h2] at hl'
        cases hl'
        have := hh.ok
        rw [← hty, hs.ty hg.vars, okType_trkTy] at this
        cases this
      · cases hx
  have hvd : ∀ {q : Pointer}, Lives ctx (Θ.still ctx.dm m Γ (env ++ ctx.globals)) N m (env ++ ctx.globals) q →
      Lives ctx Θ N m (env ++ ctx.globals) q := by
    rintro q (h | h | ⟨k, x, id, base, S, A, g2, g3, g4, g5, g6, g7⟩)
    · exact .inl h
    · exact .inr (.inl (h.agree hag))
    have e : (Θ.still ctx.dm m Γ (env ++ ctx.globals)) id = Θ id := Typing.still_eq fun hs => by
      rw [Typing.still_void hs, okType_void] at g4; cases g4
    exact .inr (.inr ⟨k, x, id, base, S, A, g2, g3, by rw [← e]; exact g4, by rw [← e]; exact g5, by rw [← e]; exact g6, g7⟩)
  unfold ArgOK at h ⊢
  split at h
  · obtain ⟨qv, h1, h2⟩ := h
    refine ⟨qv, h1, ?_⟩
    split
    · rename_i hU
      simpa [hU] using h2
    · rename_i hU
      simp only [hU, Bool.false_eq_true, ↓reduceIte] at h2
      refine ⟨fun hn => (h2.1 hn).imp_right hok, fun b hb => ?_⟩
      obtain ⟨a1, a2, s, al, a3, a4, a5⟩ := h2.2 b hb
      exact ⟨a1, hvd a2, s, al, a3, a4, fun K hK i hi => hok (a5 K hK i hi)⟩
  · exact h
  · exact h
  · exact h

/-- The arguments of a call of a function by its name: where none has a side effect, each is
checked with the integer objects of the scope as counts (`Scope.still`), of the values they
have. -/
theorem sound_callArgs {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env} {m : Mem} {Γ Γ1 : Scope}
    {args : List Expr} {ts : List (CType × Option Bound × Bool)} {roots : Roots} {fills : Fills}
    (hg : Good ctx funs Θ N m Γ env) (hr : Γ1.rootsOk roots = true)
    (hc : (if args.all still = true ∧ Γ.still ≠ Γ then do
        let r ← chkArgs ctx.dm ctx.tenv funs G dev outs Γ.still ts args
        if r.2.2 = [] then .ok (Γ, r.2) else .error "an argument that changes an object"
      else chkArgs ctx.dm ctx.tenv funs G dev outs Γ ts args) = .ok (Γ1, roots, fills)) :
    OkM (evalArgs ctx env fuel args m) (fun vs m' => ∃ cn : Ident → Int, vs.length = ts.length ∧
      (∀ e ∈ ts.zip vs, ArgOK ctx funs { Θ with cnt0 := cn } N env m' roots (e.1.1, e.1.2.1) e.2 ∨
        (e.1.2.2 = true ∧ ∃ f ∈ fills, FillAt ctx Θ env f e.1.1 e.2)) ∧
      (∀ f ∈ fills, ∃ e ∈ ts.zip vs, e.1.2.2 = true ∧ FillAt ctx Θ env f e.1.1 e.2) ∧
      Good ctx funs Θ N m' Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m') := by
  split at hc
  · rename_i hst
    obtain ⟨⟨Γ2, r2⟩, h1, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc <;> cases hc
    rename_i hfl
    dsimp only at hfl
    subst hfl
    refine (OkM.and_ok (ih.args _ _ _ _ _ _ _ _ _ _ hg.still h1) fun vs m' he => (still_args args fuel hst.1).run _ _ _ he).mono ?_
    rintro vs m' ⟨⟨hlen, hargs, -, -, -⟩, rfl⟩
    refine ⟨(Θ.still ctx.dm m' Γ (env ++ ctx.globals)).cnt0, hlen, fun e he => ?_, nofun, hg, .refl _ _ _⟩
    rcases hargs e he with h | ⟨-, f, hf, -⟩
    · exact .inl (h.still hg hr)
    · cases hf
  · exact (ih.args _ _ _ _ _ _ _ _ _ _ hg hc).mono fun vs m' ⟨h1, h2, h3, h4, h5⟩ => ⟨Θ.cnt0, h1, h2, h3, h4, h5⟩

theorem sound_rv (hQ : QuietOK ctx funs G outs) (hdev : DevOK ctx dev) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hG : G.length = ctx.globals.length)
    (hfo : ∀ fd ∈ funs, ∀ x t, (x, t) ∈ fd.params → (outs fd.name).contains x = true →
      (∃ q U, t = .pointer q U ∧ q.const = false ∧ isFn U = false) ∧ fd.counts.lookup x = none)
    {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) (env : Env) (e : Expr) (m : Mem) (Γ : Scope) (τ : Ty) (Γ' : Scope)
    (hg : Good ctx funs Θ N m Γ env) (hc : chkRv ctx.dm ctx.tenv funs G dev outs Γ e = .ok (τ, Γ')) :
    OkM (evalRv ctx env (fuel + 1) e m) (RvPost ctx funs G Θ N env m τ Γ') := by
  cases e with
  | intConst k v =>
    simp only [chkRv] at hc
    split at hc
    · rename_i hr
      cases hc
      exact OkM.act (OkA.of_eq (constVal_ok (of_decide_eq_true hr) m)
        ⟨.mk_int k v, hg, Frame.refl _ _ _⟩)
    · cases hc
  | load t e =>
    unfold chkRv at hc
    split at hc
    · rename_i k x
      exact sound_loadVar hg hc fun a hl => evalLv_var hl fuel m
    · rename_i k lv _
      split at hc
      · rename_i y hy
        exact sound_loadVar hg hc (alias_lv hpos hptr hg hy fuel)
      obtain ⟨⟨pl, Γ1⟩, hr, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i w hw
        split at hc
        · rename_i hcond
          obtain ⟨hsub, hwa⟩ := hcond
          split at hc
          · rename_i hrd
            cases hc
            refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hr) ?_
            rintro q m1 ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, hoff⟩
            rw [hw] at hw'
            cases hw'
            rw [hsub] at hs
            obtain ⟨id, base, o0, B, rfl, hs0, hh, hB, -⟩ := hg1.1.find_obj hptr hw hwa hroot
            have hb : w.has o = true := by
              cases ho : pl.off with
              | none => rw [ho] at hrd; exact Var.has_init hrd o
              | some c => rw [ho] at hrd; rw [hoff c ho]; exact hrd
            obtain ⟨y, hy⟩ := loadVal_leaf hh (hs0.trans hs).leaf_int (hB o hb)
            rw [← Nat.add_assoc] at hy
            exact OkM.act (OkA.of_eq hy ⟨.mk_int _ y, hg1, hf1⟩)
          · cases hc
        · cases hc
      · cases hc
    · -- the value of a structure (§6.3.2.1p2)
      rename_i tag lv
      obtain ⟨⟨pl, Γ1⟩, hr, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i w hw
        split at hc
        · rename_i hcond
          obtain ⟨hsub, hwa⟩ := hcond
          split at hc
          · rename_i hrd
            cases hc
            refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hr) ?_
            rintro q m1 ⟨hg1, hf1, q0, o, w', hw', -, hroot, hs, rfl, hoff⟩
            rw [hw] at hw'
            cases hw'
            rw [hsub] at hs hrd
            obtain ⟨id, base, o0, B, rfl, hs0, hh, hB, -⟩ := hg1.1.find_obj hptr hw hwa hroot
            obtain ⟨bs, hy, hbv⟩ := loadVal_agg hh (hs0.trans hs)
              (fun j k hl => by rw [Nat.add_assoc]; exact hB _ (Var.holds_has hoff hrd hl))
            rw [← Nat.add_assoc] at hy
            exact OkM.act (OkA.of_eq hy ⟨⟨bs, rfl, hbv⟩, hg1, hf1⟩)
          · cases hc
        · cases hc
      · cases hc
    · cases hc
  | unop op k e =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i ht
      cases hc
      subst ht
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
      rintro v m1 ⟨hv, hg1, hf1⟩
      obtain ⟨x, rfl⟩ := hv.elim_int
      exact OkM.act ((unopVal_int op k x m1).mono fun r m' h => by
        obtain ⟨⟨y, rfl⟩, rfl⟩ := h
        exact ⟨.mk_int k y, hg1, hf1⟩)
    · cases hc
  | lnot e =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i hi
      cases hc
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
      rintro v m1 ⟨hv, hg1, hf1⟩
      obtain ⟨k, x, rfl⟩ := hv.int hi
      exact OkM.act (OkA.of_eq (lnotVal_int k x m1) ⟨.mk_int _ _, hg1, hf1⟩)
    · cases hc
  | binop op k e1 e2 =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
    obtain ⟨⟨τ2, Γ2⟩, hr2, hc⟩ := exc_bind hc
    dsimp only at hr2 hc
    split at hc
    · rename_i hcond
      cases hc
      obtain ⟨rfl, h2⟩ := hcond
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr1) ?_
      rintro v1 m1 ⟨hv1, hg1, hf1⟩
      obtain ⟨x, rfl⟩ := hv1.elim_int
      refine OkM.eq_abind (asIntOf_ok k x m1) ?_
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr2) ?_
      rintro v2 m2 ⟨hv2, hg2, hf2⟩
      have hop : Operand op k v2 := by
        rcases h2 with rfl | ⟨hs, hi⟩
        · exact .inl hv2.elim_int
        · exact .inr ⟨hs, hv2.int hi⟩
      exact OkM.act ((binopVal_int hop m2).mono fun r m' h => by
        obtain ⟨⟨y, rfl⟩, rfl⟩ := h
        exact ⟨.mk_int k y, hg2, hf1.trans hf2⟩)
    · cases hc
  | cmp op k e1 e2 =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
    obtain ⟨⟨τ2, Γ2⟩, hr2, hc⟩ := exc_bind hc
    dsimp only at hr2 hc
    split at hc
    · rename_i hcond
      cases hc
      obtain ⟨rfl, rfl⟩ := hcond
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr1) ?_
      rintro v1 m1 ⟨hv1, hg1, hf1⟩
      obtain ⟨x, rfl⟩ := hv1.elim_int
      refine OkM.eq_abind (asIntOf_ok k x m1) ?_
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr2) ?_
      rintro v2 m2 ⟨hv2, hg2, hf2⟩
      obtain ⟨y, rfl⟩ := hv2.elim_int
      exact OkM.act (OkA.of_eq (cmpVal_int op k x y m2) ⟨.mk_int _ _, hg2, hf1.trans hf2⟩)
    · cases hc
  | cast t dst e =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hc
    refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
    rintro v m1 ⟨hv, hg1, hf1⟩
    split at hc
    · cases hc
      exact OkM.act (OkA.of_eq (castVal_void v m1) ⟨trivial, hg1, hf1⟩)
    · split at hc
      · rename_i hi
        cases hc
        obtain ⟨k', x, rfl⟩ := hv.int hi
        exact OkM.act (OkA.of_eq (castVal_int _ k' x m1) ⟨.mk_int _ _, hg1, hf1⟩)
      · cases hc
    · cases hc
  | logAnd e1 e2 =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
    obtain ⟨⟨τ2, Γ2⟩, hr2, hc⟩ := exc_bind hc
    dsimp only at hr2 hc
    split at hc
    · rename_i hcond
      split at hc
      · rename_i M hM
        cases hc
        obtain ⟨hl1, hl2⟩ := meet_le hM
        refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr1) ?_
        rintro v1 m1 ⟨hv1, hg1, hf1⟩
        obtain ⟨k1, x, rfl⟩ := hv1.int hcond.1
        refine OkM.eq_abind (truth_int k1 x m1) ?_
        cases hb : (x != 0)
        · exact OkM.pure ⟨.mk_int _ _, hg1.weaken hl1, hf1⟩
        · refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr2) ?_
          rintro v2 m2 ⟨hv2, hg2, hf2⟩
          obtain ⟨k2, y, rfl⟩ := hv2.int hcond.2
          exact OkM.act (OkA.of_eq (truthVal_int k2 y m2)
            ⟨.mk_int _ _, hg2.weaken hl2, hf1.trans hf2⟩)
      · cases hc
    · cases hc
  | logOr e1 e2 =>
    simp only [chkRv] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
    obtain ⟨⟨τ2, Γ2⟩, hr2, hc⟩ := exc_bind hc
    dsimp only at hr2 hc
    split at hc
    · rename_i hcond
      split at hc
      · rename_i M hM
        cases hc
        obtain ⟨hl1, hl2⟩ := meet_le hM
        refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr1) ?_
        rintro v1 m1 ⟨hv1, hg1, hf1⟩
        obtain ⟨k1, x, rfl⟩ := hv1.int hcond.1
        refine OkM.eq_abind (truth_int k1 x m1) ?_
        cases hb : (x != 0)
        · refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr2) ?_
          rintro v2 m2 ⟨hv2, hg2, hf2⟩
          obtain ⟨k2, y, rfl⟩ := hv2.int hcond.2
          exact OkM.act (OkA.of_eq (truthVal_int k2 y m2)
            ⟨.mk_int _ _, hg2.weaken hl2, hf1.trans hf2⟩)
        · exact OkM.pure ⟨.mk_int _ _, hg1.weaken hl1, hf1⟩
      · cases hc
    · cases hc
  | cond c e1 e2 =>
    simp only [chkRv] at hc
    obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
    obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
    obtain ⟨⟨τ2, Γ2⟩, hr2, hc⟩ := exc_bind hc
    dsimp only at hr1 hr2 hc
    split at hc
    · rename_i hcond
      split at hc
      · rename_i M hM
        cases hc
        obtain ⟨hl1, hl2⟩ := meet_le hM
        obtain ⟨hci, rfl⟩ := hcond
        refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hrc) ?_
        rintro v m1 ⟨hv, hg1, hf1⟩
        obtain ⟨k1, x, rfl⟩ := hv.int hci
        refine OkM.eq_abind (truth_int k1 x m1) ?_
        cases hb : (x != 0)
        · exact (ih.rv _ _ _ _ _ _ _ _ hg1 hr2).mono fun v m' h =>
            ⟨h.1, h.2.1.weaken hl2, hf1.trans h.2.2⟩
        · exact (ih.rv _ _ _ _ _ _ _ _ hg1 hr1).mono fun v m' h =>
            ⟨h.1, h.2.1.weaken hl1, hf1.trans h.2.2⟩
      · cases hc
    · cases hc
  | assign t lhs rhs =>
    unfold chkRv at hc
    split at hc
    · rename_i k x
      exact sound_assignVar hpos ih hg (.inr rfl) hc fun a hl => evalLv_var hl fuel m
    · rename_i k lv _
      split at hc
      · rename_i y hy
        exact sound_assignVar hpos ih hg (.inl rfl) hc (alias_lv hpos hptr hg hy fuel)
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
      dsimp only at hr hc
      split at hc
      · rename_i w hw
        split at hc
        · rename_i hcond
          obtain ⟨hsub, hwa, hi⟩ := hcond
          split at hc
          · rename_i hro
            cases hc
            refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hrl) ?_
            rintro q m1 ⟨hg1, hf1, q0, o, w1, -, -, hroot, hs, rfl, hoff⟩
            refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr) ?_
            rintro u m2 ⟨hu1, hg2, hf2⟩
            obtain ⟨k', y, rfl⟩ := hu1.int hi
            rw [hsub] at hs
            obtain ⟨id, base, o0, B, rfl, hs0, hh, -, hm⟩ :=
              hg2.1.find_obj hptr hw hwa (hroot.frame hf2)
            rw [hro] at hh
            obtain ⟨z, m3, has, hh3, hu, hpr⟩ :=
              assignVal_leaf hpos (k' := k') y hh (hs0.trans hs).leaf_int
            rw [← Nat.add_assoc] at has
            obtain ⟨hv3, hfr⟩ := hm m3 pl.off o _ hs.leaf_int hoff hu hpr (by rw [hro]; exact hh3)
            exact OkM.act (OkA.of_eq has ⟨.mk_int _ _, hg2.keep hfr hv3 (.mark hg2.mvs.ptr _ _) (hu.keep hh rfl),
              (hf1.trans hf2).trans hfr⟩)
          · cases hc
        · cases hc
      · cases hc
    · -- a structure is assigned as a whole (§6.5.16.1p2)
      rename_i tag lv
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
      dsimp only at hr hc
      split at hc
      · rename_i w hw
        split at hc
        · rename_i hcond
          obtain ⟨hsub, hwa, hτ1⟩ := hcond
          split at hc
          · rename_i hro
            cases hc
            refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hrl) ?_
            rintro q m1 ⟨hg1, hf1, q0, o, w1, -, -, hroot, hs, rfl, hoff⟩
            refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr) ?_
            rintro u m2 ⟨hu1, hg2, hf2⟩
            rw [hτ1] at hu1
            obtain ⟨bs, rfl, hbv⟩ := hu1
            rw [hsub] at hs
            obtain ⟨id, base, o0, B, rfl, hs0, hh, -, hm⟩ :=
              hg2.1.find_objs hptr hw hwa (hroot.frame hf2)
            rw [hro] at hh
            obtain ⟨m3, has, hh3, hu, hpr⟩ := assignVal_agg hpos hh (hs0.trans hs) hbv
            rw [← Nat.add_assoc] at has
            obtain ⟨hv3, hfr⟩ := hm m3 pl.off o _ hoff hu hpr (by rw [hro]; exact hh3)
            exact OkM.act (OkA.of_eq has ⟨⟨bs, rfl, hbv⟩, hg2.keep hfr hv3 (.fill hg2.mvs.ptr _ _ _) (hu.keep hh rfl),
              (hf1.trans hf2).trans hfr⟩)
          · cases hc
        · cases hc
      · cases hc
    · cases hc
  | assignOp lk op ck post lhs rhs =>
    unfold chkRv at hc
    split at hc
    · rename_i x
      exact sound_assignOpVar hpos ih hg (.inr rfl) hc fun a hl => evalLv_var hl fuel m
    · rename_i lv _
      split at hc
      · rename_i y hy
        exact sound_assignOpVar hpos ih hg (.inl rfl) hc (alias_lv hpos hptr hg hy fuel)
      obtain ⟨⟨pl, Γl⟩, hrl, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i w0 hw0
        split at hc
        · rename_i hcond0
          obtain ⟨hsub, hwa0, hrd⟩ := hcond0
          obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
          dsimp only at hc
          split at hc
          · rename_i w hw
            split at hc
            · rename_i hcond
              obtain ⟨hwa, hrd, hro, hty⟩ := hcond
              cases hc
              refine OkM.bind (sound_lv hpos hptr fuel ihs _ _ _ _ _ _ hg hrl) ?_
              rintro q m1 ⟨hg1, hf1, q0, o, w1, hw1, -, hroot, hs, rfl, hoff⟩
              rw [hsub] at hs
              have hb : w.has o = true := by
                cases ho : pl.off with
                | none => rw [ho] at hrd; exact Var.has_init hrd o
                | some c => rw [ho] at hrd; rw [hoff c ho]; exact hrd
              refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg1 hr) ?_
              rintro u m2 ⟨hu1, hg2, hf2⟩
              obtain ⟨id1, base1, o1, B1, hq1, hs1, hh1, hB1, -⟩ :=
                hg2.1.find_obj hptr hw hwa (hroot.frame hf2)
              obtain ⟨old, hold⟩ := loadVal_leaf hh1 (hs1.trans hs).leaf_int (hB1 o hb)
              have hold' : loadVal ctx (.int lk) ⟨q0.prov, q0.addr + o⟩ m2 = .ok (.int lk old, m2) := by
                rw [hq1]
                simpa only [Nat.add_assoc] using hold
              refine OkM.eq_abind hold' ?_
              have hop : Operand op ck u := by
                rcases hty with rfl | ⟨hs, hi⟩
                · exact .inl hu1.elim_int
                · exact .inr ⟨hs, hu1.int hi⟩
              obtain ⟨id, base, o0, B, rfl, hs0, hh, -, hm⟩ :=
                hg2.1.find_obj hptr hw hwa (hroot.frame hf2)
              rw [hro] at hh
              have hres := assignOpVal_leaf hpos (post := post) (old := old) hh
                (hs0.trans hs).leaf_int rfl hop
              rw [← Nat.add_assoc] at hres
              exact OkM.act (hres.mono fun r m' h => by
                obtain ⟨⟨y, rfl⟩, hh2, hu, hpr⟩ := h
                obtain ⟨hv', hfr⟩ := hm m' none o _ hs.leaf_int nofun hu hpr
                  (by rw [hro]; exact hh2)
                rw [Scope.mark_none] at hv'
                exact ⟨.mk_int _ _, hg2.keep hfr hv' (.refl _) (hu.keep hh rfl), (hf1.trans hf2).trans hfr⟩)
            · cases hc
          · cases hc
        · cases hc
      · cases hc
  | comma e1 e2 =>
    by_cases hadr : ∃ q T x a, e1 = .assign (.pointer q T) (.var x) a
    · obtain ⟨q, T, x, a, rfl⟩ := hadr
      exact sound_adr hpos hptr ih ihs hg hc
    by_cases hasm : ∃ c Δ, e1 = .binop .div .int (.intConst .int 1) c ∧ Γ.assume ctx.dm ctx.tenv c = some Δ
    · -- a check of the elaborator for a pointer that moves
      obtain ⟨c, Δ, rfl, hΔ⟩ := hasm
      rw [chkRv_assume hΔ] at hc
      obtain ⟨h1, -, h2⟩ := assume_ok hpos hptr hΔ hg.vars hg.mvs
      cases fuel with
      | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
      | succ F =>
        exact evalRv_assert_at hpos h2 fun hm => ih.rv _ _ _ _ _ _ _ _ (hg.facts h1 hm) hc
    rw [chkRv_comma (fun q T x lv e => hadr ⟨q, T, x, lv, e⟩) fun c e => by
      cases h : Γ.assume ctx.dm ctx.tenv c with
      | none => rfl
      | some Δ => exact absurd ⟨c, Δ, e, h⟩ hasm] at hc
    obtain ⟨⟨τ1, Γ1⟩, hr1, hc⟩ := exc_bind hc
    dsimp only at hc
    refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr1) ?_
    rintro v1 m1 ⟨-, hg1, hf1⟩
    exact (ih.rv _ _ _ _ _ _ _ _ hg1 hc).mono fun v m' h => ⟨h.1, h.2.1, hf1.trans h.2.2⟩
  | call fty f args =>
    simp only [chkRv] at hc
    split at hc
    · rename_i g
      split at hc
      · rename_i fd hfd
        split at hc
        · rename_i hty
          split at hc
          · rename_i τ' hτ
            obtain ⟨⟨Γ1, roots, fills⟩, hca, hc⟩ := exc_bind hc
            dsimp only at hc
            split at hc
            · rename_i hgo
              split at hc
              · rename_i hrf
                obtain ⟨hroots, hfok⟩ := hrf
                cases hc
                subst hty
                obtain ⟨p, id, a, hp, -⟩ := hg.2.1 g fd hfd
                have hname : fd.name = g := by simpa using List.find?_some hfd
                have hfo' := hfo fd (List.mem_of_find?_eq_some hfd)
                rw [hname] at hfo'
                refine OkM.bind (evalRv_funcAddr hp fuel m) ?_
                rintro _ _ ⟨rfl, rfl⟩
                refine OkM.bind (sound_callArgs ih hg hroots hca) ?_
                rintro vs m1 ⟨cn, hlen, hargs, hcov, hg1, hf1⟩
                have hmem : ∀ e ∈ fd.params.zip vs,
                    ((e.1.2, argNeed ctx.dm fd args e.1, (outs g).contains e.1.1), e.2) ∈
                      (argNeeds ctx.dm fd (outs g) args).zip vs := fun e he => by
                  unfold argNeeds
                  rw [List.zip_map_left]
                  exact List.mem_map.2 ⟨e, he, rfl⟩
                have hmem' : ∀ a ∈ (argNeeds ctx.dm fd (outs g) args).zip vs, ∃ e ∈ fd.params.zip vs,
                    a = ((e.1.2, argNeed ctx.dm fd args e.1, (outs g).contains e.1.1), e.2) :=
                  fun a ha => by
                    unfold argNeeds at ha
                    rw [List.zip_map_left] at ha
                    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
                    exact ⟨e, he, rfl⟩
                -- an argument for a parameter that is not an out-parameter is
                -- as its parameter asks (`ArgOK`)
                have hA : ∀ e ∈ fd.params.zip vs, (outs g).contains e.1.1 = false →
                    ArgOK ctx funs { Θ with cnt0 := cn } N env m1 roots (e.1.2, argNeed ctx.dm fd args e.1) e.2 :=
                  fun e he hx => by
                    rcases hargs _ (hmem e he) with h | ⟨h, -⟩
                    · exact h
                    · have h' : (outs g).contains e.1.1 = true := h
                      rw [hx] at h'
                      cases h'
                -- what each argument gives its parameter (`ParOK`): for an
                -- out-parameter, a pointer to an object the function may assign
                have hvals : ∀ e ∈ fd.params.zip vs,
                    ParOK ctx.dm ctx.tenv Θ m1.allocs.length m1 (outs fd.name) fd.counts e.1 e.2 := by
                  rw [hname]
                  intro e he
                  unfold ParOK
                  split
                  · rename_i hx
                    obtain ⟨⟨q, U, ht, hq, hnf⟩, hcs⟩ := hfo' e.1.1 e.1.2 (List.of_mem_zip he).1 hx
                    rcases hargs _ (hmem e he) with ha | ⟨-, f, hf, hfa⟩
                    · have hv := argOK_valOK hg1 hroots ha (fun _ => by
                        rw [argNeed, ht]
                        simp only [hcs, Option.map_none]) (by rw [ht]; exact hnf)
                      rw [ht] at hv
                      obtain ⟨qv, hqv, hpt⟩ := hv
                      refine ⟨q, U, qv, ht, hqv, hpt.imp_right fun h => ?_⟩
                      obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
                      rw [hq] at hh
                      exact ⟨idt, base, o, hlt, rfl, hs, hh.mono fun _ _ _ e => by simp at e⟩
                    · obtain ⟨q', qv, id, base, ht', hqv, hl, hfa⟩ := hfa
                      dsimp only at ht' hqv
                      rw [ht] at ht'
                      cases ht'
                      have hx2 := List.all_eq_true.1 hfok f hf
                      split at hx2
                      · rename_i w hw
                        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hx2
                        obtain ⟨⟨hnp, hro⟩, hfz⟩ := hx2
                        refine ⟨q, _, _, ht, hqv, ?_⟩
                        cases hp : isPtr w.ty
                        · obtain ⟨id', base', hl', hΘ, hh⟩ := hg1.1.find_root hw hp hfz
                          rw [hl] at hl'
                          cases hl'
                          rcases hfa with ⟨-, o, hsub, rfl, -⟩ | ⟨q2, U2, hpt, -⟩
                          · refine .inr ⟨id, base, o, hh.lt, rfl, hsub, ?_⟩
                            rw [hΘ]
                            exact (hh.mono fun _ _ _ e => by simp at e).mono_ro fun _ => hro
                          · rw [hΘ] at hpt
                            rw [hpt] at hp
                            cases hp
                        · -- an out-parameter of the caller, passed on
                          have hout : w.out = true := by
                            rcases hnp with h | h
                            · rw [hp] at h
                              cases h
                            · exact h
                          obtain ⟨q2, U2, hl2⟩ := Var.isPtr_ty hp
                          obtain ⟨id', ⟨prv, pb⟩, h1, h2, -⟩ := hg1.1.find hw
                          have hpv : prv = .alloc id' := h2.prov
                          subst hpv
                          rw [hl] at h1
                          cases h1
                          obtain ⟨⟨hΘ, -⟩, hx⟩ := (Slot.ptr_iffx hl2 (h2.mv_none hl2 (.inr (.inl hout)))).1 h2
                          obtain ⟨-, -, hq⟩ := hx.2.2.1 q2 U2 hout hl2
                          have hΘ' : Θ id = .pointer q2 U2 := by rw [hΘ]; simp [Var.ty, hl2]
                          rcases hfa with ⟨hnp2, -⟩ | ⟨q3, U3, hpt, hfa⟩
                          · rw [hΘ'] at hnp2
                            cases hnp2
                          rw [hΘ'] at hpt
                          cases hpt
                          rcases hfa with ⟨-, rfl⟩ | ⟨idt, b, o, hop, hsub, rfl, -⟩
                          · exact .inl rfl
                          rcases hq with h0 | ⟨idt', base', o0, -, he, hsub', hh⟩
                          · rw [h0] at hop
                            cases hop
                          rw [hop] at he
                          cases he
                          refine .inr ⟨idt, base', o0 + o, hh.lt, by rw [Nat.add_assoc],
                            hsub'.trans hsub, ?_⟩
                          exact hh.mono fun _ _ _ e => by simp at e
                      · cases hx2
                  · rename_i hx
                    have ha := hA e he (by simpa using hx)
                    obtain ⟨⟨x, t⟩, v⟩ := e
                    dsimp only at ha ⊢
                    split
                    · -- a pointer declared with `__counted_by`
                      rename_i hk
                      cases t with
                      | pointer q U =>
                        obtain ⟨qv, rfl, hpa⟩ := ha
                        cases hU : isFn U
                        · -- declared with `__counted_by`
                          simp only [hU, Bool.false_eq_true, ↓reduceIte] at hpa
                          have hk' : (fd.counts.lookup x).isSome = true := by
                            simpa [unset, isFnPtr, hU, isPtr] using hk
                          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hk'
                          have hnd : argNeed ctx.dm fd args (x, .pointer q U) =
                              some (argBound ctx.dm fd args c) := by
                            simp [argNeed, hc]
                          exact ⟨q, U, qv, rfl, rfl, (hpa.2 _ hnd).1⟩
                        · -- a pointer to a function
                          simp only [hU, ↓reduceIte] at hpa
                          exact ⟨q, U, qv, rfl, rfl, hpa.addr_lt hg1.2⟩
                      | _ => simp [unset, isPtr, isFnPtr] at hk
                    · rename_i hk
                      refine argOK_valOK hg1 hroots ha (fun hp => ?_) (by
                        simp only [unset, Bool.or_eq_true, not_or] at hk
                        simpa using hk.2)
                      cases t with
                      | pointer q U =>
                        have hc : fd.counts.lookup x = none := by
                          cases h : fd.counts.lookup x with
                          | none => rfl
                          | some c => simp [h, isPtr, unset] at hk
                        simp [argNeed, hc]
                      | _ => simp [isPtr] at hp
                have hcnt : CntArgs ctx.dm ctx.tenv Θ m1.allocs.length m1 fd.params fd.counts
                    vs := by
                  intro a c q U qv K hc hU hma hK
                  have hxa : (outs g).contains a = false := by
                    cases h : (outs g).contains a
                    · rfl
                    · have := (hfo' a _ (List.of_mem_zip hma).1 h).2
                      rw [this] at hc
                      cases hc
                  have ha := hA _ hma hxa
                  have hna : argNeed ctx.dm fd args (a, .pointer q U) =
                      some (argBound ctx.dm fd args c) := by
                    simp [argNeed, hc]
                  dsimp only at ha
                  rw [hna] at ha
                  obtain ⟨qv', e, hel⟩ := ha
                  cases e
                  simp only [hU, Bool.false_eq_true, ↓reduceIte] at hel
                  obtain ⟨-, hvd, s, al, hsz, hal, hall⟩ := hel.2 _ rfl
                  -- the count is what the bound of its argument says
                  have hKb : (argBound ctx.dm fd args c).le { Θ with cnt0 := cn } K := by
                    unfold CntVal at hK
                    split at hK
                    · rename_i n hz
                      subst hK
                      unfold argBound
                      rw [hz]
                      exact Int.le_refl _
                    · obtain ⟨kc, k, y, hmc, rfl⟩ := hK
                      have hxc : (outs g).contains c = false := by
                        cases h : (outs g).contains c
                        · rfl
                        · obtain ⟨q', U', e, -⟩ := (hfo' c _ (List.of_mem_zip hmc).1 h).1
                          cases e
                      have hcc := hA _ hmc hxc
                      have hnc : argNeed ctx.dm fd args (c, .int kc) =
                          some (argBound ctx.dm fd args c) := by
                        have hany : fd.counts.any (fun r => r.2 == c) = true :=
                          List.any_eq_true.2 ⟨(a, c), lookup_mem hc, by simp⟩
                        simp [argNeed, hany]
                      dsimp only at hcc
                      rw [hnc] at hcc
                      obtain ⟨k', y', e, hle⟩ := hcc
                      cases e
                      exact hle _ rfl
                  exact ⟨s, al, hsz, hal, Lives.inObj hg1 (Θ := Θ) hvd, fun i hi =>
                    ptrOK_pointee hg1 hroots (hall _ hKb i hi)⟩
                have hlen' : vs.length = fd.params.length := by
                  rw [hlen]
                  simp [argNeeds]
                -- a pointer to a function passed on points to a function
                -- of the program of its type
                have hfa : FnArgs ctx funs fd.params vs := by
                  intro x q U qv hm hU
                  have hx : (outs g).contains x = false := by
                    cases h : (outs g).contains x
                    · rfl
                    · obtain ⟨⟨q', U', e, -, hnf⟩, -⟩ := hfo' x _ (List.of_mem_zip hm).1 h
                      cases e
                      rw [hU] at hnf
                      cases hnf
                  obtain ⟨qv', e, hok⟩ := hA _ hm hx
                  cases e
                  simpa [hU] using hok
                -- the function runs from the objects of static storage duration
                -- as it is checked with them, or is quiet (`Sig.quiet`)
                have hcall : OkM (callFun ctx fuel fd.type (.ptr p) vs m1) (fun v m' =>
                    HasTy ctx G τ v ∧ (Frame ctx.dm ctx.tenv Θ m1.allocs.length m1 m' ∧
                      ∀ i, okType ctx.dm ctx.tenv depth (Θ i) = false → i < m1.allocs.length →
                        m'.allocs[i]? = m1.allocs[i]?) ∧
                    OutPost ctx.dm ctx.tenv Θ m1.allocs.length m' (outs fd.name) fd.params vs) :=
                  (hgo.elim (fun hgo => ih.call Θ.calm N g fd p vs m1 hfd hp hg1.2 ((hg1.1.tail hG hgo).calm hg1.glob_mv)
                    hg1.bound hg1.3 hlen' (fun e he => (hvals e he).agree calm_agree) (hcnt.agree calm_agree) hfa _ hτ)
                    fun ⟨hq, hgo⟩ =>
                    hQ fuel Θ.calm N g fd p vs m1 hq hfd hp hg1.2
                      ((hg1.1.hush.tail (by rw [Scope.lock_length]; exact hG) hgo).calm hg1.glob_mv)
                      hg1.bound hg1.3 hlen' (fun e he => (hvals e he).agree calm_agree) _ hτ).mono fun v m' h =>
                      ⟨h.1, h.2.1.calm, h.2.2.agree calm_agree'⟩
                refine hcall.mono ?_
                rintro v m2 ⟨hv, ⟨hf2, hsm⟩, hpost⟩
                have hf2' := hf2.mono_n hg1.bound
                have hv2 : Vars ctx.dm ctx.tenv Θ N m2 Γ1 (env ++ ctx.globals) :=
                  hg1.1.pres (fun i hi => hf2.2 i (hg1.1.ids_lt i hi))
                    (fun i hi hk => hsm i hk (hg1.1.ids_lt i hi)) hf2'.2 hf2.cell
                -- the objects the call filled are assigned (`OutPost`)
                have hv3 : Vars ctx.dm ctx.tenv Θ N m2 (Γ1.fillAll ctx.dm ctx.tenv fills)
                    (env ++ ctx.globals) := by
                  refine Vars.fillAll fills hv2 (fun f hf => ?_) fun f hf => ?_
                  · obtain ⟨a, ha, hx, hfa⟩ := hcov f hf
                    obtain ⟨e, he, rfl⟩ := hmem' a ha
                    dsimp only at hx hfa
                    obtain ⟨q', qv, id, base, ht', hqv, hl, hfa⟩ := hfa
                    obtain ⟨q, U, qv', ht, hqv', hdone⟩ := hpost e he (by rw [hname]; exact hx)
                    rw [ht] at ht'
                    cases ht'
                    rw [hqv] at hqv'
                    cases hqv'
                    refine ⟨id, base, hl, ?_⟩
                    rcases hfa with ⟨hnp, o, hsub, rfl, hoff⟩ | ⟨q2, U2, hpt, hfa⟩
                    · rcases hdone with h0 | ⟨idt, base', o', -, he2, -, hh'⟩
                      · exact absurd (congrArg Pointer.prov h0) (by simp [Pointer.null])
                      · have e1 := congrArg Pointer.prov he2
                        have e2 := congrArg Pointer.addr he2
                        simp only [Provenance.alloc.injEq] at e1 e2
                        subst e1
                        exact .inl ⟨hnp, o, base', o', hsub, hoff, e2, hh'⟩
                    · refine .inr ⟨by rw [hpt]; rfl, ?_⟩
                      rcases hfa with ⟨h0, -⟩ | ⟨idt, b, o, hop, -, rfl, hoff⟩
                      · exact .inl h0
                      rcases hdone with h0 | ⟨idt', base', o', -, he2, -, hh'⟩
                      · exact absurd (congrArg Pointer.prov h0) (by simp [Pointer.null])
                      have e1 := congrArg Pointer.prov he2
                      have e2 := congrArg Pointer.addr he2
                      simp only [Provenance.alloc.injEq] at e1 e2
                      subst e1
                      exact .inr ⟨idt, base', o, o', by rw [hop], by rw [hop]; exact e2, hoff, hh'⟩
                  · have hx2 := List.all_eq_true.1 hfok f hf
                    split at hx2
                    · rename_i w hw
                      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hx2
                      exact ⟨w, hw, hx2.1.1, hx2.2⟩
                    · cases hx2
                exact ⟨hv, hg1.keep hf2' hv3 (.fillAll fills hg1.mvs.ptr) hsm, hf1.trans hf2'⟩
              · cases hc
            · cases hc
          · cases hc
        · cases hc
      · cases hc
    · -- a call through a pointer to a function the function was given
      rename_i q U x
      split at hc
      · rename_i _ v ret ps hv
        split at hc
        · rename_i hcond
          obtain ⟨hfn, hl, rfl⟩ := hcond
          split at hc
          · rename_i τ' hτ
            obtain ⟨⟨Γ1, roots, fills⟩, hca, hc⟩ := exc_bind hc
            dsimp only at hc
            split at hc
            · rename_i hok
              obtain ⟨hgo, hroots, hfl⟩ := hok
              cases hc
              subst hfl
              refine OkM.bind (evalRv_fnVar hptr hg hv hfn hl fuel) ?_
              rintro _ _ ⟨p, rfl, ⟨g, fd, hfd, hp, hty, hcs⟩, rfl⟩
              have hty' := hty
              simp only [Fun.type, CType.function.injEq, and_true] at hty'
              obtain ⟨hret, hps⟩ := hty'
              subst hret hps
              have hfo' := hfo fd (List.mem_of_find?_eq_some hfd)
              refine OkM.bind (ih.args _ _ _ _ _ _ _ _ _ _ hg hca) ?_
              rintro vs m1 ⟨hlen, hargs, -, hg1, hf1⟩
              have hmem : ∀ e ∈ fd.params.zip vs,
                  ((e.1.2, (none : Option Bound), false), e.2) ∈
                    ((fd.params.map (·.2)).map fun t => (t, (none : Option Bound), false)).zip vs :=
                fun e he => by
                  rw [List.map_map, List.zip_map_left]
                  exact List.mem_map.2 ⟨e, he, rfl⟩
              -- every argument is as its parameter asks (`ArgOK`), with no
              -- count
              have hA : ∀ e ∈ fd.params.zip vs, ArgOK ctx funs Θ N env m1 roots (e.1.2, none) e.2 :=
                fun e he => by
                  rcases hargs _ (hmem e he) with h | ⟨h, -⟩
                  · exact h
                  · cases h
              have hvals : ∀ e ∈ fd.params.zip vs,
                  ParOK ctx.dm ctx.tenv Θ m1.allocs.length m1 (outs fd.name) fd.counts e.1 e.2 := by
                intro e he
                have ha := hA e he
                unfold ParOK
                split
                · -- an out-parameter is passed a pointer to an object that
                  -- is assigned
                  rename_i hx
                  obtain ⟨⟨q, U, ht, hq, hnf⟩, -⟩ := hfo' e.1.1 e.1.2 (List.of_mem_zip he).1 hx
                  have hv := argOK_valOK hg1 hroots ha (fun _ => rfl) (by rw [ht]; exact hnf)
                  rw [ht] at hv
                  obtain ⟨qv, hqv, hpt⟩ := hv
                  refine ⟨q, U, qv, ht, hqv, hpt.imp_right fun h => ?_⟩
                  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
                  rw [hq] at hh
                  exact ⟨idt, base, o, hlt, rfl, hs, hh.mono fun _ _ _ e => by simp at e⟩
                · split
                  · -- a pointer to a function
                    rename_i hk
                    obtain ⟨⟨x, t⟩, w⟩ := e
                    have hk' : isFnPtr t = true := by simpa [unset, hcs] using hk
                    cases t with
                    | pointer q U =>
                      obtain ⟨qv, rfl, hpa⟩ := ha
                      have hU : isFn U = true := hk'
                      simp only [hU, ↓reduceIte] at hpa
                      exact ⟨q, U, qv, rfl, rfl, hpa.addr_lt hg1.2⟩
                    | _ => simp [isFnPtr] at hk'
                  · rename_i hk
                    exact argOK_valOK hg1 hroots ha (fun _ => rfl) (by simpa [unset, hcs] using hk)
              have hcnt : CntArgs ctx.dm ctx.tenv Θ m1.allocs.length m1 fd.params fd.counts vs := by
                intro a c q U qv K hc
                rw [hcs] at hc
                cases hc
              have hfa : FnArgs ctx funs fd.params vs := by
                intro x q U qv hm hU
                obtain ⟨qv', e, hok⟩ := hA _ hm
                cases e
                simpa [hU] using hok
              have hlen' : vs.length = fd.params.length := by
                rw [hlen]
                simp
              rw [← hty]
              refine (ih.call Θ.calm N g fd p vs m1 hfd hp hg1.2 ((hg1.1.tail hG hgo).calm hg1.glob_mv) hg1.bound hg1.3
                hlen' (fun e he => (hvals e he).agree calm_agree) (hcnt.agree calm_agree) hfa _ hτ).mono ?_
              rintro v m2 ⟨hv, hf2, -⟩
              obtain ⟨hf2, hsm⟩ := hf2.calm
              have hf2' := hf2.mono_n hg1.bound
              have hv2 : Vars ctx.dm ctx.tenv Θ N m2 Γ' (env ++ ctx.globals) :=
                hg1.1.pres (fun i hi => hf2.2 i (hg1.1.ids_lt i hi))
                  (fun i hi hk => hsm i hk (hg1.1.ids_lt i hi)) hf2'.2 hf2.cell
              exact ⟨hv, hg1.keep hf2' hv2 (.refl _) hsm, hf1.trans hf2'⟩
            · cases hc
          · cases hc
        · cases hc
      · cases hc
    · cases hc
  | vload k lv =>
    simp only [chkRv] at hc
    split at hc
    · rename_i a ha
      split at hc
      · rename_i hacc
        cases hc
        obtain ⟨hacc, hk⟩ := hacc
        simp only [devAcc, Bool.and_eq_true, beq_iff_eq] at hacc
        obtain ⟨x, hx⟩ := volatileLoad_dev (hdev _ _ hacc.1) hacc.2 hk m
        refine OkM.bind (evalLv_dev hg.2.2 fuel lv a ha) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact OkM.act (OkA.of_eq hx ⟨.mk_int k x, hg.events _, Frame.events _ _ _ _⟩)
      · cases hc
    · cases hc
  | vstore k lv rhs =>
    simp only [chkRv] at hc
    split at hc
    · rename_i a ha
      obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · rename_i hacc
        cases hc
        obtain ⟨hi, hacc⟩ := hacc
        simp only [devAcc, Bool.and_eq_true, beq_iff_eq] at hacc
        refine OkM.bind (evalLv_dev hg.2.2 fuel lv a ha) ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
        rintro v m1 ⟨hv, hg1, hf1⟩
        obtain ⟨k', y, rfl⟩ := hv.int hi
        exact OkM.act (OkA.of_eq (volatileStore_dev (hdev _ _ hacc.1) hacc.2 k' y m1)
          ⟨.mk_int _ _, hg1.events _, hf1.trans (Frame.events _ _ _ _)⟩)
      · cases hc
    · cases hc
  | ptrCmp op e1 e2 =>
    simp only [chkRv] at hc
    split at hc
    · -- pointers that move
      rename_i hmv
      cases hc
      exact (mvCmp_ok hpos hptr hg hmv (fuel + 1)).mono fun v m' h => by
        obtain ⟨⟨x, rfl⟩, rfl⟩ := h
        exact ⟨.mk_int _ _, hg, Frame.refl _ _ _⟩
    split at hc
    · rename_i o1 o2 h1 h2
      split at hc
      · rename_i hcond
        cases hc
        obtain ⟨hop, hh1, hh2⟩ := hcond
        exact (evalRv_ptrEqs hptr hg.1 hop h1 h2 hh1 hh2 (fuel + 1)).mono fun v m' h => by
          obtain ⟨⟨b, rfl⟩, rfl⟩ := h
          exact ⟨.mk_int _ _, hg, Frame.refl _ _ _⟩
      · cases hc
    · rename_i o1 h1 h2
      split at hc
      · rename_i hcond
        obtain ⟨Δ, hΔ, hc⟩ := exc_bind hc
        cases hc
        exact (sound_ptrCmp_held_addr hpos hptr hG fuel ihs hcond.1 hg h1 hcond.2 hΔ).mono
          fun v m' ⟨⟨b, hb⟩, hg1, hf1⟩ => ⟨hb ▸ .mk_int _ _, hg1, hf1⟩
      · cases hc
    · rename_i o2 h1 h2
      obtain ⟨Δ, hΔ, hc⟩ := exc_bind hc
      split at hc
      · rename_i hcond
        cases hc
        exact (sound_ptrCmp_addr_held hpos hptr hG fuel ihs hcond.1 hg hΔ h2 hcond.2).mono
          fun v m' ⟨⟨b, hb⟩, hg1, hf1⟩ => ⟨hb ▸ .mk_int _ _, hg1, hf1⟩
      · cases hc
    · cases hc
  | ptrDiff te a b =>
    simp only [chkRv] at hc
    split at hc
    · rename_i hmv
      cases hc
      exact (mvDiff_ok hpos hptr hg hmv (fuel + 1)).mono fun v m' h => by
        obtain ⟨⟨x, rfl⟩, rfl⟩ := h
        exact ⟨.mk_int _ _, hg, Frame.refl _ _ _⟩
    · cases hc
  | ptrAssignAdd te post lv g =>
    simp only [chkRv] at hc
    split at hc
    · rename_i r hmv
      cases hc
      exact (mvMove_ok hpos hptr Γ _ hmv hg (fuel + 1)).mono fun v m' h => ⟨trivial, h.1, h.2.1⟩
    · cases hc
  | _ => simp [chkRv] at hc

/-- What a call returns, passed for a parameter of the type pointer to `U`
qualified `q` (`ptrRet`): null or a pointer to an object of static storage
duration of the type `U` (`StaticP`), live since the check has seen every
object of static storage duration assigned where the call returns, and
aligned for `U` (§6.2.8p1). -/
theorem sound_ptrRet (hG : G.length = ctx.globals.length) (fuel : Nat)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) {e : Expr} {env : Env} {m : Mem}
    {Γ Γ1 : Scope} {r : Ty × Scope} {q : Quals} {U : CType} {nd : Option Bound} {r1 : Roots}
    {f1 : Fills} (hg : Good ctx funs Θ N m Γ env)
    (hr : chkRv ctx.dm ctx.tenv funs G dev outs Γ e = .ok r)
    (hp : ptrRet G r q U nd = .ok (Γ1, r1, f1)) :
    OkM (evalRv ctx env fuel e m) (fun v m1 => ∃ qv, v = .ptr qv ∧
      PtrArg ctx Θ N env m1 r1 q U nd qv ∧
      (∀ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) → qv.addr % al = 0) ∧ f1 = [] ∧
      Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
  obtain ⟨τ, Γa⟩ := r
  unfold ptrRet at hp
  dsimp only at hp
  split at hp
  · split at hp
    · rename_i hcond
      cases hp
      obtain ⟨rfl, rfl, hcq, hgo⟩ := hcond
      refine ((ihs fuel (Nat.le_refl _)).rv _ _ _ _ _ _ _ _ hg hr).mono ?_
      rintro v m1 ⟨hv, hg1, hf1⟩
      obtain ⟨qv, rfl, hsp⟩ := hv
      have hsp' : StaticP ctx G _ q.const qv := hsp.mono_ro fun e => by
        rcases hcq with h | h
        · exact h
        · rw [e] at h; cases h
      have hpn := hsp'.pointee hg1 hG hgo
      refine ⟨qv, rfl, ⟨fun _ => ?_, fun b hb => by cases hb⟩, fun s al hU => hpn.aligned hU, rfl,
        hg1, hf1⟩
      rcases hpn with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · cases hp
  · cases hp

theorem orMoved_ok {Γ : Scope} {o : Option Roots} {r : Except String (Scope × Roots × Fills)} {x : Scope × Roots × Fills}
    (h : orMoved Γ o r = .ok x) : (∃ rs, o = some rs ∧ x = (Γ, rs, [])) ∨ r = .ok x := by
  unfold orMoved at h
  split at h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · exact .inr h

/-- The arguments of a call, left to right (§6.5.2.2p4, §6.5.2.2p10): each
gives what its parameter asks (`ArgOK`), or, for an out-parameter, the
address of a subobject the call fills (`FillAt`); and each subobject the
call fills is one of those. -/
theorem sound_args (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hG : G.length = ctx.globals.length) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel)
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f) (env : Env) (es : List Expr)
    (m : Mem) (Γ : Scope) (ts : List (CType × Option Bound × Bool)) (Γ' : Scope) (roots : Roots)
    (fills : Fills) (hg : Good ctx funs Θ N m Γ env)
    (hc : chkArgs ctx.dm ctx.tenv funs G dev outs Γ ts es = .ok (Γ', roots, fills)) :
    OkM (evalArgs ctx env (fuel + 1) es m) (fun vs m' => vs.length = ts.length ∧
      (∀ e ∈ ts.zip vs, ArgOK ctx funs Θ N env m' roots (e.1.1, e.1.2.1) e.2 ∨
        (e.1.2.2 = true ∧ ∃ f ∈ fills, FillAt ctx Θ env f e.1.1 e.2)) ∧
      (∀ f ∈ fills, ∃ e ∈ ts.zip vs, e.1.2.2 = true ∧ FillAt ctx Θ env f e.1.1 e.2) ∧
      Good ctx funs Θ N m' Γ' env ∧ Frame ctx.dm ctx.tenv Θ N m m') := by
  cases es with
  | nil =>
    cases ts with
    | nil =>
      simp only [chkArgs] at hc
      cases hc
      exact OkM.pure ⟨rfl, by simp, by simp, hg, Frame.refl _ _ _⟩
    | cons t ts => simp [chkArgs] at hc
  | cons e es =>
    cases ts with
    | nil => simp [chkArgs] at hc
    | cons t ts =>
      obtain ⟨t, nd, o⟩ := t
      cases t with
      | int k =>
        -- a parameter of integer type: where it is a count, its argument
        -- has the bound the check found (`cbound_le`)
        simp only [chkArgs] at hc
        obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
        dsimp only at hc
        split at hc
        · rename_i hi
          refine OkM.bind ((ih.rv _ _ _ _ _ _ _ _ hg hr).and_ok
            fun v m1 (h : evalRv ctx env fuel e m = .ok (v, m1)) => h) ?_
          rintro v m1 ⟨⟨hv, hg1, hf1⟩, hev⟩
          refine OkM.bind (ih.args _ _ _ _ _ _ _ _ _ _ hg1 hc) ?_
          rintro vs m2 ⟨hlen, hargs, hcov, hg2, hf2⟩
          refine OkM.pure ⟨by simp [hlen], fun a ha => ?_, fun f hf => ?_, hg2, hf1.trans hf2⟩
          · simp only [List.zip_cons_cons, List.mem_cons] at ha
            rcases ha with rfl | ha
            · refine .inl ?_
              obtain ⟨k', y, rfl⟩ := hv.int hi.1
              refine ⟨k', y, rfl, fun b hb => ?_⟩
              subst hb
              have h2 := hi.2
              simp only [Scope.cntArg, Bool.and_eq_true, decide_eq_true_eq] at h2
              obtain ⟨rfl, hok⟩ := h2
              exact cbound_le hpos hg1.1 hok hev
            · exact hargs a ha
          · obtain ⟨a, ha, h⟩ := hcov f hf
            exact ⟨a, by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr ha, h⟩
        · cases hc
      | pointer q U =>
        -- a parameter of pointer type
        unfold chkArgs at hc
        dsimp only at hc
        obtain ⟨⟨Γ1, r1, f1⟩, hr, hc⟩ := exc_bind hc
        obtain ⟨⟨Γ2, r2, f2⟩, hrs, hc⟩ := exc_bind hc
        dsimp only at hrs hc
        cases hc
        have key : OkM (evalRv ctx env fuel e m) (fun v m1 =>
            (((∃ qv, v = .ptr qv ∧ if isFn U then FunOK ctx funs U qv
                else PtrArg ctx Θ N env m1 r1 q U nd qv) ∧ f1 = []) ∨
              (o = true ∧ ∃ f, f1 = [f] ∧ FillAt ctx Θ env f (.pointer q U) v)) ∧
            Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := by
          have hr0 := orMoved_ok hr
          clear hr
          rcases hr0 with ⟨rs, hmv, e⟩ | hr
          · -- a pointer that moves
            cases e
            obtain ⟨hU, hev⟩ := sound_mvArg hpos hptr hg hmv fuel
            refine hev.mono ?_
            rintro v m1 ⟨rfl, qv, rfl, hpa⟩
            exact ⟨.inl ⟨⟨qv, rfl, by simpa [hU] using hpa⟩, rfl⟩, hg, Frame.refl _ _ _⟩
          split at hr
          · -- a pointer to a function
            rename_i hU
            exact (sound_fnArg hptr hg hr fuel).mono fun v m1 ⟨⟨qv, hv, hok⟩, hf, _, hΓ, hm⟩ => by
              subst hΓ hm
              exact ⟨.inl ⟨⟨qv, hv, by simpa [hU] using hok⟩, hf⟩, hg, Frame.refl _ _ _⟩
          rename_i hU
          have hU' : isFn U = false := by simpa using hU
          suffices key0 : OkM (evalRv ctx env fuel e m) (fun v m1 =>
              (((∃ qv, v = .ptr qv ∧ PtrArg ctx Θ N env m1 r1 q U nd qv) ∧ f1 = []) ∨
                (o = true ∧ ∃ f, f1 = [f] ∧ FillAt ctx Θ env f (.pointer q U) v)) ∧
              Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) by
            refine key0.mono fun v m1 ⟨h, hg1, hf1⟩ => ⟨?_, hg1, hf1⟩
            rcases h with ⟨⟨qv, hv, hok⟩, hf⟩ | h
            · exact .inl ⟨⟨qv, hv, by simpa [hU'] using hok⟩, hf⟩
            · exact .inr h
          have hin : (chkPtr ctx.dm ctx.tenv funs G dev outs Γ q U nd e).map
              (fun r => (r.1, r.2, ([] : Fills))) = .ok (Γ1, r1, f1) →
              OkM (evalRv ctx env fuel e m) (fun v m1 =>
                (((∃ qv, v = .ptr qv ∧ PtrArg ctx Θ N env m1 r1 q U nd qv) ∧ f1 = []) ∨
                  (o = true ∧ ∃ f, f1 = [f] ∧ FillAt ctx Θ env f (.pointer q U) v)) ∧
                Good ctx funs Θ N m1 Γ1 env ∧ Frame ctx.dm ctx.tenv Θ N m m1) := fun h => by
            obtain ⟨⟨Γa, ra⟩, hp, he⟩ := exc_map h
            cases he
            exact (sound_ptr hpos hptr fuel ihs _ _ _ _ _ _ _ _ _ hg hp).mono
              fun v m1 h => by
                obtain ⟨⟨qv, hv, hok, -⟩, hg1, hf1⟩ := h
                exact ⟨.inl ⟨⟨qv, hv, hok⟩, rfl⟩, hg1, hf1⟩
          split at hr
          · -- what a call returns
            obtain ⟨r, hrv, hp⟩ := exc_bind hr
            exact (sound_ptrRet hG fuel ihs hg hrv hp).mono
              fun v m1 ⟨qv, hv, hok, _, hf, hg1, hf1⟩ => ⟨.inl ⟨⟨qv, hv, hok⟩, hf⟩, hg1, hf1⟩
          rename_i hnc
          cases e with
          | addrOf lv =>
            dsimp only at hr
            split at hr
            · -- the address of an object the call fills (an out-parameter)
              rename_i ho
              obtain ⟨ho, -, hnd⟩ := ho
              cases fuel with
              | zero => exact OkM.fuel
              | succ F =>
                split at hr
                · rename_i x
                  unfold outVar at hr
                  split at hr
                  · rename_i w hw
                    split at hr
                    · rename_i hcond
                      cases hr
                      obtain ⟨hty, hnp, hfz⟩ := hcond
                      have hnp' : isPtr w.ty = false := by rw [hty]; exact hnp
                      obtain ⟨id, base, hl, hΘ, -⟩ := hg.1.find_root hw hnp' hfz
                      refine OkM.bind (evalLv_var hl F m) ?_
                      rintro _ _ ⟨rfl, rfl⟩
                      refine OkM.pure ⟨.inr ⟨ho, (x, some 0, U), rfl, ?_⟩, hg, Frame.refl _ _ _⟩
                      exact ⟨q, _, id, base, rfl, rfl, hl, .inl ⟨by rw [hΘ]; exact hnp', 0,
                        by rw [hΘ, hty]; exact Sub.root, rfl, fun c hc => by cases hc; rfl⟩⟩
                    · cases hr
                  · cases hr
                · obtain ⟨⟨pl, Γl⟩, hrl, hr⟩ := exc_bind hr
                  dsimp only at hr
                  unfold outPlace at hr
                  split at hr
                  · rename_i w hw
                    split at hr
                    · rename_i hcond
                      cases hr
                      obtain ⟨hnp', hsub, hobj⟩ := hcond
                      refine OkM.bind (sound_lv hpos hptr F (fun f hf => ihs f (by omega)) _ _ _ _
                        _ _ hg hrl) ?_
                      rintro p m1 ⟨hg1, hf1, q0, o', w', hw', -, hroot, hs, rfl, hoff⟩
                      rw [hw] at hw'
                      cases hw'
                      rw [hsub] at hs
                      refine OkM.pure ⟨.inr ⟨ho, (pl.root, pl.off, U), rfl, ?_⟩, hg1, hf1⟩
                      cases hnp : isPtr w.ty
                      · have hfz : w.hidden = false :=
                          Var.not_hidden_agg ((Var.obj_np (Var.not_isPtr_ty hnp)).symm.trans hobj)
                        obtain ⟨id, base, hl, hΘ, hh⟩ := hg1.1.find_root hw hnp hfz
                        have hnpΘ : isPtr (Θ id) = false := by rw [hΘ]; exact hnp
                        rw [Var.ty_of_obj hnp hobj] at hh hΘ
                        cases hroot.obj hl (by rw [hΘ]; exact hh.ok)
                        exact ⟨q, _, id, base, rfl, rfl, hl, .inl ⟨hnpΘ, o', by rw [hΘ]; exact hs,
                          rfl, hoff⟩⟩
                      · -- the object an out-parameter of the caller points to
                        have hout : w.out = true := hnp'.resolve_left (by rw [hnp]; decide)
                        obtain ⟨q', U', hl⟩ := Var.isPtr_ty hnp
                        obtain ⟨id, ⟨prv, pb⟩, h1, h2, -⟩ := hg1.1.find hw
                        have hpv : prv = .alloc id := h2.prov
                        subst hpv
                        obtain ⟨-, rfl⟩ := Var.obj_ptr' hl hobj
                        obtain ⟨hop, idt, base, o0, rfl, -, -, -⟩ :=
                          Vars.root_out hptr h1 h2 hl hout hroot
                        obtain ⟨⟨hΘ, -⟩, -⟩ := (Slot.ptr_iffx hl (h2.mv_none hl (.inr (.inl hout)))).1 h2
                        exact ⟨q, _, id, pb, rfl, rfl, h1, .inr ⟨q', pl.ty,
                          by rw [hΘ]; simp [Var.ty, hl], .inr ⟨idt, base + o0, o', hop, hs, rfl,
                            hoff⟩⟩⟩
                    · split at hr
                      · -- a subobject of what another pointer points to: as `chkPtr`
                        -- checks it
                        subst hnd
                        refine hin ((inAddr_eq _ _ _ _ _ _ _ _ _ _ _).symm.trans ?_)
                        simp only [ne_eq, not_true_eq_false, false_and, Bound.one, ↓reduceIte]
                        rw [hrl]
                        exact hr
                      · cases hr
                  · cases hr
            · -- the address of an object for a parameter that is not an
              -- out-parameter: as `chkPtr` checks it
              exact hin ((inAddr_eq _ _ _ _ _ _ _ _ _ _ _).symm.trans hr)
          | cast src dst e' =>
            -- converted to the parameter's type (§6.3.2.3p2)
            dsimp only at hr
            split at hr
            · rename_i hdst
              obtain ⟨hdst, -⟩ := hdst
              subst hdst
              split at hr
              · -- what a call returns
                obtain ⟨r, hrv, hp⟩ := exc_bind hr
                cases fuel with
                | zero => exact OkM.fuel
                | succ F =>
                  refine OkM.bind (sound_ptrRet hG F (fun f hf => ihs f (by omega)) hg hrv hp) ?_
                  rintro v m1 ⟨qv, rfl, hok, hal, hf, hg1, hf1⟩
                  exact OkM.act (OkA.of_eq (castVal_ptr m1 hal) ⟨.inl ⟨⟨qv, rfl, hok⟩, hf⟩, hg1, hf1⟩)
              obtain ⟨⟨Γa, ra⟩, hp, he⟩ := exc_map hr
              cases he
              cases fuel with
              | zero => exact OkM.fuel
              | succ F =>
                refine OkM.bind (sound_ptr hpos hptr F (fun f hf => ihs f (by omega))
                  _ _ _ _ _ _ _ _ _ hg hp) ?_
                rintro v m1 ⟨⟨qv, rfl, hok, hal⟩, hg1, hf1⟩
                exact OkM.act (OkA.of_eq (castVal_ptr m1 hal)
                  ⟨.inl ⟨⟨qv, rfl, hok⟩, rfl⟩, hg1, hf1⟩)
            · cases hr
          | load t e' =>
            dsimp only at hr
            unfold argLoad at hr
            split at hr
            · rename_i qx Ux x
              split at hr
              · -- an out-parameter of the caller, passed on: the call fills
                -- what it points to
                rename_i hcond
                cases hr
                obtain ⟨ho, -, -, hop⟩ := hcond
                unfold Scope.outPtr at hop
                split at hop
                · rename_i w hw
                  split at hop
                  · rename_i q' U' hl
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hop
                    obtain ⟨hout, rfl⟩ := hop
                    obtain ⟨id, ⟨prv, pb⟩, h1, h2, -⟩ := hg.1.find hw
                    have hpv : prv = .alloc id := h2.prov
                    subst hpv
                    obtain ⟨⟨hΘ, hcell, -⟩, hx⟩ := (Slot.ptr_iffx hl (h2.mv_none hl (.inr (.inl hout)))).1 h2
                    obtain ⟨-, hP, hq⟩ := hx.2.2.1 q' U' hout hl
                    cases fuel with
                    | zero => exact OkM.fuel
                    | succ F =>
                      refine OkM.bind (evalLv_var h1 F m) ?_
                      rintro _ _ ⟨rfl, rfl⟩
                      refine OkM.act (OkA.of_eq (loadVal_ptr hptr qx Ux hcell hP)
                        ⟨.inr ⟨ho, (x, some 0, U'), rfl, ?_⟩, hg, Frame.refl _ _ _⟩)
                      refine ⟨q, _, id, pb, rfl, rfl, h1, .inr ⟨q', U',
                        by rw [hΘ]; simp [Var.ty, hl], ?_⟩⟩
                      rcases hq with h0 | ⟨idt, base, o0, -, he, -, -⟩
                      · exact .inl ⟨h0, h0⟩
                      · exact .inr ⟨idt, base + o0, 0, he, Sub.root, he,
                          fun c hc => by cases hc; rfl⟩
                  · cases hop
                · cases hop
              · exact hin ((argLoad_eq _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans hr)
            · cases hr
          | _ =>
            (try dsimp only at hr)
            exact hin hr
        refine OkM.bind key ?_
        rintro v m1 ⟨hhead, hg1, hf1⟩
        refine OkM.bind (ih.args _ _ _ _ _ _ _ _ _ _ hg1 hrs) ?_
        rintro vs m2 ⟨hlen, hargs, hcov, hg2, hf2⟩
        refine OkM.pure ⟨by simp [hlen], fun a ha => ?_, fun f hf => ?_, hg2, hf1.trans hf2⟩
        · simp only [List.zip_cons_cons, List.mem_cons] at ha
          rcases ha with rfl | ha
          · rcases hhead with ⟨⟨qv, rfl, hok⟩, -⟩ | ⟨ho, f, rfl, hfa⟩
            · refine .inl ⟨qv, rfl, ?_⟩
              cases hU : isFn U
              · simp only [hU, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                exact hok.frame hf2 fun r hr => List.mem_append_left _ hr
              · simpa [hU] using hok
            · exact .inr ⟨ho, f, List.mem_append_left _ (List.mem_singleton.2 rfl), hfa⟩
          · rcases hargs a ha with h | ⟨ho, f, hf, hfa⟩
            · exact .inl (h.frame (Frame.refl _ _ _) fun r hr => List.mem_append_right _ hr)
            · exact .inr ⟨ho, f, List.mem_append_right _ hf, hfa⟩
        · rcases List.mem_append.1 hf with hf | hf
          · rcases hhead with ⟨-, rfl⟩ | ⟨ho, f', rfl, hfa⟩
            · cases hf
            · rw [List.mem_singleton.1 hf]
              exact ⟨((.pointer q U, nd, o), v), by simp, ho, hfa⟩
          · obtain ⟨a, ha, h⟩ := hcov f hf
            exact ⟨a, by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr ha, h⟩
      | composite ck tag =>
        cases ck with
        | union => simp [chkArgs] at hc
        | struct =>
          -- a parameter of structure type
          rw [chkArgs] at hc
          obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
          dsimp only at hc
          split at hc
          · rename_i hi
            refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
            rintro v m1 ⟨hv, hg1, hf1⟩
            refine OkM.bind (ih.args _ _ _ _ _ _ _ _ _ _ hg1 hc) ?_
            rintro vs m2 ⟨hlen, hargs, hcov, hg2, hf2⟩
            refine OkM.pure ⟨by simp [hlen], fun a ha => ?_, fun f hf => ?_, hg2, hf1.trans hf2⟩
            · simp only [List.zip_cons_cons, List.mem_cons] at ha
              rcases ha with rfl | ha
              · rw [hi] at hv
                exact .inl hv
              · exact hargs a ha
            · obtain ⟨a, ha, h⟩ := hcov f hf
              exact ⟨a, by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr ha, h⟩
          · cases hc
      | _ => simp [chkArgs] at hc

/-! ## Calls -/

/-- Where a function returns with a scope in which each out-parameter has
assigned the object it points to as a whole (`Scope.outsDone`), the
object the argument points to is assigned (`OutPost`). -/
theorem outPost_of {os : List Ident} {params : List (Ident × CType)} {args : List Value}
    {Θ1 : Typing} {m m2 m' : Mem} {Δ : Scope} {env : Env}
    (hg : Good ctx funs Θ1 N m2 Δ env) (hd : Scope.outsDone ctx.dm ctx.tenv os Δ = true)
    (hop : OpAt Θ1 os env params args)
    {cs : List (Ident × Ident)} (hargs : ∀ e ∈ params.zip args, ParOK ctx.dm ctx.tenv Θ N m os cs e.1 e.2)
    (hm : ∀ j, j < N → m'.allocs[j]? = m2.allocs[j]?) (hΘ : ∀ i, i < N → Θ1 i = Θ i) :
    OutPost ctx.dm ctx.tenv Θ N m' os params args := by
  rintro ⟨⟨x, t⟩, a⟩ he hx
  dsimp only at hx ⊢
  have ha := hargs _ he
  simp only [ParOK, hx, ↓reduceIte] at ha
  obtain ⟨q, U, qv, rfl, rfl, -⟩ := ha
  refine ⟨q, U, qv, rfl, rfl, ?_⟩
  obtain ⟨p, id, hlk, hp, hty, hopid⟩ := hop _ he hx qv rfl
  dsimp only at hlk hty
  have hall := List.all_eq_true.1 hd x (by simpa using hx)
  split at hall
  · rename_i w hw
    simp only [Bool.and_eq_true] at hall
    obtain ⟨hout, hh⟩ := hall
    split at hh
    · rename_i q' U' hagg
      have hlk' : (env ++ ctx.globals).lookup x = some p := by
        rw [List.lookup_append, hlk]
        rfl
      obtain ⟨id2, p2, hl2, hcell, -, hP, -⟩ := Vars.find_out hg.vars hw hagg hout
      rw [hlk'] at hl2
      cases hl2
      have e2 : id2 = id := by
        obtain ⟨a, -, he, -⟩ := hcell
        rw [he] at hp
        cases hp
        rfl
      subst e2
      obtain ⟨id3, p3, hl3, hs3, -⟩ := hg.vars.find hw
      rw [hlk'] at hl3
      cases hl3
      have e3 : id3 = id2 := by
        have := hs3.prov
        rw [hp] at this
        cases this
        rfl
      subst e3
      have hU : U' = U := by
        have h1 := hs3.1.1
        rw [hty, Var.gty_eq (Var.not_hidden_agg hagg) (.inl (hs3.mv_none hagg (.inr (.inl hout))))] at h1
        simp only [Var.ty, hagg] at h1
        cases h1
        rfl
      subst hU
      rw [hopid] at hP
      rcases hP with h0 | hP
      · exact .inl h0
      · refine .inr ((hP.mono fun o ho => ?_).of_eq hm fun i hi => (hΘ i hi).symm)
        simp only [Var.holds, Bool.or_eq_true] at hh
        simp only [Var.has, Bool.or_eq_true]
        rcases hh with hh | hh
        · exact .inl hh
        · simp only [Bool.and_eq_true, List.all_eq_true] at hh
          obtain ⟨l, hl, hlo⟩ := List.any_eq_true.1 ho
          have := hh.2 l hl
          rw [Nat.zero_add] at this
          rw [← (beq_iff_eq.1 hlo)]
          exact .inr this
    · cases hh
  · cases hall

/-- Only a count is known by its value among the parameters. -/
theorem Var.count_hidden {cs : List (Ident × Ident)} {v : Var} (h : (v.count cs).hidden = true) (hf : v.fix = false)
    (hz : szOf v.name = none) :
    v.agg = none ∧ v.count cs = { v with fix := true, ro := true } := by
  have hl := Var.hidden_agg h
  rw [Var.count_agg] at hl
  refine ⟨hl, ?_⟩
  cases hc : cs.any fun p => p.2 == v.name with
  | true => simp [Var.count, hl, hc, hz]
  | false => simp [Var.count, hl, hc, Var.hidden, hf] at h

theorem Var.outify_name (os : List Ident) (v : Var) : (v.outify os).name = v.name := by
  unfold Var.outify; split <;> rfl

/-- The parameters of a function the check accepts, before its pointers that move are found
(`Var.count`, `Var.outify`). -/
theorem params_ok {params : List (Ident × CType)} {cs : List (Ident × Ident)} {os : List Ident} {ps : List Var}
    (hd : declVars ctx.dm ctx.tenv true params = .ok ps) (hnd : (params.map (·.1)).Nodup)
    (hco : countsOk cs (ps.map (Var.count cs)) = true) (hos : outsOk ctx.dm ctx.tenv os (ps.map (Var.count cs)) = true) :
    (∀ v ∈ (ps.map (Var.count cs)).map (Var.outify os), v.mv = none ∧ v.adr = none ∧ v.tgt = none) ∧
    (∀ v ∈ (ps.map (Var.count cs)).map (Var.outify os), ∀ q U, v.agg = some (.pointer q U) → isFn U = false →
      okType ctx.dm ctx.tenv depth U = true) ∧
    (∀ v ∈ (ps.map (Var.count cs)).map (Var.outify os), ∀ c, v.cnt = some c → szOf c = none →
      ∀ w ∈ (ps.map (Var.count cs)).map (Var.outify os), w.name = c → w.frozen = true ∧ w.val = none ∧ w.init = true) := by
  have hpt : ∀ {params : List (Ident × CType)} {ps : List Var}, declVars ctx.dm ctx.tenv true params = .ok ps →
      ∀ x q U, (x, .pointer q U) ∈ params → isFn U = false → okType ctx.dm ctx.tenv depth U = true := by
    intro params
    induction params with
    | nil => intro ps _ x q U h; cases h
    | cons d ds ih =>
      obtain ⟨y, t⟩ := d
      intro ps h x q U hm hnf
      obtain ⟨v, vs', h1, h2, -⟩ := declVars_cons h
      rcases List.mem_cons.1 hm with e | hm
      · cases e
        simp only [declVar] at h1
        split at h1
        · rename_i hc
          rcases hc.2 with h | ⟨-, h⟩
          · exact h
          · rw [hnf] at h; cases h
        · cases h1
      · exact ih h2 x q U hm hnf
  obtain ⟨hps, -⟩ := declVars_params hd
  have hform : ∀ v ∈ ps, ∃ x t, (x, t) ∈ params ∧ v = { freshVar x t with init := true } := by
    intro v hv
    rw [hps] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have : ∀ {ds : List (Ident × CType)}, w ∈ freshVars ds → ∃ x t, (x, t) ∈ ds ∧ w = freshVar x t := by
      intro ds
      induction ds with
      | nil => intro h; cases h
      | cons d ds ih =>
        obtain ⟨y, t⟩ := d
        intro h
        simp only [freshVars, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · obtain ⟨x, t', h1, h2⟩ := ih h
          exact ⟨x, t', List.mem_cons_of_mem _ h1, h2⟩
        · exact ⟨y, t, List.mem_cons_self, rfl⟩
    obtain ⟨x, t, h1, rfl⟩ := this hw
    exact ⟨x, t, h1, rfl⟩
  have hfr : ∀ x t, (freshVar x t).mv = none ∧ (freshVar x t).adr = none ∧ (freshVar x t).tgt = none ∧
      (freshVar x t).cnt = none ∧ (freshVar x t).val = none := by
    intro x t; unfold freshVar; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hname : ∀ v : Var, (v.outify os).name = v.name := fun v => by unfold Var.outify; split <;> rfl
  have hagg : ∀ v : Var, (v.outify os).agg = v.agg := fun v => by unfold Var.outify; split <;> rfl
  have hnames : ((ps.map (Var.count cs)).map (·.name)).Nodup := by
    have : (ps.map (Var.count cs)).map (·.name) = (params.map (·.1)).reverse := by
      rw [hps, ← freshVars_names]
      simp only [allInit, List.map_map]
      congr 1
      funext v
      exact Var.count_name cs _
    rw [this]
    exact List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hnd)
  have huniq : ∀ a ∈ ps.map (Var.count cs), ∀ b ∈ ps.map (Var.count cs), a.name = b.name → a = b := by
    intro a ha b hb e
    generalize ps.map (Var.count cs) = L at hnames ha hb
    induction L with
    | nil => cases ha
    | cons c L ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnames
      rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
      · rw [ha, hb]
      · exact absurd (by rw [← e, ha]) (hnames.1 b hb)
      · exact absurd (by rw [e, hb]) (hnames.1 a ha)
      · exact ih hnames.2 ha hb
  refine ⟨fun v hv => ?_, fun v hv q U hl hnf => ?_, fun v hv c hc hcz w hw hwn => ?_⟩
  · obtain ⟨v1, hv1, rfl⟩ := List.mem_map.1 hv
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv1
    obtain ⟨x, t, -, rfl⟩ := hform v0 hv0
    obtain ⟨a1, a2, a3, -⟩ := hfr x t
    unfold Var.outify Var.count
    repeat' split
    all_goals exact ⟨a1, a2, a3⟩
  · obtain ⟨v1, hv1, rfl⟩ := List.mem_map.1 hv
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv1
    obtain ⟨x, t, hm, rfl⟩ := hform v0 hv0
    rw [hagg, Var.count_agg] at hl
    have ht : t = .pointer q U := by
      cases t <;> simp [freshVar] at hl
      · obtain ⟨rfl, rfl⟩ := hl; rfl
    subst ht
    exact hpt hd x q U hm hnf
  · obtain ⟨v1, hv1, rfl⟩ := List.mem_map.1 hv
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv1
    obtain ⟨x, t, hm, rfl⟩ := hform v0 hv0
    obtain ⟨-, -, -, a4, -⟩ := hfr x t
    have hlk : cs.lookup (freshVar x t).name = some c := by
      have h1 : (Var.count cs { freshVar x t with init := true }).cnt = some c := by
        rw [← hc]; unfold Var.outify; split <;> rfl
      unfold Var.count at h1
      split at h1
      · split at h1 <;> (rw [show ({ freshVar x t with init := true } : Var).cnt = none from a4] at h1; cases h1)
      · split at h1
        · rw [show ({ freshVar x t with init := true } : Var).cnt = none from a4] at h1; cases h1
        · exact h1
      · rw [show ({ freshVar x t with init := true } : Var).cnt = none from a4] at h1; cases h1
    have h2 := List.all_eq_true.1 hco _ (lookup_mem hlk)
    simp only [Bool.and_eq_true] at h2
    obtain ⟨w1, hw1, rfl⟩ := List.mem_map.1 hw
    rw [hname] at hwn
    have h3 := h2.2
    simp only [hcz, Option.isSome_none, Bool.false_or] at h3
    split at h3
    · rename_i w2 hf2
      have he : w2 = w1 := huniq _ (List.mem_of_find?_eq_some hf2) _ hw1 (by
        have := List.find?_some hf2
        simp only [beq_iff_eq] at this
        rw [this, hwn])
      subst he
      have hno : os.contains w2.name = false := by
        cases ho : os.contains w2.name with
        | false => rfl
        | true =>
          exfalso
          have h4 := List.all_eq_true.1 hos _ (List.contains_iff_mem.1 ho)
          split at h4
          · rename_i w3 hf3
            have he : w3 = w2 := huniq _ (List.mem_of_find?_eq_some hf3) _ hw1 (by
              have := List.find?_some hf3
              simpa only [beq_iff_eq] using this)
            subst he
            rw [Var.hidden_agg h3] at h4
            cases h4
          · cases h4
      have ho : w2.outify os = w2 := by unfold Var.outify; rw [hno]; rfl
      rw [ho]
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw1
      obtain ⟨y, t', -, rfl⟩ := hform w0 hw0
      obtain ⟨-, -, -, -, b5⟩ := hfr y t'
      have hfix : (freshVar y t').fix = false := by unfold freshVar; split <;> rfl
      obtain ⟨hl, he⟩ := Var.count_hidden h3 hfix (by
        have h5 := List.find?_some hf2
        rw [Var.count_name] at h5
        have h6 := beq_iff_eq.1 h5
        rw [h6]; exact hcz)
      rw [he]
      exact ⟨by simp [Var.frozen, show (freshVar y t').agg = none from hl], b5, rfl⟩
    · cases h3

theorem sound_call (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hplain : NoCounts G)
    (hchk : ∀ fd ∈ funs, chkFun ctx.dm ctx.tenv funs G dev outs ctx.mainName fd = .ok ()) {fuel : Nat}
    (ih : SoundAll ctx funs G dev outs fuel) (Θ : Typing) (N : Nat) (g : Ident) (fd : FunDef) (p : Pointer)
    (args : List Value)
    (m : Mem) (hfd : funs.find? (fun fd => fd.name == g) = some fd)
    (hp : ctx.funPtrs.lookup g = some p) (hfm : FunMem ctx funs m)
    (hgl : Vars ctx.dm ctx.tenv Θ N m G ctx.globals) (hn : N ≤ m.allocs.length)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer))
    (hlen : args.length = fd.params.length)
    (hargs : ∀ e ∈ fd.params.zip args,
      ParOK ctx.dm ctx.tenv Θ m.allocs.length m (outs fd.name) fd.counts e.1 e.2)
    (hcnt : CntArgs ctx.dm ctx.tenv Θ m.allocs.length m fd.params fd.counts args)
    (hfa : FnArgs ctx funs fd.params args)
    (τ : Ty) (hτ : Ty.ofCType fd.ret = some τ) :
    OkM (callFun ctx (fuel + 1) fd.type (.ptr p) args m) (fun v m' => HasTy ctx G τ v ∧
      Frame ctx.dm ctx.tenv Θ m.allocs.length m m' ∧
      OutPost ctx.dm ctx.tenv Θ m.allocs.length m' (outs fd.name) fd.params args) := by
  obtain ⟨p', id, a, hp', hprov, hfun, ha, hbase, -⟩ := hfm.1 g fd hfd
  rw [hp] at hp'
  cases hp'
  obtain ⟨ret, ps, o, hret, hnd, hps, hco, hos, hbody, hbrk, hcont, hgo, hnorm, hrets⟩ :=
    chkFun_ok (hchk fd (List.mem_of_find?_eq_some hfd))
  rw [hτ] at hret
  cases hret
  have hos' := outsOk_params hnd (by rw [← (declVars_params hps).1]; exact hos)
  refine OkM.abind (enterFun_spec hpos hptr Θ hprov hfun ha hbase (outs fd.name) hps hnd hlen hargs
    (CntArgs.pre hps hlen hco hargs hcnt) hos' hlim) ?_
  rintro ⟨fd', env', ids'⟩ m1 ⟨Θ1, hfd', hΘ1, hv1, hop, hfn1, hadr1, hle1, hsame1, hlim1, hids, henv, hhd1⟩
  dsimp only at hfd' hv1 hids henv ⊢
  subst hfd'
  have hfm1 : FunMem ctx funs m1 :=
    hfm.frame (Frame.of_same (Θ := Θ) (n := N) hle1 hsame1 hlim1 hhd1)
  have hgl1 : Vars ctx.dm ctx.tenv Θ1 m.allocs.length m1 G ctx.globals :=
    ((hgl.mono_n hn).of_eq (fun i hi => hsame1 i (hgl.ids_lt i hi)) hsame1).retype_plain hplain
      (fun i hi => hΘ1 i (hgl.ids_lt i hi)) hΘ1
  -- the pointers that move, and the integer objects they are related to
  obtain ⟨ms, ns, cs, kind, hmove⟩ : ∃ ms ns cs kind, moveParams fd'.counts fd'.body
      ((ps.map (Var.count fd'.counts)).map (Var.outify (outs fd'.name))) =
        ((ps.map (Var.count fd'.counts)).map (Var.outify (outs fd'.name))).map (Var.move ms ns cs kind) := ⟨_, _, _, _, rfl⟩
  rw [hmove] at hbody
  obtain ⟨hpl, hpU, hpc⟩ := params_ok hps hnd hco hos
  have hdis : ∀ i ∈ ids env', i ∉ ids ctx.globals := fun i hi hi' =>
    absurd (hgl.ids_lt i hi') (Nat.not_lt_of_le (henv i hi).1)
  obtain ⟨Θ2, hΘ2, hcnt2, hop2, hfn2, hadr2, hv2, hmvs2, hgt2⟩ := params_enter hpos ms ns cs kind hv1 hgl1 hplain hdis hpl hpU henv hpc
  -- an out-parameter is no pointer that moves
  have hopat : OpAt Θ2 (outs fd'.name) env' fd'.params args := fun e he hx qv hq => by
    obtain ⟨p, id, h1, h2, h3, h4⟩ := hop e he hx qv hq
    refine ⟨p, id, h1, h2, ?_, by rw [hop2]; exact h4⟩
    obtain ⟨k, hk, -⟩ := lookup_at h1
    obtain ⟨v, x, p', a1, a2, a3, a4, a5, a6⟩ := hgt2 id (mem_ids_at hk h2)
    have hxe : x = e.1.1 := by
      obtain ⟨j, a7⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 a2)
      obtain rfl := hv1.ids_inj a7 hk a3 h2
      rw [hk] at a7; cases a7; rfl
    have hout : v.out = true := by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 a1
      rw [Var.outify_name] at a4
      unfold Var.outify
      rw [a4, hxe, hx]
      rfl
    have hsame : v.move ms ns cs kind = v := by
      rcases v.move_cases ms ns cs kind with h | ⟨_, _, _, -, -, h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [hout] at h; cases h
      · exfalso
        have := a5
        rw [h3] at this
        obtain ⟨⟨q, U, ht, -⟩, -⟩ := hos' e.1.1 e.1.2 (List.of_mem_zip he).1 hx
        rw [ht] at this
        have h9 : isPtr v.ty = false := by simp [Var.ty, h, isPtr]
        unfold Var.gty at this
        split at this
        · split at this <;> cases this
        · split at this
          · rename_i hc; rw [h9] at hc; simp at hc
          · rw [← this] at h9; cases h9
    rw [a6, hsame, ← a5, h3]
  have hΘ02 : ∀ i, i < m.allocs.length → Θ2 i = Θ i := fun i hi =>
    (hΘ2 i fun h => absurd hi (Nat.not_lt_of_le (henv i h).1)).trans (hΘ1 i hi)
  refine OkM.bind (ih.stmt _ _ _ _ _ _ _ _ _ (hadr2.trans hadr1)
    ⟨hv2, hfm1, by rw [hlim1]; exact hlim, fun i hi => (henv i hi).1, hle1, fun i hi => hgl.ids_lt i hi,
      fun x U q h => by
        rw [hfn2, hfn1] at h
        obtain ⟨q', hm, hU⟩ := fnOf_some h
        exact hfa x q' U q hm hU,
      fun _ _ h => (by rw [hadr2, hadr1] at h; cases h), hmvs2⟩ hbody) ?_
  rintro out m2 ⟨hf2, hout⟩
  obtain ⟨hl1, hl2⟩ := leaveMem_allocs (ctx := ctx) fd' ids' m2
  have hfr : Frame ctx.dm ctx.tenv Θ m.allocs.length m (leaveMem ctx fd' ids' m2) :=
    ((FrameS.around hf2 hle1 hsame1 hlim1 hl1
      (fun j hj => hl2 j fun hi => by have := hids j hi; omega)
      (leaveMem_limit (ctx := ctx) fd' ids' m2) (Nat.le_refl _) hhd1
      (leaveMem_hid (ctx := ctx) fd' ids')).toFrame (Nat.le_refl _)).retype
      (fun i hi => (hΘ02 i hi).symm) (Nat.le_refl _)
  have hpost : ∀ Δ, Good ctx funs Θ2 m.allocs.length m2 Δ env' →
      Scope.outsDone ctx.dm ctx.tenv (outs fd'.name) Δ = true →
      OutPost ctx.dm ctx.tenv Θ m.allocs.length (leaveMem ctx fd' ids' m2) (outs fd'.name)
        fd'.params args := fun Δ hg hd =>
    outPost_of hg hd hopat hargs (fun j hj => hl2 j fun hi => by have := hids j hi; omega) hΘ02
  cases out with
  | normal =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := hout
    obtain ⟨-, hdone, hcase⟩ := hnorm Δ hΔ
    have hpo := hpost Δ hgΔ hdone
    rcases hcase with rfl | ⟨hname, rfl⟩
    · have hv : fd'.ret = .void := by
        rcases ofCType_cases hτ with ⟨k, -, h⟩ | ⟨h, -⟩ | ⟨tag, -, h⟩ | ⟨q, U, -, h⟩
        · cases h
        · exact h
        · cases h
        · cases h
      exact OkM.act (OkA.of_eq (leaveFun_void (by rw [hv]; rfl) (.inl rfl)) ⟨trivial, hfr, hpo⟩)
    · have hv : fd'.ret = .int .int := by
        rcases ofCType_cases hτ with ⟨k, h, h'⟩ | ⟨-, h⟩ | ⟨tag, -, h⟩ | ⟨q, U, -, h⟩
        · cases h'; exact h
        · cases h
        · cases h
        · cases h
      exact OkM.act (OkA.of_eq (leaveFun_main (by rw [hv]; rfl) (by rw [hname]; exact beq_self_eq_true _))
        ⟨.mk_int _ _, hfr, hpo⟩)
  | brk =>
    obtain ⟨Δ, hΔ, -⟩ := hout
    rw [hbrk] at hΔ
    cases hΔ
  | cont =>
    obtain ⟨Δ, hΔ, -⟩ := hout
    rw [hcont] at hΔ
    cases hΔ
  | ret v =>
    cases v with
    | none =>
      have hτv : τ = .void := hout.1
      obtain ⟨Δ, hΔ, hgΔ⟩ := hout.2
      have hpo := hpost Δ hgΔ (hrets Δ hΔ)
      subst hτv
      have hv : fd'.ret = .void := by
        rcases ofCType_cases hτ with ⟨k, -, h⟩ | ⟨h, -⟩ | ⟨tag, -, h⟩ | ⟨q, U, -, h⟩
        · cases h
        · exact h
        · cases h
        · cases h
      exact OkM.act (OkA.of_eq (leaveFun_void (by rw [hv]; rfl) (.inr rfl)) ⟨trivial, hfr, hpo⟩)
    | some v =>
      obtain ⟨hne, hv⟩ : τ ≠ .void ∧ HasTy ctx G τ v := hout.1
      obtain ⟨Δ, hΔ, hgΔ⟩ := hout.2
      have hpo := hpost Δ hgΔ (hrets Δ hΔ)
      rcases ofCType_cases hτ with ⟨k, h, rfl⟩ | ⟨-, h⟩ | ⟨tag, h, rfl⟩ | ⟨q, U, h, rfl⟩
      · obtain ⟨x, rfl⟩ := hv.elim_int
        exact OkM.act (OkA.of_eq (leaveFun_ret x h) ⟨.mk_int _ _, hfr, hpo⟩)
      · exact absurd h hne
      · obtain ⟨bs, rfl, hbv⟩ := hv
        exact OkM.act (OkA.of_eq (leaveFun_agg bs h) ⟨⟨bs, rfl, hbv⟩, hfr, hpo⟩)
      · obtain ⟨qv, rfl, hsp⟩ := hv
        exact OkM.act (OkA.of_eq (leaveFun_ptr qv h) ⟨⟨qv, rfl, hsp⟩, hfr, hpo⟩)
  | goto l =>
    obtain ⟨Δ, hΔ, -⟩ := hout
    rw [hgo] at hΔ
    cases hΔ

/-! ## Statements -/

/-- The `goto` handler at the end of a statement that catches no `goto`
(`Stmt.catches`): the outcome goes on as it is. -/
macro "nogoto" : tactic => `(tactic|
  refine OkM.bind (P := StmtPost _ _ _ _ _ _ _ _ _) ?_ (fun o m' hp => by
    cases o <;> exact hp))

/-- The `goto` handler at the end of a statement with no named label:
the outcome goes on as it is. -/
theorem sound_nocatch {env : Env} {s : Stmt} {m m' : Mem} {ret : Ty} {o : Out} {fuel : Nat}
    {out : Outcome} (hs : ∀ l, s.catches l = false) :
    StmtPost ctx funs G Θ N env m ret o out m' →
    OkM ((match out with
      | .goto l => if s.catches l = true then execStmt ctx env fuel s (some (.named l)) else pure out
      | o => pure o : M Outcome) m') (StmtPost ctx funs G Θ N env m ret o) := by
  intro hp
  cases out with
  | goto l => simp only [hs l, Bool.false_eq_true, ↓reduceIte]; exact OkM.pure hp
  | _ => exact OkM.pure hp

theorem catches_hasLabel {s : Stmt} {l : Ident} (h : s.catches l = true) :
    s.hasLabel (.named l) = true := by
  cases s <;> simp_all [Stmt.catches, Stmt.hasLabel]

theorem namedFree_hasLabel : ∀ {s : Stmt} {l : Ident}, namedFree s = true →
    s.hasLabel (.named l) = false
  | .labeled l' s, l, h => by
    cases l' <;> simp_all [namedFree, Stmt.hasLabel, namedFree_hasLabel (s := s)]
  | .seq s1 s2, l, h => by
    simp only [namedFree, Bool.and_eq_true] at h
    simp [Stmt.hasLabel, namedFree_hasLabel h.1, namedFree_hasLabel h.2]
  | .ite _ s1 s2, l, h => by
    simp only [namedFree, Bool.and_eq_true] at h
    simp [Stmt.hasLabel, namedFree_hasLabel h.1, namedFree_hasLabel h.2]
  | .while _ b, l, h => by simp only [namedFree] at h; simp [Stmt.hasLabel, namedFree_hasLabel h]
  | .doWhile b _, l, h => by simp only [namedFree] at h; simp [Stmt.hasLabel, namedFree_hasLabel h]
  | .for _ _ b, l, h => by simp only [namedFree] at h; simp [Stmt.hasLabel, namedFree_hasLabel h]
  | .block _ b, l, h => by simp only [namedFree] at h; simp [Stmt.hasLabel, namedFree_hasLabel h]
  | .switch _ _ b, l, h => by simp only [namedFree] at h; simp [Stmt.hasLabel, namedFree_hasLabel h]
  | .skip, _, _ | .expr _, _, _ | .break, _, _ | .continue, _, _ | .return _, _, _
  | .goto _, _, _ | .uninit _ _, _, _ => rfl

theorem catch_ok {s : Stmt} {o o' : Out} (h : Out.catch s o = .ok o') :
    o' = { o with gotos := o.gotos.filter fun g => !s.catches g.1 } ∧
      ∀ g ∈ o.gotos, s.catches g.1 = true → labsOk o.labs g.1 g.2 = true := by
  unfold Out.catch at h
  split at h
  · rename_i hall
    cases h
    refine ⟨rfl, fun g hg hc => ?_⟩
    have := List.all_eq_true.1 hall g hg
    simpa [hc] using this
  · cases h

theorem lookup_append {β : Type} : ∀ (l1 l2 : List (Ident × β)) (a : Ident),
    (l1 ++ l2).lookup a = (l1.lookup a).or (l2.lookup a)
  | [], l2, a => by simp [List.lookup]
  | (k, v) :: l1, l2, a => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append l1 l2 a

theorem lookup_map_snd {β γ : Type} (f : β → γ) : ∀ (l : List (Ident × β)) (a : Ident),
    (l.map fun g => (g.1, f g.2)).lookup a = (l.lookup a).map f
  | [], a => rfl
  | (k, v) :: l, a => by
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · exact lookup_map_snd f l a

/-- The scope a labeled statement is checked from asks at most what holds
where control reaches it in order. -/
theorem entryOf_le {P : List (Ident × Scope)} {x : Ident} {Γ e : Scope}
    (h : entryOf P x Γ = .ok e) : Le e Γ := by
  unfold entryOf at h
  suffices ∀ (P : List (Ident × Scope)) (acc : Scope), Le acc Γ →
      P.foldlM (fun acc g =>
        if g.1 = x then
          match Scope.meet acc g.2 with
          | some M => .ok M
          | none => .error "the scopes of two paths differ"
        else .ok acc) acc = (.ok e : Except String Scope) → Le e Γ from
    this P Γ (Le.refl _) h
  intro P
  induction P with
  | nil => intro acc ha h; cases h; exact ha
  | cons g P ih =>
    intro acc ha h
    rw [List.foldlM_cons] at h
    obtain ⟨acc', h1, h2⟩ := exc_bind h
    split at h1
    · split at h1
      · rename_i Mt hM
        cases h1
        exact ih _ ((meet_le hM).1.trans ha) h2
      · cases h1
    · cases h1
      exact ih acc ha h2

/-- The `goto` handler at the end of a statement that catches some
(`Out.catch`): a `goto` it catches runs it again from the label, which the
`goto` arrives at with what the label asks (§6.8.6.1); the others go on. -/
theorem sound_catch (ha : Θ.adr = none) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env} {s : Stmt}
    {m : Mem} {P : List (Ident × Scope)} {Γ : Scope} {ret : Ty} {o o' : Out}
    (hc : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s = .ok o)
    (hcat : Out.catch s o' = .ok o) {out : Outcome} {m' : Mem} :
    StmtPost ctx funs G Θ N env m ret o' out m' →
    OkM ((match out with
      | .goto l => if s.catches l = true then execStmt ctx env fuel s (some (.named l)) else pure out
      | o => pure o : M Outcome) m') (StmtPost ctx funs G Θ N env m ret o) := by
  intro hp
  obtain ⟨rfl, hall⟩ := catch_ok hcat
  cases out with
  | goto l =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := hp.2
    by_cases hl : s.catches l = true
    · simp only [hl, ↓reduceIte]
      have hok := hall _ hΔ hl
      unfold labsOk at hok
      split at hok
      · rename_i e he
        exact (ih.goto _ _ _ _ _ _ _ _ _ _ e ha hc (catches_hasLabel hl) he
          (hgΔ.weaken (le_spec hok))).mono fun out' m'' h => ⟨hp.1.trans h.1, h.2⟩
      · cases hok
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      exact OkM.pure ⟨hp.1, OutOK.goto (List.mem_filter.2 ⟨hΔ, by simp [hl]⟩) hgΔ⟩
  | normal => exact OkM.pure hp
  | brk => exact OkM.pure hp
  | cont => exact OkM.pure hp
  | ret v => exact OkM.pure ⟨hp.1, by cases v <;> exact hp.2⟩

/-- The check of a sequence taken as the first statement and then the
second. -/
theorem chk_gen {ret : Ty} {P : List (Ident × Scope)} {Γ : Scope} {s1 s2 : Stmt} {o : Out}
    (h : (do
      let o1 ← chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s1
      match o1.norm, namedFree s2 with
      | none, true => Out.catch (.seq s1 s2) o1
      | f, _ => do
        let o2 ← chkStmt ctx.dm ctx.tenv funs G dev outs ret
          (P ++ o1.gotos.filter fun g => s2.hasLabel (.named g.1)) (f.getD Γ) s2
        Out.catch (.seq s1 s2)
          { norm := o2.norm, brk := ← Flow.meet o1.brk o2.brk,
            cont := ← Flow.meet o1.cont o2.cont, gotos := o1.gotos ++ o2.gotos,
            labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets } : Except String Out) = .ok o) :
    ∃ o1, chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s1 = .ok o1 ∧
      ((o1.norm = none ∧ namedFree s2 = true ∧ Out.catch (.seq s1 s2) o1 = .ok o) ∨
       ∃ o2 b cn, chkStmt ctx.dm ctx.tenv funs G dev outs ret
          (P ++ o1.gotos.filter fun g => s2.hasLabel (.named g.1)) (o1.norm.getD Γ) s2 = .ok o2 ∧
        Flow.meet o1.brk o2.brk = .ok b ∧ Flow.meet o1.cont o2.cont = .ok cn ∧
        Out.catch (.seq s1 s2) (
          { norm := o2.norm, brk := b, cont := cn,
            gotos := o1.gotos ++ o2.gotos, labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets } : Out) = .ok o) := by
  obtain ⟨o1, h1, h⟩ := exc_bind h
  refine ⟨o1, h1, ?_⟩
  split at h
  · rename_i hn hf
    exact .inl ⟨hn, hf, h⟩
  · obtain ⟨o2, h2, h⟩ := exc_bind h
    obtain ⟨b, hb, h⟩ := exc_bind h
    obtain ⟨cn, hcn, h⟩ := exc_bind h
    exact .inr ⟨o2, b, cn, h2, hb, hcn, h⟩

/-- The two ways the check takes a sequence: a loop it follows iteration
by iteration (`loopFrom`), or the first statement and then the second. -/
theorem chk_seq {ret : Ty} {P : List (Ident × Scope)} {Γ : Scope} {s1 s2 : Stmt} {o : Out}
    (hc : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ (.seq s1 s2) = .ok o) :
    (∃ k x e0 c st body, s1 = .expr (.assign (.int k) (.var x) e0) ∧
      s2 = .for (some c) (some st) body ∧ namedFree body = true ∧
      loopFrom ctx.dm ctx.tenv funs G dev outs (fun Δ => chkStmt ctx.dm ctx.tenv funs G dev outs ret [] Δ body)
        k x e0 c st Γ = .ok o) ∨
    ∃ o1, chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s1 = .ok o1 ∧
      ((o1.norm = none ∧ namedFree s2 = true ∧ Out.catch (.seq s1 s2) o1 = .ok o) ∨
       ∃ o2 b cn, chkStmt ctx.dm ctx.tenv funs G dev outs ret
          (P ++ o1.gotos.filter fun g => s2.hasLabel (.named g.1)) (o1.norm.getD Γ) s2 = .ok o2 ∧
        Flow.meet o1.brk o2.brk = .ok b ∧ Flow.meet o1.cont o2.cont = .ok cn ∧
        Out.catch (.seq s1 s2) (
          { norm := o2.norm, brk := b, cont := cn,
            gotos := o1.gotos ++ o2.gotos, labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets } : Out) = .ok o) := by
  rw [chkStmt.eq_def] at hc
  dsimp only at hc
  split at hc
  · split at hc
    · rename_i k x e0 c st body hnf
      split at hc
      · split at hc
        · rename_i o' hlf
          cases hc
          exact .inl ⟨k, x, e0, c, st, body, rfl, rfl, hnf, hlf⟩
        · exact .inr (chk_gen hc)
      · split at hc
        · rename_i o' hgen
          cases hc
          exact .inr (chk_gen hgen)
        · split at hc
          · rename_i o' hlf
            cases hc
            exact .inl ⟨k, x, e0, c, st, body, rfl, rfl, hnf, hlf⟩
          · cases hc
    · exact .inr (chk_gen hc)
  · exact .inr (chk_gen hc)

/-- The second statement of a sequence after the first left by `out1`
(§6.8.3p2): it runs if the first completed. -/
theorem sound_seq_rest (ha : Θ.adr = none) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel)
    {env : Env} {s2 : Stmt} {m m1 : Mem} {P2 : List (Ident × Scope)} {Γ : Scope} {ret : Ty}
    {o1 o2 : Out} {b cn : Flow} {out1 : Outcome}
    (h2 : chkStmt ctx.dm ctx.tenv funs G dev outs ret P2 (o1.norm.getD Γ) s2 = .ok o2)
    (hb : Flow.meet o1.brk o2.brk = .ok b) (hcn : Flow.meet o1.cont o2.cont = .ok cn) :
    StmtPost ctx funs G Θ N env m ret o1 out1 m1 →
    OkM ((match out1 with
      | .normal => execStmt ctx env fuel s2 none
      | o => pure o : M Outcome) m1)
      (StmtPost ctx funs G Θ N env m ret
          { norm := o2.norm, brk := b, cont := cn,
            gotos := o1.gotos ++ o2.gotos, labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }) := by
  rintro ⟨hf1, ho1⟩
  cases out1 with
  | normal =>
    obtain ⟨Δ, hΔ, hg1⟩ := ho1
    rw [hΔ] at h2
    refine (ih.stmt _ _ _ _ _ _ _ _ _ ha hg1 h2).mono ?_
    rintro out2 m2 ⟨hf2, ho2⟩
    exact ⟨hf1.trans hf2, ho2.mono (fun _ Δ h => ⟨Δ, h, Le.refl _⟩)
      (fun _ => (flow_meet hb).2) (fun _ => (flow_meet hcn).2)
      (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)
      (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
  | brk => exact OkM.pure ⟨hf1, ho1.mono nofun (fun _ => (flow_meet hb).1) nofun nofun nofun⟩
  | cont => exact OkM.pure ⟨hf1, ho1.mono nofun nofun (fun _ => (flow_meet hcn).1) nofun nofun⟩
  | ret v => exact OkM.pure ⟨hf1, ho1.mono nofun nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩)⟩
  | goto l => exact OkM.pure ⟨hf1, ho1.mono nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩) nofun⟩

/-- A sequence (§6.8.3p2): the first statement, then the second if the
first completes; a `goto` from one into the other runs the sequence again
from the label (§6.8.6.1). -/
theorem sound_seq (ha : Θ.adr = none) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel)
    {env : Env} {s1 s2 : Stmt} {m : Mem} {P : List (Ident × Scope)} {Γ : Scope} {ret : Ty}
    {o o1 : Out} (hg : Good ctx funs Θ N m Γ env)
    (hc : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ (.seq s1 s2) = .ok o)
    (h1 : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s1 = .ok o1)
    (hr : (o1.norm = none ∧ namedFree s2 = true ∧ Out.catch (.seq s1 s2) o1 = .ok o) ∨
       ∃ o2 b cn, chkStmt ctx.dm ctx.tenv funs G dev outs ret
          (P ++ o1.gotos.filter fun g => s2.hasLabel (.named g.1)) (o1.norm.getD Γ) s2 = .ok o2 ∧
        Flow.meet o1.brk o2.brk = .ok b ∧ Flow.meet o1.cont o2.cont = .ok cn ∧
        Out.catch (.seq s1 s2) (
          { norm := o2.norm, brk := b, cont := cn,
            gotos := o1.gotos ++ o2.gotos, labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets } : Out) = .ok o) :
    OkM (execStmt ctx env (fuel + 1) (.seq s1 s2) none m) (StmtPost ctx funs G Θ N env m ret o) := by
  rcases hr with ⟨hn, -, hcat⟩ | ⟨o2, b, cn, h2, hb, hcn, hcat⟩
  · refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret o1) ?_
      (fun out m' hp => sound_catch ha ih hc hcat hp)
    refine OkM.bind (ih.stmt _ _ _ _ _ _ _ _ _ ha hg h1) ?_
    rintro out1 m1 ⟨hf1, ho1⟩
    cases out1 with
    | normal =>
      obtain ⟨Δ, hΔ, -⟩ := ho1
      rw [hn] at hΔ
      cases hΔ
    | _ => exact OkM.pure ⟨hf1, ho1⟩
  · refine OkM.bind ?_ (fun out m' hp => sound_catch ha ih hc hcat hp)
    exact OkM.bind (ih.stmt _ _ _ _ _ _ _ _ _ ha hg h1) fun out1 m1 hp => sound_seq_rest ha ih h2 hb hcn hp

/-- The scope after an iteration of a loop the check follows, with the
counter again (`unpin`): the counter is in the allocation as it was where
the iteration began. -/
theorem unpin_good (ha : Θ.adr = none) {m m0 : Mem} {env : Env} {vi : Var} {K : Int} {id : AllocId} {base : Nat}
    {Δ Δ' : Scope} (hu : unpin vi K Δ = .ok Δ') (hgΔ : Good ctx funs (Θ.hide id) N m Δ env)
    (hl : (env ++ ctx.globals).lookup vi.name = some ⟨.alloc id, base⟩) (hown : N ≤ id)
    (hagg : vi.agg = none) (hfz : vi.hidden = false) (hmv : vi.mv = none)
    (hs : Slot ctx.dm ctx.tenv Θ N m0 vi id ⟨.alloc id, base⟩)
    (he : m.allocs[id]? = m0.allocs[id]?) : Good ctx funs Θ N m Δ' env := by
  unfold unpin at hu
  split at hu
  · rename_i hf
    cases hu
    have hgf := hgΔ.forget vi.name
    have hf2 : (Δ.forget vi.name).find vi.name = some (vi.pin K) := by
      obtain ⟨g, h⟩ := Scope.find_forget (x := vi.name) hf
      rwa [Var.fact_none (show (vi.pin K).mv = none from hmv)] at h
    obtain ⟨k, hk⟩ := Scope.find_pos hf
    obtain ⟨p, h1, h2⟩ := hgf.vars.pos_lookup ((Scope.pos_forget _ _ _).trans hk)
    rw [hl] at h1; cases h1
    exact ⟨Vars.unpin hagg hfz hown hs he hgf.1 hf2 hl, hgΔ.2, hgΔ.3, hgΔ.own, hgΔ.bound, hgΔ.glob,
      hgΔ.fnp, fun _ _ h => (by rw [ha] at h; cases h),
      hgf.mvs.swap (Θ' := Θ) ((Scope.pos_forget _ _ _).trans hk) h2 rfl hmv (fun i hi => (Typing.hide_ne hi).symm) hown rfl rfl
        (.inr ⟨Typing.hide_eq _ _, fun v hv f hf k' hu x p hx hp => by
          obtain rfl := hgf.vars.ids_inj hx h2 hp rfl
          rw [Scope.forget_uses hk v hv f hf] at hu; cases hu⟩)⟩
  · cases hu

theorem unpinF_some {vi : Var} {K : Int} {f f' : Flow} (hu : unpinF vi K f = .ok f') {Δ : Scope}
    (hΔ : f = some Δ) : ∃ Δ', f' = some Δ' ∧ unpin vi K Δ = .ok Δ' := by
  subst hΔ
  simp only [unpinF] at hu
  cases h : unpin vi K Δ with
  | error e => rw [h] at hu; cases hu
  | ok Δ' => rw [h] at hu; cases hu; exact ⟨Δ', rfl, rfl⟩

/-- What a function gives for each element of a list, where it gives
something for all of them (`List.mapM`). -/
theorem mapM_mem {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ x ∈ l, ∃ y ∈ l', f x = .ok y
  | [], _, _, x, hx => by cases hx
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := exc_bind h
    obtain ⟨bs, hbs, h⟩ := exc_bind h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨y, hy, e⟩ := mapM_mem hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- A loop the check follows completes, if it is left (`unroll`). -/
theorem unroll_out {body : Scope → Except String Out} {c st : Expr} {vi : Var} {b : Nat}
    {Γ : Scope} {K : Int} {o : Out}
    (hu : unroll ctx.dm ctx.tenv funs G dev outs body c st vi b Γ K = .ok o) :
    o.brk = none ∧ o.cont = none ∧ o.gotos = [] ∧ o.labs = [] := by
  cases b with
  | zero => simp [unroll] at hu
  | succ b =>
    unfold unroll at hu
    split at hu
    · split at hu
      · obtain ⟨_, _, hu⟩ := exc_bind hu
        split at hu
        · split at hu
          · obtain ⟨_, _, hu⟩ := exc_bind hu
            cases hu
            exact ⟨rfl, rfl, rfl, rfl⟩
          · obtain ⟨_, _, hu⟩ := exc_bind hu
            obtain ⟨_, _, hu⟩ := exc_bind hu
            obtain ⟨_, _, hu⟩ := exc_bind hu
            obtain ⟨_, _, hu⟩ := exc_bind hu
            obtain ⟨_, _, hu⟩ := exc_bind hu
            split at hu
            · cases hu
              exact ⟨rfl, rfl, rfl, rfl⟩
            · obtain ⟨_, _, hu⟩ := exc_bind hu
              split at hu
              · obtain ⟨_, _, hu⟩ := exc_bind hu
                obtain ⟨_, _, hu⟩ := exc_bind hu
                obtain ⟨_, _, hu⟩ := exc_bind hu
                cases hu
                exact ⟨rfl, rfl, rfl, rfl⟩
              · cases hu
        · cases hu
      · cases hu
    · cases hu

/-- An expression statement that completes (§6.8.3p2). -/
theorem exec_expr_post {env : Env} {e : Expr} {fuel : Nat} {m : Mem} {P : Mem → Prop}
    (h : OkM (evalRv ctx env fuel e m) (fun _ m1 => P m1)) :
    OkM (execStmt ctx env (fuel + 1) (.expr e) none m) (fun o m1 => o = .normal ∧ P m1) := by
  refine OkM.bind (P := fun o m1 => o = .normal ∧ P m1) ?_ (fun o m' hp => by
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨rfl, hp⟩)
  refine OkM.bind h ?_
  intro _ m1 hp
  exact OkM.pure ⟨rfl, hp⟩

/-- The iterations of a loop the check follows (`unroll`), at every fuel
up to a bound: in an iteration the counter is a count of its value, under
the typing that hides it (`Vars.pin`), so the controlling expression has
the value the check knows (`eval_val`) and the body leaves the counter as
it is (`Frame.hide_same`); the third expression gives it its next value
(`step_fixed`). -/
theorem sound_unroll (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f)
    {env : Env} {c st : Expr} {body : Stmt} {ret : Ty} {vi : Var} {id : AllocId} {base : Nat}
    (hl : (env ++ ctx.globals).lookup vi.name = some ⟨.alloc id, base⟩) (hown : N ≤ id)
    (hagg : vi.agg = none) (hro : vi.ro = false) (hfx : vi.fix = false) :
    ∀ (b f : Nat), f ≤ fuel + 1 → ∀ (Γ : Scope) (K : Int) (m : Mem) (o : Out),
      Good ctx funs Θ N m Γ env → Fixed ctx.dm m vi.kind K id →
      unroll ctx.dm ctx.tenv funs G dev outs (fun Δ => chkStmt ctx.dm ctx.tenv funs G dev outs ret [] Δ body)
        c st vi b Γ K = .ok o →
      OkM (execStmt ctx env f (.for (some c) (some st) body) none m)
        (StmtPost ctx funs G Θ N env m ret o)
  | 0, _, _, _, _, _, _, _, _, hu => by simp [unroll] at hu
  | _ + 1, 0, _, _, _, _, _, _, _, _ => OkM.fuel
  | b + 1, F + 1, hF, Γ, K, m, o, hg, hK, hu => by
    have hfz : vi.hidden = false := Var.not_hidden_fix hfx
    have hnp : ∀ q U, vi.agg ≠ some (.pointer q U) := fun q U e => by rw [hagg] at e; cases e
    have ihF := ihs F (by omega)
    unfold unroll at hu
    split at hu
    · rename_i hfind
      obtain ⟨id', p, hl', hs, -, -⟩ := hg.1.find hfind
      rw [hl] at hl'
      cases hl'
      obtain rfl : id' = id := by
        have h := hs.prov
        cases h
        rfl
      have hhold : Holds ctx.dm m vi.kind vi.init id' ⟨.alloc id', base⟩ := hs.toHolds hagg hro
      have hlt : id' < m.allocs.length := by
        obtain ⟨a, ha, -⟩ := hhold
        exact (List.getElem?_eq_some_iff.1 ha).1
      have hok : okType ctx.dm ctx.tenv depth (Θ id') = true := by
        rw [((Slot.obj_iff hnp hfz).1 hs).1]
        simp only [Var.ty, hagg]
        exact okType_int _
      have hv' := Vars.pin (K := K) hagg hfx hown hK hg.1 hfind hl
      obtain ⟨kp, hkp⟩ := Scope.find_pos hfind
      obtain ⟨pp, hp1, hp2⟩ := hg.vars.pos_lookup hkp
      rw [hl] at hp1; cases hp1
      have hmv : vi.mv = none := Classical.byContradiction fun e => by
        obtain ⟨q, U, e'⟩ := hg.mvs.ptr kp vi (Scope.pos_entry hkp hfind) e
        exact hnp q U e'
      have hg' : Good ctx funs (Θ.hide id') N m (Γ.put vi.name (vi.pin K)) env :=
        ⟨hv', hg.2, hg.3, hg.own, hg.bound, hg.glob, hg.fnp,
          fun _ _ h => (by
            have h : Θ.adr = some _ := h
            rw [ha] at h; cases h),
          hg.mvs.swap (Θ' := Θ.hide id') hkp hp2 rfl (show (vi.pin K).mv = none from hmv)
            (fun i hi => Typing.hide_ne hi) hown rfl rfl (.inl ⟨vi.kind, by
              rw [((Slot.obj_iff hnp hfz).1 hs).1]; simp only [Var.ty, hagg]⟩)⟩
      split at hu
      · rename_i kc C heval
        obtain ⟨⟨τc, Γc⟩, hrc, hu⟩ := exc_bind hu
        dsimp only at hu
        split at hu
        · nogoto
          refine OkM.bind ((ihF.rv _ _ _ _ _ _ _ _ hg' hrc).and_ok fun v m1 h =>
            eval_val hpos hv' c heval h) ?_
          rintro v m1 ⟨⟨-, hg1, hf1⟩, rfl, hm1⟩
          subst m1
          refine OkM.eq_abind (truth_int kc C m) ?_
          cases hx : (C != 0)
          · have hC : C = 0 := by simpa using hx
            simp only [hC, ↓reduceIte] at hu
            obtain ⟨Δ, hΔ, hu⟩ := exc_bind hu
            cases hu
            exact OkM.pure ⟨FrameS.refl _ _ _,
              OutOK.normal rfl (unpin_good ha hΔ hg1 hl hown hagg hfz hmv hs rfl)⟩
          · have hC : ¬ C = 0 := by simpa using hx
            simp only [hC, ↓reduceIte] at hu
            obtain ⟨ob, hb, hu⟩ := exc_bind hu
            obtain ⟨_, hng, hu⟩ := exc_bind hu
            have hng : ob.gotos = [] := by
              unfold noGotos at hng
              split at hng
              · assumption
              · cases hng
            obtain ⟨brk, hbrk, hu⟩ := exc_bind hu
            obtain ⟨rets, hrets, hu⟩ := exc_bind hu
            obtain ⟨f, hf, hu⟩ := exc_bind hu
            refine OkM.bind (ihF.stmt _ _ _ _ _ _ _ _ _ (show (Θ.hide id').adr = none from ha) hg1 hb) ?_
            rintro out m2 ⟨hf2, ho⟩
            have hfh := hf1.toS.trans hf2
            have hf02 : FrameS ctx.dm ctx.tenv Θ N m m2 := hfh.unhide hown hok
            have he2 : m2.allocs[id']? = m.allocs[id']? := hfh.hide_same hlt
            have hbo : ∀ Δ', brk = some Δ' → ∃ M, o.norm = some M ∧ Le M Δ' := by
              intro Δ' h'
              split at hu
              · cases hu
                exact ⟨Δ', h', Le.refl _⟩
              · obtain ⟨_, _, hu⟩ := exc_bind hu
                split at hu
                · obtain ⟨_, _, hu⟩ := exc_bind hu
                  obtain ⟨_, _, hu⟩ := exc_bind hu
                  obtain ⟨n', hn', hu⟩ := exc_bind hu
                  cases hu
                  exact (flow_meet hn').2 Δ' h'
                · cases hu
            have hrr : ∀ Δ', Δ' ∈ rets → ∃ M, M ∈ o.rets ∧ Le M Δ' := by
              intro Δ' h'
              split at hu
              · cases hu
                exact ⟨Δ', h', Le.refl _⟩
              · obtain ⟨_, _, hu⟩ := exc_bind hu
                split at hu
                · obtain ⟨_, _, hu⟩ := exc_bind hu
                  obtain ⟨_, _, hu⟩ := exc_bind hu
                  obtain ⟨n', hn', hu⟩ := exc_bind hu
                  cases hu
                  exact ⟨Δ', List.mem_append_left _ h', Le.refl _⟩
                · cases hu
            have hnext : ∀ Δ, (ob.norm = some Δ ∨ ob.cont = some Δ) →
                Good ctx funs (Θ.hide id') N m2 Δ env →
                OkM ((do
                  let _ ← evalRv ctx env F st
                  execStmt ctx env F (.for (some c) (some st) body) none : M Outcome) m2)
                  (StmtPost ctx funs G Θ N env m ret o) := by
              intro Δ hΔ hgΔ
              obtain ⟨M, hM, hle⟩ : ∃ M, f = some M ∧ Le M Δ := by
                rcases hΔ with h | h
                · exact (flow_meet hf).1 Δ h
                · exact (flow_meet hf).2 Δ h
              subst hM
              dsimp only at hu
              obtain ⟨Γs', hus, hu⟩ := exc_bind hu
              have hgs := unpin_good ha hus (hgΔ.weaken hle) hl hown hagg hfz hmv hs he2
              split at hu
              · rename_i K' hstep
                obtain ⟨⟨τs, Γ'⟩, hrs, hu⟩ := exc_bind hu
                obtain ⟨o', ho', hu⟩ := exc_bind hu
                obtain ⟨n', hn', hu⟩ := exc_bind hu
                cases hu
                refine OkM.bind ((ihF.rv _ _ _ _ _ _ _ _ hgs hrs).and_ok fun v m3 h =>
                  step_fixed hpos hl (hhold.of_eq he2) (Fixed.of_eq hK he2) hstep h) ?_
                rintro v m3 ⟨⟨-, hg3, hf3⟩, hK3⟩
                have hout := unroll_out ho'
                refine (sound_unroll ha hpos ihs hl hown hagg hro hfx b F (by omega) Γ' K' m3 o' hg3
                  hK3 ho').mono ?_
                rintro out' m4 ⟨hf4, ho4⟩
                exact ⟨(hf02.trans hf3.toS).trans hf4, ho4.mono (fun _ Δ h => (flow_meet hn').1 Δ h)
                  (fun _ Δ h => by rw [hout.1] at h; cases h)
                  (fun _ Δ h => by rw [hout.2.1] at h; cases h)
                  (fun _ _ Δ h => by rw [hout.2.2.1] at h; cases h)
                  (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
              · cases hu
            cases out with
            | normal =>
              obtain ⟨Δ, hΔ, hgΔ⟩ := ho
              exact hnext Δ (.inl hΔ) hgΔ
            | cont =>
              obtain ⟨Δ, hΔ, hgΔ⟩ := ho
              exact hnext Δ (.inr hΔ) hgΔ
            | brk =>
              obtain ⟨Δ, hΔ, hgΔ⟩ := ho
              obtain ⟨Δ', hb', hun⟩ := unpinF_some hbrk hΔ
              obtain ⟨M, hM, hle⟩ := hbo Δ' hb'
              exact OkM.pure ⟨hf02, OutOK.normal hM
                ((unpin_good ha hun hgΔ hl hown hagg hfz hmv hs he2).weaken hle)⟩
            | ret v =>
              obtain ⟨hv, Δ, hΔ, hgΔ⟩ := OutOK.ret_iff.1 ho
              obtain ⟨Δ', hΔ', hun⟩ := mapM_mem hrets Δ hΔ
              obtain ⟨M, hM, hle⟩ := hrr Δ' hΔ'
              exact OkM.pure ⟨hf02, OutOK.ret hv hM
                ((unpin_good ha hun hgΔ hl hown hagg hfz hmv hs he2).weaken hle)⟩
            | goto l =>
              obtain ⟨Δ, hΔ, -⟩ := ho
              rw [hng] at hΔ
              cases hΔ
        · cases hu
      · cases hu
    · cases hu

/-- `x = e0; for (; c; st) body`, where the check follows the iterations
of the loop (`loopFrom`): the first statement gives the counter the value
the check knows (`assign_fixed`), and the loop is as `sound_unroll` has
it. -/
theorem sound_loopFrom (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k)
    (hG : G.length = ctx.globals.length) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f)
    {env : Env} {k : IntKind} {x : Ident} {e0 c st : Expr} {body : Stmt} {m : Mem} {Γ : Scope}
    {ret : Ty} {o : Out} (hg : Good ctx funs Θ N m Γ env) (hnf : namedFree body = true)
    (hc : loopFrom ctx.dm ctx.tenv funs G dev outs (fun Δ => chkStmt ctx.dm ctx.tenv funs G dev outs ret [] Δ body)
      k x e0 c st Γ = .ok o) :
    OkM (execStmt ctx env (fuel + 1)
      (.seq (.expr (.assign (.int k) (.var x) e0)) (.for (some c) (some st) body)) none m)
      (StmtPost ctx funs G Θ N env m ret o) := by
  unfold loopFrom at hc
  obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
  dsimp only at hc
  split at hc
  · rename_i k0 K vx vi he0 hsc hfi
    split at hc
    · rename_i hcond
      obtain ⟨hxro, rfl, hagg, hk, hro, hfx, hcn, hvn⟩ := hcond
      obtain ⟨id, p, hl, hh, -⟩ := hg.1.read_scalar_id hsc hxro
      refine OkM.bind (P := StmtPost _ _ _ _ _ _ _ _ _) ?_ (fun o m' hp => sound_nocatch (fun l => by
        simp [Stmt.catches, Stmt.hasLabel, namedFree_hasLabel hnf]) hp)
      cases fuel with
      | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
      | succ F =>
        refine OkM.bind (exec_expr_post ((((ihs F (by omega)).rv _ _ _ _ _ _ _ _ hg hr).and_ok
          fun v m1 h => assign_fixed hpos hg.1 hl hh he0 h).mono
          fun _ m1 h => And.intro h.1.2.1 (And.intro h.1.2.2 h.2))) ?_
        rintro o1 m1 ⟨rfl, hg1, hf1, hK1⟩
        have hel : Γ1.length - G.length = env.length := by
          have := hg1.1.length
          rw [List.length_append] at this
          omega
        rw [hel] at hfi
        obtain ⟨hfind, hin⟩ := hg1.1.find_in hfi
        obtain ⟨a, -, rfl, -⟩ := hh
        have hown : N ≤ id := hg1.own id (hin id _ hl rfl)
        have hnm : vi.name = x := by
          exact Scope.find_name hfind
        rw [← hnm] at hl
        rw [← hk] at hK1 hc
        refine (sound_unroll ha hpos ihs hl hown hagg hro hfx unrollMax (F + 1) (by omega) Γ1 _ m1 o
          hg1 hK1 hc).mono ?_
        rintro out m2 ⟨hf2, ho⟩
        exact ⟨hf1.toS.trans hf2, ho⟩
    · cases hc
  · cases hc

/-- An iteration of the loop statement `L` with the controlling expression `c`, the third
expression `st`, if it has one, and the body `body` (§6.8.5p4, §6.8.5.3p1). -/
def iteration (ctx : Ctx Stmt) (env : Env) (fuel : Nat) (c : Expr) (st : Option Expr) (body L : Stmt) : M Outcome := do
  let v ← evalRv ctx env fuel c
  let b ← act (truth v)
  if b then do
    let o ← execStmt ctx env fuel body none
    match o with
    | .normal | .cont =>
      match st with
      | some e => do
        let _ ← evalRv ctx env fuel e
        execStmt ctx env fuel L none
      | none => execStmt ctx env fuel L none
    | .brk => pure .normal
    | o => pure o
  else pure .normal

/-- A loop that the check follows (`follow`) has no jumps out of it. -/
theorem follow_out {body : Scope → Except String Out} {c : Expr} {st : Option Expr} {b : Nat} {Γ : Scope} {o : Out}
    (hu : follow ctx.dm ctx.tenv funs G dev outs body c st b Γ = .ok o) :
    o.brk = none ∧ o.cont = none ∧ o.gotos = [] ∧ o.labs = [] := by
  cases b with
  | zero => simp [follow] at hu
  | succ b =>
    unfold follow at hu
    split at hu
    · obtain ⟨_, _, hu⟩ := exc_bind hu
      split at hu
      · obtain ⟨_, _, hu⟩ := exc_bind hu
        obtain ⟨_, _, hu⟩ := exc_bind hu
        obtain ⟨_, _, hu⟩ := exc_bind hu
        split at hu
        · cases hu
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, hu⟩ := exc_bind hu
          obtain ⟨_, _, hu⟩ := exc_bind hu
          obtain ⟨_, _, hu⟩ := exc_bind hu
          cases hu
          exact ⟨rfl, rfl, rfl, rfl⟩
      · cases hu
        exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hu

/-- The iterations of a loop that the check follows by the places of the pointers its
controlling expression compares (`follow`): the check knows the value of that expression
(`known_ok`), so it knows whether the body is executed (§6.8.5p4). -/
theorem sound_follow (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {fuel : Nat}
    (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f)
    {env : Env} {c : Expr} {st : Option Expr} {body L : Stmt} {ret : Ty}
    (hL : ∀ (f : Nat) (m : Mem) (o : Out), OkM (iteration ctx env f c st body L m) (StmtPost ctx funs G Θ N env m ret o) →
      OkM (execStmt ctx env (f + 1) L none m) (StmtPost ctx funs G Θ N env m ret o)) :
    ∀ (b f : Nat), f ≤ fuel + 1 → ∀ (Γ : Scope) (m : Mem) (o : Out), Good ctx funs Θ N m Γ env →
      follow ctx.dm ctx.tenv funs G dev outs (fun Δ => chkStmt ctx.dm ctx.tenv funs G dev outs ret [] Δ body)
        c st b Γ = .ok o →
      OkM (execStmt ctx env f L none m) (StmtPost ctx funs G Θ N env m ret o)
  | 0, _, _, _, _, _, _, hu => by simp [follow] at hu
  | _ + 1, 0, _, _, _, _, _, _ => OkM.fuel
  | b + 1, F + 1, hF, Γ, m, o, hg, hu => by
    have ihF := ihs F (by omega)
    refine hL F m o ?_
    unfold follow at hu
    split at hu
    case h_2 => cases hu
    rename_i d hd
    obtain ⟨⟨τc, Γc⟩, hrc, hu⟩ := exc_bind hu
    dsimp only at hu
    unfold iteration
    refine OkM.bind ((ihF.rv _ _ _ _ _ _ _ _ hg hrc).and_ok fun v m1 h => by
      have := known_ok hpos hptr hg hd F
      rw [h] at this
      exact this) ?_
    rintro v m1 ⟨⟨-, hg1, hf1⟩, rfl, hm1⟩
    subst m1
    refine OkM.eq_abind (truth_int _ _ m) ?_
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
      cases hu
      exact OkM.pure ⟨FrameS.refl _ _ _, OutOK.normal rfl hg1⟩
    | true =>
      simp only [↓reduceIte] at hu ⊢
      obtain ⟨ob, hb, hu⟩ := exc_bind hu
      obtain ⟨_, hng, hu⟩ := exc_bind hu
      have hng : ob.gotos = [] := by
        unfold noGotos at hng
        split at hng
        · assumption
        · cases hng
      obtain ⟨f, hf, hu⟩ := exc_bind hu
      refine OkM.bind (ihF.stmt _ _ _ _ _ _ _ _ _ ha hg1 hb) ?_
      rintro out m2 ⟨hf2, ho⟩
      have hbo : ∀ Δ, ob.brk = some Δ → ∃ M, o.norm = some M ∧ Le M Δ := by
        intro Δ h
        cases f with
        | none =>
          dsimp only at hu
          cases hu
          exact ⟨Δ, h, Le.refl _⟩
        | some Γs =>
          dsimp only at hu
          obtain ⟨_, _, hu⟩ := exc_bind hu
          obtain ⟨_, _, hu⟩ := exc_bind hu
          obtain ⟨n, hn, hu⟩ := exc_bind hu
          cases hu
          exact (flow_meet hn).2 Δ h
      have hrr : ∀ Δ, Δ ∈ ob.rets → Δ ∈ o.rets := by
        intro Δ h
        cases f with
        | none =>
          dsimp only at hu
          cases hu
          exact h
        | some Γs =>
          dsimp only at hu
          obtain ⟨_, _, hu⟩ := exc_bind hu
          obtain ⟨_, _, hu⟩ := exc_bind hu
          obtain ⟨n, hn, hu⟩ := exc_bind hu
          cases hu
          exact List.mem_append_left _ h
      have hnext : ∀ Δ, (ob.norm = some Δ ∨ ob.cont = some Δ) → Good ctx funs Θ N m2 Δ env →
          OkM ((match (generalizing := false) st with
            | some e => do
              let _ ← evalRv ctx env F e
              execStmt ctx env F L none
            | none => execStmt ctx env F L none : M Outcome) m2)
            (StmtPost ctx funs G Θ N env m ret o) := by
        intro Δ hΔ hgΔ
        obtain ⟨M, hM, hle⟩ : ∃ M, f = some M ∧ Le M Δ := by
          rcases hΔ with h | h
          · exact (flow_meet hf).1 Δ h
          · exact (flow_meet hf).2 Δ h
        subst hM
        dsimp only at hu
        obtain ⟨Γ', hth, hu⟩ := exc_bind hu
        obtain ⟨o', ho', hu⟩ := exc_bind hu
        obtain ⟨n, hn, hu⟩ := exc_bind hu
        cases hu
        have hout := follow_out ho'
        have go : ∀ m3, Good ctx funs Θ N m3 Γ' env → FrameS ctx.dm ctx.tenv Θ N m2 m3 →
            OkM (execStmt ctx env F L none m3) (StmtPost ctx funs G Θ N env m ret
              { norm := n, rets := ob.rets ++ o'.rets }) := by
          intro m3 hg3 hf3
          refine (sound_follow ha hpos hptr ihs hL b F (by omega) Γ' m3 o' hg3 ho').mono ?_
          rintro out' m4 ⟨hf4, ho4⟩
          exact ⟨(hf2.trans hf3).trans hf4, ho4.mono (fun _ Δ h => (flow_meet hn).1 Δ h)
            (fun _ Δ h => by rw [hout.1] at h; cases h)
            (fun _ Δ h => by rw [hout.2.1] at h; cases h)
            (fun _ _ Δ h => by rw [hout.2.2.1] at h; cases h)
            (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
        cases st with
        | none =>
          simp only [chkThird] at hth
          cases hth
          exact go m2 (hgΔ.weaken hle) (FrameS.refl _ _ _)
        | some e =>
          simp only [chkThird] at hth
          obtain ⟨⟨τs, Γs⟩, hrs, hth⟩ := exc_bind hth
          cases hth
          refine OkM.bind (ihF.rv _ _ _ _ _ _ _ _ (hgΔ.weaken hle) hrs) ?_
          rintro v m3 ⟨-, hg3, hf3⟩
          exact go m3 hg3 hf3.toS
      cases out with
      | normal =>
        obtain ⟨Δ, hΔ, hgΔ⟩ := ho
        exact hnext Δ (.inl hΔ) hgΔ
      | cont =>
        obtain ⟨Δ, hΔ, hgΔ⟩ := ho
        exact hnext Δ (.inr hΔ) hgΔ
      | brk =>
        obtain ⟨Δ, hΔ, hgΔ⟩ := ho
        obtain ⟨M, hM, hle⟩ := hbo Δ hΔ
        exact OkM.pure ⟨hf2, OutOK.normal hM (hgΔ.weaken hle)⟩
      | ret v =>
        obtain ⟨hv, Δ, hΔ, hgΔ⟩ := OutOK.ret_iff.1 ho
        exact OkM.pure ⟨hf2, OutOK.ret hv (hrr Δ hΔ) hgΔ⟩
      | goto l =>
        obtain ⟨Δ, hΔ, -⟩ := ho
        rw [hng] at hΔ
        cases hΔ

/-- A block (§6.8.2), entered at its start or by a jump to a label inside
it: its objects are allocated (§6.2.4p6), and their lifetime ends when it
is left, whichever way. -/
theorem sound_block (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {fuel : Nat} {tgt : Option Label}
    {env : Env} {decls : List (Ident × CType)} {body : Stmt} {m : Mem} {Γ : Scope} {ret : Ty}
    {vs : List Var} {ob : Out} {vs' : Scope} (hg : Good ctx funs Θ N m Γ env)
    (hvs : declVars ctx.dm ctx.tenv false decls = .ok vs) {s0 : Stmt} {Γ0 : Scope}
    (hbody : ∀ (Θ1 : Typing) env1 m1, Θ1.adr = none → Good ctx funs Θ1 N m1 (moveVars Γ0 s0 vs ++ Γ) env1 →
      OkM (execStmt ctx env1 fuel body tgt m1) (StmtPost ctx funs G Θ1 N env1 m1 ret ob)) :
    OkM (execStmt ctx env (fuel + 1) (.block decls body) tgt m)
      (StmtPost ctx funs G Θ N env m ret (ob.pop decls.length vs')) := by
  nogoto
  refine OkM.abind (allocObjects_spec hpos hptr hvs hg.1 hg.bound hg.3) ?_
  rintro ⟨env1, ids1⟩ m1 ⟨Θ1, news, hΘ1, hr, hnl, hv1, hle1, hsame1, hlim1, hids, henv, hcnt1, hop1, hfn1,
    hadr1, hhd1⟩
  dsimp only at hr hv1 hids henv ⊢
  subst hr
  have hfm1 : FunMem ctx funs m1 :=
    hg.2.frame (Frame.of_same (Θ := Θ) (n := N) hle1 hsame1 hlim1 hhd1)
  have hb := hg.bound
  have hown1 : ∀ i ∈ ids (news ++ env), N ≤ i := fun i hi => by
    rcases henv i hi with h | h
    · exact hg.own i h
    · omega
  -- the types of the new objects
  have hv1' : Vars ctx.dm ctx.tenv Θ1 N m1 (vs ++ Γ) (news ++ (env ++ ctx.globals)) := by
    rw [← List.append_assoc]; exact hv1
  have hdis := Vars.disjoint hv1'
  have hnewge : ∀ i ∈ ids news, m.allocs.length ≤ i := fun i hi =>
    (henv i (by rw [ids_append]; exact List.mem_append_left _ hi)).resolve_left fun h =>
      hdis i hi (by rw [ids_append]; exact List.mem_append_left _ h)
  obtain ⟨hvsf, -⟩ := declVars_block hvs
  have hvlen : vs.length = news.length := by
    have h1 := Vars.len hv1'
    have h2 := Vars.len hg.1
    simp only [List.length_append] at h1 h2
    omega
  have hplainv : ∀ v ∈ vs, v.mv = none ∧ v.adr = none ∧ v.tgt = none ∧ v.init = false ∧ (v.agg = none → v.ro = false) := by
    intro v hv
    rw [hvsf] at hv
    obtain ⟨x, t, rfl⟩ := freshVars_form hv
    unfold freshVar
    split
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨ms, ns, cs, kind, hmove⟩ : ∃ ms ns cs kind, moveVars Γ0 s0 vs = vs.map (Var.move ms ns cs kind) := ⟨_, _, _, _, rfl⟩
  obtain ⟨Θ2, hΘ2, hcnt2, hop2, hfn2, hadr2, hv2⟩ := hv1'.moveAll ms ns cs kind hvlen
    (fun v hv => ⟨(hplainv v hv).1, (hplainv v hv).2.1, (hplainv v hv).2.2.1⟩) (fun i hi => Nat.le_trans hb (hnewge i hi))
    (fun v hv h1 h2 => by rw [(hplainv v hv).2.2.2.2 h1] at h2; cases h2)
  have hold2 : ∀ i, i < m.allocs.length → Θ2 i = Θ i := fun i hi =>
    (hΘ2 i fun h => absurd hi (Nat.not_lt_of_le (hnewge i h))).trans (hΘ1 i hi)
  have hlt : ∀ i ∈ ids (env ++ ctx.globals), i < m.allocs.length := hg.1.ids_lt
  have hmvs1 : MvsOK ctx.dm ctx.tenv Θ N m1 Γ (env ++ ctx.globals) :=
    hg.mvs.pres (.refl _) (fun i _ hi => hsame1 i hi) (fun i hi => Pres.of_eq (hsame1 i (Nat.lt_of_lt_of_le hi hb))) hg.1
  have hmvs2 : MvsOK ctx.dm ctx.tenv Θ2 N m1 (vs.map (Var.move ms ns cs kind) ++ Γ) (news ++ (env ++ ctx.globals)) :=
    hmvs1.enter (Vars.len hg.1) (fun i hi => hold2 i (Nat.lt_of_lt_of_le hi hb))
      (hcnt2.trans hcnt1) (hop2.trans hop1) (fun i hi => hold2 i (hlt i hi)) (fun i hi => Nat.le_trans hb (hnewge i hi))
      fun w hw => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        obtain ⟨a1, -, -, a4, -⟩ := hplainv v hv
        rcases v.move_cases ms ns cs kind with e | ⟨q, U, _, hl, -, -, -, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
        · exact ⟨a4, fun h => absurd a1 h⟩
        · exact ⟨a4, fun _ => ⟨q, U, hl⟩⟩
        · exact ⟨a4, fun h => absurd a1 h⟩
  refine OkM.bind (hbody Θ2 _ _ (hadr2.trans (hadr1.trans ha))
    (by
      rw [hmove]
      exact ⟨by rw [List.append_assoc]; exact hv2, hfm1, by rw [hlim1]; exact hg.3, hown1, Nat.le_trans hb hle1, hg.glob,
        fun x U p h => hg.fnp x U p (hfn1 ▸ hfn2 ▸ h),
        fun _ _ h => (by rw [hadr2, hadr1, ha] at h; cases h), by rw [List.append_assoc]; exact hmvs2⟩)) ?_
  rintro out m2 ⟨hf2, ho⟩
  refine OkM.eq_abind (killAll_eq ids1 m2) ?_
  refine OkM.pure ?_
  obtain ⟨hk1, hk2⟩ := killAll_allocs ids1 m2
  have hnew : ∀ i ∈ ids1, m.allocs.length ≤ i := fun i hi => (hids i hi).resolve_left (by simp)
  have hold : ∀ j, j < m.allocs.length →
      (ids1.foldl Mem.kill m2).allocs[j]? = m2.allocs[j]? := fun j hj =>
    hk2 j fun hi => by have := hnew j hi; omega
  have hfr : FrameS ctx.dm ctx.tenv Θ N m (ids1.foldl Mem.kill m2) :=
    (FrameS.around hf2 hle1 hsame1 hlim1 hk1 hold (Mem.foldl_kill_limit m2 ids1) hb hhd1
      (Hid.killAll ids1)).retype
      (fun i hi => (hold2 i hi).symm) hb
  have hpop : ∀ Δ, Good ctx funs Θ2 N m2 Δ (news ++ env) →
      Good ctx funs Θ N (ids1.foldl Mem.kill m2) (Scope.prune (Δ.drop decls.length) (Δ.length - decls.length)) env :=
    fun Δ hgΔ => by
    have hgv : Vars ctx.dm ctx.tenv Θ2 N m2 Δ (news ++ (env ++ ctx.globals)) := by
      rw [← List.append_assoc]; exact hgΔ.1
    have hd : Vars ctx.dm ctx.tenv Θ2 N m2 (Δ.drop decls.length) (env ++ ctx.globals) := by
      rw [← hnl]
      exact Vars.drop (news := news) hgv
    have hdlen : Δ.length - decls.length = (env ++ ctx.globals).length := by
      have := Vars.len hgv
      simp only [List.length_append] at this ⊢
      omega
    have hd' := (hd.of_eq (fun i hi => hold i (hlt i hi))
      fun i hi => hold i (Nat.lt_of_lt_of_le hi hb)).retype (fun i hi => (hold2 i (hlt i hi)).symm)
      (fun i hi => (hold2 i (Nat.lt_of_lt_of_le hi hb)).symm) (fun c => congrFun (hcnt2.trans hcnt1).symm c)
      (hop2.trans hop1).symm (hfn2.trans hfn1).symm (hadr2.trans hadr1).symm
    have hm0 : MvsOK ctx.dm ctx.tenv Θ2 N m2 Δ (news ++ (env ++ ctx.globals)) := by
      rw [← List.append_assoc]; exact hgΔ.mvs
    have hm1 := hm0.leave (Θ' := Θ) (Vars.len hgv) (fun i hi => (hold2 i (Nat.lt_of_lt_of_le hi hb)).symm)
      (hcnt2.trans hcnt1).symm (hop2.trans hop1).symm fun i hi => (hold2 i (hlt i hi)).symm
    rw [hnl] at hm1
    have hd2 : Vars ctx.dm ctx.tenv Θ N m2 (Δ.drop decls.length) (env ++ ctx.globals) :=
      hd.retype (fun i hi => (hold2 i (hlt i hi)).symm)
      (fun i hi => (hold2 i (Nat.lt_of_lt_of_le hi hb)).symm) (fun c => congrFun (hcnt2.trans hcnt1).symm c)
      (hop2.trans hop1).symm (hfn2.trans hfn1).symm (hadr2.trans hadr1).symm
    rw [hdlen]
    refine hg.frameS ha hfr (hd'.mapMv _) ((hm1.weaken (Le.refl _)).eq_mem (fun i hi => hold i (hlt i hi))
      fun i hi => hold i (Nat.lt_of_lt_of_le hi hb))
  refine ⟨hfr, ?_⟩
  cases out with
  | normal =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact OutOK.normal (by simp [Out.pop, hΔ]) (hpop Δ hgΔ)
  | brk =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact OutOK.brk (by simp [Out.pop, hΔ]) (hpop Δ hgΔ)
  | cont =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact OutOK.cont (by simp [Out.pop, hΔ]) (hpop Δ hgΔ)
  | ret v =>
    obtain ⟨hv, Δ, hΔ, hgΔ⟩ := OutOK.ret_iff.1 ho
    exact OutOK.ret hv (List.mem_map.2 ⟨Δ, hΔ, rfl⟩) (hpop Δ hgΔ)
  | goto l =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact OutOK.goto (List.mem_map.2 ⟨(l, Δ), hΔ, rfl⟩) (hpop Δ hgΔ)

theorem headOk_le {Γ Γ0 : Scope} {u : Unit} (h : headOk Γ Γ0 = .ok u) : Le Γ Γ0 := by
  unfold headOk at h
  split at h
  · rename_i hc
    rcases hc with rfl | hc
    · exact .refl _
    · exact le_spec hc
  · cases h

/-- The check of a `while` loop from the scope `Γ` its controlling expression is evaluated in
each time (`Scope.loopHead`). -/
def whileAt (ctx : Ctx Stmt) (funs : List FunDef) (G : Scope) (dev : Nat → Nat → Bool) (outs : Sig)
    (ret : Ty) (P : List (Ident × Scope)) (Γ : Scope) (c : Expr) (body : Stmt) : Except String Out := do
  let rc ← chkRv ctx.dm ctx.tenv funs G dev outs Γ c
  if rc.1.isInt then do
    let ob ← chkStmt ctx.dm ctx.tenv funs G dev outs ret P rc.2 body
    Flow.back Γ ob.norm
    Flow.back Γ ob.cont
    .ok { norm := ← Flow.meet (some rc.2) ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
  else .error "controlling expression of the wrong type"

theorem chk_while {ret : Ty} {P : List (Ident × Scope)} {Γ : Scope} {c : Expr} {body : Stmt} {o : Out}
    (h : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ (.while c body) = .ok o) :
    (∃ Γh, Le Γh Γ ∧ whileAt ctx funs G dev outs ret P Γh c body = .ok o) ∨ (namedFree body = true ∧
      follow ctx.dm ctx.tenv funs G dev outs (fun Δ => chkStmt ctx.dm ctx.tenv funs G dev outs ret [] Δ body)
        c none unrollMax Γ = .ok o) := by
  simp only [chkStmt] at h
  split at h
  · rename_i hnf
    split at h
    · rename_i o' hf
      cases h
      exact .inr ⟨(Bool.and_eq_true _ _ ▸ hnf).1, hf⟩
    · obtain ⟨_, hh, h⟩ := exc_bind h
      exact .inl ⟨_, headOk_le hh, h⟩
  · obtain ⟨_, hh, h⟩ := exc_bind h
    exact .inl ⟨_, headOk_le hh, h⟩

/-- The check of a `do` loop from the scope its body starts in each time. -/
def doWhileAt (ctx : Ctx Stmt) (funs : List FunDef) (G : Scope) (dev : Nat → Nat → Bool) (outs : Sig)
    (ret : Ty) (P : List (Ident × Scope)) (Γ : Scope) (body : Stmt) (c : Expr) : Except String Out := do
  let ob ← chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ body
  match ← Flow.meet ob.norm ob.cont with
  | none => .ok { norm := ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
  | some Γk => do
    let rc ← chkRv ctx.dm ctx.tenv funs G dev outs Γk c
    if rc.1.isInt then do
      Flow.back Γ (some rc.2)
      .ok { norm := ← Flow.meet (some rc.2) ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
    else .error "controlling expression of the wrong type"

theorem chk_doWhile {ret : Ty} {P : List (Ident × Scope)} {Γ : Scope} {c : Expr} {body : Stmt} {o : Out}
    (h : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ (.doWhile body c) = .ok o) :
    ∃ Γh, Le Γh Γ ∧ doWhileAt ctx funs G dev outs ret P Γh body c = .ok o := by
  simp only [chkStmt] at h
  obtain ⟨_, hh, h⟩ := exc_bind h
  exact ⟨_, headOk_le hh, h⟩

/-- The check of a `for` loop from the scope its controlling expression is evaluated in each
time. -/
def forAt (ctx : Ctx Stmt) (funs : List FunDef) (G : Scope) (dev : Nat → Nat → Bool) (outs : Sig)
    (ret : Ty) (P : List (Ident × Scope)) (Γ : Scope) (cond step : Option Expr) (body : Stmt) : Except String Out := do
  let Γc ← chkCond ctx.dm ctx.tenv funs G dev outs Γ cond
  let ob ← chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γc body
  let f ← Flow.meet ob.norm ob.cont
  chkStep ctx.dm ctx.tenv funs G dev outs Γ step f
  match cond with
  | some _ => .ok { norm := ← Flow.meet (some Γc) ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
  | none => .ok { norm := ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }

theorem chk_for {ret : Ty} {P : List (Ident × Scope)} {Γ : Scope} {cond step : Option Expr} {body : Stmt} {o : Out}
    (h : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ (.for cond step body) = .ok o) :
    (∃ Γh, Le Γh Γ ∧ forAt ctx funs G dev outs ret P Γh cond step body = .ok o) ∨ (namedFree body = true ∧
      ∃ c, cond = some c ∧
      follow ctx.dm ctx.tenv funs G dev outs (fun Δ => chkStmt ctx.dm ctx.tenv funs G dev outs ret [] Δ body)
        c step unrollMax Γ = .ok o) := by
  simp only [chkStmt] at h
  split at h
  · rename_i c
    split at h
    · rename_i hnf
      split at h
      · rename_i o' hf
        cases h
        exact .inr ⟨(Bool.and_eq_true _ _ ▸ hnf).1, c, rfl, hf⟩
      · obtain ⟨_, hh, h⟩ := exc_bind h
        exact .inl ⟨_, headOk_le hh, h⟩
    · obtain ⟨_, hh, h⟩ := exc_bind h
      exact .inl ⟨_, headOk_le hh, h⟩
  · obtain ⟨_, hh, h⟩ := exc_bind h
    exact .inl ⟨_, headOk_le hh, h⟩

/-- A `while` loop after its body (§6.8.5.1): the body left by completing
or by `continue` goes back to the loop (`Flow.back`), by `break` past it;
the body entered from the start or by a jump to one of its labels. -/
theorem sound_while_rest {fuel : Nat} {env : Env}
    {c : Expr} {body : Stmt} {m m1 : Mem} {Γ : Scope} {ret : Ty}
    {ob : Out} {n : Flow} {tgt : Option Label}
    (hrec : ∀ m2, Good ctx funs Θ N m2 Γ env → OkM (execStmt ctx env fuel (.while c body) none m2)
      (StmtPost ctx funs G Θ N env m2 ret { norm := n, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }))
    (hback : ∀ Δ, (ob.norm = some Δ ∨ ob.cont = some Δ) → Le Γ Δ)
    (hbrk : ∀ Δ, ob.brk = some Δ → ∃ M, n = some M ∧ Le M Δ)
    (hf1 : FrameS ctx.dm ctx.tenv Θ N m m1)
    (hb : OkM (execStmt ctx env fuel body tgt m1) (StmtPost ctx funs G Θ N env m1 ret ob)) :
    OkM ((do
      let o ← execStmt ctx env fuel body tgt
      match o with
      | .normal | .cont => execStmt ctx env fuel (.while c body) none
      | .brk => pure .normal
      | o => pure o : M Outcome) m1)
      (StmtPost ctx funs G Θ N env m ret { norm := n, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }) := by
  refine OkM.bind hb ?_
  rintro out m2 ⟨hf2, ho⟩
  have hloop : ∀ Δ, Good ctx funs Θ N m2 Δ env → Le Γ Δ →
      OkM (execStmt ctx env fuel (.while c body) none m2)
        (StmtPost ctx funs G Θ N env m ret { norm := n, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }) :=
    fun Δ hgΔ hl => (hrec _ (hgΔ.weaken hl)).mono fun out' m3 h =>
      ⟨(hf1.trans hf2).trans h.1, h.2⟩
  cases out with
  | normal =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact hloop Δ hgΔ (hback Δ (.inl hΔ))
  | cont =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact hloop Δ hgΔ (hback Δ (.inr hΔ))
  | brk =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    obtain ⟨M, hM, hl⟩ := hbrk Δ hΔ
    exact OkM.pure ⟨hf1.trans hf2, OutOK.normal hM (hgΔ.weaken hl)⟩
  | ret v => exact OkM.pure ⟨hf1.trans hf2, ho.mono nofun nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, h, Le.refl _⟩)⟩
  | goto l => exact OkM.pure ⟨hf1.trans hf2, ho.mono nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, h, Le.refl _⟩) nofun⟩

/-- A `do` loop after its body (§6.8.5.2): the controlling expression is
evaluated where the body completes or continues. -/
theorem sound_doWhile_rest {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env}
    {c : Expr} {body : Stmt} {m m1 : Mem} {P : List (Ident × Scope)} {Γ : Scope} {ret : Ty}
    {o ob : Out} {tgt : Option Label}
    (hc0 : doWhileAt ctx funs G dev outs ret P Γ body c = .ok o)
    (hrec : ∀ m2, Good ctx funs Θ N m2 Γ env → OkM (execStmt ctx env fuel (.doWhile body c) none m2)
      (StmtPost ctx funs G Θ N env m2 ret o))
    (hcb : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ body = .ok ob)
    (hf1 : FrameS ctx.dm ctx.tenv Θ N m m1)
    (hb : OkM (execStmt ctx env fuel body tgt m1) (StmtPost ctx funs G Θ N env m1 ret ob)) :
    OkM ((do
      let o ← execStmt ctx env fuel body tgt
      match o with
      | .normal | .cont => do
        let v ← evalRv ctx env fuel c
        let b ← act (truth v)
        if b then execStmt ctx env fuel (.doWhile body c) none else pure .normal
      | .brk => pure .normal
      | o => pure o : M Outcome) m1) (StmtPost ctx funs G Θ N env m ret o) := by
  have hc := hc0
  unfold doWhileAt at hc
  obtain ⟨ob', hb', hc⟩ := exc_bind hc
  rw [hcb] at hb'
  cases hb'
  obtain ⟨f, hf, hc⟩ := exc_bind hc
  refine OkM.bind hb ?_
  rintro out m2 ⟨hf2, ho⟩
  have hf12 := hf1.trans hf2
  have hgo : ∀ l Δ, (l, Δ) ∈ ob.gotos → (l, Δ) ∈ o.gotos := by
    intro l Δ h
    cases f with
    | none =>
      dsimp only at hc
      cases hc
      exact h
    | some Γk =>
      dsimp only at hc
      obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · obtain ⟨_, hbk, hc⟩ := exc_bind hc
        obtain ⟨n, hn, hc⟩ := exc_bind hc
        cases hc
        exact h
      · cases hc
  have hrs : ∀ Δ, Δ ∈ ob.rets → Δ ∈ o.rets := by
    intro Δ h
    cases f with
    | none =>
      dsimp only at hc
      cases hc
      exact h
    | some Γk =>
      dsimp only at hc
      obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · obtain ⟨_, hbk, hc⟩ := exc_bind hc
        obtain ⟨n, hn, hc⟩ := exc_bind hc
        cases hc
        exact h
      · cases hc
  have hnext : ∀ Δ, (ob.norm = some Δ ∨ ob.cont = some Δ) → Good ctx funs Θ N m2 Δ env →
      OkM ((do
        let v ← evalRv ctx env fuel c
        let b ← act (truth v)
        if b then execStmt ctx env fuel (.doWhile body c) none else pure .normal : M Outcome) m2)
        (StmtPost ctx funs G Θ N env m ret o) := by
    intro Δ hΔ hgΔ
    obtain ⟨M, hM, hl⟩ : ∃ M, f = some M ∧ Le M Δ := by
      rcases hΔ with h | h
      · exact (flow_meet hf).1 Δ h
      · exact (flow_meet hf).2 Δ h
    subst hM
    dsimp only at hc
    obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i hi
      obtain ⟨_, hbk, hc⟩ := exc_bind hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      cases hc
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ (hgΔ.weaken hl) hrc) ?_
      rintro v m3 ⟨hv, hg3, hf3⟩
      obtain ⟨k1, x, rfl⟩ := hv.int hi
      refine OkM.eq_abind (truth_int k1 x m3) ?_
      cases hx : (x != 0)
      · obtain ⟨M', hM', hl'⟩ := (flow_meet hn).1 Γc rfl
        exact OkM.pure ⟨hf12.trans hf3.toS, OutOK.normal hM' (hg3.weaken hl')⟩
      · exact (hrec _ (hg3.weaken (flow_back hbk Γc rfl))).mono
          fun out' m4 h => ⟨(hf12.trans hf3.toS).trans h.1, h.2⟩
    · cases hc
  cases out with
  | normal =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact hnext Δ (.inl hΔ) hgΔ
  | cont =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact hnext Δ (.inr hΔ) hgΔ
  | brk =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    cases f with
    | none =>
      dsimp only at hc
      cases hc
      exact OkM.pure ⟨hf12, OutOK.normal hΔ hgΔ⟩
    | some Γk =>
      dsimp only at hc
      obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
      dsimp only at hc
      split at hc
      · obtain ⟨_, hbk, hc⟩ := exc_bind hc
        obtain ⟨n, hn, hc⟩ := exc_bind hc
        cases hc
        obtain ⟨M', hM', hl'⟩ := (flow_meet hn).2 Δ hΔ
        exact OkM.pure ⟨hf12, OutOK.normal hM' (hgΔ.weaken hl')⟩
      · cases hc
  | ret v => exact OkM.pure ⟨hf12, ho.mono nofun nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, hrs _ h, Le.refl _⟩)⟩
  | goto l => exact OkM.pure ⟨hf12, ho.mono nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, hgo _ _ h, Le.refl _⟩) nofun⟩

/-- A `for` loop after its body (§6.8.5.3): the third expression is
evaluated where the body completes or continues, then the loop again. -/
theorem sound_for_rest {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) {env : Env}
    {cond step : Option Expr} {body : Stmt} {m m1 : Mem} {P : List (Ident × Scope)}
    {Γ Γc : Scope} {ret : Ty} {o ob : Out} {tgt : Option Label}
    (hc0 : forAt ctx funs G dev outs ret P Γ cond step body = .ok o)
    (hrec : ∀ m2, Good ctx funs Θ N m2 Γ env → OkM (execStmt ctx env fuel (.for cond step body) none m2)
      (StmtPost ctx funs G Θ N env m2 ret o))
    (hΓc : chkCond ctx.dm ctx.tenv funs G dev outs Γ cond = .ok Γc)
    (hcb : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γc body = .ok ob)
    (hf1 : FrameS ctx.dm ctx.tenv Θ N m m1)
    (hb : OkM (execStmt ctx env fuel body tgt m1) (StmtPost ctx funs G Θ N env m1 ret ob)) :
    OkM ((do
      let o ← execStmt ctx env fuel body tgt
      match o with
      | .normal | .cont =>
        match step with
        | some e => do
          let _ ← evalRv ctx env fuel e
          execStmt ctx env fuel (.for cond step body) none
        | none => execStmt ctx env fuel (.for cond step body) none
      | .brk => pure .normal
      | o => pure o : M Outcome) m1) (StmtPost ctx funs G Θ N env m ret o) := by
  have hc := hc0
  unfold forAt at hc
  obtain ⟨Γc', hΓc', hc⟩ := exc_bind hc
  rw [hΓc] at hΓc'
  cases hΓc'
  obtain ⟨ob', hb', hc⟩ := exc_bind hc
  rw [hcb] at hb'
  cases hb'
  obtain ⟨f, hf, hc⟩ := exc_bind hc
  obtain ⟨_, hstep, hc⟩ := exc_bind hc
  have hbrk : ∀ Δ, ob.brk = some Δ → ∃ M, o.norm = some M ∧ Le M Δ := by
    intro Δ hΔ
    cases cond with
    | none =>
      dsimp only at hc
      cases hc
      exact ⟨Δ, hΔ, Le.refl _⟩
    | some c =>
      dsimp only at hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      cases hc
      exact (flow_meet hn).2 Δ hΔ
  have hgo : ∀ l Δ, (l, Δ) ∈ ob.gotos → (l, Δ) ∈ o.gotos := by
    intro l Δ h
    cases cond with
    | none =>
      dsimp only at hc
      cases hc
      exact h
    | some c =>
      dsimp only at hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      cases hc
      exact h
  have hrs : ∀ Δ, Δ ∈ ob.rets → Δ ∈ o.rets := by
    intro Δ h
    cases cond with
    | none =>
      dsimp only at hc
      cases hc
      exact h
    | some c =>
      dsimp only at hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      cases hc
      exact h
  refine OkM.bind hb ?_
  rintro out m2 ⟨hf2, ho⟩
  have hnext : ∀ Δ, (ob.norm = some Δ ∨ ob.cont = some Δ) → Good ctx funs Θ N m2 Δ env →
      OkM ((match (generalizing := false) step with
        | some e => do
          let _ ← evalRv ctx env fuel e
          execStmt ctx env fuel (.for cond step body) none
        | none => execStmt ctx env fuel (.for cond step body) none : M Outcome) m2)
        (StmtPost ctx funs G Θ N env m ret o) := by
    intro Δ hΔ hgΔ
    obtain ⟨M, hM, hl⟩ : ∃ M, f = some M ∧ Le M Δ := by
      rcases hΔ with h | h
      · exact (flow_meet hf).1 Δ h
      · exact (flow_meet hf).2 Δ h
    subst hM
    have hloop : ∀ m3 Δ', Good ctx funs Θ N m3 Δ' env → Le Γ Δ' → FrameS ctx.dm ctx.tenv Θ N m2 m3 →
        OkM (execStmt ctx env fuel (.for cond step body) none m3)
          (StmtPost ctx funs G Θ N env m ret o) := fun m3 Δ' hg3 hl3 hf3 =>
      (hrec _ (hg3.weaken hl3)).mono fun out' m4 h =>
        ⟨((hf1.trans hf2).trans hf3).trans h.1, h.2⟩
    cases step with
    | none =>
      simp only [chkStep] at hstep
      exact hloop m2 M (hgΔ.weaken hl) (flow_back hstep M rfl) (FrameS.refl _ _ _)
    | some st =>
      simp only [chkStep] at hstep
      obtain ⟨⟨τs, Γs⟩, hrs, hstep⟩ := exc_bind hstep
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ (hgΔ.weaken hl) hrs) ?_
      rintro v m3 ⟨-, hg3, hf3⟩
      exact hloop m3 Γs hg3 (flow_back hstep Γs rfl) hf3.toS
  cases out with
  | normal =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact hnext Δ (.inl hΔ) hgΔ
  | cont =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    exact hnext Δ (.inr hΔ) hgΔ
  | brk =>
    obtain ⟨Δ, hΔ, hgΔ⟩ := ho
    obtain ⟨M, hM, hl⟩ := hbrk Δ hΔ
    exact OkM.pure ⟨hf1.trans hf2, OutOK.normal hM (hgΔ.weaken hl)⟩
  | ret v => exact OkM.pure ⟨hf1.trans hf2, ho.mono nofun nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, hrs _ h, Le.refl _⟩)⟩
  | goto l => exact OkM.pure ⟨hf1.trans hf2, ho.mono nofun nofun nofun
      (fun _ _ Δ h => ⟨Δ, hgo _ _ h, Le.refl _⟩) nofun⟩

/-- The iterations of a `while` loop, from the scope each starts in (`whileAt`). -/
theorem sound_while (ha : Θ.adr = none) {lim : Nat} (ihs : ∀ f, f ≤ lim → SoundAll ctx funs G dev outs f) {env : Env}
    {c : Expr} {body : Stmt} {P : List (Ident × Scope)} {Γ : Scope} {ret : Ty} {o : Out}
    (hc0 : whileAt ctx funs G dev outs ret P Γ c body = .ok o) :
    ∀ fuel, fuel ≤ lim + 1 → ∀ m, Good ctx funs Θ N m Γ env →
      OkM (execStmt ctx env fuel (.while c body) none m) (StmtPost ctx funs G Θ N env m ret o)
  | 0, _, _, _ => OkM.fuel
  | fuel + 1, hf, m, hg => by
    have ih := ihs fuel (by omega)
    have hc := hc0
    unfold whileAt at hc
    obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i hi
      obtain ⟨ob, hb, hc⟩ := exc_bind hc
      obtain ⟨_, hbn, hc⟩ := exc_bind hc
      obtain ⟨_, hbc, hc⟩ := exc_bind hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      cases hc
      nogoto
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hrc) ?_
      rintro v m1 ⟨hv, hg1, hf1⟩
      obtain ⟨k1, x, rfl⟩ := hv.int hi
      refine OkM.eq_abind (truth_int k1 x m1) ?_
      cases hx : (x != 0)
      · obtain ⟨M, hM, hl⟩ := (flow_meet hn).1 Γc rfl
        exact OkM.pure ⟨hf1.toS, OutOK.normal hM (hg1.weaken hl)⟩
      · exact sound_while_rest (fun m2 hg2 => sound_while ha ihs hc0 fuel (by omega) m2 hg2) (fun Δ h => h.elim (flow_back hbn Δ) (flow_back hbc Δ))
          (flow_meet hn).2 hf1.toS (ih.stmt _ _ _ _ _ _ _ _ _ ha hg1 hb)
    · cases hc

/-- The iterations of a `do` loop (`doWhileAt`). -/
theorem sound_doWhile (ha : Θ.adr = none) {lim : Nat} (ihs : ∀ f, f ≤ lim → SoundAll ctx funs G dev outs f) {env : Env}
    {c : Expr} {body : Stmt} {P : List (Ident × Scope)} {Γ : Scope} {ret : Ty} {o : Out}
    (hc0 : doWhileAt ctx funs G dev outs ret P Γ body c = .ok o) :
    ∀ fuel, fuel ≤ lim + 1 → ∀ m, Good ctx funs Θ N m Γ env →
      OkM (execStmt ctx env fuel (.doWhile body c) none m) (StmtPost ctx funs G Θ N env m ret o)
  | 0, _, _, _ => OkM.fuel
  | fuel + 1, hf, m, hg => by
    have ih := ihs fuel (by omega)
    have hc := hc0
    unfold doWhileAt at hc
    obtain ⟨ob, hb, -⟩ := exc_bind hc
    nogoto
    exact sound_doWhile_rest ih hc0 (fun m2 hg2 => sound_doWhile ha ihs hc0 fuel (by omega) m2 hg2) hb (FrameS.refl _ _ _) (ih.stmt _ _ _ _ _ _ _ _ _ ha hg hb)

/-- The iterations of a `for` loop (`forAt`). -/
theorem sound_for (ha : Θ.adr = none) {lim : Nat} (ihs : ∀ f, f ≤ lim → SoundAll ctx funs G dev outs f) {env : Env}
    {cond step : Option Expr} {body : Stmt} {P : List (Ident × Scope)} {Γ : Scope} {ret : Ty} {o : Out}
    (hc0 : forAt ctx funs G dev outs ret P Γ cond step body = .ok o) :
    ∀ fuel, fuel ≤ lim + 1 → ∀ m, Good ctx funs Θ N m Γ env →
      OkM (execStmt ctx env fuel (.for cond step body) none m) (StmtPost ctx funs G Θ N env m ret o)
  | 0, _, _, _ => OkM.fuel
  | fuel + 1, hf, m, hg => by
    have ih := ihs fuel (by omega)
    have hc := hc0
    unfold forAt at hc
    obtain ⟨Γc, hΓc, hc⟩ := exc_bind hc
    obtain ⟨ob, hb, hc⟩ := exc_bind hc
    obtain ⟨f, hf, hc⟩ := exc_bind hc
    obtain ⟨_, hstep, hc⟩ := exc_bind hc
    have hexit : cond.isSome = true → ∃ M, o.norm = some M ∧ Le M Γc := by
      intro hs
      cases cond with
      | none => cases hs
      | some c =>
        dsimp only at hc
        obtain ⟨n, hn, hc⟩ := exc_bind hc
        cases hc
        exact (flow_meet hn).1 Γc rfl
    have rest : ∀ m1, Good ctx funs Θ N m1 Γc env → FrameS ctx.dm ctx.tenv Θ N m m1 → _ :=
      fun m1 hg1 hf1 => sound_for_rest (tgt := none) ih hc0 (fun m2 hg2 => sound_for ha ihs hc0 fuel (by omega) m2 hg2) hΓc hb hf1
        (ih.stmt _ _ _ _ _ _ _ _ _ ha hg1 hb)
    nogoto
    cases cond with
    | none =>
      simp only [chkCond] at hΓc
      cases hΓc
      exact rest m hg (FrameS.refl _ _ _)
    | some c =>
      simp only [chkCond] at hΓc
      obtain ⟨⟨τc, Γc'⟩, hrc, hΓc'⟩ := exc_bind hΓc
      dsimp only at hΓc'
      split at hΓc'
      · rename_i hi
        cases hΓc'
        refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hrc) ?_
        rintro v m1 ⟨hv, hg1, hf1⟩
        obtain ⟨k1, x, rfl⟩ := hv.int hi
        refine OkM.eq_abind (truth_int k1 x m1) ?_
        cases hx : (x != 0)
        · obtain ⟨M, hM, hl⟩ := hexit rfl
          exact OkM.pure ⟨hf1.toS, OutOK.normal hM (hg1.weaken hl)⟩
        · exact rest m1 hg1 hf1.toS
      · cases hΓc'

theorem sound_stmt (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) (hG : G.length = ctx.globals.length)
    {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f)
    (env : Env) (s : Stmt) (m : Mem) (P : List (Ident × Scope)) (Γ : Scope) (ret : Ty) (o : Out)
    (hg : Good ctx funs Θ N m Γ env) (hc : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s = .ok o) :
    OkM (execStmt ctx env (fuel + 1) s none m) (StmtPost ctx funs G Θ N env m ret o) := by
  cases s with
  | skip =>
    simp only [chkStmt] at hc
    cases hc
    nogoto
    exact OkM.pure ⟨FrameS.refl _ _ _, OutOK.normal rfl hg⟩
  | expr e =>
    simp only [chkStmt] at hc
    split at hc
    · -- an object of pointer type of the function assigned (§6.5.16.1)
      rename_i x q U rhs hps
      obtain rfl : e = .assign (.pointer q U) (.var x) rhs := by
        unfold ptrSet at hps
        split at hps <;> cases hps
        rfl
      split at hc
      · -- a pointer that moves (`mvSet`)
        rename_i Δ hmv
        cases hc
        nogoto
        refine OkM.bind (mvSet_ok hpos hptr hg ha hmv fuel) ?_
        rintro v m1 ⟨hg1, hf1⟩
        exact OkM.pure ⟨hf1, OutOK.normal rfl hg1⟩
      split at hc
      · -- the address of an object of the function deeper in the scope
        -- (`ownAt`): the pointer holds it, and the scope records which
        -- object it points to (`Scope.point`)
        rename_i yk hoa
        cases hc
        obtain ⟨y, k⟩ := yk
        obtain ⟨v, i, hv, hi, hki, hGk, hagg, hro, hcnt, hout, hwf, hrc⟩ := ownAt_cases hoa
        nogoto
        -- the address the right operand gives, which the scope knows
        obtain ⟨a, hrev, hlt, hev⟩ : ∃ a, (env ++ ctx.globals).reverse[k]? = some (y, a) ∧
            a.addr < 2 ^ (8 * ctx.dm.sizeofPointer) ∧
            ∀ F, OkM (evalRv ctx env F rhs m) (fun u m1 => u = .ptr a ∧ m1 = m) := by
          rcases hrc with ⟨w, hw, hk, hty, hnp, hfz, hr⟩ |
              ⟨r, w, q', U', rfl, hw, htg, hwi, hwo, hwa⟩
          · have hnp' : isPtr w.ty = false := by rw [hty]; exact hnp
            obtain ⟨id, base, hl, -, hh⟩ := hg.1.find_root hw hnp' hfz
            obtain ⟨a', hl', hrev⟩ := hg.1.pos_lookup hk
            rw [hl] at hl'
            cases hl'
            rw [hty] at hh
            obtain ⟨s, al, hsz⟩ := hh.wf.size
            have hlt := holdsG_sub_addr_lt hh Sub.root hsz
            have haddr : ∀ F, OkM (evalRv ctx env F (.addrOf (.var y)) m)
                (fun u m1 => u = .ptr ⟨.alloc id, base⟩ ∧ m1 = m) := by
              intro F
              cases F with
              | zero => exact OkM.fuel
              | succ F =>
                refine OkM.bind (evalLv_var hl F m) ?_
                rintro _ _ ⟨rfl, rfl⟩
                exact OkM.pure ⟨rfl, rfl⟩
            refine ⟨_, hrev, by show base < _; omega, fun F => ?_⟩
            rcases hr with rfl | rfl
            · exact haddr F
            · cases F with
              | zero => exact OkM.fuel
              | succ F =>
                show OkM ((evalRv ctx env F (.addrOf (.var y)) >>= fun u =>
                  act (castVal ctx (.pointer q U) u)) m) _
                refine OkM.bind (haddr F) ?_
                rintro _ _ ⟨rfl, rfl⟩
                exact OkM.act (OkA.of_eq (castVal_ptr (p := ⟨.alloc id, base⟩) _ fun s al hU => by
                  simpa using holdsG_sub_aligned hh Sub.root hU) ⟨rfl, rfl⟩)
          · obtain ⟨idr, pr, tl, hlr, hsr, hatr, hsuf⟩ := hg.1.find_at hw
            obtain ⟨-, a, h5, hP⟩ := hatr hwi hwo y k htg
            obtain ⟨⟨-, hcell, -⟩, -⟩ := (Slot.ptr_iffg hwa).1 hsr
            have ⟨_, _, _, hlt⟩ := hP
            exact ⟨a, hsuf k _ h5, hlt, fun F => evalRv_ptrVar hptr hlr hcell hP q' U' F⟩
        have hvmv : v.mv = none := by
          obtain ⟨_, _, -, h, -⟩ := hg.1.find hv
          exact h.mv_none hagg (.inl (by rw [hcnt]; simp))
        have hgf := hg.forget x
        have hvf : (Γ.forget x).find x = some v := by
          obtain ⟨g, h⟩ := Scope.find_forget (x := x) hv
          rwa [Var.fact_none hvmv] at h
        have hif : (Γ.forget x).pos x = some i := (Scope.pos_forget _ _ _).trans hi
        obtain ⟨id, p, hl, hs, -, hm⟩ := hgf.1.point hvf ⟨i, hif, hki⟩ hrev ⟨q, U, hagg⟩
        have hel : Γ.length - G.length = env.length := by
          have := hg.1.length
          rw [List.length_append] at this
          omega
        have hfind0 := Scope.find_take_pos hv hi (by omega : G.length ≤ i)
        rw [hel] at hfind0
        obtain ⟨-, hin⟩ := hg.1.find_in hfind0
        have hown : N ≤ id := hg.own id (hin id p hl hs.prov)
        refine OkM.bind (P := fun _ m' => FrameS ctx.dm ctx.tenv Θ N m m' ∧
          Good ctx funs Θ N m' ((Γ.forget x).point x (y, k)) env) ?_ fun _ m' h =>
            OkM.pure ⟨h.1, OutOK.normal rfl h.2⟩
        cases fuel with
        | zero => exact OkM.fuel
        | succ F =>
          refine OkM.bind (evalLv_var hl F m) ?_
          rintro q0 m0 ⟨hq0, hm0⟩
          subst q0 m0
          refine OkM.bind (hev F) ?_
          rintro _ m0 ⟨rfl, hm0⟩
          subst m0
          obtain ⟨hty, hcell, -⟩ := (Slot.ptr_iff hagg hcnt hout hro hwf hvmv).1 hs
          have hisp : isPtr (Θ id) = true := by rw [hty]; simp [Var.ty, hagg, isPtr]
          have hobj : ∃ a, m.allocs[id]? = some a ∧ a.kind = .object := by
            obtain ⟨a, ha, -, -, hk, -⟩ := hcell
            exact ⟨a, ha, hk⟩
          obtain ⟨m', has, hcell', hP', hupd⟩ := assignVal_ptr hptr q U hcell hlt
          have hfr : FrameS ctx.dm ctx.tenv Θ N m m' := hupd.frameS hown hisp hobj
          have hslot : Slot ctx.dm ctx.tenv Θ N m' { v with init := false, tgt := some (y, k) } id p :=
            (Slot.ptr_iff (v := { v with init := false, tgt := some (y, k) }) hagg hcnt hout hro
              hwf hvmv).2 ⟨hty, hcell', nofun⟩
          exact OkM.act (OkA.of_eq has
            ⟨hfr, hgf.frameS ha hfr (hm m' hupd.2 (.inl hown) hslot hP') (by
              obtain ⟨p1, h1, h2⟩ := hgf.vars.pos_lookup hif
              rw [hl] at h1; cases h1
              refine hgf.mvs.other hgf.vars hupd hown hi h2 hs.prov fun j u hu => ?_
              obtain ⟨v1, h3, ⟨h4, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.point_entry hif hu
              · exact .inl ⟨h4, h3⟩
              · rw [Scope.pos_entry hif hvf] at h3; cases h3
                exact .inr ⟨rfl, .inl hvmv⟩)⟩)
      obtain ⟨Δ, hΔ, hc⟩ := exc_bind hc
      split at hc
      · rename_i w0 w hfind0 hfindΔ
        split at hc
        · rename_i hcond
          cases hc
          obtain ⟨hagg, hro, hcnt, hout, hwf⟩ := hcond
          have hel : Γ.length - G.length = env.length := by
            have := hg.1.length
            rw [List.length_append] at this
            omega
          rw [hel] at hfind0
          obtain ⟨hfindx0, -⟩ := hg.1.find_in hfind0
          obtain ⟨id0, p, hl, -, -, -⟩ := hg.1.find hfindx0
          nogoto
          refine OkM.bind (P := fun _ m' => FrameS ctx.dm ctx.tenv Θ N m m' ∧
            Good ctx funs Θ N m' ((Δ.forget x).assign x) env) ?_ fun _ m' h =>
              OkM.pure ⟨h.1, OutOK.normal rfl h.2⟩
          cases fuel with
          | zero => exact OkM.fuel
          | succ F =>
            refine OkM.bind (evalLv_var hl F m) ?_
            rintro q0 m0 ⟨hq0, hm0⟩
            subst q0 m0
            -- the right operand: a pointer the function holds, or the
            -- address of an object that outlives the function (`chkAddr`)
            have hrhs : OkM (evalRv ctx env F rhs m) (fun v m1 => ∃ qv, v = .ptr qv ∧
                PointeeN ctx.dm ctx.tenv Θ N m1 U q.const qv ∧ Good ctx funs Θ N m1 Δ env ∧
                Frame ctx.dm ctx.tenv Θ N m m1) := by
              unfold chkPtrSet at hΔ
              split at hΔ
              · rename_i hsrc
                cases hΔ
                exact (evalRv_ptrSrc hptr hg.1 rhs hsrc F).mono fun v m1 h => by
                  obtain ⟨qv, h1, h2, rfl⟩ := h
                  exact ⟨qv, h1, h2, hg, Frame.refl _ _ _⟩
              · split at hΔ
                · exact (sound_ptrCall hptr hG F (fun f hf => ihs f (by omega)) rhs env m Γ q U
                    Δ hg hΔ).mono fun v m1 h => by
                    obtain ⟨qv, h1, hsp, hgo, h3, h4⟩ := h
                    exact ⟨qv, h1, hsp.pointee h3 hG hgo, h3, h4⟩
                · exact (sound_addr hpos hptr hG F (fun f hf => ihs f (by omega)) rhs env m false
                    Γ q U Δ hg hΔ).mono fun v m1 h => by
                    obtain ⟨qv, h1, h2, h3, h4, -⟩ := h
                    exact ⟨qv, h1, .inr h2, h3, h4⟩
            refine OkM.bind hrhs ?_
            rintro v0 m1 ⟨qv, rfl, hPt, hg1, hf1⟩
            have hel1 : Δ.length - G.length = env.length := by
              have := hg1.1.length
              rw [List.length_append] at this
              omega
            rw [hel1] at hfindΔ
            obtain ⟨hfind, hin⟩ := hg1.1.find_in hfindΔ
            have hvmv : w.mv = none := by
              obtain ⟨_, _, -, h, -⟩ := hg1.1.find hfind
              exact h.mv_none hagg (.inl (by rw [hcnt]; simp))
            have hgf := hg1.forget x
            have hvf : (Δ.forget x).find x = some w := by
              obtain ⟨g, h⟩ := Scope.find_forget (x := x) hfind
              rwa [Var.fact_none hvmv] at h
            obtain ⟨id, p', hl', hs, -, hm⟩ := hgf.1.find hvf
            rw [hl] at hl'
            cases hl'
            have hown : N ≤ id := hg1.own id (hin id p hl hs.prov)
            obtain ⟨hty, hcell, -⟩ := (Slot.ptr_iff hagg hcnt hout hro hwf hvmv).1 hs
            have hisp : isPtr (Θ id) = true := by rw [hty]; simp [Var.ty, hagg, isPtr]
            have hobj : ∃ a, m1.allocs[id]? = some a ∧ a.kind = .object := by
              obtain ⟨a, ha, -, -, hk, -⟩ := hcell
              exact ⟨a, ha, hk⟩
            obtain ⟨m', has, hcell', hP', hupd⟩ := assignVal_ptr hptr q U hcell hPt.addr_lt
            have hfr : FrameS ctx.dm ctx.tenv Θ N m1 m' := hupd.frameS hown hisp hobj
            have hslot : Slot ctx.dm ctx.tenv Θ N m' { w with init := true } id p :=
              (Slot.ptr_iff (v := { w with init := true }) hagg hcnt hout hro hwf hvmv).2
                ⟨hty, hcell', fun _ => ⟨qv, hP', by
                  rw [show ({ w with init := true } : Var).ro = q.const from hro]
                  exact hPt.upd hupd.2 (.inl hown)⟩⟩
            exact OkM.act (OkA.of_eq has
              ⟨hf1.toS.trans hfr, hgf.frameS ha hfr ((hm m' hupd.2 (.inl hown)).1 hslot) (by
                obtain ⟨i, hi⟩ := Scope.find_pos hfind
                have hif : (Δ.forget x).pos x = some i := (Scope.pos_forget _ _ _).trans hi
                obtain ⟨p1, h1, h2⟩ := hgf.vars.pos_lookup hif
                rw [hl] at h1; cases h1
                refine hgf.mvs.other hgf.vars hupd hown hi h2 hs.prov fun j u hu => ?_
                obtain ⟨v1, h3, ⟨h4, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.assign_entry hif hu
                · exact .inl ⟨h4, h3⟩
                · rw [Scope.pos_entry hif hvf] at h3; cases h3
                  exact .inr ⟨rfl, .inl hvmv⟩)⟩)
        · cases hc
      · cases hc
    · obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
      cases hc
      nogoto
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
      rintro v m1 ⟨-, hg1, hf1⟩
      exact OkM.pure ⟨hf1.toS, OutOK.normal rfl hg1⟩
  | seq s1 s2 =>
    rcases chk_seq hc with ⟨k, x, e0, c, st, body, rfl, rfl, hnf, hlf⟩ | ⟨o1, h1, hr⟩
    · exact sound_loopFrom ha hpos hG ihs hg hnf hlf
    · exact sound_seq ha ih hg hc h1 hr
  | ite c s1 s2 =>
    have hc0 := hc
    simp only [chkStmt] at hc
    obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i hi
      obtain ⟨o1, h1, hc⟩ := exc_bind hc
      obtain ⟨o2, h2, hc⟩ := exc_bind hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      obtain ⟨b, hb, hc⟩ := exc_bind hc
      obtain ⟨cn, hcn, hcat⟩ := exc_bind hc
      refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret
        { norm := n, brk := b, cont := cn, gotos := o1.gotos ++ o2.gotos,
          labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }) ?_ (fun out m' hp => sound_catch ha ih hc0 hcat hp)
      refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hrc) ?_
      rintro v m1 ⟨hv, hg1, hf1⟩
      obtain ⟨k1, x, rfl⟩ := hv.int hi
      refine OkM.eq_abind (truth_int k1 x m1) ?_
      cases hx : (x != 0)
      · refine (ih.stmt _ _ _ _ _ _ _ _ _ ha hg1 h2).mono ?_
        rintro out m2 ⟨hf2, ho⟩
        exact ⟨hf1.toS.trans hf2, ho.mono (fun _ => (flow_meet hn).2) (fun _ => (flow_meet hb).2)
          (fun _ => (flow_meet hcn).2) (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)
          (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
      · refine (ih.stmt _ _ _ _ _ _ _ _ _ ha hg1 h1).mono ?_
        rintro out m2 ⟨hf2, ho⟩
        exact ⟨hf1.toS.trans hf2, ho.mono (fun _ => (flow_meet hn).1) (fun _ => (flow_meet hb).1)
          (fun _ => (flow_meet hcn).1) (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩)
          (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩)⟩
    · cases hc
  | «while» c body =>
    rcases chk_while hc with ⟨Γh, hle, hc0⟩ | ⟨-, hfo⟩
    case inr =>
      exact sound_follow (L := .while c body) ha hpos hptr ihs (fun f m o h => by nogoto; exact h) unrollMax (fuel + 1)
        (Nat.le_refl _) Γ m o hg hfo
    exact sound_while ha ihs hc0 (fuel + 1) (Nat.le_refl _) m (hg.weaken hle)
  | doWhile body c =>
    obtain ⟨Γh, hle, hc0⟩ := chk_doWhile hc
    exact sound_doWhile ha ihs hc0 (fuel + 1) (Nat.le_refl _) m (hg.weaken hle)
  | «for» cond step body =>
    rcases chk_for hc with ⟨Γh, hle, hc0⟩ | ⟨-, c, rfl, hfo⟩
    case inr =>
      exact sound_follow (L := .for (some c) step body) ha hpos hptr ihs (fun f m o h => by nogoto; exact h) unrollMax
        (fuel + 1) (Nat.le_refl _) Γ m o hg hfo
    exact sound_for ha ihs hc0 (fuel + 1) (Nat.le_refl _) m (hg.weaken hle)
  | «break» =>
    simp only [chkStmt] at hc
    cases hc
    nogoto
    exact OkM.pure ⟨FrameS.refl _ _ _, OutOK.brk rfl hg⟩
  | «continue» =>
    simp only [chkStmt] at hc
    cases hc
    nogoto
    exact OkM.pure ⟨FrameS.refl _ _ _, OutOK.cont rfl hg⟩
  | «return» e =>
    cases e with
    | none =>
      simp only [chkStmt] at hc
      split at hc
      · rename_i hv
        split at hc
        · rename_i hgo
          cases hc
          nogoto
          exact OkM.pure ⟨FrameS.refl _ _ _, OutOK.ret (v := none) hv (List.mem_singleton_self _) hg⟩
        · cases hc
      · cases hc
    | some e =>
      simp only [chkStmt] at hc
      split at hc
      · -- a pointer: null or to an object of static storage duration
        rename_i q U
        obtain ⟨Δ, hΔ, hc⟩ := exc_bind hc
        split at hc
        · rename_i hgo
          cases hc
          nogoto
          refine OkM.bind (sound_retPtr hpos hptr hG fuel ihs e env m Γ q U Δ hg hΔ hgo) ?_
          rintro v m1 ⟨hv, hg1, hf1⟩
          exact OkM.pure ⟨hf1.toS, OutOK.ret (v := some v) ⟨by simp, hv⟩
            (List.mem_singleton_self _) hg1⟩
        · cases hc
      · obtain ⟨⟨τ1, Γ1⟩, hr, hc⟩ := exc_bind hc
        dsimp only at hc
        split at hc
        · rename_i hcond
          split at hc
          · rename_i hgo
            cases hc
            obtain ⟨rfl, hne⟩ := hcond
            nogoto
            refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
            rintro v m1 ⟨hv, hg1, hf1⟩
            exact OkM.pure ⟨hf1.toS, OutOK.ret (v := some v) ⟨hne, hv⟩ (List.mem_singleton_self _)
              hg1⟩
          · cases hc
        · cases hc
  | block decls body =>
    simp only [chkStmt] at hc
    obtain ⟨vs, hvs, hc⟩ := exc_bind hc
    obtain ⟨ob, hb, hc⟩ := exc_bind hc
    cases hc
    exact sound_block ha hpos hptr hg hvs (s0 := body) (Γ0 := Γ) fun Θ1 env1 m1 ha1 hg1 => ih.stmt _ _ _ _ _ _ _ _ _ ha1 hg1 hb
  | labeled l s =>
    cases l with
    | named x =>
      have hc0 := hc
      simp only [chkStmt] at hc
      obtain ⟨e, he, hc⟩ := exc_bind hc
      obtain ⟨os, hos, hcat⟩ := exc_bind hc
      refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret { os with labs := (x, some e) :: os.labs })
        ?_ (fun out m' hp => sound_catch ha ih hc0 hcat hp)
      have h := ih.stmt _ _ _ _ _ _ _ _ _ ha (hg.weaken (entryOf_le he)) hos
      exact h
    | caseOf v =>
      simp only [chkStmt] at hc
      nogoto
      exact ih.stmt _ _ _ _ _ _ _ _ _ ha hg hc
    | defaultCase =>
      simp only [chkStmt] at hc
      nogoto
      exact ih.stmt _ _ _ _ _ _ _ _ _ ha hg hc
  | switch k0 e body =>
    simp only [chkStmt] at hc
    obtain ⟨⟨τ, Γe⟩, hr, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · rename_i k
      split at hc
      · rename_i hall
        obtain ⟨o1, hfold, hc⟩ := exc_bind hc
        obtain ⟨n, hn, hc⟩ := exc_bind hc
        cases hc
        obtain ⟨h0, hls⟩ := fold_join _ _ _ hfold
        nogoto
        refine OkM.bind (ih.rv _ _ _ _ _ _ _ _ hg hr) ?_
        rintro v m1 ⟨hv, hg1, hf1⟩
        obtain ⟨x, rfl⟩ := hv.elim_int
        obtain ⟨t, ht, hnone, hsome⟩ := switchTarget_int hall.1 x m1
        refine OkM.eq_abind ht ?_
        cases t with
        | none =>
          obtain ⟨M, hM, hl⟩ := h0.1 Γe (by rw [hnone rfl]; rfl)
          obtain ⟨N, hN, hl'⟩ := (flow_meet hn).1 M hM
          exact OkM.pure ⟨hf1.toS, OutOK.normal hN ((hg1.weaken hl).weaken hl')⟩
        | some l =>
          obtain ⟨ol, hol, hsub⟩ := hls l (hsome l rfl)
          refine OkM.bind (ih.jump _ _ _ _ _ _ _ _ _ ha hg1 hall.2 hol) ?_
          rintro out m2 ⟨hf2, ho⟩
          cases out with
          | normal =>
            obtain ⟨Δ, hΔ, hgΔ⟩ := ho
            obtain ⟨M, hM, hl⟩ := hsub.1 Δ hΔ
            obtain ⟨N, hN, hl'⟩ := (flow_meet hn).1 M hM
            exact OkM.pure ⟨hf1.toS.trans hf2, OutOK.normal hN ((hgΔ.weaken hl).weaken hl')⟩
          | brk =>
            obtain ⟨Δ, hΔ, hgΔ⟩ := ho
            obtain ⟨M, hM, hl⟩ := hsub.2.1 Δ hΔ
            obtain ⟨N, hN, hl'⟩ := (flow_meet hn).2 M hM
            exact OkM.pure ⟨hf1.toS.trans hf2, OutOK.normal hN ((hgΔ.weaken hl).weaken hl')⟩
          | cont =>
            obtain ⟨Δ, hΔ, hgΔ⟩ := ho
            obtain ⟨M, hM, hl⟩ := hsub.2.2.1 Δ hΔ
            exact OkM.pure ⟨hf1.toS.trans hf2, OutOK.cont hM (hgΔ.weaken hl)⟩
          | ret v => exact OkM.pure ⟨hf1.toS.trans hf2, ho.mono nofun nofun nofun nofun
              (fun _ _ Δ h => hsub.2.2.2.2 Δ h)⟩
          | goto l =>
            obtain ⟨Δ, hΔ, hgΔ⟩ := ho
            obtain ⟨M, hM, hl⟩ := hsub.2.2.2.1 l Δ hΔ
            exact OkM.pure ⟨hf1.toS.trans hf2, OutOK.goto hM (hgΔ.weaken hl)⟩
      · cases hc
    · cases hc
  | uninit x t =>
    simp only [chkStmt] at hc
    split at hc
    · rename_i v hfind0
      have hel : Γ.length - G.length = env.length := by
        have := hg.1.length
        rw [List.length_append] at this
        omega
      rw [hel] at hfind0
      obtain ⟨hfind, hin⟩ := hg.1.find_in hfind0
      obtain ⟨id, p, hl, hs, hid, -⟩ := hg.1.find hfind
      have hown : N ≤ id := hg.own id (hin id p hl hs.prov)
      obtain ⟨i, hi⟩ := Scope.find_pos hfind
      have hgf := hg.forget x
      have hif : (Γ.forget x).pos x = some i := (Scope.pos_forget _ _ _).trans hi
      obtain ⟨p1, h1, hat⟩ := hgf.vars.pos_lookup hif
      rw [hl] at h1; cases h1
      obtain ⟨g, hvf⟩ := Scope.find_forget (x := x) hfind
      -- the pointers that move after the object is made anew
      have hmvs : ∀ {m'}, Upd id m m' → (v.mv = none ∨ v.init = false ∧ ∃ q U, v.agg = some (.pointer q U)) →
          MvsOK ctx.dm ctx.tenv Θ N m' (Γ.forget x) (env ++ ctx.globals) := fun hu hc =>
        hgf.mvs.other hgf.vars hu hown hi hat hs.prov fun j u hj => by
          by_cases e : j = i
          · subst e
            rw [Scope.pos_entry hif hvf] at hj; cases hj
            exact .inr ⟨rfl, hc.imp (fun h => by simp [Var.fact, h]) fun h => h⟩
          · exact .inl ⟨e, hj⟩
      obtain ⟨id', p', hl', hsf, -, hm⟩ := hgf.1.find hvf
      rw [hl] at hl'; cases hl'
      obtain rfl : id' = id := by have := hsf.prov; rw [hs.prov] at this; cases this; rfl
      split at hc
      · rename_i hlen
        split at hc
        · rename_i hcond
          cases hc
          obtain ⟨rfl, hiv, hro⟩ := hcond
          have hh := hs.toHolds hlen hro
          obtain ⟨m', hu, hh', hupd⟩ := uninitAt_int hh
          nogoto
          have hun : uninitVar ctx env x (.int v.kind) m = .ok ((), m') := by
            unfold uninitVar
            rw [Act_bind_apply, lookupVar_ok hl]
            exact hu
          refine OkM.eq_abind hun ?_
          have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hlen] at e; cases e
          have hvmv : v.mv = none := Classical.byContradiction fun e => by
            obtain ⟨q, U, e'⟩ := hg.mvs.ptr i v (Scope.pos_entry hi hfind) e
            exact hnp q U e'
          rw [Var.fact_none hvmv] at hm
          obtain ⟨a, ha', -, hk⟩ := hs.alloc
          have hty := ((Slot.obj_iffx hnp).1 hs).1.1
          have hfr : FrameS ctx.dm ctx.tenv Θ N m m' := by
            cases hh0 : v.hidden with
            | true => exact hupd.frameSMv hown (by rw [hty, Var.gty_trk hh0 hro]; rfl) ⟨a, ha', hk⟩
            | false =>
              exact (hupd.frame (.inl hown) (by
                rw [hty, Var.gty_eq hh0 (.inl hvmv)]; simp only [Var.ty, hlen]; exact okType_int _)
                ⟨a, ha', hk⟩).toS
          exact OkM.pure ⟨hfr, OutOK.normal rfl
            (hgf.frameS ha hfr ((hm m' hupd.2 (.inl hown)).2 (hs.setHiddenAs hlen hro (by rw [hiv]; exact hh'))
              fun q U e => absurd e (hnp q U)) (hmvs hupd (.inl hvmv)))⟩
        · cases hc
      · rename_i T hlen
        split at hc
        · rename_i hcond
          cases hc
          obtain ⟨rfl, hptr, hiv, hdone, hro⟩ := hcond
          have hnp : ∀ q U, t ≠ .pointer q U := fun q U e => by rw [e] at hptr; cases hptr
          have hvmv : v.mv = none := Classical.byContradiction fun e => by
            obtain ⟨q, U, e'⟩ := hg.mvs.ptr i v (Scope.pos_entry hi hfind) e
            rw [hlen] at e'; cases e'
            exact hnp q U rfl
          obtain ⟨hty, hh⟩ := hs.toG hlen hnp
          rw [hro] at hh
          obtain ⟨m', hu, hh', hupd⟩ := uninitAt_agg hh
          nogoto
          have hun : uninitVar ctx env x t m = .ok ((), m') := by
            unfold uninitVar
            rw [Act_bind_apply, lookupVar_ok hl]
            exact hu
          refine OkM.eq_abind hun ?_
          obtain ⟨a, ha', -, hk⟩ := hs.alloc
          have hfr : Frame ctx.dm ctx.tenv Θ N m m' :=
            hupd.frame (.inl hown) (by rw [hty]; exact hh.ok) ⟨a, ha', hk⟩
          rw [Var.fact_none hvmv] at hm
          exact OkM.pure ⟨hfr.toS, OutOK.normal rfl
            (hgf.frame hfr ((hm m' hupd.2 (.inl hown)).2 (Slot.ofHoldsG hlen hnp hty (by
              rw [hro]
              exact hh'.mono fun j _ _ e => by simp [Var.has, hiv, hdone] at e))
                fun q U e => absurd (hlen.symm.trans e) (by
                  intro e'; cases e'; exact hnp q U rfl)) (hmvs hupd (.inl hvmv)))⟩
        · split at hc
          · -- an object of pointer type (§6.2.4p6)
            rename_i hcond
            cases hc
            obtain ⟨rfl, hp, hiv, hout, hvf', htg⟩ := hcond
            obtain ⟨q, U, hl2⟩ := Var.isPtr_ty (v := v) (by simp only [Var.ty, hlen]; exact hp)
            rw [hlen] at hl2
            cases hl2
            obtain ⟨⟨hty, hcell, -⟩, hx⟩ := (Slot.ptr_iffg (v := v.fact g) hlen).1 hsf
            obtain ⟨m', hu, hcell', hupd⟩ := uninitAt_ptr q U hcell
            nogoto
            have hun : uninitVar ctx env x (.pointer q U) m = .ok ((), m') := by
              unfold uninitVar
              rw [Act_bind_apply, lookupVar_ok hl]
              exact hu
            refine OkM.eq_abind hun ?_
            have hobj : ∃ a, m.allocs[id']? = some a ∧ a.kind = .object := by
              obtain ⟨a, ha', -, -, hk, -⟩ := hcell
              exact ⟨a, ha', hk⟩
            have hfr : FrameS ctx.dm ctx.tenv Θ N m m' := by
              by_cases hvm : (v.fact g).mv = none
              · refine hupd.frameS hown ?_ hobj
                rw [hty, Var.gty_eq (Var.not_hidden_agg (v := v.fact g) hlen) (.inl hvm)]
                simp [Var.ty, Var.fact, hlen, isPtr]
              · exact hupd.frameSMv hown (by rw [hty, Var.gty_mv (v := v.fact g) hlen hvm]; rfl) hobj
            have hslot : Slot ctx.dm ctx.tenv Θ N m' (v.fact g) id' p :=
              (Slot.ptr_iffg (v := v.fact g) hlen).2 ⟨⟨hty, hcell', fun h => by
                rw [show (v.fact g).init = false from hiv] at h; cases h⟩, by
                unfold Extra
                exact ⟨fun hf => (by rw [Var.not_frozen_agg (v := v.fact g) hlen] at hf; cases hf),
                  fun c q' U' _ _ _ h => (by rw [show (v.fact g).init = false from hiv] at h; cases h),
                  fun q' U' h => (by rw [show (v.fact g).out = false from hout] at h; cases h), hx.2.2.2.1,
                  fun q' U' h => (by rw [show (v.fact g).fn = false from hvf'] at h; cases h), hx.2.2.2.2.2⟩⟩
            exact OkM.pure ⟨hfr, OutOK.normal rfl
              (hgf.frameS ha hfr ((hm m' hupd.2 (.inl hown)).2 hslot fun _ _ _ => htg)
                (hmvs hupd (.inr ⟨hiv, q, U, hlen⟩)))⟩
          · cases hc
    · cases hc
  | goto l =>
    simp only [chkStmt] at hc
    cases hc
    nogoto
    exact OkM.pure ⟨FrameS.refl _ _ _, OutOK.goto (List.mem_singleton.2 rfl) hg⟩

/-- A statement with no named label catches no `goto`. -/
theorem catches_false {s : Stmt} (h : namedFree s = true) (l : Ident) : s.catches l = false := by
  have := namedFree_hasLabel (l := l) h
  cases s <;> simp_all [Stmt.catches, Stmt.hasLabel]

/-- The check is sound for a statement entered by a jump to one of its
labels (§6.8.4.2p5). -/
theorem sound_jump (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel)
    (env : Env) (s : Stmt) (l : Label) (m : Mem) (Γ : Scope) (ret : Ty) (o : Out)
    (hg : Good ctx funs Θ N m Γ env) (hnf : namedFree s = true)
    (hc : chkJump ctx.dm ctx.tenv funs G dev outs ret l Γ s = .ok o) :
    OkM (execStmt ctx env (fuel + 1) s (some l) m) (StmtPost ctx funs G Θ N env m ret o) := by
  cases s with
  | seq s1 s2 =>
    refine OkM.bind (P := StmtPost _ _ _ _ _ _ _ _ _) ?_ (fun o m' hp =>
      sound_nocatch (catches_false hnf) hp)
    simp only [namedFree, Bool.and_eq_true] at hnf
    simp only [chkJump] at hc
    show OkM ((if s1.hasLabel l = true then _ else _ : M Outcome) m) _
    split at hc
    · rename_i hl
      simp only [hl, ↓reduceIte]
      obtain ⟨o1, h1, hc⟩ := exc_bind hc
      refine OkM.bind (ih.jump _ _ _ _ _ _ _ _ _ ha hg hnf.1 h1) ?_
      rintro out1 m1 ⟨hf1, ho1⟩
      split at hc
      · rename_i hn
        cases hc
        cases out1 with
        | normal =>
          obtain ⟨Δ, hΔ, -⟩ := ho1
          rw [hn] at hΔ
          cases hΔ
        | _ => exact OkM.pure ⟨hf1, ho1⟩
      · rename_i Γ1 hn
        obtain ⟨o2, h2, hc⟩ := exc_bind hc
        obtain ⟨b, hb, hc⟩ := exc_bind hc
        obtain ⟨cn, hcn, hc⟩ := exc_bind hc
        cases hc
        cases out1 with
        | normal =>
          obtain ⟨Δ, hΔ, hg1⟩ := ho1
          rw [hn] at hΔ
          cases hΔ
          refine (ih.stmt _ _ _ _ _ _ _ _ _ ha hg1 h2).mono ?_
          rintro out2 m2 ⟨hf2, ho2⟩
          exact ⟨hf1.trans hf2, ho2.mono (fun _ Δ h => ⟨Δ, h, Le.refl _⟩)
            (fun _ => (flow_meet hb).2) (fun _ => (flow_meet hcn).2)
            (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)
            (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
        | brk => exact OkM.pure ⟨hf1, ho1.mono nofun (fun _ => (flow_meet hb).1) nofun nofun nofun⟩
        | cont => exact OkM.pure ⟨hf1, ho1.mono nofun nofun (fun _ => (flow_meet hcn).1) nofun nofun⟩
        | ret v => exact OkM.pure ⟨hf1, ho1.mono nofun nofun nofun nofun
            (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩)⟩
        | goto l => exact OkM.pure ⟨hf1, ho1.mono nofun nofun nofun
            (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩) nofun⟩
    · rename_i hl
      simp only [hl]
      exact ih.jump _ _ _ _ _ _ _ _ _ ha hg hnf.2 hc
  | labeled l' s =>
    refine OkM.bind (P := StmtPost _ _ _ _ _ _ _ _ _) ?_ (fun o m' hp =>
      sound_nocatch (catches_false hnf) hp)
    have hnf' : namedFree s = true := by
      simp only [namedFree, Bool.and_eq_true] at hnf
      exact hnf.2
    simp only [chkJump] at hc
    show OkM (execStmt ctx env fuel s (if (l' == l) = true then none else some l) m) _
    split at hc
    · rename_i h
      simp only [h, ↓reduceIte]
      exact ih.stmt _ _ _ _ _ _ _ _ _ ha hg hc
    · rename_i h
      simp only [h]
      exact ih.jump _ _ _ _ _ _ _ _ _ ha hg hnf' hc
  | block decls body =>
    simp only [namedFree] at hnf
    simp only [chkJump] at hc
    obtain ⟨vs, hvs, hc⟩ := exc_bind hc
    obtain ⟨ob, hb, hc⟩ := exc_bind hc
    cases hc
    exact sound_block ha hpos hptr hg hvs (s0 := body) (Γ0 := Γ) fun Θ1 env1 m1 ha1 hg1 => ih.jump _ _ _ _ _ _ _ _ _ ha1 hg1 hnf hb
  | _ => simp [chkJump] at hc

/-- A loop the check follows iteration by iteration has no labels. -/
theorem loopFrom_out {body : Scope → Except String Out} {k : IntKind} {x : Ident}
    {e0 c st : Expr} {Γ : Scope} {o : Out}
    (h : loopFrom ctx.dm ctx.tenv funs G dev outs body k x e0 c st Γ = .ok o) :
    o.gotos = [] ∧ o.labs = [] := by
  unfold loopFrom at h
  obtain ⟨_, _, h⟩ := exc_bind h
  split at h
  · split at h
    · exact (unroll_out h).2.2
    · cases h
  · cases h

theorem isSome_or {α : Type} (a b : Option α) : (a.or b).isSome = (a.isSome || b.isSome) := by
  cases a <;> rfl

/-- The labels the check records for a statement are its named labels
(§6.8.1). -/
theorem chk_labs {ret : Ty} : ∀ (s : Stmt) (P : List (Ident × Scope)) (Γ : Scope) (o : Out),
    chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s = .ok o →
    ∀ l, (o.labs.lookup l).isSome = s.hasLabel (.named l)
  | .skip, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    cases h
    rfl
  | .expr e, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    split at h
    · split at h
      · cases h
        rfl
      split at h
      · cases h
        rfl
      obtain ⟨_, _, h⟩ := exc_bind h
      split at h
      · split at h
        · cases h
          rfl
        · cases h
      · cases h
    · obtain ⟨_, _, h⟩ := exc_bind h
      cases h
      rfl
  | .seq s1 s2, P, Γ, o, h, l => by
    rcases chk_seq h with ⟨k, x, e0, c, st, body, rfl, rfl, hnf, hlf⟩ | ⟨o1, h1, hr⟩
    · simp [(loopFrom_out hlf).2, Stmt.hasLabel, namedFree_hasLabel hnf]
    · have ih1 := chk_labs s1 _ _ _ h1 l
      rcases hr with ⟨-, hnf, hcat⟩ | ⟨o2, b, cn, h2, -, -, hcat⟩
      · rw [(catch_ok hcat).1]
        simp only [Stmt.hasLabel, namedFree_hasLabel hnf, Bool.or_false]
        exact ih1
      · rw [(catch_ok hcat).1]
        simp only [Stmt.hasLabel]
        rw [← ih1, ← chk_labs s2 _ _ _ h2 l]
        rw [lookup_append, isSome_or]
  | .ite c s1 s2, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    obtain ⟨_, _, h⟩ := exc_bind h
    split at h
    · obtain ⟨o1, h1, h⟩ := exc_bind h
      obtain ⟨o2, h2, h⟩ := exc_bind h
      obtain ⟨_, _, h⟩ := exc_bind h
      obtain ⟨_, _, h⟩ := exc_bind h
      obtain ⟨_, _, hcat⟩ := exc_bind h
      rw [(catch_ok hcat).1]
      simp only [Stmt.hasLabel]
      rw [← chk_labs s1 _ _ _ h1 l, ← chk_labs s2 _ _ _ h2 l]
      rw [lookup_append, isSome_or]
    · cases h
  | .while c body, P, Γ, o, h, l => by
    rcases chk_while h with ⟨Γh, -, h⟩ | ⟨hnf, hfo⟩
    case inr => simp [(follow_out hfo).2.2.2, Stmt.hasLabel, namedFree_hasLabel hnf]
    unfold whileAt at h
    obtain ⟨_, _, h⟩ := exc_bind h
    split at h
    · obtain ⟨ob, hb, h⟩ := exc_bind h
      obtain ⟨_, _, h⟩ := exc_bind h
      obtain ⟨_, _, h⟩ := exc_bind h
      obtain ⟨_, _, h⟩ := exc_bind h
      cases h
      exact chk_labs body _ _ _ hb l
    · cases h
  | .doWhile body c, P, Γ, o, h, l => by
    obtain ⟨Γh, -, h⟩ := chk_doWhile h
    unfold doWhileAt at h
    obtain ⟨ob, hb, h⟩ := exc_bind h
    obtain ⟨f, _, h⟩ := exc_bind h
    have := chk_labs body _ _ _ hb l
    cases f with
    | none =>
      dsimp only at h
      cases h
      exact this
    | some Γk =>
      dsimp only at h
      obtain ⟨_, _, h⟩ := exc_bind h
      split at h
      · obtain ⟨_, _, h⟩ := exc_bind h
        obtain ⟨_, _, h⟩ := exc_bind h
        cases h
        exact this
      · cases h
  | .for cond step body, P, Γ, o, h, l => by
    rcases chk_for h with ⟨Γh, -, h⟩ | ⟨hnf, c, rfl, hfo⟩
    case inr => simp [(follow_out hfo).2.2.2, Stmt.hasLabel, namedFree_hasLabel hnf]
    unfold forAt at h
    obtain ⟨_, _, h⟩ := exc_bind h
    obtain ⟨ob, hb, h⟩ := exc_bind h
    obtain ⟨_, _, h⟩ := exc_bind h
    obtain ⟨_, _, h⟩ := exc_bind h
    have := chk_labs body _ _ _ hb l
    cases cond with
    | none =>
      dsimp only at h
      cases h
      exact this
    | some c =>
      dsimp only at h
      obtain ⟨_, _, h⟩ := exc_bind h
      cases h
      exact this
  | .break, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    cases h
    rfl
  | .continue, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    cases h
    rfl
  | .return e, P, Γ, o, h, l => by
    cases e with
    | none =>
      simp only [chkStmt] at h
      split at h
      · split at h
        · cases h
          rfl
        · cases h
      · cases h
    | some e =>
      simp only [chkStmt] at h
      split at h
      · obtain ⟨_, _, h⟩ := exc_bind h
        split at h
        · cases h
          rfl
        · cases h
      · obtain ⟨_, _, h⟩ := exc_bind h
        split at h
        · split at h
          · cases h
            rfl
          · cases h
        · cases h
  | .block decls body, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    obtain ⟨vs, _, h⟩ := exc_bind h
    obtain ⟨ob, hb, h⟩ := exc_bind h
    cases h
    simp only [Out.pop, Stmt.hasLabel]
    have hm := lookup_map_snd (fun (x : Option Scope) => x.bind fun e =>
      if Scope.le (e.take decls.length) (moveVars Γ body vs) ∧
          Scope.prune (e.drop decls.length) (e.length - decls.length) = e.drop decls.length then
        some (e.drop decls.length) else none) ob.labs l
    rw [hm, Option.isSome_map]
    exact chk_labs body _ _ _ hb l
  | .labeled l' s, P, Γ, o, h, l => by
    cases l' with
    | named x =>
      simp only [chkStmt] at h
      obtain ⟨e, _, h⟩ := exc_bind h
      obtain ⟨os, hos, hcat⟩ := exc_bind h
      rw [(catch_ok hcat).1]
      have := chk_labs s _ _ _ hos l
      by_cases hx : l = x
      · subst hx
        simp [Stmt.hasLabel, List.lookup]
      · have h1 : (l == x) = false := beq_eq_false_iff_ne.2 hx
        have h2 : (Label.named x == Label.named l) = false :=
          beq_eq_false_iff_ne.2 fun h => hx (by cases h; rfl)
        simp only [Stmt.hasLabel, List.lookup, h1, h2, Bool.false_or]
        exact this
    | caseOf v =>
      simp only [chkStmt] at h
      have h2 : (Label.caseOf v == Label.named l) = false := beq_eq_false_iff_ne.2 fun h => by cases h
      simp only [Stmt.hasLabel, h2, Bool.false_or]
      exact chk_labs s _ _ _ h l
    | defaultCase =>
      simp only [chkStmt] at h
      have h2 : (Label.defaultCase == Label.named l) = false := beq_eq_false_iff_ne.2 fun h => by cases h
      simp only [Stmt.hasLabel, h2, Bool.false_or]
      exact chk_labs s _ _ _ h l
  | .switch k0 e body, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    obtain ⟨_, _, h⟩ := exc_bind h
    split at h
    · split at h
      · rename_i hall
        obtain ⟨_, _, h⟩ := exc_bind h
        obtain ⟨_, _, h⟩ := exc_bind h
        cases h
        simp [Stmt.hasLabel, namedFree_hasLabel hall.2]
      · cases h
    · cases h
  | .uninit x t, P, Γ, o, h, l => by
    simp only [chkStmt] at h
    split at h
    · split at h
      · split at h
        · cases h
          rfl
        · cases h
      · split at h
        · cases h
          rfl
        · split at h
          · cases h
            rfl
          · cases h
    · cases h
  | .goto l', P, Γ, o, h, l => by
    simp only [chkStmt] at h
    cases h
    rfl

/-- The check is sound for a statement entered by a `goto` to one of its
labels (§6.8.6.1): the statement is executed from the label, which the
`goto` arrives at with what the label asks (`entryOf`). -/
theorem sound_goto (ha : Θ.adr = none) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {fuel : Nat} (ih : SoundAll ctx funs G dev outs fuel) (ihs : ∀ f, f ≤ fuel → SoundAll ctx funs G dev outs f)
    (env : Env) (s : Stmt) (l : Ident) (m : Mem) (P : List (Ident × Scope)) (Γ : Scope)
    (ret : Ty) (o : Out) (e : Scope) (hc : chkStmt ctx.dm ctx.tenv funs G dev outs ret P Γ s = .ok o)
    (hl : s.hasLabel (.named l) = true) (hlk : o.labs.lookup l = some (some e))
    (hg : Good ctx funs Θ N m e env) :
    OkM (execStmt ctx env (fuel + 1) s (some (.named l)) m) (StmtPost ctx funs G Θ N env m ret o) := by
  cases s with
  | seq s1 s2 =>
    rcases chk_seq hc with ⟨k, x, e0, c, st, body, rfl, rfl, hnf, -⟩ | ⟨o1, h1, hr⟩
    · simp [Stmt.hasLabel, namedFree_hasLabel hnf] at hl
    · have hk1 := chk_labs s1 _ _ _ h1 l
      rcases hr with ⟨hn, hnf, hcat⟩ | ⟨o2, b, cn, h2, hb, hcn, hcat⟩
      · have h1l : s1.hasLabel (.named l) = true := by
          simpa [Stmt.hasLabel, namedFree_hasLabel hnf] using hl
        have hlk1 : o1.labs.lookup l = some (some e) := by
          rw [(catch_ok hcat).1] at hlk
          exact hlk
        refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret o1) ?_
          (fun out m' hp => sound_catch ha ih hc hcat hp)
        show OkM ((if s1.hasLabel (.named l) = true then _ else _ : M Outcome) m) _
        simp only [h1l, ↓reduceIte]
        refine OkM.bind (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha h1 h1l hlk1 hg) ?_
        rintro out1 m1 ⟨hf1, ho1⟩
        cases out1 with
        | normal =>
          obtain ⟨Δ, hΔ, -⟩ := ho1
          rw [hn] at hΔ
          cases hΔ
        | _ => exact OkM.pure ⟨hf1, ho1⟩
      · have hlk' := hlk
        rw [(catch_ok hcat).1] at hlk'
        simp only at hlk'
        rw [lookup_append] at hlk'
        refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret
          { norm := o2.norm, brk := b, cont := cn, gotos := o1.gotos ++ o2.gotos,
            labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }) ?_ (fun out m' hp => sound_catch ha ih hc hcat hp)
        show OkM ((if s1.hasLabel (.named l) = true then _ else _ : M Outcome) m) _
        by_cases h1l : s1.hasLabel (.named l) = true
        · simp only [h1l, ↓reduceIte]
          rw [h1l] at hk1
          have hlk1 : o1.labs.lookup l = some (some e) := by
            cases h' : o1.labs.lookup l with
            | none => rw [h'] at hk1; cases hk1
            | some v => rw [h'] at hlk'; exact hlk'
          exact OkM.bind (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha h1 h1l hlk1 hg) fun out1 m1 hp =>
            sound_seq_rest ha ih h2 hb hcn hp
        · simp only [h1l, Bool.false_eq_true, ↓reduceIte]
          have h1f : s1.hasLabel (.named l) = false := by simpa using h1l
          have h2l : s2.hasLabel (.named l) = true := by simpa [Stmt.hasLabel, h1f] using hl
          rw [h1f] at hk1
          have hlk2 : o2.labs.lookup l = some (some e) := by
            cases h' : o1.labs.lookup l with
            | none => rw [h'] at hlk'; exact hlk'
            | some v => rw [h'] at hk1; cases hk1
          refine (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha h2 h2l hlk2 hg).mono ?_
          rintro out2 m2 ⟨hf2, ho2⟩
          exact ⟨hf2, ho2.mono (fun _ Δ h => ⟨Δ, h, Le.refl _⟩) (fun _ => (flow_meet hb).2)
            (fun _ => (flow_meet hcn).2)
            (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩) (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
  | ite c s1 s2 =>
    have hc0 := hc
    simp only [chkStmt] at hc
    obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · obtain ⟨o1, h1, hc⟩ := exc_bind hc
      obtain ⟨o2, h2, hc⟩ := exc_bind hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      obtain ⟨b, hb, hc⟩ := exc_bind hc
      obtain ⟨cn, hcn, hcat⟩ := exc_bind hc
      have hlk' := hlk
      rw [(catch_ok hcat).1] at hlk'
      simp only at hlk'
      rw [lookup_append] at hlk'
      have hk1 := chk_labs s1 _ _ _ h1 l
      refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret
        { norm := n, brk := b, cont := cn, gotos := o1.gotos ++ o2.gotos,
          labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }) ?_ (fun out m' hp => sound_catch ha ih hc0 hcat hp)
      show OkM (execStmt ctx env fuel (if s1.hasLabel (.named l) = true then s1 else s2)
        (some (.named l)) m) _
      by_cases h1l : s1.hasLabel (.named l) = true
      · simp only [h1l, ↓reduceIte]
        rw [h1l] at hk1
        have hlk1 : o1.labs.lookup l = some (some e) := by
          cases h' : o1.labs.lookup l with
          | none => rw [h'] at hk1; cases hk1
          | some v => rw [h'] at hlk'; exact hlk'
        refine (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha h1 h1l hlk1 hg).mono ?_
        rintro out1 m1 ⟨hf1, ho1⟩
        exact ⟨hf1, ho1.mono (fun _ => (flow_meet hn).1) (fun _ => (flow_meet hb).1)
          (fun _ => (flow_meet hcn).1) (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩) (fun _ _ Δ h => ⟨Δ, List.mem_append_left _ h, Le.refl _⟩)⟩
      · simp only [h1l, Bool.false_eq_true, ↓reduceIte]
        have h1f : s1.hasLabel (.named l) = false := by simpa using h1l
        have h2l : s2.hasLabel (.named l) = true := by simpa [Stmt.hasLabel, h1f] using hl
        rw [h1f] at hk1
        have hlk2 : o2.labs.lookup l = some (some e) := by
          cases h' : o1.labs.lookup l with
          | none => rw [h'] at hlk'; exact hlk'
          | some v => rw [h'] at hk1; cases hk1
        refine (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha h2 h2l hlk2 hg).mono ?_
        rintro out2 m2 ⟨hf2, ho2⟩
        exact ⟨hf2, ho2.mono (fun _ => (flow_meet hn).2) (fun _ => (flow_meet hb).2)
          (fun _ => (flow_meet hcn).2) (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩) (fun _ _ Δ h => ⟨Δ, List.mem_append_right _ h, Le.refl _⟩)⟩
    · cases hc
  | «while» c body =>
    rcases chk_while hc with ⟨Γh, -, hc0⟩ | ⟨hnf, hfo⟩
    case inr => rw [(follow_out hfo).2.2.2] at hlk; cases hlk
    have hc := hc0
    unfold whileAt at hc
    obtain ⟨⟨τc, Γc⟩, hrc, hc⟩ := exc_bind hc
    dsimp only at hc
    split at hc
    · obtain ⟨ob, hb, hc⟩ := exc_bind hc
      obtain ⟨_, hbn, hc⟩ := exc_bind hc
      obtain ⟨_, hbc, hc⟩ := exc_bind hc
      obtain ⟨n, hn, hc⟩ := exc_bind hc
      cases hc
      nogoto
      exact sound_while_rest (fun m2 hg2 => sound_while ha ihs hc0 fuel (by omega) m2 hg2) (fun Δ h => h.elim (flow_back hbn Δ) (flow_back hbc Δ))
        (flow_meet hn).2 (FrameS.refl _ _ _) (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hb hl hlk hg)
    · cases hc
  | doWhile body c =>
    obtain ⟨Γh, -, hc0⟩ := chk_doWhile hc
    have hc := hc0
    unfold doWhileAt at hc
    obtain ⟨ob, hb, hc⟩ := exc_bind hc
    obtain ⟨f, hf, hc⟩ := exc_bind hc
    have hlo : o.labs = ob.labs := by
      cases f with
      | none =>
        dsimp only at hc
        cases hc
        rfl
      | some Γk =>
        dsimp only at hc
        obtain ⟨_, _, hc⟩ := exc_bind hc
        split at hc
        · obtain ⟨_, _, hc⟩ := exc_bind hc
          obtain ⟨_, _, hc⟩ := exc_bind hc
          cases hc
          rfl
        · cases hc
    rw [hlo] at hlk
    nogoto
    exact sound_doWhile_rest ih hc0 (fun m2 hg2 => sound_doWhile ha ihs hc0 fuel (by omega) m2 hg2) hb (FrameS.refl _ _ _)
      (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hb hl hlk hg)
  | «for» cond step body =>
    rcases chk_for hc with ⟨Γh, -, hc0⟩ | ⟨hnf, c, rfl, hfo⟩
    case inr => rw [(follow_out hfo).2.2.2] at hlk; cases hlk
    have hc := hc0
    unfold forAt at hc
    obtain ⟨Γc, hΓc, hc⟩ := exc_bind hc
    obtain ⟨ob, hb, hc⟩ := exc_bind hc
    obtain ⟨_, _, hc⟩ := exc_bind hc
    obtain ⟨_, _, hc⟩ := exc_bind hc
    have hlo : o.labs = ob.labs := by
      cases cond with
      | none =>
        dsimp only at hc
        cases hc
        rfl
      | some c =>
        dsimp only at hc
        obtain ⟨_, _, hc⟩ := exc_bind hc
        cases hc
        rfl
    rw [hlo] at hlk
    nogoto
    cases cond with
    | none =>
      exact sound_for_rest ih hc0 (fun m2 hg2 => sound_for ha ihs hc0 fuel (by omega) m2 hg2) hΓc hb (FrameS.refl _ _ _)
        (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hb hl hlk hg)
    | some c =>
      exact sound_for_rest ih hc0 (fun m2 hg2 => sound_for ha ihs hc0 fuel (by omega) m2 hg2) hΓc hb (FrameS.refl _ _ _)
        (ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hb hl hlk hg)
  | block decls body =>
    simp only [chkStmt] at hc
    obtain ⟨vs, hvs, hc⟩ := exc_bind hc
    obtain ⟨ob, hb, hc⟩ := exc_bind hc
    cases hc
    simp only [Out.pop] at hlk
    have hm := lookup_map_snd (fun (x : Option Scope) => x.bind fun e =>
      if Scope.le (e.take decls.length) (moveVars Γ body vs) ∧
          Scope.prune (e.drop decls.length) (e.length - decls.length) = e.drop decls.length then
        some (e.drop decls.length) else none) ob.labs l
    rw [hm] at hlk
    cases h' : ob.labs.lookup l with
    | none => rw [h'] at hlk; cases hlk
    | some x =>
      rw [h'] at hlk
      cases x with
      | none => cases hlk
      | some e0 =>
        simp only [Option.map, Option.bind] at hlk
        split at hlk
        · rename_i hle
          obtain ⟨hle, -⟩ := hle
          cases hlk
          exact sound_block ha hpos hptr hg hvs (s0 := body) (Γ0 := Γ) fun Θ1 env1 m1 ha1 hg1 =>
            ih.goto _ _ _ _ _ _ _ _ _ _ _ ha1 hb hl h' (hg1.weaken (by
              have := Le.append (le_spec hle) (Le.refl (e0.drop decls.length))
              rwa [List.take_append_drop] at this))
        · cases hlk
  | labeled l' s =>
    cases l' with
    | named x =>
      have hc0 := hc
      simp only [chkStmt] at hc
      obtain ⟨e', he, hc⟩ := exc_bind hc
      obtain ⟨os, hos, hcat⟩ := exc_bind hc
      rw [(catch_ok hcat).1] at hlk
      simp only at hlk
      refine OkM.bind (P := StmtPost ctx funs G Θ N env m ret { os with labs := (x, some e') :: os.labs })
        ?_ (fun out m' hp => sound_catch ha ih hc0 hcat hp)
      show OkM (execStmt ctx env fuel s
        (if (Label.named x == Label.named l) = true then none else some (.named l)) m) _
      by_cases hx : l = x
      · subst hx
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
        subst hlk
        simp only [beq_self_eq_true, ↓reduceIte]
        have h := ih.stmt _ _ _ _ _ _ _ _ _ ha hg hos
        exact h
      · have h1 : (l == x) = false := beq_eq_false_iff_ne.2 hx
        have h2 : (Label.named x == Label.named l) = false :=
          beq_eq_false_iff_ne.2 fun h => hx (by cases h; rfl)
        simp only [List.lookup, h1] at hlk
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hs : s.hasLabel (.named l) = true := by simpa [Stmt.hasLabel, h2] using hl
        have h := ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hos hs hlk hg
        exact h
    | caseOf v =>
      simp only [chkStmt] at hc
      have h2 : ∀ l, (Label.caseOf v == Label.named l) = false := fun _ =>
        beq_eq_false_iff_ne.2 fun h => by cases h
      refine OkM.bind (P := StmtPost _ _ _ _ _ _ _ _ _) ?_ (fun o m' hp => sound_nocatch h2 hp)
      show OkM (execStmt ctx env fuel s
        (if (Label.caseOf v == Label.named l) = true then none else some (.named l)) m) _
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hc (by simpa [Stmt.hasLabel, h2] using hl) hlk hg
    | defaultCase =>
      simp only [chkStmt] at hc
      have h2 : ∀ l, (Label.defaultCase == Label.named l) = false := fun _ =>
        beq_eq_false_iff_ne.2 fun h => by cases h
      refine OkM.bind (P := StmtPost _ _ _ _ _ _ _ _ _) ?_ (fun o m' hp => sound_nocatch h2 hp)
      show OkM (execStmt ctx env fuel s
        (if (Label.defaultCase == Label.named l) = true then none else some (.named l)) m) _
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact ih.goto _ _ _ _ _ _ _ _ _ _ _ ha hc (by simpa [Stmt.hasLabel, h2] using hl) hlk hg
  | switch k0 e0 body =>
    simp only [chkStmt] at hc
    obtain ⟨_, _, hc⟩ := exc_bind hc
    split at hc
    · split at hc
      · rename_i hall
        simp [Stmt.hasLabel, namedFree_hasLabel hall.2] at hl
      · cases hc
    · cases hc
  | _ => simp [Stmt.hasLabel] at hl

/-- The out-parameters of a function the check accepts (`outsOk`). -/
theorem chkFun_outs {fd : FunDef}
    (h : chkFun ctx.dm ctx.tenv funs G dev outs ctx.mainName fd = .ok ()) :
    ∀ x t, (x, t) ∈ fd.params → (outs fd.name).contains x = true →
      (∃ q U, t = .pointer q U ∧ q.const = false ∧ isFn U = false) ∧ fd.counts.lookup x = none := by
  obtain ⟨-, ps, -, -, hnd, hps, -, hos, -⟩ := chkFun_ok h
  exact outsOk_params hnd (by rw [← (declVars_params hps).1]; exact hos)

/-- The check is sound for the interpreter, at every fuel up to a bound:
an element of an array is designated at a lower fuel than the one
before. -/

theorem soundAll_le (hQ : QuietOK ctx funs G outs) (hdev : DevOK ctx dev) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hG : G.length = ctx.globals.length) (hplain : NoCounts G)
    (hchk : ∀ fd ∈ funs, chkFun ctx.dm ctx.tenv funs G dev outs ctx.mainName fd = .ok ()) :
    ∀ fuel f, f ≤ fuel → SoundAll ctx funs G dev outs f
  | 0, f, h => by
    cases Nat.le_zero.mp h
    exact soundAll_zero
  | fuel + 1, f, h => by
    have ihs := soundAll_le hQ hdev hpos hptr hG hplain hchk fuel
    rcases Nat.lt_or_ge f (fuel + 1) with hlt | hge
    · exact ihs f (by omega)
    · have e : f = fuel + 1 := by omega
      subst e
      have ih := ihs fuel (Nat.le_refl _)
      have hfo := fun fd hfd => chkFun_outs (hchk fd hfd)
      exact ⟨fun _ _ => sound_rv hQ hdev hpos hptr hG hfo ih ihs, fun _ _ => sound_args hpos hptr hG ih ihs,
        sound_call hpos hptr hplain hchk ih, fun _ _ _ _ _ _ _ _ _ ha => sound_stmt ha hpos hptr hG ih ihs _ _ _ _ _ _ _,
        fun _ _ _ _ _ _ _ _ _ ha => sound_jump ha hpos hptr ih _ _ _ _ _ _ _, fun _ _ _ _ _ _ _ _ _ _ _ ha => sound_goto ha hpos hptr ih ihs _ _ _ _ _ _ _ _ _⟩

/-- The check is sound for the interpreter, at every fuel. -/
theorem soundAll (hQ : QuietOK ctx funs G outs) (hdev : DevOK ctx dev) (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    (hG : G.length = ctx.globals.length) (hplain : NoCounts G)
    (hchk : ∀ fd ∈ funs, chkFun ctx.dm ctx.tenv funs G dev outs ctx.mainName fd = .ok ()) (fuel : Nat) :
    SoundAll ctx funs G dev outs fuel :=
  soundAll_le hQ hdev hpos hptr hG hplain hchk fuel fuel (Nat.le_refl _)

end

end safecc.Safe
