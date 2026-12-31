-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Entry

/-!
# The safe profile: what soundness says, and lvalues

What it means that the check is sound for the interpreter (`SoundAll`), and the lvalues
(`sound_lv`) and the arguments that are pointers (`sound_ptr`). The expressions, the statements and the
calls are in `Safe.Sound`; the objects that static pointers point to in `Safe.Static`.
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
program, `G` as the check has them and `env` as start-up has
allocated them, an object that is not of pointer type and that the
program assigns from its start; writable unless `c`. What a function
returns as a pointer (`Ty.ptr`): it says nothing of the memory, which the
caller looks at where it holds the pointer (`StaticP.pointee`). -/
def StaticIn (dm : DataModel) (tenv : TypeEnv) (env : Env) (G : Scope) (U : CType) (c : Bool) (q : Pointer) : Prop :=
  q = Pointer.null ∨ ∃ (i : Nat) (w : Var) (x : Ident) (id : AllocId) (base o : Nat), G[i]? = some w ∧
    env[i]? = some (x, ⟨.alloc id, base⟩) ∧ isPtr w.ty = false ∧ w.hidden = false ∧
    w.init = true ∧ w.adr = none ∧ Sub dm tenv w.ty o U ∧ q = ⟨.alloc id, base + o⟩ ∧
    (c = false → w.ro = false)

/-- `q` points to a function of the program that runs, of the type `U` (§6.3.2.1p4), whose parameters are not
declared with `__counted_by`. -/
def FunPt (ctx : Ctx Stmt) (U : CType) (q : Pointer) : Prop :=
  ∃ g id fd, ctx.funPtrs.lookup g = some q ∧ q.prov = .alloc id ∧ ctx.funcs.lookup id = some fd ∧
    fd.type = U ∧ fd.counts = []

/-- What a static pointer (`Ty.ptr`) is in the program that runs: null, or to an object of static storage duration
(`StaticIn`), or to a function (`FunPt`), which is there as long (§6.2.4p3). -/
def StaticP (ctx : Ctx Stmt) (G : Scope) (U : CType) (c : Bool) (q : Pointer) : Prop :=
  StaticIn ctx.dm ctx.tenv ctx.globals G U c q ∨ FunPt ctx U q

variable [PtrInv]

/-- The objects of static storage duration are those of the scope `G`, and what is known of the pointers in objects
(`PtrInv`) is that they are null or point to one of them (`StaticP`). -/
structure GlobOK (ctx : Ctx Stmt) (G : Scope) : Prop where
  len : G.length = ctx.globals.length
  one : ctx.dm.sizeofPointer ≠ 1
  inv : ∀ U c q, PtrInv.ok U c q ↔ StaticP ctx G U c q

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

omit [PtrInv] in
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

omit [PtrInv] in
/-- What the check of a function establishes (§6.9.1). -/
theorem chkFun_ok {dm : DataModel} {tenv : TypeEnv} {funs : List FunDef} {G : Scope}
    {dev : Nat → Nat → Bool} {outs : Sig} {main : Ident} {fd : FunDef}
    (h : chkFun dm tenv funs G dev outs main fd = .ok ()) :
    ∃ ret ps o, Ty.ofCType fd.ret = some ret ∧ (fd.params.map (·.1)).Nodup ∧
      declVars dm tenv true fd.params = .ok ps ∧
      countsOk fd.counts (ps.map (Var.count fd.counts)) = true ∧
      outsOk dm tenv (outs fd.name) (ps.map (Var.count fd.counts)) = true ∧
      chkStmt dm tenv funs G dev outs ret []
        (Scope.placeLin (moveParams dm tenv fd.counts fd.body (outs.stat fd.name)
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
          (Scope.placeLin (moveParams dm tenv fd.counts fd.body (outs.stat fd.name)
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
of that type (`FunOK`); and that for a static parameter (`Sig.stat`), which has the type of a cell
here, is null or points to an object of static storage duration (`PtrInv`). -/
def ArgOK (funs : List FunDef) (Θ : Typing) (n : Nat) (env : Env) (m : Mem) (roots : Roots) :
    CType × Option Bound → Value → Prop
  | (.pointer q U, nd), v => ∃ qv, v = .ptr qv ∧
    if isFn U then FunOK ctx funs U qv else PtrArg ctx Θ n env m roots q U nd qv
  | (.composite .struct tag, _), v =>
    ∃ bs, v = .agg bs ∧ AggVal ctx.dm ctx.tenv (.composite .struct tag) bs
  | (.array (.pointer q U) 1, nd), v => nd = none ∧ ∃ qv, v = .ptr qv ∧ PtrInv.ok U q.const qv
  | (.void, _), _ => False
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
  · exact h
  · exact h

/-- What the arguments give the parameters that are pointers to
functions (`Var.fn`): pointers to functions of the program of their type
(`FunOK`), which the typing of the call has for them (`fnOf`). -/
def FnArgs (ctx : Ctx Stmt) (funs : List FunDef) (params : List (Ident × CType)) (args : List Value) :
    Prop :=
  ∀ x q U p, ((x, CType.pointer q U), Value.ptr p) ∈ params.zip args → isFn U = true →
    FunOK ctx funs U p

/-- What the arguments give the static parameters `st` (`Sig.stat`): pointers that are null or
point to objects of static storage duration (`PtrInv`). -/
def StArgs (st : List Ident) (params : List (Ident × CType)) (args : List Value) : Prop :=
  ∀ x q U p, ((x, CType.pointer q U), Value.ptr p) ∈ params.zip args → st.contains x = true → isFn U = false →
    PtrInv.ok U q.const p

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
    FnArgs ctx funs fd.params args → StArgs (outs.stat fd.name) fd.params args →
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

omit [PtrInv] in
theorem Scope.lock_length (G : Scope) : G.lock.length = G.length := by simp [Scope.lock]

variable {ctx funs G dev outs}

theorem soundAll_zero : SoundAll ctx funs G dev outs 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => OkM.fuel, fun _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel, fun _ _ _ _ _ _ _ _ _ _ _ _ => OkM.fuel,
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

omit [PtrInv] in
/-- An integer converted to a pointer (§6.3.2.3p5). -/
theorem castVal_int_ptr (q : Quals) (t : CType) (k : IntKind) (A : Int) (m : Mem) :
    castVal ctx (.pointer q t) (.int k A) m =
      .ok (.ptr (m.intToPtr (ctx.dm.convert .ulong A).toNat), m) := rfl

omit [PtrInv] in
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

omit [PtrInv] in
/-- A read of a device register (§6.7.3p7): the value the platform gives,
recorded as an event (§5.1.2.3p6). -/
theorem volatileLoad_dev {k : IntKind} {a : Nat}
    (hd : inDevice ctx.platform a (ctx.dm.sizeOf k) = true) (hw : ctx.dm.sizeOf k ≤ ctx.dm.sizeofPointer)
    (hal : a % ctx.dm.sizeOf k = 0) (hk : k ≠ .bool) (m : Mem) :
    ∃ x, volatileLoad ctx k ⟨.empty, a⟩ m =
      .ok (.int k x, { m with events := .vread a (ctx.dm.sizeOf k) x :: m.events }) := by
  refine ⟨ctx.dm.convert k (deviceBits ctx.platform m.events.reverse a (ctx.dm.sizeOf k)), ?_⟩
  simp [volatileLoad, sizeAlignOf, sizeAlign, isDeviceAccess, hd, hw, hal, hk, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, emit, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]
  rfl

omit [PtrInv] in
/-- A write of a device register: the value converted to the kind of the
register (§6.5.16.1p2), recorded as an event (§5.1.2.3p6). -/
theorem volatileStore_dev {k : IntKind} {a : Nat}
    (hd : inDevice ctx.platform a (ctx.dm.sizeOf k) = true) (hw : ctx.dm.sizeOf k ≤ ctx.dm.sizeofPointer)
    (hal : a % ctx.dm.sizeOf k = 0) (k' : IntKind) (y : Int) (m : Mem) :
    volatileStore ctx k ⟨.empty, a⟩ (.int k' y) m =
      .ok (.int k (ctx.dm.convert k y),
        { m with events := .vwrite a (ctx.dm.sizeOf k) (ctx.dm.convert k y) :: m.events }) := by
  simp [volatileStore, sizeAlignOf, sizeAlign, isDeviceAccess, hd, hw, emitAccess, accessEvents_one hw, hal, bind, StateT.bind,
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
    (hfn : isFnPtr t = false) (hct : isCellTy t = false) :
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
  | array t n =>
    unfold ArgOK at h
    split at h
    all_goals first | exact h | simp_all [isCellTy]
  | void => exact h.elim
  | _ => exact h

omit [PtrInv] in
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

omit [PtrInv] in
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

omit [PtrInv] in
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

omit [PtrInv] in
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
      obtain ⟨hty, hfz⟩ := hcond
      obtain ⟨hnp', hsub⟩ := objIs_sub (dm := ctx.dm) (tenv := ctx.tenv) hty
      obtain ⟨id, base, hl, hΘ, hh⟩ := hg.1.find_root hw hnp' hfz
      have hok : PtrOK ctx Θ N env m [(x, q.const)] q U ⟨.alloc id, base⟩ :=
        .inr ⟨x, id, base, 0, List.mem_singleton.2 rfl, hl,
          by rw [hΘ]; exact hsub, rfl⟩
      obtain ⟨s, al, hsz⟩ := (holdsG_sub_wf hh hsub).size
      obtain ⟨S, A, hS⟩ := hh.wf.size
      have hlt := holdsG_sub_addr_lt hh hsub hsz
      exact ⟨_, hl, ⟨_, rfl,
        ⟨fun _ => .inr hok, fun b hb => ⟨by dsimp only; omega, valid_own (hpos _) (o := 0) hl hΘ hh hS (Nat.zero_le _),
          s, al, hsz, holdsG_sub_aligned hh hsub hsz, one_elems hone hok hb s⟩⟩,
        fun s al hU => holdsG_sub_aligned hh hsub hU⟩, hg, Frame.refl _ _ _⟩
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
        obtain ⟨s, al, hsz⟩ := (okPte_wf hokU).size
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
            obtain ⟨s, al, hsz⟩ := (okPte_wf hokU).size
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
theorem Good.static_lt (hG : GlobOK ctx G) {m : Mem} {Γ : Scope} {env : Env}
    (hg : Good ctx funs Θ N m Γ env) {x : Ident} (hs : Scope.isStatic G Γ x = true)
    {id : AllocId} {base : Nat} (hl : (env ++ ctx.globals).lookup x = some ⟨.alloc id, base⟩) :
    id < N := by
  have hel : Γ.length - G.length = env.length := by
    have := hg.1.length
    rw [List.length_append] at this
    have := hG.len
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
    (hG : GlobOK ctx G) (hgo : Scope.globsOk G Δ = true) {x : Ident} {w : Var}
    (hf : Δ.find x = some w) (hst : Scope.isStatic G Δ x = true) {id : AllocId} {base : Nat}
    (hl : (env ++ ctx.globals).lookup x = some ⟨.alloc id, base⟩) (hnp : isPtr w.ty = false)
    (hfz : w.hidden = false) (hinit : w.init = true) {o : Nat} {U : CType}
    (hs : Sub ctx.dm ctx.tenv w.ty o U) {c : Bool} (hro : c = false → w.ro = false) :
    StaticP ctx G U c ⟨.alloc id, base + o⟩ := by
  have hel : Δ.length - G.length = env.length := by
    have := hg.1.length
    rw [List.length_append] at this
    have := hG.len
    omega
  have hn : List.find? (fun v => v.name == x) (Δ.take env.length) = none := by
    unfold Scope.isStatic at hst
    rwa [hel, Option.isNone_iff_eq_none] at hst
  have hdrop := hg.1.drop_eq hG.len hgo
  have hfG : G.find x = some w := by
    rw [← List.take_append_drop env.length Δ, Scope.find_append_none hn, hdrop] at hf
    exact hf
  rw [hg.1.lookup_static hn] at hl
  obtain ⟨i, p, h1, h2, h3⟩ := (hg.1.tail hG.len hgo).find_pos hfG
  rw [hl] at h3
  cases h3
  exact .inl (.inr ⟨i, w, x, id, base, o, h1, h2, hnp, hfz, hinit, Scope.find_adr hf, hs, rfl, hro⟩)

omit [PtrInv] in
theorem Var.lock_eq {v w : Var} (h : ({ v with adr := v.adr.map fun _ => Adr.lock } : Var) = w) (hw : w.adr = none) :
    v = w := by
  cases v
  subst h
  simp only [Option.map_eq_none_iff] at hw
  subst hw
  rfl

omit [PtrInv] in
/-- Where the objects of static storage duration are as the check starts each function with, those of
the program are assigned. -/
theorem Scope.globsLive_of {G Γ : Scope} (h : Scope.globsOk G Γ = true) : Scope.globsLive G Γ = true := by
  unfold Scope.globsOk at h
  have h := of_decide_eq_true h
  unfold Scope.globsLive Scope.globsOk Scope.lock
  apply decide_eq_true
  simp only [List.length_map]
  rw [← List.map_drop, h]

omit [PtrInv] in
theorem Scope.globsLive_at {G Γ : Scope} (h : Scope.globsLive G Γ = true) {i : Nat} {w : Var} (hw : G[i]? = some w)
    (ha : w.adr = none) : (Γ.drop (Γ.length - G.length))[i]? = some w := by
  unfold Scope.globsLive Scope.globsOk at h
  have h := of_decide_eq_true h
  simp only [Scope.lock, List.length_map] at h
  rw [← List.map_drop] at h
  have h2 := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, hw, Option.map_some, ha, Option.map_none] at h2
  obtain ⟨v, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  rw [h3, Var.lock_eq h4 rfl]
  cases w; cases ha; rfl

/-- A static pointer, where a function holds it: the
objects of static storage duration are assigned there, so it is null or points to
an object of its type all of which is assigned, allocated before the
function's own (`PointeeN`). -/
theorem StaticIn.pointee_live {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : GlobOK ctx G) (hgo : Scope.globsLive G Δ = true) {U : CType} {c : Bool}
    {q : Pointer} (h : StaticIn ctx.dm ctx.tenv ctx.globals G U c q) : PointeeN ctx.dm ctx.tenv Θ N m U c q := by
  rcases h with rfl | ⟨i, w, x, id, base, o, h1, h2, hnp, hfz, hinit, hadr, hs, rfl, hro⟩
  · exact .inl rfl
  have hel : Δ.length - G.length = env.length := by
    have := hg.1.length
    rw [List.length_append] at this
    have := hG.len
    omega
  have h1' := Scope.globsLive_at hgo h1 hadr
  rw [hel] at h1'
  obtain ⟨id', hslot⟩ := (Vars.drop (news := env) hg.1).slot_at h1' h2 hadr
  obtain ⟨hty, hh⟩ := (Slot.obj_iff (Var.not_isPtr_ty hnp) hfz).1 hslot
  have hid : id' = id := by
    obtain ⟨a, S, A, -, hp, -⟩ := hh
    cases hp; rfl
  subst hid
  refine .inr ⟨id', base, o, hg.glob id' (mem_ids_of_getElem h2), rfl, by rw [hty]; exact hs, ?_⟩
  rw [hty]
  exact (hh.mono fun o _ _ _ => Var.ini_of_init hinit o).mono_ro hro

omit [PtrInv] in
/-- A pointer to a function is no pointer to an object. -/
theorem FunPt.isFn {U : CType} {q : Pointer} (h : FunPt ctx U q) : isFn U = true := by
  obtain ⟨_, _, fd, -, -, -, rfl, -⟩ := h
  rfl

/-- A static pointer to a function type points to a function, if it is not null: no object has such a part. -/
theorem StaticP.fn {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : GlobOK ctx G) (hgo : Scope.globsLive G Δ = true) {U : CType} {c : Bool} {q : Pointer}
    (h : StaticP ctx G U c q) (hn : q ≠ Pointer.null) (hU : isFn U = true) : FunPt ctx U q := by
  rcases h with h | h
  · obtain ⟨id, base, o, -, -, hs, hh⟩ := (h.pointee_live hg hG hgo).resolve_left hn
    have := holdsG_sub_wf hh hs
    cases U <;> first | (cases hU; done) | cases this
  · exact h

omit [PtrInv] in
/-- A function of the program is one that runs (`FunMem`). -/
theorem FunOK.pt {U : CType} {p : Pointer} (h : FunOK ctx funs U p) {m : Mem} (hm : FunMem ctx funs m) : FunPt ctx U p := by
  obtain ⟨g, fd, hfd, hp, hty, hcs⟩ := h
  obtain ⟨p', id, a, h1, h2, h3, -⟩ := hm.1 g fd hfd
  rw [hp] at h1
  cases h1
  exact ⟨g, id, fd, hp, h2, h3, hty, hcs⟩

/-- A static pointer to an object type (`StaticIn.pointee_live`). -/
theorem StaticP.pointee_live {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : GlobOK ctx G) (hgo : Scope.globsLive G Δ = true) {U : CType} {c : Bool}
    {q : Pointer} (h : StaticP ctx G U c q) (hU : isFn U = false) : PointeeN ctx.dm ctx.tenv Θ N m U c q := by
  rcases h with h | h
  · exact h.pointee_live hg hG hgo
  · rw [h.isFn] at hU; cases hU

/-- A static pointer may be compared (§6.2.4p2), and stored (§6.2.6.1). -/
theorem StaticP.live {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : GlobOK ctx G) (hgo : Scope.globsLive G Δ = true) {U : CType} {c : Bool}
    {q : Pointer} (h : StaticP ctx G U c q) : LiveP m q ∧ q.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  rcases h with h | ⟨g, _, _, h1, -⟩
  · have := h.pointee_live hg hG hgo
    exact ⟨this.live, this.addr_lt⟩
  · obtain ⟨id, a, h2, h3, h4, -, h5, h6⟩ := hg.2.2.2 g q h1
    refine ⟨fun i e => ?_, by rw [← h4]; exact h5⟩
    rw [h2] at e
    cases e
    exact ⟨a, h3, h6⟩

/-- It is aligned for the type that it points to (§6.2.8p1), if that is an object type. -/
theorem StaticP.aligned {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : GlobOK ctx G) (hgo : Scope.globsLive G Δ = true) {U : CType} {c : Bool}
    {q : Pointer} (h : StaticP ctx G U c q) {s al : Nat} (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) :
    q.addr % al = 0 := by
  rcases h with h | h
  · exact (h.pointee_live hg hG hgo).aligned hU
  · have := h.isFn
    cases U <;> first | (cases this; done) | cases hU

/-- The same, where the objects of static storage duration are as at the start of each function. -/
theorem StaticP.pointee {m : Mem} {Δ : Scope} {env : Env} (hg : Good ctx funs Θ N m Δ env)
    (hG : GlobOK ctx G) (hgo : Scope.globsOk G Δ = true) {U : CType} {c : Bool}
    {q : Pointer} (h : StaticP ctx G U c q) (hU : isFn U = false) : PointeeN ctx.dm ctx.tenv Θ N m U c q :=
  h.pointee_live hg hG (Scope.globsLive_of hgo) hU

end

end safecc.Safe
