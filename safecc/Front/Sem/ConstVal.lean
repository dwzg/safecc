-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Basic
import safecc.C.Interp
import safecc.Front.Sem.TEnv

/-!
# The constants of the elaborator and the core

The elaborator folds the constant expressions of the initializers of
objects with static storage duration (§6.6, §6.7.9p4) with
`Elab.constVal` and `Elab.constAddr`, and program start-up stores what
they fold to. The theorem (`constVal_eval`, `constAddr_eval`): when the
core interpreter evaluates a core expression that the elaborator folds,
it leaves memory as it is and its value is the constant (`CValIs`).
Partial correctness: nothing is said when the evaluation fails.

The folding of a member of an address constant with no object (as in
`&((struct s *)0)->m`, §6.6p9) takes the address modulo the address
space, as the core does (`Interp.memberPtr`). It once did not, and the
proof found it: in `!&((struct s *)(size_t)-1)->m`, with `m` at offset 1,
the elaborator folded the address `2^(8 · sizeof(void *))` and the result
0, while the core computes the address 0 and the result 1.

`CValIs.encodePtr_some` and `CValIs.encodePtr_none` relate the pointers to
the bytes program start-up stores (`startup`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

theorem st_bind_ok {σ ε α β : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {m m' : σ} {b : β} :
    (x >>= f) m = .ok (b, m') ↔ ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m') := by
  simp only [bind, StateT.bind, Except.bind]
  cases x m with
  | error e => simp
  | ok p =>
    obtain ⟨a, s⟩ := p
    refine ⟨fun h => ⟨a, s, rfl, h⟩, ?_⟩
    rintro ⟨a1, m1, h1, h2⟩
    cases h1
    exact h2

theorem st_pure_ok {σ ε α : Type} {a b : α} {m m' : σ} :
    (pure a : StateT σ (Except ε) α) m = .ok (b, m') ↔ a = b ∧ m = m' := by
  simp [pure, StateT.pure, Except.pure]

theorem act_ok {α : Type} {x : Act α} {m m' : Mem} {a : α} :
    act x m = .ok (a, m') ↔ x m = .ok (a, m') := by
  unfold act
  cases x m <;> simp

theorem throw_ok {σ ε α : Type} {e : ε} {m m' : σ} {a : α} :
    (throw e : StateT σ (Except ε) α) m = .ok (a, m') ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind]


theorem liftUB_ok {α : Type} {x : Except UB α} {m m' : Mem} {a : α} :
    liftUB x m = .ok (a, m') ↔ x = .ok a ∧ m' = m := by
  unfold liftUB
  cases x with
  | error u => simp only [throw_ok]; simp
  | ok b =>
    simp only [st_pure_ok, Except.ok.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

theorem stuck_ok {α : Type} {s : String} {m m' : Mem} {a : α} :
    (stuck s : Act α) m = .ok (a, m') ↔ False := throw_ok

theorem asIntOf_ok {k : IntKind} {v : Value} {m m' : Mem} {x : Int}
    (h : asIntOf k v m = .ok (x, m')) : v = .int k x ∧ m' = m := by
  unfold asIntOf at h
  split at h
  · split at h
    · simp only [st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp_all
    · simp [stuck_ok] at h
  · simp [throw_ok] at h
  · simp [stuck_ok] at h

theorem asInt_ok {v : Value} {m m' : Mem} {x : Int}
    (h : asInt v m = .ok (x, m')) : (∃ k, v = .int k x) ∧ m' = m := by
  unfold asInt at h
  split at h
  · simp only [st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · simp [throw_ok] at h
  · simp [stuck_ok] at h

theorem asPtr_ok {v : Value} {m m' : Mem} {p : Pointer}
    (h : asPtr v m = .ok (p, m')) : v = .ptr p ∧ m' = m := by
  unfold asPtr at h
  split at h
  · simp only [st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · simp [throw_ok] at h
  · simp [stuck_ok] at h

theorem ptrEq_ok {m : Mem} {p q : Pointer} {b : Bool} (h : m.ptrEq p q = .ok b) :
    b = (p.addr == q.addr) := by
  unfold Mem.ptrEq at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact h.symm

theorem truth_int_ok {k : IntKind} {x : Int} {m m' : Mem} {b : Bool}
    (h : truth (.int k x) m = .ok (b, m')) : b = (x != 0) ∧ m' = m := by
  unfold truth at h
  simp only [st_pure_ok] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem truth_ptr_ok {p : Pointer} {m m' : Mem} {b : Bool}
    (h : truth (.ptr p) m = .ok (b, m')) : b = !(p.addr == 0) ∧ m' = m := by
  unfold truth at h
  simp only [st_bind_ok, liftUB_ok, st_pure_ok] at h
  obtain ⟨a, m1, hg, e, m2, ⟨he, rfl⟩, rfl, rfl⟩ := h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  rw [ptrEq_ok he]
  simp [Pointer.null]


/-- Exposing an allocation that is exposed already changes nothing. -/
theorem expose_exposed {m : Mem} {id : AllocId} {a : Allocation} (h : m.allocs[id]? = some a)
    (he : a.exposed = true) : m.expose [id] = m := by
  unfold Mem.expose
  suffices hs : (m.allocs.zipIdx.map fun (a, i) =>
      if [id].contains i then { a with exposed := true } else a) = m.allocs by
    rw [hs]
  conv => rhs; rw [← List.zipIdx_map_fst 0 m.allocs]
  refine List.map_congr_left fun ⟨b, i⟩ hm => ?_
  obtain ⟨hi, hb⟩ := List.mem_zipIdx' hm
  by_cases hid : i = id
  · subst hid
    rw [List.getElem?_eq_getElem hi, Option.some.injEq, ← hb] at h
    subst h
    cases b
    simp only at he
    simp [he]
  · simp [hid]

/-- The provenance an integer-to-pointer conversion recovers is that of an
exposed allocation (§6.3.2.3p5, TS 6010). -/
theorem recoverProvenance_exposed {m : Mem} {v : Nat} {id : AllocId}
    (h : m.recoverProvenance v = .alloc id) : ∃ a, m.allocs[id]? = some a ∧ a.exposed = true := by
  unfold Mem.recoverProvenance at h
  split at h
  · rename_i a i hf
    cases h
    have hp := List.find?_some hf
    obtain ⟨hi, hb⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some hf)
    refine ⟨a, hb ▸ List.getElem?_eq_getElem hi, ?_⟩
    simp only [Bool.and_eq_true] at hp
    exact hp.1.1.1.1
  · cases h

theorem intToPtr_addr (m : Mem) (v : Nat) : (m.intToPtr v).addr = v := by
  unfold Mem.intToPtr
  split
  · subst_vars; rfl
  · rfl

theorem intToPtr_exposed {m : Mem} {v : Nat} {id : AllocId}
    (h : (m.intToPtr v).prov = .alloc id) : ∃ a, m.allocs[id]? = some a ∧ a.exposed = true := by
  unfold Mem.intToPtr at h
  split at h
  · cases h
  · exact recoverProvenance_exposed h

theorem ptrAdd_ok {m : Mem} {p q : Pointer} {n : Int} {s : Nat} (h : m.ptrAdd p n s = .ok q) :
    q.prov = p.prov ∧ (q.addr : Int) = p.addr + n * s := by
  unfold Mem.ptrAdd at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨rfl, ?_⟩
        simp only
        omega

theorem lookupVar_ok {B : Type} {ctx : Ctx B} {env : Env} {x : Ident} {m m' : Mem} {p : Pointer}
    (h : lookupVar ctx env x m = .ok (p, m')) :
    (env.lookup x <|> ctx.globals.lookup x) = some p ∧ m' = m := by
  unfold lookupVar at h
  cases hl : (env.lookup x <|> ctx.globals.lookup x) with
  | none => simp only [hl, stuck_ok] at h
  | some r => simp only [hl, st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp

theorem funcVal_ok {B : Type} {ctx : Ctx B} {f : Ident} {m m' : Mem} {w : Value}
    (h : funcVal ctx f m = .ok (w, m')) : ∃ p, ctx.funPtrs.lookup f = some p ∧ w = .ptr p ∧ m' = m := by
  unfold funcVal at h
  cases hl : ctx.funPtrs.lookup f with
  | none => simp only [hl, stuck_ok] at h
  | some r => simp only [hl, st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp

theorem memberPtr_ok {B : Type} {ctx : Ctx B} {p q : Pointer} {k : CompositeKind} {tag f : String}
    {m m' : Mem} (h : memberPtr ctx p k tag f m = .ok (q, m')) :
    ∃ o t, memberOffset? ctx.tenv k tag f = some (o, t) ∧
      q = { p with addr := (p.addr + o) % 2 ^ (8 * ctx.dm.sizeofPointer) } ∧ m' = m := by
  unfold memberPtr at h
  cases hl : memberOffset? ctx.tenv k tag f with
  | none => simp only [hl, stuck_ok] at h
  | some r =>
    obtain ⟨o, t⟩ := r
    simp only [hl, st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp


theorem get_ok {m m' a : Mem} :
    (get : Act Mem) m = .ok (a, m') ↔ a = m ∧ m' = m := by
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

theorem sizeAlignOf_ok {B : Type} {ctx : Ctx B} {t : CType} {m m' : Mem} {r : Nat × Nat}
    (h : sizeAlignOf ctx t m = .ok (r, m')) : sizeAlign ctx.dm ctx.tenv t = some r ∧ m' = m := by
  unfold sizeAlignOf at h
  cases hl : sizeAlign ctx.dm ctx.tenv t with
  | none => simp only [hl, stuck_ok] at h
  | some r' => simp only [hl, st_pure_ok] at h; obtain ⟨rfl, rfl⟩ := h; simp

theorem ptrAddVal_ok {B : Type} {ctx : Ctx B} {elem : CType} {p : Pointer} {v w : Value}
    {m m' : Mem} (h : ptrAddVal ctx elem p v m = .ok (w, m')) :
    ∃ k n s a q, v = .int k n ∧ sizeAlign ctx.dm ctx.tenv elem = some (s, a) ∧
      m.ptrAdd p n s = .ok q ∧ w = .ptr q ∧ m' = m := by
  unfold ptrAddVal at h
  simp only [st_bind_ok, st_pure_ok, liftUB_ok, get_ok] at h
  obtain ⟨n, m1, h1, ⟨s, a⟩, m2, h2, m3, m4, ⟨rfl, rfl⟩, q, m5, ⟨hq, rfl⟩, rfl, rfl⟩ := h
  obtain ⟨⟨k, rfl⟩, rfl⟩ := asInt_ok h1
  obtain ⟨hs, rfl⟩ := sizeAlignOf_ok h2
  exact ⟨k, n, s, a, q, rfl, hs, hq, rfl, rfl⟩


theorem castVal_int_int {B : Type} {ctx : Ctx B} {k k' : IntKind} {x : Int} {m m' : Mem}
    {w : Value} (h : castVal ctx (.int k) (.int k' x) m = .ok (w, m')) :
    w = .int k (ctx.dm.convert k x) ∧ m' = m := by
  unfold castVal at h
  simp only [st_pure_ok] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem castVal_ptr_int {B : Type} {ctx : Ctx B} {t : Quals} {t' : CType} {k : IntKind} {x : Int}
    {m m' : Mem} {w : Value} (h : castVal ctx (.pointer t t') (.int k x) m = .ok (w, m')) :
    w = .ptr (m.intToPtr (ctx.dm.convert .ulong x).toNat) ∧ m' = m := by
  unfold castVal at h
  simp only [st_bind_ok, st_pure_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem castVal_ptr_ptr {B : Type} {ctx : Ctx B} {t : Quals} {t' : CType} {p : Pointer}
    {m m' : Mem} {w : Value} (h : castVal ctx (.pointer t t') (.ptr p) m = .ok (w, m')) :
    w = .ptr p ∧ m' = m := by
  unfold castVal at h
  cases hs : sizeAlign ctx.dm ctx.tenv t' with
  | none => simp only [hs, st_pure_ok] at h; exact ⟨h.1.symm, h.2.symm⟩
  | some r =>
    simp only [hs] at h
    split at h
    · simp [throw_ok] at h
    · simp only [st_pure_ok] at h; exact ⟨h.1.symm, h.2.symm⟩


/-- A pointer whose provenance, if any, is that of an exposed allocation:
converting it to an integer exposes nothing new (§6.3.2.3p6, TS 6010). -/
def ExposedPtr (m : Mem) (q : Pointer) : Prop :=
  ∀ id, q.prov = .alloc id → ∃ a, m.allocs[id]? = some a ∧ a.exposed = true

theorem exposeAddr_ok {q : Pointer} {m m' : Mem} {a : Nat} (hx : ExposedPtr m q)
    (h : exposeAddr q m = .ok (a, m')) : a = q.addr ∧ m' = m := by
  unfold exposeAddr at h
  simp only [st_bind_ok, st_pure_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, m2, hs, rfl, rfl⟩ := h
  simp only [set, MonadStateOf.set, StateT.set, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at hs
  obtain ⟨-, rfl⟩ := hs
  unfold Mem.ptrToInt
  cases hp : q.prov with
  | empty => simp
  | alloc id =>
    obtain ⟨b, hb, he⟩ := hx id hp
    simp [expose_exposed hb he]

theorem castVal_int_ptr {B : Type} {ctx : Ctx B} {k : IntKind} {q : Pointer} {m m' : Mem}
    {w : Value} (hx : ExposedPtr m q) (h : castVal ctx (.int k) (.ptr q) m = .ok (w, m')) :
    m' = m ∧ (k = .bool → w = .int .bool (if q.addr = 0 then 0 else 1)) ∧
      (k ≠ .bool → ctx.dm.inRange k q.addr ∧ w = .int k q.addr) := by
  unfold castVal at h
  cases k
  case bool =>
    simp only [st_bind_ok, st_pure_ok] at h
    obtain ⟨b, m1, hb, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := truth_ptr_ok hb
    refine ⟨rfl, fun _ => ?_, fun h => absurd rfl h⟩
    by_cases h0 : q.addr = 0 <;> simp [h0]
  all_goals
    simp only [st_bind_ok] at h
    obtain ⟨a, m1, ha, h⟩ := h
    obtain ⟨rfl, rfl⟩ := exposeAddr_ok hx ha
    split at h
    · rename_i hr
      simp only [st_pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, fun h => ?_, fun _ => ⟨?_, rfl⟩⟩
      · cases h
      · simpa using hr
    · simp [throw_ok] at h


/-! ## Constants and the values of the core -/

/-- The size of the address space, `2^(8 · sizeof(void *))`: the core takes
the address of a member modulo it (`Interp.memberPtr`). -/
def ptrMod (dm : DataModel) : Int := 2 ^ (8 * dm.sizeofPointer)

/-- What a constant of the elaborator (§6.6) is as a value of the core:
an integer constant is the integer (§6.6p6); an address constant (§6.6p9)
is a pointer: for a null base, the pointer whose address is the offset
(§6.3.2.3p3, p5); for the address of an object with static storage
duration or a function `x`, a pointer with the provenance of `x` whose
address is that of `x` plus the offset, modulo the address space. A
`long double` constant is not a value of the core. -/
def CValIs {B : Type} (ctx : Ctx B) : CVal → Value → Prop
  | .int k v, w => w = .int k v
  | .addr none off, w => ∃ q : Pointer, w = .ptr q ∧ (q.addr : Int) = off
  | .addr (some x) off, w => ∃ p q : Pointer,
      (ctx.globals.lookup x <|> ctx.funPtrs.lookup x) = some p ∧ w = .ptr q ∧
        q.prov = p.prov ∧ (q.addr : Int) % ptrMod ctx.dm = (p.addr + off) % ptrMod ctx.dm
  | .quad _, _ => True

/-- What the induction carries besides `CValIs`: a pointer with a null
base has the provenance of an exposed allocation, if any (§6.3.2.3p5,
TS 6010), so that converting it back to an integer leaves memory as it
is. -/
def CExp (m : Mem) : CVal → Value → Prop
  | .addr none _, .ptr q => ExposedPtr m q
  | _, _ => True

theorem truth_cval {B : Type} {ctx : Ctx B} {c : CVal} {w : Value} {t b : Bool} {m m' : Mem}
    (hc : CValIs ctx c w) (ht : c.truth = some t) (h : truth w m = .ok (b, m')) :
    b = t ∧ m' = m := by
  cases c with
  | int k v =>
    simp only [CValIs] at hc
    subst hc
    simp only [CVal.truth, Option.some.injEq] at ht
    obtain ⟨rfl, rfl⟩ := truth_int_ok h
    exact ⟨ht, rfl⟩
  | addr base off =>
    cases base with
    | none =>
      obtain ⟨q, rfl, hq⟩ := hc
      simp only [CVal.truth, Option.some.injEq] at ht
      obtain ⟨rfl, rfl⟩ := truth_ptr_ok h
      subst ht
      refine ⟨?_, rfl⟩
      subst hq
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, bne_iff_ne
        ]
      omega
    | some x => simp [CVal.truth] at ht
  | quad _ => simp [CVal.truth] at ht


theorem nat_lt_ptrMod {dm : DataModel} {a : Nat} (h : (a : Int) < ptrMod dm) :
    a < 2 ^ (8 * dm.sizeofPointer) := by
  unfold ptrMod at h
  exact_mod_cast h

theorem ptrKind_cases (dm : DataModel) :
    ptrKind dm = .int ∨ ptrKind dm = .long ∨ ptrKind dm = .llong := by
  unfold ptrKind kindOfSize
  simp only [List.find?]
  repeat' split
  all_goals simp

/-- Converting an integer to a pointer takes it modulo the size of
`unsigned long` in the core and of `size_t` in the elaborator (§6.3.2.3p5,
implementation-defined): the same when the two have the same size. -/
theorem convert_sizeKind {dm : DataModel} (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (x : Int) : ((dm.convert .ulong x).toNat : Int) = dm.convert (sizeKind dm) x := by
  have hu : dm.convert (sizeKind dm) x = x % 2 ^ (8 * dm.sizeofLong) := by
    rw [← hsz]
    unfold sizeKind
    rcases ptrKind_cases dm with h | h | h <;> rw [h] <;> rfl
  have hl : dm.convert .ulong x = x % 2 ^ (8 * dm.sizeofLong) := rfl
  rw [hu, hl]
  have : (0 : Int) ≤ x % 2 ^ (8 * dm.sizeofLong) :=
    Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
  omega

theorem CValIs.ptr {B : Type} {ctx : Ctx B} {b : Option Ident} {off : Int} {v : Value}
    (h : CValIs ctx (.addr b off) v) : ∃ q, v = .ptr q := by
  cases b with
  | none => obtain ⟨q, rfl, -⟩ := h; exact ⟨q, rfl⟩
  | some x => obtain ⟨-, q, -, rfl, -⟩ := h; exact ⟨q, rfl⟩

section
variable {dm : DataModel} {tenv : TypeEnv} {static : Ident → Bool} {ctx : Ctx Stmt} {env : Env}

/-- The conclusion for an rvalue. -/
def RvOk (dm : DataModel) (tenv : TypeEnv) (static : Ident → Bool) (ctx : Ctx Stmt) (env : Env)
    (fuel : Nat) : Prop :=
  ∀ e c w m m', Elab.constVal dm tenv static e = some c →
    evalRv ctx env fuel e m = .ok (w, m') → m' = m ∧ CValIs ctx c w ∧ CExp m c w

/-- The conclusion for an lvalue. -/
def LvOk (dm : DataModel) (tenv : TypeEnv) (static : Ident → Bool) (ctx : Ctx Stmt) (env : Env)
    (fuel : Nat) : Prop :=
  ∀ e b off p m m', constAddr dm tenv static e = some (b, off) →
    evalLv ctx env fuel e m = .ok (p, m') →
      m' = m ∧ CValIs ctx (.addr b off) (.ptr p) ∧ CExp m (.addr b off) (.ptr p)

theorem lv_ok (hdm : ctx.dm = dm) (hte : TExt tenv ctx.tenv) (hst : ∀ x, static x = true → env.lookup x = none)
    {n : Nat} (hR : RvOk dm tenv static ctx env n) (hL : LvOk dm tenv static ctx env n) :
    LvOk dm tenv static ctx env (n + 1) := by
  intro e b off p m m' hc he
  cases e with
  | var x =>
    simp only [constAddr] at hc
    split at hc
    · rename_i hs
      cases hc
      simp only [evalLv, act_ok] at he
      obtain ⟨hl, rfl⟩ := lookupVar_ok he
      rw [hst x hs] at hl
      refine ⟨rfl, ⟨p, p, ?_, rfl, rfl, by simp⟩, trivial⟩
      have hg : ctx.globals.lookup x = some p := by simpa using hl
      rw [hg]
      rfl
    · cases hc
  | deref e =>
    simp only [constAddr] at hc
    split at hc
    · rename_i b' off' hv
      cases hc
      simp only [evalLv, st_bind_ok, act_ok] at he
      obtain ⟨v, m1, hv1, hp⟩ := he
      obtain ⟨rfl, rfl⟩ := asPtr_ok hp
      exact hR e _ _ m _ hv hv1
    · cases hc
  | member e k tag f =>
    simp only [constAddr] at hc
    split at hc
    · rename_i off' o t ha ho
      cases hc
      simp only [evalLv, st_bind_ok, act_ok] at he
      obtain ⟨q, m1, hq, hp⟩ := he
      obtain ⟨o', t', ho', rfl, rfl⟩ := memberPtr_ok hp
      rw [memberOffset_ext hte ho] at ho'
      cases ho'
      obtain ⟨rfl, ih, hx⟩ := hL e none off' q m _ ha hq
      refine ⟨rfl, ?_⟩
      obtain ⟨q', hq', hqa⟩ := ih
      cases hq'
      refine ⟨⟨_, rfl, ?_⟩, fun id h => hx id h⟩
      simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_pow, hqa, hdm]
      rfl
    · rename_i b' off' o t hn ha ho
      cases hc
      simp only [evalLv, st_bind_ok, act_ok] at he
      obtain ⟨q, m1, hq, hp⟩ := he
      obtain ⟨o', t', ho', rfl, rfl⟩ := memberPtr_ok hp
      rw [memberOffset_ext hte ho] at ho'
      cases ho'
      obtain ⟨rfl, ih, hx⟩ := hL e b off' q m _ ha hq
      refine ⟨rfl, ?_⟩
      cases b with
      | none => simp_all
      | some x =>
        obtain ⟨p0, q', hl, hq', hpv, hqa⟩ := ih
        cases hq'
        refine ⟨⟨p0, _, hl, rfl, hpv, ?_⟩, trivial⟩
        simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_pow]
        rw [show ((2 : Nat) : Int) ^ (8 * ctx.dm.sizeofPointer) = ptrMod ctx.dm from rfl,
          Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.emod_add_emod, hqa,
          Int.emod_add_emod, Int.add_assoc]
    · cases hc
  | _ => simp [constAddr] at hc

/-- The context has no function for a floating operation that could be
called: at the name of one there is no function, or its pointer
designates none (`Ctx.funcs`). So a constant expression with such an
operation, which the elaborator folds, has no value in the context. -/
def NoHelper (ctx : Ctx Stmt) : Prop :=
  ∀ f p, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = some p →
    ∀ id, p.prov = .alloc id → ctx.funcs.lookup id = none

theorem NoHelper.of_none {ctx : Ctx Stmt}
    (h : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none) : NoHelper ctx :=
  fun f p hf hp => by rw [h f hf] at hp; cases hp

/-- A call through the pointer of such a function gives nothing. -/
theorem NoHelper.call {ctx : Ctx Stmt} (h : NoHelper ctx) {f : Ident} {p : Pointer}
    (hf : f.startsWith Fp.pre = true) (hp : ctx.funPtrs.lookup f = some p) {n : Nat} {fty : CType}
    {vs : List Value} {m : Mem} {r : Value × Mem} :
    ¬ callFun ctx n fty (.ptr p) vs m = .ok r := by
  intro hc
  obtain ⟨r, m'⟩ := r
  cases n with
  | zero => rw [callFun] at hc; cases hc
  | succ n =>
    simp only [callFun, st_bind_ok, act_ok] at hc
    obtain ⟨x, m1, hx, -⟩ := hc
    unfold enterFun at hx
    simp only [st_bind_ok] at hx
    obtain ⟨q, m2, hq, fd, m3, hl, -⟩ := hx
    obtain ⟨hv, rfl⟩ := asPtr_ok hq
    cases hv
    unfold lookupFun at hl
    cases hpv : p.prov with
    | empty => simp only [hpv] at hl; cases hl
    | alloc id =>
      simp only [hpv, h f p hf hp id hpv, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure] at hl
      cases hl

theorem rv_ok (hdm : ctx.dm = dm) (hte : TExt tenv ctx.tenv)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hgf : ∀ x p, ctx.funPtrs.lookup x = some p → ctx.globals.lookup x = none)
    (hfp : NoHelper ctx)
    {n : Nat} (hR : RvOk dm tenv static ctx env n) (hL : LvOk dm tenv static ctx env n) :
    RvOk dm tenv static ctx env (n + 1) := by
  intro e c w m m' hc he
  cases e with
  | intConst k v =>
    simp only [Elab.constVal] at hc
    split at hc
    · rename_i hr
      cases hc
      simp only [evalRv, act_ok, Interp.constVal, hdm] at he
      simp only [hr, ↓reduceIte, st_pure_ok] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl, trivial⟩
    · cases hc
  | nullPtr t =>
    simp only [Elab.constVal, Option.some.injEq] at hc
    subst hc
    simp only [evalRv, st_pure_ok] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, ⟨_, rfl, rfl⟩, fun id h => by simp [Pointer.null] at h⟩
  | addrOf e =>
    simp only [Elab.constVal] at hc
    obtain ⟨⟨b, off⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
    simp only [evalRv, st_bind_ok, st_pure_ok] at he
    obtain ⟨p, m1, hp, rfl, rfl⟩ := he
    exact hL e b off p m _ ha hp
  | decay e =>
    simp only [Elab.constVal] at hc
    obtain ⟨⟨b, off⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
    simp only [evalRv, st_bind_ok, st_pure_ok] at he
    obtain ⟨p, m1, hp, rfl, rfl⟩ := he
    exact hL e b off p m _ ha hp
  | funcAddr f =>
    simp only [Elab.constVal, Option.some.injEq] at hc
    subst hc
    simp only [evalRv, act_ok] at he
    obtain ⟨p, hp, rfl, rfl⟩ := funcVal_ok he
    refine ⟨rfl, ⟨p, p, ?_, rfl, rfl, by simp⟩, trivial⟩
    rw [hgf f p hp]
    simpa using hp
  | unop op k e =>
    simp only [Elab.constVal] at hc
    split at hc
    · rename_i k' v hv
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, h2⟩ := he
      obtain ⟨rfl, rfl, -⟩ := hR e _ _ m _ hv h1
      unfold unopVal at h2
      simp only [st_bind_ok] at h2
      obtain ⟨x, m2, hx, h3⟩ := h2
      obtain ⟨hk, rfl⟩ := asIntOf_ok hx
      cases hk
      cases op with
      | neg =>
        simp only [st_bind_ok, liftUB_ok, st_pure_ok] at h3
        obtain ⟨y, m3, ⟨hy, rfl⟩, rfl, rfl⟩ := h3
        simp only [← hdm, hy, okVal, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨rfl, rfl, trivial⟩
      | bnot =>
        simp only [st_pure_ok] at h3
        obtain ⟨rfl, rfl⟩ := h3
        simp only [Option.some.injEq] at hc
        subst hc
        rw [hdm]
        exact ⟨rfl, rfl, trivial⟩
    · cases hc
  | lnot e =>
    simp only [Elab.constVal] at hc
    split at hc
    · rename_i t ht
      cases hc
      obtain ⟨c1, hv, ht⟩ := Option.bind_eq_some_iff.mp ht
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, h2⟩ := he
      obtain ⟨rfl, hc1, -⟩ := hR e _ _ m _ hv h1
      unfold lnotVal at h2
      simp only [st_bind_ok, st_pure_ok] at h2
      obtain ⟨b, m2, hb, rfl, rfl⟩ := h2
      obtain ⟨rfl, rfl⟩ := truth_cval hc1 ht hb
      refine ⟨rfl, ?_, trivial⟩
      cases b <;> rfl
    · cases hc
  | binop op k a b =>
    simp only [Elab.constVal] at hc
    split at hc
    · rename_i k1 x k2 y ha hb
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, x', m2, hx, v2, m3, h2, h3⟩ := he
      obtain ⟨rfl, rfl, -⟩ := hR a _ _ m _ ha h1
      obtain ⟨hk, rfl⟩ := asIntOf_ok hx
      cases hk
      obtain ⟨rfl, rfl, -⟩ := hR b _ _ _ _ hb h2
      unfold binopVal at h3
      simp only [st_bind_ok, liftUB_ok, st_pure_ok] at h3
      obtain ⟨y', m4, hy, z, m5, ⟨hz, rfl⟩, rfl, rfl⟩ := h3
      by_cases hs : op.isShift = true
      · simp only [hs, ↓reduceIte] at hy
        obtain ⟨⟨_, h⟩, rfl⟩ := asInt_ok hy
        cases h
        simp only [← hdm, hz, okVal, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨rfl, rfl, trivial⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy
        obtain ⟨h, rfl⟩ := asIntOf_ok hy
        cases h
        simp only [← hdm, hz, okVal, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨rfl, rfl, trivial⟩
    · cases hc
  | cmp op k a b =>
    simp only [Elab.constVal] at hc
    split at hc
    · rename_i k1 x k2 y ha hb
      cases hc
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, x', m2, hx, v2, m3, h2, h3⟩ := he
      obtain ⟨rfl, rfl, -⟩ := hR a _ _ m _ ha h1
      obtain ⟨hk, rfl⟩ := asIntOf_ok hx
      cases hk
      obtain ⟨rfl, rfl, -⟩ := hR b _ _ _ _ hb h2
      unfold cmpVal at h3
      simp only [st_bind_ok, st_pure_ok] at h3
      obtain ⟨y', m4, hy, rfl, rfl⟩ := h3
      obtain ⟨h, rfl⟩ := asIntOf_ok hy
      cases h
      exact ⟨rfl, rfl, trivial⟩
    · cases hc
  | ptrAdd elem a b =>
    simp only [Elab.constVal] at hc
    split at hc
    · rename_i bs off k1 i s al ha hb hs
      cases hc
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, q, m2, hq, v2, m3, h2, h3⟩ := he
      obtain ⟨rfl, ih1, hx1⟩ := hR a _ _ m _ ha h1
      obtain ⟨rfl, rfl⟩ := asPtr_ok hq
      obtain ⟨rfl, rfl, -⟩ := hR b _ _ _ _ hb h2
      obtain ⟨k', n', s', al', r, hv, hs', hr, rfl, rfl⟩ := ptrAddVal_ok h3
      cases hv
      rw [hdm, sizeAlign_ext hte _ hs] at hs'
      cases hs'
      obtain ⟨hprov, haddr⟩ := ptrAdd_ok hr
      refine ⟨rfl, ?_⟩
      cases bs with
      | none =>
        obtain ⟨q', hq', hqa⟩ := ih1
        cases hq'
        exact ⟨⟨r, rfl, by omega⟩, fun id h => hx1 id (hprov ▸ h)⟩
      | some x =>
        obtain ⟨p0, q', hl, hq', hpv, hqa⟩ := ih1
        cases hq'
        refine ⟨⟨p0, r, hl, rfl, hprov.trans hpv, ?_⟩, trivial⟩
        rw [haddr, ← Int.emod_add_emod, hqa, Int.emod_add_emod, Int.add_assoc]
    · cases hc
  | cast src dst e =>
    simp only [Elab.constVal] at hc
    simp only [evalRv, st_bind_ok, act_ok] at he
    obtain ⟨v, m1, h1, h2⟩ := he
    split at hc
    · rename_i k k' x hv
      cases hc
      obtain ⟨rfl, rfl, -⟩ := hR e _ _ m _ hv h1
      obtain ⟨rfl, rfl⟩ := castVal_int_int h2
      rw [hdm]
      exact ⟨rfl, rfl, trivial⟩
    · rename_i k off hv
      obtain ⟨rfl, ⟨q, rfl, hqa⟩, hx⟩ := hR e _ _ m _ hv h1
      obtain ⟨rfl, hb, hnb⟩ := castVal_int_ptr hx h2
      split at hc
      · rename_i hk
        subst hk
        cases hc
        rw [hb rfl]
        refine ⟨rfl, ?_, trivial⟩
        by_cases h0 : q.addr = 0
        · have : off = 0 := by omega
          simp [CValIs, h0, this]
        · have : off ≠ 0 := by omega
          simp [CValIs, h0, this]
      · rename_i hk
        split at hc
        · cases hc
          obtain ⟨-, rfl⟩ := hnb hk
          exact ⟨rfl, by simp [CValIs, hqa], trivial⟩
        · cases hc
    · rename_i q t k x hv
      cases hc
      obtain ⟨rfl, rfl, -⟩ := hR e _ _ m _ hv h1
      obtain ⟨rfl, rfl⟩ := castVal_ptr_int h2
      refine ⟨rfl, ⟨_, rfl, ?_⟩, fun id h => intToPtr_exposed h⟩
      rw [intToPtr_addr, ← convert_sizeKind hsz, hdm]
    · rename_i q t b off hv
      cases hc
      obtain ⟨rfl, ih, hx⟩ := hR e _ _ m _ hv h1
      obtain ⟨q', rfl⟩ := ih.ptr
      obtain ⟨rfl, rfl⟩ := castVal_ptr_ptr h2
      exact ⟨rfl, ih, hx⟩
    · cases hc
  | logAnd a b =>
    simp only [Elab.constVal] at hc
    simp only [evalRv, st_bind_ok, act_ok] at he
    obtain ⟨v1, m1, h1, t1, m2, ht1, h3⟩ := he
    split at hc
    · rename_i ha
      cases hc
      obtain ⟨c1, hc1, ht⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨rfl, ih1, -⟩ := hR a c1 v1 m _ hc1 h1
      obtain ⟨rfl, rfl⟩ := truth_cval ih1 ht ht1
      simp only [Bool.false_eq_true, ↓reduceIte, st_pure_ok] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, trivial⟩
    · rename_i ha
      obtain ⟨c1, hc1, ht⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨rfl, ih1, -⟩ := hR a c1 v1 m _ hc1 h1
      obtain ⟨rfl, rfl⟩ := truth_cval ih1 ht ht1
      simp only [↓reduceIte, st_bind_ok, act_ok] at h3
      obtain ⟨v2, m3, h2, h4⟩ := h3
      obtain ⟨t2, hb, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨c2, hc2, ht2⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨rfl, ih2, -⟩ := hR b c2 v2 _ _ hc2 h2
      unfold truthVal at h4
      simp only [st_bind_ok, st_pure_ok] at h4
      obtain ⟨t3, m4, ht3, rfl, rfl⟩ := h4
      obtain ⟨rfl, rfl⟩ := truth_cval ih2 ht2 ht3
      exact ⟨rfl, rfl, trivial⟩
    · cases hc
  | logOr a b =>
    simp only [Elab.constVal] at hc
    simp only [evalRv, st_bind_ok, act_ok] at he
    obtain ⟨v1, m1, h1, t1, m2, ht1, h3⟩ := he
    split at hc
    · rename_i ha
      cases hc
      obtain ⟨c1, hc1, ht⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨rfl, ih1, -⟩ := hR a c1 v1 m _ hc1 h1
      obtain ⟨rfl, rfl⟩ := truth_cval ih1 ht ht1
      simp only [↓reduceIte, st_pure_ok] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, trivial⟩
    · rename_i ha
      obtain ⟨c1, hc1, ht⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨rfl, ih1, -⟩ := hR a c1 v1 m _ hc1 h1
      obtain ⟨rfl, rfl⟩ := truth_cval ih1 ht ht1
      simp only [Bool.false_eq_true, ↓reduceIte, st_bind_ok, act_ok] at h3
      obtain ⟨v2, m3, h2, h4⟩ := h3
      obtain ⟨t2, hb, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨c2, hc2, ht2⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨rfl, ih2, -⟩ := hR b c2 v2 _ _ hc2 h2
      unfold truthVal at h4
      simp only [st_bind_ok, st_pure_ok] at h4
      obtain ⟨t3, m4, ht3, rfl, rfl⟩ := h4
      obtain ⟨rfl, rfl⟩ := truth_cval ih2 ht2 ht3
      exact ⟨rfl, rfl, trivial⟩
    · cases hc
  | cond cc a b =>
    simp only [Elab.constVal] at hc
    simp only [evalRv, st_bind_ok, act_ok] at he
    obtain ⟨v1, m1, h1, t1, m2, ht1, h3⟩ := he
    split at hc
    · rename_i hcc
      obtain ⟨c1, hc1, ht⟩ := Option.bind_eq_some_iff.mp hcc
      obtain ⟨rfl, ih1, -⟩ := hR cc c1 v1 m _ hc1 h1
      obtain ⟨rfl, rfl⟩ := truth_cval ih1 ht ht1
      simp only [↓reduceIte] at h3
      exact hR a c w _ _ hc h3
    · rename_i hcc
      obtain ⟨c1, hc1, ht⟩ := Option.bind_eq_some_iff.mp hcc
      obtain ⟨rfl, ih1, -⟩ := hR cc c1 v1 m _ hc1 h1
      obtain ⟨rfl, rfl⟩ := truth_cval ih1 ht ht1
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      exact hR b c w _ _ hc h3
    · cases hc
  | call fty f args =>
    cases f
    case funcAddr g =>
      simp only [Elab.constVal] at hc
      split at hc
      · rename_i hg
        simp only [evalRv, st_bind_ok] at he
        obtain ⟨v1, m1, h1, vs, m2, -, h2⟩ := he
        cases n with
        | zero => simp [evalRv, throw_ok] at h1
        | succ n =>
          simp only [evalRv, act_ok] at h1
          obtain ⟨p, hp, rfl, -⟩ := funcVal_ok h1
          exact absurd h2 (hfp.call hg hp)
      · cases hc
    all_goals simp [Elab.constVal] at hc
  | _ => simp [Elab.constVal] at hc

/-- Both conclusions, for every fuel. -/
theorem const_ok (hdm : ctx.dm = dm) (hte : TExt tenv ctx.tenv)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hst : ∀ x, static x = true → env.lookup x = none)
    (hgf : ∀ x p, ctx.funPtrs.lookup x = some p → ctx.globals.lookup x = none)
    (hfp : NoHelper ctx) :
    ∀ fuel, RvOk dm tenv static ctx env fuel ∧ LvOk dm tenv static ctx env fuel
  | 0 => ⟨fun _ _ _ _ _ _ he => by simp [evalRv, throw_ok] at he,
      fun _ _ _ _ _ _ _ he => by simp [evalLv, throw_ok] at he⟩
  | n + 1 =>
    have ih := const_ok hdm hte hsz hst hgf hfp n
    ⟨rv_ok hdm hte hsz hgf hfp ih.1 ih.2, lv_ok hdm hte hst ih.1 ih.2⟩

/-- **What the elaborator folds a constant expression to is what the core
evaluates it to** (§6.6p2, p6, p7, p9, §6.7.9p4): when the core evaluates
a core expression `e` that `Elab.constVal` folds to `c`, it leaves memory
as it is and its value is `c` (`CValIs`).

The hypotheses: the context and the elaborator agree on the data model and
the layouts; `size_t` has the size of `unsigned long` (both targets,
`sizeKind_lp64`, `sizeKind_ilp32`); the identifiers the elaborator takes
to have static storage duration are not local variables; no function is
also an object with static storage duration; the floating operations the
elaborator folds are not functions of the program. -/
theorem constVal_eval (hdm : ctx.dm = dm) (hte : TExt tenv ctx.tenv)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hst : ∀ x, static x = true → env.lookup x = none)
    (hgf : ∀ x p, ctx.funPtrs.lookup x = some p → ctx.globals.lookup x = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    {fuel : Nat} {e : Expr} {c : CVal} {w : Value} {m m' : Mem}
    (h : Elab.constVal dm tenv static e = some c)
    (he : evalRv ctx env fuel e m = .ok (w, m')) :
    m' = m ∧ CValIs ctx c w :=
  let r := (const_ok hdm hte hsz hst hgf (.of_none hfp) fuel).1 e c w m m' h he
  ⟨r.1, r.2.1⟩

/-- The address an lvalue of a constant expression designates
(`Elab.constAddr`, §6.6p9) is the pointer the core evaluates it to. -/
theorem constAddr_eval (hdm : ctx.dm = dm) (hte : TExt tenv ctx.tenv)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hst : ∀ x, static x = true → env.lookup x = none)
    (hgf : ∀ x p, ctx.funPtrs.lookup x = some p → ctx.globals.lookup x = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    {fuel : Nat} {e : Expr} {b : Option Ident} {off : Int} {p : Pointer} {m m' : Mem}
    (h : constAddr dm tenv static e = some (b, off))
    (he : evalLv ctx env fuel e m = .ok (p, m')) :
    m' = m ∧ CValIs ctx (.addr b off) (.ptr p) :=
  let r := (const_ok hdm hte hsz hst hgf (.of_none hfp) fuel).2 e b off p m m' h he
  ⟨r.1, r.2.1⟩

end

theorem sizeKind_lp64 : DataModel.lp64.sizeOf (sizeKind .lp64) = DataModel.lp64.sizeofLong := by
  decide

theorem sizeKind_ilp32 :
    DataModel.ilp32.sizeOf (sizeKind .ilp32) = DataModel.ilp32.sizeofLong := by
  decide

/-! ## The bytes of the start-up -/

/-- The little-endian bytes of `n` bytes depend on the value only modulo
`2^(8n)` (§6.2.6.1p4). -/
theorem leBytes_mod : ∀ (n a : Nat), Mem.leBytes n (a % 2 ^ (8 * n)) = Mem.leBytes n a
  | 0, _ => rfl
  | n + 1, a => by
    have h2 : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [Mem.leBytes, h2]
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, leBytes_mod n (a / 256)]

theorem convert_sizeKind_eq (dm : DataModel) (x : Int) :
    dm.convert (sizeKind dm) x = x % 2 ^ (8 * dm.sizeOf (sizeKind dm)) := by
  unfold sizeKind
  rcases ptrKind_cases dm with h | h | h <;> rw [h] <;> rfl

/-- The pointer the core has for an address constant of an object with
static storage duration or a function has the bytes the start-up stores
for it (`startup`, §6.7.9p10). -/
theorem CValIs.encodePtr_some {B : Type} {ctx : Ctx B} {x : Ident} {off : Int} {p q : Pointer}
    (h : CValIs ctx (.addr (some x) off) (.ptr q))
    (hl : (ctx.globals.lookup x <|> ctx.funPtrs.lookup x) = some p) (hd : 0 ≤ off) :
    Mem.encodePtr ctx.dm.sizeofPointer q =
      Mem.encodePtr ctx.dm.sizeofPointer { p with addr := p.addr + off.toNat } := by
  obtain ⟨p', q', hl', hq, hprov, hmod⟩ := h
  rw [hl] at hl'
  cases hl'
  cases hq
  show (Mem.leBytes _ q.addr).map (MemByte.byte · q.prov) =
    (Mem.leBytes _ (p.addr + off.toNat)).map (MemByte.byte · p.prov)
  rw [hprov, ← leBytes_mod _ q.addr, ← leBytes_mod _ (p.addr + off.toNat)]
  have : ((q.addr % 2 ^ (8 * ctx.dm.sizeofPointer) : Nat) : Int) =
      (((p.addr + off.toNat) % 2 ^ (8 * ctx.dm.sizeofPointer) : Nat) : Int) := by
    simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_pow, Int.toNat_of_nonneg hd]
    exact hmod
  have h' := Int.ofNat.inj this
  rw [h']

/-- The pointer the core has for an address constant with no object and
no provenance has the bytes the start-up stores for it, an integer of
type `size_t` (`staticItems`, §6.3.2.3p5). -/
theorem CValIs.encodePtr_none {B : Type} {ctx : Ctx B} {v : Int} {q : Pointer}
    (h : CValIs ctx (.addr none v) (.ptr q)) (hp : q.prov = .empty) (dm : DataModel) :
    Mem.encodePtr (dm.sizeOf (sizeKind dm)) q =
      Mem.encodeInt (dm.sizeOf (sizeKind dm)) (dm.convert (sizeKind dm) v) := by
  obtain ⟨q', hq, hqa⟩ := h
  cases hq
  unfold Mem.encodePtr Mem.encodeInt
  rw [hp, convert_sizeKind_eq, ← hqa, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  have : ((q.addr : Int) % 2 ^ (8 * dm.sizeOf (sizeKind dm))) =
      ((q.addr % 2 ^ (8 * dm.sizeOf (sizeKind dm)) : Nat) : Int) := by
    simp only [Int.natCast_emod, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [this, Int.toNat_natCast, leBytes_mod]

end safecc.Front.Sem
