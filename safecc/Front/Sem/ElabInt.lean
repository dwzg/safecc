-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Int
import safecc.Front.Elab.Expr
import safecc.C.Interp
import safecc.Compiler.Kit

/-!
# The elaborator on integer expressions

The theorem (`elab_int`): for an expression of the fragment of
`safecc.Front.Sem.Int`, the core expression the elaborator gives
evaluates, in the core interpreter, to the value the surface semantics
gives, of the type it gives, or stops with the undefined behaviour the
surface semantics gives; and the elaborator keeps the identifiers in
scope. It is so in every memory whose objects of character type in scope hold
numbers (`Plain`), as all do that this fragment and the next three can make:
a byte of a pointer in one is a value of a later fragment.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : Denv}

/-- What the fragment needs of the data model: types of at least one
byte (§6.2.6.1p4), and integer promotions that keep values (§6.3.1.1p2).
The data models of the targets have both (`sane_lp64`, `sane_ilp32`). -/
structure Sane (dm : DataModel) : Prop where
  pos : ∀ k, 0 < dm.sizeOf k
  promote : ∀ k, dm.RangeLE k (dm.promote k)

theorem Sane.of (hp : dm.PromotionPreservesValues) (hs : ∀ k, 0 < dm.sizeOf k) : Sane dm :=
  ⟨hs, fun k => hp k (IntKind.mem_all k)⟩

theorem sane_lp64 : Sane DataModel.lp64 :=
  .of DataModel.lp64_promotion fun k => by cases k <;> decide

theorem sane_ilp32 : Sane DataModel.ilp32 :=
  .of DataModel.ilp32_promotion fun k => by cases k <;> decide

theorem Sane.width (h : Sane dm) (k : IntKind) : 0 < dm.width k := by
  have := h.pos k
  cases k <;> simp only [DataModel.width, DataModel.charBit] <;> omega

/-- The integer promotions and the usual arithmetic conversions leave no
character type (§6.3.1.1p2, §6.3.1.8). -/
theorem promote_notChar (dm : DataModel) (k : IntKind) : (dm.promote k).isChar = false := by
  unfold DataModel.promote
  split
  · split <;> rfl
  · rename_i h; cases k <;> first | rfl | exact absurd (by decide) h

theorem commonKind_notChar (dm : DataModel) (a b : IntKind) : (dm.commonKind a b).isChar = false := by
  have ha := promote_notChar dm a
  have hb := promote_notChar dm b
  have hu : ∀ k : IntKind, k.isChar = false → k.toUnsigned.isChar = false := by intro k; cases k <;> decide
  simp only [DataModel.commonKind]
  repeat' split
  all_goals first | assumption | exact hu _ (by assumption)

/-- An operand of an arithmetic operator has no character type. -/
macro "nchar" : tactic => `(tactic| first
  | rfl | assumption | exact promote_notChar _ _ | exact commonKind_notChar _ _ _)

theorem inRange_zero (h : Sane dm) (k : IntKind) : dm.inRange k 0 := by
  have hw := h.width k
  have : (1 : Int) ≤ 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
  have : (1 : Int) ≤ 2 ^ dm.width k := Int.pow_pos (by decide)
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  split <;> constructor <;> omega

theorem inRange_bit (h : Sane dm) (b : Bool) : dm.inRange .int (bit b) := by
  have hs := h.pos .int
  have hw : 2 ≤ dm.width .int - 1 + 1 := by simp only [DataModel.width, DataModel.charBit]; omega
  have h2 : (2 : Int) ≤ 2 ^ (dm.width .int - 1) := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ (dm.width .int - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue bit
  simp only [DataModel.isSigned, ↓reduceIte]
  split <;> constructor <;> omega

theorem inRange_cmp (h : Sane dm) (op : DataModel.CmpOp) (a b : Int) :
    dm.inRange .int (DataModel.cmp op a b) := by
  unfold DataModel.cmp
  have := inRange_bit h (DataModel.cmpBool op a b)
  unfold bit at this
  exact this

theorem decodeInt_inRange (h : Sane dm) {k : IntKind} {bs : List MemByte} {x : Int}
    (hd : Mem.decodeInt dm k bs = .ok x) : dm.inRange k x := by
  unfold Mem.decodeInt at hd
  simp only [bind, Except.bind] at hd
  split at hd
  · cases hd
  · split at hd
    · rename_i hb
      subst hb
      split at hd
      · cases hd
        unfold DataModel.inRange DataModel.minValue DataModel.maxValue
        simp only [DataModel.isSigned, DataModel.width, Bool.false_eq_true, ↓reduceIte]
        constructor <;> omega
      · cases hd
    · cases hd
      exact dm.convert_inRange k _ (h.width k)

theorem readInt_inRange (h : Sane dm) {m : Mem} {k : IntKind} {p : Pointer} {x : Int}
    (hr : readInt dm m k p = .ok x) : dm.inRange k x := by
  unfold readInt at hr
  simp only [bind, Except.bind] at hr
  split at hr
  · cases hr
  · exact decodeInt_inRange h hr

/-- Every value of an expression of the fragment is a value of its type. -/
theorem val_inRange (h : Sane dm) (m : Mem) :
    ∀ (e : Ast.Expr) {k : IntKind} {x : Int}, ty dm σ e = some k → val dm σ m e = .ok x →
      dm.inRange k x
  | .const (.int v k'), k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · cases ht; cases hv; assumption
    · cases ht
  | .const (.char v k'), k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · cases ht; cases hv; assumption
    · cases ht
  | .ident y, k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · cases ht
    · simp only [val] at hv
      split at ht
      · rename_i k' p hy
        cases ht
        rw [hy] at hv
        exact readInt_inRange h hv
      · rename_i v hy
        split at ht
        · cases ht
          rw [hy] at hv
          cases hv
          assumption
        · cases ht
      · cases ht
  | .paren e, k, x, ht, hv => val_inRange h m e ht hv
  | .unary op e, k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · rename_i k0 he
      simp only [val, bind, Except.bind, he, Option.getD_some] at hv
      split at hv
      · cases hv
      rename_i x0 _
      split at ht
      · cases ht
        split at hv
        · exact dm.neg_inRange _ _ _ (h.width _) hv
        · split at hv
          · cases hv; exact dm.bnot_inRange _ _ (h.width _)
          · split at hv
            · rename_i h1 _ _ h3; rcases h1 with h1 | h1 | h1 <;> subst h1 <;> simp at h3
            · cases hv; exact dm.convert_inRange _ _ (h.width _)
      · split at ht
        · cases ht
          rename_i hop
          subst hop
          simp only [show ("!" : String) ≠ "-" by decide, show ("!" : String) ≠ "~" by decide,
            ↓reduceIte] at hv
          cases hv
          exact inRange_bit h _
        · cases ht
    · cases ht
  | .binary op a b, k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · rename_i ka kb ha hb
      simp only [val, bind, Except.bind, ha, hb, Option.getD_some] at hv
      split at hv
      · cases hv
      rename_i xa hxa
      cases hb' : val dm σ m b <;>
        cases op <;> simp only [Option.some.injEq] at ht <;> subst ht <;>
        by_cases hx : xa = 0 <;>
        simp [hx, hb', arithOf, cmpOf, DataModel.ArithOp.isShift] at hv
      all_goals first
        | (subst hv; exact inRange_bit h _)
        | (subst hv; exact inRange_zero h _)
        | (subst hv; exact inRange_cmp h _ _ _)
        | (subst hv; simp only [bit]; exact inRange_bit h true)
        | exact dm.arith_inRange' _ _ _ _ _ (h.width _) (dm.convert_inRange _ _ (h.width _))
            (fun _ => dm.convert_inRange _ _ (h.width _)) hv
        | exact dm.arith_inRange' _ _ _ _ _ (h.width _) (dm.convert_inRange _ _ (h.width _))
            (fun e => by cases e) hv
        | (cases hv; exact inRange_zero h _)
        | (cases hv; exact inRange_cmp h _ _ _)
        | (cases hv; exact inRange_bit h _)
        | (cases hv; simpa [bit] using inRange_bit h true)
    · cases ht
  | .cond c a b, k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · rename_i kc ka kb hc ha hb
      cases ht
      simp only [val, bind, Except.bind, ha, hb, Option.getD_some] at hv
      split at hv
      · cases hv
      split at hv
      · split at hv
        · cases hv
        · cases hv; exact dm.convert_inRange _ _ (h.width _)
      · split at hv
        · cases hv
        · cases hv; exact dm.convert_inRange _ _ (h.width _)
    · cases ht
  | .comma a b, k, x, ht, hv => by
    simp only [ty] at ht
    split at ht
    · rename_i ka kb ha hb
      cases ht
      simp only [val, bind, Except.bind] at hv
      split at hv
      · cases hv
      · exact val_inRange h m b hb hv
    · cases ht
  | .string _, _, _, ht, _ | .generic .., _, _, ht, _ | .index .., _, _, ht, _
  | .call .., _, _, ht, _ | .member .., _, _, ht, _ | .postfix .., _, _, ht, _
  | .trailing .., _, _, ht, _ | .compound .., _, _, ht, _ | .prefix .., _, _, ht, _ | .sizeofE _, _, _, ht, _
  | .sizeofT _, _, _, ht, _ | .alignofT _, _, _, ht, _ | .cast .., _, _, ht, _
  | .assign .., _, _, ht, _ => by simp [ty] at ht
  | .const (.kw _), _, _, ht, _ | .const (.ident _), _, _, ht, _
  | .const (.float _), _, _, ht, _ | .const (.str ..), _, _, ht, _
  | .const (.punct _), _, _, ht, _ => by simp [ty] at ht

/-! ## The core expressions the elaborator gives -/

/-- What the core interpreter gives for a result of the surface
semantics: an integer of kind `k` and the memory unchanged, or a stop
for the undefined behaviour. -/
def coreRes (k : IntKind) (m : Mem) : Except UB Int → Except Stop (Value × Mem)
  | .ok x => .ok (.int k x, m)
  | .error u => .error (.ub u)

/-- The objects of character type in scope hold numbers: no byte of a pointer
and no indeterminate one that has been copied there, which a value of
character type would carry (§6.2.6.1p4, `Interp.decodeIntVal`). An object
that has not been stored to is among these: its byte is `uninit`, and reading
it is undefined on both sides (§6.3.2.1p2). In this fragment, and the next
three, a value is a number, so no evaluation puts anything else there
(`Plain.store`). Every memory is `Plain` where no object in scope has a
character type (`Plain.of`). -/
def Plain (dm : DataModel) (σ : Denv) (m : Mem) : Prop :=
  ∀ x k p, σ x = some (.obj k p) → k.isChar = true →
    ∀ bs, m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) = .ok bs → Mem.byteTag dm k bs = none

theorem Plain.of (h : ∀ x k p, σ x = some (.obj k p) → k.isChar = false) (m : Mem) : Plain dm σ m :=
  fun x k p hx hk => by rw [h x k p hx] at hk; cases hk

/-- An object in scope holds the number that its bytes represent. -/
theorem Plain.decode {m : Mem} (h : Plain dm σ m) {x : String} {k : IntKind} {p : Pointer}
    (hx : σ x = some (.obj k p)) {bs : List MemByte} (hb : m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) = .ok bs) :
    decodeIntVal dm k bs = .int k <$> Mem.decodeInt dm k bs := by
  unfold decodeIntVal
  cases hk : k.isChar with
  | false => rfl
  | true => simp only [↓reduceIte, h x k p hx hk bs hb]

/-- What a store at the index `off` leaves at the index `j`: a byte that it
wrote, or the one that was there. -/
theorem writeAt_byte {l bs : List MemByte} {off j : Nat} {b : MemByte} (h : (Mem.writeAt l off bs)[j]? = some b) :
    b ∈ bs ∨ l[j]? = some b := by
  unfold Mem.writeAt at h
  rw [List.append_assoc, List.getElem?_append] at h
  split at h
  · rename_i hj
    right
    rw [List.getElem?_take] at h
    split at h
    · exact h
    · cases h
  rename_i hj
  rw [List.getElem?_append] at h
  split at h
  · exact .inl (List.mem_of_getElem? h)
  rename_i hj2
  right
  rw [List.getElem?_drop] at h
  rw [List.length_take] at hj hj2 h
  rcases Nat.le_total off l.length with ho | ho
  · rw [Nat.min_eq_left ho] at hj hj2 h
    rwa [show off + bs.length + (j - off - bs.length) = j by omega] at h
  · have := (List.getElem?_eq_some_iff.1 h).1
    omega

/-- A store of an integer keeps the character objects as they were in this
respect: what it writes carries nothing. -/
theorem Plain.store {m m' : Mem} (h : Plain dm σ m) {q : Pointer} {n al : Nat} {z : Int}
    (hw : m.storeBytes q (Mem.encodeInt n z) al = .ok m') : Plain dm σ m' := by
  intro x k p hx hk bs hb
  have h0 := h x k p hx hk
  have h1 : dm.sizeOf k = 1 := by cases k <;> first | rfl | cases hk
  rw [h1] at hb h0
  -- the store
  unfold Mem.storeBytes at hw
  obtain ⟨⟨id, off⟩, hc, hw⟩ : ∃ r, m.check q (Mem.encodeInt n z).length al = .ok r ∧ _ = Except.ok m' := by
    cases hc : m.check q (Mem.encodeInt n z).length al with
    | error u => rw [hc] at hw; cases hw
    | ok r => rw [hc] at hw; exact ⟨r, rfl, hw⟩
  obtain ⟨a, ha, -⟩ := Mem.check_some hc
  simp only [ha, bind, Except.bind] at hw
  split at hw
  · cases hw
  cases hw
  -- the load
  unfold Mem.loadBytes at hb h0
  cases hc' : Mem.check { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off (Mem.encodeInt n z) } }
      p 1 1 with
  | error u => rw [hc'] at hb; cases hb
  | ok r =>
  obtain ⟨id', off'⟩ := r
  have hck : m.check p 1 1 = .ok (id', off') := by
    rw [← hc']
    unfold Mem.check
    cases p.prov with
    | empty => rfl
    | alloc i =>
      dsimp only
      by_cases e : id = i
      · subst e
        simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, ha]
      · simp only [List.getElem?_set_ne e]
  rw [hc'] at hb
  rw [hck] at h0
  simp only [bind, Except.bind] at hb h0
  have key : ∀ l : List MemByte, (∀ b, l[off']? = some b → Mem.byteTag dm k [b] = none) →
      Mem.byteTag dm k ((l.drop off').take 1) = none := by
    intro l hl
    cases hd : l.drop off' with
    | nil => rfl
    | cons b r =>
      have := hl b (by rw [show l[off']? = (l.drop off')[0]? by simp, hd]; rfl)
      simpa using this
  by_cases e : id = id'
  · subst e
    simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, Except.ok.injEq] at hb
    subst hb
    refine key _ fun b hbb => ?_
    rcases writeAt_byte hbb with hm | hm
    · simp only [Mem.encodeInt, List.mem_map] at hm
      obtain ⟨v, -, rfl⟩ := hm
      rfl
    · simp only [ha] at h0
      have := h0 _ rfl
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 hm).1] at this
      simpa [(List.getElem?_eq_some_iff.1 hm).2] using this
  · simp only [List.getElem?_set_ne e] at hb
    exact h0 _ hb

/-- The core expression `ce` evaluates, with enough fuel, in every
memory `m` of which `P` holds, to what `r m` says: an integer of kind `k`, or
undefined behaviour. -/
def Ev (P : Mem → Prop) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (k : IntKind) (r : Mem → Except UB Int) :
    Prop :=
  ∃ N, ∀ f, N ≤ f → ∀ m, P m → evalRv ctx env f ce m = coreRes k m (r m)

variable {P : Mem → Prop} {ctx : Ctx Stmt} {env : C.Env}

/-- The monad plumbing of the interpreter, unfolded. -/
macro "ev_simp" : tactic => `(tactic| simp [act, coreRes, bind, StateT.bind, Except.bind, pure,
  StateT.pure, Except.pure, Interp.liftUB, throw, throwThe, MonadExceptOf.throw, StateT.lift,
  Functor.map, Except.map, Fault.toStop, get, getThe, MonadStateOf.get, StateT.get])

/-- `ev_simp` with the hypotheses too. -/
macro "ev_simp!" : tactic => `(tactic| simp [act, coreRes, bind, StateT.bind, Except.bind, pure,
  StateT.pure, Except.pure, Interp.liftUB, throw, throwThe, MonadExceptOf.throw, StateT.lift,
  Functor.map, Except.map, Fault.toStop, get, getThe, MonadStateOf.get, StateT.get, *])

macro "ev_simp!" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [act, coreRes, bind, StateT.bind, Except.bind, pure,
  StateT.pure, Except.pure, Interp.liftUB, throw, throwThe, MonadExceptOf.throw, StateT.lift,
  Functor.map, Except.map, Fault.toStop, get, getThe, MonadStateOf.get, StateT.get,
  Interp.asPromInt, Interp.opLeft, Interp.opLeft?, $ts,*, *])

macro "ev_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [act, coreRes, bind, StateT.bind, Except.bind, pure,
  StateT.pure, Except.pure, Interp.liftUB, throw, throwThe, MonadExceptOf.throw, StateT.lift,
  Functor.map, Except.map, Fault.toStop, get, getThe, MonadStateOf.get, StateT.get,
  Interp.asPromInt, Interp.opLeft, Interp.opLeft?, $ts,*])

theorem Ev.const (hc : ctx.dm = dm) {k : IntKind} {v : Int} (h : dm.inRange k v) :
    Ev P ctx env (.intConst k v) k (fun _ => .ok v) := by
  refine ⟨1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp [act, Interp.constVal, hc, h, coreRes, pure, StateT.pure, Except.pure]

theorem Ev.load (hc : ctx.dm = dm) {k : IntKind} {c : Ident} {p : Pointer}
    (hP : ∀ m, P m → ∀ bs, m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) = .ok bs →
      decodeIntVal dm k bs = .int k <$> Mem.decodeInt dm k bs)
    (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) :
    Ev P ctx env (.load (.int k) (.var c)) k (fun m => readInt dm m k p) := by
  refine ⟨2, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalRv, evalLv]
  simp only [act, Interp.lookupVar, hl, Interp.loadVal, Interp.sizeAlignOf, sizeAlign, hc, readInt, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure, Interp.liftUB, get, getThe,
    MonadStateOf.get, StateT.get]
  have hP := hP m pm
  cases h1 : m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) with
  | error u => ev_simp [h1]
  | ok bs =>
    have hP := hP bs h1
    cases h2 : Mem.decodeInt dm k bs with
    | error u => ev_simp [h1, h2, hP]
    | ok x => ev_simp [h1, h2, hP]

theorem Ev.cast (hc : ctx.dm = dm) {ce : Expr} {ka k : IntKind} {r : Mem → Except UB Int}
    (h : Ev P ctx env ce ka r) (src : CType) :
    Ev P ctx env (.cast src (.int k) ce) k (fun m => (r m).map (dm.convert k)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN f (by omega) m pm]
  cases hr0 : r m <;> ev_simp! [Interp.castVal, hc]

theorem Ev.neg {ce : Expr} {k : IntKind} {r : Mem → Except UB Int} (hc : ctx.dm = dm)
    (h : Ev P ctx env ce k r) :
    Ev P ctx env (.unop .neg k ce) k (fun m => (r m).bind (dm.neg k)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN f (by omega) m pm]
  cases hr0 : r m with
  | error u => ev_simp!
  | ok x => cases hx : dm.neg k x <;> ev_simp! [Interp.unopVal, Interp.asIntOf, hc, hx]

theorem Ev.bnot {ce : Expr} {k : IntKind} {r : Mem → Except UB Int} (hc : ctx.dm = dm)
    (h : Ev P ctx env ce k r) :
    Ev P ctx env (.unop .bnot k ce) k (fun m => (r m).map (dm.bnot k)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN f (by omega) m pm]
  cases hr0 : r m <;> ev_simp! [Interp.unopVal, Interp.asIntOf, hc]

theorem Ev.lnot {ce : Expr} {k : IntKind} {r : Mem → Except UB Int} (h : Ev P ctx env ce k r) :
    Ev P ctx env (.lnot ce) .int (fun m => (r m).map fun x => bit (x == 0)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN f (by omega) m pm]
  cases hr0 : r m with
  | error u => ev_simp!
  | ok x => by_cases hx : x = 0 <;> ev_simp! [Interp.lnotVal, Interp.truth, intVal, bit, hx]

theorem Ev.binop {op : DataModel.ArithOp} {k k2 : IntKind} {e1 e2 : Expr}
    {r1 r2 : Mem → Except UB Int} (hc : ctx.dm = dm)
    (h1 : Ev P ctx env e1 k r1) (h2 : Ev P ctx env e2 k2 r2) (hk : op.isShift = false → k2 = k) :
    Ev P ctx env (.binop op k e1 e2) k
      (fun m => (r1 m).bind fun x => (r2 m).bind fun y => dm.arith op k x y) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have e2 := hN2 f (by omega) m pm
  rw [evalRv]; simp only [bind, StateT.bind, hN1 f (by omega) m pm]
  cases hr1 : r1 m with
  | error u => ev_simp!
  | ok x =>
    cases hr2 : r2 m with
    | error u => ev_simp! [Interp.asIntOf]
    | ok y =>
      cases hs : op.isShift
      · have := hk hs
        subst this
        cases hr : dm.arith op k2 x y <;> ev_simp! [Interp.binopVal, Interp.asIntOf, Interp.asPromInt, hc, hs, hr]
      · cases hr : dm.arith op k x y <;> ev_simp! [Interp.binopVal, Interp.asIntOf, Interp.asPromInt, hc, hs, hr]

theorem Ev.cmp {op : DataModel.CmpOp} {k : IntKind} {e1 e2 : Expr}
    {r1 r2 : Mem → Except UB Int}
    (h1 : Ev P ctx env e1 k r1) (h2 : Ev P ctx env e2 k r2) :
    Ev P ctx env (.cmp op k e1 e2) .int
      (fun m => (r1 m).bind fun x => (r2 m).bind fun y => pure (DataModel.cmp op x y)) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have e2 := hN2 f (by omega) m pm
  rw [evalRv]; simp only [bind, StateT.bind, hN1 f (by omega) m pm]
  cases hr1 : r1 m <;> cases hr2 : r2 m <;> ev_simp! [Interp.cmpVal, Interp.asIntOf]

theorem Ev.logAnd {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except UB Int}
    (h1 : Ev P ctx env e1 k1 r1) (h2 : Ev P ctx env e2 k2 r2) :
    Ev P ctx env (.logAnd e1 e2) .int
      (fun m => (r1 m).bind fun x =>
        if x == 0 then pure 0 else (r2 m).bind fun y => pure (bit (y != 0))) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN1 f (by omega) m pm]
  cases hr1 : r1 m with
  | error u => ev_simp!
  | ok x =>
    by_cases hx : x = 0
    · ev_simp! [Interp.truth, intVal, hx]
    · have e2 := hN2 f (by omega) m pm
      ev_simp! [Interp.truth, hx]
      cases hr2 : r2 m <;> ev_simp! [Interp.truthVal, Interp.truth, intVal, bit]

theorem Ev.logOr {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except UB Int}
    (h1 : Ev P ctx env e1 k1 r1) (h2 : Ev P ctx env e2 k2 r2) :
    Ev P ctx env (.logOr e1 e2) .int
      (fun m => (r1 m).bind fun x =>
        if x == 0 then (r2 m).bind (fun y => pure (bit (y != 0))) else pure 1) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN1 f (by omega) m pm]
  cases hr1 : r1 m with
  | error u => ev_simp!
  | ok x =>
    by_cases hx : x = 0
    · have e2 := hN2 f (by omega) m pm
      ev_simp! [Interp.truth, hx]
      cases hr2 : r2 m <;> ev_simp! [Interp.truthVal, Interp.truth, intVal, bit]
    · ev_simp! [Interp.truth, intVal, hx]

theorem Ev.cond {kc k : IntKind} {c e1 e2 : Expr} {rc r1 r2 : Mem → Except UB Int}
    (hc : Ev P ctx env c kc rc) (h1 : Ev P ctx env e1 k r1) (h2 : Ev P ctx env e2 k r2) :
    Ev P ctx env (.cond c e1 e2) k
      (fun m => (rc m).bind fun x => if x != 0 then r1 m else r2 m) := by
  obtain ⟨Nc, hNc⟩ := hc
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max Nc (max N1 N2) + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hNc f (by omega) m pm]
  cases hrc : rc m with
  | error u => ev_simp!
  | ok x =>
    by_cases hx : x = 0
    · have e2 := hN2 f (by omega) m pm
      ev_simp! [Interp.truth, hx]
    · have e1 := hN1 f (by omega) m pm
      ev_simp! [Interp.truth, hx]

theorem Ev.comma {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except UB Int}
    (h1 : Ev P ctx env e1 k1 r1) (h2 : Ev P ctx env e2 k2 r2) :
    Ev P ctx env (.comma e1 e2) k2 (fun m => (r1 m).bind fun _ => r2 m) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m pm => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp only [bind, StateT.bind, hN1 f (by omega) m pm]
  cases hr1 : r1 m with
  | error u => ev_simp!
  | ok x =>
    have e2 := hN2 f (by omega) m pm
    ev_simp!

theorem Ev.congr {ce : Expr} {k : IntKind} {r r' : Mem → Except UB Int} (h : Ev P ctx env ce k r)
    (he : ∀ m, r m = r' m) : Ev P ctx env ce k r' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf m pm => by rw [hN f hf m pm, he m]⟩

/-- An integer expression converted to kind `k` (`toKind`, §6.3.1.3): its
value converted, which is the value itself where the kinds agree. -/
theorem Ev.toKindE (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except UB Int} (ht : v.t = .int ka) (h : Ev P ctx env v.e ka r)
    (hr : ∀ m x, r m = .ok x → dm.inRange ka x) :
    Ev P ctx env (Elab.toKind k v) k (fun m => (r m).map (dm.convert k)) := by
  unfold Elab.toKind
  split
  · rename_i he
    rw [ht] at he
    have e : ka = k := by simpa using he
    subst e
    refine h.congr fun m => ?_
    cases hm : r m with
    | error u => rfl
    | ok x => simp [Except.map, dm.convert_of_inRange _ _ (hs.width _) (hr m x hm)]
  · exact h.cast hc _

/-! ## The elaborator -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Except.bind]

/-- The elaborator's scopes agree with the identifiers of the surface
semantics, and the core environment with the objects. -/
structure Agrees (dm : DataModel) (σ : Denv) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env) : Prop where
  dm : s.dm = dm
  obj : ∀ x k p, σ x = some (.obj k p) → ∃ c q st,
    s.ids.findSome? (·.lookup x) = some (.var c q st) ∧ q.ty = .int k ∧ q.volatile = false ∧
      (env.lookup c <|> ctx.globals.lookup c) = some p
  enum : ∀ x v, σ x = some (.enumC v) → s.ids.findSome? (·.lookup x) = some (.enumConst v)

/-- An expression without identifiers needs only the data model. -/
theorem Agrees.closed {s : Elab.St} (hd : s.dm = dm) : Agrees dm (fun _ => none) s ctx env :=
  ⟨hd, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem Agrees.of_eq {s s' : Elab.St} (h : Agrees dm σ s ctx env) (hi : s'.ids = s.ids)
    (hd : s'.dm = s.dm) : Agrees dm σ s' ctx env :=
  ⟨hd.trans h.dm, fun x k p hx => by rw [hi]; exact h.obj x k p hx,
    fun x v hx => by rw [hi]; exact h.enum x v hx⟩

theorem rval_plain {v : EV} {s : Elab.St} (hf : v.fn = false) (hl : v.lv = false) :
    rval v s = .ok (v, s) := by
  unfold rval
  simp [hf, hl, pure, StateT.pure, Except.pure]

theorem kindOf_int {v : EV} {k : IntKind} (h : v.t = .int k) (w : String) (s : Elab.St) :
    kindOf v w s = .ok (k, s) := by
  unfold kindOf; rw [h]; rfl

theorem truth_int {v : EV} {k : IntKind} (h : v.t = .int k) (s : Elab.St) :
    Elab.truth v s = .ok (v.e, s) := by
  unfold Elab.truth; rw [h]; rfl

theorem requireScalar_int {v : EV} {k : IntKind} (h : v.t = .int k) (w : String) (s : Elab.St) :
    requireScalar v w s = .ok ((), s) := by
  unfold requireScalar; rw [h]; rfl

theorem intBinop_eq {op : DataModel.ArithOp} {a b : EV} {ka kb : IntKind} (ha : a.t = .int ka)
    (hb : b.t = .int kb) (s : Elab.St) :
    intBinop op a b s = .ok (if op.isShift then
        { e := (.binop op (s.dm.promote ka) (Elab.toKind (s.dm.promote ka) a)
            (Elab.toKind (s.dm.promote kb) b)), t := .int (s.dm.promote ka) }
      else { e := (.binop op (s.dm.commonKind ka kb) (Elab.toKind (s.dm.commonKind ka kb) a)
            (Elab.toKind (s.dm.commonKind ka kb) b)), t := .int (s.dm.commonKind ka kb) }, s) := by
  unfold intBinop
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, 
    Except.pure, Except.bind, kindOf_int ha, kindOf_int hb]
  cases op.isShift <;> rfl

theorem fltOps_int {op : Ast.BinOp} {a b : EV} {ka kb : IntKind} (ha : a.t = .int ka)
    (hb : b.t = .int kb) : fltOps op a b = false := by simp [fltOps, ha, hb, isFloat]

theorem arithBinop_int {op : DataModel.ArithOp} {a b : EV} {ka kb : IntKind} (ha : a.t = .int ka)
    (hb : b.t = .int kb) (s : Elab.St) : arithBinop op a b s = intBinop op a b s := by
  unfold arithBinop
  simp [ha, hb, isFloat]

theorem cmpEV_int {op : DataModel.CmpOp} {a b : EV} {ka kb : IntKind} (ha : a.t = .int ka)
    (hb : b.t = .int kb) (s : Elab.St) :
    cmpEV op a b s = .ok ({
      e := .cmp op (s.dm.commonKind ka kb)
        (Elab.toKind (s.dm.commonKind ka kb) a) (Elab.toKind (s.dm.commonKind ka kb) b)
      t := tInt }, s) := by
  unfold cmpEV
  simp [ha, hb, isFloat, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get]

/-- What the elaborator gives for an expression of the fragment. -/
def Res (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (k : IntKind)
    (s : Elab.St) (v : EV) (s' : Elab.St) : Prop :=
  v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧ s'.ids = s.ids ∧ s'.dm = s.dm ∧
    s'.blocks = s.blocks ∧
    Ev (Plain dm σ) ctx env v.e k (fun m => val dm σ m e)

/-- The monad plumbing of the elaborator, unfolded. -/
macro "el_simp" "at" h:ident : tactic => `(tactic| simp only [bind, StateT.bind, get, getThe,
  MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind] at $h:ident)

theorem elab_int (hs : Sane dm) (hc : ctx.dm = dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {k : IntKind} {v0 v : EV} {s1 s' : Elab.St},
      Agrees dm σ s ctx env → ty dm σ e = some k →
      elabExpr n e s = .ok (v0, s1) → rval v0 s1 = .ok (v, s') → Res dm σ ctx env e k s v s'
  | e, 0, s, k, v0, v, s1, s', ha, ht, he, hr => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .const (.int x k'), n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Except.bind] at he
      cases he
      rw [rval_plain rfl rfl] at hr
      cases hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (Ev.const hc hin).congr fun m => rfl⟩
    · cases ht
  | .const (.char x k'), n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      rw [rval_plain rfl rfl] at hr
      cases hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (Ev.const hc hin).congr fun m => rfl⟩
    · cases ht
  | .paren e, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := elab_int hs hc e n ha ht he hr
    exact ⟨h1, h2, h3, h4, h5, h6, h7.congr fun m => by simp [val]⟩
  | .comma a b, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · rename_i ka kb hta htb
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      cases he
      obtain ⟨-, -, -, ia, da, ba, eva⟩ := elab_int hs hc a n ha hta h1 h2
      obtain ⟨tb, -, -, ib, db, bb, evb⟩ := elab_int hs hc b n (ha.of_eq ia da) htb h3 h4
      rw [rval_plain rfl rfl] at hr
      cases hr
      exact ⟨tb, rfl, rfl, ib.trans ia, db.trans da, bb.trans ba, (eva.comma evb).congr fun m => by simp [val, bind]⟩
    · cases ht
  | .ident x, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · cases ht
    rename_i hres
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    cases hσ : σ x with
    | none => simp [hσ] at ht
    | some d =>
      cases d with
      | obj k' p =>
        simp only [hσ, Option.some.injEq] at ht
        subst ht
        obtain ⟨c, q, st, hf, hq, hv, hl⟩ := ha.obj x k' p hσ
        rw [hf] at he
        have hv0 : (v0.e = .var c ∧ v0.t = .int k' ∧ v0.lv = true ∧ v0.volatile = false ∧
            v0.fn = false ∧ v0.bits = none) ∧ s1.ids = s.ids ∧ s1.dm = s.dm ∧
            s1.blocks = s.blocks := by
          cases st
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
            cases he
            exact ⟨⟨rfl, hq, rfl, hv, rfl, rfl⟩, rfl, rfl, rfl⟩
          · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
              StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
            cases he
            exact ⟨⟨rfl, hq, rfl, hv, rfl, rfl⟩, rfl, rfl, rfl⟩
        obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, i1, d1, b1⟩ := hv0
        unfold rval at hr
        simp [h1, h2, h3, h4, h5, h6, pure, StateT.pure, Except.pure
          ] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨rfl, rfl, rfl, i1, d1, b1, (Ev.load hc (fun _ hm _ hb => hm.decode hσ hb) hl).congr fun m => by simp [val, hσ]⟩
      | enumC w =>
        simp only [hσ] at ht
        split at ht
        · rename_i hin
          cases ht
          rw [ha.enum x w hσ] at he
          simp only [StateT.pure, pure, Except.pure] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (Ev.const hc hin).congr fun m => by simp [val, hσ, pure, Except.pure]⟩
        · cases ht
  | .unary op e, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · rename_i ke hte
      rw [elabExpr] at he
      split at he <;> try contradiction
      all_goals (rename_i hx; cases hx)
      all_goals (try (simp at ht; done))
      · -- `!e`
        simp only [show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "-" by decide,
          show ("!" : String) ≠ "~" by decide, or_self, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨ta, la, fa, ia, da, ba, eva⟩ := elab_int hs hc e n ha hte h1 h2
        simp only [requireScalar_int ta, truth_int ta] at he
        cases he
        rw [rval_plain rfl rfl] at hr
        cases hr
        exact ⟨rfl, rfl, rfl, ia, da, ba, (Ev.lnot eva).congr fun m => by
          cases hv : val dm σ m e <;> simp [val, hv, bind, Except.bind, Except.map, pure, Except.pure]⟩
      · rename_i hn1 hn2 hn3
        have hop : op = "+" ∨ op = "-" ∨ op = "~" := by
          by_cases hc' : op = "+" ∨ op = "-" ∨ op = "~"
          · exact hc'
          · simp only [hc', ↓reduceIte] at ht
            split at ht
            · exact absurd ‹_› hn3
            · cases ht
        simp only [hop, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨ta, la, fa, ia, da, ba, eva⟩ := elab_int hs hc e n ha hte h1 h2
        have hf : isFloat a1.t = false := by rw [ta]; rfl
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, kindOf_int ta,
          StateT.bind] at he
        have hd : s.dm = dm := ha.dm
        have hrng : ∀ m x, val dm σ m e = .ok x → dm.inRange ke x :=
          fun m x hx => val_inRange hs m e hte hx
        have evk := Ev.toKindE hs hc ta eva hrng (k := dm.promote ke)
        rcases hop with rfl | rfl | rfl
        · simp only [↓reduceIte, beq_self_eq_true, hd] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, ia, da, ba, evk.congr fun m => by
            cases hv : val dm σ m e <;> simp [val, hv, hte, bind, Except.bind, Except.map, pure,
              Except.pure]⟩
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("-" == "+") = false by decide,
            Bool.false_eq_true] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, ia, da, ba, (Ev.neg hc evk).congr fun m => by
            cases hv : val dm σ m e <;> simp [val, hv, hte, bind, Except.bind, Except.map
              ]⟩
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("~" == "+") = false by decide,
            show ("~" == "-") = false by decide, Bool.false_eq_true] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, ia, da, ba, (Ev.bnot hc evk).congr fun m => by
            cases hv : val dm σ m e <;> simp [val, hv, hte, bind, Except.bind, Except.map, pure,
              Except.pure]⟩
    · cases ht
  | .binary op a b, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · rename_i ka kb hta htb
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨tA, -, -, ia, da, ba, evA⟩ := elab_int hs hc a n ha hta h1 h2
      obtain ⟨tB, -, -, ib, db, bb, evB⟩ := elab_int hs hc b n (ha.of_eq ia da) htb h3 h4
      have hd : sb1.dm = dm := db.trans (da.trans ha.dm)
      have rA : ∀ m x, val dm σ m a = .ok x → dm.inRange ka x :=
        fun m x hx => val_inRange hs m a hta hx
      have rB : ∀ m x, val dm σ m b = .ok x → dm.inRange kb x :=
        fun m x hx => val_inRange hs m b htb hx
      have hids : sb1.ids = s.ids := ib.trans ia
      have hdm : sb1.dm = s.dm := db.trans da
      have hbl : sb1.blocks = s.blocks := bb.trans ba
      simp only [fltOps_int tA tB, Bool.false_eq_true, ↓reduceIte] at he
      cases op
      all_goals simp only [Option.some.injEq] at ht
      all_goals subst ht
      all_goals simp only [arithOp, cmpOp, tA, tB, addEV, isArith, isInt, isFloat, Bool.true_and,
        Bool.or_false, ↓reduceIte, arithBinop_int tA tB, intBinop_eq tA tB, cmpEV_int tA tB,
        requireScalar_int tA, requireScalar_int tB, truth_int tA, truth_int tB, hdm, ha.dm,
        StateT.bind, StateT.pure, pure, Except.pure, StateT.get, 
        DataModel.ArithOp.isShift, Bool.false_eq_true] at he
      all_goals try simp only [bind, Except.bind, hd, beq_self_eq_true, ↓reduceIte,
        reduceCtorEq, beq_iff_eq] at he
      all_goals (cases he; rw [rval_plain rfl rfl] at hr; cases hr)
      all_goals refine ⟨rfl, rfl, rfl, hids, hdm, hbl, ?_⟩
      all_goals first
        | exact (Ev.binop hc (Ev.toKindE hs hc tA evA rA) (Ev.toKindE hs hc tB evB rB)
            (fun _ => rfl)).congr fun m => by
              cases hA : val dm σ m a <;> cases hB : val dm σ m b <;>
                simp [val, hA, hB, hta, htb, arithOf, cmpOf, DataModel.ArithOp.isShift, Except.map,
                  bind, Except.bind]
        | exact (Ev.binop hc (Ev.toKindE hs hc tA evA rA) (Ev.toKindE hs hc tB evB rB)
            (fun h => by simp [DataModel.ArithOp.isShift] at h)).congr fun m => by
              cases hA : val dm σ m a <;> cases hB : val dm σ m b <;>
                simp [val, hA, hB, hta, htb, arithOf, cmpOf, DataModel.ArithOp.isShift, Except.map,
                  bind, Except.bind]
        | exact (Ev.cmp (Ev.toKindE hs hc tA evA rA) (Ev.toKindE hs hc tB evB rB)).congr fun m => by
              cases hA : val dm σ m a <;> cases hB : val dm σ m b <;>
                simp [val, hA, hB, hta, htb, arithOf, cmpOf, Except.map, bind, Except.bind, pure,
                  Except.pure]
        | exact (Ev.logAnd evA evB).congr fun m => by
              cases hA : val dm σ m a <;> cases hB : val dm σ m b <;>
                simp [val, hA, hB, bind, Except.bind, pure, Except.pure]
        | exact (Ev.logOr evA evB).congr fun m => by
              cases hA : val dm σ m a <;> cases hB : val dm σ m b <;>
                simp [val, hA, hB, bind, Except.bind, pure, Except.pure]
    · cases ht
  | .cond c a b, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [ty] at ht
    split at ht
    · rename_i kc ka kb htc hta htb
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨c0, sc0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨c1, sc1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨tC, -, -, ic, dc, bc, evC⟩ := elab_int hs hc c n ha htc h1 h2
      simp only [requireScalar_int tC, truth_int tC] at he
      obtain ⟨⟨a0, sa0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨tA, -, -, ia, da, ba, evA⟩ := elab_int hs hc a n (ha.of_eq ic dc) hta h3 h4
      obtain ⟨⟨b0, sb0⟩, h5, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h6, he⟩ := bind_ok.1 he
      obtain ⟨tB, -, -, ib, db, bb, evB⟩ := elab_int hs hc b n ((ha.of_eq ic dc).of_eq ia da) htb h5 h6
      have rA : ∀ m x, val dm σ m a = .ok x → dm.inRange ka x :=
        fun m x hx => val_inRange hs m a hta hx
      have rB : ∀ m x, val dm σ m b = .ok x → dm.inRange kb x :=
        fun m x hx => val_inRange hs m b htb hx
      simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ha.dm, StateT.pure, pure, Except.pure] at he
      cases he
      rw [rval_plain rfl rfl] at hr
      cases hr
      refine ⟨rfl, rfl, rfl, ib.trans (ia.trans ic), db.trans (da.trans dc),
        bb.trans (ba.trans bc), ?_⟩
      exact (Ev.cond evC (Ev.toKindE hs hc tA evA rA) (Ev.toKindE hs hc tB evB rB)).congr fun m => by
        cases hC : val dm σ m c <;> cases hA : val dm σ m a <;> cases hB : val dm σ m b <;>
          simp [val, hC, hA, hB, hta, htb, Except.map, bind, Except.bind, pure, Except.pure]
    · cases ht
  | .string _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .generic .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .index .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .call .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .member .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .postfix .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .trailing .., _ + 1, _, _, _, _, _, _, _, ht, _, _ | .compound .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .prefix .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .sizeofE _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .sizeofT _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .alignofT _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .cast .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .assign .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.kw _), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.ident _), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.float _), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.str ..), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.punct _), _ + 1, _, _, _, _, _, _, _, ht, _, _ => by simp [ty] at ht

end safecc.Front.Sem
