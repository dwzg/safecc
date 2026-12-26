-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Inv
import safecc.C.MachineEquiv
import safecc.Compiler.Kit

/-!
# The safe profile: the primitive actions

What the interpreter's primitive actions do on the objects of the profile
(`Holds`): a read of an assigned integer object gives an integer
(§6.3.2.1p2), a write assigns it (§6.5.16p3), a declaration gives an
unassigned object of its own (§6.2.4p6), and a call binds assigned
parameters (§6.9.1p10). Where an action can stop, it stops for a reason the
profile permits (`BenignF`): no room, or an arithmetic operator applied
where it is undefined, which the checked semantics ends the program at.
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

/-! ## Results -/

/-- The undefined behaviours of the arithmetic operators (§6.5p5,
§6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4): those the checked semantics ends
the program at (`safecc.Compiler.cChecked`). -/
def arith : UB → Bool
  | .signedOverflow | .divByZero | .divOverflow | .shiftCount | .shiftOverflow => true
  | _ => false

/-- A fault the profile permits: no room (§5.2.4.1), or an arithmetic
operator applied where it is undefined. -/
def BenignF : Fault → Prop
  | .ub u => arith u = true
  | .outOfMemory => True
  | .stuck _ => False

/-- A stop the profile permits: a permitted fault, or the interpreter's
fuel running out. -/
def BenignS : Stop → Prop
  | .ub u => arith u = true
  | .outOfFuel | .outOfMemory => True
  | .stuck _ => False

theorem BenignF.toStop {f : Fault} (h : BenignF f) : BenignS f.toStop := by
  cases f <;> exact h

/-- The action's result satisfies `P`, or it stopped for a permitted
reason. -/
def OkA {α : Type} (r : Except Fault (α × Mem)) (P : α → Mem → Prop) : Prop :=
  match r with
  | .ok (a, m) => P a m
  | .error f => BenignF f

/-- The computation's result satisfies `P`, or it stopped for a permitted
reason. -/
def OkM {α : Type} (r : Except Stop (α × Mem)) (P : α → Mem → Prop) : Prop :=
  match r with
  | .ok (a, m) => P a m
  | .error e => BenignS e

section

variable {α β : Type}

theorem OkA.mono {r : Except Fault (α × Mem)} {P Q : α → Mem → Prop} (h : OkA r P)
    (hpq : ∀ a m, P a m → Q a m) : OkA r Q := by
  cases r with
  | error f => exact h
  | ok r => exact hpq r.1 r.2 h

theorem OkA.of_eq {x : Act α} {m m' : Mem} {a : α} {P : α → Mem → Prop} (h : x m = .ok (a, m'))
    (hp : P a m') : OkA (x m) P := by
  rw [h]; exact hp

theorem OkA.bind {x : Act α} {f : α → Act β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : OkA (x m) P) (hf : ∀ a m', P a m' → OkA (f a m') Q) :
    OkA ((x >>= f) m) Q := by
  rw [Act_bind_apply]
  cases hx : x m with
  | error e => rw [hx] at h; exact h
  | ok r => rw [hx] at h; exact hf r.1 r.2 h

/-- An action that succeeds, then the rest. -/
theorem OkA.eq_bind {x : Act α} {f : α → Act β} {m m1 : Mem} {a : α} {Q : β → Mem → Prop}
    (h : x m = .ok (a, m1)) (hf : OkA (f a m1) Q) : OkA ((x >>= f) m) Q := by
  rw [Act_bind_apply, h]; exact hf

theorem OkA.pure {a : α} {m : Mem} {P : α → Mem → Prop} (h : P a m) :
    OkA ((pure a : Act α) m) P := h

theorem OkM.mono {r : Except Stop (α × Mem)} {P Q : α → Mem → Prop} (h : OkM r P)
    (hpq : ∀ a m, P a m → Q a m) : OkM r Q := by
  cases r with
  | error f => exact h
  | ok r => exact hpq r.1 r.2 h

theorem OkM.bind {c : M α} {d : α → M β} {m : Mem} {P : α → Mem → Prop} {Q : β → Mem → Prop}
    (h : OkM (c m) P) (hd : ∀ a m', P a m' → OkM (d a m') Q) : OkM ((c >>= d) m) Q := by
  rw [M_bind_apply]
  cases hc : c m with
  | error e => rw [hc] at h; exact h
  | ok r => rw [hc] at h; exact hd r.1 r.2 h

theorem OkM.act {x : Act α} {m : Mem} {P : α → Mem → Prop} (h : OkA (x m) P) :
    OkM (act x m) P := by
  unfold C.act
  cases hx : x m with
  | error e => rw [hx] at h; exact BenignF.toStop h
  | ok r => rw [hx] at h; exact h

theorem OkM.abind {x : Act α} {d : α → M β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : OkA (x m) P) (hd : ∀ a m', P a m' → OkM (d a m') Q) :
    OkM ((C.act x >>= d) m) Q :=
  OkM.bind (OkM.act h) hd

theorem OkM.eq_abind {x : Act α} {d : α → M β} {m m1 : Mem} {a : α} {Q : β → Mem → Prop}
    (h : x m = .ok (a, m1)) (hd : OkM (d a m1) Q) : OkM ((C.act x >>= d) m) Q := by
  rw [act_bind_apply, h]; exact hd

theorem OkM.pure {a : α} {m : Mem} {P : α → Mem → Prop} (h : P a m) :
    OkM ((pure a : M α) m) P := h

theorem OkM.fuel {m : Mem} {P : α → Mem → Prop} : OkM ((throw Stop.outOfFuel : M α) m) P :=
  trivial

/-- A loop over a list keeps an invariant of what remains. -/
theorem okA_forIn (f : α → PUnit → Act (ForInStep PUnit)) (I : List α → Mem → Prop)
    (hf : ∀ a rest m, I (a :: rest) m → OkA (f a ⟨⟩ m) (fun r m' => r = .yield ⟨⟩ ∧ I rest m')) :
    ∀ (l : List α) (m : Mem), I l m → OkA (forIn l ⟨⟩ f m) (fun _ m' => I [] m')
  | [], _, h => h
  | a :: l, m, h => by
    rw [List.forIn_cons]
    refine OkA.bind (hf a l m h) fun r m' hr => ?_
    obtain ⟨rfl, hI⟩ := hr
    exact okA_forIn f I hf l m' hI

end

/-! ## Arithmetic -/

theorem wrap_err {dm : DataModel} {k : IntKind} {r : Int} {u : UB}
    (h : dm.wrapOrOverflow k r = .error u) : arith u = true := by
  unfold DataModel.wrapOrOverflow at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

theorem arith_err {dm : DataModel} {op : DataModel.ArithOp} {k : IntKind} {a b : Int} {u : UB}
    (h : dm.arith op k a b = .error u) : arith u = true := by
  unfold DataModel.arith at h
  cases op <;> dsimp only at h
  case add => exact wrap_err h
  case sub => exact wrap_err h
  case mul => exact wrap_err h
  all_goals
    repeat' split at h
    all_goals first | (cases h; rfl) | cases h

theorem neg_err {dm : DataModel} {k : IntKind} {a : Int} {u : UB}
    (h : dm.neg k a = .error u) : arith u = true := wrap_err h

/-! ## Values -/

variable {B : Type} {ctx : Ctx B}

theorem constVal_ok {k : IntKind} {v : Int} (h : ctx.dm.inRange k v) (m : Mem) :
    constVal ctx k v m = .ok (.int k v, m) := by
  simp [constVal, h]; rfl

theorem funcVal_ok {g : Ident} {p : Pointer} (h : ctx.funPtrs.lookup g = some p) (m : Mem) :
    funcVal ctx g m = .ok (.ptr p, m) := by
  simp [funcVal, h]; rfl

theorem asIntOf_ok (k : IntKind) (x : Int) (m : Mem) : asIntOf k (.int k x) m = .ok (x, m) := by
  simp [asIntOf]; rfl

theorem truth_int (k : IntKind) (x : Int) (m : Mem) : truth (.int k x) m = .ok (x != 0, m) := rfl

/-- The label a `switch` on an integer jumps to (§6.8.4.2p5), its `case`
constants being values of the type of the controlling expression: one of
the labels of the body, or none if the body has no `default` label. -/
theorem switchTarget_int {dm : DataModel} {body : Stmt} {k : IntKind}
    (h : body.caseLabels.all (fun c => decide (dm.inRange k c)) = true) (x : Int) (m : Mem) :
    ∃ t, switchTarget dm body (.int k x) m = .ok (t, m) ∧
      (t = none → body.hasLabel .defaultCase = false) ∧
      ∀ l, t = some l → l ∈ switchLabels body := by
  have hc : caseCheck dm body.caseLabels (.int k x) m = .ok ((), m) := by
    simp only [caseCheck, h, ↓reduceIte]; rfl
  have e : switchTarget dm body (.int k x) m =
      .ok (if body.hasLabel (.caseOf x) then some (.caseOf x)
        else if body.hasLabel .defaultCase then some .defaultCase else none, m) := by
    unfold switchTarget
    rw [Act_bind_apply, show asPromInt (.int k x) m = .ok (x, m) from rfl]
    dsimp only
    rw [Act_bind_apply, hc]
    dsimp only
    split
    · rfl
    · split <;> rfl
  refine ⟨_, e, ?_, ?_⟩
  · intro ht
    split at ht
    · cases ht
    · split at ht
      · cases ht
      · rename_i hd; simpa using hd
  · intro l ht
    split at ht
    · rename_i hx
      cases ht
      exact List.mem_append_left _ (List.mem_map_of_mem ((Stmt.mem_caseLabels x body).2 hx))
    · split at ht
      · rename_i hd
        cases ht
        exact List.mem_append_right _ (by simp [hd])
      · cases ht

theorem lnotVal_int (k : IntKind) (x : Int) (m : Mem) :
    lnotVal (.int k x) m = .ok (intVal !(x != 0), m) := rfl

theorem truthVal_int (k : IntKind) (x : Int) (m : Mem) :
    truthVal (.int k x) m = .ok (intVal (x != 0), m) := rfl

theorem castVal_int (k k' : IntKind) (x : Int) (m : Mem) :
    castVal ctx (.int k) (.int k' x) m = .ok (.int k (ctx.dm.convert k x), m) := by
  cases k <;> rfl

theorem castVal_void (v : Value) (m : Mem) : castVal ctx .void v m = .ok (.void, m) := by
  cases v <;> rfl

theorem unopVal_int (op : UnOp) (k : IntKind) (x : Int) (m : Mem) :
    OkA (unopVal ctx op k (.int k x) m) (fun v m' => (∃ y, v = .int k y) ∧ m' = m) := by
  unfold unopVal
  refine OkA.eq_bind (asIntOf_ok k x m) ?_
  cases op with
  | bnot => exact ⟨⟨_, rfl⟩, rfl⟩
  | neg =>
    dsimp only
    cases hn : ctx.dm.neg k x with
    | error u => exact neg_err hn
    | ok y => exact ⟨⟨y, rfl⟩, rfl⟩

/-- The right operand of an operator of kind `k`: of kind `k`, or any
integer if the operator is a shift (§6.5.7p3). -/
def Operand (op : DataModel.ArithOp) (k : IntKind) (v : Value) : Prop :=
  (∃ y, v = .int k y) ∨ (op.isShift = true ∧ ∃ k' y, v = .int k' y)

theorem operand_ok {op : DataModel.ArithOp} {k : IntKind} {v : Value} (h : Operand op k v)
    (m : Mem) : ∃ y, (if op.isShift then asPromInt v else asIntOf k v) m = .ok (y, m) := by
  rcases h with ⟨y, rfl⟩ | ⟨hs, k', y, rfl⟩
  · refine ⟨y, ?_⟩
    split
    · rfl
    · exact asIntOf_ok k y m
  · exact ⟨y, by simp only [hs, ↓reduceIte]; rfl⟩

theorem binopVal_int {op : DataModel.ArithOp} {k : IntKind} {a : Int} {v : Value}
    (h : Operand op k v) (m : Mem) :
    OkA (binopVal ctx op k a v m) (fun r m' => (∃ y, r = .int k y) ∧ m' = m) := by
  obtain ⟨y, hy⟩ := operand_ok h m
  unfold binopVal
  refine OkA.eq_bind hy ?_
  cases hn : ctx.dm.arith op k a y with
  | error u => exact arith_err hn
  | ok z => exact ⟨⟨z, rfl⟩, rfl⟩

theorem cmpVal_int (op : DataModel.CmpOp) (k : IntKind) (a y : Int) (m : Mem) :
    cmpVal op k a (.int k y) m = .ok (.int .int (DataModel.cmp op a y), m) := by
  unfold cmpVal
  rw [Act_bind_apply, asIntOf_ok]; rfl

theorem retCheck_int (k : IntKind) (x : Int) (m : Mem) :
    retCheck (.int k) (.int k x) m = .ok ((), m) := by
  simp [retCheck]; rfl

/-! ## Objects -/

theorem holdsR_check {dm : DataModel} {m : Mem} {k : IntKind} {b : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsR dm m k b id p) :
    m.check p (dm.sizeOf k) (dm.sizeOf k) = .ok (id, 0) := by
  obtain ⟨a, ha, rfl, hl, hk, hs, hbl, hal, hi⟩ := h
  simp [Mem.check, ha, hl, hk, hs, hal]

theorem holds_check {dm : DataModel} {m : Mem} {k : IntKind} {b : Bool} {id : AllocId}
    {p : Pointer} (h : Holds dm m k b id p) :
    m.check p (dm.sizeOf k) (dm.sizeOf k) = .ok (id, 0) :=
  holdsR_check h.toR

/-- A name denotes the innermost object of that name, the objects of
static storage duration being the outermost (§6.2.1p4). -/
theorem lookupVar_ok {env : Env} {x : Ident} {p : Pointer}
    (h : (env ++ ctx.globals).lookup x = some p) (m : Mem) :
    lookupVar ctx env x m = .ok (p, m) := by
  have e : (env.lookup x <|> ctx.globals.lookup x) = some p := by
    rw [← h, List.lookup_append]
    cases env.lookup x <;> rfl
  simp [lookupVar, e]; rfl

/-- Reading an assigned integer object gives an integer (§6.3.2.1p2). -/
theorem loadVal_r {m : Mem} {k : IntKind} {id : AllocId} {p : Pointer}
    (h : HoldsR ctx.dm m k true id p) : ∃ x, loadVal ctx (.int k) p m = .ok (.int k x, m) := by
  have hc := holdsR_check h
  obtain ⟨a, ha, rfl, hl, hk, hs, hbl, hal, hi⟩ := h
  obtain ⟨x, hx⟩ := hi rfl
  have hlb : m.loadBytes ⟨.alloc id, a.base⟩ (ctx.dm.sizeOf k) (ctx.dm.sizeOf k) = .ok a.bytes := by
    simp only [Mem.loadBytes, hc, bind, Except.bind, ha, List.drop_zero]
    rw [← hbl, List.take_length]
  refine ⟨x, ?_⟩
  simp [loadVal, sizeAlignOf, sizeAlign, hlb, hx.read, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- Reading an integer object gives the integer its bytes represent
(§6.2.6.2). -/
theorem loadVal_dec {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    {a : Allocation} {x : Int} (h : HoldsR ctx.dm m k b id p) (ha0 : m.allocs[id]? = some a)
    (hx : Reads ctx.dm k a.bytes x) :
    loadVal ctx (.int k) p m = .ok (.int k x, m) := by
  have hc := holdsR_check h
  obtain ⟨a', ha, rfl, hl, hk, hs, hbl, hal, hi⟩ := h
  rw [ha0] at ha
  cases ha
  have hlb : m.loadBytes ⟨.alloc id, a.base⟩ (ctx.dm.sizeOf k) (ctx.dm.sizeOf k) = .ok a.bytes := by
    simp only [Mem.loadBytes, hc, bind, Except.bind, ha0, List.drop_zero]
    rw [← hbl, List.take_length]
  simp [loadVal, sizeAlignOf, sizeAlign, hlb, hx.read, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

theorem loadVal_int {m : Mem} {k : IntKind} {id : AllocId} {p : Pointer}
    (h : Holds ctx.dm m k true id p) : ∃ x, loadVal ctx (.int k) p m = .ok (.int k x, m) :=
  loadVal_r h.toR

theorem loadInt_r {m : Mem} {k : IntKind} {id : AllocId} {p : Pointer}
    (h : HoldsR ctx.dm m k true id p) : ∃ x, loadInt ctx k p m = .ok (x, m) := by
  obtain ⟨x, hx⟩ := loadVal_r h
  exact ⟨x, by unfold loadInt; rw [Act_bind_apply, hx]; rfl⟩

/-- The object with other contents of its size. -/
theorem holds_set {dm : DataModel} {m : Mem} {k : IntKind} {b b' : Bool} {id : AllocId}
    {p : Pointer} {a : Allocation} {bs : List MemByte} (h : Holds dm m k b id p)
    (ha : m.allocs[id]? = some a) (hbs : bs.length = dm.sizeOf k)
    (hd : b' = true → ∃ v, Reads dm k bs v) :
    Holds dm { m with allocs := m.allocs.set id { a with bytes := bs } } k b' id p ∧
      Upd id m { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  obtain ⟨a0, ha0, rfl, hl, hk, hro, hs, hbl, hal, -⟩ := h
  rw [ha] at ha0
  cases ha0
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  exact ⟨⟨{ a with bytes := bs }, by simp [hid], rfl, hl, hk, hro, hs, hbs, hal, hd⟩,
    Upd.set ha bs (hbs.trans hbl.symm)⟩

theorem holdsR_set {dm : DataModel} {m : Mem} {k : IntKind} {b b' : Bool} {id : AllocId}
    {p : Pointer} {a : Allocation} {bs : List MemByte} (h : HoldsR dm m k b id p)
    (ha : m.allocs[id]? = some a) (hbs : bs.length = dm.sizeOf k)
    (hd : b' = true → ∃ v, Reads dm k bs v) :
    HoldsR dm { m with allocs := m.allocs.set id { a with bytes := bs } } k b' id p ∧
      Upd id m { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  obtain ⟨a0, ha0, rfl, hl, hk, hs, hbl, hal, -⟩ := h
  rw [ha] at ha0
  cases ha0
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  exact ⟨⟨{ a with bytes := bs }, by simp [hid], rfl, hl, hk, hs, hbs, hal, hd⟩,
    Upd.set ha bs (hbs.trans hbl.symm)⟩

/-- What a store that succeeded did (`Mem.storeBytes`). -/
theorem storeBytes_inv {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') :
    ∃ id off a, m.check p bs.length al = .ok (id, off) ∧ m.allocs[id]? = some a ∧
      m' = { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off bs } } := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    obtain ⟨id, off⟩ := r
    dsimp only at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · cases h
        exact ⟨id, off, a, hc, ha, rfl⟩

/-- A store of the bytes of an integer to the object of an entry of a
scope, if it succeeds, leaves it the object of the entry and changes no
other allocation. Start-up stores the initialisers so (`startup`,
§6.7.9p11), before the `const` objects are read-only. -/
theorem slot_store [PtrInv] {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m m' : Mem} {v : Var}
    {id : AllocId} {p : Pointer} {bs : List MemByte} {al : Nat} (h : Slot dm tenv Θ n m v id p)
    (hl : v.agg = none) (hfz : v.hidden = false)
    (hst : m.storeBytes ⟨p.prov, p.addr + 0⟩ bs al = .ok m')
    (hbs : bs.length = dm.sizeOf v.kind) (hdec : ∃ x, Reads dm v.kind bs x) :
    Slot dm tenv Θ n m' v id p ∧ Upd id m m' := by
  obtain ⟨id', off, a, hc, ha, rfl⟩ := storeBytes_inv hst
  obtain ⟨a', ha', hp, -, -, -, -, -, hoff⟩ := Mem.check_some hc
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
  obtain ⟨hs, hG⟩ := (Slot.obj_iff hnp hfz).1 h
  simp only [Var.ty, Var.ini, hl] at hs hG
  have hR := h.toR hl
  have ⟨a0, ha0, hp0, _, _, _, hlen, _⟩ := hR
  subst hp0
  cases hp
  rw [ha0] at ha ha'
  cases ha
  cases ha'
  have hw : Mem.writeAt a.bytes off bs = bs := by
    subst hoff
    simp [Mem.writeAt, hbs, hlen]
  rw [hw]
  obtain ⟨h1, h2⟩ := holdsR_set (b' := v.init) hR ha0 hbs fun _ => hdec
  refine ⟨Slot.ofInt hl hfz hs (HoldsG.ofHoldsR hG h1 fun hro a1 ha1 => ?_), h2⟩
  obtain ⟨a2, S, A, g1, -, -, -, g5, -⟩ := hG
  rw [ha0] at g1
  cases g1
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha0).1
  simp only [List.getElem?_set_self hid, Option.some.injEq] at ha1
  subst ha1
  exact g5 hro

theorem storeBytes_holds {dm : DataModel} {m : Mem} {k : IntKind} {b : Bool} {id : AllocId}
    {p : Pointer} {bs : List MemByte} (h : Holds dm m k b id p) (hbs : bs.length = dm.sizeOf k) :
    ∃ a, m.allocs[id]? = some a ∧ m.storeBytes p bs (dm.sizeOf k) =
      .ok { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  have hc := holds_check h
  obtain ⟨a, ha, rfl, hl, hk, hro, hs, hbl, hal, hi⟩ := h
  refine ⟨a, ha, ?_⟩
  have hw : Mem.writeAt a.bytes 0 bs = bs := by simp [Mem.writeAt, hbs, hbl]
  simp only [Mem.storeBytes, hbs, hc, bind, Except.bind, ha, hro, hw]
  rfl

/-- A store of the bytes of an initialiser at start-up (`startup`,
§6.7.9p11), which asks for no alignment. -/
theorem storeBytes_holds1 {dm : DataModel} {m : Mem} {k : IntKind} {b : Bool} {id : AllocId}
    {p : Pointer} {bs : List MemByte} (h : Holds dm m k b id p) (hbs : bs.length = dm.sizeOf k) :
    ∃ a, m.allocs[id]? = some a ∧ m.storeBytes p bs 1 =
      .ok { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  obtain ⟨a, ha, rfl, hl, hk, hro, hs, hbl, hal, hi⟩ := h
  refine ⟨a, ha, ?_⟩
  have hc : m.check ⟨.alloc id, a.base⟩ (dm.sizeOf k) 1 = .ok (id, 0) := by
    simp [Mem.check, ha, hl, hk, hs, Nat.mod_one]
  have hw : Mem.writeAt a.bytes 0 bs = bs := by simp [Mem.writeAt, hbs, hbl]
  simp only [Mem.storeBytes, hbs, hc, bind, Except.bind, ha, hro, hw]
  rfl

/-- An object of static storage duration with no initialiser is zero
(§6.7.9p10), which every integer type can represent (§6.2.6.2p5). -/
theorem decode_zero (dm : DataModel) (k : IntKind) (s : Nat) :
    ∃ v, Reads dm k (List.replicate s (.byte 0 .empty)) v := by
  have e : List.replicate s (MemByte.byte 0 .empty) =
      (List.replicate s (0 : UInt8)).map (MemByte.byte · .empty) := by simp
  have hz : Mem.leValue (List.replicate s 0) = 0 := by
    induction s with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Mem.leValue, ih]
  have ht : ∀ k', Mem.byteTag dm k' (List.replicate s (.byte 0 .empty)) = none := by
    intro k'
    unfold Mem.byteTag
    split
    · rename_i h
      have := List.eq_of_mem_replicate (h ▸ List.mem_cons_self); cases this
    · rename_i h
      have := List.eq_of_mem_replicate (h ▸ List.mem_cons_self); cases this
    · rfl
  suffices h : ∃ v, Mem.decodeInt dm k (List.replicate s (.byte 0 .empty)) = .ok v from
    h.imp fun _ h => ⟨h, ht⟩
  unfold Mem.decodeInt
  rw [e, Mem.byteValues_map]
  simp only [bind, Except.bind, hz]
  by_cases hb : k = .bool
  · subst hb
    exact ⟨_, rfl⟩
  · simp only [hb, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- What a store of an integer leaves in an object can be read as an
integer of its type: of `_Bool`, 0 or 1 (§6.3.1.2, §6.2.6.1). -/
theorem decode_encode (dm : DataModel) (k : IntKind) (s : Nat) (x : Int) :
    ∃ v, Reads dm k (Mem.encodeInt s (dm.convert k x)) v := by
  suffices h : ∃ v, Mem.decodeInt dm k (Mem.encodeInt s (dm.convert k x)) = .ok v from
    h.imp fun _ h => ⟨h, fun k' => Mem.byteTag_encodeInt dm k' s _⟩
  unfold Mem.decodeInt Mem.encodeInt
  rw [Mem.byteValues_map]
  simp only [bind, Except.bind]
  by_cases hb : k = .bool
  · subst hb
    simp only [↓reduceIte, Mem.leValue_leBytes]
    have hle : ((dm.convert .bool x % (2 : Int) ^ (8 * s)).toNat) % 256 ^ s ≤ 1 := by
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      have hp : (0 : Int) < (2 : Int) ^ (8 * s) := Int.pow_pos (by decide)
      unfold DataModel.convert
      simp only [↓reduceIte]
      split
      · simp
      · by_cases h1 : (2 : Int) ^ (8 * s) = 1
        · rw [h1]; simp
        · rw [Int.emod_eq_of_lt (by decide) (by omega)]; decide
    rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    exact ⟨_, rfl⟩
  · simp only [hb, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- Every integer type has a width, as it has a size (§6.2.6.2). -/
theorem width_pos {dm : DataModel} {k : IntKind} (h : 0 < dm.sizeOf k) : 0 < dm.width k := by
  cases k <;> simp_all [DataModel.width, DataModel.charBit]

/-- What a store of an integer leaves in an object is read as the integer
converted to the type of the object (§6.5.16.1p2, §6.3.1.3). -/
theorem decode_encode_val (dm : DataModel) (k : IntKind) (x : Int) (hw : 0 < dm.width k) :
    Reads dm k (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)) (dm.convert k x) := by
  refine ⟨?_, fun k' => Mem.byteTag_encodeInt dm k' _ _⟩
  by_cases hb : k = .bool
  · subst hb
    have hc : dm.convert .bool x = 0 ∨ dm.convert .bool x = 1 := by
      unfold DataModel.convert; simp only [↓reduceIte]; split <;> simp
    unfold Mem.decodeInt Mem.encodeInt
    rw [Mem.byteValues_map]
    simp only [bind, Except.bind, ↓reduceIte, pure, Except.pure, Mem.leValue_leBytes]
    rcases hc with h0 | h0 <;> rw [h0] <;> simp [DataModel.sizeOf]
  · exact Mem.decodeInt_encodeInt dm k _ hb hw (dm.convert_inRange k x hw)

/-- An integer read from an object is a value of the object's type
(§6.2.6.2). -/
theorem decodeInt_inRange {dm : DataModel} {k : IntKind} {bs : List MemByte} {x : Int}
    (hw : 0 < dm.width k) (h : Mem.decodeInt dm k bs = .ok x) : dm.inRange k x := by
  unfold Mem.decodeInt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i hb
      subst hb
      split at h
      · cases h
        unfold DataModel.inRange DataModel.minValue DataModel.maxValue
        simp [DataModel.isSigned, DataModel.width]; omega
      · cases h
    · cases h; exact dm.convert_inRange k _ hw

theorem minValue_nonpos (dm : DataModel) (k : IntKind) : dm.minValue k ≤ 0 := by
  unfold DataModel.minValue
  split
  · have : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
    omega
  · exact Int.le_refl 0

/-- A conversion to an integer type makes a value no greater, unless the
value is less than every value of the type (§6.3.1.3). -/
theorem convert_le (dm : DataModel) (k : IntKind) (x : Int) (hw : 0 < dm.width k)
    (h : dm.minValue k ≤ x) : dm.convert k x ≤ x := by
  by_cases hx : x ≤ dm.maxValue k
  · rw [dm.convert_of_inRange k x hw ⟨h, hx⟩]
    exact Int.le_refl _
  · have := (dm.convert_inRange k x hw).2
    omega

theorem convert_idem (dm : DataModel) (k : IntKind) (x : Int) (hw : 0 < dm.width k) :
    dm.convert k (dm.convert k x) = dm.convert k x :=
  dm.convert_of_inRange k _ hw (dm.convert_inRange k x hw)

/-- A store to an integer object assigns it (§6.5.16.1p2) and changes no
other allocation. -/
theorem storeVal_int {m : Mem} {k k' : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (x : Int) (h : Holds ctx.dm m k b id p) :
    ∃ m', storeVal ctx (.int k) p (.int k' x) m = .ok ((), m') ∧ Holds ctx.dm m' k true id p ∧
      Upd id m m' := by
  have hbs : (Mem.encodeInt (ctx.dm.sizeOf k) (ctx.dm.convert k x)).length = ctx.dm.sizeOf k := by
    simp [Mem.encodeInt, Mem.leBytes_length]
  obtain ⟨a, ha, hst⟩ := storeBytes_holds h hbs
  obtain ⟨h1, h2⟩ := holds_set (b' := true) h ha hbs fun _ => decode_encode ctx.dm k _ x
  refine ⟨_, ?_, h1, h2⟩
  simp [storeVal, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

/-- After a store to an integer object the object holds the value,
converted to its type (§6.5.16.1p2). -/
theorem storeVal_int_fixed {m : Mem} {k k' : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (hw : 0 < ctx.dm.width k) (x : Int) (h : Holds ctx.dm m k b id p) :
    ∃ m', storeVal ctx (.int k) p (.int k' x) m = .ok ((), m') ∧ Holds ctx.dm m' k true id p ∧
      Upd id m m' ∧ Fixed ctx.dm m' k (ctx.dm.convert k x) id := by
  have hbs : (Mem.encodeInt (ctx.dm.sizeOf k) (ctx.dm.convert k x)).length = ctx.dm.sizeOf k := by
    simp [Mem.encodeInt, Mem.leBytes_length]
  obtain ⟨a, ha, hst⟩ := storeBytes_holds h hbs
  obtain ⟨h1, h2⟩ := holds_set (b' := true) h ha hbs fun _ => decode_encode ctx.dm k _ x
  refine ⟨_, ?_, h1, h2,
    { a with bytes := Mem.encodeInt (ctx.dm.sizeOf k) (ctx.dm.convert k x) }, ?_,
    decode_encode_val ctx.dm k x hw⟩
  · simp [storeVal, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]
  · have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
    simp [hid]

/-- A declaration reached again makes its object indeterminate (§6.2.4p6);
the object stays an object of its type. -/
theorem uninitAt_int {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds ctx.dm m k b id p) :
    ∃ m', uninitAt ctx p (.int k) m = .ok ((), m') ∧ Holds ctx.dm m' k false id p ∧ Upd id m m' := by
  have hbs : (staleBytes (.int k) (ctx.dm.sizeOf k)).length = ctx.dm.sizeOf k := by simp [staleBytes]
  obtain ⟨a, ha, hst⟩ := storeBytes_holds h hbs
  obtain ⟨h1, h2⟩ := holds_set (b' := false) h ha hbs nofun
  refine ⟨_, ?_, h1, h2⟩
  simp [uninitAt, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

/-- Simple assignment to an integer object (§6.5.16.1). -/
theorem assignVal_int {m : Mem} {k k' : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (x : Int) (h : Holds ctx.dm m k b id p) :
    ∃ y m', assignVal ctx (.int k) p (.int k' x) m = .ok (.int k y, m') ∧
      Holds ctx.dm m' k true id p ∧ Upd id m m' := by
  obtain ⟨m', hs, hh, hu⟩ := storeVal_int (k' := k') x h
  obtain ⟨y, hy⟩ := loadVal_int hh
  exact ⟨y, m', by unfold assignVal; rw [Act_bind_apply, hs]; exact hy, hh, hu⟩

/-- `assignVal_int`, with the value the object has then (§6.5.16.1p2). -/
theorem assignVal_int_fixed {m : Mem} {k k' : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (hw : 0 < ctx.dm.width k) (x : Int) (h : Holds ctx.dm m k b id p) :
    ∃ y m', assignVal ctx (.int k) p (.int k' x) m = .ok (.int k y, m') ∧
      Holds ctx.dm m' k true id p ∧ Upd id m m' ∧ Fixed ctx.dm m' k (ctx.dm.convert k x) id := by
  obtain ⟨m', hs, hh, hu, hf⟩ := storeVal_int_fixed (k' := k') hw x h
  obtain ⟨y, hy⟩ := loadVal_int hh
  exact ⟨y, m', by unfold assignVal; rw [Act_bind_apply, hs]; exact hy, hh, hu, hf⟩

/-- Compound assignment to an integer object (§6.5.16.2p3), by an operator whose operands
have the type `ck`, with the value the object has then. -/
theorem assignOpVal_int_fixed (hw : ∀ k, 0 < ctx.dm.width k) {m : Mem} {lk ck : IntKind} {op : DataModel.ArithOp}
    {post b : Bool} {id : AllocId} {p : Pointer} {k0 : IntKind} {old y : Int} (hns : op.isShift = false)
    (h : Holds ctx.dm m lk b id p) :
    OkA (assignOpVal ctx lk op ck post p (.int k0 old) (.int ck y) m) (fun _ m' =>
      ∃ z, ctx.dm.arith op ck (ctx.dm.convert ck old) y = .ok z ∧ Fixed ctx.dm m' lk (ctx.dm.convert lk z) id) := by
  unfold assignOpVal
  refine OkA.eq_bind (a := ctx.dm.convert ck old) (m1 := m) rfl ?_
  refine OkA.eq_bind (a := y) (m1 := m) (by simp only [hns, Bool.false_eq_true, ↓reduceIte]; exact asIntOf_ok ck y m) ?_
  cases hn : ctx.dm.arith op ck (ctx.dm.convert ck old) y with
  | error u =>
    refine OkA.bind (P := fun _ _ => False) ?_ (fun _ _ hf => hf.elim)
    show BenignF (.ub u)
    exact arith_err hn
  | ok z =>
    refine OkA.eq_bind (a := z) (m1 := m) rfl ?_
    obtain ⟨m', hs, hh, hu, hf⟩ := storeVal_int_fixed (k' := lk) (hw lk) (ctx.dm.convert lk z) h
    refine OkA.eq_bind hs ⟨z, rfl, ?_⟩
    rwa [convert_idem _ _ _ (hw lk)] at hf

/-- Compound assignment to an integer object (§6.5.16.2p3). -/
theorem assignOpVal_int {m : Mem} {lk ck : IntKind} {op : DataModel.ArithOp} {post b : Bool}
    {id : AllocId} {p : Pointer} {k0 : IntKind} {old : Int} {v : Value} (h : Holds ctx.dm m lk b id p)
    (hk0 : k0 = lk) (hv : Operand op ck v) :
    OkA (assignOpVal ctx lk op ck post p (.int k0 old) v m) (fun r m' => (∃ y, r = .int lk y) ∧
      Holds ctx.dm m' lk true id p ∧ Upd id m m') := by
  obtain ⟨y, hy⟩ := operand_ok hv m
  unfold assignOpVal
  refine OkA.eq_bind (a := ctx.dm.convert ck old) (m1 := m) rfl ?_
  refine OkA.eq_bind hy ?_
  cases hn : ctx.dm.arith op ck (ctx.dm.convert ck old) y with
  | error u =>
    refine OkA.bind (P := fun _ _ => False) ?_ (fun _ _ hf => hf.elim)
    show BenignF (.ub u)
    exact arith_err hn
  | ok z =>
    refine OkA.eq_bind (a := z) (m1 := m) rfl ?_
    obtain ⟨m', hs, hh, hu⟩ := storeVal_int (k' := lk) (ctx.dm.convert lk z) h
    refine OkA.eq_bind hs ⟨?_, hh, hu⟩
    subst hk0
    cases post
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-! ## Declarations -/

theorem alloc_object {m m' : Mem} {s al : Nat} {id : AllocId} {init : List MemByte}
    (h : m.alloc .object s al false init = some (m', id)) :
    id = m.allocs.length ∧ ∃ a, m'.allocs = m.allocs ++ [a] ∧ a.kind = .object ∧ a.live = true ∧
      a.readOnly = false ∧ a.size = max s 1 ∧ a.bytes.length = max s 1 ∧ a.base % max al 1 = 0 := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    cases h
    refine ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, by simp, ?_⟩
    simp only [Mem.fits, Bool.and_eq_true, beq_iff_eq] at hf
    exact hf.1.1.1
  · cases h

/-- A new object of static storage duration, with its initial bytes
(§6.2.4p3). -/
theorem alloc_object_init {m m' : Mem} {s al : Nat} {init : List MemByte} {id : AllocId}
    (h : m.alloc .object s al false init = some (m', id)) :
    id = m.allocs.length ∧ ∃ a, m'.allocs = m.allocs ++ [a] ∧ a.kind = .object ∧ a.live = true ∧
      a.readOnly = false ∧ a.size = max s 1 ∧
      a.bytes = (init ++ List.replicate (max s 1) MemByte.uninit).take (max s 1) ∧
      a.base % max al 1 = 0 := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    cases h
    refine ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [Mem.fits, Bool.and_eq_true, beq_iff_eq] at hf
    exact hf.1.1.1
  · cases h

/-- A new allocation ends below the end of the address range, which stays
where it is (`Mem.fits`). -/
theorem alloc_limit {m m' : Mem} {kind : AllocKind} {s al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (h : m.alloc kind s al ro init = some (m', id)) :
    m'.limit = m.limit ∧ ∃ a, m'.allocs = m.allocs ++ [a] ∧ a.base + a.size < m.limit := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    cases h
    refine ⟨rfl, _, rfl, ?_⟩
    simp only [Mem.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    have := hf.1.2
    show m.place _ m.slots (max s 1) (max al 1) + max s 1 < m.limit
    omega
  · cases h

theorem allocObject_eq (s a : Nat) (init : List MemByte) (m : Mem) :
    allocObject s a init m = match m.alloc .object s a false init with
      | some (m', id) => .ok ((id, m'.allocs[id]!.base), m')
      | none => .error .outOfMemory := by
  change (match m.alloc .object s a false init with
    | some (m', id) => (set m' >>= fun _ => pure (id, m'.allocs[id]!.base) : Act (AllocId × Nat))
    | none => throw Fault.outOfMemory) m = _
  cases m.alloc .object s a false init with
  | none => rfl
  | some r => obtain ⟨m', id⟩ := r; rfl

end safecc.Safe
