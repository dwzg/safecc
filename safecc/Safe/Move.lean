-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.InterpMono
import safecc.Safe.Call
import safecc.Safe.Elem

/-!
# The safe profile: pointers that move

What the interpreter makes of the expressions on pointers that the check takes: the
value of an object of pointer type, a null pointer, a comparison of two pointers, and the
check that a pointer is not null. And of those on pointers that move (`Var.mv`,
`docs/planning/07-safe-profile.md`, stage 35): an expression without side effects that the
check knows a value of (`mvStill`) has one that is as its facts say (`MVOK`), and
the memory is as it was (`mvStill_ok`); after a check of the elaborator, `1 / (c), e`, the
facts are those that `c` adds (`Scope.assume`, `less_ok`, `atLeast_ok`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp

section

variable [PtrInv] {ctx : Ctx Stmt} {funs : List FunDef} {Θ : Typing} {N : Nat}

omit [PtrInv] in
theorem evalLv_var {env : Env} {x : Ident} {p : Pointer}
    (h : (env ++ ctx.globals).lookup x = some p) (fuel : Nat) (m : Mem) :
    OkM (evalLv ctx env fuel (.var x) m) (fun q m' => q = p ∧ m' = m) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ n => exact OkM.act (OkA.of_eq (lookupVar_ok h m) ⟨rfl, rfl⟩)

omit [PtrInv] in
theorem evalRv_funcAddr {env : Env} {g : Ident} {p : Pointer} (h : ctx.funPtrs.lookup g = some p)
    (fuel : Nat) (m : Mem) :
    OkM (evalRv ctx env fuel (.funcAddr g) m) (fun v m' => v = .ptr p ∧ m' = m) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ n => exact OkM.act (OkA.of_eq (funcVal_ok h m) ⟨rfl, rfl⟩)


/-! ## Null pointers -/

omit [PtrInv] in
/-- `1` is a value of `int` (§5.2.4.2.1: `INT_MAX` is at least 32767). -/
theorem int_one (hpos : ∀ k, 0 < ctx.dm.sizeOf k) : ctx.dm.inRange .int 1 := by
  have h := hpos .int
  have hk : 8 * ctx.dm.sizeOf .int - 1 ≠ 0 := by omega
  have h1 : 1 < 2 ^ (8 * ctx.dm.sizeOf .int - 1) := Nat.one_lt_two_pow hk
  have h2 : (1 : Int) < (2 : Int) ^ (8 * ctx.dm.sizeOf .int - 1) := by exact_mod_cast h1
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  simp only [DataModel.isSigned, ite_true, DataModel.width, DataModel.charBit]
  generalize (2 : Int) ^ (8 * ctx.dm.sizeOf .int - 1) = P at h2 ⊢
  constructor <;> omega

/-- A null pointer, or a pointer to an object, which is live: two such
pointers are compared by their addresses (§6.5.9p6). -/
theorem PointeeN.ptrEq {m : Mem} {U : CType} {c : Bool} {qv : Pointer}
    (h : PointeeN ctx.dm ctx.tenv Θ N m U c qv) : m.ptrEq qv Pointer.null = .ok (qv.addr == 0) := by
  rcases h with rfl | ⟨idt, base, o, -, rfl, -, a, S, A, ha, -, hlive, -⟩
  · rfl
  · simp [Mem.ptrEq, ha, hlive, bind, Except.bind, pure, Except.pure, Pointer.null]

theorem PointeeN.ptrEq' {m : Mem} {U : CType} {c : Bool} {qv : Pointer}
    (h : PointeeN ctx.dm ctx.tenv Θ N m U c qv) :
    m.ptrEq Pointer.null qv = .ok (0 == qv.addr) := by
  rcases h with rfl | ⟨idt, base, o, -, rfl, -, a, S, A, ha, -, hlive, -⟩
  · rfl
  · simp [Mem.ptrEq, ha, hlive, bind, Except.bind, pure, Except.pure, Pointer.null]

omit [PtrInv] in
/-- The value of an object of pointer type (§6.3.2.1p2). -/
theorem evalRv_ptrVar (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {x : Ident} {p qv : Pointer}
    {id : AllocId} {m : Mem} (hl : (env ++ ctx.globals).lookup x = some p)
    (hcell : CellP ctx.dm m id p) (hP : HoldsP ctx.dm m id qv) (q : Quals) (t : CType)
    (fuel : Nat) :
    OkM (evalRv ctx env fuel (.load (.pointer q t) (.var x)) m) (fun v m' => v = .ptr qv ∧ m' = m) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalLv ctx env F (.var x) >>= fun p => act (loadVal ctx (.pointer q t) p)) m) _
    refine OkM.bind (evalLv_var hl F m) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact OkM.act (OkA.of_eq (loadVal_ptr hptr q t hcell hP) ⟨rfl, rfl⟩)

/-- The value of a parameter that is a pointer to a function
(`Var.fn`, §6.3.2.1p2): a pointer to a function of the program of the type
it points to (`Good.fnp`). -/
theorem evalRv_fnVar (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    {x : Ident} {v : Var} {q : Quals} {U : CType} (hg : Good ctx funs Θ N m Γ env)
    (hv : Γ.find x = some v) (hfn : v.fn = true) (hl : v.agg = some (.pointer q U))
    (fuel : Nat) :
    OkM (evalRv ctx env fuel (.load (.pointer q U) (.var x)) m)
      (fun val m' => ∃ p, val = .ptr p ∧ FunOK ctx funs U p ∧ m' = m) := by
  obtain ⟨id, p, hlk, hs, -⟩ := hg.1.find hv
  obtain ⟨⟨-, hsp⟩, hex⟩ := (Slot.ptr_iffg hl).1 hs
  obtain ⟨qv, hΘ, hH⟩ := hex.2.2.2.2.1 q U hfn hl
  rw [Scope.find_name hv] at hΘ
  exact (evalRv_ptrVar hptr hlk hsp.1 hH q U fuel).mono fun val m' ⟨h1, h2⟩ =>
    ⟨qv, h1, hg.fnp x U qv hΘ, h2⟩

/-- An argument the check accepts for a parameter that is a pointer to a
function (`chkFnArg`): a pointer to a function of the program of the type
the parameter points to (§6.3.2.1p4, §6.5.2.2p2), and the evaluation does
not touch the memory. -/
theorem sound_fnArg (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ Γ1 : Scope}
    {U : CType} {e : Expr} {r1 : Roots} {f1 : Fills} (hg : Good ctx funs Θ N m Γ env)
    (hr : chkFnArg funs Γ U e = .ok (Γ1, r1, f1)) (fuel : Nat) :
    OkM (evalRv ctx env fuel e m) (fun v m1 => (∃ qv, v = .ptr qv ∧ FunOK ctx funs U qv) ∧
      f1 = [] ∧ r1 = [] ∧ Γ1 = Γ ∧ m1 = m) := by
  unfold chkFnArg at hr
  split at hr
  · rename_i g
    split at hr
    · rename_i fd hfd
      split at hr
      · rename_i hok
        cases hr
        obtain ⟨p, -, -, hp, -⟩ := hg.2.1 g fd hfd
        exact (evalRv_funcAddr hp fuel m).mono fun v m1 ⟨hv, hm⟩ =>
          ⟨⟨p, hv, g, fd, hfd, hp, hok.1, hok.2⟩, rfl, rfl, rfl, hm⟩
      · cases hr
    · cases hr
  · rename_i q V x
    split at hr
    · rename_i v hv
      split at hr
      · rename_i hok
        obtain ⟨hfn, hl, rfl⟩ := hok
        cases hr
        exact (evalRv_fnVar hptr hg hv hfn hl fuel).mono fun v m1 ⟨p, h1, h2, h3⟩ =>
          ⟨⟨p, h1, h2⟩, rfl, rfl, rfl, h3⟩
      · cases hr
    · cases hr
  · cases hr

theorem PointeeN.aligned {m : Mem} {U : CType} {c : Bool} {q : Pointer} {s al : Nat}
    (h : PointeeN ctx.dm ctx.tenv Θ N m U c q) (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) :
    q.addr % al = 0 := by
  rcases h with rfl | h
  · exact Nat.zero_mod _
  · exact h.aligned hU

omit [PtrInv] in
theorem asPtr_ptr (q : Pointer) (m : Mem) : asPtr (.ptr q) m = .ok (q, m) := rfl

omit [PtrInv] in
/-- A null pointer (§6.3.2.3p3). -/
theorem evalRv_nullPtr {env : Env} (t : CType) (fuel : Nat) (m : Mem) :
    OkM (evalRv ctx env fuel (.nullPtr t) m) (fun v m' => v = .ptr Pointer.null ∧ m' = m) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F => exact OkM.pure ⟨rfl, rfl⟩

/-- `q` is a null pointer or has the provenance of an allocation that is
live: an operand of `==` whose value is not indeterminate (§6.2.4p2). -/
def LiveP (m : Mem) (q : Pointer) : Prop :=
  ∀ id, q.prov = .alloc id → ∃ a, m.allocs[id]? = some a ∧ a.live = true

omit [PtrInv] in
theorem LiveP.null (m : Mem) : LiveP m Pointer.null := fun _ h => by cases h

theorem PointeeO.live {m : Mem} {U : CType} {B : Nat → Bool} {qv : Pointer}
    (h : PointeeO ctx.dm ctx.tenv Θ N m U B qv) : LiveP m qv := by
  obtain ⟨idt, base, o, -, rfl, -, a, S, A, ha, -, hlive, -⟩ := h
  intro id hid
  cases hid
  exact ⟨a, ha, hlive⟩

theorem PointeeN.live {m : Mem} {U : CType} {c : Bool} {qv : Pointer}
    (h : PointeeN ctx.dm ctx.tenv Θ N m U c qv) : LiveP m qv := by
  rcases h with rfl | ⟨idt, base, o, -, rfl, -, a, S, A, ha, -, hlive, -⟩
  · exact LiveP.null m
  · intro id hid
    cases hid
    exact ⟨a, ha, hlive⟩

omit [PtrInv] in
/-- Two such pointers are compared by their addresses (§6.5.9p6). -/
theorem ptrEq_live {m : Mem} {p q : Pointer} (hp : LiveP m p) (hq : LiveP m q) :
    m.ptrEq p q = .ok (p.addr == q.addr) := by
  obtain ⟨pp, pa⟩ := p
  obtain ⟨qp, qa⟩ := q
  cases pp with
  | empty =>
    cases qp with
    | empty => rfl
    | alloc j =>
      obtain ⟨b, hb, hbl⟩ := hq j rfl
      simp [Mem.ptrEq, hb, hbl, bind, Except.bind, pure, Except.pure]
  | alloc i =>
    obtain ⟨a, ha, hal⟩ := hp i rfl
    cases qp with
    | empty => simp [Mem.ptrEq, ha, hal, bind, Except.bind, pure, Except.pure]
    | alloc j =>
      obtain ⟨b, hb, hbl⟩ := hq j rfl
      simp [Mem.ptrEq, ha, hal, hb, hbl, bind, Except.bind, pure, Except.pure]

/-- An operand of an equality of pointers the check takes (`ptrOpd`,
`ptrHeld`): the value of an object of pointer type that has been assigned
(§6.3.2.1p2), or a null pointer (§6.3.2.3p3); either may be compared. -/
theorem evalRv_ptrOpd (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {e : Expr} {o : Option Ident}
    (he : ptrOpd e = some o) (hh : ptrHeld Γ o = true) (fuel : Nat) :
    OkM (evalRv ctx env fuel e m)
      (fun v m' => ∃ q U c, v = .ptr q ∧ PointeeN ctx.dm ctx.tenv Θ N m U c q ∧ m' = m) := by
  unfold ptrOpd at he
  split at he <;> cases he
  · rename_i q1 t1 x
    simp only [ptrHeld] at hh
    split at hh
    · rename_i w hw
      simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨⟨hp, hinit⟩, hout⟩, hcnt⟩ := hh
      obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
      have hobj : w.obj = some U := by simp [Var.obj, hl, hinit]
      obtain ⟨id, p, qv, hlk, hcell, hP, hPt, -⟩ :=
        hv.find_ptr hw hp hobj (by simpa using hout) (by simpa using hcnt)
      exact (evalRv_ptrVar hptr hlk hcell hP q1 t1 fuel).mono fun v m' h =>
        ⟨qv, _, _, h.1, hPt, h.2⟩
    · cases hh
  · exact (evalRv_nullPtr _ fuel m).mono fun v m' h =>
      ⟨_, .void, false, h.1, .inl rfl, h.2⟩

omit [PtrInv] in
/-- Two pointers that are null or live compared for equality
(§6.5.9p6): an `int`, 1 or 0 (§6.5.9p3). -/
theorem ptrCmp_live {op : DataModel.CmpOp} (hop : op = .eq ∨ op = .ne) {p q : Pointer} {m : Mem}
    (hp : LiveP m p) (hq : LiveP m q) :
    OkM (act (ptrCmpVal op p (.ptr q)) m) (fun v m' => (∃ b, v = intVal b) ∧ m' = m) := by
  rcases hop with rfl | rfl
  · refine OkM.act (OkA.of_eq (a := intVal (p.addr == q.addr)) ?_ ⟨⟨_, rfl⟩, rfl⟩)
    simp [ptrCmpVal, asPtr, ptrEq_live hp hq, liftUB, bind, StateT.bind, Except.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
  · refine OkM.act (OkA.of_eq (a := intVal !(p.addr == q.addr)) ?_ ⟨⟨_, rfl⟩, rfl⟩)
    simp [ptrCmpVal, asPtr, ptrEq_live hp hq, liftUB, bind, StateT.bind, Except.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- Two such pointers compared for equality (§6.5.9p6): an `int`, 1 or 0
(§6.5.9p3). -/
theorem evalRv_ptrEqs (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {op : DataModel.CmpOp}
    {e1 e2 : Expr} {o1 o2 : Option Ident} (hop : op = .eq ∨ op = .ne)
    (h1 : ptrOpd e1 = some o1) (h2 : ptrOpd e2 = some o2)
    (hh1 : ptrHeld Γ o1 = true) (hh2 : ptrHeld Γ o2 = true) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.ptrCmp op e1 e2) m)
      (fun v m' => (∃ b, v = intVal b) ∧ m' = m) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F e1 >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F e2 >>= fun v2 => act (ptrCmpVal op p v2)) m) _
    refine OkM.bind (evalRv_ptrOpd hptr hv h1 hh1 F) ?_
    rintro _ _ ⟨p, U1, c1, rfl, hp, rfl⟩
    refine OkM.eq_abind (asPtr_ptr p _) ?_
    refine OkM.bind (evalRv_ptrOpd hptr hv h2 hh2 F) ?_
    rintro _ _ ⟨q, U2, c2, rfl, hq, rfl⟩
    exact ptrCmp_live hop (PointeeN.live hp) (PointeeN.live hq)

/-- The pointer an assignment to an object of pointer type stores
(`ptrSrc`, §6.5.16.1p1): a null pointer, or a pointer to an object of the
type `U` that is writable through it unless `q` is `const`
(§6.3.2.3p2). -/
theorem evalRv_ptrSrc (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {q : Quals} {U : CType}
    (e : Expr) (h : ptrSrc Γ q U e = true) (fuel : Nat) :
    OkM (evalRv ctx env fuel e m)
      (fun v m' => ∃ qv, v = .ptr qv ∧ PointeeN ctx.dm ctx.tenv Θ N m U q.const qv ∧ m' = m) := by
  unfold ptrSrc at h
  split at h
  · exact (evalRv_nullPtr _ fuel m).mono fun v m' h => ⟨_, h.1, .inl rfl, h.2⟩
  · rename_i q1 t1 y
    split at h
    · rename_i w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨hp, hobj⟩, hro⟩, hout⟩, hcnt⟩ := h
      obtain ⟨id, p, qv, hlk, hcell, hP, hPt, -⟩ :=
        hv.find_ptr hw hp hobj (by simpa using hout) (by simpa using hcnt)
      exact (evalRv_ptrVar hptr hlk hcell hP q1 t1 fuel).mono fun v m' h =>
        ⟨qv, h.1, hPt.mono_ro fun hc => by rw [hc] at hro; simpa using hro, h.2⟩
    · cases h
  · rename_i src dst e'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, -⟩, h'⟩ := h
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      refine OkM.bind (evalRv_ptrSrc hptr hv e' h' F) ?_
      rintro _ _ ⟨qv, rfl, hPt, rfl⟩
      exact OkM.act (OkA.of_eq (castVal_ptr _ fun s al hU => hPt.aligned hU) ⟨qv, rfl, hPt, rfl⟩)
  · cases h
termination_by e

omit [PtrInv] in
/-- A pointer an object holds compared with a null pointer by `!=`
(§6.5.9p3, p6). -/
theorem evalRv_ptrNe (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {x : Ident}
    {p qv : Pointer} {id : AllocId} {m : Mem}
    (hl : (env ++ ctx.globals).lookup x = some p) (hcell : CellP ctx.dm m id p)
    (hP : HoldsP ctx.dm m id qv) (hPt : LiveP m qv)
    (q1 : Quals) (t1 t2 : CType) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.ptrCmp .ne (.load (.pointer q1 t1) (.var x)) (.nullPtr t2)) m)
      (fun v m' => v = intVal !(qv.addr == 0) ∧ m' = m) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F _ >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F _ >>= fun v2 => act (ptrCmpVal .ne p v2)) m) _
    refine OkM.bind (evalRv_ptrVar hptr hl hcell hP _ _ F) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine OkM.eq_abind (asPtr_ptr qv _) ?_
    refine OkM.bind (evalRv_nullPtr _ F _) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine OkM.act (OkA.of_eq ?_ ⟨rfl, rfl⟩)
    have he : _ = Except.ok (qv.addr == 0) := ptrEq_live hPt (LiveP.null _)
    simp [ptrCmpVal, asPtr, he, liftUB, bind, StateT.bind, Except.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

omit [PtrInv] in
/-- `1 / b` for the truth value `b` (§6.5.5p5): undefined where `b` is 0,
which the profile permits (the checked semantics ends the program there). -/
theorem binopVal_guard (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (b : Bool) (m : Mem) :
    OkA (binopVal ctx .div .int 1 (intVal b) m) (fun _ m' => b = true ∧ m' = m) := by
  unfold binopVal
  refine OkA.eq_bind (asIntOf_ok .int (if b then 1 else 0) m) ?_
  cases b
  · have h : ctx.dm.arith .div .int 1 0 = .error .divByZero := by simp [DataModel.arith]
    simp only [Bool.false_eq_true, ↓reduceIte]
    show OkA ((do return Value.int .int (← liftUB (ctx.dm.arith .div .int 1 0))) m) _
    rw [h]
    exact arith_err h
  · have h : ctx.dm.arith .div .int 1 1 = .ok 1 := by
      simp [DataModel.arith, int_one hpos]
    simp only [↓reduceIte]
    show OkA ((do return Value.int .int (← liftUB (ctx.dm.arith .div .int 1 1))) m) _
    rw [h]
    exact ⟨by trivial, rfl⟩

omit [PtrInv] in
/-- The pointer an object holds, checked not to be null (`nullGuard`):
where it has a value, the pointer is not null (§6.3.2.3p3). -/
theorem evalRv_nullGuard (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {env : Env} {x : Ident} {p qv : Pointer} {id : AllocId} {m : Mem}
    (hl : (env ++ ctx.globals).lookup x = some p) (hcell : CellP ctx.dm m id p)
    (hP : HoldsP ctx.dm m id qv) (hPt : LiveP m qv)
    (q1 q : Quals) (t1 t2 t : CType) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.comma (.binop .div .int (.intConst .int 1)
        (.ptrCmp .ne (.load (.pointer q1 t1) (.var x)) (.nullPtr t2)))
        (.load (.pointer q t) (.var x))) m)
      (fun v m' => v = .ptr qv ∧ m' = m ∧ qv ≠ Pointer.null) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F _ >>= fun _ => evalRv ctx env F _) m) _
    refine OkM.bind (P := fun _ m1 => m1 = m ∧ qv ≠ Pointer.null) ?_ ?_
    · cases F with
      | zero => exact OkM.fuel
      | succ F1 =>
        show OkM ((evalRv ctx env F1 (.intConst .int 1) >>= fun v1 => act (asIntOf .int v1) >>=
          fun a => evalRv ctx env F1 (.ptrCmp .ne (.load (.pointer q1 t1) (.var x)) (.nullPtr t2))
            >>= fun v2 => act (binopVal ctx .div .int a v2)) m) _
        cases F1 with
        | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
        | succ F2 =>
          refine OkM.bind (P := fun v m1 => v = .int .int 1 ∧ m1 = m)
            (OkM.act (OkA.of_eq (constVal_ok (int_one hpos) m) ⟨rfl, rfl⟩)) ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine OkM.eq_abind (asIntOf_ok .int 1 _) ?_
          refine OkM.bind (evalRv_ptrNe hptr hl hcell hP hPt q1 t1 t2 (F2 + 1)) ?_
          rintro _ _ ⟨rfl, rfl⟩
          exact OkM.act ((binopVal_guard hpos _ _).mono fun _ m' h =>
            ⟨h.2, fun e => by subst e; simp [Pointer.null] at h⟩)
    · rintro _ _ ⟨rfl, hnn⟩
      exact (evalRv_ptrVar hptr hl hcell hP q t F).mono fun v m' h => ⟨h.1, h.2, hnn⟩

/-! ## Where a pointer that moves points -/

/-- `q` and `q'` point into one live object, or one past its last byte. -/
def Near (m : Mem) (q q' : Pointer) : Prop :=
  ∃ id a, m.allocs[id]? = some a ∧ a.live = true ∧ a.kind = .object ∧ q.prov = .alloc id ∧
    q'.prov = .alloc id ∧ a.base ≤ q.addr ∧ q.addr ≤ a.base + a.size ∧ a.base ≤ q'.addr ∧
    q'.addr ≤ a.base + a.size

omit [PtrInv] in
theorem Near.symm {m : Mem} {q q' : Pointer} (h : Near m q q') : Near m q' q := by
  obtain ⟨id, a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨id, a, h1, h2, h3, h5, h4, h8, h9, h6, h7⟩

omit [PtrInv] in
theorem Near.objectOf {m : Mem} {q q' : Pointer} (h : Near m q q') :
    ∃ id a, m.objectOf q = .ok (id, a) ∧ m.objectOf q' = .ok (id, a) := by
  obtain ⟨id, a, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨id, a, by simp [Mem.objectOf, h4, h1, h2, h3], by simp [Mem.objectOf, h5, h1, h2, h3]⟩

omit [PtrInv] in
theorem Near.live {m : Mem} {q q' : Pointer} (h : Near m q q') : LiveP m q := by
  obtain ⟨id, a, h1, h2, h3, h4, -⟩ := h
  intro id' e
  rw [h4] at e
  cases e
  exact ⟨a, h1, h2⟩

omit [PtrInv] in
/-- A pointer moved on within the object it points into (§6.5.6p8). -/
theorem Near.ptrAddVal {m : Mem} {q q' : Pointer} (h : Near m q q') {U : CType} {s al : Nat}
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) {c : Int}
    (hc : (q'.addr : Int) = q.addr + c * s) (k : IntKind) :
    ptrAddVal ctx U q (.int k c) m = .ok (.ptr q', m) := by
  obtain ⟨id, a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨qp, qa⟩ := q
  obtain ⟨qp', qa'⟩ := q'
  simp only at h4 h5 h6 h7 h8 h9 hc
  subst h4; subst h5
  have ho : m.objectOf ⟨.alloc id, qa⟩ = .ok (id, a) := by simp [Mem.objectOf, h1, h2, h3]
  have h0 : ¬ (qa < a.base ∨ a.base + a.size < qa) := by omega
  have h0' : ¬ ((qa : Int) + c * s < a.base ∨ (a.base : Int) + a.size < (qa : Int) + c * s) := by omega
  have e : ((qa : Int) + c * s).toNat = qa' := by omega
  have hp : m.ptrAdd ⟨.alloc id, qa⟩ c s = .ok ⟨.alloc id, qa'⟩ := by
    simp only [Mem.ptrAdd, ho, bind, Except.bind, h0, h0', ↓reduceIte, e, pure, Except.pure]
  have hp := Mem.move_of (w := 8 * ctx.dm.sizeofPointer) hp
  simp [Interp.ptrAddVal, asInt, sizeAlignOf, hU, hp, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

omit [PtrInv] in
/-- Two pointers into one object are compared by their addresses (§6.5.8p5). -/
theorem Near.ptrCmpVal {m : Mem} {q q' : Pointer} (h : Near m q q') (op : DataModel.CmpOp) :
    ptrCmpVal op q (.ptr q') m =
      .ok (.int .int (DataModel.cmp op (q.addr : Int) q'.addr), m) := by
  have h1 := ptrEq_live h.live h.symm.live
  obtain ⟨id, a, h2, h3⟩ := h.objectOf
  have h4 : m.ptrRel q q' = .ok (q.addr, q'.addr) := by
    obtain ⟨id', a', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
    have e : a' = a := by simp [Mem.objectOf, g4, g1, g2, g3] at h2; exact h2.2
    subst e
    simp [Mem.ptrRel, h2, h3, bind, Except.bind, pure, Except.pure]
    omega
  have h4 := Mem.order_of h4
  cases op <;>
    simp [Interp.ptrCmpVal, asPtr, h1, h4, liftUB, bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, intVal, DataModel.cmp,
      DataModel.cmpBool]
  · by_cases e : q.addr = q'.addr <;> simp [e] <;> omega
  · by_cases e : q.addr = q'.addr <;> simp [e] <;> omega

/-- The object that the environment has at a position, of a type of the profile. -/
theorem Vars.obj_at {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env)
    {k : Nat} {x : Ident} {id : AllocId} {base : Nat}
    (he : env.reverse[k]? = some (x, ⟨.alloc id, base⟩))
    (hok : okType ctx.dm ctx.tenv depth (Θ id) = true) (hne : Θ id ≠ adrTy ctx.dm) :
    ∃ b ro, HoldsG ctx.dm ctx.tenv m (Θ id) b ro id ⟨.alloc id, base⟩ := by
  obtain ⟨v, hk⟩ : ∃ v, Γ.reverse[k]? = some v := by
    have h1 := (List.getElem?_eq_some_iff.1 he).1
    rw [List.length_reverse, ← hv.len] at h1
    exact ⟨_, List.getElem?_eq_getElem (by simpa using h1)⟩
  obtain ⟨id', hh⟩ := hv.ent_at hk he
  have e : id' = id := by have := hh.prov; cases this; rfl
  subst e
  cases ha : v.adr with
  | some r =>
    have := hh.adr ha
    exfalso
    cases r with
    | free => exact hne this.2
    | held r => rw [this.2.1, okType_heldTy] at hok; cases hok
    | far U ro => rw [this.2.1, okType_heldTy] at hok; cases hok
    | lock => rw [this.2, okType_heldTy] at hok; cases hok
  | none =>
    have hs := hh.slot ha
    rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
    · rw [((Slot.ptr_iffg hl).1 hs).1.1, Var.gty_ptr hl] at hok
      cases hok
    · cases hfz : v.hidden with
      | true =>
        rw [((Slot.obj_iffx hnp).1 hs).1.1, Var.gty_hidden hfz] at hok
        cases hok
      | false =>
        obtain ⟨h1, h2⟩ := (Slot.obj_iff hnp hfz).1 hs
        rw [h1]
        exact ⟨_, _, h2⟩

/-- Two objects of the profile in one allocation, and pointers into them or one past
them. -/
theorem Pointee.room {m : Mem} {U : CType} {c c' : Bool} {pr : Provenance} {x y s al d d' : Nat}
    (h1 : Pointee ctx.dm ctx.tenv Θ N m U c ⟨pr, x⟩) (h2 : Pointee ctx.dm ctx.tenv Θ N m U c' ⟨pr, y⟩)
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) (hd : d ≤ s) (hd' : d' ≤ s) :
    Near m ⟨pr, x + d⟩ ⟨pr, y + d'⟩ := by
  obtain ⟨id0, base0, o0, -, e0, hs0, hh0⟩ := h1
  obtain ⟨id1, base1, o1, -, e1, hs1, hh1⟩ := h2
  cases e0
  simp only [Pointer.mk.injEq, Provenance.alloc.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have hw0 := hh0.wf
  obtain ⟨a, S, A, ha, ep, hl, hk, -, -, hS, hsize, -, -, -, -⟩ := hh0
  cases ep
  obtain ⟨a', S', A', ha', ep', -⟩ := hh1
  rw [ha] at ha'
  cases ha'
  cases ep'
  obtain ⟨-, s0, a0, hU0, hle0, -, -⟩ := hs0.bounds hw0 hS
  obtain ⟨-, s1, a1, hU1, hle1, -, -⟩ := hs1.bounds hw0 hS
  rw [hU] at hU0 hU1
  cases hU0
  cases hU1
  refine ⟨id0, a, ha, hl, hk, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega

omit [PtrInv] in
/-- An integer type has no array in it. -/
theorem Sub.arr_ne_int {dm : DataModel} {tenv : TypeEnv} {T U : CType} {o n : Nat} (h : Sub dm tenv T o (.array U n)) :
    ∀ k, T ≠ .int k := fun k e => by
  subst e
  obtain ⟨-, e⟩ := h.int_inv rfl
  cases e

/-- A pointer to an object that is live (`PtOK.valid`) and not null. -/
theorem valid_room {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {j : Nat}
    {q : Pointer} (h : q = Pointer.null ∨ InObj ctx.dm ctx.tenv Θ N m q ∨ InEnv ctx.dm ctx.tenv Θ env j q)
    (hn : q ≠ Pointer.null) : Near m q q := by
  rcases h.resolve_left hn with ⟨idt, base, S, A, -, hp, hS, h1, h2, hh⟩ |
    ⟨k, x, id, base, S, A, -, he, hp, hok, hne, hS, h1, h2⟩
  · obtain ⟨a, S', A', ha, ep, hl, hk, -, -, hS', hsize, -⟩ := hh
    cases ep
    rw [hS] at hS'
    cases hS'
    exact ⟨idt, a, ha, hl, hk, hp, hp, h1, by omega, h1, by omega⟩
  · obtain ⟨b, ro, a, S', A', ha, ep, hl, hk, -, -, hS', hsize, -⟩ := hv.obj_at he hok hne.1
    cases ep
    rw [hS] at hS'
    cases hS'
    exact ⟨id, a, ha, hl, hk, hp, hp, h1, by omega, h1, by omega⟩

/-- `q` moved on by `c` elements. -/
def Pointer.shift (q : Pointer) (c : Int) (s : Nat) : Pointer := ⟨q.prov, (q.addr + c * s).toNat⟩

omit [PtrInv] in
theorem Pointer.shift_nat (q : Pointer) (c s : Nat) : Pointer.shift q (c : Int) s = ⟨q.prov, q.addr + c * s⟩ := by
  unfold Pointer.shift
  rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]

omit [PtrInv] in
theorem Pointer.shift_zero (q : Pointer) (s : Nat) : Pointer.shift q 0 s = q := by
  have := Pointer.shift_nat q 0 s
  simpa using this

/-- A pointer that a fact says there are `c` elements after, or before, is moved on
within its object. -/
theorem FactOK.room {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {j : Nat}
    {U : CType} {c : Bool} {s al : Nat} {q : Pointer} {f : Fact}
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al))
    (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) {d : Int} (hd : d ≠ 0)
    (h1 : 0 ≤ d → d.toNat ≤ f.ahead) (h2 : d < 0 → d.natAbs ≤ f.behind) :
    Near m q (Pointer.shift q d s) ∧ ((Pointer.shift q d s).addr : Int) = q.addr + d * s := by
  have fwd : ∀ {K : Int} {c : Bool}, Fwd ctx.dm ctx.tenv Θ N m U c s q K → 0 < d → d ≤ K →
      Near m q (Pointer.shift q d s) ∧ ((Pointer.shift q d s).addr : Int) = q.addr + d * s := by
    intro K c hK hd0 hle
    obtain ⟨e, rfl⟩ : ∃ e : Nat, d = (e + 1 : Nat) := ⟨d.toNat - 1, by omega⟩
    have e0 := hK 0 (by omega)
    have e1 := hK e (by omega)
    have := e0.room e1 hU (Nat.zero_le _) (Nat.le_refl _)
    rw [Pointer.shift_nat, Nat.succ_mul, ← Nat.add_assoc]
    simp only [Nat.zero_mul, Nat.add_zero] at this
    refine ⟨this, ?_⟩
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega
  cases f with
  | arr r k b e =>
    obtain ⟨id, base, o, n, i, -, he, hty, hok, hne, -, -, hsub, rfl, hb, hn⟩ := h
    obtain ⟨b', ro, hh⟩ := hv.obj_at he (by rw [hty]; exact hok) (by rw [hty]; exact hne)
    rw [hty] at hh
    have hw := hh.wf
    obtain ⟨a, S, A, ha, ep, hl, hk, -, -, hS, hsize, -⟩ := hh
    cases ep
    obtain ⟨-, s0, a0, hU0, hle0, -, -⟩ := hsub.bounds hw hS
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [Fact.ahead, Fact.behind] at h1 h2
      omega
    rw [sizeAlign_array hU (Nat.pos_of_ne_zero hn0)] at hU0
    cases hU0
    simp only [Fact.ahead, Fact.behind] at h1 h2
    obtain ⟨i', hi', hi2⟩ : ∃ i' : Nat, (i' : Int) = i + d ∧ i' ≤ n := ⟨(i + d).toNat, by omega, by omega⟩
    have h3 : i * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
    have h4 : i' * s ≤ n * s := Nat.mul_le_mul_right s hi2
    have h5 : ((i' * s : Nat) : Int) = (i * s : Nat) + d * s := by
      rw [Int.natCast_mul, Int.natCast_mul, hi', Int.add_mul]
    have h6 : ((Pointer.shift ⟨.alloc id, a.base + o + i * s⟩ d s).addr : Int) =
        ((a.base + o + i * s : Nat) : Int) + d * s := by
      unfold Pointer.shift
      simp only
      omega
    refine ⟨⟨id, a, ha, hl, hk, rfl, rfl, ?_, ?_, ?_, ?_⟩, h6⟩ <;> simp only at * <;> omega
  | base x k cn b e =>
    obtain ⟨p, id, q0, i, -, -, -, -, rfl, hb, hn, hf, -⟩ := h
    simp only [Fact.ahead, Fact.behind] at h1 h2
    by_cases hd0 : 0 ≤ d
    · exact fwd (hf.step i) (by omega) (by omega)
    · obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i + d := ⟨(i + d).toNat, by omega⟩
      have e1 := hf (i - 1) (by omega)
      have e2 := hf i' (by omega)
      have h3 := e1.room e2 hU (Nat.le_refl _) (Nat.zero_le _)
      have h4 : (i - 1) * s + s = i * s := by rw [← Nat.succ_mul]; congr 1; omega
      have h5 : ((i' * s : Nat) : Int) = (i * s : Nat) + d * s := by
        rw [Int.natCast_mul, Int.natCast_mul, hi', Int.add_mul]
      have h6 : Pointer.shift ⟨q0.prov, q0.addr + i * s⟩ d s = ⟨q0.prov, q0.addr + i' * s⟩ := by
        unfold Pointer.shift
        simp only [Pointer.mk.injEq, true_and]
        omega
      rw [h6]
      rw [Nat.add_assoc, h4, Nat.add_zero] at h3
      exact ⟨h3, by simp only; omega⟩
  | upto x k e z =>
    obtain ⟨p, id, qx, i, -, -, -, -, -, hi, hf, -⟩ := h
    simp only [Fact.ahead, Fact.behind] at h1 h2
    exact fwd hf (by omega) (by omega)
  | own e =>
    simp only [Fact.ahead, Fact.behind] at h1 h2
    exact fwd h (by omega) (by omega)
  | lin x k i t d' e =>
    obtain ⟨-, vn, vi, -, -, he, hf⟩ := h
    simp only [Fact.ahead, Fact.behind] at h1 h2
    exact fwd hf (by omega) (by omega)

/-! ### What the facts say after a move -/

omit [PtrInv] in
theorem convert_mod {dm : DataModel} {t : IntKind} (hb : t ≠ .bool) (hs : dm.isSigned t = false) (x : Int) :
    dm.convert t x = x % (2 : Int) ^ dm.width t := by
  simp [DataModel.convert, hb, hs]

omit [PtrInv] in
/-- A number less a constant that is not greater, as the arithmetic of a type has it. -/
theorem linVal_sub {dm : DataModel} {t : IntKind} (hb : t ≠ .bool) {x c : Int} (h0 : 0 ≤ c)
    (h : dm.isSigned t = true ∨ c ≤ linVal dm t x) : linVal dm t (x - c) = linVal dm t x - c := by
  unfold linVal at h ⊢
  cases hs : dm.isSigned t
  · simp only [hs, Bool.false_eq_true, false_or, ↓reduceIte] at h ⊢
    rw [convert_mod hb hs] at h ⊢
    rw [convert_mod hb hs]
    have hM : (0 : Int) < (2 : Int) ^ dm.width t := Int.pow_pos (by decide)
    generalize (2 : Int) ^ dm.width t = M at h hM ⊢
    have h1 := Int.emod_nonneg x (Int.ne_of_gt hM)
    have h2 := Int.emod_lt_of_pos x hM
    rw [← Int.emod_sub_emod x M c]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · simp

omit [PtrInv] in
theorem linVal_conv {dm : DataModel} {t : IntKind} (hb : t ≠ .bool) (x d : Int) :
    linVal dm t (linVal dm t x + d) = linVal dm t (x + d) := by
  unfold linVal
  cases hs : dm.isSigned t
  · simp only [Bool.false_eq_true, ↓reduceIte, convert_mod hb hs]
    exact Int.emod_add_emod _ _ _
  · simp

/-- What a fact says of the pointer `c` elements on (`Fact.step`). -/
theorem FactOK.step {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s al : Nat} {q : Pointer}
    {f f' : Fact} (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al))
    (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) {d : Int} (hs : f.step ctx.dm d = some f') :
    FactOK ctx.dm ctx.tenv Θ N m env j U c s (Pointer.shift q d s) f' := by
  unfold Fact.step at hs
  split at hs
  · rename_i hd
    obtain ⟨n, rfl⟩ : ∃ n : Nat, d = n := ⟨d.toNat, by omega⟩
    simp only [Int.toNat_natCast] at hs
    rw [Pointer.shift_nat]
    have hin : ∀ {K : Int}, Fwd ctx.dm ctx.tenv Θ N m U c s q K → (n : Int) ≤ K →
        q ≠ Pointer.null → (⟨q.prov, q.addr + n * s⟩ : Pointer) ≠ Pointer.null := by
      intro K hf hn hq
      cases n with
      | zero => simpa using hq
      | succ n =>
        obtain ⟨_, _, _, _, _, hp, _⟩ := (hf n (by omega)).inObj hU s (Nat.le_refl _)
        intro e
        rw [Pointer.mk.injEq] at e
        simp only at hp
        rw [e.1] at hp
        cases hp
    split at hs
    · rename_i r k b e
      split at hs <;> cases hs
      obtain ⟨id, base, o, N', i, h1, h2, h3, h4, h4', h5, h6, h7, rfl, h9, h10⟩ := h
      exact ⟨id, base, o, N', i + n, h1, h2, h3, h4, h4', h5, h6, h7, by simp only [Pointer.mk.injEq, true_and, Nat.add_mul]; omega,
        by omega, by omega⟩
    · rename_i x k cn b e
      split at hs <;> cases hs
      obtain ⟨p, id, q0, i, h1, h2, h3, h4, rfl, h6, h7, h8⟩ := h
      exact ⟨p, id, q0, i + n, h1, h2, h3, h4, by simp only [Pointer.mk.injEq, true_and, Nat.add_mul]; omega, by omega,
        (h7.imp (fun h => by omega) fun h => by omega), h8⟩
    · rename_i x k e z
      split at hs <;> cases hs
      obtain ⟨p, id, qx, i, h1, h2, h3, h4, rfl, h6, h7, h8⟩ := h
      refine ⟨p, id, _, i - n, h1, h2, h3, h4, ?_, by omega, ?_, fun hz => hin h7 (by omega) (h8 hz)⟩
      · simp only [Pointer.mk.injEq, true_and]
        rw [Nat.add_assoc, ← Nat.add_mul]
        congr 2
        omega
      · have := h7.step n
        rwa [show ((i : Int) - n) = ((i - n : Nat) : Int) by omega] at this
    · rename_i e
      split at hs <;> cases hs
      have := Fwd.step h n
      show Fwd _ _ _ _ _ _ _ _ _ ((e - n : Nat) : Int)
      rwa [show ((e : Int) - n) = ((e - n : Nat) : Int) by omega] at this
    · rename_i x k i t d e
      split at hs <;> cases hs
      rename_i hc
      obtain ⟨h0, vn, vi, h1, h2, h3, h4⟩ := h
      have hv : linVal ctx.dm t (vn - vi + (d - n)) = linVal ctx.dm t (vn - vi + d) - n := by
        rw [← Int.add_sub_assoc]
        refine linVal_sub h0 (by omega) ?_
        rcases hc with hc | hc
        · by_cases hz : n = 0
          · subst hz
            by_cases hsg : ctx.dm.isSigned t = true
            · exact .inl hsg
            · refine .inr ?_
              unfold linVal
              simp only [hsg, Bool.false_eq_true, ↓reduceIte]
              rw [convert_mod h0 (by simpa using hsg)]
              exact Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
          · exact .inr (by omega)
        · exact .inl hc
      refine ⟨h0, vn, vi, h1, h2, ?_, ?_⟩
      · rw [hv]
        omega
      · rw [hv]
        exact h4.step n
  · rename_i hd
    obtain ⟨n, rfl⟩ : ∃ n : Nat, d = -(n : Int) := ⟨d.natAbs, by omega⟩
    have hn : (-(n : Int)).natAbs = n := by omega
    simp only [hn] at hs
    have back : ∀ {a i : Nat}, n ≤ i → Pointer.shift ⟨q.prov, a + i * s⟩ (-(n : Int)) s =
        ⟨q.prov, a + (i - n) * s⟩ := by
      intro a i hi
      unfold Pointer.shift
      simp only [Pointer.mk.injEq, true_and]
      have h1 : ((i * s : Nat) : Int) = (((i - n) * s : Nat) : Int) + (n : Int) * s := by
        rw [← Int.natCast_mul, ← Int.natCast_add, ← Nat.add_mul]
        congr 2
        omega
      rw [Int.neg_mul]
      omega
    split at hs
    · rename_i r k b e
      split at hs <;> cases hs
      obtain ⟨id, base, o, N', i, h1, h2, h3, h4, h4', h5, h6, h7, rfl, h9, h10⟩ := h
      exact ⟨id, base, o, N', i - n, h1, h2, h3, h4, h4', h5, h6, h7, back (by omega), by omega, by omega⟩
    · rename_i x k cn b e
      split at hs <;> cases hs
      obtain ⟨p, id, q0, i, h1, h2, h3, h4, rfl, h6, h7, h8⟩ := h
      exact ⟨p, id, q0, i - n, h1, h2, h3, h4, back (by omega), by omega, by omega, h8⟩
    · cases hs

/-- What a fact says of the pointer `v` elements on, for some `v` that is at most `u`
(`Fact.range`). -/
theorem FactOK.range {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer}
    {f f' : Fact} (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) {u v : Nat} (hv : v ≤ u)
    (hs : f.range u = some f') :
    FactOK ctx.dm ctx.tenv Θ N m env j U c s (Pointer.shift q (v : Int) s) f' := by
  rw [Pointer.shift_nat]
  unfold Fact.range at hs
  split at hs
  · split at hs <;> cases hs
    obtain ⟨id, base, o, N', i, h1, h2, h3, h4, h4', h5, h6, h7, rfl, h9, h10⟩ := h
    exact ⟨id, base, o, N', i + v, h1, h2, h3, h4, h4', h5, h6, h7, by simp only [Pointer.mk.injEq, true_and, Nat.add_mul]; omega,
      by omega, by omega⟩
  · split at hs <;> cases hs
    obtain ⟨p, id, q0, i, h1, h2, h3, h4, rfl, h6, h7, h8⟩ := h
    refine ⟨p, id, q0, i + v, h1, h2, h3, h4, by simp only [Pointer.mk.injEq, true_and, Nat.add_mul]; omega, by omega, ?_, h8⟩
    exact h7.imp (fun h => by omega) fun h => by omega
  · split at hs <;> cases hs
    rename_i e _
    exact (Fwd.step h v).mono (by omega)
  · cases hs

/-! ### Integers without side effects -/

omit [PtrInv] in
/-- A value of a type that a longer signed type has as one that is not negative. -/
theorem convert_signed_nonneg {dm : DataModel} (hw : ∀ k, 0 < dm.width k) {k k2 : IntKind} {x : Int}
    (hs : dm.isSigned k2 = true) (hle : dm.width k ≤ dm.width k2) (hx : dm.inRange k x)
    (h0 : 0 ≤ dm.convert k2 x) : dm.convert k2 x = x := by
  have hb : k2 ≠ .bool := by rintro rfl; cases hs
  obtain ⟨w, hw2⟩ : ∃ w, dm.width k2 = w + 1 := ⟨dm.width k2 - 1, by have := hw k2; omega⟩
  have hM : (2 : Int) ^ dm.width k2 = 2 * 2 ^ w := by rw [hw2, Int.pow_succ]; omega
  have hle2 : (2 : Int) ^ dm.width k ≤ 2 ^ dm.width k2 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hle
    exact_mod_cast this
  by_cases hin : dm.inRange k2 x
  · exact dm.convert_of_inRange _ _ (hw k2) hin
  · have hpos : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    have hx0 : 0 ≤ x ∧ x < 2 ^ dm.width k2 := by
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue at hx hin
      cases hk : dm.isSigned k
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hx
        omega
      · exfalso
        apply hin
        simp only [hk, hs, ↓reduceIte] at hx ⊢
        have : (2 : Int) ^ (dm.width k - 1) ≤ 2 ^ (dm.width k2 - 1) := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show dm.width k - 1 ≤ dm.width k2 - 1 by omega)
          exact_mod_cast this
        omega
    simp only [DataModel.convert, hb, hs, ↓reduceIte] at h0 ⊢
    unfold Int.bmod at h0 ⊢
    have e : ((2 ^ dm.width k2 : Nat) : Int) = 2 ^ dm.width k2 := by simp
    rw [e, Int.emod_eq_of_lt hx0.1 hx0.2] at h0 ⊢
    dsimp only at h0 ⊢
    split at h0
    · rename_i h1; simp only [h1, ↓reduceIte]
    · omega

/-- The value of an integer object that has been assigned (§6.3.2.1p2). -/
theorem evalRv_scalar {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {x : Ident} {w : Var}
    (hs : Γ.scalar x = some w) (hi : w.init = true) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.load (.int w.kind) (.var x)) m)
      (fun v m' => m' = m ∧ ∃ y, v = .int w.kind y) := by
  obtain ⟨id, p, hl, hh⟩ := hv.read_scalar hs
  rw [hi] at hh
  have ⟨a, ha, _, _, _, _, _, _, hr⟩ := hh
  obtain ⟨y, hy⟩ := hr rfl
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalLv ctx env F (.var x) >>= fun p => act (loadVal ctx (.int w.kind) p)) m) _
    refine OkM.bind (evalLv_var hl F m) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact OkM.act (OkA.of_eq (loadVal_dec hh ha hy) ⟨rfl, y, rfl⟩)

/-- An integer expression without side effects (`stillInt`) has a value of its type, and
the memory is as it was. -/
theorem stillInt_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) :
    ∀ (e : Expr) {k : IntKind}, stillInt ctx.dm Γ e = some k → ∀ fuel,
      OkM (evalRv ctx env fuel e m) (fun v m' => m' = m ∧ ∃ y, v = .int k y) := by
  intro e
  fun_induction stillInt ctx.dm Γ e with
  | case1 k0 v hr =>
    intro k h fuel
    cases h
    cases fuel with
    | zero => exact OkM.fuel
    | succ F => exact OkM.act (OkA.of_eq (constVal_ok hr m) ⟨rfl, v, rfl⟩)
  | case3 k0 x w hs hc =>
    intro k h fuel
    cases h
    obtain ⟨rfl, hi⟩ := hc
    exact evalRv_scalar hv hs hi fuel
  | case6 s k0 e ih =>
    intro k h fuel
    cases he : stillInt ctx.dm Γ e with
    | none => rw [he] at h; cases h
    | some k1 =>
      rw [he] at h
      cases h
      cases fuel with
      | zero => exact OkM.fuel
      | succ F =>
        show OkM ((evalRv ctx env F e >>= fun v => act (castVal ctx (.int k0) v)) m) _
        refine OkM.bind (ih he F) ?_
        rintro _ _ ⟨rfl, y, rfl⟩
        exact OkM.act (OkA.of_eq (castVal_int _ _ _ _) ⟨rfl, _, rfl⟩)
  | case7 op k0 e hc ih =>
    intro k h fuel
    cases h
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalRv ctx env F e >>= fun v => act (unopVal ctx op k0 v)) m) _
      refine OkM.bind (ih hc F) ?_
      rintro _ _ ⟨rfl, y, rfl⟩
      exact OkM.act ((unopVal_int op k0 y _).mono fun _ _ h => ⟨h.2, h.1⟩)
  | case9 op k0 a b ka kb hb ha hc iha ihb =>
    intro k h fuel
    cases h
    obtain ⟨rfl, hk⟩ := hc
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalRv ctx env F a >>= fun v1 => act (asIntOf ka v1) >>= fun x =>
        evalRv ctx env F b >>= fun v2 => act (binopVal ctx op ka x v2)) m) _
      refine OkM.bind (iha ha F) ?_
      rintro _ _ ⟨rfl, x, rfl⟩
      refine OkM.eq_abind (asIntOf_ok ka x _) ?_
      refine OkM.bind (ihb hb F) ?_
      rintro _ _ ⟨rfl, y, rfl⟩
      exact OkM.act ((binopVal_int (hk.imp (fun e => ⟨y, by rw [e]⟩) fun e => ⟨e, kb, y, rfl⟩) _).mono fun _ _ h => ⟨h.2, h.1⟩)
  | _ => intro k h; first | (cases h; done) | simp_all

/-- The value of an integer object that no pointer points to (`IntAt`). -/
theorem load_intAt {env : Env} {m m' : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {x : Ident} {k : Nat} {t : IntKind} {y : Int}
    (hk : Γ.pos x = some k) (hx : IntAt ctx.dm ctx.tenv Θ m (env ++ ctx.globals) k x t y) {fuel : Nat} {v : Value}
    (h : evalRv ctx env fuel (.load (.int t) (.var x)) m = .ok (v, m')) : m' = m ∧ v = .int t y := by
  obtain ⟨p, id, h1, h2, h3, ⟨a, h4, h5⟩, h6⟩ := hx
  obtain ⟨a', h7, h8⟩ := hv.pos_lookup hk
  rw [h1] at h8
  cases h8
  obtain ⟨pc, h9, h10, -, rfl⟩ := evalRv_loadVar_inv h
  rw [lookupVar_ok h7 _] at h9
  cases h9
  rw [loadVal_dec h6 h4 h5] at h10
  cases h10
  exact ⟨rfl, rfl⟩

omit [PtrInv] in
theorem IntAt.inRange (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {x : Ident} {k : Nat}
    {t : IntKind} {y : Int} (hx : IntAt ctx.dm ctx.tenv Θ m env k x t y) : ctx.dm.inRange t y := by
  obtain ⟨p, id, -, -, -, ⟨a, -, h5⟩, -⟩ := hx
  exact decodeInt_inRange (width_pos (hpos t)) h5.1

omit [PtrInv] in
theorem linVal_in {dm : DataModel} {t : IntKind} (hw : 0 < dm.width t) {x : Int} (h : dm.inRange t x) :
    linVal dm t x = x := by
  unfold linVal
  split
  · rfl
  · exact dm.convert_of_inRange _ _ hw h

omit [PtrInv] in
theorem arith_add_lin {dm : DataModel} {t : IntKind} {a b r : Int} (h : dm.arith .add t a b = .ok r) :
    r = linVal dm t (a + b) := by
  unfold linVal
  cases hs : dm.isSigned t
  · simp only [DataModel.arith, DataModel.wrapOrOverflow, hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h
    rfl
  · simpa using (arith_add_signed hs h).1

omit [PtrInv] in
theorem arith_sub_lin {dm : DataModel} {t : IntKind} {a b r : Int} (h : dm.arith .sub t a b = .ok r) :
    r = linVal dm t (a - b) := by
  unfold linVal
  cases hs : dm.isSigned t
  · simp only [DataModel.arith, DataModel.wrapOrOverflow, hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h
    rfl
  · simpa using (arith_sub_signed hs h).1

/-- The number an expression that `linOf` takes apart has, if it has one. -/
theorem linOf_val (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {n : Ident} {i : Option (Ident × Nat)} {t : IntKind}
    {kn : Nat} {vn vi : Int} (hb : t ≠ .bool) (hn : Γ.pos n = some kn)
    (hxn : IntAt ctx.dm ctx.tenv Θ m (env ++ ctx.globals) kn n t vn)
    (hxi : match i with
      | none => vi = 0
      | some (y, k) => IntAt ctx.dm ctx.tenv Θ m (env ++ ctx.globals) k y t vi) :
    ∀ (a : Expr) {i' : Option Ident} {d : Int}, linOf a = some (n, i', t, d) → Γ.isAt i' i = true →
      ∀ {fuel : Nat} {v : Value} {m' : Mem}, evalRv ctx env fuel a m = .ok (v, m') →
        m' = m ∧ v = .int t (linVal ctx.dm t (vn - vi + d)) := by
  intro a
  fun_induction linOf a with
  | case1 t0 n0 =>
    intro i' d h hat fuel v m' he
    cases h
    cases i with
    | some i => simp [Scope.isAt] at hat
    | none =>
      dsimp only at hxi
      subst hxi
      obtain ⟨rfl, rfl⟩ := load_intAt hv hn hxn he
      refine ⟨rfl, ?_⟩
      rw [Int.sub_zero, Int.add_zero, linVal_in (width_pos (hpos t)) (hxn.inRange hpos)]
  | case2 t0 t1 n0 t2 i0 hc =>
    intro i' d h hat fuel v m' he
    cases h
    obtain ⟨rfl, rfl⟩ := hc
    cases i with
    | none => simp [Scope.isAt] at hat
    | some i =>
      obtain ⟨y, k⟩ := i
      simp only [Scope.isAt, decide_eq_true_eq] at hat
      obtain ⟨rfl, hp⟩ := hat
      obtain ⟨f, x, m1, kb, z, r, rfl, h1, h2, h3, rfl⟩ := evalRv_binop_inv he
      obtain ⟨rfl, e1⟩ := load_intAt hv hn hxn h1
      cases e1
      obtain ⟨rfl, e2⟩ := load_intAt hv hp hxi h2
      cases e2
      exact ⟨rfl, by rw [Int.add_zero, arith_sub_lin h3]⟩
  | case4 t0 a t1 d0 n0 i0 t' d' hl hc ih =>
    intro i' d h hat fuel v m' he
    cases h
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨f, x, m1, kb, z, r, rfl, h1, h2, h3, rfl⟩ := evalRv_binop_inv he
    obtain ⟨rfl, e1⟩ := ih hl hat h1
    cases e1
    cases evalRv_const_inv h2
    cases evalRv_const_mem h2
    exact ⟨rfl, by rw [arith_add_lin h3, linVal_conv hb, Int.add_assoc]⟩
  | case7 t0 a t1 d0 n0 i0 t' d' hl hc ih =>
    intro i' d h hat fuel v m' he
    cases h
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨f, x, m1, kb, z, r, rfl, h1, h2, h3, rfl⟩ := evalRv_binop_inv he
    obtain ⟨rfl, e1⟩ := ih hl hat h1
    cases e1
    cases evalRv_const_inv h2
    cases evalRv_const_mem h2
    refine ⟨rfl, ?_⟩
    have e := linVal_conv (dm := ctx.dm) hb (vn - vi + d') (-d0)
    rw [arith_sub_lin h3, Int.sub_eq_add_neg (b := d0), e, Int.add_assoc, Int.sub_eq_add_neg (b := d0)]
  | _ => intro i' d h; cases h

omit [PtrInv] in
/-- `1 / (c), e`: the program ends where `c` is zero (§6.5.5p5), and else `e` is evaluated
where `c` holds. -/
theorem evalRv_assert (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {c e : Expr} {Q : Prop}
    {P : Value → Mem → Prop}
    (hc : ∀ fuel, OkM (evalRv ctx env fuel c m) (fun v m' => m' = m ∧ ∃ b, v = intVal b ∧ (b = true → Q)))
    (he : Q → ∀ fuel, OkM (evalRv ctx env fuel e m) P) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.comma (.binop .div .int (.intConst .int 1) c) e) m) P := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F _ >>= fun _ => evalRv ctx env F e) m) _
    refine OkM.bind (P := fun _ m1 => m1 = m ∧ Q) ?_ fun _ _ ⟨h1, h2⟩ => by rw [h1]; exact he h2 F
    cases F with
    | zero => exact OkM.fuel
    | succ F1 =>
      show OkM ((evalRv ctx env F1 (.intConst .int 1) >>= fun v1 => act (asIntOf .int v1) >>=
        fun a => evalRv ctx env F1 c >>= fun v2 => act (binopVal ctx .div .int a v2)) m) _
      cases F1 with
      | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
      | succ F2 =>
        refine OkM.bind (P := fun v m1 => v = .int .int 1 ∧ m1 = m)
          (OkM.act (OkA.of_eq (constVal_ok (int_one hpos) m) ⟨rfl, rfl⟩)) ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine OkM.eq_abind (asIntOf_ok .int 1 _) ?_
        refine OkM.bind (hc (F2 + 1)) ?_
        rintro _ _ ⟨rfl, b, rfl, hb⟩
        exact OkM.act ((binopVal_guard hpos _ _).mono fun _ m' h => ⟨h.2, hb h.1⟩)

omit [PtrInv] in
/-- `evalRv_assert`, where what follows is known with some fuel only. -/
theorem evalRv_assert_at (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {c e : Expr} {Q : Prop}
    {P : Value → Mem → Prop} {fuel : Nat}
    (hc : ∀ fuel, OkM (evalRv ctx env fuel c m) (fun v m' => m' = m ∧ ∃ b, v = intVal b ∧ (b = true → Q)))
    (he : Q → OkM (evalRv ctx env fuel e m) P) :
    OkM (evalRv ctx env (fuel + 1) (.comma (.binop .div .int (.intConst .int 1) c) e) m) P := by
  -- the condition alone: with an expression after it that keeps the memory
  have h := evalRv_assert hpos (e := .nullPtr .void) (P := fun _ m' => m' = m ∧ Q) hc
    (fun hq fuel => by
      cases fuel with
      | zero => exact OkM.fuel
      | succ F => exact OkM.pure ⟨rfl, hq⟩)
  show OkM ((evalRv ctx env fuel _ >>= fun _ => evalRv ctx env fuel e) m) _
  cases fuel with
  | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
  | succ F =>
    refine OkM.bind (P := fun _ m1 => m1 = m ∧ Q) ?_ fun _ _ ⟨h1, h2⟩ => by rw [h1]; exact he h2
    have h1 := h (F + 2)
    have h2 : OkM ((evalRv ctx env (F + 1) (.binop .div .int (.intConst .int 1) c) >>= fun _ =>
      evalRv ctx env (F + 1) (.nullPtr .void)) m) (fun _ m' => m' = m ∧ Q) := h1
    rw [Machine.M_bind_apply] at h2
    cases hx : evalRv ctx env (F + 1) (.binop .div .int (.intConst .int 1) c) m with
    | error e => rw [hx] at h2; exact h2
    | ok r => rw [hx] at h2; exact h2

/-! ### Scopes that differ in the facts only -/

omit [PtrInv] in
theorem Var.gty_ne_held {v : Var} (h : v.hidden = true) : v.gty ≠ heldTy := by
  unfold Var.gty
  simp only [h, ↓reduceIte]
  split
  · intro e; cases e
  · intro e; cases e

/-- The entry with other facts. -/
def Var.fact (v : Var) (g : List Fact → List Fact) : Var := { v with mv := v.mv.map g }

theorem Ent.fact {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (g : List Fact → List Fact)
    (h : Ent ctx.dm ctx.tenv Θ N m v id p) : Ent ctx.dm ctx.tenv Θ N m (v.fact g) id p := by
  cases hm : v.mv with
  | none =>
    have e : v.fact g = v := by
      cases v
      simp only at hm
      subst hm
      rfl
    rw [e]; exact h
  | some fs =>
    have hm' : (v.fact g).mv = some (g fs) := by simp [Var.fact, hm]
    cases ha : v.adr with
    | some r => exact .of_adr (v := v.fact g) (h.adr_agg ha) (h.adr ha) ha
    | none =>
      have hs := h.slot ha
      refine .of_slot (v := v.fact g) ?_ ha
      have hgty : (v.fact g).gty = v.gty := by simp [Var.fact, Var.gty, Var.hidden, Var.ty, hm]
      rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
      · obtain ⟨⟨h1, h2⟩, h3⟩ := (Slot.ptr_iffg hl).1 hs
        refine (Slot.ptr_iffg (v := v.fact g) hl).2 ⟨⟨h1.trans hgty.symm, h2⟩, h3.1, fun _ _ _ e => ?_,
          h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, fun q' U' _ hl' => h3.2.2.2.2.2 q' U' (by rw [hm]; simp) hl'⟩
        rw [hm'] at e; cases e
      · obtain ⟨⟨h1, h2⟩, h3⟩ := (Slot.obj_iffx hnp).1 hs
        exact (Slot.obj_iffx (v := v.fact g) hnp).2 ⟨⟨h1.trans hgty.symm, h2⟩, h3.1,
          fun _ q U _ _ e => absurd e (hnp q U), h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1,
          fun q U _ e => absurd e (hnp q U)⟩

theorem Vars.setMv {m : Mem} (p : Ident) (g : List Fact → List Fact) :
    ∀ {Γ : Scope} {env : Env}, Vars ctx.dm ctx.tenv Θ N m Γ env →
      Vars ctx.dm ctx.tenv Θ N m (Γ.setMv p g) env
  | [], [], h => h
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | v :: Γ, (x, px) :: env, h => by
    obtain ⟨h1, ⟨id, h2, h3, h4⟩, h5⟩ := h
    simp only [Scope.setMv]
    split
    · split
      · exact ⟨h1, ⟨id, h2.fact g, h3, h4⟩, h5⟩
      · exact ⟨h1, ⟨id, h2, h3, h4⟩, h5⟩
    · exact ⟨h1, ⟨id, h2, h3, h4⟩, h5.setMv p g⟩

theorem Vars.mapMv {m : Mem} (g : List Fact → List Fact) :
    ∀ {Γ : Scope} {env : Env}, Vars ctx.dm ctx.tenv Θ N m Γ env →
      Vars ctx.dm ctx.tenv Θ N m (Γ.mapMv g) env
  | [], [], h => h
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | v :: Γ, (x, px) :: env, h => by
    obtain ⟨h1, ⟨id, h2, h3, h4⟩, h5⟩ := h
    exact ⟨h1, ⟨id, h2.fact g, h3, h4⟩, h5.mapMv g⟩

theorem Vars.mapV {m : Mem} (g : Var → List Fact → List Fact) :
    ∀ {Γ : Scope} {env : Env}, Vars ctx.dm ctx.tenv Θ N m Γ env →
      Vars ctx.dm ctx.tenv Θ N m (Γ.mapV g) env
  | [], [], h => h
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | v :: Γ, (x, px) :: env, h => by
    obtain ⟨h1, ⟨id, h2, h3, h4⟩, h5⟩ := h
    exact ⟨h1, ⟨id, h2.fact (g v), h3, h4⟩, h5.mapV g⟩

omit [PtrInv] in
theorem Scope.setMv_len (p : Ident) (g : List Fact → List Fact) : ∀ Γ : Scope, (Γ.setMv p g).length = Γ.length
  | [] => rfl
  | v :: Γ => by
    simp only [Scope.setMv]
    split
    · split <;> rfl
    · simp [Scope.setMv_len p g Γ]

omit [PtrInv] in
theorem Scope.pos_setMv (p : Ident) (g : List Fact → List Fact) (x : Ident) :
    ∀ Γ : Scope, (Γ.setMv p g).pos x = Γ.pos x
  | [] => rfl
  | v :: Γ => by
    simp only [Scope.setMv]
    split
    · split <;> rfl
    · simp only [Scope.pos, Scope.setMv_len, Scope.pos_setMv p g x Γ]

omit [PtrInv] in
theorem Scope.pos_mapMv (g : List Fact → List Fact) (x : Ident) : ∀ Γ : Scope, (Γ.mapMv g).pos x = Γ.pos x
  | [] => rfl
  | v :: Γ => by
    have ih := Scope.pos_mapMv g x Γ
    show Scope.pos ({ v with mv := v.mv.map g } :: Scope.mapMv Γ g) x = _
    have hl : (Scope.mapMv Γ g).length = Γ.length := by simp [Scope.mapMv]
    simp only [Scope.pos, ih, hl]

omit [PtrInv] in
theorem Scope.pos_mapV (g : Var → List Fact → List Fact) (x : Ident) : ∀ Γ : Scope, (Γ.mapV g).pos x = Γ.pos x
  | [] => rfl
  | v :: Γ => by
    have ih := Scope.pos_mapV g x Γ
    show Scope.pos ({ v with mv := v.mv.map (g v) } :: Scope.mapV Γ g) x = _
    have hl : (Scope.mapV Γ g).length = Γ.length := by simp [Scope.mapV]
    simp only [Scope.pos, ih, hl]

omit [PtrInv] in
theorem Scope.pos_find' {x : Ident} : ∀ {Γ : Scope} {k : Nat}, Γ.pos x = some k → ∃ w, Γ.find x = some w
  | [], _, h => by simp [Scope.pos] at h
  | v :: Γ, k, h => by
    simp only [Scope.pos] at h
    simp only [Scope.find]
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      split at h
      · rename_i ha; exact ⟨v, by simp [ha]⟩
      · cases h
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact Scope.pos_find' h

omit [PtrInv] in
theorem Scope.find_pos {x : Ident} : ∀ {Γ : Scope} {w : Var}, Γ.find x = some w → ∃ k, Γ.pos x = some k
  | [], _, h => by simp [Scope.find] at h
  | v :: Γ, w, h => by
    simp only [Scope.find] at h
    simp only [Scope.pos]
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      split at h
      · rename_i ha; exact ⟨Γ.length, by simp [ha]⟩
      · cases h
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact Scope.find_pos h

omit [PtrInv] in
/-- The entry at the position of a name is the one the name denotes. -/
theorem Scope.pos_entry {x : Ident} : ∀ {Γ : Scope} {k : Nat} {w : Var}, Γ.pos x = some k → Γ.find x = some w →
    Γ.reverse[k]? = some w
  | [], _, _, h, _ => by simp [Scope.pos] at h
  | v :: Γ, k, w, h, hf => by
    simp only [Scope.pos] at h
    simp only [Scope.find] at hf
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte] at hf
      split at h
      · rename_i ha
        simp only [ha, ↓reduceIte] at hf
        cases h; cases hf
        rw [List.reverse_cons, List.getElem?_append_right (by simp)]
        simp
      · cases h
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hf
      have hlt := Scope.pos_lt h
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hlt)]
      exact Scope.pos_entry h hf

omit [PtrInv] in
/-- The entry at a position of a scope with other facts of the pointer `p`. -/
theorem Scope.setMv_at (p : Ident) (g : List Fact → List Fact) : ∀ {Γ : Scope} {j : Nat} {w : Var},
    (Γ.setMv p g).reverse[j]? = some w → ∃ v, Γ.reverse[j]? = some v ∧
      (w = v ∨ Γ.pos p = some j ∧ w = v.fact g)
  | [], j, w, h => by simp [Scope.setMv] at h
  | v :: Γ, j, w, h => by
    have key : ∀ (u : Var) (Δ : Scope), Δ.length = Γ.length → (u :: Δ).reverse[j]? = some w →
        (j < Γ.length ∧ Δ.reverse[j]? = some w) ∨ (j = Γ.length ∧ w = u) := by
      intro u Δ hl hu
      rw [List.reverse_cons] at hu
      by_cases hj : j < Γ.length
      · rw [List.getElem?_append_left (by simpa [hl] using hj)] at hu
        exact .inl ⟨hj, hu⟩
      · rw [List.getElem?_append_right (by simpa [hl] using hj)] at hu
        simp only [List.length_reverse, hl] at hu
        cases e : j - Γ.length with
        | zero =>
          rw [e] at hu
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          exact .inr ⟨by omega, hu.symm⟩
        | succ k => rw [e] at hu; simp at hu
    have low : j < Γ.length → ∀ {u}, Γ.reverse[j]? = some u → (v :: Γ).reverse[j]? = some u := fun hj u hu => by
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]; exact hu
    have top : j = Γ.length → (v :: Γ).reverse[j]? = some v := fun hj => by
      rw [List.reverse_cons, List.getElem?_append_right (by simp [hj])]; simp [hj]
    simp only [Scope.setMv] at h
    split at h
    · rename_i hv
      split at h
      · rename_i ha
        rcases key _ _ rfl h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
        · exact ⟨w, low hj hu, .inl rfl⟩
        · refine ⟨v, top hj, .inr ⟨?_, rfl⟩⟩
          simp only [Scope.pos, hv, ha, ↓reduceIte, hj]
      · rcases key _ _ rfl h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
        · exact ⟨w, low hj hu, .inl rfl⟩
        · exact ⟨w, top hj, .inl rfl⟩
    · rename_i hv
      rcases key _ _ (Scope.setMv_len p g Γ) h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
      · obtain ⟨u, h1, h2⟩ := Scope.setMv_at p g hu
        refine ⟨u, low hj h1, h2.imp_right fun h2 => ⟨?_, h2.2⟩⟩
        simp only [Scope.pos, hv, Bool.false_eq_true, ↓reduceIte, h2.1]
      · exact ⟨w, top hj, .inl rfl⟩

theorem MvsOK.setMv {m : Mem} {Γ : Scope} {env : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m Γ env)
    (p : Ident) (g : List Fact → List Fact)
    (hg : ∀ j fs U c s qv, Γ.pos p = some j → PtOK ctx.dm ctx.tenv Θ N m env j U c s qv fs →
      (∃ px id, env.reverse[j]? = some px ∧ px.2.prov = .alloc id ∧ HoldsP ctx.dm m id qv) →
      (∃ v q, Γ.reverse[j]? = some v ∧ v.agg = some (.pointer q U) ∧ c = q.const) →
      PtOK ctx.dm ctx.tenv Θ N m env j U c s qv (g fs)) : MvsOK ctx.dm ctx.tenv Θ N m (Γ.setMv p g) env := by
  refine ⟨fun j w x px id hw hp hh => ?_, fun j w hw hm => ?_, ?_⟩
  · obtain ⟨v, h1, rfl | ⟨-, rfl⟩⟩ := Scope.setMv_at p g hw
    · exact h.own j w x px id h1 hp hh
    · exact h.own j v x px id h1 hp (hh.imp (fun e => e) fun e e' => e (by simp [Var.fact, e']))
  · obtain ⟨v, h1, rfl | ⟨-, rfl⟩⟩ := Scope.setMv_at p g hw
    · exact h.ptr j w h1 hm
    · exact h.ptr j v h1 fun e => hm (by simp [Var.fact, e])
  intro j w x px fs hw hp hm hi
  obtain ⟨v, h1, rfl | ⟨h2, rfl⟩⟩ := Scope.setMv_at p g hw
  · exact h.pt j w x px fs h1 hp hm hi
  · cases hv : v.mv with
    | none => simp [Var.fact, hv] at hm
    | some gs =>
      simp only [Var.fact, hv, Option.map_some, Option.some.injEq] at hm
      subst hm
      obtain ⟨q, U, id, qv, s, h3, h4, h5, h6⟩ := h.pt j v x px gs h1 hp hv hi
      exact ⟨q, U, id, qv, s, h3, h4, h5, hg j gs U _ s qv h2 h6 ⟨_, id, hp, h4, h5⟩ ⟨v, q, h1, h3, rfl⟩⟩

theorem MvsOK.mapMv {m : Mem} {Γ : Scope} {env : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m Γ env)
    (g : List Fact → List Fact)
    (hg : ∀ j fs U c s qv, PtOK ctx.dm ctx.tenv Θ N m env j U c s qv fs →
      PtOK ctx.dm ctx.tenv Θ N m env j U c s qv (g fs)) : MvsOK ctx.dm ctx.tenv Θ N m (Γ.mapMv g) env := by
  refine ⟨fun j w x px id hw hp hh => ?_, fun j w hw hm => ?_, ?_⟩
  · rw [Scope.mapMv, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at hw
    obtain ⟨v, h1, rfl⟩ := hw
    exact h.own j v x px id h1 hp (hh.imp (fun e => e) fun e e' => e (by simp [e']))
  · rw [Scope.mapMv, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at hw
    obtain ⟨v, h1, rfl⟩ := hw
    exact h.ptr j v h1 fun e => hm (by simp [e])
  intro j w x px fs hw hp hm hi
  rw [Scope.mapMv, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at hw
  obtain ⟨v, h1, rfl⟩ := hw
  cases hv : v.mv with
  | none => simp [hv] at hm
  | some gs =>
    simp only [hv, Option.map_some, Option.some.injEq] at hm
    subst hm
    obtain ⟨q, U, id, qv, s, h3, h4, h5, h6⟩ := h.pt j v x px gs h1 hp hv hi
    exact ⟨q, U, id, qv, s, h3, h4, h5, hg j gs U _ s qv h6⟩

/-! ### The value of a pointer that moves -/

/-- The object at position `k` of the environment holds pointers to objects that live as
long as it: `q` is null, or points into one that the function did not make, or into one
that the environment has at a lower position. -/
def Valid (ctx : Ctx Stmt) (Θ : Typing) (N : Nat) (m : Mem) (env : Env) (k : Nat) (q : Pointer) : Prop :=
  q = Pointer.null ∨ InObj ctx.dm ctx.tenv Θ N m q ∨ InEnv ctx.dm ctx.tenv Θ env k q

theorem Valid.mono {m : Mem} {env : Env} {k k' : Nat} {q : Pointer} (h : Valid ctx Θ N m env k q)
    (hk : k ≤ k') : Valid ctx Θ N m env k' q :=
  h.imp_right fun h => h.imp_right fun ⟨j, x, id, base, S, A, h1, h2⟩ =>
    ⟨j, x, id, base, S, A, Nat.lt_of_lt_of_le h1 hk, h2⟩

omit [PtrInv] in
theorem Near.ne_null {m : Mem} {q q' : Pointer} (h : Near m q q') : q ≠ Pointer.null := by
  rintro rfl
  obtain ⟨id, a, -, -, -, h, -⟩ := h
  cases h

theorem Valid.room {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {k : Nat}
    {q q' : Pointer} (h : Valid ctx Θ N m env k q) (hr : Near m q q') : Valid ctx Θ N m env k q' := by
  obtain ⟨id, a, ha, hl, hk, hp, hp', h1, h2, h3, h4⟩ := hr
  rcases h with rfl | ⟨idt, base, S, A, hlt, hpr, hS, h5, h6, hh⟩ |
    ⟨j, x, id', base, S, A, hj, he, hpr, hok, hne, hS, h5, h6⟩
  · cases hp
  · rw [hp] at hpr
    cases hpr
    have ⟨a', S', A', ha', ep, _, _, _, _, hS', hsize, _⟩ := hh
    rw [ha] at ha'; cases ha'; cases ep
    rw [hS] at hS'; cases hS'
    exact .inr (.inl ⟨id, a.base, S, A, hlt, hp', hS, h3, by omega, hh⟩)
  · rw [hp] at hpr
    cases hpr
    obtain ⟨b, ro, a', S', A', ha', ep, -, -, -, -, hS', hsize, -⟩ := hv.obj_at he hok hne.1
    rw [ha] at ha'; cases ha'; cases ep
    rw [hS] at hS'; cases hS'
    exact .inr (.inr ⟨j, x, id, a.base, S, A, hj, he, hp', hok, hne, hS, h3, by omega⟩)

theorem Valid.lt {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {k : Nat}
    {q : Pointer} (h : Valid ctx Θ N m env k q) : q.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  rcases h with rfl | ⟨idt, base, S, A, -, -, hS, -, h6, hh⟩ |
    ⟨j, x, id', base, S, A, -, he, -, hok, hne, hS, -, h6⟩
  · exact Nat.two_pow_pos _
  · obtain ⟨a', S', A', -, ep, -, -, -, -, hS', -, -, -, hlim, -⟩ := hh
    cases ep
    rw [hS] at hS'; cases hS'
    omega
  · obtain ⟨b, ro, a', S', A', -, ep, -, -, -, -, hS', -, -, -, hlim, -⟩ := hv.obj_at he hok hne.1
    cases ep
    rw [hS] at hS'; cases hS'
    omega

theorem Valid.live {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {k : Nat}
    {q : Pointer} (h : Valid ctx Θ N m env k q) : LiveP m q := by
  by_cases hn : q = Pointer.null
  · subst hn; exact LiveP.null _
  · exact (valid_room hv h hn).live

/-- As `Valid` where the object may be of any type: a pointer that a function may be given. -/
def Lives (ctx : Ctx Stmt) (Θ : Typing) (N : Nat) (m : Mem) (env : Env) (q : Pointer) : Prop :=
  q = Pointer.null ∨ InObj ctx.dm ctx.tenv Θ N m q ∨ ∃ (k : Nat) (x : Ident) (id : AllocId) (base S A : Nat), env.reverse[k]? = some (x, (⟨.alloc id, base⟩ : Pointer)) ∧
    q.prov = .alloc id ∧ okType ctx.dm ctx.tenv depth (Θ id) = true ∧ Θ id ≠ adrTy ctx.dm ∧
    sizeAlign ctx.dm ctx.tenv (Θ id) = some (S, A) ∧ base ≤ q.addr ∧ q.addr ≤ base + S

theorem Valid.lives {m : Mem} {env : Env} {k : Nat} {q : Pointer} (h : Valid ctx Θ N m env k q) : Lives ctx Θ N m env q :=
  by
    rcases h with h | h | ⟨k, x, id, base, S, A, -, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨k, x, id, base, S, A, h2, h3, h4, h5.1, h6⟩)

/-- A pointer moved on within its object, with the facts that then hold. -/
theorem PtOK.shift {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {j : Nat}
    {U : CType} {c : Bool} {s : Nat} {q : Pointer} {fs gs : List Fact}
    (h : PtOK ctx.dm ctx.tenv Θ N m env j U c s q fs) {d : Int}
    (hr : Near m q (Pointer.shift q d s)) (ha : ((Pointer.shift q d s).addr : Int) = q.addr + d * s)
    (hf : ∀ f ∈ gs, FactOK ctx.dm ctx.tenv Θ N m env j U c s (Pointer.shift q d s) f) :
    PtOK ctx.dm ctx.tenv Θ N m env j U c s (Pointer.shift q d s) gs := by
  have hvd : Valid ctx Θ N m env j (Pointer.shift q d s) := Valid.room hv h.valid hr
  refine ⟨?_, Valid.lt hv hvd, hvd, hf⟩
  obtain ⟨al, h1, h2, h3, h4⟩ := h.size
  refine ⟨al, h1, h2, h3, ?_⟩
  have h5 : (al : Int) ∣ (Pointer.shift q d s).addr := by
    rw [ha]
    refine Int.dvd_add ?_ (Int.dvd_mul_of_dvd_right ?_)
    · exact_mod_cast Nat.dvd_of_mod_eq_zero h4
    · exact_mod_cast Nat.dvd_of_mod_eq_zero h3
  exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h5)

theorem FactOK.mono_j {m : Mem} {env : Env} {j j' : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer}
    {f : Fact} (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) (hj : j ≤ j') :
    FactOK ctx.dm ctx.tenv Θ N m env j' U c s q f := by
  cases f with
  | arr r k b e =>
    obtain ⟨id, base, o, n, i, h1, h⟩ := h
    exact ⟨id, base, o, n, i, Nat.lt_of_lt_of_le h1 hj, h⟩
  | _ => exact h

theorem PtOK.mono_j {m : Mem} {env : Env} {j j' : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer}
    {fs : List Fact} (h : PtOK ctx.dm ctx.tenv Θ N m env j U c s q fs) (hj : j ≤ j') :
    PtOK ctx.dm ctx.tenv Θ N m env j' U c s q fs :=
  ⟨h.size, h.lt, Valid.mono (ctx := ctx) h.valid hj, fun f hf => (h.facts f hf).mono_j hj⟩

/-- What holds of the value `q` of an expression that the check knows as `V`. -/
structure MVOK (ctx : Ctx Stmt) (Θ : Typing) (N : Nat) (m : Mem) (Γ : Scope) (env : Env) (V : MV) (q : Pointer) :
    Prop where
  pt : ∃ s, PtOK ctx.dm ctx.tenv Θ N m env env.length V.U V.q.const s q V.facts
  nn : V.nn = true → q ≠ Pointer.null
  src : ∀ p, V.src = some p → ∃ k w px id q0 qx, Γ.pos p = some k ∧ Γ.find p = some w ∧
    env.reverse[k]? = some (p, px) ∧ px.prov = .alloc id ∧ HoldsP ctx.dm m id q0 ∧ Θ id = w.gty ∧
    w.agg = some (.pointer qx V.U) ∧ (V.q.const = false → qx.const = false) ∧ q.prov = q0.prov ∧
    Valid ctx Θ N m env k q ∧ (V.ex = true → q = q0)

/-- The object an lvalue designates that the check can name again (`fixLv`). -/
theorem fixLv_ok {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) :
    ∀ (lv : Expr) {r : Place}, fixLv ctx.dm ctx.tenv Γ lv = some r →
      ∃ id base o w, (env ++ ctx.globals).lookup r.root = some ⟨.alloc id, base⟩ ∧ Γ.find r.root = some w ∧
        w.agg = some r.ty ∧ isPtr r.ty = false ∧
        Θ id = r.ty ∧ (∃ b, HoldsG ctx.dm ctx.tenv m r.ty b w.ro id ⟨.alloc id, base⟩) ∧ r.off = some o ∧
        Sub ctx.dm ctx.tenv r.ty o r.sub ∧
        ∀ fuel, OkM (evalLv ctx env fuel lv m) (fun q m' => q = ⟨.alloc id, base + o⟩ ∧ m' = m) := by
  intro lv
  fun_induction fixLv ctx.dm ctx.tenv Γ lv with
  | case1 x v hf T hT hnp =>
    intro r h
    cases h
    have hty : v.ty = T := by simp [Var.ty, hT]
    obtain ⟨id, base, h1, h2, h3⟩ := hv.find_root hf (by rw [hty]; exact hnp) (Var.not_hidden_agg hT)
    rw [hty] at h2 h3
    exact ⟨id, base, 0, v, h1, hf, hT, hnp, h2, ⟨_, h3⟩, rfl, .root, fun fuel => evalLv_var h1 fuel m⟩
  | case5 lv ck tag f r0 mo tm hm hr hs ih =>
    intro r h
    cases h
    obtain ⟨id, base, o, w, h1, h2, h3, h4, h5, ⟨b, h6⟩, h7, h8, h9⟩ := ih hr
    rw [hs] at h8
    refine ⟨id, base, o + mo, w, h1, h2, h3, h4, h5, ⟨b, h6⟩, by simp [h7], Sub.mem h8 hm, fun fuel => ?_⟩
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalLv ctx env F lv >>= fun p => act (memberPtr ctx p ck tag f)) m) _
      refine OkM.bind (h9 F) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact OkM.act (OkA.of_eq (memberPtr_sub h6 h8 hm) ⟨rfl, rfl⟩)
  | case8 te lv k c r0 s al hs hr U n hsub hcd ih =>
    intro r h
    cases h
    obtain ⟨rfl, h0, hcn, hk⟩ := hcd
    obtain ⟨id, base, o, w, h1, h2, h3, h4, h5, ⟨b, h6⟩, h7, h8, h9⟩ := ih hr
    rw [hsub] at h8
    refine ⟨id, base, o + c.toNat * s, w, h1, h2, h3, h4, h5, ⟨b, h6⟩, by simp [h7],
      Sub.elem h8 hs (by omega), fun fuel => ?_⟩
    have hadd := ptrAddVal_sub h6 h8 hs (i := c.toNat) (by omega) k
    rw [Int.toNat_of_nonneg h0] at hadd
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
    show OkM ((evalRv ctx env F (.ptrAdd U (.decay lv) (.intConst k c)) >>= fun v => act (asPtr v)) m) _
    refine OkM.bind (P := fun v m' => v = .ptr ⟨.alloc id, base + (o + c.toNat * s)⟩ ∧ m' = m) ?_ ?_
    · cases F with
      | zero => exact OkM.fuel
      | succ F =>
      show OkM ((evalRv ctx env F (.decay lv) >>= fun v1 => act (asPtr v1) >>= fun p =>
        evalRv ctx env F (.intConst k c) >>= fun v2 => act (ptrAddVal ctx U p v2)) m) _
      cases F with
      | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
      | succ F =>
      refine OkM.bind (P := fun v m' => v = .ptr ⟨.alloc id, base + o⟩ ∧ m' = m) ?_ ?_
      · show OkM ((evalLv ctx env F lv >>= fun q => pure (Value.ptr q)) m) _
        refine OkM.bind (h9 F) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact OkM.pure ⟨rfl, rfl⟩
      · rintro _ m1 ⟨rfl, rfl⟩
        refine OkM.eq_abind (a := ⟨.alloc id, base + o⟩) rfl ?_
        refine OkM.bind (P := fun v m2 => v = .int k c ∧ m2 = m1) ?_ ?_
        · exact OkM.act (OkA.of_eq (constVal_ok hk m1) ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          exact OkM.act (OkA.of_eq hadd ⟨rfl, rfl⟩)
    · rintro _ _ ⟨rfl, rfl⟩
      exact OkM.act (OkA.of_eq (a := ⟨.alloc id, base + (o + c.toNat * s)⟩) rfl ⟨rfl, rfl⟩)
  | _ => intro r h; cases h

theorem Fwd.room_to {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {k : Nat}
    {U : CType} {c : Bool} {s al : Nat} {q : Pointer} {K : Int}
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) (h : Fwd ctx.dm ctx.tenv Θ N m U c s q K)
    (hvd : Valid ctx Θ N m env k q) (hn : q ≠ Pointer.null) {x : Nat} (hx : (x : Int) ≤ K) :
    Near m q (Pointer.shift q (x : Int) s) ∧
      ((Pointer.shift q (x : Int) s).addr : Int) = q.addr + (x : Int) * s := by
  cases x with
  | zero =>
    rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero]
    exact ⟨valid_room hv hvd hn, by simp⟩
  | succ x =>
    exact FactOK.room (f := .own (x + 1)) (j := 0) hv hU (show Fwd _ _ _ _ _ _ _ _ _ _ from h.mono hx)
      (by omega) (fun _ => by simp [Fact.ahead]) (fun h => by omega)

/-- The object of the entry a name denotes. -/
theorem Vars.at_name {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env)
    {x : Ident} {w : Var} {k : Nat} (hf : Γ.find x = some w) (hk : Γ.pos x = some k) :
    ∃ id p, env.lookup x = some p ∧ env.reverse[k]? = some (x, p) ∧ Γ.reverse[k]? = some w ∧
      Slot ctx.dm ctx.tenv Θ N m w id p := by
  obtain ⟨p, h1, h2⟩ := hv.pos_lookup hk
  obtain ⟨id, p', h3, h4, -⟩ := hv.find hf
  rw [h1] at h3
  cases h3
  exact ⟨id, p, h1, h2, Scope.pos_entry hk hf, h4⟩

/-- What the object of a name that `varOff` finds in an expression holds, and that the
value of the expression is `c` elements on. -/
def OffOK (ctx : Ctx Stmt) (m : Mem) (Γ : Scope) (env : Env) (e : Expr) (V : MV)
    (q : Pointer) : Prop :=
  ∀ p c, varOff e = some (p, c) → ∃ k w px id q0 s al qx, Γ.pos p = some k ∧ Γ.find p = some w ∧
    env.reverse[k]? = some (p, px) ∧ px.prov = .alloc id ∧ HoldsP ctx.dm m id q0 ∧
    w.agg = some (.pointer qx V.U) ∧ sizeAlign ctx.dm ctx.tenv V.U = some (s, al) ∧
    q = Pointer.shift q0 (c : Int) s

/-- What the check knows of an expression without side effects holds of its value, and the
memory is as it was. -/
def StillOK (ctx : Ctx Stmt) (Θ : Typing) (N : Nat) (m : Mem) (Γ : Scope) (env : Env) (e : Expr) (V : MV) :
    Prop :=
  ∀ fuel, OkM (evalRv ctx env fuel e m) (fun v m' => m' = m ∧ ∃ qv, v = .ptr qv ∧
    MVOK ctx Θ N m Γ (env ++ ctx.globals) V qv ∧ OffOK ctx m Γ (env ++ ctx.globals) e V qv)

/-- Two pointers that are elements of one parameter declared with `__counted_by`, or one
past the last. -/
theorem Fwd.room_two {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {k : Nat}
    {U : CType} {c : Bool} {s al : Nat} {q0 : Pointer} {K : Int}
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) (h : Fwd ctx.dm ctx.tenv Θ N m U c s q0 K)
    {i i' : Nat} (hi : i = 0 ∨ (i : Int) ≤ K) (hi' : i' = 0 ∨ (i' : Int) ≤ K)
    (hn : (Valid ctx Θ N m env k ⟨q0.prov, q0.addr + i * s⟩ ∧ (⟨q0.prov, q0.addr + i * s⟩ : Pointer) ≠ Pointer.null) ∨
      (Valid ctx Θ N m env k ⟨q0.prov, q0.addr + i' * s⟩ ∧ (⟨q0.prov, q0.addr + i' * s⟩ : Pointer) ≠ Pointer.null)) :
    Near m ⟨q0.prov, q0.addr + i * s⟩ ⟨q0.prov, q0.addr + i' * s⟩ := by
  by_cases hK : 0 < K
  · have el : ∀ i : Nat, (i = 0 ∨ (i : Int) ≤ K) → ∃ j d : Nat, (j : Int) < K ∧ d ≤ s ∧ q0.addr + i * s = q0.addr + j * s + d := by
      intro i hi
      cases i with
      | zero => exact ⟨0, 0, hK, Nat.zero_le _, by simp⟩
      | succ i => exact ⟨i, s, by omega, Nat.le_refl _, by rw [Nat.succ_mul, Nat.add_assoc]⟩
    obtain ⟨j, d, h1, h2, h3⟩ := el i hi
    obtain ⟨j', d', h1', h2', h3'⟩ := el i' hi'
    rw [h3, h3']
    exact (h j h1).room (h j' h1') hU h2 h2'
  · have e1 : i = 0 := by omega
    have e2 : i' = 0 := by omega
    subst e1; subst e2
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact valid_room hv h1 h2

omit [PtrInv] in
theorem same_ptr (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {env : Env} {k : Nat} {x : Ident} {p p' : Pointer} {id id' : AllocId}
    {q q' : Pointer} (h1 : env.reverse[k]? = some (x, p)) (h2 : env.reverse[k]? = some (x, p'))
    (h3 : p.prov = .alloc id) (h4 : p'.prov = .alloc id') (h5 : HoldsP ctx.dm m id q)
    (h6 : HoldsP ctx.dm m id' q') : id = id' ∧ q = q' := by
  rw [h1] at h2
  cases h2
  rw [h3] at h4
  cases h4
  exact ⟨rfl, HoldsP.unique hptr h5 h6⟩

/-- A pointer to an element is not null (§6.3.2.3p3). -/
theorem Fwd.not_null {m : Mem} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {K : Int}
    (h : Fwd ctx.dm ctx.tenv Θ N m U c s q K) (h0 : 0 < K) : q ≠ Pointer.null := by
  obtain ⟨idt, base, o, -, e, -⟩ := h 0 (by simpa using h0)
  rintro rfl
  cases e

/-- Two pointers that move that the check knows to point into one array (`sameArr`)
do so. -/
theorem sameArr_room (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {eb : Expr} {A B : MV} {qa qb : Pointer}
    (hA : MVOK ctx Θ N m Γ env A qa) (hB : MVOK ctx Θ N m Γ env B qb)
    (hoB : OffOK ctx m Γ env eb B qb) (h : sameArr Γ eb A B = true) : Near m qa qb := by
  obtain ⟨s, hs⟩ := hA.pt
  obtain ⟨s', hs'⟩ := hB.pt
  obtain ⟨al, hU, h0, -, -⟩ := hs.size
  obtain ⟨al', hU', -, -, -⟩ := hs'.size
  unfold sameArr at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨f, hf, g, hg, hfg, hnn⟩ := h
    have h1 := hs.facts f hf
    have h2 := hs'.facts g hg
    unfold Fact.sameArray at hfg
    split at hfg
    · rename_i r k b e r' k' b' e'
      simp only [decide_eq_true_eq] at hfg
      obtain ⟨rfl, rfl⟩ := hfg
      obtain ⟨id, base, o, n, i, -, he, hty, hok, hne, ho, hsub, hS, rfl, hb, hn⟩ := h1
      obtain ⟨id', base', o', n', i', -, he', -, -, -, ho', hsub', -, rfl, hb', hn'⟩ := h2
      rw [he] at he'; cases he'
      rw [ho] at ho'; cases ho'
      rw [hsub] at hsub'
      simp only [CType.array.injEq] at hsub'
      obtain ⟨hUU, rfl⟩ := hsub'
      rw [← hUU, hU] at hU'
      cases hU'
      obtain ⟨b0, ro, hh⟩ := hv.obj_at he (by rw [hty]; exact hok) (by rw [hty]; exact hne)
      rw [hty] at hh
      have hw := hh.wf
      obtain ⟨a, S, A', ha, ep, hl, hk, -, -, hS', hsize, -⟩ := hh
      cases ep
      obtain ⟨hwa, s0, a0, hU0, hle0, -, -⟩ := hS.bounds hw hS'
      have hn0 : 0 < n := by cases hwa with | arr _ _ h _ => exact h
      rw [sizeAlign_array hU hn0] at hU0
      cases hU0
      have h3 : i * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
      have h4 : i' * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
      refine ⟨id, a, ha, hl, hk, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · rename_i x k c b e x' k' c' b' e'
      simp only [decide_eq_true_eq] at hfg
      obtain ⟨rfl, rfl, rfl⟩ := hfg
      obtain ⟨p, id, q0, i, h3, h4, ⟨qx, h5⟩, h6, rfl, hb, hn, hF, -⟩ := h1
      obtain ⟨p', id', q0', i', h3', h4', ⟨qx', h5'⟩, h6', rfl, hb', hn', -, -⟩ := h2
      obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h3' h4 h4' h6 h6'
      rw [h5] at h5'
      simp only [CType.pointer.injEq] at h5'
      rw [← h5'.2, hU] at hU'
      cases hU'
      refine Fwd.room_two (k := env.length) hv hU hF (by omega) (by omega) ?_
      simp only [Bool.or_eq_true] at hnn
      exact hnn.imp (fun e => ⟨hs.valid, hA.nn e⟩) fun e => ⟨hs'.valid, hB.nn e⟩
    · cases hfg
  · split at h
    · rename_i y hoff
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hnn, f, hf, h⟩ := h
      split at h
      · rename_i x k e
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, hk⟩ := h
        obtain ⟨p, id, qx, i, h3, h4, -, h6, hqx, he, hF, -⟩ := hs.facts _ hf
        obtain ⟨k', w, px, id', q0, s0, al0, qy, h7, -, h8, h9, h10, -, -, rfl⟩ := hoB _ _ hoff
        rw [hk] at h7
        cases h7
        obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h8 h4 h9 h6 h10
        rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero] at hB hs' ⊢
        -- if the pointer is null, so is the other one
        have hin : qa ≠ Pointer.null := by
          rintro rfl
          have hi0 : i = 0 := Nat.eq_zero_of_not_pos fun h0 => hF.not_null (by omega) rfl
          subst hi0
          simp only [Nat.zero_mul, Nat.add_zero] at hqx
          subst hqx
          simp only [Bool.or_eq_true] at hnn
          exact hnn.elim (fun e => hA.nn e rfl) fun e => hB.nn e rfl
        rw [hqx, ← Pointer.shift_nat]
        exact (Fwd.room_to hv hU hF hs.valid hin (Int.le_refl _)).1
      · cases h
    · cases h

/-- What is known of a pointer that was found to lie before another one
(`Fact.below`). -/
theorem below_ok (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env} {eb : Expr} {B : MV}
    {qb q0 : Pointer} {U : CType} {c0 : Bool} {s al c j : Nat}
    (hB : MVOK ctx Θ N m Γ env B qb) (hoB : OffOK ctx m Γ env eb B qb)
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al))
    (hlt : (q0.addr : Int) + (c : Int) * s < qb.addr) {f : Fact}
    (hf : FactOK ctx.dm ctx.tenv Θ N m env j U c0 s q0 f) :
    FactOK ctx.dm ctx.tenv Θ N m env j U c0 s q0
      (Fact.below Γ c ((varOff eb).bind fun r => if r.2 = 0 then some r.1 else none) B.facts f) := by
  have cancel : ∀ {a b i i' : Nat}, a + i * s = b → (b : Int) + (c : Int) * s < (a + i' * s : Nat) → i + c < i' := by
    intro a b i i' e h
    subst e
    have h' : (i + c) * s < i' * s := by
      rw [Nat.add_mul]
      have e1 : ((c * s : Nat) : Int) = (c : Int) * s := Int.natCast_mul _ _
      omega
    exact Nat.lt_of_mul_lt_mul_right h'
  obtain ⟨s', hs'⟩ := hB.pt
  obtain ⟨al', hU', -, -, -⟩ := hs'.size
  unfold Fact.below
  split
  · rename_i y k e z
    split
    · rename_i h
      obtain ⟨h1, hk⟩ := h
      obtain ⟨⟨p, c'⟩, hoff, h1⟩ := Option.bind_eq_some_iff.1 h1
      split at h1 <;> cases h1
      rename_i hc'
      simp only at hc'
      subst hc'
      obtain ⟨px, id, qx, i, h3, h4, h5, h6, rfl, he, hF, hnn⟩ := hf
      obtain ⟨k', w, px', id', q1, s0, al0, qy, h7, -, h8, h9, h10, -, -, rfl⟩ := hoB _ _ hoff
      rw [hk] at h7
      cases h7
      obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h8 h4 h9 h6 h10
      rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero] at hlt
      have := cancel (a := q0.addr) (i := 0) (i' := i) (by simp) hlt
      exact ⟨px, id, _, i, h3, h4, h5, h6, rfl, by omega, hF, hnn⟩
    · exact hf
  · rename_i r k b e
    split
    · rename_i g hg
      have hm := List.mem_of_find?_eq_some hg
      have hsa := List.find?_some hg
      cases g with
      | arr r' k' b' e' =>
        simp only [Fact.sameArray, decide_eq_true_eq] at hsa
        obtain ⟨rfl, rfl⟩ := hsa
        obtain ⟨id, base, o, n, i, hkj, he, hty, hok, hne, ho, hsub, hS, rfl, hb, hn⟩ := hf
        obtain ⟨id', base', o', n', i', -, he', -, -, -, ho', hsub', -, rfl, hb', hn'⟩ := hs'.facts _ hm
        rw [he] at he'; cases he'
        rw [ho] at ho'; cases ho'
        rw [hsub] at hsub'
        simp only [CType.array.injEq] at hsub'
        obtain ⟨hUU, rfl⟩ := hsub'
        rw [← hUU, hU] at hU'
        cases hU'
        have := cancel rfl hlt
        simp only [Fact.ahead]
        exact ⟨id, base, o, n, i, hkj, he, hty, hok, hne, ho, hsub, hS, rfl, hb, by omega⟩
      | _ => simp [Fact.sameArray] at hsa
    · exact hf
  · rename_i x k n b e
    split
    · rename_i g hg
      have hm := List.mem_of_find?_eq_some hg
      have hsa := List.find?_some hg
      cases g with
      | base x' k' n' b' e' =>
        simp only [Fact.sameArray, decide_eq_true_eq] at hsa
        obtain ⟨rfl, rfl, rfl⟩ := hsa
        obtain ⟨p, id, q1, i, h3, h4, ⟨qx, h5⟩, h6, rfl, hb, hn, hF, hop⟩ := hf
        obtain ⟨p', id', q1', i', h3', h4', ⟨qx', h5'⟩, h6', rfl, hb', hn', -, -⟩ := hs'.facts _ hm
        obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h3' h4 h4' h6 h6'
        rw [h5] at h5'
        simp only [CType.pointer.injEq] at h5'
        rw [← h5'.2, hU] at hU'
        cases hU'
        have := cancel rfl hlt
        simp only [Fact.ahead]
        exact ⟨p, id, q1, i, h3, h4, ⟨qx, h5⟩, h6, rfl, hb, by omega, hF, hop⟩
      | _ => simp [Fact.sameArray] at hsa
    · exact hf
  · exact hf

/-- What is known of a pointer that was found to lie after another one
(`Fact.above`). -/
theorem above_ok (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env} {A : MV}
    {qa q0 : Pointer} {U : CType} {c0 : Bool} {s al j : Nat}
    (hA : MVOK ctx Θ N m Γ env A qa)
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al))
    (hlt : (qa.addr : Int) < q0.addr) {f : Fact}
    (hf : FactOK ctx.dm ctx.tenv Θ N m env j U c0 s q0 f) :
    FactOK ctx.dm ctx.tenv Θ N m env j U c0 s q0 (Fact.above A.facts f) := by
  have cancel : ∀ {a i i' : Nat}, ((a + i' * s : Nat) : Int) < (a + i * s : Nat) → i' < i := by
    intro a i i' h
    exact Nat.lt_of_mul_lt_mul_right (a := s) (by omega)
  obtain ⟨s', hs'⟩ := hA.pt
  obtain ⟨al', hU', -, -, -⟩ := hs'.size
  unfold Fact.above
  split
  · rename_i r k b e
    split
    · rename_i g hg
      have hm := List.mem_of_find?_eq_some hg
      have hsa := List.find?_some hg
      cases g with
      | arr r' k' b' e' =>
        simp only [Fact.sameArray, decide_eq_true_eq] at hsa
        obtain ⟨rfl, rfl⟩ := hsa
        obtain ⟨id, base, o, n, i, hkj, he, hty, hok, hne, ho, hsub, hS, rfl, hb, hn⟩ := hf
        obtain ⟨id', base', o', n', i', -, he', -, -, -, ho', hsub', -, rfl, hb', hn'⟩ := hs'.facts _ hm
        rw [he] at he'; cases he'
        rw [ho] at ho'; cases ho'
        rw [hsub] at hsub'
        simp only [CType.array.injEq] at hsub'
        obtain ⟨hUU, rfl⟩ := hsub'
        rw [← hUU, hU] at hU'
        cases hU'
        have := cancel hlt
        simp only [Fact.behind]
        exact ⟨id, base, o, n, i, hkj, he, hty, hok, hne, ho, hsub, hS, rfl, by omega, hn⟩
      | _ => simp [Fact.sameArray] at hsa
    · exact hf
  · rename_i x k n b e
    split
    · rename_i g hg
      have hm := List.mem_of_find?_eq_some hg
      have hsa := List.find?_some hg
      cases g with
      | base x' k' n' b' e' =>
        simp only [Fact.sameArray, decide_eq_true_eq] at hsa
        obtain ⟨rfl, rfl, rfl⟩ := hsa
        obtain ⟨p, id, q1, i, h3, h4, ⟨qx, h5⟩, h6, rfl, hb, hn, hF, hop⟩ := hf
        obtain ⟨p', id', q1', i', h3', h4', ⟨qx', h5'⟩, h6', rfl, hb', hn', -, -⟩ := hs'.facts _ hm
        obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h3' h4 h4' h6 h6'
        rw [h5] at h5'
        simp only [CType.pointer.injEq] at h5'
        rw [← h5'.2, hU] at hU'
        cases hU'
        have := cancel hlt
        simp only [Fact.behind]
        exact ⟨p, id, q1, i, h3, h4, ⟨qx, h5⟩, h6, rfl, by omega, hn, hF, hop⟩
      | _ => simp [Fact.sameArray] at hsa
    · exact hf
  · exact hf

/-- After a check that found one pointer to lie before another, the pointers point where
the facts that it adds say (`Scope.less`). -/
theorem less_ok (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    (hm : MvsOK ctx.dm ctx.tenv Θ N m Γ env) {ea eb : Expr} {A B : MV} {qa qb : Pointer}
    (hA : MVOK ctx Θ N m Γ env A qa) (hB : MVOK ctx Θ N m Γ env B qb)
    (hoA : OffOK ctx m Γ env ea A qa) (hoB : OffOK ctx m Γ env eb B qb)
    (hlt : qa.addr < qb.addr) : MvsOK ctx.dm ctx.tenv Θ N m (Γ.less ea eb A B) env := by
  have key : ∀ {e : Expr} {V : MV} {q : Pointer} {p : Ident} {c j : Nat} {U : CType} {s al : Nat}
      {qv : Pointer}, OffOK ctx m Γ env e V q → varOff e = some (p, c) → Γ.pos p = some j →
      sizeAlign ctx.dm ctx.tenv U = some (s, al) →
      (∃ px id, env.reverse[j]? = some px ∧ px.2.prov = .alloc id ∧ HoldsP ctx.dm m id qv) →
      (∃ v q, Γ.reverse[j]? = some v ∧ v.agg = some (.pointer q U)) → q = Pointer.shift qv (c : Int) s := by
    intro e V q p c j U s al qv ho hoff hj hU ⟨⟨x, px⟩, id, h2, h3, h4⟩ ⟨v, qt, h5, h6⟩
    obtain ⟨k, w, px', id', q0, s', al', qx, h7, h8, h9, h10, h11, h12, h13, rfl⟩ := ho _ _ hoff
    rw [hj] at h7
    cases h7
    have hx : x = p := by rw [h2] at h9; cases h9; rfl
    subst hx
    obtain ⟨rfl, rfl⟩ := same_ptr hptr h2 h9 h3 h10 h4 h11
    rw [Scope.pos_entry hj h8] at h5
    cases h5
    rw [h12] at h6
    simp only [Option.some.injEq, CType.pointer.injEq] at h6
    rw [h6.2, hU] at h13
    cases h13
    rfl
  have h1 : MvsOK ctx.dm ctx.tenv Θ N m (match varOff ea with
      | some (p, c) => Γ.setMv p fun fs => fs.map
          (Fact.below Γ c ((varOff eb).bind fun r => if r.2 = 0 then some r.1 else none) B.facts)
      | none => Γ) env := by
    split
    · rename_i p c hoff
      refine hm.setMv p _ fun j fs U c0 s qv hj hpt hc ⟨v, q, he, hag, _⟩ => ?_
      obtain ⟨al, hU, hs0, h5, h6⟩ := hpt.size
      refine ⟨⟨al, hU, hs0, h5, h6⟩, hpt.lt, hpt.valid, fun f hf => ?_⟩
      obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
      obtain rfl := key hoA hoff hj hU hc ⟨v, q, he, hag⟩
      refine below_ok hptr hB hoB hU ?_ (hpt.facts f0 hf0)
      rw [Pointer.shift_nat] at hlt
      simp only at hlt
      have e1 : ((c * s : Nat) : Int) = (c : Int) * s := Int.natCast_mul _ _
      omega
    · exact hm
  have hpos : ∀ x, (match varOff ea with
      | some (p, c) => Γ.setMv p fun fs => fs.map
          (Fact.below Γ c ((varOff eb).bind fun r => if r.2 = 0 then some r.1 else none) B.facts)
      | none => Γ).pos x = Γ.pos x := fun x => by
    split
    · exact Scope.pos_setMv _ _ _ _
    · rfl
  have hent : ∀ {j : Nat} {v : Var} {q : Quals} {U : CType}, (match varOff ea with
      | some (p, c) => Γ.setMv p fun fs => fs.map
          (Fact.below Γ c ((varOff eb).bind fun r => if r.2 = 0 then some r.1 else none) B.facts)
      | none => Γ).reverse[j]? = some v → v.agg = some (.pointer q U) →
      ∃ v, Γ.reverse[j]? = some v ∧ v.agg = some (.pointer q U) := by
    intro j v q U h h'
    split at h
    · obtain ⟨u, h2, h3⟩ := Scope.setMv_at _ _ h
      exact ⟨u, h2, by rcases h3 with rfl | ⟨-, rfl⟩ <;> exact h'⟩
    · exact ⟨v, h, h'⟩
  unfold Scope.less
  dsimp only
  split
  · rename_i p hoff
    refine h1.setMv p _ fun j fs U c0 s qv hj hpt hc ⟨v, q, he, hag, _⟩ => ?_
    rw [hpos] at hj
    obtain ⟨u, he', hag'⟩ := hent he hag
    obtain ⟨al, hU, hs0, h5, h6⟩ := hpt.size
    refine ⟨⟨al, hU, hs0, h5, h6⟩, hpt.lt, hpt.valid, fun f hf => ?_⟩
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
    obtain rfl := key hoB hoff hj hU hc ⟨u, q, he', hag'⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero] at hlt
    exact above_ok hptr hA hU (by omega) (hpt.facts f0 hf0)
  · exact h1

/-- After a check that found the number of elements left to be at least `c`, the pointers
point where the facts that it adds say (`Fact.atLeast`). -/
theorem atLeast_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m m' : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals))
    (hm : MvsOK ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {a : Expr}
    {r : Ident × Option Ident × IntKind × Int} (hl : linOf a = some r) {fuel : Nat} {k : IntKind} {x : Int}
    (he : evalRv ctx env fuel a m = .ok (.int k x, m')) {c : Nat} (hc : (c : Int) ≤ x) :
    MvsOK ctx.dm ctx.tenv Θ N m (Γ.mapMv fun fs => fs.map (Fact.atLeast Γ r c)) (env ++ ctx.globals) := by
  refine hm.mapMv _ fun j fs U c0 s qv hpt => ⟨hpt.size, hpt.lt, hpt.valid, fun f hf => ?_⟩
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
  have h0 := hpt.facts f0 hf0
  unfold Fact.atLeast
  split
  · rename_i n k0 i t d e
    split
    · rename_i h
      obtain ⟨n', i', t', d'⟩ := r
      obtain ⟨rfl, h2, h3, rfl, rfl⟩ := h
      obtain ⟨hb, vn, vi, h4, h5, h6, h7⟩ := h0
      obtain ⟨-, e1⟩ := linOf_val hpos hv (vi := vi) hb h2 h4 (by cases i <;> exact h5) a hl h3 he
      cases e1
      exact ⟨hb, vn, vi, h4, h5, by omega, h7⟩
    · exact h0
  · exact h0

omit [PtrInv] in
theorem Pointer.shift_shift (q : Pointer) (s : Nat) (c : Nat) (d : Int) (h : d = 0 ∨ 0 ≤ d) :
    Pointer.shift (Pointer.shift q (c : Int) s) d s = Pointer.shift q (c + d) s := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, d = n := ⟨d.toNat, by omega⟩
  rw [← Int.natCast_add, Pointer.shift_nat, Pointer.shift_nat, Pointer.shift_nat, Nat.add_mul, Nat.add_assoc]

omit [PtrInv] in
/-- What the expression that names an object of pointer type has as its value. -/
theorem mvStill_load {dm : DataModel} {tenv : TypeEnv} {Γ : Scope} {t : CType} {p : Ident} {V : MV}
    (h : mvStill dm tenv Γ (.load t (.var p)) = some V) : V.ex = true ∧ V.src = some p := by
  cases t with
  | pointer q U =>
    simp only [mvStill] at h
    repeat' split at h
    all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h
  | _ => simp [mvStill] at h

omit [PtrInv] in
theorem varOff_add {t : CType} {e g : Expr} {p : Ident} {c : Nat} (h : varOff (.ptrAdd t e g) = some (p, c)) :
    ∃ t' k c0, e = .load t' (.var p) ∧ g = .intConst k c0 ∧ 0 ≤ c0 ∧ c = c0.toNat := by
  unfold varOff at h
  split at h
  · rename_i heq; cases heq
  · rename_i heq
    split at h
    · rename_i h0; cases h; cases heq; exact ⟨_, _, _, rfl, rfl, h0, rfl⟩
    · cases h
  · rename_i heq; exact nomatch heq
  · cases h

/-- An integer added to a pointer that the check knows (§6.5.6p8). -/
theorem still_add {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals))
    {e g : Expr} {V : MV} {gs : List Fact} {R : Int → Prop}
    (hV : mvStill ctx.dm ctx.tenv Γ e = some V) (he : StillOK ctx Θ N m Γ env e V)
    (hg : ∀ fuel, OkM (evalRv ctx env fuel g m) (fun v m' => m' = m ∧ ∃ k x, v = .int k x ∧ R x))
    (hs : ∀ qv s al x, MVOK ctx Θ N m Γ (env ++ ctx.globals) V qv → sizeAlign ctx.dm ctx.tenv V.U = some (s, al) →
      PtOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length V.U V.q.const s qv V.facts → R x →
      Near m qv (Pointer.shift qv x s) ∧ ((Pointer.shift qv x s).addr : Int) = qv.addr + x * s ∧
        ∀ f ∈ gs, FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length V.U V.q.const s
          (Pointer.shift qv x s) f)
    (hc : ∀ k c, g = .intConst k c → ∀ x, R x → x = c) (b : Bool) :
    StillOK ctx Θ N m Γ env (.ptrAdd V.U e g) { V with facts := gs, nn := b, ex := false } := by
  intro fuel
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F e >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F g >>= fun v2 => act (ptrAddVal ctx V.U p v2)) m) _
    refine OkM.bind (he F) ?_
    rintro _ _ ⟨rfl, qv, rfl, hq, ho⟩
    refine OkM.eq_abind (asPtr_ptr qv _) ?_
    refine OkM.bind (hg F) ?_
    rintro _ _ ⟨rfl, k, x, rfl, hx⟩
    obtain ⟨s, hpt⟩ := hq.pt
    obtain ⟨al, hU, hs0, -, -⟩ := hpt.size
    obtain ⟨hr, ha, hf⟩ := hs qv s al x hq hU hpt hx
    refine OkM.act (OkA.of_eq (hr.ptrAddVal hU ha k) ⟨rfl, _, rfl, ⟨⟨s, hpt.shift hv hr ha hf⟩, fun _ => hr.symm.ne_null, ?_⟩, ?_⟩)
    · intro p hp
      obtain ⟨k, w, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hq.src p hp
      exact ⟨k, w, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10.room hv hr, nofun⟩
    · intro p c hoff
      obtain ⟨t', k0, c0, rfl, rfl, h0, rfl⟩ := varOff_add hoff
      obtain rfl := hc _ _ rfl x hx
      obtain ⟨hex, hsrc⟩ := mvStill_load hV
      obtain ⟨k, w, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq.src _ hsrc
      obtain rfl := h11 hex
      exact ⟨k, w, px, id, qv, s, al, qx, h1, h2, h3, h4, h5, h7, hU, by rw [Int.toNat_of_nonneg h0]⟩

/-- The value of a pointer that moves (§6.3.2.1p2). -/
theorem still_mover (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals))
    (hm : MvsOK ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {q : Quals} {U : CType} {x : Ident} {w : Var} {k : Nat}
    {fs : List Fact} (hk : Γ.pos x = some k) (hf : Γ.find x = some w) (hl : w.agg = some (.pointer q U))
    (hi : w.init = true) (hfs : w.mv = some fs) :
    StillOK ctx Θ N m Γ env (.load (.pointer q U) (.var x))
      ⟨q, U, fs, fs.any Fact.notNull, some x, true⟩ := by
  obtain ⟨id, p, h1, h2, h3, h4⟩ := hv.at_name hf hk
  obtain ⟨q', U', id', qv, s, h5, h6, h7, h8⟩ := hm.pt k w x p fs h3 h2 hfs hi
  rw [hl] at h5
  cases h5
  rw [h4.prov] at h6
  cases h6
  obtain ⟨⟨h9, h10, -⟩, -⟩ := (Slot.ptr_iffg hl).1 h4
  have hlen : k < (env ++ ctx.globals).length := by
    have := (List.getElem?_eq_some_iff.1 h2).1
    rwa [List.length_reverse] at this
  obtain ⟨al, hU, hs0, hsal, hal⟩ := h8.size
  have hne : fs.any Fact.notNull = true → qv ≠ Pointer.null := by
    intro h
    obtain ⟨f, hfm, h⟩ := List.any_eq_true.1 h
    unfold Fact.notNull at h
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    case inr =>
      split at h
      · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, h8'⟩ := h8.facts _ hfm
        exact h8' h
      · cases h
    by_cases hah : 0 < f.ahead
    · exact ((h8.facts f hfm).room hv hU (d := 1) (by decide) (fun _ => hah) (fun h => by omega)).1.ne_null
    · exact ((h8.facts f hfm).room hv hU (d := -1) (by decide) (fun h => by omega)
        (fun _ => by show 1 ≤ _; omega)).1.ne_null
  intro fuel
  refine (evalRv_ptrVar hptr h1 h10 h7 q U fuel).mono ?_
  rintro v m' ⟨rfl, rfl⟩
  refine ⟨rfl, qv, rfl, ⟨⟨s, h8.mono_j (Nat.le_of_lt hlen)⟩, hne, ?_⟩, ?_⟩
  · intro y hy
    cases hy
    exact ⟨k, w, p, id, qv, q, hk, hf, h2, h4.prov, h7, h9, hl, fun h => h, rfl, h8.valid, fun _ => rfl⟩
  · intro y c hoff
    cases hoff
    exact ⟨k, w, p, id, qv, s, al, q, hk, hf, h2, h4.prov, h7, hl, hU, by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero]⟩

omit [PtrInv] in
/-- The size of an object of the profile, and of the elements of an array of them. -/
theorem okType_size (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {U : CType} (h : Wf ctx.dm ctx.tenv U) :
    ∃ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) ∧ 0 < s ∧ s % al = 0 := by
  obtain ⟨s, al, hU⟩ := h.size
  exact ⟨s, al, hU, (h.pos hpos hU).1, h.size_mod hU⟩

/-- A count of the running function holds the value the call gave it. -/
theorem frozen_intAt {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {c : Ident}
    {wc : Var} {kc : Nat} (hkc : Γ.pos c = some kc) (hfc : Γ.find c = some wc) (hfz : wc.frozen = true)
    (hvn : wc.val = none) : IntAt ctx.dm ctx.tenv Θ m env kc c wc.kind (Θ.cnt c) := by
  obtain ⟨idc, pc, h1', h2', h3', h4'⟩ := hv.at_name hfc hkc
  have hagg := Var.frozen_agg hfz
  have hnp : ∀ q U, wc.agg ≠ some (.pointer q U) := fun q U e => by rw [hagg] at e; cases e
  obtain ⟨⟨h5', -⟩, h6'⟩ := (Slot.obj_iffx hnp).1 h4'
  have hfx := h6'.1 hfz
  rw [hvn, Option.getD_none, Scope.find_name hfc] at hfx
  have hR : HoldsR ctx.dm m wc.kind true idc pc := by
    obtain ⟨a, g1, g2, g3, g4, g5, g6, g7, -⟩ := h4'.toR hagg
    obtain ⟨a', g1', g2'⟩ := hfx
    rw [g1] at g1'
    cases g1'
    exact ⟨a, g1, g2, g3, g4, g5, g6, g7, fun _ => ⟨_, g2'⟩⟩
  exact ⟨pc, idc, h2', h4'.prov, by rw [h5', Var.gty_frozen hfz]; exact ⟨okType_void, by intro e; cases e⟩, hfx, hR⟩

/-- The value of a parameter declared with `__counted_by` (§6.3.2.1p2). -/
theorem still_counted (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem}
    {Γ : Scope} (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {q : Quals} {U : CType} {x c : Ident}
    {w wc : Var} {k kc : Nat} (hk : Γ.pos x = some k) (hf : Γ.find x = some w) (hl : w.agg = some (.pointer q U))
    (hi : w.init = true) (hmv : w.mv = none) (hc : w.cnt = some c) (hkc : Γ.pos c = some kc)
    (hfc : Γ.find c = some wc) (hok : Γ.boundOk (.cnt c wc.kind) = true) (hb : wc.kind ≠ .bool)
    (hU : okType ctx.dm ctx.tenv depth U = true) :
    StillOK ctx Θ N m Γ env (.load (.pointer q U) (.var x))
      ⟨q, U, [.base x k c 0 0, .lin c kc none wc.kind 0 0], false, some x, true⟩ := by
  obtain ⟨id, p, h1, h2, h3, h4⟩ := hv.at_name hf hk
  obtain ⟨⟨h9, h10, -⟩, h11⟩ := (Slot.ptr_iffx hl hmv).1 h4
  obtain ⟨⟨qv, s, al, h7, hsz, hal, hvd, hF⟩, hop⟩ := h11.2.1 c q U hmv hc hl hi
  have hro := h4.ro_ptr hl
  rw [hro] at hF
  have hty : Θ id = .pointer q U := by rw [h9]; simp [Var.ty, hl]
  have hlen : k < (env ++ ctx.globals).length := by
    have := (List.getElem?_eq_some_iff.1 h2).1
    rwa [List.length_reverse] at this
  obtain ⟨s', al', hsz', hs0, hsal⟩ := okType_size hpos (okType_wf _ _ hU)
  rw [hsz] at hsz'
  cases hsz'
  -- the count
  obtain ⟨w', hw', hfz, hvn, -, -⟩ := boundOk_cnt hok
  rw [hfc] at hw'
  cases hw'
  have hint := frozen_intAt hv hkc hfc hfz hvn
  have hvd' : ∀ k, Valid ctx Θ N m (env ++ ctx.globals) k qv := fun k => hvd.imp_right .inl
  have hpt : PtOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length U q.const s qv
      [.base x k c 0 0, .lin c kc none wc.kind 0 0] := by
    refine ⟨⟨al, hsz, hs0, hsal, hal⟩, (hvd' 0).lt hv, hvd' _, fun f hf => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨p, id, qv, 0, h2, h4.prov, ⟨q, hty⟩, h7, by simp, Nat.le_refl _, .inl rfl,
        fun i hi => (hF i hi).mono_ro (fun h => by cases h), hop⟩
    · refine ⟨hb, Θ.cnt c, 0, hint, rfl, .inl rfl, ?_⟩
      rw [Int.sub_zero, Int.add_zero, linVal_in (width_pos (hpos _)) (hint.inRange hpos)]
      exact hF
  intro fuel
  refine (evalRv_ptrVar hptr h1 h10 h7 q U fuel).mono ?_
  rintro v m' ⟨rfl, rfl⟩
  refine ⟨rfl, qv, rfl, ⟨⟨s, hpt⟩, nofun, ?_⟩, ?_⟩
  · intro y hy
    cases hy
    refine ⟨k, w, p, id, qv, q, hk, hf, h2, h4.prov, h7, ?_, hl, fun h => h, rfl, hvd' k, fun _ => rfl⟩
    rw [h9, Var.gty_eq (Var.not_hidden_agg hl) (.inl hmv)]
  · intro y c' hoff
    cases hoff
    exact ⟨k, w, p, id, qv, s, al, q, hk, hf, h2, h4.prov, h7, hl, hsz, by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero]⟩

/-- The value of a parameter with a constant number of elements (`szOf`). -/
theorem still_sized (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem}
    {Γ : Scope} (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {q : Quals} {U : CType} {x c : Ident}
    {w : Var} {k : Nat} (hk : Γ.pos x = some k) (hf : Γ.find x = some w) (hl : w.agg = some (.pointer q U))
    (hi : w.init = true) (hmv : w.mv = none) (hc : w.cnt = some c) {n : Nat} (hz : szOf c = some n)
    (hU : okType ctx.dm ctx.tenv depth U = true) :
    StillOK ctx Θ N m Γ env (.load (.pointer q U) (.var x))
      ⟨q, U, [.base x k c 0 n], decide (0 < n), some x, true⟩ := by
  obtain ⟨id, p, h1, h2, h3, h4⟩ := hv.at_name hf hk
  obtain ⟨⟨h9, h10, -⟩, h11⟩ := (Slot.ptr_iffx hl hmv).1 h4
  obtain ⟨⟨qv, s, al, h7, hsz, hal, hvd, hF⟩, hop⟩ := h11.2.1 c q U hmv hc hl hi
  have hro := h4.ro_ptr hl
  rw [hro] at hF
  have hty : Θ id = .pointer q U := by rw [h9]; simp [Var.ty, hl]
  have hlen : k < (env ++ ctx.globals).length := by
    have := (List.getElem?_eq_some_iff.1 h2).1
    rwa [List.length_reverse] at this
  obtain ⟨s', al', hsz', hs0, hsal⟩ := okType_size hpos (okType_wf _ _ hU)
  rw [hsz] at hsz'
  cases hsz'
  have hcz : Θ.cnt c = n := by unfold Typing.cnt; rw [hz]
  have hvd' : ∀ k, Valid ctx Θ N m (env ++ ctx.globals) k qv := fun k => hvd.imp_right .inl
  have hpt : PtOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length U q.const s qv
      [.base x k c 0 n] := by
    refine ⟨⟨al, hsz, hs0, hsal, hal⟩, (hvd' 0).lt hv, hvd' _, fun f hf => ?_⟩
    cases List.mem_singleton.1 hf
    exact ⟨p, id, qv, 0, h2, h4.prov, ⟨q, hty⟩, h7, by simp, Nat.le_refl _, .inr (by rw [hcz]; omega),
      fun i hi => (hF i hi).mono_ro (fun h => by cases h), hop⟩
  have hnn : decide (0 < n) = true → qv ≠ Pointer.null := fun h =>
    Fwd.not_null hF (by rw [hcz]; simpa using h)
  intro fuel
  refine (evalRv_ptrVar hptr h1 h10 h7 q U fuel).mono ?_
  rintro v m' ⟨rfl, rfl⟩
  refine ⟨rfl, qv, rfl, ⟨⟨s, hpt⟩, hnn, ?_⟩, ?_⟩
  · intro y hy
    cases hy
    refine ⟨k, w, p, id, qv, q, hk, hf, h2, h4.prov, h7, ?_, hl, fun h => h, rfl, hvd' k, fun _ => rfl⟩
    rw [h9, Var.gty_eq (Var.not_hidden_agg hl) (.inl hmv)]
  · intro y c' hoff
    cases hoff
    exact ⟨k, w, p, id, qv, s, al, q, hk, hf, h2, h4.prov, h7, hl, hsz, by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero]⟩

/-- An array converted to a pointer to its first element (§6.3.2.1p3). -/
theorem still_decay (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem}
    {Γ : Scope} (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {lv : Expr} {r : Place} {U : CType}
    {n k : Nat} {w : Var} (hr : fixLv ctx.dm ctx.tenv Γ lv = some r) (hk : Γ.pos r.root = some k)
    (hf : Γ.find r.root = some w) (hsub : r.sub = .array U n) :
    StillOK ctx Θ N m Γ env (.decay lv) ⟨{ const := w.ro }, U, [.arr r k 0 n], true, none, false⟩ := by
  obtain ⟨id, base, o, w', h1, h2, h3, h4, h5, ⟨b, h6⟩, h7, h8, h9⟩ := fixLv_ok hv lv hr
  rw [hf] at h2
  cases h2
  obtain ⟨idx, p, g1, g2, -, -⟩ := hv.at_name hf hk
  rw [h1] at g1
  cases g1
  have hlen : k < (env ++ ctx.globals).length := by
    have := (List.getElem?_eq_some_iff.1 g2).1
    rwa [List.length_reverse] at this
  rw [hsub] at h8
  have hw := h6.wf
  have hok := h6.ok
  have hne : r.ty ≠ adrTy ctx.dm := h6.ne_adr (hpos _)
  have ⟨a, S, A, ha, ep, hl, hka, _, _, hS, hsize, _⟩ := h6
  cases ep
  obtain ⟨hwa, s0, a0, hU0, hle0, -, -⟩ := h8.bounds hw hS
  have hn0 : 0 < n ∧ Wf ctx.dm ctx.tenv U := by cases hwa with | arr h _ h' _ => exact ⟨h', h⟩
  obtain ⟨s, al, hU, hs0, hsal⟩ := okType_size hpos hn0.2
  have hvd : Valid ctx Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length ⟨.alloc id, a.base + o⟩ :=
    .inr (.inr ⟨k, r.root, id, a.base, S, A, hlen, g2, rfl, by rw [h5]; exact hok, by rw [h5]; exact ⟨hne, h8.arr_ne_int⟩,
      by rw [h5]; exact hS, by simp only; omega, by simp only; omega⟩)
  have h10 : Sub ctx.dm ctx.tenv r.ty o U := by simpa using Sub.elem h8 hU hn0.1
  intro fuel
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalLv ctx env F lv >>= fun p => pure (Value.ptr p)) m) _
    refine OkM.bind (h9 F) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine OkM.pure ⟨rfl, _, rfl, ⟨⟨s, ⟨al, hU, hs0, hsal, holdsG_sub_aligned h6 h10 hU⟩, hvd.lt hv, hvd, ?_⟩,
      fun _ => by simp [Pointer.null], nofun⟩, nofun⟩
    intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨id, a.base, o, n, 0, hlen, g2, h5, hok, hne, h7, hsub, h8, by simp, Nat.le_refl _, by omega⟩

omit [PtrInv] in
/-- A comparison of two pointers into one array, one less than the other. -/
theorem evalRv_less {env : Env} {m : Mem} {a b : Expr} {P Q : Pointer → Prop}
    (ha : ∀ fuel, OkM (evalRv ctx env fuel a m) (fun v m' => m' = m ∧ ∃ q, v = .ptr q ∧ P q))
    (hb : ∀ fuel, OkM (evalRv ctx env fuel b m) (fun v m' => m' = m ∧ ∃ q, v = .ptr q ∧ Q q))
    (hr : ∀ q q', P q → Q q' → Near m q q') (fuel : Nat) :
    OkM (evalRv ctx env fuel (.ptrCmp .lt a b) m) (fun v m' => m' = m ∧ ∃ t, v = intVal t ∧
      (t = true → ∃ q q', P q ∧ Q q' ∧ q.addr < q'.addr)) := by
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F a >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F b >>= fun v2 => act (ptrCmpVal .lt p v2)) m) _
    refine OkM.bind (ha F) ?_
    rintro _ _ ⟨rfl, q, rfl, hq⟩
    refine OkM.eq_abind (asPtr_ptr q _) ?_
    refine OkM.bind (hb F) ?_
    rintro _ _ ⟨rfl, q', rfl, hq'⟩
    refine OkM.act (OkA.of_eq ((hr q q' hq hq').ptrCmpVal .lt) ⟨rfl, decide (q.addr < q'.addr), ?_, fun h =>
      ⟨q, q', hq, hq', by simpa using h⟩⟩)
    by_cases h : q.addr < q'.addr <;> simp [intVal, DataModel.cmp, DataModel.cmpBool, h]

/-- What an index that is checked to be the value of an integer object says of a
pointer that it is added to (`linIdx`). -/
theorem linIdx_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m m' : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {g : Expr} {c c' : Ident} {kc kc' : IntKind} {st : Bool}
    (hg : cguard ctx.dm g = some (c', kc', st)) {fuel : Nat} {k : IntKind} {x : Int}
    (he : evalRv ctx env fuel g m = .ok (.int k x, m')) {d : Int} {vn : Int} {kn j : Nat} {U : CType} {c0 : Bool} {s : Nat}
    {q : Pointer} (hn : Γ.pos c = some kn) (hxn : IntAt ctx.dm ctx.tenv Θ m (env ++ ctx.globals) kn c kc vn)
    (hF : Fwd ctx.dm ctx.tenv Θ N m U c0 s q (linVal ctx.dm kc (vn + d)))
    (hle : ctx.dm.isSigned kc = true ∨ x ≤ linVal ctx.dm kc (vn + d)) :
    ∀ f ∈ linIdx ctx.dm Γ c kc d g,
      FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) j U c0 s (Pointer.shift q x s) f := by
  intro f hf
  unfold linIdx at hf
  split at hf
  case h_2 => cases hf
  rename_i k0 k1 k2 g0 kz z t t'
  split at hf
  case h_2 => cases hf
  rename_i k3 i p hiv hp
  split at hf
  case h_2 => cases hf
  rename_i v qi w hsi hpi hsc
  split at hf
  case isFalse => cases hf
  rename_i hc
  obtain ⟨rfl, hb, hhid, rfl, hini, -, -, -⟩ := hc
  simp only [List.mem_singleton] at hf
  subst hf
  rw [hn] at hp
  cases hp
  obtain ⟨f1, y, m1, he1, e1, hy0⟩ := cguard_inner hg he
  cases e1
  -- the object the index is the value of
  obtain ⟨hfi, hagg⟩ : Γ.find i = some v ∧ v.agg = none := by
    unfold Scope.scalar at hsi
    split at hsi
    · split at hsi
      · cases hsi; exact ⟨by assumption, by assumption⟩
      · cases hsi
    · cases hsi
  obtain ⟨idi, pi, h1, h2, h3, h4⟩ := hv.at_name hfi hpi
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hagg] at e; cases e
  have hR := h4.toR hagg
  rw [hini] at hR
  have ⟨a, ha, _, _, _, _, _, _, hrd⟩ := hR
  obtain ⟨vi, hvi⟩ := hrd rfl
  have hint : IntAt ctx.dm ctx.tenv Θ m (env ++ ctx.globals) qi i v.kind vi :=
    ⟨pi, idi, h2, h4.prov, by rw [((Slot.obj_iffx hnp).1 h4).1.1]; exact ⟨Var.gty_hidden hhid, Var.gty_ne_held hhid⟩, ⟨a, ha, hvi⟩, hR⟩
  have hyv : vi = x := by
    unfold idxVar at hiv
    split at hiv
    · cases hiv
      obtain ⟨-, e⟩ := load_intAt hv hpi hint he1
      cases e; rfl
    · split at hiv <;> cases hiv
      rename_i hsw
      obtain ⟨f2, v1, m2, -, h5, h6⟩ := evalRv_cast_inv he1
      obtain ⟨-, rfl⟩ := load_intAt hv hpi hint h5
      rw [castVal_int] at h6
      cases h6
      exact (convert_signed_nonneg (fun k => width_pos (hpos k)) hsw.1 hsw.2 (hint.inRange hpos) hy0).symm
    · cases hiv
  subst hyv
  have hval : linVal ctx.dm v.kind (vn - vi + d) = linVal ctx.dm v.kind (vn + d) - vi := by
    rw [show vn - vi + d = (vn + d) - vi by omega]
    exact linVal_sub hb hy0 hle
  refine ⟨hb, vn, vi, hxn, hint, .inl rfl, ?_⟩
  rw [hval]
  obtain ⟨n, rfl⟩ : ∃ n : Nat, vi = n := ⟨vi.toNat, by omega⟩
  rw [Pointer.shift_nat]
  exact hF.step n

omit [PtrInv] in
/-- The value of an integer object of the scope that no pointer points to. -/
theorem linOff_ok {dm : DataModel} {Γ : Scope} {c : Ident} {kc : IntKind} {f : Fact} {d : Int}
    (h : f.linOff dm Γ c kc = some d) : ∃ k e, f = .lin c k none kc d e ∧ Γ.pos c = some k ∧ 0 ≤ d ∧
      (d = 0 ∨ dm.isSigned kc = true) := by
  unfold Fact.linOff at h
  split at h
  · split at h <;> cases h
    rename_i hc
    obtain ⟨rfl, h1, rfl, h2, h3⟩ := hc
    exact ⟨_, _, rfl, h1, h2, h3⟩
  · cases h

/-- Two scopes with the same objects, whatever is known of the pointers that move. -/
def SameObj (Γ Γ' : Scope) : Prop :=
  (∀ x, Γ'.pos x = Γ.pos x) ∧ ∀ x w', Γ'.find x = some w' →
    ∃ w, Γ.find x = some w ∧ w'.agg = w.agg ∧ w'.gty = w.gty

omit [PtrInv] in
theorem SameObj.refl (Γ : Scope) : SameObj Γ Γ := ⟨fun _ => rfl, fun _ w h => ⟨w, h, rfl, rfl⟩⟩

omit [PtrInv] in
theorem SameObj.trans {Γ Γ' Γ'' : Scope} (h1 : SameObj Γ Γ') (h2 : SameObj Γ' Γ'') : SameObj Γ Γ'' :=
  ⟨fun x => (h2.1 x).trans (h1.1 x), fun x w h => by
    obtain ⟨w1, h3, h4, h5⟩ := h2.2 x w h
    obtain ⟨w2, h6, h7, h8⟩ := h1.2 x w1 h3
    exact ⟨w2, h6, h4.trans h7, h5.trans h8⟩⟩

omit [PtrInv] in
theorem Var.fact_gty (v : Var) (g : List Fact → List Fact) : (v.fact g).gty = v.gty := by
  cases hm : v.mv <;> simp [Var.fact, Var.gty, Var.hidden, Var.ty, hm]

omit [PtrInv] in
theorem SameObj.setMv (Γ : Scope) (p : Ident) (g : List Fact → List Fact) : SameObj Γ (Γ.setMv p g) := by
  refine ⟨fun x => Scope.pos_setMv p g x Γ, fun x w' h => ?_⟩
  induction Γ with
  | nil => simp [Scope.setMv, Scope.find] at h
  | cons v Γ ih =>
    simp only [Scope.setMv] at h
    split at h
    · split at h
      · simp only [Scope.find] at h ⊢
        split at h
        · rename_i hx
          simp only [hx, ↓reduceIte]
          rename_i _ ha
          simp only [ha, ↓reduceIte]
          cases h
          exact ⟨v, rfl, rfl, v.fact_gty g⟩
        · rename_i hx
          simp only [hx, Bool.false_eq_true, ↓reduceIte]
          exact ⟨w', h, rfl, rfl⟩
      · exact ⟨w', h, rfl, rfl⟩
    · simp only [Scope.find] at h ⊢
      split at h
      · rename_i hx
        simp only [hx, ↓reduceIte]
        exact ⟨w', h, rfl, rfl⟩
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact ih h

omit [PtrInv] in
theorem SameObj.mapMv (Γ : Scope) (g : List Fact → List Fact) : SameObj Γ (Γ.mapMv g) := by
  refine ⟨fun x => Scope.pos_mapMv g x Γ, fun x w' h => ?_⟩
  induction Γ with
  | nil => simp [Scope.mapMv, Scope.find] at h
  | cons v Γ ih =>
    have h : Scope.find ({ v with mv := v.mv.map g } :: Scope.mapMv Γ g) x = some w' := h
    simp only [Scope.find] at h ⊢
    split at h
    · rename_i hx
      simp only [hx, ↓reduceIte]
      split at h
      · rename_i ha
        cases h
        exact ⟨v, by simp [ha], rfl, v.fact_gty g⟩
      · cases h
    · rename_i hx
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact ih h

omit [PtrInv] in
theorem SameObj.mapV (Γ : Scope) (g : Var → List Fact → List Fact) : SameObj Γ (Γ.mapV g) := by
  refine ⟨fun x => Scope.pos_mapV g x Γ, fun x w' h => ?_⟩
  induction Γ with
  | nil => simp [Scope.mapV, Scope.find] at h
  | cons v Γ ih =>
    have h : Scope.find ({ v with mv := v.mv.map (g v) } :: Scope.mapV Γ g) x = some w' := h
    simp only [Scope.find] at h ⊢
    split at h
    · rename_i hx
      simp only [hx, ↓reduceIte]
      split at h
      · rename_i ha
        cases h
        exact ⟨v, by simp [ha], rfl, v.fact_gty (g v)⟩
      · cases h
    · rename_i hx
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact ih h

omit [PtrInv] in
theorem SameObj.less (Γ : Scope) (ea eb : Expr) (A B : MV) : SameObj Γ (Γ.less ea eb A B) := by
  unfold Scope.less
  dsimp only
  split <;> split <;> first
    | exact .setMv _ _ _
    | exact .refl _
    | exact (SameObj.setMv _ _ _).trans (.setMv _ _ _)

theorem MVOK.back {m : Mem} {Γ Γ' : Scope} {env : Env} {V : MV} {q : Pointer} (h : MVOK ctx Θ N m Γ' env V q)
    (hs : SameObj Γ Γ') : MVOK ctx Θ N m Γ env V q := by
  refine ⟨h.pt, h.nn, fun p hp => ?_⟩
  obtain ⟨k, w, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.src p hp
  obtain ⟨w', h2', h9, h10⟩ := hs.2 p w h2
  exact ⟨k, w', px, id, q0, qx, by rw [← hs.1]; exact h1, h2', h3, h4, h5, h6.trans h10, h9 ▸ h7, h8⟩

theorem Vars.less {m : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) (ea eb : Expr)
    (A B : MV) : Vars ctx.dm ctx.tenv Θ N m (Γ.less ea eb A B) env := by
  unfold Scope.less
  dsimp only
  split <;> split <;> first
    | exact (hv.setMv _ _).setMv _ _
    | exact hv.setMv _ _
    | exact hv

/-- The elements right before where a pointer points that another one tells of (`Scope.back`). -/
theorem back_ok (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) (hm : MvsOK ctx.dm ctx.tenv Θ N m Γ env) {V : MV} {qv : Pointer}
    (hq : MVOK ctx Θ N m Γ env V qv) (hex : V.ex = true) {n s al : Nat} (hn : 0 < n)
    (hb : Γ.back V.src V.U V.q.const n = true) (hU : sizeAlign ctx.dm ctx.tenv V.U = some (s, al)) :
    Near m qv (Pointer.shift qv (-(n : Int)) s) ∧
      ((Pointer.shift qv (-(n : Int)) s).addr : Int) = qv.addr + -(n : Int) * s ∧
      Fwd ctx.dm ctx.tenv Θ N m V.U V.q.const s (Pointer.shift qv (-(n : Int)) s) n := by
  unfold Scope.back at hb
  split at hb
  case h_2 => cases hb
  rename_i k hk
  obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨k0, w0, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq.src x hx
  rw [hk] at h1; cases h1
  obtain rfl := h11 hex
  obtain ⟨w, hw, hb⟩ := List.any_eq_true.1 hb
  split at hb
  case h_2 => cases hb
  rename_i q U' fs hagg hfs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hin, rfl, hro⟩, hb⟩ := hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  split at hb
  case h_2 => cases hb
  rename_i y k' e z
  simp only [decide_eq_true_eq] at hb
  obtain ⟨rfl, hne⟩ := hb
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.2 hw)
  obtain ⟨⟨z, pz⟩, hz⟩ : ∃ a, env.reverse[j]? = some a := by
    have h1 := (List.getElem?_eq_some_iff.1 hj).1
    have h2 := hv.length
    rw [List.length_reverse] at h1
    exact ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)⟩
  obtain ⟨qa, Ua, ida, qr, s', g1, -, -, g4⟩ := hm.pt j w z pz fs hj hz hfs hin
  rw [hagg] at g1; cases g1
  obtain ⟨al', hU', -⟩ := g4.size
  rw [hU] at hU'; cases hU'
  obtain ⟨p', id', qx', i, a1, a2, -, a4, a5, a6, a7, -⟩ := g4.facts _ hf
  have hxy : (x, px) = (y, p') := Option.some.inj (h3.symm.trans a1)
  cases hxy
  obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 a1 h4 a2 h5 a4
  have hs : Pointer.shift qv (-(n : Int)) s = ⟨qr.prov, qr.addr + (i - n) * s⟩ := by
    rw [a5]
    simp only [Pointer.shift, Pointer.mk.injEq, true_and]
    have : i * s = (i - n) * s + n * s := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [Int.neg_mul, ← Int.natCast_mul]
    omega
  have hF : Fwd ctx.dm ctx.tenv Θ N m V.U V.q.const s (Pointer.shift qv (-(n : Int)) s) n := by
    rw [hs]
    have := (a7.step (i - n)).mono_ro (c' := V.q.const) fun e => hro.resolve_left (by rw [e]; decide)
    exact this.mono (by omega)
  have hback : Pointer.shift (Pointer.shift qv (-(n : Int)) s) (n : Int) s = qv := by
    rw [hs, Pointer.shift_nat, a5]
    simp only [Pointer.mk.injEq, true_and]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hr := (FactOK.room (env := env) (j := 0) (f := .own n) hv hU hF (d := n) (by omega)
    (fun _ => by simp [Fact.ahead]) (fun h => by omega))
  rw [hback] at hr
  exact ⟨hr.1.symm, by rw [Int.neg_mul]; omega, hF⟩

/-- An expression of pointer type without side effects that the check knows a value of has
one, where its facts hold (`mvStill`), and the memory is as it was. -/
theorem mvStill_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem}
    (Γ : Scope) (e : Expr) : ∀ {V : MV}, mvStill ctx.dm ctx.tenv Γ e = some V →
      Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals) →
      MvsOK ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals) → StillOK ctx Θ N m Γ env e V := by
  fun_induction mvStill ctx.dm ctx.tenv Γ e with
  | case1 Γ q U x w k hk hf hc fs hfs =>
    intro V h hv hm
    cases h
    exact still_mover hptr hv hm hk hf hc.1 hc.2.1 hfs
  | case2 Γ q U x w k hk hf hc c hcn hmv n hz hok =>
    intro V h hv hm
    cases h
    exact still_sized hpos hptr hv hk hf hc.1 hc.2.1 hmv hcn hz hok
  | case4 Γ q U x w k hk hf hc c hcn hmv hz wc kc hkc hfc hok =>
    intro V h hv hm
    cases h
    exact still_counted hpos hptr hv hk hf hc.1 hc.2.1 hmv hcn hkc hfc hok.1 hok.2.1 hok.2.2
  | case10 Γ lv r hr U n w k hk hf hsub ho =>
    intro V h hv hm
    cases h
    exact still_decay hpos hv hr hk hf hsub
  | case14 Γ e ih =>
    intro V h hv hm fuel
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalLv ctx env F (.deref e) >>= fun p => pure (Value.ptr p)) m) _
      cases F with
      | zero => exact OkM.bind (P := fun _ _ => False) OkM.fuel fun _ _ h => h.elim
      | succ F =>
        refine OkM.bind (P := fun p m' => m' = m ∧ MVOK ctx Θ N m Γ (env ++ ctx.globals) V p) ?_ ?_
        · show OkM ((evalRv ctx env F e >>= fun v => act (asPtr v)) m) _
          refine OkM.bind (ih h hv hm F) ?_
          rintro _ _ ⟨rfl, qv, rfl, hq, -⟩
          exact OkM.act (OkA.of_eq (asPtr_ptr qv _) ⟨rfl, hq⟩)
        · rintro qv _ ⟨rfl, hq⟩
          exact OkM.pure ⟨rfl, qv, rfl, hq, nofun⟩
  | case15 Γ src q U e V0 hV hc ih =>
    intro V h hv hm fuel
    cases h
    obtain ⟨rfl, hq⟩ := hc
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalRv ctx env F e >>= fun v => act (castVal ctx (.pointer q V0.U) v)) m) _
      refine OkM.bind (ih hV hv hm F) ?_
      rintro _ _ ⟨rfl, qv, rfl, hq', -⟩
      obtain ⟨s, hpt⟩ := hq'.pt
      obtain ⟨al, hU, hs0, hsal, hal⟩ := hpt.size
      refine OkM.act (OkA.of_eq (castVal_ptr _ fun s' al' hU' => ?_) ⟨rfl, qv, rfl, ⟨⟨s, ?_⟩, hq'.nn, ?_⟩, nofun⟩)
      · rw [hU] at hU'; cases hU'; exact hal
      · have hro : q.const = false → V0.q.const = false := fun h => hq.resolve_left (by rw [h]; decide)
        exact ⟨⟨al, hU, hs0, hsal, hal⟩, hpt.lt, hpt.valid, fun f hf => (hpt.facts f hf).mono_ro hro⟩
      · intro p hp
        obtain ⟨k, w, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hq'.src p hp
        exact ⟨k, w, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7,
          fun h => h8 (hq.resolve_left (by rw [h]; decide)), h9⟩
  | case18 Γ e V0 hV k c hc ih =>
    intro V h hv hm
    cases h
    obtain ⟨hin, hst, hnn⟩ := hc
    refine still_add (R := fun x => x = c) hv hV (ih hV hv hm) (fun fuel => ?_) ?_ ?_ true
    · cases fuel with
      | zero => exact OkM.fuel
      | succ F => exact OkM.act (OkA.of_eq (constVal_ok hin m) ⟨rfl, k, c, rfl, rfl⟩)
    · rintro qv s al x hq hU hpt rfl
      have hfs : ∀ f ∈ V0.facts.filterMap (Fact.step ctx.dm x), FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals)
          (env ++ ctx.globals).length V0.U V0.q.const s (Pointer.shift qv x s) f := fun f hf => by
        obtain ⟨f0, hf0, hs⟩ := List.mem_filterMap.1 hf
        exact (hpt.facts f0 hf0).step hU hs
      by_cases hx : x = 0
      · subst hx
        have hr := valid_room hv hpt.valid (hq.nn (hnn.resolve_left (by simp)))
        rw [Pointer.shift_zero] at hfs ⊢
        exact ⟨hr, by simp, hfs⟩
      · obtain ⟨f, hf, hst⟩ := List.any_eq_true.1 hst
        obtain ⟨h1, h2⟩ := (hpt.facts f hf).room hv hU hx
          (fun h => by simpa [h] using hst) (fun h => by
            have : ¬ 0 ≤ x := by omega
            simpa [this] using hst)
        exact ⟨h1, h2, hfs⟩
    · intro k' c' e x hx
      cases e
      exact hx
  | case19 Γ e V0 hV k c hc hc' ih =>
    intro V h hv hm
    cases h
    obtain ⟨hin, hneg, hex, hb⟩ := hc'
    refine still_add (R := fun x => x = c) hv hV (ih hV hv hm) (fun fuel => ?_) ?_ ?_ true
    · cases fuel with
      | zero => exact OkM.fuel
      | succ F => exact OkM.act (OkA.of_eq (constVal_ok hin m) ⟨rfl, k, c, rfl, rfl⟩)
    · rintro qv s al x hq hU hpt rfl
      obtain ⟨n, rfl⟩ : ∃ n : Nat, x = -(n : Int) := ⟨x.natAbs, by omega⟩
      rw [show (-(n : Int)).natAbs = n by omega] at hb ⊢
      obtain ⟨h1, h2, h3⟩ := back_ok hptr hv hm hq hex (by omega) hb hU
      refine ⟨h1, h2, fun f hf => ?_⟩
      cases List.mem_singleton.1 hf
      exact h3
    · intro k' c' e x hx
      cases e
      exact hx
  | case21 Γ e V0 hV g hg hc ub hub hc' ih =>
    intro V h hv hm
    cases h
    obtain ⟨kg, hkg⟩ := Option.isSome_iff_exists.1 hc.1
    refine still_add (R := fun x => 0 ≤ x ∧ x ≤ ub) hv hV (ih hV hv hm) (fun fuel => ?_) ?_ ?_ _
    · refine (OkM.and_ok (stillInt_ok hpos hv g hkg fuel) fun v m' he => guard_bound hub he).mono ?_
      rintro v m' ⟨⟨rfl, -⟩, k, x, rfl, h1, h2⟩
      exact ⟨rfl, k, x, rfl, h1, h2⟩
    · rintro qv s al x hq hU hpt ⟨h0, hx⟩
      obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by omega⟩
      have hfs : ∀ f ∈ V0.facts.filterMap (Fact.range ub.toNat), FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals)
          (env ++ ctx.globals).length V0.U V0.q.const s (Pointer.shift qv (n : Int) s) f := fun f hf => by
        obtain ⟨f0, hf0, hs⟩ := List.mem_filterMap.1 hf
        exact (hpt.facts f0 hf0).range (by omega) hs
      by_cases hn : n = 0
      · subst hn
        have hr := valid_room hv hpt.valid (hq.nn hc.2)
        rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero] at hfs ⊢
        exact ⟨hr, by simp, hfs⟩
      · obtain ⟨f, hf, hst⟩ := List.any_eq_true.1 hc'.2
        have hah : ub.toNat ≤ f.ahead := by
          unfold Fact.range at hst
          split at hst <;> first | (split at hst <;> first | assumption | cases hst) | cases hst
        obtain ⟨h1, h2⟩ := (hpt.facts f hf).room hv hU (d := n) (by omega)
          (fun _ => by omega) (fun h => by omega)
        exact ⟨h1, h2, hfs⟩
    · intro k' c' e
      exact absurd e (hg k' c')
  | case23 Γ e V0 hV g hg hc c kc st hcg hgb x k hcnt hok ih =>
    intro V h hv hm
    cases h
    obtain ⟨kg, hkg⟩ := Option.isSome_iff_exists.1 hc.1
    obtain ⟨wc, hfc, hfz, hvn, rfl, -⟩ := boundOk_cnt hok
    obtain ⟨kn, hkn⟩ := Scope.find_pos hfc
    have hint := frozen_intAt hv hkn hfc hfz hvn
    obtain ⟨pc, hl, hld, hin⟩ := count_load hpos hv hfc hfz hvn
    unfold MV.counted at hcnt
    split at hcnt
    case h_2 => cases hcnt
    rename_i x' hsrc
    split at hcnt
    case h_2 => cases hcnt
    rename_i w k' hf hk
    split at hcnt <;> cases hcnt
    rename_i hcx
    obtain ⟨hex, hmv, hcn, hinit⟩ := hcx
    refine still_add (R := fun x => 0 ≤ x ∧ x + (if st = true then 1 else 0) ≤ Θ.cnt c ∧
        ∃ f k m', evalRv ctx env f g m = .ok (.int k x, m')) hv hV (ih hV hv hm) (fun fuel => ?_) ?_ ?_ _
    · refine (OkM.and_ok (stillInt_ok hpos hv g hkg fuel) fun v m' he => And.intro (cguard_inv hpos hcg he) he).mono ?_
      rintro v m' ⟨⟨rfl, -⟩, ⟨k0, x0, rfl, h1, h2⟩, he⟩
      exact ⟨rfl, k0, x0, rfl, h1, h2 pc _ hl hld hin, fuel, k0, _, he⟩
    · rintro qv s al y hq hU hpt ⟨h0, hx, f1, k1, m1, he⟩
      obtain ⟨k2, w2, px, id, q0, qx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq.src _ hsrc
      obtain rfl := h11 hex
      rw [hf] at h2; cases h2
      rw [hk] at h1; cases h1
      obtain ⟨idw, pw, h1', h2', h3', h4'⟩ := hv.at_name hf hk
      rw [h3] at h2'; cases h2'
      have eid : idw = id := by have := h4'.prov; rw [h4] at this; cases this; rfl
      subst eid
      obtain ⟨⟨qv', s', al', g1, g2, -, -, hF⟩, hop⟩ :=
        ((Slot.ptr_iffx h7 hmv).1 h4').2.2.1 c qx V0.U hmv hcn h7 hinit
      obtain rfl := HoldsP.unique hptr h5 g1
      rw [hU] at g2; cases g2
      have hro := h4'.ro_ptr h7
      rw [hro] at hF
      obtain ⟨n, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, by omega⟩
      have hnle : (n : Int) ≤ Θ.cnt c := by split at hx <;> omega
      obtain ⟨g3, g4⟩ := Fwd.room_to hv hU hF h10 (hq.nn hc.2) hnle
      refine ⟨g3, g4, fun f hfm => ?_⟩
      rcases List.mem_cons.1 hfm with rfl | hfm
      · refine ⟨px, idw, qv, n, h3, h4, ⟨qx, ?_⟩, h5, Pointer.shift_nat _ _ _, Nat.zero_le _, ?_,
          fun i hi => (hF i hi).mono_ro (fun h => by cases h), hop⟩
        · rw [h6, Var.gty_eq (Var.not_hidden_agg h7) (.inl hmv)]
          simp [Var.ty, h7]
        · right
          split at hx <;> simp_all <;> omega
      · have hval : linVal ctx.dm wc.kind (Θ.cnt c + 0) = Θ.cnt c := by
          rw [Int.add_zero, linVal_in (width_pos (hpos _)) hin]
        exact linIdx_ok hpos hv hcg he hkn hint (by rw [hval]; exact Fwd.mono_ro hF h8) (.inr (by rw [hval]; exact hnle)) f hfm
    · intro k' c' e
      exact absurd e (hg k' c')
  | case25 Γ e V0 hV g hg hc c kc st hcg hgb hnb d hoff ih =>
    intro V h hv hm
    cases h
    obtain ⟨kg, hkg⟩ := Option.isSome_iff_exists.1 hc.1
    obtain ⟨f0, hf0, hoff⟩ := List.exists_of_findSome?_eq_some hoff
    obtain ⟨kn, e0, rfl, hkn, hd0, hds⟩ := linOff_ok hoff
    refine still_add (R := fun x => 0 ≤ x ∧ ∃ f k m', evalRv ctx env f g m = .ok (.int k x, m')) hv hV
      (ih hV hv hm) (fun fuel => ?_) ?_ ?_ _
    · refine (OkM.and_ok (stillInt_ok hpos hv g hkg fuel) fun v m' he => And.intro (cguard_inv hpos hcg he) he).mono ?_
      rintro v m' ⟨⟨rfl, -⟩, ⟨k0, x0, rfl, h1, h2⟩, he⟩
      exact ⟨rfl, k0, x0, rfl, h1, fuel, k0, _, he⟩
    · rintro qv s al y hq hU hpt ⟨h0, f1, k1, m1, he⟩
      obtain ⟨hb, vn, vi, h1, h2, h3, hF⟩ := hpt.facts _ hf0
      dsimp only at h2
      subst h2
      rw [Int.sub_zero] at hF
      have hin := h1.inRange hpos
      have hle : y + (if st = true then 1 else 0) ≤ linVal ctx.dm kc (vn + d) := by
        obtain ⟨k2, y', e2, -, h4⟩ := cguard_inv hpos hcg he
        cases e2
        have hm1 : m1 = m := by
          have := stillInt_ok hpos hv g hkg f1
          rw [he] at this
          exact this.1
        subst hm1
        obtain ⟨pn, idn, g1, g2, g3, ⟨a, g4, g5⟩, g6⟩ := h1
        obtain ⟨pn', g7, g8⟩ := hv.pos_lookup hkn
        rw [g1] at g8; cases g8
        have := h4 pn vn (lookupVar_ok g7 _) (loadVal_dec g6 g4 g5) hin
        rcases hds with rfl | hds
        · rw [Int.add_zero, linVal_in (width_pos (hpos _)) hin]; exact this
        · simp only [linVal, hds, ↓reduceIte]; omega
      obtain ⟨n, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, by omega⟩
      have hnle : (n : Int) ≤ linVal ctx.dm kc (vn + d) := by split at hle <;> omega
      obtain ⟨g3, g4⟩ := Fwd.room_to (k := (env ++ ctx.globals).length) hv hU hF hpt.valid (hq.nn hc.2) hnle
      refine ⟨g3, g4, fun f hfm => ?_⟩
      rcases List.mem_cons.1 hfm with rfl | hfm
      · rw [Pointer.shift_nat]
        refine (hF.step n).mono ?_
        split at hle <;> simp_all <;> omega
      · exact linIdx_ok hpos hv hcg he hkn h1 hF (.inr hnle) f hfm
    · intro k' c' e
      exact absurd e (hg k' c')
  | case31 Γ a t e A V0 hV hA hc iha ih =>
    intro V h hv hm
    cases h
    obtain ⟨hs, hsv, hex, hex'⟩ := hc
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    intro fuel
    refine evalRv_assert hpos (Q := ∃ q, MVOK ctx Θ N m Γ (env ++ ctx.globals) A q ∧ q ≠ Pointer.null) ?_ ?_ fuel
    · intro fuel
      cases fuel with
      | zero => exact OkM.fuel
      | succ F =>
        show OkM ((evalRv ctx env F a >>= fun v1 => act (asPtr v1) >>= fun p =>
          evalRv ctx env F (.nullPtr t) >>= fun v2 => act (ptrCmpVal .ne p v2)) m) _
        refine OkM.bind (iha hA hv hm F) ?_
        rintro _ _ ⟨rfl, q, rfl, hq, -⟩
        refine OkM.eq_abind (asPtr_ptr q _) ?_
        refine OkM.bind (evalRv_nullPtr _ F _) ?_
        rintro _ _ ⟨rfl, rfl⟩
        obtain ⟨s, hpt⟩ := hq.pt
        have hl := Valid.live hv hpt.valid
        refine OkM.act (OkA.of_eq (a := intVal !(q.addr == 0)) ?_ ⟨rfl, _, rfl, fun h => ⟨q, hq, ?_⟩⟩)
        · have he : _ = Except.ok (q.addr == 0) := ptrEq_live hl (LiveP.null _)
          simp [ptrCmpVal, asPtr, he, liftUB, bind, StateT.bind, Except.bind, get,
            getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
        · rintro rfl
          simp [Pointer.null] at h
    · rintro ⟨q, hq, hn⟩ fuel
      refine (ih hV hv hm fuel).mono ?_
      rintro v m' ⟨rfl, qv, rfl, h3, hoff⟩
      obtain ⟨k, w, px, id, q0, qx, h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq.src x hx
      obtain ⟨k', w', px', id', q0', qx', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h3.src x (hsv ▸ hx)
      rw [h1] at g1; cases g1
      obtain ⟨rfl, rfl⟩ := same_ptr hptr h3' g3 h4 g4 h5 g5
      have e1 := h11 hex
      have e2 := g11 hex'
      refine ⟨rfl, qv, rfl, ⟨h3.pt, fun _ => by rw [e2, ← e1]; exact hn, h3.src⟩, fun p c h => ?_⟩
      unfold varOff at h
      split at h
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · rename_i heq
        cases h
        cases heq
        exact hoff _ _ rfl
      · cases h
  | case34 Γ a b e A B hB hA hs iha ihb ihe =>
    intro V h hv hm fuel
    refine evalRv_assert hpos (Q := ∃ q q', (MVOK ctx Θ N m Γ (env ++ ctx.globals) A q ∧
        OffOK ctx m Γ (env ++ ctx.globals) a A q) ∧ (MVOK ctx Θ N m Γ (env ++ ctx.globals) B q' ∧
        OffOK ctx m Γ (env ++ ctx.globals) b B q') ∧ q.addr < q'.addr) ?_ ?_ fuel
    · exact evalRv_less (iha hA hv hm) (ihb hB hv hm) fun q q' h1 h2 =>
        sameArr_room hptr hv h1.1 h2.1 h2.2 hs
    · rintro ⟨q, q', h1, h2, hlt⟩ fuel
      refine (ihe h (hv.less _ _ _ _) (less_ok hptr hm h1.1 h2.1 h1.2 h2.2 hlt) fuel).mono ?_
      rintro v m' ⟨rfl, qv, rfl, h3, -⟩
      exact ⟨rfl, qv, rfl, h3.back (.less _ _ _ _ _), nofun⟩
  | case37 Γ t a t' c e r t0 hst hl hc ih =>
    intro V h hv hm fuel
    obtain ⟨e1, e2, h0, hin⟩ := hc
    subst e1; subst e2
    refine evalRv_assert hpos (Q := ∃ f k x m', evalRv ctx env f a m = .ok (.int k x, m') ∧ c ≤ x) ?_ ?_ fuel
    · intro fuel
      cases fuel with
      | zero => exact OkM.fuel
      | succ F =>
        show OkM ((evalRv ctx env F a >>= fun v1 => act (asIntOf t' v1) >>= fun x =>
          evalRv ctx env F (.intConst t' c) >>= fun v2 => act (cmpVal .ge t' x v2)) m) _
        refine OkM.bind (OkM.and_ok (stillInt_ok hpos hv a hst F) fun v m' he => he) ?_
        rintro _ m1 ⟨⟨e1, x, rfl⟩, he⟩
        rw [e1] at he ⊢
        refine OkM.eq_abind (asIntOf_ok t' x _) ?_
        refine OkM.bind (P := fun v m' => v = .int t' c ∧ m' = m) ?_ ?_
        · cases F with
          | zero => exact OkM.fuel
          | succ F => exact OkM.act (OkA.of_eq (constVal_ok hin m) ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          refine OkM.act (OkA.of_eq (cmpVal_int .ge t' x c _) ⟨rfl, decide (x ≥ c), ?_, fun h =>
            ⟨F, t', x, _, he, by simpa using h⟩⟩)
          by_cases h : x ≥ c <;> simp [intVal, DataModel.cmp, DataModel.cmpBool, h]
    · rintro ⟨f, k, x, m1, he, hcx⟩ fuel
      refine (ih h (hv.mapMv _) (atLeast_ok hpos hv hm hl he (by omega)) fuel).mono ?_
      rintro v m' ⟨rfl, qv, rfl, h3, -⟩
      exact ⟨rfl, qv, rfl, h3.back (.mapMv _ _), nofun⟩
  | _ => intro V h; cases h

/-! ### Where a pointer that moves is assigned -/

omit [PtrInv] in
theorem Scope.mapMv_at {g : List Fact → List Fact} {Γ : Scope} {j : Nat} {w : Var}
    (h : (Γ.mapMv g).reverse[j]? = some w) : ∃ v, Γ.reverse[j]? = some v ∧ w = v.fact g := by
  rw [Scope.mapMv, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨v, h1, rfl⟩ := h
  exact ⟨v, h1, rfl⟩

omit [PtrInv] in
theorem Scope.mapV_at {g : Var → List Fact → List Fact} {Γ : Scope} {j : Nat} {w : Var}
    (h : (Γ.mapV g).reverse[j]? = some w) : ∃ v, Γ.reverse[j]? = some v ∧ w = v.fact (g v) := by
  rw [Scope.mapV, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨v, h1, rfl⟩ := h
  exact ⟨v, h1, rfl⟩

omit [PtrInv] in
/-- The entry at a position of a scope with other facts of the pointer at `k`. -/
theorem Scope.setMv_entry {p : Ident} {k : Nat} (g : List Fact → List Fact) : ∀ {Γ : Scope} {j : Nat} {w : Var},
    Γ.pos p = some k → (Γ.setMv p g).reverse[j]? = some w → ∃ v, Γ.reverse[j]? = some v ∧
      (j ≠ k ∧ w = v ∨ j = k ∧ w = v.fact g)
  | [], j, w, h, _ => by simp [Scope.pos] at h
  | v :: Γ, j, w, hk, h => by
    have cons : ∀ {u : Var} {Δ : Scope} {j : Nat} {w : Var}, (u :: Δ).reverse[j]? = some w →
        (j < Δ.length ∧ Δ.reverse[j]? = some w) ∨ (j = Δ.length ∧ w = u) := by
      intro u Δ j w hu
      rw [List.reverse_cons] at hu
      by_cases hj : j < Δ.length
      · rw [List.getElem?_append_left (by simpa using hj)] at hu
        exact .inl ⟨hj, hu⟩
      · rw [List.getElem?_append_right (by simpa using hj)] at hu
        simp only [List.length_reverse] at hu
        cases e : j - Δ.length with
        | zero =>
          rw [e] at hu
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          exact .inr ⟨by omega, hu.symm⟩
        | succ k => rw [e] at hu; simp at hu
    have low : j < Γ.length → ∀ {u}, Γ.reverse[j]? = some u → (v :: Γ).reverse[j]? = some u := fun hj u hu => by
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]; exact hu
    have top : j = Γ.length → (v :: Γ).reverse[j]? = some v := fun hj => by
      rw [List.reverse_cons, List.getElem?_append_right (by simp [hj])]; simp [hj]
    simp only [Scope.setMv] at h
    simp only [Scope.pos] at hk
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte] at hk
      split at hk
      · rename_i ha
        cases hk
        simp only [ha, ↓reduceIte] at h
        rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
        · exact ⟨w, low hj hu, .inl ⟨by omega, rfl⟩⟩
        · exact ⟨v, top hj, .inr ⟨hj, rfl⟩⟩
      · cases hk
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hk
      have hlt := Scope.pos_lt hk
      rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
      · rw [Scope.setMv_len] at hj
        obtain ⟨u, h1, h2⟩ := Scope.setMv_entry g hk hu
        exact ⟨u, low hj h1, h2⟩
      · rw [Scope.setMv_len] at hj
        exact ⟨w, top hj, .inl ⟨by omega, rfl⟩⟩

omit [PtrInv] in
/-- The entry at a position of a scope in which the object at `k` is assigned. -/
theorem Scope.assign_entry {p : Ident} {k : Nat} : ∀ {Γ : Scope} {j : Nat} {w : Var},
    Γ.pos p = some k → (Γ.assign p).reverse[j]? = some w → ∃ v, Γ.reverse[j]? = some v ∧
      (j ≠ k ∧ w = v ∨ j = k ∧ w = { v with init := true })
  | [], j, w, h, _ => by simp [Scope.pos] at h
  | v :: Γ, j, w, hk, h => by
    have len : ∀ Γ : Scope, (Γ.assign p).length = Γ.length := by
      intro Γ
      induction Γ with
      | nil => rfl
      | cons v Γ ih => simp only [Scope.assign]; split <;> simp [ih]
    have cons : ∀ {u : Var} {Δ : Scope} {j : Nat} {w : Var}, (u :: Δ).reverse[j]? = some w →
        (j < Δ.length ∧ Δ.reverse[j]? = some w) ∨ (j = Δ.length ∧ w = u) := by
      intro u Δ j w hu
      rw [List.reverse_cons] at hu
      by_cases hj : j < Δ.length
      · rw [List.getElem?_append_left (by simpa using hj)] at hu
        exact .inl ⟨hj, hu⟩
      · rw [List.getElem?_append_right (by simpa using hj)] at hu
        simp only [List.length_reverse] at hu
        cases e : j - Δ.length with
        | zero =>
          rw [e] at hu
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          exact .inr ⟨by omega, hu.symm⟩
        | succ k => rw [e] at hu; simp at hu
    have low : j < Γ.length → ∀ {u}, Γ.reverse[j]? = some u → (v :: Γ).reverse[j]? = some u := fun hj u hu => by
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]; exact hu
    have top : j = Γ.length → (v :: Γ).reverse[j]? = some v := fun hj => by
      rw [List.reverse_cons, List.getElem?_append_right (by simp [hj])]; simp [hj]
    simp only [Scope.assign] at h
    simp only [Scope.pos] at hk
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte] at hk
      split at hk
      · cases hk
        rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
        · exact ⟨w, low hj hu, .inl ⟨by omega, rfl⟩⟩
        · exact ⟨v, top hj, .inr ⟨hj, rfl⟩⟩
      · cases hk
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hk
      have hlt := Scope.pos_lt hk
      rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
      · rw [len] at hj
        obtain ⟨u, h1, h2⟩ := Scope.assign_entry hk hu
        exact ⟨u, low hj h1, h2⟩
      · rw [len] at hj
        exact ⟨w, top hj, .inl ⟨by omega, rfl⟩⟩

omit [PtrInv] in
theorem Scope.pos_unrel (k : Nat) (x : Ident) (Γ : Scope) : (Γ.unrel k).pos x = Γ.pos x :=
  Scope.pos_mapMv _ x Γ

omit [PtrInv] in
theorem Scope.find_mapMv (g : List Fact → List Fact) (x : Ident) : ∀ Γ : Scope,
    (Γ.mapMv g).find x = (Γ.find x).map (Var.fact · g)
  | [] => rfl
  | v :: Γ => by
    show Scope.find ({ v with mv := v.mv.map g } :: Scope.mapMv Γ g) x = _
    simp only [Scope.find]
    split
    · split <;> rfl
    · exact Scope.find_mapMv g x Γ

omit [PtrInv] in
theorem Scope.find_mapV (g : Var → List Fact → List Fact) (x : Ident) : ∀ Γ : Scope,
    (Γ.mapV g).find x = (Γ.find x).map (fun v => v.fact (g v))
  | [] => rfl
  | v :: Γ => by
    show Scope.find ({ v with mv := v.mv.map (g v) } :: Scope.mapV Γ g) x = _
    simp only [Scope.find]
    split
    · split <;> rfl
    · exact Scope.find_mapV g x Γ

omit [PtrInv] in
theorem Scope.find_setMv_eq (g : List Fact → List Fact) (x : Ident) : ∀ Γ : Scope,
    (Γ.setMv x g).find x = (Γ.find x).map (Var.fact · g)
  | [] => rfl
  | v :: Γ => by
    simp only [Scope.setMv]
    split
    · rename_i hv
      split <;> simp [Scope.find, *] <;> rfl
    · rename_i hv
      simp only [Scope.find, hv, Bool.false_eq_true, ↓reduceIte]
      exact Scope.find_setMv_eq g x Γ

/-- A pointer that moves after a store into its object. -/
theorem Slot.setMover {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer} {q : Quals} {U : CType}
    (h : Slot ctx.dm ctx.tenv Θ N m v id p) (hl : v.agg = some (.pointer q U)) (hm : v.mv ≠ none)
    (hc : CellP ctx.dm m' id p) : Slot ctx.dm ctx.tenv Θ N m' { v with init := true } id p := by
  obtain ⟨⟨h1, -⟩, h2⟩ := (Slot.ptr_iffg hl).1 h
  obtain ⟨h3, h4, h5⟩ := h2.2.2.2.2.2 q U hm hl
  refine (Slot.ptr_iffg (v := { v with init := true }) hl).2 ⟨⟨h1, hc, fun e => ?_⟩, fun e => ?_, fun _ _ _ e => absurd e hm,
    fun _ _ e => ?_, h2.2.2.2.1, fun _ _ e => ?_, h2.2.2.2.2.2⟩
  · simp only [h3] at e; cases e
  · rw [Var.not_frozen_agg (v := { v with init := true }) hl] at e; cases e
  · rw [h4] at e; cases e
  · rw [h5] at e; cases e

/-- After a store of a pointer `qv` into the object of a pointer that moves, with the
facts `gs` that hold of it then. -/
theorem Vars.move {m m' : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env)
    (hm : MvsOK ctx.dm ctx.tenv Θ N m Γ env) {p : Ident} {w : Var} {k : Nat} {q : Quals} {U : CType}
    (hf : Γ.find p = some w) (hk : Γ.pos p = some k) (hl : w.agg = some (.pointer q U)) (hmv : w.mv.isSome = true)
    {id : AllocId} {px qv : Pointer} (hx : env.lookup p = some px) (hp : px.prov = .alloc id)
    (hc : CellP ctx.dm m' id px) (hP : HoldsP ctx.dm m' id qv) (hu : Upd id m m') {s : Nat} {gs : List Fact}
    {h : Var → List Fact → List Fact}
    (hh : ∀ (j : Nat) (v : Var) (qu : Quals) (U' : CType) (s' : Nat) (q' : Pointer) (fs : List Fact), v.agg = some (.pointer qu U') →
      (∃ al, sizeAlign ctx.dm ctx.tenv U' = some (s', al)) →
      (∀ f ∈ fs, FactOK ctx.dm ctx.tenv Θ N m env j U' qu.const s' q' f) →
      ∀ g ∈ h v fs, FactOK ctx.dm ctx.tenv Θ N m' env j U' qu.const s' q' g)
    (hpt : PtOK ctx.dm ctx.tenv Θ N m' env k U q.const s qv gs) :
    Vars ctx.dm ctx.tenv Θ N m' (((Γ.mapV h).setMv p fun _ => gs).assign p) env ∧
      MvsOK ctx.dm ctx.tenv Θ N m' (((Γ.mapV h).setMv p fun _ => gs).assign p) env ∧ N ≤ id := by
  obtain ⟨id', px', h1, h2, h3, h4⟩ := hv.at_name hf hk
  rw [hx] at h1; cases h1
  obtain rfl : id' = id := by have := h4.prov; rw [hp] at this; cases this; rfl
  have hmv' : w.mv ≠ none := fun e => by rw [e] at hmv; cases hmv
  have hle := hm.own k w p px id' h3 h2 (.inr hmv') hp
  refine ⟨?_, hm.store hv hu hle h2 hp (fun j w' hw hj => ?_) (fun w' hw _ => ?_) (fun w' fs hw hm' hi => ?_), hle⟩
  · have hv1 : Vars ctx.dm ctx.tenv Θ N m ((Γ.mapV h).setMv p fun _ => gs) env := (hv.mapV _).setMv _ _
    have hf1 : ((Γ.mapV h).setMv p fun _ => gs).find p =
        some ((w.fact (h w)).fact fun _ => gs) := by
      rw [Scope.find_setMv_eq, Scope.find_mapV, hf]
      rfl
    obtain ⟨i, px', g1, g2, g3, g4⟩ := hv1.find hf1
    rw [hx] at g1; cases g1
    obtain rfl : i = id' := by have := g2.prov; rw [hp] at this; cases this; rfl
    refine (g4 m' hu.2 (.inl hle)).1 (g2.setMover (q := q) (U := U) hl ?_ hc)
    simp only [Var.fact, Option.map_map]
    cases h1 : w.mv with
    | none => exact absurd h1 hmv'
    | some _ => simp
  · have hk1 : ((Γ.mapV h).setMv p fun _ => gs).pos p = some k := by rw [Scope.pos_setMv, Scope.pos_mapV, hk]
    obtain ⟨v1, h5, h6⟩ := Scope.assign_entry hk1 hw
    obtain ⟨-, rfl⟩ := h6.resolve_right fun e => hj e.1
    obtain ⟨v2, h7, h8⟩ := Scope.setMv_entry _ (by rw [Scope.pos_mapV, hk]) h5
    obtain ⟨-, rfl⟩ := h8.resolve_right fun e => hj e.1
    obtain ⟨v, h9, rfl⟩ := Scope.mapV_at h7
    refine ⟨v, h9, rfl, rfl, id, ?_⟩
    cases hvm : v.mv with
    | none => exact .inl ⟨rfl, by simp [Var.fact, hvm]⟩
    | some fs =>
      exact .inr ⟨fs, h v fs, rfl, by simp only [Var.fact, hvm, Option.map_some], fun qu U s q e h1 h2 =>
        hh j v qu U s q fs e h1 h2⟩
  · have hk1 : ((Γ.mapV h).setMv p fun _ => gs).pos p = some k := by rw [Scope.pos_setMv, Scope.pos_mapV, hk]
    obtain ⟨v1, h5, h6⟩ := Scope.assign_entry hk1 hw
    obtain ⟨-, rfl⟩ := h6.resolve_left fun e => e.1 rfl
    obtain ⟨v2, h7, h8⟩ := Scope.setMv_entry _ (by rw [Scope.pos_mapV, hk]) h5
    obtain ⟨-, rfl⟩ := h8.resolve_left fun e => e.1 rfl
    obtain ⟨v, h9, rfl⟩ := Scope.mapV_at h7
    rw [h3] at h9; cases h9
    exact ⟨q, U, hl⟩
  · have hk1 : ((Γ.mapV h).setMv p fun _ => gs).pos p = some k := by rw [Scope.pos_setMv, Scope.pos_mapV, hk]
    obtain ⟨v1, h5, h6⟩ := Scope.assign_entry hk1 hw
    obtain ⟨-, rfl⟩ := h6.resolve_left fun e => e.1 rfl
    obtain ⟨v2, h7, h8⟩ := Scope.setMv_entry _ (by rw [Scope.pos_mapV, hk]) h5
    obtain ⟨-, rfl⟩ := h8.resolve_left fun e => e.1 rfl
    obtain ⟨v, h9, rfl⟩ := Scope.mapV_at h7
    rw [h3] at h9; cases h9
    have e : fs = gs := by
      cases h1 : w.mv with
      | none => exact absurd h1 hmv'
      | some _ => simpa [Var.fact, h1] using hm'.symm
    subst e
    exact ⟨q, U, qv, s, hl, hP, hpt⟩

/-- The facts that do not speak of the object that is assigned stay. -/
theorem unrel_ok {m m' : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {id : AllocId}
    (hu : Upd id m m') (hle : N ≤ id) {k : Nat} {a : Ident × Pointer} (ha : env.reverse[k]? = some a)
    (hp : a.2.prov = .alloc id) {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {fs : List Fact}
    (h : ∀ f ∈ fs, FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) :
    ∀ g ∈ fs.filter (fun f => !f.uses k), FactOK ctx.dm ctx.tenv Θ N m' env j U c s q g := fun g hg => by
  obtain ⟨h10, h11⟩ := List.mem_filter.1 hg
  exact (h g h10).upd hv hu hle ha hp (by simpa using h11)

omit [PtrInv] in
/-- A sum that has a meaning lies `x` elements on (§6.5.6p8). -/
theorem ptrAdd_at {m : Mem} {q q' : Pointer} {x : Int} {s : Nat} (h : m.ptrAdd q x s = .ok q') :
    q'.prov = q.prov ∧ (q'.addr : Int) = q.addr + x * s := by
  unfold Mem.ptrAdd at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨rfl, by simp only; omega⟩

/-- What a fact of another pointer says once a pointer has moved over elements that are
there (`Fact.shift`). -/
theorem FactOK.shift (hptr : 0 < ctx.dm.sizeofPointer) {m m' : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {id : AllocId} (hu : Upd id m m') (hle : N ≤ id) {k : Nat}
    {a : Ident × Pointer} (ha : env.reverse[k]? = some a) (hp : a.2.prov = .alloc id) {j : Nat} {U : CType} {c : Bool}
    {s : Nat} {q qp qv : Pointer} {x : Int} {f g : Fact} (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f)
    (hP : HoldsP ctx.dm m id qp) (hP' : HoldsP ctx.dm m' id qv)
    (hq : qv.prov = qp.prov ∧ (qv.addr : Int) = qp.addr + x * s) (hF : Fwd ctx.dm ctx.tenv Θ N m U c s qp x)
    (hg : f.shift k x = some g) : FactOK ctx.dm ctx.tenv Θ N m' env j U c s q g := by
  have other : f.uses k = false → g = f → FactOK ctx.dm ctx.tenv Θ N m' env j U c s q g := fun h1 h2 => by
    rw [h2]; exact h.upd hv hu hle ha hp h1
  unfold Fact.shift at hg
  split at hg
  · rename_i y k' e z
    split at hg
    · rename_i hk
      subst hk
      split at hg <;> cases hg
      rename_i he
      obtain ⟨px, id', qx, i, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      rw [ha] at h1; cases h1
      simp only at hp
      rw [hp] at h2; cases h2
      cases HoldsP.unique hptr h4 hP
      have hpr : ∀ j, j < N → Pres ctx.dm ctx.tenv (Θ j) j m m' := fun j hj =>
        Pres.of_eq (hu.same j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hle)))
      refine ⟨px, _, qv, ((i : Int) + x).toNat, ha, hp, h3, hP', ?_, by omega, ?_, h8⟩
      · obtain ⟨pv, av⟩ := qv
        obtain ⟨hq1, hq2⟩ := hq
        rw [h5] at hq1 hq2
        simp only at hq1 hq2
        simp only [Pointer.mk.injEq]
        refine ⟨hq1, ?_⟩
        have : (((i : Int) + x).toNat : Int) = i + x := by omega
        have e2 : ((((i : Int) + x).toNat * s : Nat) : Int) = i * s + x * s := by
          rw [Int.natCast_mul, this, Int.add_mul]
        omega
      · refine Fwd.pres (fun l hl => ?_) hpr
        by_cases hli : (l : Int) < i
        · exact h7 l hli
        · have h8 := hF (l - i) (by omega)
          rw [h5] at h8
          simp only at h8
          rwa [Nat.add_assoc, ← Nat.add_mul, show i + (l - i) = l by omega] at h8
    · rename_i hk
      cases hg
      exact other (by simpa [Fact.uses] using hk) rfl
  · split at hg <;> cases hg
    rename_i hk
    exact other (by simpa using hk) rfl

/-- A fact that names no array says that there are elements from the pointer on. -/
theorem FactOK.fwd {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {f : Fact}
    (hf : (match f with
      | .arr .. | .base .. => false
      | _ => true) = true) (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) : Fwd ctx.dm ctx.tenv Θ N m U c s q f.ahead := by
  cases f with
  | arr r k b e => cases hf
  | base x k c b e => cases hf
  | upto x k e z =>
    obtain ⟨p, id, qx, i, -, -, -, -, -, h6, h7, -⟩ := h
    exact h7.mono (by simp only [Fact.ahead]; omega)
  | own e => exact h
  | lin x k i t d e =>
    obtain ⟨-, vn, vi, -, -, h3, h4⟩ := h
    simp only [Fact.ahead]
    intro i hi
    exact h4 i (by omega)

/-- The elements that a pointer passes (`passes`). -/
theorem passes_ok {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {fs : List Fact} {x : Int}
    (h : passes x fs = true) (hf : ∀ f ∈ fs, FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) :
    Fwd ctx.dm ctx.tenv Θ N m U c s q x := by
  unfold passes at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · intro i hi
    simp only [decide_eq_true_eq] at h
    omega
  · obtain ⟨f, hfm, h⟩ := List.any_eq_true.1 h
    have hff := hf f hfm
    cases f with
    | arr => cases h
    | base => cases h
    | _ =>
      simp only [decide_eq_true_eq] at h
      exact (FactOK.fwd rfl hff).mono (by omega)

/-- `Good` with what is known in another scope of the same objects. -/
theorem Good.facts {m : Mem} {Γ Δ : Scope} {env : Env} (h : Good ctx funs Θ N m Γ env)
    (hv : Vars ctx.dm ctx.tenv Θ N m Δ (env ++ ctx.globals))
    (hm : MvsOK ctx.dm ctx.tenv Θ N m Δ (env ++ ctx.globals)) : Good ctx funs Θ N m Δ env :=
  ⟨hv, h.2, h.3, h.own, h.bound, h.glob, h.fnp, h.adr, hm⟩

/-- In a memory in which the objects of the environment, and those a pointer may point to, are
as they were. -/
theorem MvsOK.eq_mem {m m' : Mem} {Γ : Scope} {env : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m Γ env)
    (he : ∀ i ∈ ids env, m'.allocs[i]? = m.allocs[i]?) (hn : ∀ i, i < N → m'.allocs[i]? = m.allocs[i]?) :
    MvsOK ctx.dm ctx.tenv Θ N m' Γ env := by
  have hmem : ∀ {l : Env} {k : Nat} {x : Ident} {p : Pointer} {id : AllocId}, l.reverse[k]? = some (x, p) →
      p.prov = .alloc id → id ∈ ids l := by
    intro l k x p id h hp
    have hm := List.mem_reverse.1 (List.mem_of_getElem? h)
    clear h
    induction l with
    | nil => cases hm
    | cons e l ih =>
      obtain ⟨y, q⟩ := e
      rcases List.mem_cons.1 hm with e | hm
      · cases e; simp [ids, hp]
      · simp only [ids]; split
        · exact List.mem_cons_of_mem _ (ih hm)
        · exact ih hm
  have hpr : ∀ j, j < N → Pres ctx.dm ctx.tenv (Θ j) j m m' := fun j hj => Pres.of_eq (hn j hj)
  have hint : ∀ {k x t v}, IntAt ctx.dm ctx.tenv Θ m env k x t v → IntAt ctx.dm ctx.tenv Θ m' env k x t v :=
    fun ⟨p, id, h1, h2, h3, h4, a, h5, h6⟩ => by
      have e := he id (hmem h1 h2)
      exact ⟨p, id, h1, h2, h3, h4.of_eq e, a, by rw [e]; exact h5, h6⟩
  refine ⟨h.own, h.ptr, fun j v x p fs hv hp hm hi => ?_⟩
  obtain ⟨q, U, id, qv, s, h1, h2, h3, h4⟩ := h.pt j v x p fs hv hp hm hi
  refine ⟨q, U, id, qv, s, h1, h2, h3.of_eq (he id (hmem hp h2)), h4.size, h4.lt,
    h4.valid.imp_right fun h => h.imp_left fun h => h.pres hpr, fun f hf => ?_⟩
  have hfo := h4.facts f hf
  cases f with
  | arr r k b e => exact hfo
  | base x k cn b e =>
    obtain ⟨p, id, q0, i, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hfo
    exact ⟨p, id, q0, i, g1, g2, g3, g4.of_eq (he id (hmem g1 g2)), g5, g6, g7, g8.pres hpr, g9⟩
  | upto x k e z =>
    obtain ⟨p, id, qx, i, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hfo
    exact ⟨p, id, qx, i, g1, g2, g3, g4.of_eq (he id (hmem g1 g2)), g5, g6, g7.pres hpr, g8⟩
  | own e => exact Fwd.pres hfo hpr
  | lin x k i t d e =>
    obtain ⟨g0, vn, vi, g1, g2, g3, g4⟩ := hfo
    refine ⟨g0, vn, vi, hint g1, ?_, g3, g4.pres hpr⟩
    cases i with
    | none => exact g2
    | some i => exact hint g2

theorem Good.unrel {m : Mem} {Γ : Scope} {env : Env} (h : Good ctx funs Θ N m Γ env) (g : Fact → Bool) :
    Good ctx funs Θ N m (Γ.mapMv fun fs => fs.filter g) env :=
  h.facts (h.vars.mapMv _) (h.mvs.mapMv _ fun _ _ _ _ _ _ hp =>
    ⟨hp.size, hp.lt, hp.valid, fun f hf => hp.facts f (List.mem_filter.1 hf).1⟩)

theorem Good.forget {m : Mem} {Γ : Scope} {env : Env} (h : Good ctx funs Θ N m Γ env) (x : Ident) :
    Good ctx funs Θ N m (Γ.forget x) env := by
  unfold Scope.forget
  split
  · exact h.unrel _
  · exact h

omit [PtrInv] in
theorem SameObj.assign (Γ : Scope) (x : Ident) : SameObj Γ (Γ.assign x) := by
  refine ⟨fun y => ?_, fun y w' h => ?_⟩
  · have len : ∀ Γ : Scope, (Γ.assign x).length = Γ.length := by
      intro Γ
      induction Γ with
      | nil => rfl
      | cons v Γ ih => simp only [Scope.assign]; split <;> simp [ih]
    induction Γ with
    | nil => rfl
    | cons v Γ ih =>
      simp only [Scope.assign]
      split
      · rfl
      · simp only [Scope.pos, len, ih]
  · induction Γ with
    | nil => simp [Scope.assign, Scope.find] at h
    | cons v Γ ih =>
      simp only [Scope.assign] at h
      split at h
      · simp only [Scope.find] at h ⊢
        split at h
        · rename_i hy
          simp only [hy, ↓reduceIte]
          split at h
          · rename_i ha
            cases h
            exact ⟨v, by simp [ha], rfl, rfl⟩
          · cases h
        · rename_i hy
          simp only [hy, Bool.false_eq_true, ↓reduceIte]
          exact ⟨w', h, rfl, rfl⟩
      · simp only [Scope.find] at h ⊢
        split at h
        · rename_i hy
          simp only [hy, ↓reduceIte]
          exact ⟨w', h, rfl, rfl⟩
        · rename_i hy
          simp only [hy, Bool.false_eq_true, ↓reduceIte]
          exact ih h

/-! ### Where an integer object that facts speak of is assigned -/

omit [PtrInv] in
theorem linVal_conv_sub {dm : DataModel} {t : IntKind} (hb : t ≠ .bool) (y x : Int) :
    linVal dm t (y - linVal dm t x) = linVal dm t (y - x) := by
  unfold linVal
  cases hs : dm.isSigned t
  · simp only [Bool.false_eq_true, ↓reduceIte, convert_mod hb hs]
    exact Int.sub_emod_emod _ _ _
  · simp

/-- What `Write` says of an assignment that takes `m` to `m'` to the object `id` of the type
`k` (§6.5.16.1p2, §6.5.16.2p3). -/
def WriteOK (dm : DataModel) (m m' : Mem) (k : IntKind) (id : AllocId) : Write → Prop
  | .any => True
  | .const c => Fixed dm m' k c id
  | .add δ => ∀ vo, Fixed dm m k vo id → Fixed dm m' k (linVal dm k (vo + δ)) id

theorem FactOK.write {m m' : Mem} {Γ : Scope} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer}
    {f g : Fact} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) {id : AllocId}
    (hu : Upd id m m') (hn : N ≤ id) {p : Nat} {x : Ident} {px : Pointer} (ha : env.reverse[p]? = some (x, px))
    (hp : px.prov = .alloc id) {k : IntKind} (hh : Holds ctx.dm m' k true id px)
    (hok : okType ctx.dm ctx.tenv depth (Θ id) = false ∧ Θ id ≠ heldTy) {u : Write} (hw : WriteOK ctx.dm m m' k id u)
    (hg : g ∈ f.write x k p u) : FactOK ctx.dm ctx.tenv Θ N m' env j U c s q g := by
  have hpr : ∀ j, j < N → Pres ctx.dm ctx.tenv (Θ j) j m m' := fun j hj =>
    Pres.of_eq (hu.same j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hn)))
  have hkeep : ∀ {k' : Nat} {y : Ident} {t : IntKind} {v : Int}, IntAt ctx.dm ctx.tenv Θ m env k' y t v → k' ≠ p →
      IntAt ctx.dm ctx.tenv Θ m' env k' y t v := fun ⟨p', id', h1, h2, h3, h4, a, h5, h6⟩ hk =>
    have e : m'.allocs[id']? = m.allocs[id']? := hu.same _ fun e => by
      subst e; exact hk (hv.ids_inj h1 ha h2 hp)
    ⟨p', id', h1, h2, h3, h4.of_eq e, a, by rw [e]; exact h5, h6⟩
  have hnew : ∀ {y : Ident} {vo δ : Int}, IntAt ctx.dm ctx.tenv Θ m env p y k vo → WriteOK ctx.dm m m' k id (.add δ) →
      IntAt ctx.dm ctx.tenv Θ m' env p y k (linVal ctx.dm k (vo + δ)) := by
    rintro y vo δ ⟨p', id', h1, h2, h3, h4, h5⟩ hw
    rw [ha] at h1; cases h1
    rw [hp] at h2; cases h2
    exact ⟨px, id, ha, hp, hok, hw _ h4, hh.toR⟩
  unfold Fact.write at hg
  split at hg
  · -- a fact that speaks of the object
    rename_i n' kn i t d e huses
    split at hg
    · rename_i δ
      split at hg
      · rename_i ht
        subst ht
        obtain ⟨h0, vn, vi, h1, h2, h3, h4⟩ := h
        split at hg
        · rename_i hkn
          subst hkn
          split at hg
          · cases hg
          · rename_i hi
            simp only [List.mem_singleton] at hg
            subst hg
            have e1 : linVal ctx.dm t (linVal ctx.dm t (vn + δ) - vi + (d - δ)) = linVal ctx.dm t (vn - vi + d) := by
              rw [show linVal ctx.dm t (vn + δ) - vi + (d - δ) = linVal ctx.dm t (vn + δ) + (d - δ - vi) by omega,
                linVal_conv h0]
              congr 1
              omega
            refine ⟨h0, _, vi, hnew h1 hw, ?_, by rw [e1]; exact h3, by rw [e1]; exact h4.pres hpr⟩
            cases i with
            | none => exact h2
            | some i => exact hkeep h2 (by simpa using hi)
        · rename_i hkn
          simp only [List.mem_singleton] at hg
          subst hg
          simp only [Fact.uses, Bool.or_eq_true, beq_iff_eq] at huses
          cases i with
          | none => simp [hkn] at huses
          | some i =>
            obtain ⟨y, ki⟩ := i
            have hki : ki = p := by simpa [hkn] using huses
            subst hki
            have e1 : linVal ctx.dm t (vn - linVal ctx.dm t (vi + δ) + (d + δ)) = linVal ctx.dm t (vn - vi + d) := by
              rw [show vn - linVal ctx.dm t (vi + δ) + (d + δ) = (vn + d + δ) - linVal ctx.dm t (vi + δ) by omega,
                linVal_conv_sub h0]
              congr 1
              omega
            exact ⟨h0, vn, _, hkeep h1 hkn, hnew h2 hw, by rw [e1]; exact h3, by rw [e1]; exact h4.pres hpr⟩
      · cases hg
    · cases hg
  · -- the object is now a constant
    rename_i n' kn t d e huses
    have hold : FactOK ctx.dm ctx.tenv Θ N m' env j U c s q (.lin n' kn none t d e) := h.upd hv hu hn ha hp huses
    split at hg
    · rename_i c0
      split at hg
      · rename_i ht
        subst ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hold
        · obtain ⟨h0, vn, vi, h1, h2, h3, h4⟩ := hold
          dsimp only at h2
          subst h2
          have e1 : linVal ctx.dm t (vn - c0 + (d + c0)) = linVal ctx.dm t (vn - 0 + d) := by
            congr 1; omega
          exact ⟨h0, vn, c0, h1, ⟨px, id, ha, hp, hok, hw, hh.toR⟩, by rw [e1]; exact h3, by rw [e1]; exact h4⟩
      · simp only [List.mem_singleton] at hg; subst hg; exact hold
    · simp only [List.mem_singleton] at hg; subst hg; exact hold
  · rename_i huses _
    simp only [List.mem_singleton] at hg
    subst hg
    exact h.upd hv hu hn ha hp (by assumption)
  · cases hg

omit [PtrInv] in
theorem Scope.scalar_iff {Γ : Scope} {x : Ident} {v : Var} : Γ.scalar x = some v ↔ Γ.find x = some v ∧ v.agg = none := by
  unfold Scope.scalar
  constructor
  · intro h
    split at h
    · split at h
      · cases h; exact ⟨by assumption, by assumption⟩
      · cases h
    · cases h
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- After a store to an integer object that the program names. -/
theorem Good.wrote {m m' : Mem} {Γ : Scope} {env : Env} (hg : Good ctx funs Θ N m Γ env) {x : Ident} {v : Var}
    (hf : Γ.scalar x = some v) (hro : v.ro = false) {id : AllocId} {p : Pointer}
    (hl : (env ++ ctx.globals).lookup x = some p) (hp : p.prov = .alloc id) (hu : Upd id m m')
    (hh : Holds ctx.dm m' v.kind true id p) {u : Write} (hwr : WriteOK ctx.dm m m' v.kind id u) :
    Good ctx funs Θ N m' ((Γ.assign x).wrote x u) env ∧ Frame ctx.dm ctx.tenv Θ N m m' := by
  obtain ⟨hf', hagg⟩ := Scope.scalar_iff.1 hf
  obtain ⟨k, hk⟩ := Scope.find_pos hf'
  obtain ⟨id1, p1, h1, h2, h3, h4⟩ := hg.vars.at_name hf' hk
  rw [hl] at h1; cases h1
  obtain rfl : id1 = id := by have := h4.prov; rw [hp] at this; cases this; rfl
  have hown : v.hidden = true → ∀ id p, (env ++ ctx.globals).lookup x = some p → p.prov = .alloc id → N ≤ id := by
    intro hh id p hl' hp'
    rw [hl] at hl'; cases hl'
    exact hg.mvs.own k v x _ id h3 h2 (.inl hh) hp'
  obtain ⟨id2, p2, h5, h5', -, h6⟩ := hg.vars.find_scalar hf hro hown
  rw [hl] at h5; cases h5
  have hid : id2 = id1 := by have := h5'.prov; rw [hp] at this; cases this; rfl
  subst hid
  obtain ⟨hv2, hfr⟩ := h6 m' hu hh
  refine ⟨?_, hfr⟩
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hagg] at e; cases e
  have hmv : v.mv = none := by
    cases e : v.mv with
    | none => rfl
    | some fs =>
      obtain ⟨q, U, e'⟩ := hg.mvs.ptr k v h3 (by rw [e]; simp)
      exact absurd e' (hnp q U)
  have hso := SameObj.assign Γ x
  have hk2 : (Γ.assign x).pos x = some k := (hso.1 x).trans hk
  have hf2 : (Γ.assign x).scalar x = some { v with init := true } := by
    obtain ⟨w, h7⟩ := Scope.pos_find' hk2
    have h8 := Scope.pos_entry hk2 h7
    obtain ⟨v', h9, h10⟩ := Scope.assign_entry hk h8
    rw [h3] at h9; cases h9
    obtain ⟨-, rfl⟩ := h10.resolve_left fun e => e.1 rfl
    exact Scope.scalar_iff.2 ⟨h7, hagg⟩
  unfold Scope.wrote
  rw [hf2, hk2]
  dsimp only
  have hty : Θ id2 = v.gty := ((Slot.obj_iffx hnp).1 h4).1.1
  cases hh' : v.hidden with
  | false =>
    simp only [show ({ v with init := true } : Var).hidden = false from hh', Bool.false_eq_true, ↓reduceIte]
    refine hg.keep hfr hv2 (fun j w hw hm => ?_) fun i hi _ => hu.same i fun e => ?_
    · obtain ⟨u, h7, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.assign_entry hk hw
      · exact ⟨_, h7, rfl, rfl, rfl, fun _ h => h⟩
      · rw [h3] at h7; cases h7
        exact ⟨v, h3, rfl, rfl, rfl, fun e => absurd hmv e⟩
    · subst e
      rw [hty, Var.gty_eq hh' (.inl hmv)] at hi
      simp only [Var.ty, hagg] at hi
      rw [okType_int] at hi
      cases hi
  | true =>
    simp only [show ({ v with init := true } : Var).hidden = true from hh', ↓reduceIte]
    refine hg.frame hfr (hv2.mapMv _) (hg.mvs.store hg.vars hu (hown hh' _ _ hl hp) h2 hp (fun j w hw hj => ?_)
      (fun w hw hm => ?_) fun w fs hw hm _ => ?_)
    · obtain ⟨u1, h7, rfl⟩ := Scope.mapMv_at hw
      obtain ⟨u0, h8, h9⟩ := Scope.assign_entry hk h7
      obtain ⟨-, rfl⟩ := h9.resolve_right fun e => hj e.1
      refine ⟨_, h8, rfl, rfl, id, ?_⟩
      cases hvm : u1.mv with
      | none => exact .inl ⟨rfl, by simp [Var.fact, hvm]⟩
      | some fs =>
        refine .inr ⟨fs, fs.flatMap (Fact.write x v.kind k u), rfl, by simp only [Var.fact, hvm, Option.map_some],
          fun _ _ _ _ _ _ h g hgm => ?_⟩
        obtain ⟨f, h10, h11⟩ := List.mem_flatMap.1 hgm
        exact (h f h10).write hg.vars hu (hown hh' _ _ hl hp) h2 hp hh (by rw [hty]; exact ⟨Var.gty_hidden hh', Var.gty_ne_held hh'⟩) hwr h11
    all_goals
      obtain ⟨u1, h7, rfl⟩ := Scope.mapMv_at hw
      obtain ⟨u0, h8, h9⟩ := Scope.assign_entry hk h7
      obtain ⟨-, rfl⟩ := h9.resolve_left fun e => e.1 rfl
      rw [h3] at h8; cases h8
      simp [Var.fact, hmv] at hm

/-! ### What a check of the elaborator says -/

/-- The condition of a check (`Scope.assume`): where it is not zero, the facts of the
scope after it hold. -/
theorem assume_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem}
    {Γ Δ : Scope} {c : Expr} (h : Γ.assume ctx.dm ctx.tenv c = some Δ)
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals))
    (hm : MvsOK ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) :
    Vars ctx.dm ctx.tenv Θ N m Δ (env ++ ctx.globals) ∧ SameObj Γ Δ ∧
      ∀ fuel, OkM (evalRv ctx env fuel c m) (fun v m' => m' = m ∧ ∃ b, v = intVal b ∧
        (b = true → MvsOK ctx.dm ctx.tenv Θ N m Δ (env ++ ctx.globals))) := by
  unfold Scope.assume at h
  split at h
  · rename_i a b
    split at h
    · rename_i A B hA hB
      split at h <;> cases h
      rename_i hs
      refine ⟨hv.less _ _ _ _, .less _ _ _ _ _, fun fuel => ?_⟩
      refine (evalRv_less (mvStill_ok hpos hptr Γ a hA hv hm) (mvStill_ok hpos hptr Γ b hB hv hm)
        (fun q q' h1 h2 => sameArr_room hptr hv h1.1 h2.1 h2.2 hs) fuel).mono ?_
      rintro v m' ⟨rfl, t, rfl, h⟩
      exact ⟨rfl, t, rfl, fun e => by
        obtain ⟨q, q', h1, h2, hlt⟩ := h e
        exact less_ok hptr hm h1.1 h2.1 h1.2 h2.2 hlt⟩
    · cases h
  · rename_i t a t' c
    split at h
    · rename_i r t1 hl hst
      split at h <;> cases h
      rename_i hc
      obtain ⟨rfl, rfl, h0, hin⟩ := hc
      refine ⟨hv.mapMv _, .mapMv _ _, fun fuel => ?_⟩
      cases fuel with
      | zero => exact OkM.fuel
      | succ F =>
        show OkM ((evalRv ctx env F a >>= fun v1 => act (asIntOf t' v1) >>= fun x =>
          evalRv ctx env F (.intConst t' c) >>= fun v2 => act (cmpVal .ge t' x v2)) m) _
        refine OkM.bind (OkM.and_ok (stillInt_ok hpos hv a hst F) fun v m' he => he) ?_
        rintro _ m1 ⟨⟨e1, x, rfl⟩, he⟩
        rw [e1] at he ⊢
        refine OkM.eq_abind (asIntOf_ok t' x _) ?_
        refine OkM.bind (P := fun v m' => v = .int t' c ∧ m' = m) ?_ ?_
        · cases F with
          | zero => exact OkM.fuel
          | succ F => exact OkM.act (OkA.of_eq (constVal_ok hin m) ⟨rfl, rfl⟩)
        · rintro _ _ ⟨rfl, rfl⟩
          refine OkM.act (OkA.of_eq (cmpVal_int .ge t' x c _) ⟨rfl, decide (x ≥ c), ?_, fun h =>
            atLeast_ok hpos hv hm hl he (by have : x ≥ c := by simpa using h
                                            omega)⟩)
          by_cases h : x ≥ c <;> simp [intVal, DataModel.cmp, DataModel.cmpBool, h]
    · cases h
  · cases h

/-! ### Moving a pointer -/

omit [PtrInv] in
theorem ptrAdd_ok {m : Mem} {q q' : Pointer} {x : Int} {s : Nat} (h : m.ptrAdd q x s = .ok q') :
    ∃ id, q.prov = .alloc id ∧ q'.prov = .alloc id := by
  obtain ⟨pr, a⟩ := q
  cases pr with
  | empty => simp [Mem.ptrAdd, Mem.objectOf, bind, Except.bind] at h
  | alloc id =>
    simp only [Mem.ptrAdd, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ⟨id, rfl, rfl⟩

omit [PtrInv] in
/-- Pointer arithmetic that is undefined is not undefined arithmetic of integers. -/
theorem ptrAdd_benign {m : Mem} {q : Pointer} {x : Int} {s : Nat} {u : UB} (h : m.ptrAdd q x s = .error u) :
    arith u = false := by
  have ho : ∀ {u}, m.objectOf q = .error u → arith u = false := by
    intro u h
    unfold Mem.objectOf at h
    repeat' split at h
    all_goals first | (cases h; rfl) | cases h
  simp only [Mem.ptrAdd, bind, Except.bind] at h
  split at h
  · rename_i e he
    cases h
    exact ho he
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

omit [PtrInv] in
theorem move_benign {w : Nat} {m : Mem} {q : Pointer} {x : Int} {s : Nat} {u : UB} (h : m.move w q x s = .error u) :
    arith u = false := ptrAdd_benign (Mem.move_error h)

omit [PtrInv] in
theorem mvStill_addInt {dm : DataModel} {tenv : TypeEnv} {Γ : Scope} {te : CType} {e g : Expr} {V : MV}
    (h : mvStill dm tenv Γ (.ptrAdd te e g) = some V) : (stillInt dm Γ g).isSome = true ∧ V.U = te := by
  unfold mvStill at h
  split at h
  · split at h
    · rename_i hte
      split at h
      · split at h
        · rename_i hc
          cases h
          exact ⟨by simp [stillInt, hc.1], hte.symm⟩
        · split at h
          · rename_i hc
            cases h
            exact ⟨by simp [stillInt, hc.1], hte.symm⟩
          · cases h
      · split at h
        · rename_i hc
          repeat' split at h
          all_goals first | (cases h; exact ⟨hc.1, hte.symm⟩) | cases h
        · cases h
    · cases h
  · cases h

omit [PtrInv] in
theorem ptrAddVal_int {U : CType} {q : Pointer} {k : IntKind} {x : Int} {m : Mem} :
    ptrAddVal ctx U q (.int k x) m = (match sizeAlign ctx.dm ctx.tenv U with
      | none => .error (.stuck (toString "type " ++ toString U ++ toString " has no size"))
      | some (s, _) => match m.move (8 * ctx.dm.sizeofPointer) q x s with
        | .ok q' => .ok (.ptr q', m)
        | .error u => .error (.ub u)) := by
  cases hU : sizeAlign ctx.dm ctx.tenv U with
  | none =>
    simp [ptrAddVal, asInt, sizeAlignOf, hU, stuck, bind, StateT.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, pure, StateT.pure, Except.pure]
  | some r =>
    cases hp : m.move (8 * ctx.dm.sizeofPointer) q x r.1 <;>
    simp [ptrAddVal, asInt, sizeAlignOf, hU, hp, liftUB, bind, StateT.bind, Except.bind, get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- A pointer that the check knows points to an object, unless it is null (`PtOK`). -/
theorem PtOK.alloc {dm : DataModel} {tenv : TypeEnv} {n : Nat} {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat}
    {q : Pointer} {fs : List Fact} (h : PtOK dm tenv Θ n m env j U c s q fs) :
    q = Pointer.null ∨ ∃ id, q.prov = .alloc id := by
  rcases h.valid with h | ⟨id, _, _, _, _, h, _⟩ | ⟨_, _, id, _, _, _, _, _, h, _⟩
  · exact .inl h
  · exact .inr ⟨id, h⟩
  · exact .inr ⟨id, h⟩

omit [PtrInv] in
/-- A null pointer does not move. -/
theorem move_null {w : Nat} {m : Mem} {q : Pointer} {x : Int} {s : Nat} (h : m.move w Pointer.null x s = .ok q) : False := by
  rcases Mem.move_ok h with ⟨h, -⟩ | h
  · have := (Mem.regionStep_ok h).1; simp [Pointer.null] at this
  · obtain ⟨_, h, -⟩ := ptrAdd_ok h; cases h

/-- The value of the integer in `e + g`, where the check knows the sum and the value of
`e`, and the sum. -/
theorem still_sum (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {te : CType} {e g : Expr} {V : MV}
    (hV : mvStill ctx.dm ctx.tenv Γ (.ptrAdd te e g) = some V) (h : StillOK ctx Θ N m Γ env (.ptrAdd te e g) V)
    {qp : Pointer} {F : Nat} (he : evalRv ctx env F e m = .ok (.ptr qp, m)) (hqp : qp = Pointer.null ∨ ∃ id, qp.prov = .alloc id) (fuel : Nat) :
    OkM (evalRv ctx env fuel g m) (fun v m' => m' = m ∧ ∃ kx x s al, v = .int kx x ∧
      sizeAlign ctx.dm ctx.tenv te = some (s, al) ∧ (∀ k c, g = .intConst k c → x = c) ∧
      ∃ qv, m.move (8 * ctx.dm.sizeofPointer) qp x s = .ok qv ∧ (∃ id, qp.prov = .alloc id) ∧
        MVOK ctx Θ N m Γ (env ++ ctx.globals) V qv) := by
  obtain ⟨hst, rfl⟩ := mvStill_addInt hV
  obtain ⟨kg, hkg⟩ := Option.isSome_iff_exists.1 hst
  refine (OkM.and_ok (stillInt_ok hpos hv g hkg fuel) fun v m' he => he).mono ?_
  rintro v m' ⟨⟨rfl, x, rfl⟩, hg⟩
  have he' : evalRv ctx env (F + fuel) e m' = .ok (.ptr qp, m') := by
    rw [evalRv_mono env e (Nat.le_add_right F fuel) m' (by rw [he]; intro h; cases h), he]
  have hg' : evalRv ctx env (F + fuel) g m' = .ok (.int kg x, m') := by
    rw [evalRv_mono env g (Nat.le_add_left fuel F) m' (by rw [hg]; intro h; cases h), hg]
  have hr := h (F + fuel + 1)
  have hstep : evalRv ctx env (F + fuel + 1) (.ptrAdd V.U e g) m' = act (ptrAddVal ctx V.U qp (.int kg x)) m' := by
    show (evalRv ctx env (F + fuel) e >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env (F + fuel) g >>= fun v2 => act (ptrAddVal ctx V.U p v2)) m' = _
    rw [Machine.M_bind_apply, he']
    show (act (asPtr (.ptr qp)) >>= _) m' = _
    rw [Machine.act_bind_apply, asPtr_ptr]
    show (evalRv ctx env (F + fuel) g >>= _) m' = _
    rw [Machine.M_bind_apply, hg']
  rw [hstep] at hr
  unfold C.act at hr
  rw [ptrAddVal_int] at hr
  cases hU : sizeAlign ctx.dm ctx.tenv V.U with
  | none => rw [hU] at hr; exact hr.elim
  | some r =>
    obtain ⟨s, al⟩ := r
    rw [hU] at hr
    dsimp only at hr
    cases hp : m'.move (8 * ctx.dm.sizeofPointer) qp x s with
    | error u =>
      rw [hp] at hr
      have h1 : arith u = true := hr
      rw [move_benign hp] at h1; cases h1
    | ok q' =>
      rw [hp] at hr
      obtain ⟨-, qv, e, h1, -⟩ := hr
      cases e
      exact ⟨rfl, kg, x, s, al, rfl, rfl, fun k c e => by subst e; cases evalRv_const_inv hg; rfl, q', hp,
        hqp.resolve_left fun e => by subst e; exact move_null hp, h1⟩

/-- The facts of a pointer that stay where it is stored in the object at the position
`k` (`Fact.keep`). -/
theorem PtOK.keep {m m' : Mem} {Γ : Scope} {env : Env} (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {j : Nat} {U : CType}
    {c c' : Bool} {s : Nat} {q : Pointer} {fs : List Fact} (h : PtOK ctx.dm ctx.tenv Θ N m env j U c s q fs)
    {id : AllocId} (hu : Upd id m m') (hn : N ≤ id) {k : Nat} {a : Ident × Pointer} (ha : env.reverse[k]? = some a)
    (hp : a.2.prov = .alloc id) (hvd : Valid ctx Θ N m env k q) (hc : c' = false → c = false) :
    PtOK ctx.dm ctx.tenv Θ N m' env k U c' s q (fs.filter (Fact.keep k)) := by
  refine ⟨h.size, h.lt, hvd.imp_right fun h => h.imp_left fun h => h.pres fun j hj =>
    Pres.of_eq (hu.same j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hn))), fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
  simp only [Fact.keep, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
  have h3 := ((h.facts f h1).upd hv hu hn ha hp h2.1).mono_ro hc
  cases f with
  | arr r k' b e =>
    obtain ⟨id, base, o, n, i, h4, h5⟩ := h3
    exact ⟨id, base, o, n, i, by simpa using h2.2, h5⟩
  | _ => exact h3

omit [PtrInv] in
theorem evalRv_ptrVar_eq (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {x : Ident} {p qv : Pointer}
    {id : AllocId} {m : Mem} (hl : (env ++ ctx.globals).lookup x = some p)
    (hcell : CellP ctx.dm m id p) (hP : HoldsP ctx.dm m id qv) (q : Quals) (t : CType) :
    evalRv ctx env 2 (.load (.pointer q t) (.var x)) m = .ok (.ptr qv, m) := by
  show (evalLv ctx env 1 (.var x) >>= fun p => act (loadVal ctx (.pointer q t) p)) m = _
  have h1 : evalLv ctx env 1 (.var x) m = .ok (p, m) := by
    show C.act (lookupVar ctx env x) m = _
    unfold C.act
    rw [lookupVar_ok hl m]
  rw [Machine.M_bind_apply, h1]
  show C.act (loadVal ctx (.pointer q t) p) m = _
  unfold C.act
  rw [loadVal_ptr hptr q t hcell hP]

/-- What holds after an expression of pointer type that may move one (`mvMove`). -/
def MovePost (ctx : Ctx Stmt) (funs : List FunDef) (Θ : Typing) (N : Nat) (env : Env) (m : Mem) (V : MV) (Δ : Scope)
    (v : Value) (m' : Mem) : Prop :=
  Good ctx funs Θ N m' Δ env ∧ Frame ctx.dm ctx.tenv Θ N m m' ∧
    ∃ qv, v = .ptr qv ∧ MVOK ctx Θ N m' Δ (env ++ ctx.globals) V qv

theorem mvMove_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env}
    (Γ : Scope) (e : Expr) : ∀ {V : MV} {Δ : Scope} {m : Mem}, mvMove ctx.dm ctx.tenv Γ e = some (V, Δ) →
      Good ctx funs Θ N m Γ env → ∀ fuel, OkM (evalRv ctx env fuel e m) (MovePost ctx funs Θ N env m V Δ) := by
  have base : ∀ {Γ : Scope} {e : Expr} {V : MV} {Δ : Scope} {m : Mem},
      (mvStill ctx.dm ctx.tenv Γ e).map (·, Γ) = some (V, Δ) → Good ctx funs Θ N m Γ env →
      ∀ fuel, OkM (evalRv ctx env fuel e m) (MovePost ctx funs Θ N env m V Δ) := by
    intro Γ e V Δ m h hg fuel
    rw [Option.map_eq_some_iff] at h
    obtain ⟨V', h, e⟩ := h
    cases e
    refine (mvStill_ok hpos hptr Γ e h hg.vars hg.mvs fuel).mono ?_
    rintro v m' ⟨rfl, qv, rfl, h1, -⟩
    exact ⟨hg, .refl _ _ _, qv, rfl, h1⟩
  fun_induction mvMove ctx.dm ctx.tenv Γ e with
  | case1 Γ c e Δ0 hΔ ih =>
    intro V Δ m h hg fuel
    obtain ⟨h1, -, h2⟩ := assume_ok hpos hptr hΔ hg.vars hg.mvs
    exact evalRv_assert hpos h2 (fun hm => ih h (hg.facts h1 hm)) fuel
  | case2 Γ c e hΔ => intro V Δ m h hg fuel; exact base h hg fuel
  | case3 Γ te post p g w k hk hf q U fs V0 hV hfs hl hc gs =>
    intro V Δ m h hg fuel
    obtain ⟨rfl, hi, hVq, hVU, hVs⟩ := hc
    cases h
    obtain ⟨id, px, h1, h2, h3, h4⟩ := hg.vars.at_name hf hk
    obtain ⟨q', U', id', qp, s, h5, h6, h7, h8⟩ := hg.mvs.pt k w p px fs h3 h2 hfs hi
    rw [hl] at h5; cases h5
    rw [h4.prov] at h6; cases h6
    obtain ⟨⟨hty, hcell, -⟩, -⟩ := (Slot.ptr_iffg hl).1 h4
    have hwty : w.ty = .pointer q te := by simp [Var.ty, hl]
    rw [hwty] at hV
    have hle := hg.mvs.own k w p px id h3 h2 (.inr (by rw [hfs]; simp)) h4.prov
    obtain ⟨al, hU, hs0, hsal, hal⟩ := h8.size
    have hmvp : isMvp (Θ id) = true := by rw [hty, Var.gty_mv hl (by rw [hfs]; simp)]; rfl
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalLv ctx env F (.var p) >>= fun a => evalRv ctx env F g >>= fun v =>
        act (loadPtr ctx te a) >>= fun old => act (ptrAssignAddVal ctx te post a old v)) m) _
      refine OkM.bind (evalLv_var h1 F m) ?_
      rintro _ _ ⟨e1, e2⟩
      rw [e1, e2]
      refine OkM.bind (still_sum hpos hg.vars hV (mvStill_ok hpos hptr Γ _ hV hg.vars hg.mvs)
        (evalRv_ptrVar_eq hptr h1 hcell h7 q te) h8.alloc F) ?_
      rintro _ _ ⟨e3, kx, x, s', al', rfl, hU', hxc, qv, hadd, ⟨ip, e1⟩, hq⟩
      rw [e3]
      rw [hU] at hU'; cases hU'
      have hld : loadPtr ctx te px m = .ok (qp, m) := by
        unfold loadPtr
        rw [Machine.Act_bind_apply, loadVal_ptr hptr {} te hcell h7]
        rfl
      refine OkM.eq_abind hld ?_
      obtain ⟨s2, hpt⟩ := hq.pt
      obtain ⟨al2, hU2, -⟩ := hpt.size
      rw [hVU, hU] at hU2; cases hU2
      obtain ⟨m2, hst, hcell2, hP2, hu⟩ := storeVal_ptr (ctx := ctx) (qv := qv) {} te hcell hpt.lt
      obtain ⟨k', w', px', id', q0, qx, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hq.src p hVs
      rw [hk] at g1; cases g1
      obtain ⟨rfl, rfl⟩ := same_ptr hptr g3 h2 g4 h4.prov g5 h7
      have hval : ptrAssignAddVal ctx te post px q0 (.int kx x) m =
          .ok (.ptr (if post = true then q0 else qv), m2) := by
        simp [ptrAssignAddVal, asInt, sizeAlignOf, hU, hadd, liftUB, bind, StateT.bind, Except.bind, get,
          getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, hst]
      have hpt2 : PtOK ctx.dm ctx.tenv Θ N m2 (env ++ ctx.globals) k te q.const s qv gs := by
        have := hpt.keep (c' := q.const) hg.vars hu hle h2 h4.prov g10 (by rw [hVq]; exact id)
        rwa [hVU] at this
      have hst0 : ∀ {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {fs : List Fact},
          (∀ f ∈ fs, FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) j U c s q f) →
          ∀ g ∈ fs.filter (fun f => !f.uses k), FactOK ctx.dm ctx.tenv Θ N m2 (env ++ ctx.globals) j U c s q g :=
        fun h => unrel_ok hg.vars hu hle h2 h4.prov h
      obtain ⟨hv2, hm2, -⟩ := hg.vars.move hg.mvs (h := Var.slid k te q.const fs g) hf hk hl (by rw [hfs]; rfl) h1 h4.prov
        hcell2 hP2 hu (fun j v qu U' s' q' hs hva ⟨al', hU'⟩ hhs f' hf' => by
          unfold Var.slid at hf'
          split at hf'
          · rename_i cc q'' U'' hva'
            rw [hva] at hva'; cases hva'
            split at hf'
            · rename_i hcond
              obtain ⟨rfl, hro, hpass⟩ := hcond
              rw [hU] at hU'; cases hU'
              obtain ⟨f0, hf0, hsh⟩ := List.mem_filterMap.1 hf'
              refine FactOK.shift hptr hg.vars hu hle h2 h4.prov (hhs f0 hf0) h7 hP2 (x := cc) ?_ ?_ hsh
              · have := Mem.move_addr hadd
                rwa [hxc _ _ rfl] at this
              · exact (passes_ok hpass h8.facts).mono_ro fun e => hro.resolve_left fun e' => by rw [e] at e'; cases e'
            · exact hst0 hhs f' hf'
          · exact hst0 hhs f' hf') hpt2
      have hfr : Frame ctx.dm ctx.tenv Θ N m m2 := by
        obtain ⟨a, ha, -, hkd⟩ := h4.alloc
        refine hu.frameMv hle (isMvp_isMv hmvp) (fun _ q1 hq1 => ⟨qv, hP2, ?_⟩) ⟨a, ha, hkd⟩
        cases HoldsP.unique hptr hq1 h7
        exact g9
      refine OkM.act (OkA.of_eq hval ⟨hg.frame hfr hv2 hm2, hfr, _, rfl, ?_⟩)
      have hso : SameObj Γ (((Γ.slide k te q.const fs g).setMv p fun _ => gs).assign p) :=
        ((SameObj.mapV _ _).trans (.setMv _ _ _)).trans (.assign _ _)
      have hfd : ∃ w2, (((Γ.slide k te q.const fs g).setMv p fun _ => gs).assign p).find p = some w2 ∧ w2.agg = w.agg ∧ w2.gty = w.gty := by
        have hk2 : (((Γ.slide k te q.const fs g).setMv p fun _ => gs).assign p).pos p = some k := (hso.1 p).trans hk
        obtain ⟨w2, h9⟩ : ∃ w2, (((Γ.slide k te q.const fs g).setMv p fun _ => gs).assign p).find p = some w2 := Scope.pos_find' hk2
        obtain ⟨w3, h10, h11, h12⟩ := hso.2 p w2 h9
        rw [hf] at h10; cases h10
        exact ⟨w2, h9, h11, h12⟩
      obtain ⟨w2, hf2, hag2, hgt2⟩ := hfd
      have hlen : k < (env ++ ctx.globals).length := by
        have := (List.getElem?_eq_some_iff.1 h2).1
        rwa [List.length_reverse] at this
      have e2 := (Mem.move_addr hadd).1.trans e1
      cases post with
      | false =>
        refine ⟨⟨s, hpt2.mono_j (Nat.le_of_lt hlen)⟩, fun _ e => ?_, fun y hy => ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at e
          rw [e] at e2; cases e2
        · cases hy
          exact ⟨k, w2, px, id', qv, q, (hso.1 p).trans hk, hf2, h2, h4.prov, hP2, hty.trans hgt2.symm, hag2.trans hl,
            fun h => h, rfl, hpt2.valid, fun _ => rfl⟩
      | true =>
        have hpt0 : PtOK ctx.dm ctx.tenv Θ N m2 (env ++ ctx.globals) k te q.const s q0 (fs.filter (Fact.keep k)) :=
          h8.keep hg.vars hu hle h2 h4.prov h8.valid id
        refine ⟨⟨s, hpt0.mono_j (Nat.le_of_lt hlen)⟩, fun _ e => ?_, fun y hy => ?_⟩
        · simp only [↓reduceIte] at e
          rw [e] at e1; cases e1
        · cases hy
          exact ⟨k, w2, px, id', qv, q, (hso.1 p).trans hk, hf2, h2, h4.prov, hP2, hty.trans hgt2.symm, hag2.trans hl,
            fun h => h, g9.symm, hpt0.valid, nofun⟩
  | case7 Γ e h1 h2 => intro V Δ m h hg fuel; exact base h hg fuel
  | _ => intro V Δ m h; cases h

/-- After an lvalue of the profile: the scope the check returned holds,
and the pointer designates the subobject the check found (`Sub`) of the
object the lvalue starts from (`RootPtr`: the aggregate the scope names,
or the object the pointer the scope names points to), at the offset the
check gives where it knows one. -/
abbrev LvPost (ctx : Ctx Stmt) (funs : List FunDef) (Θ : Typing) (n : Nat) (env : Env) (m : Mem)
    (pl : Place) (Γ' : Scope) (q : Pointer) (m' : Mem) : Prop :=
  Good ctx funs Θ n m' Γ' env ∧ Frame ctx.dm ctx.tenv Θ n m m' ∧
    ∃ q0 o w, Γ'.find pl.root = some w ∧ w.obj = some pl.ty ∧
      RootPtr ctx.dm ctx.tenv Θ n (env ++ ctx.globals) m' pl.root q0 ∧
      Sub ctx.dm ctx.tenv pl.ty o pl.sub ∧ q = ⟨q0.prov, q0.addr + o⟩ ∧
      ∀ c, pl.off = some c → o = c

/-- An element that a pointer that moves points to (`MV.elem`, §6.5.3.2p4). -/
theorem mvElem_ok (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m m0 : Mem} {Γ : Scope} {V : MV} {qv : Pointer} {r : Place}
    (hg : Good ctx funs Θ N m Γ env) (hfr : Frame ctx.dm ctx.tenv Θ N m0 m)
    (hq : MVOK ctx Θ N m Γ (env ++ ctx.globals) V qv) (h : V.elem ctx.dm ctx.tenv Γ = some r) :
    LvPost ctx funs Θ N env m0 r Γ qv m := by
  refine ⟨hg, hfr, ?_⟩
  obtain ⟨s, hpt⟩ := hq.pt
  obtain ⟨al, hU, hs0, -, -⟩ := hpt.size
  unfold MV.elem at h
  split at h
  · -- an element of an array
    rename_i r0 k b e hfind
    have hah := List.find?_some hfind
    obtain ⟨id, base, o, n, i, hlt, he, hty, hok, hne, ho, hsub, hS, rfl, hb, hn⟩ := hpt.facts _ (List.mem_of_find?_eq_some hfind)
    simp only [decide_eq_true_eq] at hah
    simp only [Fact.ahead] at hah
    split at h
    · rename_i w U' n' o' s' al' hf hsub' ho' hU'
      split at h <;> cases h
      rename_i hc
      obtain ⟨hpos', hobj, hnp⟩ := hc
      rw [hsub] at hsub'; cases hsub'
      rw [ho] at ho'; cases ho'
      rw [hU] at hU'; cases hU'
      obtain ⟨p, h1, h2⟩ := hg.vars.pos_lookup hpos'
      rw [he] at h2; cases h2
      refine ⟨⟨.alloc id, base⟩, o + i * s, w, hf, hobj, RootPtr.of_obj h1 (by rw [hty]; exact hok),
        Sub.elem hS hU (by omega), by simp only [Nat.add_assoc], fun c hc => ?_⟩
      split at hc <;> cases hc
      rename_i hbe
      rw [show i = b by omega]
    · cases h
  · -- an element a counted parameter points to
    rename_i x k c b e hfind
    have hah := List.find?_some hfind
    obtain ⟨p, id, q0, i, he, hp, ⟨qx, hty⟩, hP, rfl, hb, hn, -, hop⟩ := hpt.facts _ (List.mem_of_find?_eq_some hfind)
    simp only [decide_eq_true_eq] at hah
    simp only [Fact.ahead] at hah
    split at h
    · rename_i w hf
      split at h <;> cases h
      rename_i hc
      obtain ⟨hpos', hcnt, hmv, hptr', hobj, hout⟩ := hc
      obtain ⟨id', p', h1, h2, h3, h4⟩ := hg.vars.at_name hf hpos'
      rw [he] at h2; cases h2
      have := h4.prov; rw [hp] at this; cases this
      obtain ⟨q, U, hl⟩ := Var.isPtr_ty hptr'
      obtain ⟨hinit, hUU⟩ := Var.obj_ptr hl hobj hout
      rw [hUU] at hl
      obtain ⟨⟨h9, h10, -⟩, h11⟩ := (Slot.ptr_iffx hl hmv).1 h4
      obtain ⟨⟨qv', s', al', g1, g2, -, -, hF⟩, -⟩ := h11.2.1 c q V.U hmv hcnt hl hinit
      cases HoldsP.unique hptr hP g1
      rw [hU] at g2; cases g2
      have hro := h4.ro_ptr hl
      rw [hro] at hF
      have hty' : Θ id = .pointer q V.U := by rw [h9]; simp [Var.ty, hl]
      obtain ⟨idt, bs, o, hlt, ep, hS, hh⟩ := hF i (by omega)
      have hlen : id < m.allocs.length := hP.lt
      refine ⟨⟨q0.prov, q0.addr + i * s⟩, 0, w, hf, hobj, ⟨p, id, h1, hp, .inr ⟨by rw [hty']; exact okType_pointer _ _,
        hlen, q0, hP, .inr ⟨q, V.U, idt, bs, o, .inl ⟨hty', hop⟩, hlt, ?_, ep, hS, hh⟩⟩⟩, .root, rfl, fun c hc => by cases hc; rfl⟩
      exact congrArg Pointer.prov ep
    · cases h
  · -- what a pointer that moves points to
    rename_i f hna hnb hfind
    have hah := List.find?_some hfind
    have hff := hpt.facts _ (List.mem_of_find?_eq_some hfind)
    simp only [decide_eq_true_eq] at hah
    have hpe : Pointee ctx.dm ctx.tenv Θ N m V.U V.q.const qv := by
      have key : ∀ {K : Int}, Fwd ctx.dm ctx.tenv Θ N m V.U V.q.const s qv K → 0 < K →
          Pointee ctx.dm ctx.tenv Θ N m V.U V.q.const qv := fun h h0 => by simpa using h 0 (by simpa using h0)
      cases f with
      | arr r k b e => exact absurd rfl (hna r k b e)
      | base x k c b e => exact absurd rfl (hnb x k c b e)
      | upto x k e z =>
        obtain ⟨p, id, qx, i, -, -, -, -, -, h6, h7, -⟩ := hff
        simp only [Fact.ahead] at hah
        exact key h7 (by omega)
      | own e =>
        simp only [Fact.ahead] at hah
        exact key hff (by omega)
      | lin x k i t d e =>
        obtain ⟨-, vn, vi, -, -, h3, h4⟩ := hff
        simp only [Fact.ahead] at hah
        exact key h4 (by omega)
    split at h
    · rename_i p hsrc
      split at h
      · rename_i w hf
        split at h <;> cases h
        rename_i hc
        obtain ⟨hmv, hro, hobj⟩ := hc
        obtain ⟨k, w', px, id, q0, qx, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hq.src p hsrc
        rw [hf] at g2; cases g2
        obtain ⟨id', p', h1, h2, h3, h4⟩ := hg.vars.at_name hf g1
        rw [g3] at h2; cases h2
        have := h4.prov; rw [g4] at this; cases this
        have hro' := h4.ro_ptr g7
        have hty' : Θ id = mvTy (.pointer qx V.U) := by
          rw [g6]; exact Var.gty_mv g7 (fun e => by rw [e] at hmv; cases hmv)
        obtain ⟨idt, bs, o, hlt, rfl, hS, hh⟩ := hpe
        refine ⟨_, 0, w, hf, hobj, ⟨px, id, h1, g4, .inr ⟨by rw [hty']; exact okType_mvTy _, g5.lt, q0, g5,
          .inr ⟨qx, V.U, idt, bs, o, .inr hty', hlt, g9.symm, rfl, hS, ?_⟩⟩⟩, .root, rfl, fun c hc => by cases hc; rfl⟩
        rwa [← hro', hro]
      · cases h
    · cases h
  · cases h

/-- `*e` for a pointer that moves (`mvLv`). -/
theorem mvLv_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ Δ : Scope}
    {e : Expr} {r : Place} (hg : Good ctx funs Θ N m Γ env) (h : mvLv ctx.dm ctx.tenv Γ e = .ok (r, Δ)) (fuel : Nat) :
    OkM (evalLv ctx env fuel e m) (LvPost ctx funs Θ N env m r Δ) := by
  unfold mvLv at h
  split at h
  · rename_i e
    split at h
    · rename_i V Δ' hV
      split at h
      · rename_i r' hr
        cases h
        cases fuel with
        | zero => exact OkM.fuel
        | succ F =>
          show OkM ((evalRv ctx env F e >>= fun v => act (asPtr v)) m) _
          refine OkM.bind (mvMove_ok hpos hptr Γ e hV hg F) ?_
          rintro _ m' ⟨hg', hfr, qv, rfl, hq⟩
          exact OkM.act (OkA.of_eq (asPtr_ptr qv _) (mvElem_ok hptr hg' hfr hq hr))
      · cases h
    · cases h
  · cases h

/-- A comparison of pointers that move, or of one and a null pointer (`mvCmp`). -/
theorem mvCmp_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    {op : DataModel.CmpOp} {a b : Expr} (hg : Good ctx funs Θ N m Γ env)
    (h : mvCmp ctx.dm ctx.tenv Γ op a b = true) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.ptrCmp op a b) m) (fun v m' => (∃ x, v = .int .int x) ∧ m' = m) := by
  have still : ∀ {e : Expr} {V : MV}, mvStill ctx.dm ctx.tenv Γ e = some V → StillOK ctx Θ N m Γ env e V :=
    fun h => mvStill_ok hpos hptr Γ _ h hg.vars hg.mvs
  have live : ∀ {e : Expr} {V : MV}, mvStill ctx.dm ctx.tenv Γ e = some V → ∀ fuel, OkM (evalRv ctx env fuel e m)
      (fun v m' => m' = m ∧ ∃ q, v = .ptr q ∧ LiveP m q) := fun h fuel => (still h fuel).mono <| by
    rintro v m' ⟨rfl, q, rfl, hq, -⟩
    obtain ⟨s, hpt⟩ := hq.pt
    exact ⟨rfl, q, rfl, Valid.live hg.vars hpt.valid⟩
  have null : ∀ t fuel, OkM (evalRv ctx env fuel (.nullPtr t) m) (fun v m' => m' = m ∧ ∃ q, v = .ptr q ∧ LiveP m q) :=
    fun t fuel => (evalRv_nullPtr t fuel m).mono <| by
      rintro v m' ⟨rfl, rfl⟩
      exact ⟨rfl, _, rfl, LiveP.null _⟩
  have eqs : (op = .eq ∨ op = .ne) →
      (∀ fuel, OkM (evalRv ctx env fuel a m) (fun v m' => m' = m ∧ ∃ q, v = .ptr q ∧ LiveP m q)) →
      (∀ fuel, OkM (evalRv ctx env fuel b m) (fun v m' => m' = m ∧ ∃ q, v = .ptr q ∧ LiveP m q)) →
      OkM (evalRv ctx env fuel (.ptrCmp op a b) m) (fun v m' => (∃ x, v = .int .int x) ∧ m' = m) := by
    intro hop ha hb
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalRv ctx env F a >>= fun v1 => act (asPtr v1) >>= fun p =>
        evalRv ctx env F b >>= fun v2 => act (ptrCmpVal op p v2)) m) _
      refine OkM.bind (ha F) ?_
      rintro _ _ ⟨e1, p, rfl, hp⟩
      rw [e1]
      refine OkM.eq_abind (asPtr_ptr p _) ?_
      refine OkM.bind (hb F) ?_
      rintro _ _ ⟨e2, q, rfl, hq⟩
      rw [e2]
      exact (ptrCmp_live hop hp hq).mono fun v m' ⟨⟨b, h1⟩, h2⟩ => ⟨⟨_, h1⟩, h2⟩
  have rel : ∀ {A B : MV}, mvStill ctx.dm ctx.tenv Γ a = some A → mvStill ctx.dm ctx.tenv Γ b = some B →
      (sameArr Γ b A B || sameArr Γ a B A) = true →
      OkM (evalRv ctx env fuel (.ptrCmp op a b) m) (fun v m' => (∃ x, v = .int .int x) ∧ m' = m) := by
    intro A B hA hB h
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalRv ctx env F a >>= fun v1 => act (asPtr v1) >>= fun p =>
        evalRv ctx env F b >>= fun v2 => act (ptrCmpVal op p v2)) m) _
      refine OkM.bind (still hA F) ?_
      rintro _ _ ⟨e1, p, rfl, hp, hop⟩
      rw [e1]
      refine OkM.eq_abind (asPtr_ptr p _) ?_
      refine OkM.bind (still hB F) ?_
      rintro _ _ ⟨e2, q, rfl, hq, hoq⟩
      rw [e2]
      have hr : Near m p q := by
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact sameArr_room hptr hg.vars hp hq hoq h
        · exact (sameArr_room hptr hg.vars hq hp hop h).symm
      exact OkM.act (OkA.of_eq (hr.ptrCmpVal op) ⟨⟨_, rfl⟩, rfl⟩)
  unfold mvCmp at h
  split at h
  · exact eqs (.inl rfl) (live (by assumption)) (live (by assumption))
  · exact eqs (.inr rfl) (live (by assumption)) (live (by assumption))
  · exact eqs (.inl rfl) (live (by assumption)) (null _)
  · exact eqs (.inr rfl) (live (by assumption)) (null _)
  · exact eqs (.inl rfl) (null _) (live (by assumption))
  · exact eqs (.inr rfl) (null _) (live (by assumption))
  · cases h
  · cases h
  · exact rel (by assumption) (by assumption) h
  · cases h

omit [PtrInv] in
theorem Fact.exact_ok {f : Fact} {r : Place} {k i : Nat} (h : f.exact = some (r, k, i)) :
    ∃ U n e, f = .arr r k i e ∧ r.sub = .array U n ∧ i + e = n := by
  unfold Fact.exact at h
  split at h
  · split at h
    · rename_i U n hs
      split at h <;> cases h
      rename_i he
      exact ⟨U, n, _, rfl, hs, he⟩
    · cases h
  · cases h

omit [PtrInv] in
theorem cmpBool_scale {op : DataModel.CmpOp} {c i j s : Nat} (hs : 0 < s) :
    DataModel.cmpBool op ((c + i * s : Nat) : Int) ((c + j * s : Nat) : Int) = DataModel.cmpBool op i j := by
  have lt : ∀ {i j : Nat}, i * s < j * s ↔ i < j := fun {i j} => Nat.mul_lt_mul_right hs
  have h1 := @lt i j
  have h2 := @lt j i
  cases op <;> simp only [DataModel.cmpBool, decide_eq_decide] <;> omega

/-- A comparison of two pointers whose places in an array the check knows (`mvKnow`) has the
value it gives (§6.5.8p5, §6.5.9p6). -/
theorem known_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    {c : Expr} {d : Bool} (hg : Good ctx funs Θ N m Γ env)
    (h : Γ.known ctx.dm ctx.tenv c = some d) (fuel : Nat) :
    OkM (evalRv ctx env fuel c m) (fun v m' => v = .int .int (if d = true then 1 else 0) ∧ m' = m) := by
  unfold Scope.known at h
  split at h
  case h_2 => cases h
  rename_i op a b
  unfold mvKnow at h
  split at h
  case h_2 => cases h
  rename_i A B hA hB
  obtain ⟨f, hf, h1⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨g, hgm, h2⟩ := List.exists_of_findSome?_eq_some h1
  clear h h1
  split at h2
  case h_2 => cases h2
  rename_i r k i r' k' j hfe hge
  split at h2 <;> cases h2
  rename_i hrk
  obtain ⟨rfl, rfl⟩ := hrk
  obtain ⟨U1, n, e, rfl, hsub, hin⟩ := Fact.exact_ok hfe
  obtain ⟨U2, n', e', rfl, hsub', hin'⟩ := Fact.exact_ok hge
  rw [hsub] at hsub'
  cases hsub'
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F a >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F b >>= fun v2 => act (ptrCmpVal op p v2)) m) _
    refine OkM.bind (mvStill_ok hpos hptr Γ _ hA hg.vars hg.mvs F) ?_
    rintro _ _ ⟨e1, p, rfl, hp, -⟩
    rw [e1]
    refine OkM.eq_abind (asPtr_ptr p _) ?_
    refine OkM.bind (mvStill_ok hpos hptr Γ _ hB hg.vars hg.mvs F) ?_
    rintro _ _ ⟨e2, q, rfl, hq, hoq⟩
    rw [e2]
    have hr : Near m p q := sameArr_room hptr hg.vars hp hq hoq (by
      unfold sameArr
      rw [Bool.or_eq_true]
      left
      exact List.any_eq_true.2 ⟨_, hf, List.any_eq_true.2 ⟨_, hgm, by simp [Fact.sameArray]⟩⟩)
    obtain ⟨s, hs⟩ := hp.pt
    obtain ⟨s', hs'⟩ := hq.pt
    obtain ⟨al, hU, h0, -, -⟩ := hs.size
    obtain ⟨al', hU', -, -, -⟩ := hs'.size
    obtain ⟨id, base, o, N1, i1, -, he, -, -, -, ho, hs1, -, rfl, hb, hn⟩ := hs.facts _ hf
    obtain ⟨id', base', o', N2, i2, -, he', -, -, -, ho', hs2, -, rfl, hb', hn'⟩ := hs'.facts _ hgm
    rw [he] at he'; cases he'
    rw [ho] at ho'; cases ho'
    rw [hsub] at hs1 hs2
    simp only [CType.array.injEq] at hs1 hs2
    obtain ⟨hu1, rfl⟩ := hs1
    obtain ⟨hu2, rfl⟩ := hs2
    rw [← hu1] at hU
    rw [← hu2, hU] at hU'
    cases hU'
    obtain rfl : i1 = i := by omega
    obtain rfl : i2 = j := by omega
    refine OkM.act (OkA.of_eq (hr.ptrCmpVal op) ⟨?_, rfl⟩)
    simp only [DataModel.cmp, cmpBool_scale h0]

/-! ### Differences -/

omit [PtrInv] in
theorem inRange_mid {dm : DataModel} {k : IntKind} {a x b : Int} (ha : dm.inRange k a) (hb : dm.inRange k b)
    (h1 : a ≤ x) (h2 : x ≤ b) : dm.inRange k x := by
  unfold DataModel.inRange at *
  omega

omit [PtrInv] in
/-- A distance that is at most as large as a value of `ptrdiff_t` can say. -/
theorem inRange_long {dm : DataModel} {x : Int} (h1 : -dm.maxValue .long ≤ x) (h2 : x ≤ dm.maxValue .long) :
    dm.inRange .long x := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, show dm.isSigned .long = true from rfl,
    ↓reduceIte] at *
  omega

omit [PtrInv] in
/-- An object of the profile that is not an integer object is small (`smallTy`). -/
theorem smallTy_le {T : CType} {S A : Nat} (h : smallTy ctx.dm ctx.tenv T = true) (hi : ∀ k, T ≠ .int k)
    (hS : sizeAlign ctx.dm ctx.tenv T = some (S, A)) : (S : Int) ≤ ctx.dm.maxValue .long := by
  unfold smallTy at h
  split at h
  · rename_i k; exact absurd rfl (hi k)
  · rw [hS] at h; simpa [small] using h

/-- Elements that lie one after the other are in one object, which is small. -/
theorem Fwd.small {m : Mem} {U : CType} {c : Bool} {s al : Nat} {q : Pointer} {K : Int}
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) (h : Fwd ctx.dm ctx.tenv Θ N m U c s q K)
    (hs : (s : Int) ≤ ctx.dm.maxValue .long) {j : Nat} (hj : j = 0 ∨ (j : Int) ≤ K) :
    ((j * s : Nat) : Int) ≤ ctx.dm.maxValue .long := by
  cases j with
  | zero => simp only [Nat.zero_mul]; omega
  | succ j =>
    obtain ⟨id0, b0, o0, -, e0, hs0, hh0⟩ := h 0 (by omega)
    obtain ⟨id1, b1, o1, -, e1, hs1, hh1⟩ := h j (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at e0
    simp only [Pointer.mk.injEq] at e0 e1
    obtain ⟨e2, e3⟩ := e0
    obtain ⟨e4, e5⟩ := e1
    rw [e2] at e4
    cases e4
    have hw := hh0.wf
    obtain ⟨a, S, A, h1, h2, -, -, -, -, h3, -, -, -, ⟨-, hsm⟩, -⟩ := hh0
    obtain ⟨a', S', A', h1', h2', -⟩ := hh1
    rw [h1] at h1'; cases h1'
    cases h2; cases h2'
    obtain ⟨-, s0, a0, hU0, hle, -, -⟩ := hs1.bounds hw h3
    rw [hU] at hU0; cases hU0
    by_cases hi : ∃ k, Θ id0 = .int k
    · obtain ⟨k, hi⟩ := hi
      rw [hi] at hs0 hs1 h3
      obtain ⟨rfl, -⟩ := hs0.int_inv rfl
      obtain ⟨rfl, rfl⟩ := hs1.int_inv rfl
      rw [hU] at h3; cases h3
      have : j * s = 0 := by omega
      rw [Nat.add_mul]; omega
    · have := smallTy_le hsm (fun k e => hi ⟨k, e⟩) h3
      have : (j + 1) * s = j * s + s := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-- How far apart two pointers are that the check knows to be in one array (`sameArr`). -/
theorem sameArr_dist (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {eb : Expr} {A B : MV} {qa qb : Pointer}
    (hA : MVOK ctx Θ N m Γ env A qa) (hB : MVOK ctx Θ N m Γ env B qb)
    (hoB : OffOK ctx m Γ env eb B qb) (h : sameArr Γ eb A B = true) {s al : Nat}
    (hU : sizeAlign ctx.dm ctx.tenv A.U = some (s, al)) (hUU : A.U = B.U) (hs1 : (s : Int) ≤ ctx.dm.maxValue .long) :
    ∃ d : Int, (qb.addr : Int) = qa.addr + d * s ∧ -ctx.dm.maxValue .long ≤ d * s ∧ d * s ≤ ctx.dm.maxValue .long := by
  obtain ⟨s0, hs⟩ := hA.pt
  obtain ⟨s', hs'⟩ := hB.pt
  obtain ⟨al0, hU0, h0, -, -⟩ := hs.size
  obtain ⟨al', hU', -, -, -⟩ := hs'.size
  rw [hU] at hU0; cases hU0
  rw [← hUU, hU] at hU'; cases hU'
  have two : ∀ {i i' M : Nat}, i ≤ M → i' ≤ M → ((M * s : Nat) : Int) ≤ ctx.dm.maxValue .long →
      -ctx.dm.maxValue .long ≤ ((i' : Int) - i) * s ∧ ((i' : Int) - i) * s ≤ ctx.dm.maxValue .long := by
    intro i i' M h1 h2 h3
    have h4 : i * s ≤ M * s := Nat.mul_le_mul_right s h1
    have h5 : i' * s ≤ M * s := Nat.mul_le_mul_right s h2
    rw [Int.sub_mul, ← Int.natCast_mul, ← Int.natCast_mul]
    omega
  unfold sameArr at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨f, hf, g, hg, hfg, hnn⟩ := h
    have h1 := hs.facts f hf
    have h2 := hs'.facts g hg
    unfold Fact.sameArray at hfg
    split at hfg
    · rename_i r k b e r' k' b' e'
      simp only [decide_eq_true_eq] at hfg
      obtain ⟨rfl, rfl⟩ := hfg
      obtain ⟨id, base, o, n, i, -, he, hty, hok, hne, ho, hsub, hS, rfl, hb, hn⟩ := h1
      obtain ⟨id', base', o', n', i', -, he', -, -, -, ho', hsub', -, rfl, hb', hn'⟩ := h2
      rw [he] at he'; cases he'
      rw [ho] at ho'; cases ho'
      rw [hsub] at hsub'
      simp only [CType.array.injEq] at hsub'
      obtain ⟨-, rfl⟩ := hsub'
      obtain ⟨b0, ro, hh⟩ := hv.obj_at he (by rw [hty]; exact hok) (by rw [hty]; exact hne)
      rw [hty] at hh
      have hw := hh.wf
      obtain ⟨a, S, A', -, -, -, -, -, -, hS', -, -, -, ⟨-, hsm⟩, -⟩ := hh
      obtain ⟨hwa, s0, a0, hU0, hle0, -, -⟩ := hS.bounds hw hS'
      have hn0 : 0 < n := by cases hwa with | arr _ _ h _ => exact h
      rw [sizeAlign_array hU hn0] at hU0
      cases hU0
      have hsm := smallTy_le hsm (fun k e => hS.arr_ne_int k e) hS'
      refine ⟨(i' : Int) - i, ?_, two (M := n) (by omega) (by omega) (by omega)⟩
      rw [Int.sub_mul]
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    · rename_i x k c b e x' k' c' b' e'
      simp only [decide_eq_true_eq] at hfg
      obtain ⟨rfl, rfl, rfl⟩ := hfg
      obtain ⟨p, id, q0, i, h3, h4, ⟨qx, h5⟩, h6, rfl, hb, hn, hF, -⟩ := h1
      obtain ⟨p', id', q0', i', h3', h4', ⟨qx', h5'⟩, h6', rfl, hb', hn', -, -⟩ := h2
      obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h3' h4 h4' h6 h6'
      refine ⟨(i' : Int) - i, ?_, two (M := max i i') (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        (hF.small hU hs1 (by omega))⟩
      rw [Int.sub_mul]
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    · cases hfg
  · split at h
    · rename_i y hoff
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hnn, f, hf, h⟩ := h
      split at h
      · rename_i x k e
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, hk⟩ := h
        obtain ⟨p, id, qx, i, h3, h4, -, h6, hqx, he, hF, -⟩ := hs.facts _ hf
        obtain ⟨k', w, px, id', q0, s0, al0, qy, h7, -, h8, h9, h10, -, -, rfl⟩ := hoB _ _ hoff
        rw [hk] at h7
        cases h7
        obtain ⟨rfl, rfl⟩ := same_ptr hptr h3 h8 h4 h9 h6 h10
        rw [show ((0 : Nat) : Int) = 0 from rfl, Pointer.shift_zero]
        rw [hqx]
        have := two (i := 0) (i' := i) (M := i) (Nat.zero_le _) (Nat.le_refl _) (hF.small hU hs1 (.inr (Int.le_refl _)))
        simp only [Int.natCast_zero, Int.sub_zero] at this
        exact ⟨i, by simp only [Int.natCast_add, Int.natCast_mul], this⟩
      · cases h
    · cases h

/-- The difference of two pointers that are known to be elements of one array, or one past
its last (`mvDiff`, §6.5.6p9). -/
theorem mvDiff_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    {te : CType} {a b : Expr} (hg : Good ctx funs Θ N m Γ env)
    (h : mvDiff ctx.dm ctx.tenv Γ te a b = true) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.ptrDiff te a b) m) (fun v m' => (∃ x, v = .int .long x) ∧ m' = m) := by
  unfold mvDiff at h
  split at h
  case h_2 => cases h
  rename_i A B hA hB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hAU, hBU⟩, hsa⟩, hsm⟩ := h
  split at hsm
  case h_2 => cases hsm
  rename_i s al hU
  have hs1 : (s : Int) ≤ ctx.dm.maxValue .long := by simpa [small] using hsm
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
    show OkM ((evalRv ctx env F a >>= fun v1 => act (asPtr v1) >>= fun p =>
      evalRv ctx env F b >>= fun v2 => act (ptrDiffVal ctx te p v2)) m) _
    refine OkM.bind (mvStill_ok hpos hptr Γ a hA hg.vars hg.mvs F) ?_
    rintro _ _ ⟨e1, p, rfl, hp, hop⟩
    rw [e1]
    refine OkM.eq_abind (asPtr_ptr p _) ?_
    refine OkM.bind (mvStill_ok hpos hptr Γ b hB hg.vars hg.mvs F) ?_
    rintro _ _ ⟨e2, q, rfl, hq, hoq⟩
    rw [e2]
    have h0 : 0 < s := by
      obtain ⟨s', hs'⟩ := hp.pt
      obtain ⟨al', hU', h0, -⟩ := hs'.size
      rw [hAU, hU] at hU'; cases hU'; exact h0
    -- they are elements of one array
    obtain ⟨hnear, d, hd, hd1, hd2⟩ : Near m p q ∧ ∃ d : Int, (p.addr : Int) - q.addr = d * s ∧
        -ctx.dm.maxValue .long ≤ d * s ∧ d * s ≤ ctx.dm.maxValue .long := by
      rcases hsa with h | h
      · obtain ⟨d, h1, h2, h3⟩ := sameArr_dist hptr hg.vars hp hq hoq h (by rw [hAU]; exact hU) (hAU.trans hBU.symm) hs1
        refine ⟨sameArr_room hptr hg.vars hp hq hoq h, -d, ?_⟩
        rw [Int.neg_mul]; omega
      · obtain ⟨d, h1, h2, h3⟩ := sameArr_dist hptr hg.vars hq hp hop h (by rw [hBU]; exact hU) (hBU.trans hAU.symm) hs1
        exact ⟨(sameArr_room hptr hg.vars hq hp hop h).symm, d, by omega, h2, h3⟩
    have hr1 : ctx.dm.inRange .long ((p.addr : Int) - q.addr) := inRange_long (by omega) (by omega)
    have hr2 : ctx.dm.inRange .long (s : Int) := inRange_long (by omega) hs1
    have hs2 : (s : Int) ≠ 0 := by omega
    have hdm : ((p.addr : Int) - q.addr) % s = 0 := by rw [hd]; exact Int.mul_emod_left _ _
    have hdv : ((p.addr : Int) - q.addr) / s = d := by rw [hd]; exact Int.mul_ediv_cancel _ hs2
    have hr3 : ctx.dm.inRange .long d := by
      have key : ∀ x : Int, 0 ≤ x → x ≤ x * s := fun x hx => by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ s by omega) hx
        omega
      by_cases hd0 : 0 ≤ d
      · have := key d hd0
        exact inRange_long (by omega) (by omega)
      · have := key (-d) (by omega)
        rw [Int.neg_mul] at this
        exact inRange_long (by omega) (by omega)
    obtain ⟨id2, a2, g2, g3⟩ := hnear.objectOf
    have hdiff : m.ptrDiff p q s = .ok d := by
      have : s ≠ 0 := by omega
      simp [Mem.ptrDiff, g2, g3, bind, Except.bind, pure, Except.pure, this, hdm, hdv]
    refine OkM.act (OkA.of_eq (a := .int .long d) ?_ ⟨⟨_, rfl⟩, rfl⟩)
    have hdiff := Mem.dist_of hdiff
    simp [ptrDiffVal, asPtr, sizeAlignOf, hU, hr1, hr2, hr3, hdiff, liftUB, bind, StateT.bind, Except.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-! ### Assigning a pointer that moves -/

/-- An index that is checked against a count is one of the elements a fact says there are. -/
theorem linOff_fwd (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {m m' : Mem} {Γ : Scope}
    (hv : Vars ctx.dm ctx.tenv Θ N m Γ (env ++ ctx.globals)) {g : Expr} {c : Ident} {kc : IntKind} {st : Bool}
    (hcg : cguard ctx.dm g = some (c, kc, st)) {fuel : Nat} {k : IntKind} {y : Int} (hm' : m' = m)
    (he : evalRv ctx env fuel g m = .ok (.int k y, m')) {j : Nat} {U : CType} {ro : Bool} {s : Nat} {q : Pointer}
    {fs : List Fact} (hfs : ∀ f ∈ fs, FactOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) j U ro s q f)
    (h : (fs.findSome? (Fact.linOff ctx.dm Γ c kc)).isSome = true) :
    ∃ K, Fwd ctx.dm ctx.tenv Θ N m U ro s q K ∧ 0 ≤ y ∧ y ≤ K := by
  obtain ⟨d, hoff⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f0, hf0, hoff⟩ := List.exists_of_findSome?_eq_some hoff
  obtain ⟨kn, e0, rfl, hkn, hd0, hds⟩ := linOff_ok hoff
  obtain ⟨hb, vn, vi, h1, h2, h3, hF⟩ := hfs _ hf0
  dsimp only at h2
  subst h2
  rw [Int.sub_zero] at hF
  have hin := h1.inRange hpos
  obtain ⟨k2, y', e2, h0, h4⟩ := cguard_inv hpos hcg he
  cases e2
  subst hm'
  obtain ⟨pn, idn, g1, g2, g3, ⟨a, g4, g5⟩, g6⟩ := h1
  obtain ⟨pn', g7, g8⟩ := hv.pos_lookup hkn
  rw [g1] at g8; cases g8
  have := h4 pn vn (lookupVar_ok g7 _) (loadVal_dec g6 g4 g5) hin
  refine ⟨_, hF, h0, ?_⟩
  rcases hds with rfl | hds
  · rw [Int.add_zero, linVal_in (width_pos (hpos _)) hin]; split at this <;> omega
  · simp only [linVal, hds, ↓reduceIte]; split at this <;> omega

/-- `p + g` for a pointer that moves `p` (`mvFar`): the sum is `i` elements after the
pointer `p` holds, `i` is at least the number `c`, and there are elements between the two. -/
def FarOK (ctx : Ctx Stmt) (Θ : Typing) (N : Nat) (m : Mem) (Γ : Scope) (env : Env) (p : Ident) (c : Nat × Bool)
    (qv : Pointer) : Prop :=
  ∃ qp kp px id w qx U s al i, Γ.pos p = some kp ∧ Γ.find p = some w ∧ w.agg = some (.pointer qx U) ∧
    w.mv.isSome = true ∧ env.reverse[kp]? = some (p, px) ∧ px.prov = .alloc id ∧ HoldsP ctx.dm m id qp ∧
    sizeAlign ctx.dm ctx.tenv U = some (s, al) ∧ qv = ⟨qp.prov, qp.addr + i * s⟩ ∧ c.1 ≤ i ∧
    Fwd ctx.dm ctx.tenv Θ N m U qx.const s qp i ∧ (c.2 = true → qp ≠ Pointer.null)

theorem mvFarAdd_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hg : Good ctx funs Θ N m Γ env) (e : Expr) : ∀ {p : Ident} {c : Nat × Bool}, mvFarAdd ctx.dm ctx.tenv Γ e = some (p, c) →
      ∀ fuel, OkM (evalRv ctx env fuel e m) (fun v m' => m' = m ∧ ∃ qv, v = .ptr qv ∧
        FarOK ctx Θ N m Γ (env ++ ctx.globals) p c qv) := by
  have still : ∀ {e : Expr} {V : MV}, mvStill ctx.dm ctx.tenv Γ e = some V → StillOK ctx Θ N m Γ env e V :=
    fun h => mvStill_ok hpos hptr Γ _ h hg.vars hg.mvs
  have add : ∀ {te : CType} {e g : Expr} {V : MV} {p : Ident} {w : Var} {c : Nat}, mvStill ctx.dm ctx.tenv Γ e = some V →
      V.src = some p → Γ.find p = some w → V.ex = true → V.nn = true → w.mv.isSome = true →
      w.agg = some (.pointer V.q V.U) → te = V.U →
      (∀ s q, PtOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length V.U V.q.const s q V.facts →
        ∀ fuel, OkM (evalRv ctx env fuel g m) (fun v m' => m' = m ∧ ∃ k y K, v = .int k y ∧
          Fwd ctx.dm ctx.tenv Θ N m V.U V.q.const s q K ∧ (c : Int) ≤ y ∧ y ≤ K)) →
      ∀ fuel, OkM (evalRv ctx env fuel (.ptrAdd te e g) m) (fun v m' => m' = m ∧ ∃ qv, v = .ptr qv ∧
        FarOK ctx Θ N m Γ (env ++ ctx.globals) p (c, true) qv) := by
    intro te e g V p w c hV hsrc hf hex hnn hmv hl hte hgv fuel
    subst hte
    cases fuel with
    | zero => exact OkM.fuel
    | succ F =>
      show OkM ((evalRv ctx env F e >>= fun v1 => act (asPtr v1) >>= fun p =>
        evalRv ctx env F g >>= fun v2 => act (ptrAddVal ctx V.U p v2)) m) _
      refine OkM.bind (still hV F) ?_
      rintro _ _ ⟨e1, qp, rfl, hq, -⟩
      rw [e1]
      refine OkM.eq_abind (asPtr_ptr qp _) ?_
      obtain ⟨s, hpt⟩ := hq.pt
      obtain ⟨al, hU, -, -, -⟩ := hpt.size
      refine OkM.bind (hgv s qp hpt F) ?_
      rintro _ _ ⟨e2, k, y, K, rfl, hK, h1, h2⟩
      rw [e2]
      obtain ⟨i, rfl⟩ : ∃ i : Nat, y = i := ⟨y.toNat, by omega⟩
      obtain ⟨hr, ha⟩ := Fwd.room_to hg.vars hU hK hpt.valid (hq.nn hnn) h2
      obtain ⟨kp, w', px, id, q0, qx, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hq.src p hsrc
      obtain rfl := g11 hex
      exact OkM.act (OkA.of_eq (hr.ptrAddVal hU ha k) ⟨rfl, _, rfl, qp, kp, px, id, w, V.q, V.U, s, al, i, g1, hf, hl, hmv,
        g3, g4, g5, hU, Pointer.shift_nat _ _ _, by dsimp only; omega, hK.mono h2, fun _ => hq.nn hnn⟩)
  intro p c h fuel
  unfold mvFarAdd at h
  split at h
  case h_3 => cases h
  · -- the pointer itself
    rename_i q0 U0 p0
    split at h
    case h_2 => cases h
    rename_i w V hf hV
    split at h <;> cases h
    rename_i hc
    obtain ⟨hsrc, hmv, hall⟩ := hc
    refine (OkM.and_ok (still hV fuel) fun v m' he => he).mono ?_
    rintro v m' ⟨⟨rfl, qv, rfl, hq, -⟩, -⟩
    obtain ⟨s, hpt⟩ := hq.pt
    obtain ⟨al, hU, -, -, -⟩ := hpt.size
    obtain ⟨kp, w', px, id, q1, qx, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hq.src _ hsrc
    rw [hf] at g2; cases g2
    have hex : V.ex = true := by
      simp only [mvStill] at hV
      repeat' split at hV
      all_goals first | (cases hV; rfl) | (cases hV; done)
    obtain rfl := g11 hex
    exact ⟨rfl, qv, rfl, qv, kp, px, id, w, qx, V.U, s, al, 0, g1, hf, g7, hmv, g3, g4, g5, hU, by simp, Nat.le_refl _,
      fun i hi => by omega, hq.nn⟩
  rename_i te e g
  split at h
  case h_2 => cases h
  rename_i V hV
  split at h
  case h_2 => cases h
  rename_i p0 hsrc
  split at h
  case h_2 => cases h
  rename_i w hf
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨hte, hst, hex, hnn, hmv, hl, hall⟩ := hc
  obtain ⟨kg, hkg⟩ := Option.isSome_iff_exists.1 hst
  have hfwd : ∀ {s q}, PtOK ctx.dm ctx.tenv Θ N m (env ++ ctx.globals) (env ++ ctx.globals).length V.U V.q.const s q V.facts →
      ∀ {x : Int}, (V.facts.any fun f => decide (x ≤ f.ahead)) = true → ∃ K : Int, Fwd ctx.dm ctx.tenv Θ N m V.U V.q.const s q K ∧ x ≤ K := by
    intro s q hpt x h
    obtain ⟨f, hfm, h⟩ := List.any_eq_true.1 h
    exact ⟨_, FactOK.fwd (List.all_eq_true.1 hall f hfm) (hpt.facts f hfm), by simpa using h⟩
  split at h
  · rename_i k0 c0
    split at h <;> cases h
    rename_i hc
    obtain ⟨h0, hc⟩ := hc
    refine add hV hsrc hf hex hnn hmv hl hte (fun s q hpt fuel => ?_) fuel
    obtain ⟨K, hK, hle⟩ := hfwd hpt (x := (c0.toNat : Int)) (by rw [Int.toNat_of_nonneg h0]; simpa [Int.toNat_le] using hc)
    refine (OkM.and_ok (stillInt_ok hpos hg.vars _ hkg fuel) fun v m' he => evalRv_const_inv he).mono ?_
    rintro v m' ⟨⟨rfl, x, rfl⟩, e⟩
    cases e
    exact ⟨rfl, _, _, K, rfl, hK, by omega, by omega⟩
  · split at h
    · rename_i ub hub
      split at h <;> cases h
      rename_i hc
      refine add hV hsrc hf hex hnn hmv hl hte (fun s q hpt fuel => ?_) fuel
      obtain ⟨K, hK, hle⟩ := hfwd hpt hc
      refine (OkM.and_ok (stillInt_ok hpos hg.vars _ hkg fuel) fun v m' he => guard_bound hub he).mono ?_
      rintro v m' ⟨⟨rfl, x, rfl⟩, k, x', e, h1, h2⟩
      cases e
      exact ⟨rfl, _, _, K, rfl, hK, by omega, by omega⟩
    · split at h
      · rename_i cn kc st hcg
        split at h <;> cases h
        rename_i hc
        refine add hV hsrc hf hex hnn hmv hl hte (fun s q hpt fuel => ?_) fuel
        refine (OkM.and_ok (stillInt_ok hpos hg.vars _ hkg fuel) fun v m' he => he).mono ?_
        rintro v m' ⟨⟨e, x, rfl⟩, he⟩
        obtain ⟨K, hK, h1, h2⟩ := linOff_fwd hpos hg.vars hcg e he hpt.facts hc
        exact ⟨e, _, _, K, rfl, hK, by omega, h2⟩
      · cases h

theorem mvFar_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ : Scope}
    (hg : Good ctx funs Θ N m Γ env) {e : Expr} {p : Ident} {c : Nat × Bool} (h : mvFar ctx.dm ctx.tenv Γ e = some (p, c))
    (fuel : Nat) : OkM (evalRv ctx env fuel e m) (fun v m' => m' = m ∧ ∃ qv, v = .ptr qv ∧
        FarOK ctx Θ N m Γ (env ++ ctx.globals) p c qv) := by
  unfold mvFar at h
  split at h
  · rename_i src q U e
    split at h
    · rename_i V hV
      split at h
      · rename_i hVU
        cases fuel with
        | zero => exact OkM.fuel
        | succ F =>
          show OkM ((evalRv ctx env F e >>= fun v => act (castVal ctx (.pointer q U) v)) m) _
          refine OkM.bind (OkM.and_ok (mvFarAdd_ok hpos hptr hg e h F) fun v m' he => he) ?_
          rintro _ _ ⟨⟨e1, qv, rfl, hf⟩, he⟩
          have h2 := mvStill_ok hpos hptr Γ _ hV hg.vars hg.mvs F
          rw [he] at h2
          obtain ⟨-, qv', e2, hq, -⟩ := h2
          cases e2
          rw [e1]
          obtain ⟨s, hpt⟩ := hq.pt
          obtain ⟨al, hU, -, -, hal⟩ := hpt.size
          exact OkM.act (OkA.of_eq (castVal_ptr _ fun s' al' hU' => by
            rw [← hVU, hU] at hU'; cases hU'; exact hal) ⟨rfl, qv, rfl, hf⟩)
      · cases h
    · cases h
  · exact mvFarAdd_ok hpos hptr hg _ h fuel

/-- A pointer that a fact names elements from on points into an object that is not one of
the function's own, but for an array (§6.2.4p2). -/
theorem FactOK.inObj {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s al : Nat} {q : Pointer} {f : Fact}
    (hf : (match f with
      | .arr .. => false
      | f => decide (0 < f.ahead)) = true) (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f)
    (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) : InObj ctx.dm ctx.tenv Θ N m q := by
  have key : ∀ {c : Bool} {K : Int}, Fwd ctx.dm ctx.tenv Θ N m U c s q K → 0 < K → InObj ctx.dm ctx.tenv Θ N m q := by
    intro c K hF h0
    have h1 := (hF 0 (by simpa using h0)).inObj hU 0 (Nat.zero_le _)
    simpa using h1
  cases f with
  | arr r k b e => cases hf
  | base x k cn b e =>
    have hf : 0 < e := of_decide_eq_true hf
    obtain ⟨p, id, q0, i, -, -, -, -, rfl, -, hn, hF, -⟩ := h
    exact key (hF.step i) (by omega)
  | upto x k e z =>
    simp only [decide_eq_true_eq] at hf
    exact key (FactOK.fwd rfl h) (by omega)
  | own e =>
    simp only [decide_eq_true_eq] at hf
    exact key (FactOK.fwd rfl h) (by omega)
  | lin x k i t d e =>
    simp only [decide_eq_true_eq] at hf
    exact key (FactOK.fwd rfl h) (by omega)

theorem lives_ok {m : Mem} {Γ : Scope} {env : Env} {V : MV} {q : Pointer} {k : Nat} (h : V.lives Γ k = true)
    (hq : MVOK ctx Θ N m Γ env V q) : Valid ctx Θ N m env k q := by
  unfold MV.lives at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · rename_i k' hk'
      rw [Option.bind_eq_some_iff] at hk'
      obtain ⟨p, hsrc, hp⟩ := hk'
      obtain ⟨k1, w, px, id, q0, qx, g1, -, -, -, -, -, -, -, -, g10, -⟩ := hq.src p hsrc
      rw [hp] at g1; cases g1
      exact g10.mono (by simpa using h)
    · cases h
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
    obtain ⟨s, hpt⟩ := hq.pt
    obtain ⟨al, hU, -, -, -⟩ := hpt.size
    have hfo := hpt.facts f hf
    split at h
    · rename_i r k' b e
      obtain ⟨id, base, o, n, i, -, he, hty, hok, hne, -, -, hS, rfl, hb, hn⟩ := hfo
      obtain ⟨S, A, hsz⟩ := (okType_wf _ _ hok).size
      obtain ⟨hwa, s0, a0, hU0, hle0, -, -⟩ := hS.bounds (okType_wf _ _ hok) hsz
      have hn0 : 0 < n := by cases hwa with | arr _ _ h _ => exact h
      rw [sizeAlign_array hU hn0] at hU0
      cases hU0
      have h3 : i * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
      exact .inr (.inr ⟨k', r.root, id, base, S, A, by simpa using h, he, rfl, by rw [hty]; exact hok,
        by rw [hty]; exact ⟨hne, hS.arr_ne_int⟩, by rw [hty]; exact hsz, by simp only; omega, by simp only; omega⟩)
    · rename_i hna
      exact .inr (.inl (FactOK.inObj (by
        cases f with
        | arr r k b e => exact absurd rfl (hna r k b e)
        | _ => exact h) hfo hU))

/-- The assignment of a pointer to one that moves, by a statement (`mvSet`, §6.5.16.1p2). -/
theorem mvSet_ok (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer) {env : Env} {m : Mem} {Γ Δ : Scope}
    (hg : Good ctx funs Θ N m Γ env) (hadr : Θ.adr = none) {x : Ident} {q : Quals} {U : CType} {rhs : Expr}
    (h : mvSet ctx.dm ctx.tenv Γ x q U rhs = some Δ) (fuel : Nat) :
    OkM (evalRv ctx env fuel (.assign (.pointer q U) (.var x) rhs) m)
      (fun _ m' => Good ctx funs Θ N m' Δ env ∧ FrameS ctx.dm ctx.tenv Θ N m m') := by
  unfold mvSet at h
  split at h
  · cases h
  rename_i V Δ0 hV
  split at h
  case h_2 => cases h
  rename_i w k hf hk
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨hl, hmv, rfl, hro, hlv, hk0⟩ := hc
  dsimp only at h
  cases fuel with
  | zero => exact OkM.fuel
  | succ F =>
  show OkM ((evalLv ctx env F (.var x) >>= fun p => evalRv ctx env F rhs >>= fun v =>
    act (assignVal ctx (.pointer q V.U) p v)) m) _
  -- the object `x` denotes
  obtain ⟨px, h1, h2⟩ := hg.vars.pos_lookup hk0
  refine OkM.bind (evalLv_var h1 F m) ?_
  rintro _ _ ⟨e1, e2⟩
  rw [e1, e2]
  refine OkM.bind (OkM.and_ok (mvMove_ok hpos hptr Γ rhs hV hg F) fun v m' he => he) ?_
  rintro _ m1 ⟨⟨hg1, hfr1, qv, rfl, hq⟩, he⟩
  obtain ⟨id, px', h1', h2', h3, h4⟩ := hg1.vars.at_name hf hk
  rw [h1] at h1'; cases h1'
  have hmv' : w.mv ≠ none := fun e => by rw [e] at hmv; cases hmv
  obtain ⟨⟨hty, hcell, -⟩, -⟩ := (Slot.ptr_iffg hl).1 h4
  have hty' : Θ id = mvTy (.pointer q V.U) := by rw [hty, Var.gty_mv hl hmv']
  have hle := hg1.mvs.own k w x px id h3 h2 (.inr hmv') h4.prov
  obtain ⟨s, hpt⟩ := hq.pt
  obtain ⟨m2, hst, hcell2, hP2, hu⟩ := assignVal_ptr (ctx := ctx) hptr q V.U hcell hpt.lt
  have hpt2 := hpt.keep (c' := q.const) hg1.vars hu hle h2 h4.prov (lives_ok hlv hq)
    (fun h => hro.resolve_left (by rw [h]; decide))
  obtain ⟨hv2, hm2, -⟩ := hg1.vars.move hg1.mvs (h := fun _ fs => fs.filter fun f => !f.uses k) hf hk hl hmv h1 h4.prov
    hcell2 hP2 hu (fun j v qu U' s' q' hs _ _ hhs => unrel_ok hg1.vars hu hle h2 h4.prov hhs) hpt2
  obtain ⟨a, ha, -, hkd⟩ := h4.alloc
  have hfr2 : FrameS ctx.dm ctx.tenv Θ N m1 m2 := hu.frameSMv hle (by rw [hty']; rfl) ⟨a, ha, hkd⟩
  have hg2 := hg1.frameS hadr hfr2 hv2 hm2
  have hfr := hfr1.toS.trans hfr2
  refine OkM.act (OkA.of_eq hst ⟨?_, hfr⟩)
  split at h
  · rename_i p c z hfar
    split at h
    · rename_i hc
      cases h
      obtain ⟨hpx, hkp⟩ := hc
      have hF := mvFar_ok hpos hptr hg hfar F
      rw [he] at hF
      obtain ⟨rfl, qv', e, qp, kp, pp, idp, w', qx, U', s', al', i, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hF
      cases e
      have hso : SameObj Δ0 (((Δ0.mapV fun _ fs => fs.filter fun f => !f.uses k).setMv x fun _ =>
          V.facts.filter (Fact.keep k)).assign x) :=
        ((SameObj.mapV _ _).trans (.setMv _ _ _)).trans (.assign _ _)
      refine hg2.facts (hg2.vars.setMv _ _) (hg2.mvs.setMv _ _ fun j fs U c' s1 q1 hj hp1 hH hent => ?_)
      rw [hso.1, hkp, g1] at hj; cases hj
      obtain ⟨⟨y, py⟩, idy, h5, h6, h7⟩ := hH
      rw [g5] at h5; cases h5
      rw [g6] at h6; cases h6
      have hne : kp ≠ k := by
        rintro rfl
        rw [h2] at g5; cases g5
        exact hpx rfl
      have hid : idp ≠ id := by
        rintro rfl
        exact hne (hg1.vars.ids_inj g5 h2 g6 h4.prov)
      obtain rfl := HoldsP.unique hptr (g7.of_eq (hu.same _ hid)) h7
      obtain ⟨v, q2, h8, h9, rfl⟩ := hent
      -- the type of the elements
      have hUU : U = U' ∧ q2 = qx := by
        obtain ⟨id3, pp', a1, a2, a3, a4⟩ := hg.vars.at_name g2 g1
        rw [g5] at a2; cases a2
        have := a4.prov; rw [g6] at this; cases this
        have b1 := ((Slot.ptr_iffg g3).1 a4).1.1
        rw [Var.gty_mv g3 (fun e => by rw [e] at g4; cases g4)] at b1
        obtain ⟨id4, a5⟩ := hg2.vars.ent_at h8 g5
        have := a5.prov; rw [g6] at this; cases this
        have had : v.adr = none := by
          cases e : v.adr with
          | none => rfl
          | some r => have := a5.adr_agg e; rw [h9] at this; cases this
        have b2 := ((Slot.ptr_iffg h9).1 (a5.slot had)).1.1
        rw [b1] at b2
        by_cases hvm : v.mv = none
        · rw [Var.gty_eq (Var.not_hidden_agg h9) (.inl hvm)] at b2
          simp [Var.ty, h9, mvTy] at b2
        · rw [Var.gty_mv h9 hvm] at b2
          simp only [mvTy, CType.array.injEq, CType.pointer.injEq] at b2
          exact ⟨b2.1.2.symm, b2.1.1.symm⟩
      obtain ⟨rfl, rfl⟩ := hUU
      obtain ⟨al1, hU1, h01⟩ := hp1.size
      rw [g8] at hU1; cases hU1
      refine ⟨⟨al', g8, h01⟩, hp1.lt, hp1.valid, fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨px, id, qv, i, h2, h4.prov, by rw [hty']; rfl, hP2, g9, g10, g11.pres fun j hj =>
          Pres.of_eq (hu.same j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hle))), g12⟩
      · exact hp1.facts f hf
    · cases h; exact hg2
  · cases h; exact hg2

end

end safecc.Safe
