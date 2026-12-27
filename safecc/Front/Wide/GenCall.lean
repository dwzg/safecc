-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Local
import safecc.Front.Wide.Sim

/-!
# The functions made for a program

What a call of a function that the lowering makes does: a compound
assignment (`Gen.upd`) is the one of the core language (`upd_call`), and
`Gen.sel` gives the number of the constant (`sel_call`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}

variable {L : Prop}
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

/-! ## Statements without jumps -/

section
variable {ctx' : Ctx Stmt}

theorem run_plain {env : Env} {s : Stmt} {d : Nat → M Outcome} {m : Mem} {Q : Outcome → Mem → Prop}
    (h : ∀ f, execStmt ctx' env (f + 1) s none = d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx' env f s (some (.named l)) else pure o
      | o => pure o) (hg : ∀ o m, Q o m → ∀ l, o ≠ .goto l) (hd : Run L d m Q) :
    Run L (fun f => execStmt ctx' env f s none) m Q := by
  refine Run.succ (d := fun f => d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx' env f s (some (.named l)) else pure o
      | o => pure o) h ?_
  refine Run.bind hd ?_
  intro o m' hq
  cases o with
  | goto l => exact absurd rfl (hg _ _ hq l)
  | _ => exact Run.pure hq

/-- A statement that returns a value of which `P` holds. -/
def Rets (P : Value → Mem → Prop) (o : Outcome) (m : Mem) : Prop := ∃ w, o = .ret (some w) ∧ P w m

theorem Rets.plain {P : Value → Mem → Prop} : ∀ o m, Rets P o m → ∀ l, o ≠ .goto l := by
  rintro _ m ⟨w, rfl, -⟩ l; exact nofun

theorem exec_ret {env : Env} {e : Expr} {m : Mem} {P : Value → Mem → Prop} (h : Ev L ctx' env e m P) :
    Run L (fun f => execStmt ctx' env f (.return (some e)) none) m (Rets P) :=
  run_plain (d := fun f => evalRv ctx' env f e >>= fun v => pure (.ret (some v)))
    (fun f => by rw [execStmt.eq_def]; rfl) Rets.plain (Run.bind h fun v _ hv => Run.pure ⟨v, rfl, hv⟩)

theorem exec_expr_seq {env : Env} {e : Expr} {b : Stmt} {m : Mem} {P : Value → Mem → Prop} {Q : Value → Mem → Prop}
    (h : Ev L ctx' env e m P)
    (hb : ∀ v m1, P v m1 → Run L (fun f => execStmt ctx' env f b none) m1 (Rets Q)) :
    Run L (fun f => execStmt ctx' env f (.seq (.expr e) b) none) m (Rets Q) := by
  refine run_plain (d := fun f => execStmt ctx' env f (.expr e) none >>= fun o =>
      match o with
      | .normal => execStmt ctx' env f b none
      | o => pure o) (fun f => by rw [execStmt.eq_def]; rfl) Rets.plain ?_
  refine Run.bind (P := fun o m1 => o = .normal ∧ ∃ v, P v m1) ?_ ?_
  · refine run_plain (d := fun f => evalRv ctx' env f e >>= fun _ => pure .normal)
      (fun f => by rw [execStmt.eq_def]; rfl) (by rintro _ _ ⟨rfl, -⟩ l; exact nofun) ?_
    exact Run.bind h fun v _ hv => Run.pure ⟨rfl, v, hv⟩
  · rintro _ m1 ⟨rfl, v, hv⟩
    exact hb v m1 hv

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RX" => R (ctx := ctx) (ctx' := ctx')
local notation "PX" => PostM (ctx := ctx) (ctx' := ctx')
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx')

/-- Only the counterparts of allocations that there are matter. -/
theorem R.congr {X : Loc} {f f1 : AllocId → AllocId} {m m' : Mem} (h : RX X f1 m m')
    (he : ∀ i, i < m.allocs.length → f i = f1 i) : RX X f m m' :=
  { h with
    mr := { h.mr with
      get := fun i a ha => by
        rw [he i (List.getElem?_eq_some_iff.1 ha).1]
        obtain ⟨b, h1, h2⟩ := h.mr.get i a ha
        exact ⟨b, h1, h2.ext (Nat.le_refl _) he⟩
      inj := fun i j hi hj hij => h.mr.inj i j hi hj (by rw [← he i hi, ← he j hj]; exact hij)
      dead := fun j b hb hl => (h.mr.dead j b hb hl).imp_left fun ⟨i, hi, hf⟩ => ⟨i, hi, (he i hi).trans hf⟩
      loc := fun x hx => ⟨(h.mr.loc x hx).1, fun i hi => by rw [he i hi]; exact (h.mr.loc x hx).2 i hi⟩ }
    funs := fun id fd hid => by
      obtain ⟨h1, a, n, h2, h3⟩ := h.funs id fd hid
      exact ⟨(he id (List.getElem?_eq_some_iff.1 h2).1).trans h1, a, n, h2, h3⟩
    globs := fun x p hx => ⟨(h.globs x p hx).1, (h.globs x p hx).2.ext (Nat.le_refl _) he⟩
    fptrs := fun x p hx => (h.fptrs x p hx).ext (Nat.le_refl _) he }

/-- A live object of the lowered program of size `s`. -/
structure IsLoc (s : Nat) (a : Allocation) : Prop where
  live : a.live = true
  kind : a.kind = .object
  ro : a.readOnly = false
  size : a.size = s
  al : a.base % s = 0
  len : a.bytes.length = s

/-- A new object with a name. -/
theorem allocStep_loc (hc : CtxR chk used gs ctx ctx') {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : RX X f m m')
    {env : Env} {ids : List AllocId} {x : Ident} {t : CType} (ht : tyOk t = true) {s : Nat} (h0 : 0 < s)
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) :
    Does True (allocStep ctx' (env, ids) (x, ty .ilp32 t)) m' fun r m1' => ∃ id a, IsLoc s a ∧
      (∀ x ∈ X.objs, x.1 ≠ id) ∧ r = ((x, ⟨.alloc id, a.base⟩) :: env, id :: ids) ∧
      RX { X with objs := (id, a) :: X.objs } f m m1' := by
  have hs2 : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, s) := by
    rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
  unfold allocStep
  simp only
  refine Does.bind (P := fun a m1' => a = (s, s) ∧ m1' = m') (.ok (by simp only [sizeAlignOf, hs2]; rfl) ⟨rfl, rfl⟩) ?_
  rintro _ m' ⟨rfl, rfl⟩
  cases ha : allocObject s s (freshBytes (ty .ilp32 t) s) m' with
  | error e =>
    have he : e = .outOfMemory := by
      rw [allocObject_eq] at ha
      cases hm : m'.alloc .object s s false (freshBytes (ty .ilp32 t) s) with
      | none => rw [hm] at ha; cases ha; rfl
      | some r => rw [hm] at ha; cases ha
    subst he
    exact .lim (e := .outOfMemory) (by simp only [bind, StateT.bind, Except.bind, ha]) trivial trivial
  | ok r =>
    obtain ⟨⟨id, b⟩, m1'⟩ := r
    obtain ⟨a, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h.newLoc h0 ha
    refine .ok (a := ((x, ⟨.alloc id, b⟩) :: env, id :: ids)) (m' := m1')
      (by simp only [bind, StateT.bind, Except.bind, ha]; rfl)
      ⟨id, a, ⟨e2, e3, e4, e5, by rw [e1]; exact e6, e7⟩, e8, by rw [e1], e9⟩

/-- The value of a named object of the lowered program. -/
theorem ev_loc (hc : CtxR chk used gs ctx ctx') {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : RX X f m m')
    {env : Env} {x : Ident} {id : AllocId} {a : Allocation} (hx : (id, a) ∈ X.objs)
    (he : env.lookup x = some ⟨.alloc id, a.base⟩) {t : CType} (ht : tyOk t = true) {w : Value} {s : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) (hl : IsLoc s a) (hh : Holds ctx' t w s a.bytes) :
    Ev L ctx' env (.load (ty .ilp32 t) (.var x)) m' fun w' m1' => w' = w ∧ m1' = m' := by
  refine Run.succ (d := fun f => evalLv ctx' env f (.var x) >>= fun p => act (loadVal ctx' (ty .ilp32 t) p))
    (fun f => by rw [evalRv]) ?_
  refine Run.andThen (P := fun p m1' => p = ⟨.alloc id, a.base⟩ ∧ m1' = m')
    (Run.succ (d := fun _ => act (lookupVar ctx' env x)) (fun f => by rw [evalLv])
      (Run.act (.ok (by simp only [lookupVar, he]; rfl) ⟨rfl, rfl⟩))) ?_
  rintro _ m' ⟨rfl, rfl⟩
  exact .ok (loadLoc hc h hx ht hs hl.live hl.kind hl.size hl.al hh) ⟨rfl, rfl⟩

/-! ## What a compound assignment is -/

/-- The old value has a number, converted to the kind of the operation
(§6.5.16.2p3); what is stored is a number, and the result that or the old
value (§6.5.2.4p2). -/
theorem assignOpVal_ok (hd : ctx.dm = .ilp32) {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer}
    {old v r : Value} {m m1 : Mem} (h : assignOpVal ctx lk op ck post p old v m = .ok (r, m1)) :
    ∃ o z, opLeft? .ilp32 ck old = some o ∧ binopVal ctx op ck o v m = .ok (.int ck z, m) ∧
      storeVal ctx (.int lk) p (.int lk (DataModel.ilp32.convert lk z)) m = .ok ((), m1) ∧
      r = if post then old else .int lk (DataModel.ilp32.convert lk z) := by
  obtain ⟨o, ho⟩ : ∃ o, opLeft? .ilp32 ck old = some o := by
    unfold assignOpVal at h
    obtain ⟨o, m2, h2, -⟩ := bind_ok h
    rw [hd] at h2
    exact ⟨o, (Compiler.Kit.opLeft_ok h2).1⟩
  have e : assignOpVal ctx lk op ck post p old v =
      (do let r ← binopVal ctx op ck o v
          let res ← asPromInt r
          storeVal ctx (.int lk) p (.int lk (DataModel.ilp32.convert lk res))
          return (if post then old else .int lk (DataModel.ilp32.convert lk res)) : Act Value) := by
    unfold assignOpVal binopVal
    funext m
    simp only [hd, bind, StateT.bind, Except.bind, Compiler.Kit.opLeft_of ho, pure, StateT.pure, Except.pure]
    cases (if op.isShift = true then asPromInt v else asIntOf ck v : Act Int) m with
    | error e => rfl
    | ok z =>
      simp only
      cases liftUB (DataModel.ilp32.arith op ck o z.1) z.2 <;> rfl
  rw [e] at h
  obtain ⟨r1, m3, h3, h4⟩ := bind_ok h
  obtain ⟨res, m4, h5, h6⟩ := bind_ok h4
  obtain ⟨u, m5, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok h8
  obtain ⟨rfl, _, _, z, -, -, -, rfl⟩ := binopVal_ok h3
  cases h5
  exact ⟨o, res, ho, h3, h7, rfl⟩

/-- What is stored is read: a store as the assignment (§6.5.16p3). -/
theorem assign_of_store (hd : ctx.dm = .ilp32) {k : IntKind} {x : Int} (hx : DataModel.ilp32.inRange k x)
    {p : Pointer} {m m1 : Mem} (hwf : m.WF) (h : storeVal ctx (.int k) p (.int k x) m = .ok ((), m1)) :
    assignVal ctx (.int k) p (.int k x) m = .ok (.int k x, m1) := by
  by_cases hk : ∃ w, IR k x w
  · obtain ⟨w, hw⟩ := hk
    obtain ⟨s, bs, -, hs, hl, hed⟩ := roundtrip (c := ctx) hd (t := .int k) hw rfl nofun
    unfold assignVal
    simp only [bind, StateT.bind, Except.bind, h]
    rw [storeVal_eq] at h
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, (hed m).1, get,
      getThe, MonadStateOf.get, StateT.get] at h
    cases hb : m.storeBytes p bs s with
    | error e => rw [hb] at h; cases h
    | ok m2 =>
      rw [hb] at h; cases h
      have := Mem.load_store_same hwf hb
      rw [hl] at this
      exact (loadVal_bytes hs this).trans (hed _).2
  · refine absurd ?_ hk
    by_cases hw : wide .ilp32 k = true
    · exact ⟨.agg (Mem.encodeInt 8 x), .ofWide hw hx ⟨_, rfl, LL_encodeInt x⟩⟩
    · exact ⟨_, .int (by simpa using hw) hx⟩

/-! ## The body of `Gen.upd` -/

section
variable (hc : CtxR chk used gs ctx ctx') {lk ck rk : IntKind} {op : DataModel.ArithOp}
include hc

/-- The object that the parameter `p` points to. -/
theorem lv_obj {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : RX X f m m')
    {env : Env} {id : AllocId} {a : Allocation} (hx : (id, a) ∈ X.objs)
    (he : env.lookup "p" = some ⟨.alloc id, a.base⟩) (hl : IsLoc 4 a) {q : Pointer}
    (hh : Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 a.bytes) :
    Run True (fun f => evalLv ctx' env f (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p")))) m'
      fun q' m1' => q' = q ∧ m1' = m' := by
  have h1 := ev_loc (L := True) hc h hx he (t := .pointer {} (.int lk)) rfl (s := 4) (by rw [hc.dm]; rfl) hl hh
  rw [ty_ptr] at h1
  refine Run.succ (d := fun f => evalRv ctx' env f (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p")) >>=
    fun v => act (asPtr v)) (fun f => by rw [evalLv]) ?_
  refine Run.andThen h1 ?_
  rintro _ m' ⟨rfl, rfl⟩
  exact .ok rfl ⟨rfl, rfl⟩

/-- The new value. -/
theorem ev_updNew {X : Loc} {f : AllocId → AllocId} {m m' : Mem} {env : Env} {old : Value} {o y z : Int} {oldE : Expr}
    (hko : KT (.int lk) old) (hch : ck.isChar = false) (hrk : rk.isChar = false) (ho : opLeft? .ilp32 ck old = some o)
    (hold : Ev True ctx' env oldE m' (PV X f m m old))
    (hr : ∀ f1 m1', RX X f1 m m1' → Ev True ctx' env (.load (ty .ilp32 (.int rk)) (.var "r")) m1'
      (PV X f1 m m (.int rk y)))
    (hz : binopVal ctx op ck o (.int rk y) m = .ok (.int ck z, m))
    (hu : ∀ g ∈ callees (updNew .ilp32 chk lk op ck rk oldE), g ∈ used) :
    Ev True ctx' env (updNew .ilp32 chk lk op ck rk oldE) m' (PV X f m m (.int lk (DataModel.ilp32.convert lk z))) := by
  unfold updNew at hu ⊢
  let e0 : Expr := .load (.int lk) (.var "p")
  let er : Expr := .load (.int rk) (.var "r")
  let e1 : Expr := .binop op ck (.cast (.int lk) (.int ck) e0) er
  have hc1 : castVal ctx (.int ck) old m = .ok (.int ck o, m) :=
    Compiler.Kit.castVal_opLeft ctx (by rw [hc.dm]; exact ho) m
  have hc2 : castVal ctx (.int lk) (.int ck z) m = .ok (.int lk (DataModel.ilp32.convert lk z), m) := by
    rw [castVal_int, hc.dm]
  have hu1 := callees_castE (s := .int ck) (d := .int lk) hu
  have g1 := (ev_castE (L := True) hc (e := e0) (s := .int lk) (d := .int ck) (by simp [srcOk, e0, kindOf]) rfl
    (kr_of (t := .int lk) rfl hko : KR e0 old) hc1
    (callees_arithE hu1).1 hold).2
  have g2 := (ev_arithE (L := True) hc (e2 := er) (v := .int rk y) (show KR er (.int rk y) from rfl) hch (by simp [promoted, er, kindOf, hrk]) hz hu1 (g1.mono fun _ _ h => PostV.ir h) (fun f1 m1' h _ => hr f1 m1' h)).2.2
  exact (ev_castE hc (e := e1) (s := .int ck) (d := .int lk) (by simp [srcOk, e1, kindOf]) rfl
    (show KR e1 (.int ck z) from rfl) hc2 hu g2).2

/-- The assignment of the new value to the object. -/
theorem ev_updAssign {X : Loc} {f : AllocId → AllocId} {m m' m1 : Mem} {env : Env} {old : Value} {o y z : Int}
    {oldE : Expr} (hko : KT (.int lk) old) (hch : ck.isChar = false) (hrk : rk.isChar = false)
    (ho : opLeft? .ilp32 ck old = some o)
    (hr0 : RX X f m m') {ip : AllocId} {ap : Allocation} (hx : (ip, ap) ∈ X.objs)
    (he : env.lookup "p" = some ⟨.alloc ip, ap.base⟩) (hl : IsLoc 4 ap) {p q : Pointer} (hq : PtrR f m.allocs.length p q)
    (hh : Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes)
    (hold : Ev True ctx' env oldE m' (PV X f m m old))
    (hr : ∀ f1 m1', RX X f1 m m1' → Ev True ctx' env (.load (ty .ilp32 (.int rk)) (.var "r")) m1'
      (PV X f1 m m (.int rk y)))
    (hz : binopVal ctx op ck o (.int rk y) m = .ok (.int ck z, m))
    (hs : storeVal ctx (.int lk) p (.int lk (DataModel.ilp32.convert lk z)) m = .ok ((), m1))
    (hu : ∀ g ∈ callees (updNew .ilp32 chk lk op ck rk oldE), g ∈ used) :
    Ev True ctx' env (.assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p")))
        (updNew .ilp32 chk lk op ck rk oldE)) m' (PV X f m m1 (.int lk (DataModel.ilp32.convert lk z))) := by
  refine Run.succ (d := fun f => evalLv ctx' env f (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) >>=
    fun p => evalRv ctx' env f (updNew .ilp32 chk lk op ck rk oldE) >>= fun v =>
      act (assignVal ctx' (ty .ilp32 (.int lk)) p v)) (fun f => by rw [evalRv]) ?_
  refine Run.bind (lv_obj hc hr0 hx he hl hh) ?_
  rintro q m' ⟨rfl, rfl⟩
  refine Run.andThen (ev_updNew hc hko hch hrk ho hold hr hz hu) ?_
  rintro w m2' ⟨f1, hv, h1, h2⟩
  have ha := assign_of_store hc.dm (conv_range lk z) hr0.mr.wf hs
  obtain ⟨-, -, h3⟩ := assignVal_rel hc rfl h1 (hq.at h2) hv
    (fun k k' x e1 e2 => by cases e1; cases e2; exact ⟨rfl, id⟩) ha
  exact h3.mono fun _ _ h => .trans h2 h

end

/-- The old value. -/
theorem ev_loadObj (hc : CtxR chk used gs ctx ctx') {lk : IntKind} {X : Loc} {f : AllocId → AllocId} {m m' : Mem}
    {env : Env} {old : Value} (hr : RX X f m m') {ip : AllocId} {ap : Allocation} (hx : (ip, ap) ∈ X.objs)
    (he : env.lookup "p" = some ⟨.alloc ip, ap.base⟩) (hl : IsLoc 4 ap) {p q : Pointer} (hq : PtrR f m.allocs.length p q)
    (hh : Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes)
    (h : loadVal ctx (.int lk) p m = .ok (old, m)) :
    Ev True ctx' env (.load (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p")))) m'
      (PV X f m m old) := by
  refine Run.succ (d := fun f => evalLv ctx' env f (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))) >>=
    fun p => act (loadVal ctx' (ty .ilp32 (.int lk)) p)) (fun f => by rw [evalRv]) ?_
  refine Run.andThen (lv_obj hc hr hx he hl hh) ?_
  rintro q m' ⟨rfl, rfl⟩
  exact (loadVal_rel hc rfl hr hq h).2.2.2.mono fun w _ ⟨h1, h2⟩ => ⟨f, h2, h1 ▸ hr, .refl f m⟩

theorem retCheck_int {lk : IntKind} {f : AllocId → AllocId} {n : Nat} {v w : Value} (hk : KT (.int lk) v)
    (hm : v ≠ .missing) (h : VR f n v w) : retCheck (ty .ilp32 (.int lk)) w = pure () := by
  have hr : ∀ m : Mem, retCheck (.int lk) v m = .ok ((), m) := fun m => by
    cases v with
    | int k x => cases hk; unfold retCheck; simp only [ite_true]; rfl
    | byte k x tg => obtain ⟨e, hch⟩ := hk; cases e; unfold retCheck; simp only [hch, and_self, ite_true]; rfl
    | missing => exact absurd rfl hm
    | ptr | agg | void => exact absurd rfl ((show ∀ k, CType.int lk ≠ .int k from hk) lk)
  exact (retCheck_rel (t := .int lk) (m := { allocs := [], limit := 0 }) rfl nofun rfl h (hr _)).2.2

/-- What a call of `Gen.upd` starts with: the address `q` of the object and the right operand `w` in its parameters
(§6.9.1p10). -/
theorem upd_enter (hc : CtxR chk used gs ctx ctx') {lk ck rk : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {fd : FunDef} (hfd : (Gen.upd lk op ck post rk).fn .ilp32 chk = fd) {pf : Pointer} {idf : AllocId}
    (hpf : ctx'.funPtrs.lookup fd.name = some pf) (hidf : pf.prov = .alloc idf) (hfn : ctx'.funcs.lookup idf = some fd)
    {f : AllocId → AllocId} {m m' : Mem} (hr : RX {} f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {y : Int} {w : Value} (hw : IR rk y w) :
    Does True (enterFun ctx' fd.type (.ptr pf) [.ptr q, w]) m' fun r m1' => ∃ ip ap ir ar, IsLoc 4 ap ∧
      IsLoc (DataModel.ilp32.sizeOf rk) ar ∧ ip ≠ ir ∧ Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes ∧
      Holds ctx' (.int rk) w (DataModel.ilp32.sizeOf rk) ar.bytes ∧
      r = (fd, [("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)], [ir, ip]) ∧
      RX ⟨[(ir, ar), (ip, ap)], ctx'.platform.frame fd.name⟩ f m m1' := by
  have hpar : fd.params = [("p", ty .ilp32 (.pointer {} (.int lk))), ("r", ty .ilp32 (.int rk))] := by
    rw [← hfd, ty_ptr]; rfl
  -- the function is found, and its frame is taken
  obtain ⟨id', a, e1, e2, e3⟩ := hr.base.funs _ pf hpf
  rw [hidf] at e1; cases e1
  have hlk : lookupFun ctx' pf m' = pushFrame ctx' fd m' >>= fun x => .ok (fd, x.2) := by
    simp only [lookupFun, hidf, hfn, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, e2, e3, beq_self_eq_true, ite_true, StateT.pure]
  generalize hfr : ctx'.platform.frame fd.name = nf at *
  by_cases hroom : ctx'.platform.frameRoom < m'.frames + nf
  · refine .lim (e := .outOfMemory) ?_ trivial trivial
    simp only [enterFun, asPtr, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hlk]
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hfr, hroom, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  have hpush : pushFrame ctx' fd m' = .ok ((), { m' with frames := m'.frames + nf }) := by
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hfr, hroom, set, StateT.set, MonadStateOf.set]
  have hr1 : RX ⟨[], nf⟩ f m { m' with frames := m'.frames + nf } :=
    R.locFrames (xs := []) (fr := 0) hr (by rw [show m'.frames = m.frames from hr.mr.frames])
  have hsp : sizeAlign ctx.dm ctx.tenv (.pointer {} (.int lk)) = some (4, 4) := by rw [hc.dm]; rfl
  generalize hsz : DataModel.ilp32.sizeOf rk = sr
  have hsr : sizeAlign ctx.dm ctx.tenv (.int rk) = some (sr, sr) := by rw [hc.dm, ← hsz]; rfl
  have hvp : VR f m.allocs.length (.ptr p) (.ptr q) := ⟨q, rfl, hq⟩
  unfold enterFun
  refine Does.bind (P := fun a m1' => a = pf ∧ m1' = m') (.ok rfl ⟨rfl, rfl⟩) ?_
  rintro _ m' ⟨rfl, rfl⟩
  refine Does.bind (P := fun a m1' => fd = a ∧ m1' = { m' with frames := m'.frames + nf })
    (.ok (a := fd) (by rw [hlk]; simp only [bind, Except.bind, hpush]) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  generalize ({ m' with frames := m'.frames + nf } : Mem) = m2 at *
  refine Does.bind (P := fun r m1' => ∃ ip ap ir ar, IsLoc 4 ap ∧ IsLoc sr ar ∧ ip ≠ ir ∧
    Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes ∧ Holds ctx' (.int rk) w sr ar.bytes ∧
    r = ([("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)], [ir, ip]) ∧
    RX ⟨[(ir, ar), (ip, ap)], nf⟩ f m m1') ?_ ?_
  · unfold bindParams
    rw [ite_eq_right (by rw [hpar]; simp)]
    have e0 : allocObjects ctx' [] fd.params = (do
        let r1 ← allocStep ctx' ([], []) ("p", ty .ilp32 (.pointer {} (.int lk)))
        allocStep ctx' r1 ("r", ty .ilp32 (.int rk))) := by
      rw [hpar]
      show List.foldlM (allocStep ctx') _ _ = _
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [e0]
    refine Does.bind (P := fun r m1' => ∃ ip ap ir ar, IsLoc 4 ap ∧ IsLoc sr ar ∧ ip ≠ ir ∧
      r = ([("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)], [ir, ip]) ∧
      RX ⟨[(ir, ar), (ip, ap)], nf⟩ f m m1') ?_ ?_
    · refine (allocStep_loc hc hr1 rfl (by decide) hsp).bind ?_
      rintro _ m3 ⟨ip, ap, k1, -, rfl, k2⟩
      refine (allocStep_loc hc k2 rfl (hsz ▸ sizeOf_pos rk) hsr).mono ?_
      rintro _ m4 ⟨ir, ar, k3, k4, rfl, k5⟩
      exact ⟨ip, ap, ir, ar, k1, k3, k4 (ip, ap) (by simp), rfl, k5⟩
    · rintro _ m3 ⟨ip, ap, ir, ar, k1, k2, k3, rfl, k4⟩
      -- the pointer is stored: its object is not the last one
      have k4' : RX ⟨[(ip, ap), (ir, ar)], nf⟩ f m m3 :=
        { k4 with mr := { k4.mr with
            dead := fun j b hb hl => (k4.mr.dead j b hb hl).imp_right fun ⟨a, ha⟩ => ⟨a, by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; exact ha.symm⟩
            loc := fun x hx => k4.mr.loc x (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm) } }
      obtain ⟨cp, m4, l1, l2, l3⟩ := storeLoc hc k4' (by simp; exact Ne.symm k3) (t := .pointer {} (.int lk)) rfl hvp
        trivial hsp k1.live k1.kind k1.ro k1.size k1.al k1.len
      have l3' : RX ⟨[(ir, ar), (ip, { ap with bytes := cp })], nf⟩ f m m4 :=
        { l3 with mr := { l3.mr with
            dead := fun j b hb hl => (l3.mr.dead j b hb hl).imp_right fun ⟨a, ha⟩ => ⟨a, by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; exact ha.symm⟩
            loc := fun x hx => l3.mr.loc x (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm) } }
      obtain ⟨cr, m5, n1, n2, n3⟩ := storeLoc hc l3' (by simp; exact k3) (t := .int rk) rfl (f0 := id) (n0 := 0) (v := .int rk y) hw
        (show rk = rk from rfl) hsr k2.live k2.kind k2.ro k2.size k2.al k2.len
      refine .ok (a := ([("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)], [ir, ip])) (m' := m5) ?_
        ⟨ip, { ap with bytes := cp }, ir, { ar with bytes := cr },
          ⟨k1.live, k1.kind, k1.ro, k1.size, k1.al, l2.1⟩, ⟨k2.live, k2.kind, k2.ro, k2.size, k2.al, n2.1⟩, k3, l2, n2,
          rfl, n3⟩
      rw [hpar]
      simp only [List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil, bind, StateT.bind,
        Except.bind, pure, StateT.pure, Except.pure, List.lookup, show ("p" == "r") = false from rfl,
        show ("p" == "p") = true from rfl, show ("r" == "r") = true from rfl, l1, n1]
  · rintro r m3 ⟨ip, ap, ir, ar, k1, k2, k3, k4, k5, rfl, k6⟩
    exact Does.pure ⟨ip, ap, ir, ar, k1, k2, k3, k4, k5, rfl, k6⟩

/-- The old value is kept in the object `o` (§6.5.2.4p2). -/
theorem ev_updOld (hc : CtxR chk used gs ctx ctx') {lk : IntKind} {xs : List (AllocId × Allocation)} {nf : Nat}
    {f : AllocId → AllocId} {m m3 : Mem} {env : Env} {old : Value} (hxo : Exact (.int lk) old) {io ip : AllocId}
    {ao ap : Allocation} (l3 : RX ⟨(io, ao) :: xs, nf⟩ f m m3) (hio : ∀ x ∈ xs, x.1 ≠ io) (hx : (ip, ap) ∈ xs)
    (l1 : IsLoc (DataModel.ilp32.sizeOf lk) ao) (he : env.lookup "p" = some ⟨.alloc ip, ap.base⟩) (k1 : IsLoc 4 ap)
    {p q : Pointer} (hq : PtrR f m.allocs.length p q) (k4 : Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes)
    (hload : loadVal ctx (.int lk) p m = .ok (old, m)) :
    Ev True ctx' (("o", ⟨.alloc io, ao.base⟩) :: env) (.assign (ty .ilp32 (.int lk)) (.var "o") (.load (ty .ilp32 (.int lk))
        (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))))) m3 fun _ m4 =>
      ∃ co v, VR f m.allocs.length old v ∧ IsLoc (DataModel.ilp32.sizeOf lk) { ao with bytes := co } ∧
        Holds ctx' (.int lk) v (DataModel.ilp32.sizeOf lk) co ∧ RX ⟨(io, { ao with bytes := co }) :: xs, nf⟩ f m m4 := by
  generalize hslk : DataModel.ilp32.sizeOf lk = sl at l1 ⊢
  have hsl : sizeAlign ctx.dm ctx.tenv (.int lk) = some (sl, sl) := by rw [hc.dm, ← hslk]; rfl
  refine Run.succ (d := fun f => evalLv ctx' _ f (.var "o") >>= fun p => evalRv ctx' _ f (.load _ _) >>= fun v =>
    act (assignVal ctx' (ty .ilp32 (.int lk)) p v)) (fun f => by rw [evalRv]) ?_
  refine Run.bind (P := fun p m1' => p = ⟨.alloc io, ao.base⟩ ∧ m1' = m3)
    (Run.succ (d := fun _ => act (lookupVar ctx' _ "o")) (fun f => by rw [evalLv])
      (Run.act (.ok (by simp only [lookupVar, List.lookup_cons, beq_self_eq_true]; rfl) ⟨rfl, rfl⟩))) ?_
  rintro _ m3 ⟨rfl, rfl⟩
  refine Run.andThen (ev_loadObj hc l3 (ip := ip) (ap := ap) (List.mem_cons_of_mem _ hx) (by simpa [List.lookup] using he) k1 hq k4 hload) ?_
  rintro v m4 ⟨f1, n1, n2, n3⟩
  obtain ⟨co, m5, n4, n5, n6⟩ := storeLoc hc n2 hio (t := .int lk) rfl n1 hxo hsl
    l1.live l1.kind l1.ro l1.size l1.al l1.len
  have hl' : IsLoc sl { ao with bytes := co } := ⟨l1.live, l1.kind, l1.ro, l1.size, l1.al, n5.1⟩
  have n7 := loadLoc hc n6 (id := io) (a := { ao with bytes := co }) (by simp) (t := .int lk) rfl hsl hl'.live hl'.kind hl'.size hl'.al n5
  refine .ok (a := v) (m' := m5) (by simp only [assignVal, bind, StateT.bind, Except.bind, n4]; exact n7)
    ⟨co, v, n1.ext (Nat.le_refl _) fun i hi => (n3.same i hi).symm, hl', n5, ?_⟩
  -- the memory of the core program has not changed
  exact n6.congr fun i hi => (n3.same i hi).symm

/-- **A compound assignment** (§6.5.16.2) as a call: the function gets the
address of the object and the right operand, reads the object, stores the
new value, and returns that or, with `post`, the old one. -/
theorem upd_call (hc : CtxR chk used gs ctx ctx') {lk ck rk : IntKind} {op : DataModel.ArithOp} {post : Bool}
    (hch : ck.isChar = false) (hrk : rk.isChar = false) (hg : Linked ctx' ((Gen.upd lk op ck post rk).fn .ilp32 chk))
    (hu : ∀ h ∈ calleesS ((Gen.upd lk op ck post rk).fn .ilp32 chk).body, h ∈ used)
    {f : AllocId → AllocId} {m m' m0 m1 : Mem} (hr : RX {} f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {y : Int} {old w r : Value} (hw : IR rk y w)
    (h0 : loadVal ctx (.int lk) p m = .ok (old, m0)) (h : assignOpVal ctx lk op ck post p old (.int rk y) m0 = .ok (r, m1)) :
    ∃ pf, ctx'.funPtrs.lookup (Gen.upd lk op ck post rk).name = some pf ∧ KT (.int lk) r ∧
      Run True (fun k => callFun ctx' k ((Gen.upd lk op ck post rk).ty .ilp32) (.ptr pf) [.ptr q, w]) m'
        (PV {} f m m1 r) := by
  obtain ⟨hm0, hko, hmo, -⟩ := loadVal_src hc.dm rfl hr.mr.wf h0
  obtain rfl := hm0.symm
  have hload := h0
  obtain ⟨o, z, ho, hz, hst, hrr⟩ := assignOpVal_ok hc.dm h
  have hxo : Exact (.int lk) old := by
    cases old with
    | int k x => cases hko; rfl
    | byte k x tg => cases hko.1; rfl
    | missing => exact absurd rfl hmo
    | ptr | agg | void => exact absurd rfl ((show ∀ k, CType.int lk ≠ .int k from hko) lk)
  have hkr : KT (.int lk) r := by rw [hrr]; cases post <;> first | rfl | exact hko
  have hmr : r ≠ .missing := by rw [hrr]; cases post <;> first | exact hmo | (intro h; cases h)
  obtain ⟨pf, idf, hpf, hidf, hfn⟩ := hg.ptr
  refine ⟨pf, hpf, hkr, ?_⟩
  generalize hfd : (Gen.upd lk op ck post rk).fn .ilp32 chk = fd at *
  have htyp : (Gen.upd lk op ck post rk).ty .ilp32 = fd.type := by rw [← hfd]; rfl
  have hpar : fd.params = [("p", ty .ilp32 (.pointer {} (.int lk))), ("r", ty .ilp32 (.int rk))] := by
    rw [← hfd, ty_ptr]; rfl
  rw [htyp]
  refine Run.succ (d := fun f => act (enterFun ctx' fd.type (.ptr pf) [.ptr q, w]) >>= fun r =>
    execStmt ctx' r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx' r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_
  generalize hfr : ctx'.platform.frame fd.name = nf at *
  -- the sizes of the parameters
  generalize hsz : DataModel.ilp32.sizeOf rk = sr
  have hsr : sizeAlign ctx.dm ctx.tenv (.int rk) = some (sr, sr) := by rw [hc.dm, ← hsz]; rfl
  generalize hslk : DataModel.ilp32.sizeOf lk = sl
  have hsl : sizeAlign ctx.dm ctx.tenv (.int lk) = some (sl, sl) := by rw [hc.dm, ← hslk]; rfl
  -- the parameters
  have henter := upd_enter hc hfd hpf hidf hfn hr hq hw
  rw [hsz, hfr] at henter
  refine Run.bind (Run.act henter) ?_
  rintro _ m2 ⟨ip, ap, ir, ar, k1, k2, k3, k4, k5, rfl, k6⟩
  have hmem : (ip, ap) ∈ (⟨[(ir, ar), (ip, ap)], nf⟩ : Loc).objs := by simp
  -- the body
  have hbody : Run True (fun k => execStmt ctx' [("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)] k fd.body none) m2
      (Rets (PV ⟨[(ir, ar), (ip, ap)], nf⟩ f m m1 r)) := by
    subst hrr
    cases post with
    | false =>
      have hb : fd.body = .return (some (.assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {}
          (ty .ilp32 (.int lk))) (.var "p"))) (updNew .ilp32 chk lk op ck rk (.load (ty .ilp32 (.int lk))
          (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))))))) := by rw [← hfd]; rfl
      rw [hb] at hu ⊢
      refine exec_ret (ev_updAssign hc hko hch hrk ho k6 hmem rfl k1 hq k4 (ev_loadObj hc k6 hmem rfl k1 hq k4 hload) ?_ hz hst
        fun g hg => hu g (by simp [calleesS, callees, hg]))
      intro f1 m1' h1
      exact (ev_loc hc h1 (id := ir) (a := ar) (by simp) rfl (t := .int rk) rfl hsr k2 k5).mono
        fun _ _ ⟨g1, g2⟩ => ⟨f1, g1 ▸ hw, g2 ▸ h1, .refl f1 _⟩
    | true =>
      have hb : fd.body = .block [("o", ty .ilp32 (.int lk))] (.seq (.expr (.assign (ty .ilp32 (.int lk)) (.var "o")
          (.load (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))))))
          (.seq (.expr (.assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {}
          (ty .ilp32 (.int lk))) (.var "p"))) (updNew .ilp32 chk lk op ck rk (.load (ty .ilp32 (.int lk)) (.var "o")))))
          (.return (some (.load (ty .ilp32 (.int lk)) (.var "o")))))) := by rw [← hfd]; rfl
      rw [hb] at hu ⊢
      refine run_plain (d := fun f => act (allocObjects ctx' _ [("o", ty .ilp32 (.int lk))]) >>= fun r =>
        execStmt ctx' r.1 f _ none >>= fun o => act (killAll r.2) >>= fun _ => pure o)
        (fun f => by rw [execStmt.eq_def]; rfl) Rets.plain ?_
      have e0 : ∀ env, allocObjects ctx' env [("o", ty .ilp32 (.int lk))] =
          allocStep ctx' (env, []) ("o", ty .ilp32 (.int lk)) := fun env => by
        show List.foldlM (allocStep ctx') _ _ = _
        simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
      refine Run.bind (Run.act (by rw [e0]; exact allocStep_loc hc k6 rfl (hslk ▸ sizeOf_pos lk) hsl)) ?_
      rintro _ m3 ⟨io, ao, l1, l2, rfl, l3⟩
      refine Run.bind (P := Rets fun v m1' => ∃ ao', PV ⟨[(io, ao'), (ir, ar), (ip, ap)], nf⟩ f
        m m1 old v m1') ?_ ?_
      · -- the old value is kept
        refine exec_expr_seq (P := fun _ m4 => ∃ co v, VR f m.allocs.length old v ∧ IsLoc sl { ao with bytes := co } ∧
          Holds ctx' (.int lk) v sl co ∧
          RX ⟨[(io, { ao with bytes := co }), (ir, ar), (ip, ap)], nf⟩ f m m4) ?_ ?_
        · have := ev_updOld hc hxo l3 l2 (ip := ip) (ap := ap) (by simp) (by rw [hslk]; exact l1) (env := [("r", ⟨.alloc ir, ar.base⟩),
            ("p", ⟨.alloc ip, ap.base⟩)]) rfl k1 hq k4 hload
          rw [hslk] at this; exact this
        · rintro _ m4 ⟨co, vo, n0, n1, n2, n3⟩
          have hold : ∀ {f1 m1 m1'}, RX ⟨[(io, { ao with bytes := co }), (ir, ar), (ip, ap)], nf⟩ f1 m1 m1' →
              Ext f m f1 m1 → Ev True ctx' _ (.load (ty .ilp32 (.int lk)) (.var "o")) m1'
                (PV ⟨[(io, { ao with bytes := co }), (ir, ar), (ip, ap)], nf⟩ f1 m1 m1 old) := fun {f1 m1 m1'} h1 hx1 =>
            (ev_loc hc h1 (id := io) (a := { ao with bytes := co }) (by simp) (env :=
              ("o", ⟨.alloc io, ao.base⟩) :: [("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)]) rfl
              (t := .int lk) rfl hsl n1 n2).mono fun _ _ ⟨g1, g2⟩ => ⟨f1, g1 ▸ n0.at hx1, g2 ▸ h1, .refl f1 m1⟩
          refine exec_expr_seq (ev_updAssign hc hko hch hrk ho n3 (ip := ip) (ap := ap) (by simp) rfl k1 hq k4 (hold n3 (.refl f m)) ?_ hz hst
            fun g hg => hu g (by simp [calleesS, callees, hg])) ?_
          · intro f1 m1' h1
            exact (ev_loc hc h1 (id := ir) (a := ar) (by simp) rfl (t := .int rk) rfl hsr k2 k5).mono
              fun _ _ ⟨g1, g2⟩ => ⟨f1, g1 ▸ hw, g2 ▸ h1, .refl f1 _⟩
          · rintro _ m5 ⟨f1, -, o1, o2⟩
            refine exec_ret ((hold o1 o2).mono fun w m6 h => ⟨_, .trans o2 h⟩)
      · rintro _ m4 ⟨v, rfl, ao', f1, n1, n2, n3⟩
        refine Run.bind (P := fun _ m1' => m1' = [io].foldl Mem.kill m4)
          (Run.act (.ok (x := killAll [io]) (a := ()) rfl rfl)) ?_
        rintro _ _ rfl
        exact Run.pure ⟨v, rfl, f1, n1, n2.killLoc l2, n3⟩
  refine Run.andThen hbody ?_
  rintro _ m3 ⟨v, rfl, f1, l1, l2, l3⟩
  have hret : fd.ret = ty .ilp32 (.int lk) := by rw [← hfd]; rfl
  have hfrm : m3.frames - nf = m1.frames := by
    have : m3.frames = m1.frames + nf := l2.mr.frames
    omega
  have l4 : RX ⟨[(ir, ar), (ip, ap)], 0⟩ f1 m1 { m3 with frames := m3.frames - nf } := l2.locFrames (by omega)
  have l5 := (l4.killLoc (by simp; exact k3)).killLoc (by simp)
  refine .ok (a := v) (m' := [ir, ip].foldl Mem.kill { m3 with frames := m3.frames - nf }) ?_ ⟨f1, l1, l5, l3⟩
  simp only [leaveFun, popFrame, killAll, modify, modifyGet, MonadStateOf.modifyGet, bind, StateT.bind, Except.bind,
    StateT.modifyGet, pure, Except.pure, StateT.pure, hfr, hret, retCheck_int hkr hmr l1]

end

/-! ## The number of a `case` label -/

/-- The number, counted from `i`, of the first constant that `x`
represents, or 0. -/
def selIdx (x : Nat) : Nat → List Int → Int
  | _, [] => 0
  | i, c :: cs => if x = rep c then (i : Int) else selIdx x (i + 1) cs

theorem selIdx_range (x : Nat) : ∀ (cs : List Int) (i : Nat), i + cs.length < 2147483648 → inI32 (selIdx x i cs)
  | [], _, _ => by unfold selIdx inI32; omega
  | c :: cs, i, h => by
    simp only [List.length_cons] at h
    unfold selIdx
    split
    · unfold inI32; omega
    · exact selIdx_range x cs (i + 1) (by omega)

/-- What `selE` computes. -/
theorem selE_ok {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : ∀ (cs : List Int) (i : Nat),
    i + cs.length < 2147483648 →
    ok (fun _ => none) [("v", .l (some a) (some b))] (selE (.var "v") i cs) ∧
      ev (fun _ => none) [("v", .l (some a) (some b))] (selE (.var "v") i cs) =
        .i (selIdx (a + 4294967296 * b) i cs)
  | [], _, _ => by
    unfold selE selIdx
    exact ⟨.inr ⟨rfl, by unfold inI32; omega⟩, rfl⟩
  | c :: cs, i, h => by
    simp only [List.length_cons] at h
    obtain ⟨h1, h2⟩ := selE_ok ha hb cs (i + 1) (by omega)
    have hl := rep_lt c
    have e : (c % 2 ^ 64).toNat = rep c := rfl
    have e32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    have hi : ok (fun _ => none) [("v", .l (some a) (some b))] (.intConst .int (i : Nat)) :=
      .inr ⟨rfl, by unfold inI32; omega⟩
    have hv : ev (fun _ => none) [("v", .l (some a) (some b))] (.intConst .int (i : Nat)) = .i i := rfl
    have hc : ok (fun _ => none) [("v", .l (some a) (some b))]
          (.logAnd (.cmp .eq .uint (.load U (word (.var "v") "lo")) (.intConst .uint (rep c % 2 ^ 32 : Nat)))
            (.cmp .eq .uint (.load U (word (.var "v") "hi")) (.intConst .uint (rep c / 2 ^ 32 : Nat)))) ∧
        ev (fun _ => none) [("v", .l (some a) (some b))]
          (.logAnd (.cmp .eq .uint (.load U (word (.var "v") "lo")) (.intConst .uint (rep c % 2 ^ 32 : Nat)))
            (.cmp .eq .uint (.load U (word (.var "v") "hi")) (.intConst .uint (rep c / 2 ^ 32 : Nat)))) =
          ofProp (a + 4294967296 * b = rep c) := by
      rw [e32]
      constructor
      · simp [ok, ev, readV, word, HV.cmp, cmpU, List.lookup, HV.num, ofProp, U, tag,
          -Int.natCast_ediv, -Int.natCast_emod]
        omega
      · have hlo : ev (fun _ => none) [("v", .l (some a) (some b))] (.cmp .eq .uint (.load U (word (.var "v") "lo"))
            (.intConst .uint (rep c % 4294967296 : Nat))) = ofProp (a = rep c % 4294967296) := by
          simp [ev, readV, word, HV.cmp, cmpU, List.lookup, U, tag, -Int.natCast_ediv, -Int.natCast_emod]
        have hhi : ev (fun _ => none) [("v", .l (some a) (some b))] (.cmp .eq .uint (.load U (word (.var "v") "hi"))
            (.intConst .uint (rep c / 4294967296 : Nat))) = ofProp (b = rep c / 4294967296) := by
          simp [ev, readV, word, HV.cmp, cmpU, List.lookup, U, tag, -Int.natCast_ediv, -Int.natCast_emod]
        show ofProp _ = ofProp _
        unfold ofProp
        congr 1
        refine ite_congr' ?_
        rw [hlo, hhi, truth_ofProp, truth_ofProp]
        omega
    unfold selE selIdx
    simp only [e]
    refine ⟨⟨hc.1, by rw [hc.2]; trivial, fun _ => hi, fun _ => h1⟩, ?_⟩
    rw [ev, sel_eq]
    by_cases hx : a + 4294967296 * b = rep c
    · rw [ite_eq_left (by rw [hc.2]; exact truth_ofProp.2 hx), ite_eq_left hx, hv]
    · rw [ite_eq_right (by rw [hc.2]; exact fun h => hx (truth_ofProp.1 h)), ite_eq_right hx, h2]

/-- The specification of `Gen.sel`. -/
def selS (cs : List Int) : HFn where
  ty := .function I [S] false
  pre | [.l a b] => a < 4294967296 ∧ b < 4294967296 | _ => False
  val | [.l a b] => .i (selIdx (a + 4294967296 * b) 1 cs) | _ => .i 0

theorem sel_ok {cs : List Int} (hl : cs.length < 2147483647) :
    FnOk (fun _ => none) ((Gen.sel cs).fn .ilp32 chk) (selS cs) := by
  refine fnOk rfl (by simp [Gen.fn]) (by simp [Gen.fn, I]) (by simp [Gen.fn]; decide) fun args ha => ?_
  match args, ha with
  | [.l a b], ha =>
    obtain ⟨h1, h2⟩ := selE_ok ha.1 ha.2 cs 1 (by omega)
    refine ⟨rfl, rfl, h1, ?_⟩
    exact congrArg End.ret h2

theorem selIdx_mem {k : IntKind} (hk : wide .ilp32 k = true) {x : Int} (hx : DataModel.ilp32.inRange k x) :
    ∀ (cs : List Int) (i : Nat), (∀ c ∈ cs, DataModel.ilp32.inRange k c) →
      selIdx (rep x) i cs = if x ∈ cs then ((cs.idxOf x + i : Nat) : Int) else 0
  | [], _, _ => rfl
  | c :: cs, i, h => by
    unfold selIdx
    have hc := h c List.mem_cons_self
    by_cases hxc : x = c
    · subst hxc
      simp
    · have : rep x ≠ rep c := fun e => hxc (rep_inj (wide_iff.1 hk) hx hc e)
      rw [ite_eq_right this, selIdx_mem hk hx cs (i + 1) fun d hd => h d (List.mem_cons_of_mem _ hd)]
      have e : (x ∈ c :: cs) ↔ x ∈ cs := by simp [hxc]
      by_cases hm : x ∈ cs
      · rw [ite_eq_left hm, ite_eq_left (e.2 hm), List.idxOf_cons]
        have : (c == x) = false := by simpa using fun e => hxc e.symm
        rw [this]
        show ((cs.idxOf x + (i + 1) : Nat) : Int) = ((cs.idxOf x + 1 + i : Nat) : Int)
        congr 1; omega
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm (e.1 h))]

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc} [hL : Spare L X used gs ctx ctx']

local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X

/-- A call of `Gen.sel` gives the number of the constant that the value is, or 0. -/
theorem sel_run (hc : CtxR chk used gs ctx ctx') {cs : List Int} (hl : cs.length < 2147483647) (hg : Gen.sel cs ∈ gs)
    {k : IntKind} (hk : wide .ilp32 k = true) {x : Int} (hcs : ∀ c ∈ cs, DataModel.ilp32.inRange k c)
    {f : AllocId → AllocId} {ms m1 m1' : Mem} {w : Value} (h1 : IR k x w) (h2 : PM f ms m1 m1') :
    ∃ p, ctx'.funPtrs.lookup (Gen.sel cs).name = some p ∧
      Run L (fun f => callFun ctx' f ((Gen.sel cs).ty .ilp32) (.ptr p) [w]) m1' fun w m2' =>
        w = .int .int (if x ∈ cs then ((cs.idxOf x + 1 : Nat) : Int) else 0) ∧ PM f ms m1 m2' := by
  obtain ⟨p, hp, hcall⟩ := (sel_ok hl).calls hc.tc (F := fun _ => none) nofun (hc.gens _ hg).1
  refine ⟨p, hp, ?_⟩
  have hrl := rep_lt x
  obtain ⟨f1, hr1, -⟩ := id h2
  refine ((hcall [pr (rep x)] [w] ⟨by omega, by omega⟩ ⟨h1.ha hk, trivial⟩ m1' h2.base).strong
    (hr1.fine (used := used) (gs := gs) (.inr (List.mem_map_of_mem hg)) hp _ _)).mono ?_
  rintro v m2' ⟨k1, k2⟩
  refine ⟨?_, h2.dead k2⟩
  have e : (selS cs).val [pr (rep x)] = .i (selIdx (rep x) 1 cs) := by
    show HV.i (selIdx (rep x % 4294967296 + 4294967296 * (rep x / 4294967296)) 1 cs) = _
    rw [words_id]
  rw [e] at k1
  rw [k1.1, selIdx_mem hk h1.1 cs 1 hcs]

theorem Ev_sel (hc : CtxR chk used gs ctx ctx') {cs : List Int} (hl : cs.length < 2147483647) (hg : Gen.sel cs ∈ gs)
    {k : IntKind} (hk : wide .ilp32 k = true) {x : Int} (hcs : ∀ c ∈ cs, DataModel.ilp32.inRange k c) {env : Env}
    {e' : Expr} {m : Mem} {f : AllocId → AllocId} {ms m1 : Mem}
    (he : Ev L ctx' env e' m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Ev L ctx' env ((Gen.sel cs).call .ilp32 [e']) m fun w m1' =>
      w = .int .int (if x ∈ cs then ((cs.idxOf x + 1 : Nat) : Int) else 0) ∧ PM f ms m1 m1' := by
  obtain ⟨p, -, hp, -⟩ := (hc.gens _ hg).1.ptr
  refine Run.succ (d := fun f => evalRv ctx' env f (.funcAddr (Gen.sel cs).name) >>= fun fv =>
    evalArgs ctx' env f [e'] >>= fun vs => callFun ctx' f ((Gen.sel cs).ty .ilp32) fv vs)
    (fun f => by unfold Gen.call; rw [evalRv]) ?_
  refine Run.bind (P := fun v m' => v = .ptr p ∧ m' = m) (Run.succ (d := fun _ => act (funcVal ctx' _))
    (fun f => by rw [evalRv]) (Run.act (.ok (by
      have hp : ctx'.funPtrs.lookup (Gen.sel cs).name = some p := hp
      simp only [funcVal, hp]; rfl) ⟨rfl, rfl⟩))) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Run.bind (args1 he) ?_
  rintro _ m1' ⟨w, rfl, h1, h2⟩
  obtain ⟨p', hp', hrun⟩ := sel_run (L := L) hc hl hg hk hcs h1 h2
  obtain rfl : p' = p := by
    have hp : ctx'.funPtrs.lookup (Gen.sel cs).name = some p := hp
    rw [hp] at hp'; cases hp'; rfl
  exact hrun

end

end safecc.Front.Wide
