-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.FpRun
import safecc.Front.Sem.FastStore
import safecc.C.InterpMono
import safecc.Front.Sem.Order

/-!
# The run of a function for floating-point arithmetic is right

- `run_hom`: a run on one memory does what it does on another, where the
  operations do (`Hom`): on an `FMem` what it does on the `Mem` that this stands
  for (`fast_hom`).
- `sounds`: what a run on a `Mem` gives, the interpreter of the core
  semantics gives, and the allocations before it are as they were (`Ext`).
- `fpStore_ok`: the storage of the operations that the evaluator computes
  (`fpStore`) is that of the program (`callStore`).
-/

namespace safecc.Front.Sem.FpRun

open safecc.C

/-! ## Two memories with the same operations -/

section
variable {M M' : Type}

/-- The operations on `M'` do on `μ m` what those on `M` do on `m`. -/
structure Hom (O : MOps M) (O' : MOps M') (μ : M → M') : Prop where
  load : ∀ m p n a, O'.load (μ m) p n a = O.load m p n a
  store : ∀ n0 m p bs a, O'.store n0 (μ m) p bs a = (O.store n0 m p bs a).map μ
  alloc : ∀ m s a i, O'.alloc (μ m) s a i = (O.alloc m s a i).map fun r => (μ r.1, r.2)
  kill : ∀ n0 m id, O'.kill n0 (μ m) id = (O.kill n0 m id).map μ
  base : ∀ m id, O'.base (μ m) id = O.base m id
  frames : ∀ m, O'.frames (μ m) = O.frames m
  setFrames : ∀ m n, O'.setFrames (μ m) n = μ (O.setFrames m n)
  ptrAdd : ∀ m p n s, O'.ptrAdd (μ m) p n s = O.ptrAdd m p n s
  ptrEq : ∀ m p q, O'.ptrEq (μ m) p q = O.ptrEq m p q
  size : ∀ m, O'.size (μ m) = O.size m
  dead : ∀ m n x, O'.dead (μ m) n x = O.dead m n x

/-- The step `y` does on `μ m` what `x` does on `m`. -/
def HR (μ : M → M') {α : Type} (x : F M α) (y : F M' α) : Prop :=
  ∀ m, y (μ m) = (x m).map fun r => (r.1, μ r.2)

variable {μ : M → M'} {α β : Type}

theorem HR.ret (a : α) : HR μ (ret a) (ret a) := fun _ => rfl
theorem HR.fail : HR μ (fail : F M α) fail := fun _ => rfl
theorem HR.lft (o : Option α) : HR μ (lft o) (lft o) := fun m => by cases o <;> rfl

theorem HR.seq {x : F M α} {y : F M' α} {f : α → F M β} {g : α → F M' β} (h : HR μ x y) (h' : ∀ a, HR μ (f a) (g a)) :
    HR μ (seq x f) (seq y g) := fun m => by
  unfold FpRun.seq
  rw [h m]
  cases x m with
  | none => rfl
  | some r => exact h' r.1 r.2

variable {O : MOps M} {O' : MOps M'} {ctx : Ctx Stmt} {n0 : Nat}

theorem loadF_hom (h : Hom O O' μ) (t : CType) (p : Pointer) : HR μ (loadF O ctx t p) (loadF O' ctx t p) := fun m => by
  unfold loadF
  rcases sizeAlign ctx.dm ctx.tenv t with _ | ⟨s, a⟩
  · rfl
  · dsimp only
    rw [h.load]
    cases O.load m p s a with
    | none => rfl
    | some bs => dsimp only; cases decV ctx t bs <;> rfl

theorem storeF_hom (h : Hom O O' μ) (t : CType) (p : Pointer) (v : Value) :
    HR μ (storeF O ctx n0 t p v) (storeF O' ctx n0 t p v) := fun m => by
  unfold storeF
  rcases sizeAlign ctx.dm ctx.tenv t with _ | ⟨s, a⟩
  · rfl
  · dsimp only
    rcases encV ctx t s v with _ | bs
    · rfl
    · dsimp only
      rw [h.store]
      cases O.store n0 m p bs a <;> rfl

theorem allocF_hom (h : Hom O O' μ) : ∀ (ds : List (Ident × CType)) (r : Env × List AllocId),
    HR μ (allocF O ctx ds r) (allocF O' ctx ds r)
  | [], r => HR.ret r
  | (x, t) :: ds, (env, ids) => fun m => by
    unfold allocF
    rcases sizeAlign ctx.dm ctx.tenv t with _ | ⟨s, a⟩
    · rfl
    · dsimp only
      rw [h.alloc]
      rcases O.alloc m s a (Interp.readable t s) with _ | ⟨m1, id, base⟩
      · rfl
      · exact allocF_hom h ds _ m1

theorem killF_hom (h : Hom O O' μ) : ∀ ids : List AllocId, HR μ (killF O n0 ids) (killF O' n0 ids)
  | [] => HR.ret ()
  | id :: ids => fun m => by
    unfold killF
    rw [h.kill]
    cases O.kill n0 m id with
    | none => rfl
    | some m1 => exact killF_hom h ids m1

theorem argsF_hom (h : Hom O O' μ) (env : Env) : ∀ l : List ((Ident × CType) × Value),
    HR μ (argsF O ctx n0 env l) (argsF O' ctx n0 env l)
  | [] => HR.ret ()
  | ((x, t), v) :: l => by
    unfold argsF
    cases env.lookup x with
    | none => exact HR.fail
    | some p => exact HR.seq (storeF_hom h _ _ _) fun _ => argsF_hom h env l

theorem enterF_hom (h : Hom O O' μ) (fty : CType) (fv : Value) (args : List Value) :
    HR μ (enterF O ctx n0 fty fv args) (enterF O' ctx n0 fty fv args) := fun m => by
  unfold enterF
  cases fv with
  | ptr p =>
    dsimp only
    cases p.prov with
    | empty => rfl
    | alloc id =>
      dsimp only
      rw [h.base, h.frames]
      rcases ctx.funcs.lookup id with _ | f
      · rfl
      rcases O.base m id with _ | b
      · rfl
      dsimp only
      rw [h.setFrames]
      split
      · exact HR.seq (allocF_hom h _ _) (fun r => HR.seq (argsF_hom h _ _) fun _ => HR.ret _) _
      · rfl
  | _ => rfl

theorem leaveF_hom (h : Hom O O' μ) (f : FunDef) (ids : List AllocId) (out : Outcome) :
    HR μ (leaveF O ctx n0 f ids out) (leaveF O' ctx n0 f ids out) := fun m => by
  unfold leaveF
  rw [h.frames, h.setFrames, killF_hom h ids]
  rcases killF O n0 ids (O.setFrames m (O.frames m - ctx.platform.frame f.name)) with _ | ⟨⟨⟩, m1⟩
  · rfl
  · dsimp only [Option.map_some]
    rcases out with _ | _ | _ | (_ | v) | _ <;> dsimp only <;> first | rfl | (split <;> rfl)

/-- The functions of the run, with the fuel `fuel`. -/
structure Homs (O : MOps M) (O' : MOps M') (μ : M → M') (ctx : Ctx Stmt) (n0 fuel : Nat) : Prop where
  lv : ∀ env e, HR μ (lvF O ctx n0 env fuel e) (lvF O' ctx n0 env fuel e)
  rv : ∀ env e, HR μ (rvF O ctx n0 env fuel e) (rvF O' ctx n0 env fuel e)
  arg : ∀ env es, HR μ (argF O ctx n0 env fuel es) (argF O' ctx n0 env fuel es)
  call : ∀ t fv vs, HR μ (callF O ctx n0 fuel t fv vs) (callF O' ctx n0 fuel t fv vs)
  st : ∀ env s, HR μ (stF O ctx n0 env fuel s) (stF O' ctx n0 env fuel s)

theorem homs (h : Hom O O' μ) : ∀ fuel, Homs O O' μ ctx n0 fuel
  | 0 => ⟨fun _ _ => HR.fail, fun _ _ => HR.fail, fun _ _ => HR.fail, fun _ _ _ => HR.fail, fun _ _ => HR.fail⟩
  | fuel + 1 => by
    have ih := homs h fuel
    refine ⟨fun env e => ?_, fun env e => ?_, fun env es => ?_, fun t fv vs => ?_, fun env s => ?_⟩
    · unfold lvF
      cases e <;> dsimp only <;> first
        | exact HR.lft _
        | exact HR.seq (ih.rv _ _) fun _ => HR.lft _
        | exact HR.seq (ih.lv _ _) fun _ => HR.lft _
        | exact HR.fail
    · unfold rvF
      cases e <;> try dsimp only
      case intConst => exact HR.lft _
      case load => exact HR.seq (ih.lv _ _) fun _ => loadF_hom h _ _
      case addrOf => exact HR.seq (ih.lv _ _) fun _ => HR.ret _
      case decay => exact HR.seq (ih.lv _ _) fun _ => HR.ret _
      case funcAddr => exact HR.lft _
      case unop => exact HR.seq (ih.rv _ _) fun _ => HR.lft _
      case lnot => exact HR.seq (ih.rv _ _) fun _ => HR.lft _
      case binop => exact HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun _ => HR.seq (ih.rv _ _) fun _ => HR.lft _
      case cmp => exact HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun _ => HR.seq (ih.rv _ _) fun _ => HR.lft _
      case ptrAdd =>
        refine HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun p => HR.seq (ih.rv _ _) fun _ =>
          HR.seq (HR.lft _) fun n => HR.seq (HR.lft _) fun r => fun m => ?_
        rw [h.ptrAdd]; cases O.ptrAdd m p n r.1 <;> rfl
      case nullPtr => exact HR.ret _
      case ptrCmp op _ _ =>
        cases op <;> try exact HR.fail
        refine HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun p => HR.seq (ih.rv _ _) fun _ =>
          HR.seq (HR.lft _) fun q => fun m => ?_
        rw [h.ptrEq]; cases O.ptrEq m p q <;> rfl
      case cast => exact HR.seq (ih.rv _ _) fun _ => HR.lft _
      case logAnd =>
        refine HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun b => ?_
        cases b
        · exact HR.ret _
        · exact HR.seq (ih.rv _ _) fun _ => HR.lft _
      case logOr =>
        refine HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun b => ?_
        cases b
        · exact HR.seq (ih.rv _ _) fun _ => HR.lft _
        · exact HR.ret _
      case cond => exact HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun _ => ih.rv _ _
      case assign =>
        exact HR.seq (ih.lv _ _) fun _ => HR.seq (ih.rv _ _) fun _ => HR.seq (storeF_hom h _ _ _) fun _ => loadF_hom h _ _
      case assignOp =>
        exact HR.seq (ih.lv _ _) fun _ => HR.seq (ih.rv _ _) fun _ => HR.seq (loadF_hom h _ _) fun _ =>
          HR.seq (HR.lft _) fun _ => HR.seq (HR.lft _) fun _ => HR.seq (HR.lft _) fun _ =>
          HR.seq (storeF_hom h _ _ _) fun _ => HR.ret _
      case comma => exact HR.seq (ih.rv _ _) fun _ => ih.rv _ _
      case call => exact HR.seq (ih.rv _ _) fun _ => HR.seq (ih.arg _ _) fun _ => ih.call _ _ _
      all_goals exact HR.fail
    · unfold argF
      cases es with
      | nil => exact HR.ret _
      | cons e es => exact HR.seq (ih.rv _ _) fun _ => HR.seq (ih.arg _ _) fun _ => HR.ret _
    · unfold callF
      exact HR.seq (enterF_hom h _ _ _) fun _ => HR.seq (ih.st _ _) fun _ => leaveF_hom h _ _ _
    · unfold stF
      split
      · exact HR.ret _
      · exact HR.seq (ih.rv _ _) fun _ => HR.ret _
      · refine HR.seq (ih.st _ _) fun o => ?_
        cases o <;> first | exact ih.st _ _ | exact HR.ret _
      · exact HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun _ => ih.st _ _
      · refine HR.seq (ih.rv _ _) fun _ => HR.seq (HR.lft _) fun b => ?_
        cases b
        · exact HR.ret _
        · refine HR.seq (ih.st _ _) fun o => ?_
          cases o <;> first | exact HR.seq (ih.rv _ _) fun _ => ih.st _ _ | exact HR.ret _
      · exact HR.ret _
      · exact HR.ret _
      · exact HR.ret _
      · exact HR.seq (ih.rv _ _) fun _ => HR.ret _
      · exact HR.seq (allocF_hom h _ _) fun _ => HR.seq (ih.st _ _) fun _ => HR.seq (killF_hom h _) fun _ => HR.ret _
      · refine HR.seq (HR.lft _) fun p => fun m => ?_
        rename_i t
        rcases sizeAlign ctx.dm ctx.tenv t with _ | ⟨s, a⟩
        · rfl
        · dsimp only
          rw [h.store]
          cases O.store n0 m p (Interp.staleBytes t s) a <;> rfl
      · exact HR.fail

/-- **The run of an operation does the same on both memories.** -/
theorem run_hom (h : Hom O O' μ) (fuel : Nat) (ctx : Ctx Stmt) (o : FOp) (m : M) :
    run O' fuel ctx o (μ m) = (run O fuel ctx o m).map μ := by
  unfold run
  split
  · rfl
  · rfl
  · split
    · rfl
    · dsimp only
      rw [h.size, h.frames, (homs h fuel).call]
      split
      · rename_i hn
        rw [Option.map_eq_none_iff.1 hn]
        rfl
      · rename_i w m1 hs
        obtain ⟨⟨w', m2⟩, hr, he⟩ := Option.map_eq_some_iff.1 hs
        cases he
        rw [hr]
        dsimp only
        rw [h.frames, h.dead]
        split <;> rfl

end

theorem toOption_map {α β : Type} (x : Except UB α) (f : α → β) : (x.map f).toOption = x.toOption.map f := by
  cases x <;> rfl

/-- The operations of the fast memory are those of the memory that it stands
for. -/
theorem fast_hom : Hom fastOps memOps FMem.mem where
  load m p n a := by simp only [memOps, fastOps, FMem.loadBytes_eq]
  store n0 m p bs a := by
    simp only [memOps, fastOps]
    split
    · rw [← FMem.storeBytes_eq]; exact toOption_map _ _
    · rfl
  alloc m s a i := by
    simp only [memOps, fastOps, FMem.alloc_eq, Option.map_map]
    cases h : m.alloc s a i with
    | none => rfl
    | some r =>
      obtain ⟨m', id, b⟩ := r
      simp only [Option.map_some, Function.comp_def, FMem.alloc_base h]
  kill n0 m id := by
    simp only [memOps, fastOps]
    split
    · rw [← FMem.kill_eq]; rfl
    · rfl
  base m id := by
    simp only [memOps, fastOps, FMem.mem_get, Option.map_map]; rfl
  frames _ := rfl
  setFrames _ _ := rfl
  ptrAdd m p n s := by simp only [memOps, fastOps, FMem.ptrAdd_eq]
  ptrEq m p q := by simp only [memOps, fastOps, FMem.ptrEq_eq]
  size m := by simp [memOps, fastOps, FMem.mem]
  dead m n x := by
    simp only [memOps, fastOps, FMem.mem_get]
    rw [show m.mem.allocs.length = m.allocs.size by simp [FMem.mem]]
    congr 1
    funext i
    cases m.allocs[n + i]? with
    | none => rfl
    | some a => simp [FAlloc.a, FMem.mem]

/-! ## The core semantics -/

section
variable {ctx : Ctx Stmt} {n0 : Nat} {α β : Type}

/-- The memory `m'` is `m` after a run: the allocations before it are as they
were. -/
structure Ext (n0 : Nat) (m m' : Mem) : Prop where
  len : m.allocs.length ≤ m'.allocs.length
  old : ∀ i, i < n0 → m'.allocs[i]? = m.allocs[i]?
  limit : m'.limit = m.limit
  events : m'.events = m.events
  place : m'.place = m.place
  floor : m'.floor = m.floor
  devs : m'.devs = m.devs

theorem Ext.refl (n0 : Nat) (m : Mem) : Ext n0 m m := ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ext.trans {m1 m2 m3 : Mem} (h : Ext n0 m1 m2) (h' : Ext n0 m2 m3) : Ext n0 m1 m3 :=
  ⟨Nat.le_trans h.len h'.len, fun i hi => (h'.old i hi).trans (h.old i hi), h'.limit.trans h.limit,
    h'.events.trans h.events, h'.place.trans h.place, h'.floor.trans h.floor, h'.devs.trans h.devs⟩

/-- What the step `x` gives, the action `y` of the core semantics gives. -/
def AR (n0 : Nat) (x : F Mem α) (y : Act α) : Prop :=
  ∀ m a m', n0 ≤ m.allocs.length → x m = some (a, m') → y m = .ok (a, m') ∧ Ext n0 m m'

/-- The same for the interpreter, with a property of the value. -/
def SR (n0 : Nat) (x : F Mem α) (y : C.M α) (P : α → Prop) : Prop :=
  ∀ m a m', n0 ≤ m.allocs.length → x m = some (a, m') → y m = .ok (a, m') ∧ Ext n0 m m' ∧ P a

theorem AR.sr {x : F Mem α} {y : Act α} (h : AR n0 x y) : SR n0 x (act y) fun _ => True := fun m a m' hn hx => by
  obtain ⟨h1, h2⟩ := h m a m' hn hx
  exact ⟨by simp only [act, h1], h2, trivial⟩

theorem AR.lft {o : Option α} {y : Act α} (h : ∀ a, o = some a → ∀ m, y m = .ok (a, m)) : AR n0 (lft o) y :=
  fun m a m' _ hx => by
    cases o with
    | none => cases hx
    | some b => cases hx; exact ⟨h _ rfl m, Ext.refl _ _⟩

theorem AR.seq {x : F Mem α} {y : Act α} {f : α → F Mem β} {g : α → Act β} (h : AR n0 x y)
    (h' : ∀ a, AR n0 (f a) (g a)) : AR n0 (seq x f) (y >>= g) := fun m b m' hn hx => by
  unfold FpRun.seq at hx
  split at hx
  · rename_i a m1 h1
    obtain ⟨e1, x1⟩ := h _ _ _ hn h1
    obtain ⟨e2, x2⟩ := h' a _ _ _ (Nat.le_trans hn x1.len) hx
    exact ⟨by simp only [bind, StateT.bind, e1, Except.bind]; exact e2, x1.trans x2⟩
  · cases hx

theorem SR.ret (a : α) {P : α → Prop} (h : P a) : SR n0 (ret a) (pure a) P := fun m b m' _ hx => by
  cases hx; exact ⟨rfl, Ext.refl _ _, h⟩

theorem SR.fail {y : C.M α} {P : α → Prop} : SR n0 fail y P := fun _ _ _ _ hx => by cases hx

theorem SR.seq {x : F Mem α} {y : C.M α} {f : α → F Mem β} {g : α → C.M β} {P : α → Prop} {Q : β → Prop}
    (h : SR n0 x y P) (h' : ∀ a, P a → SR n0 (f a) (g a) Q) : SR n0 (seq x f) (y >>= g) Q := fun m b m' hn hx => by
  unfold FpRun.seq at hx
  split at hx
  · rename_i a m1 h1
    obtain ⟨e1, x1, p1⟩ := h _ _ _ hn h1
    obtain ⟨e2, x2, p2⟩ := h' a p1 _ _ _ (Nat.le_trans hn x1.len) hx
    exact ⟨by simp only [bind, StateT.bind, e1, Except.bind]; exact e2, x1.trans x2, p2⟩
  · cases hx

theorem SR.lft {o : Option α} {y : Act α} (h : ∀ a, o = some a → ∀ m, y m = .ok (a, m)) :
    SR n0 (lft o) (act y) fun _ => True := (AR.lft h).sr

theorem toOption_some {x : Except UB α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

/-- `simp` on the actions of the core semantics. -/
macro "act_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
      StateT.get, set, StateT.set, MonadStateOf.set, Interp.liftUB, Interp.sizeAlignOf, $ts,*])

theorem intOf_ok {k : IntKind} {v : Value} {x : Int} (h : intOf k v = some x) (m : Mem) :
    Interp.asIntOf k v m = .ok (x, m) := by
  unfold intOf at h
  split at h
  · split at h
    · rename_i hk; cases h; act_simp [Interp.asIntOf, hk]
    · cases h
  · cases h

theorem truthV_ok {v : Value} {b : Bool} (h : truthV v = some b) (m : Mem) : Interp.truth v m = .ok (b, m) := by
  unfold truthV at h
  split at h
  · cases h; act_simp [Interp.truth]
  · cases h

theorem memberOf_ok {ctx : Ctx Stmt} {p q : Pointer} {k : CompositeKind} {tag f : String}
    (h : memberOf ctx p k tag f = some q) (m : Mem) : Interp.memberPtr ctx p k tag f m = .ok (q, m) := by
  unfold memberOf at h
  unfold Interp.memberPtr
  cases hm : memberOffset? ctx.tenv k tag f with
  | none => rw [hm] at h; cases h
  | some r => rw [hm] at h; cases h; rfl

theorem ptrOf_ok {v : Value} {p : Pointer} (h : ptrOf v = some p) (m : Mem) : Interp.asPtr v m = .ok (p, m) := by
  unfold ptrOf at h
  split at h
  · cases h; rfl
  · cases h

theorem anyInt_ok {v : Value} {x : Int} (h : anyInt v = some x) (m : Mem) :
    Interp.asPromInt v m = .ok (x, m) ∧ Interp.asInt v m = .ok (x, m) := by
  unfold anyInt at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem rightOf_ok {op : DataModel.ArithOp} {k : IntKind} {v : Value} {x : Int} (h : rightOf op k v = some x) (m : Mem) :
    (if op.isShift then Interp.asPromInt v else Interp.asIntOf k v) m = .ok (x, m) := by
  unfold rightOf at h
  split at h
  · rename_i hs; rw [if_pos hs]; exact (anyInt_ok h m).1
  · rename_i hs; rw [if_neg hs]; exact intOf_ok h m

theorem unopV_ok {op : UnOp} {k : IntKind} {v w : Value} (h : unopV ctx op k v = some w) (m : Mem) :
    Interp.unopVal ctx op k v m = .ok (w, m) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  have := intOf_ok hx m
  cases op with
  | neg =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    act_simp [Interp.unopVal, this, toOption_some hz]
  | bnot => cases h; act_simp [Interp.unopVal, this]

theorem binopV_ok {op : DataModel.ArithOp} {k : IntKind} {a : Int} {v w : Value} (h : binopV ctx op k a v = some w) (m : Mem) :
    Interp.binopVal ctx op k a v m = .ok (w, m) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  have := rightOf_ok hx m
  unfold Interp.binopVal
  simp only [bind, StateT.bind, this, Except.bind, toOption_some hz]
  rfl

theorem castV_ok {t : CType} {v w : Value} (h : castV ctx t v = some w) (m : Mem) :
    Interp.castVal ctx t v m = .ok (w, m) := by
  unfold castV at h
  split at h
  · cases h; rename_i k _ _; cases k <;> rfl
  · unfold Interp.castVal
    split at h
    · rename_i s al hs
      split at h
      · cases h
      · rename_i hc
        cases h
        simp only [hs]
        rw [if_neg hc]; rfl
    · rename_i hs
      cases h
      simp only [hs]; rfl
  · cases h

theorem decV_ok {t : CType} {bs : List MemByte} {w : Value} (h : decV ctx t bs = some w) (m : Mem) :
    Interp.decodeVal ctx t bs m = .ok (w, m) := by
  unfold decV at h
  split at h
  · act_simp [Interp.decodeVal, toOption_some h]
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : m.decodePtr bs = .ok p := toOption_some hp
    act_simp [Interp.decodeVal, this]
  · cases h; rfl
  · cases h

theorem loadF_ok (t : CType) (p : Pointer) : AR n0 (loadF memOps ctx t p) (Interp.loadVal ctx t p) := by
  intro m v m' _ h
  unfold loadF at h
  split at h
  · cases h
  rename_i s a hs
  split at h
  · cases h
  rename_i bs hb
  obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  refine ⟨?_, Ext.refl _ _⟩
  have hb : m.loadBytes p s a = .ok bs := toOption_some hb
  have hw := decV_ok hw m
  unfold Interp.loadVal
  simp only [bind, StateT.bind, Interp.sizeAlignOf, hs, pure, StateT.pure, Except.pure, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Interp.liftUB, hb]
  unfold Interp.decodeVal at hw
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind] at hw
  cases t <;> exact hw

theorem Ext.set {m : Mem} {id : Nat} {a : Allocation} (h : n0 ≤ id) : Ext n0 m { m with allocs := m.allocs.set id a } :=
  ⟨by simp, fun i hi => by simp [List.getElem?_set, show id ≠ i by omega], rfl, rfl, rfl, rfl, rfl⟩

theorem store_ext {m m' : Mem} {p : Pointer} {bs : List MemByte} {a : Nat} (hp : isNew n0 p = true)
    (h : m.storeBytes p bs a = .ok m') : Ext n0 m m' := by
  obtain ⟨id, off, al, hc, -, -, rfl⟩ := storeBytes_ok h
  obtain ⟨a', -, hp', -⟩ := Mem.check_some hc
  refine Ext.set ?_
  unfold isNew at hp
  rw [hp'] at hp
  simpa using hp

theorem storeF_ok (t : CType) (p : Pointer) (v : Value) :
    AR n0 (storeF memOps ctx n0 t p v) (Interp.storeVal ctx t p v) := by
  intro m u m' _ h
  unfold storeF at h
  split at h
  · cases h
  rename_i s a hs
  split at h
  · cases h
  rename_i bs hb
  obtain ⟨m1, hm, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  simp only [memOps] at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hp
  have hm := toOption_some hm
  refine ⟨?_, store_ext hp hm⟩
  unfold encV at hb
  unfold Interp.storeVal
  simp only [bind, StateT.bind, Interp.sizeAlignOf, hs, pure, StateT.pure, Except.pure, Except.bind]
  split at hb
  · cases hb
    act_simp [hm]
  · cases hb
    act_simp [hm]
  · split at hb
    · rename_i hl
      cases hb
      act_simp [hm, hl]
    · cases hb
  · cases hb

theorem alloc_ext {m m' : Mem} {k : AllocKind} {s a id : Nat} {ro : Bool} {bs : List MemByte} (hn : n0 ≤ m.allocs.length)
    (h : m.alloc k s a ro bs = some (m', id)) : Ext n0 m m' := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨by simp, fun i hi => by simp [List.getElem?_append, show i < m.allocs.length by omega], rfl, rfl, rfl, rfl, rfl⟩
  · cases h

theorem allocF_ok : ∀ (ds : List (Ident × CType)) (r : Env × List AllocId),
    AR n0 (allocF memOps ctx ds r) (ds.foldlM (init := r) fun (env, ids) (x, t) => do
      let (s, a) ← Interp.sizeAlignOf ctx t
      let (id, base) ← Interp.allocObject s a (Interp.freshBytes t s)
      return ((x, ⟨.alloc id, base⟩) :: env, id :: ids))
  | [], r => fun m a m' _ h => by cases h; exact ⟨rfl, Ext.refl _ _⟩
  | (x, t) :: ds, (env, ids) => fun m a m' hn h => by
    unfold allocF at h
    split at h
    · cases h
    rename_i s al hs
    split at h
    · cases h
    rename_i m1 id base hal
    simp only [memOps] at hal
    obtain ⟨⟨m2, id'⟩, ha, he⟩ := Option.map_eq_some_iff.1 hal
    cases he
    have hx := alloc_ext hn ha
    obtain ⟨h1, h2⟩ := allocF_ok ds _ m2 a m' (Nat.le_trans hn hx.len) h
    refine ⟨?_, hx.trans h2⟩
    rw [List.foldlM_cons]
    have hstep : (do
        let (s, a) ← Interp.sizeAlignOf ctx t
        let (id, base) ← Interp.allocObject s a (Interp.freshBytes t s)
        return ((x, ⟨.alloc id, base⟩) :: env, id :: ids) : Act (Env × List AllocId)) m =
        .ok (((x, ⟨.alloc id', m2.allocs[id']!.base⟩) :: env, id' :: ids), m2) := by
      act_simp [hs, Interp.allocObject, Interp.freshBytes, ha]
    simp only [bind, StateT.bind] at hstep ⊢
    rw [hstep]
    exact h1

theorem killF_ok : ∀ (ids : List AllocId) (m m' : Mem), killF memOps n0 ids m = some ((), m') →
    m' = ids.foldl Mem.kill m ∧ Ext n0 m m'
  | [], m, m', h => by cases h; exact ⟨rfl, Ext.refl _ _⟩
  | id :: ids, m, m', h => by
    unfold killF at h
    split at h
    · cases h
    rename_i m1 hk
    simp only [memOps] at hk
    split at hk
    rotate_left
    · cases hk
    rename_i hi
    cases hk
    obtain ⟨h1, h2⟩ := killF_ok ids _ m' h
    refine ⟨h1, Ext.trans ?_ h2⟩
    exact ⟨by simp [Mem.kill], fun i hi' => by simp [Mem.kill, List.getElem?_modify, Nat.ne_of_gt (Nat.lt_of_lt_of_le hi' hi)], rfl, rfl, rfl, rfl, rfl⟩

theorem argsF_ok (env : Env) : ∀ l : List ((Ident × CType) × Value),
    AR n0 (argsF memOps ctx n0 env l) (forIn l PUnit.unit fun x _ => (match env.lookup x.1.1 with
      | some p => Interp.storeVal ctx x.1.2 p x.2 >>= fun _ => pure (.yield PUnit.unit)
      | none => (Interp.stuck "parameter" : Act Unit) >>= fun _ => pure (.yield PUnit.unit) : Act (ForInStep PUnit)))
  | [] => fun m a m' _ h => by cases h; exact ⟨rfl, Ext.refl _ _⟩
  | ((x, t), v) :: l => fun m a m' hn h => by
    unfold argsF at h
    cases hp : env.lookup x with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      dsimp only at h
      unfold seq at h
      split at h
      · rename_i u m1 h1
        obtain ⟨e1, x1⟩ := storeF_ok t p v _ _ _ hn h1
        obtain ⟨e2, x2⟩ := argsF_ok env l _ _ _ (Nat.le_trans hn x1.len) h
        refine ⟨?_, x1.trans x2⟩
        rw [List.forIn_cons]
        simp only [hp, bind, StateT.bind, e1, Except.bind, pure, StateT.pure, Except.pure]
        exact e2
      · cases h

theorem enterF_ok (fty : CType) (fv : Value) (args : List Value) :
    AR n0 (enterF memOps ctx n0 fty fv args) (Interp.enterFun ctx fty fv args) := by
  intro m r m' hn h
  unfold enterF at h
  split at h
  rotate_left
  · cases h
  rename_i p
  split at h
  · cases h
  rename_i id hp
  split at h
  rotate_left
  · cases h
  rename_i f b hf hb
  split at h
  rotate_left
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  change m.allocs[id]?.map (·.base) = some b at hb
  change m.frames + ctx.platform.frame f.name ≤ _ at h2
  change seq _ _ { m with frames := m.frames + ctx.platform.frame f.name } = _ at h
  obtain ⟨al, hal, hbase⟩ := Option.map_eq_some_iff.1 hb
  unfold seq at h
  split at h
  rotate_left
  · cases h
  rename_i r1 m1 e1
  obtain ⟨a1, x1⟩ := allocF_ok f.params ([], []) { m with frames := m.frames + ctx.platform.frame f.name } _ _ hn e1
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i u m2 e2
  obtain ⟨a2, x2⟩ := argsF_ok r1.1 (f.params.zip args) _ _ _ (Nat.le_trans hn x1.len) e2
  cases h
  have x0 : Ext n0 m { m with frames := m.frames + ctx.platform.frame f.name } :=
    ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, x0.trans (x1.trans x2)⟩
  have hlf : Interp.lookupFun ctx p m = .ok (f, { m with frames := m.frames + ctx.platform.frame f.name }) := by
    unfold Interp.lookupFun
    simp only [hp, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, hf, hal,
      show (al.base == p.addr) = true by rw [hbase]; simpa using h1, ↓reduceIte, Interp.pushFrame,
      show ¬ ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name by omega, set, StateT.set, MonadStateOf.set,
      StateT.pure]
  have hbp : Interp.bindParams ctx fty f.type f.params args { m with frames := m.frames + ctx.platform.frame f.name } =
      .ok (r1, m') := by
    unfold Interp.bindParams
    have hne : ¬ ((!callable f.type fty) = true ∨ (f.params.length != args.length) = true) := by simp [h3, h4]
    simp only [hne, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
    unfold Interp.allocObjects
    simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at a1 a2 ⊢
    rw [a1]
    dsimp only
    split
    · rename_i h; cases h.symm.trans a2
    · rename_i h; cases h.symm.trans a2; rfl
  unfold Interp.enterFun
  simp only [bind, StateT.bind, Interp.asPtr, pure, StateT.pure, Except.pure, Except.bind, hlf, hbp]

theorem retOk_ok {t : CType} {v : Value} (h : retOk t v = true) (m : Mem) : Interp.retCheck t v m = .ok ((), m) := by
  unfold retOk at h
  split at h
  · rw [beq_iff_eq] at h
    subst h
    unfold Interp.retCheck
    simp only [↓reduceIte]; rfl
  · rfl
  · cases h

theorem leaveF_ok (f : FunDef) (ids : List AllocId) (out : Outcome) :
    AR n0 (leaveF memOps ctx n0 f ids out) (Interp.leaveFun ctx f ids out) := by
  intro m v m' hn h
  unfold leaveF at h
  split at h
  · cases h
  rename_i m1 hk
  obtain ⟨rfl, x1⟩ := killF_ok _ _ _ hk
  simp only [memOps] at x1 h
  have x0 : Ext n0 m { m with frames := m.frames - ctx.platform.frame f.name } :=
    ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have key : ∀ {y : Act Value}, y (ids.foldl Mem.kill { m with frames := m.frames - ctx.platform.frame f.name }) = .ok (v, m') →
      ((Interp.popFrame ctx f : Act Unit) >>= fun _ => Interp.killAll ids >>= fun _ => y) m = .ok (v, m') := fun h => h
  unfold Interp.leaveFun
  split at h
  · split at h
    · rename_i hr
      cases h
      refine ⟨key ?_, x0.trans x1⟩
      simp only [bind, StateT.bind, retOk_ok hr, Except.bind]; rfl
    · cases h
  · split at h
    · rename_i hr
      cases h
      refine ⟨key ?_, x0.trans x1⟩
      simp only [hr, ↓reduceIte]; rfl
    · cases h
  · split at h
    · rename_i hr
      cases h
      refine ⟨key ?_, x0.trans x1⟩
      simp only [hr, ↓reduceIte]; rfl
    · cases h
  · cases h

/-- What a run gives, the interpreter gives, with the fuel `fuel`. -/
structure Sounds (ctx : Ctx Stmt) (n0 fuel : Nat) : Prop where
  lv : ∀ env e, SR n0 (lvF memOps ctx n0 env fuel e) (Interp.evalLv ctx env fuel e) fun _ => True
  rv : ∀ env e, SR n0 (rvF memOps ctx n0 env fuel e) (Interp.evalRv ctx env fuel e) fun _ => True
  arg : ∀ env es, SR n0 (argF memOps ctx n0 env fuel es) (Interp.evalArgs ctx env fuel es) fun _ => True
  call : ∀ t fv vs, SR n0 (callF memOps ctx n0 fuel t fv vs) (Interp.callFun ctx fuel t fv vs) fun _ => True
  st : ∀ env s, SR n0 (stF memOps ctx n0 env fuel s) (Interp.execStmt ctx env fuel s none) fun o => ∀ l, o ≠ .goto l

theorem lookupVar_ok {env : Env} {x : Ident} (p : Pointer) (h : (env.lookup x <|> ctx.globals.lookup x) = some p) (m : Mem) :
    Interp.lookupVar ctx env x m = .ok (p, m) := by
  unfold Interp.lookupVar; rw [h]; rfl

theorem sounds : ∀ fuel, Sounds ctx n0 fuel
  | 0 => ⟨fun _ _ => SR.fail, fun _ _ => SR.fail, fun _ _ => SR.fail, fun _ _ _ => SR.fail, fun _ _ => SR.fail⟩
  | fuel + 1 => by
    have ih := sounds fuel
    refine ⟨fun env e => ?_, fun env e => ?_, fun env es => ?_, fun t fv vs => ?_, fun env s => ?_⟩
    · unfold lvF Interp.evalLv
      cases e <;> dsimp only <;> first
        | exact SR.lft lookupVar_ok
        | exact SR.seq (ih.rv _ _) fun v _ => SR.lft fun p h m => ptrOf_ok h m
        | exact SR.seq (ih.lv _ _) fun v _ => SR.lft fun p h m => memberOf_ok h m
        | exact SR.fail
    · unfold rvF Interp.evalRv
      cases e <;> try dsimp only
      case intConst k v =>
        refine SR.lft fun a h m => ?_
        split at h
        · rename_i hr; rw [inRangeFast_eq] at hr; cases h; simp [Interp.constVal, hr]; rfl
        · cases h
      case load => exact SR.seq (ih.lv _ _) fun _ _ => (loadF_ok _ _).sr
      case addrOf => exact SR.seq (ih.lv _ _) fun _ _ => SR.ret _ trivial
      case decay => exact SR.seq (ih.lv _ _) fun _ _ => SR.ret _ trivial
      case funcAddr f =>
        refine SR.lft fun a h m => ?_
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
        unfold Interp.funcVal; rw [hp]; rfl
      case unop => exact SR.seq (ih.rv _ _) fun _ _ => SR.lft fun _ h m => unopV_ok h m
      case lnot =>
        refine SR.seq (ih.rv _ _) fun v _ => SR.lft fun a h m => ?_
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [Interp.lnotVal, bind, StateT.bind, truthV_ok hb, Except.bind]; rfl
      case binop =>
        exact SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => intOf_ok h m) fun _ _ => SR.seq (ih.rv _ _) fun _ _ =>
          SR.lft fun _ h m => binopV_ok h m
      case cmp =>
        refine SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => intOf_ok h m) fun _ _ => SR.seq (ih.rv _ _) fun _ _ =>
          SR.lft fun a h m => ?_
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [Interp.cmpVal, bind, StateT.bind, intOf_ok hb, Except.bind]; rfl
      case ptrAdd t _ _ =>
        refine SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => ptrOf_ok h m) fun p _ => SR.seq (ih.rv _ _) fun v2 _ => ?_
        intro m a m' _ h
        unfold seq lft at h
        cases hn : anyInt v2 with
        | none => simp [hn] at h
        | some n =>
        simp only [hn] at h
        cases hs : sizeAlign ctx.dm ctx.tenv t with
        | none => simp [hs] at h
        | some r =>
        obtain ⟨s, al⟩ := r
        simp only [hs] at h
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        refine ⟨?_, Ext.refl _ _, trivial⟩
        act_simp [act, Interp.ptrAddVal, (anyInt_ok hn m).2, hs, Mem.move_of (toOption_some hq)]
      case nullPtr => exact SR.ret _ trivial
      case ptrCmp op _ _ =>
        cases op <;> try exact SR.fail
        refine SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => ptrOf_ok h m) fun p _ => SR.seq (ih.rv _ _) fun v2 _ => ?_
        intro m a m' _ h
        unfold seq lft at h
        cases hq : ptrOf v2 with
        | none => simp [hq] at h
        | some q =>
        simp only [hq] at h
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        refine ⟨?_, Ext.refl _ _, trivial⟩
        act_simp [act, Interp.ptrCmpVal, ptrOf_ok hq m, toOption_some hb]
      case cast => exact SR.seq (ih.rv _ _) fun _ _ => SR.lft fun _ h m => castV_ok h m
      case logAnd =>
        refine SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => truthV_ok h m) fun b _ => ?_
        cases b
        · exact SR.ret _ trivial
        · refine SR.seq (ih.rv _ _) fun v _ => SR.lft fun a h m => ?_
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
          simp only [Interp.truthVal, bind, StateT.bind, truthV_ok hb, Except.bind]; rfl
      case logOr =>
        refine SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => truthV_ok h m) fun b _ => ?_
        cases b
        · refine SR.seq (ih.rv _ _) fun v _ => SR.lft fun a h m => ?_
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
          simp only [Interp.truthVal, bind, StateT.bind, truthV_ok hb, Except.bind]; rfl
        · exact SR.ret _ trivial
      case cond =>
        exact SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => truthV_ok h m) fun _ _ => ih.rv _ _
      case assign =>
        exact SR.seq (ih.lv _ _) fun _ _ => SR.seq (ih.rv _ _) fun _ _ =>
          (AR.seq (storeF_ok _ _ _) fun _ => loadF_ok _ _).sr
      case assignOp lk op ck post _ _ =>
        refine SR.seq (ih.lv _ _) fun p _ => SR.seq (ih.rv _ _) fun v _ => SR.seq (loadF_ok _ _).sr fun old _ => ?_
        intro m a m' hn h
        unfold seq lft at h
        cases ho : anyInt old with
        | none => simp [ho] at h
        | some o =>
        simp only [ho] at h
        cases hr : rightOf op ck v with
        | none => simp [hr] at h
        | some b =>
        simp only [hr] at h
        cases hz : (ctx.dm.arith op ck (ctx.dm.convert ck o) b).toOption with
        | none => simp [hz] at h
        | some z =>
        simp only [hz] at h
        split at h
        rotate_left
        · cases h
        rename_i u m1 hst
        cases h
        obtain ⟨e1, x1⟩ := storeF_ok _ _ _ _ _ _ hn hst
        refine ⟨?_, x1, trivial⟩
        have hl : Interp.opLeft ctx.dm ck old m = .ok (ctx.dm.convert ck o, m) := by
          unfold anyInt at ho
          split at ho
          · cases ho; rfl
          · cases ho
        unfold Interp.assignOpVal act
        simp only [bind, StateT.bind, hl, Except.bind, rightOf_ok hr, Interp.liftUB, toOption_some hz, pure, StateT.pure,
          Except.pure, e1]
      case comma => exact SR.seq (ih.rv _ _) fun _ _ => ih.rv _ _
      case call => exact SR.seq (ih.rv _ _) fun _ _ => SR.seq (ih.arg _ _) fun _ _ => ih.call _ _ _
      all_goals exact SR.fail
    · unfold argF Interp.evalArgs
      cases es with
      | nil => exact SR.ret _ trivial
      | cons e es => exact SR.seq (ih.rv _ _) fun _ _ => SR.seq (ih.arg _ _) fun _ _ => SR.ret _ trivial
    · unfold callF Interp.callFun
      exact SR.seq (enterF_ok _ _ _).sr fun _ _ => SR.seq (ih.st _ _) fun _ _ => (leaveF_ok _ _ _).sr
    · -- no statement of the run jumps to a label
      have key : ∀ {x : F Mem Outcome} {y : C.M Outcome}, SR n0 x y (fun o => ∀ l, o ≠ .goto l) →
          SR n0 x (y >>= fun o => match o with
            | .goto l => if s.catches l then Interp.execStmt ctx env fuel s (some (.named l)) else pure o
            | o => pure o) fun o => ∀ l, o ≠ .goto l := by
        intro x y h m a m' hn hx
        obtain ⟨e1, x1, p1⟩ := h m a m' hn hx
        refine ⟨?_, x1, p1⟩
        simp only [bind, StateT.bind, e1, Except.bind]
        cases a <;> first | rfl | exact absurd rfl (p1 _)
      unfold Interp.execStmt
      refine key ?_
      unfold stF
      split
      · exact SR.ret _ (by intro _ h; cases h)
      · exact SR.seq (ih.rv _ _) fun _ _ => SR.ret _ (by intro _ h; cases h)
      · refine SR.seq (ih.st _ _) fun o ho => ?_
        cases o <;> first | exact absurd rfl (ho _) | exact ih.st _ _ | exact SR.ret _ (by intro _ h; cases h)
      · exact SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => truthV_ok h m) fun _ _ => ih.st _ _
      · refine SR.seq (ih.rv _ _) fun _ _ => SR.seq (SR.lft fun _ h m => truthV_ok h m) fun b _ => ?_
        cases b
        · exact SR.ret _ (by intro _ h; cases h)
        · refine SR.seq (ih.st _ _) fun o ho => ?_
          cases o <;> first
            | exact absurd rfl (ho _)
            | exact SR.seq (ih.rv _ _) fun _ _ => ih.st _ _
            | exact SR.ret _ (by intro _ h; cases h)
      · exact SR.ret _ (by intro _ h; cases h)
      · exact SR.ret _ (by intro _ h; cases h)
      · exact SR.ret _ (by intro _ h; cases h)
      · exact SR.seq (ih.rv _ _) fun _ _ => SR.ret _ (by intro _ h; cases h)
      · refine SR.seq (allocF_ok _ _).sr fun r _ => SR.seq (ih.st _ _) fun o ho => ?_
        refine SR.seq (P := fun _ => True) (y := act (Interp.killAll r.2)) ?_ fun _ _ => SR.ret _ ho
        intro m a m' _ h
        obtain ⟨rfl, x1⟩ := killF_ok _ _ _ h
        exact ⟨rfl, x1, trivial⟩
      · rename_i x t
        intro m a m' _ h
        unfold seq lft at h
        cases hl : (env.lookup x <|> ctx.globals.lookup x) with
        | none => simp [hl] at h
        | some p =>
        simp only [hl] at h
        split at h
        · cases h
        rename_i s al hs
        obtain ⟨m1, hm, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        simp only [memOps] at hm
        split at hm
        rotate_left
        · cases hm
        rename_i hp
        have hm := toOption_some hm
        refine ⟨?_, store_ext hp hm, (by intro _ h; cases h)⟩
        simp only [bind, StateT.bind, act, Interp.uninitVar, lookupVar_ok p hl, Interp.uninitAt, Interp.sizeAlignOf, hs,
          pure, StateT.pure, Except.pure, Except.bind, get, getThe, MonadStateOf.get, StateT.get, Interp.liftUB, hm, set,
          StateT.set, MonadStateOf.set]
      · exact SR.fail

end

/-- What a run adds to the memory, and that it changes nothing else. -/
theorem run_ok {fuel : Nat} {ctx : Ctx Stmt} {o : FOp} {m m' : Mem} (h : run memOps fuel ctx o m = some m') :
    m' = { m with allocs := m.allocs ++ m'.allocs.drop m.allocs.length } ∧
      callStore ctx o m = some (m'.allocs.drop m.allocs.length) ∧
      ∀ a ∈ m'.allocs.drop m.allocs.length, a.live = false ∧ a.kind = .object := by
  unfold run at h
  unfold callStore
  split at h
  · rename_i hc; cases h; rw [hc]; simp
  · cases h
  · rename_i name t ts args v hc hv
    rw [hc, hv]
    dsimp only at h ⊢
    split at h
    · cases h
    rename_i p hp
    split at h
    · cases h
    rename_i w m1 hr
    split at h
    rotate_left
    · cases h
    rename_i hq
    cases h
    simp only [memOps, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    obtain ⟨hc, hx, -⟩ := (sounds (ctx := ctx) (n0 := m.allocs.length) fuel).call _ _ _ m w m' (Nat.le_refl _) hr
    have hal : m'.allocs = m.allocs ++ m'.allocs.drop m.allocs.length := by
      have : m'.allocs.take m.allocs.length = m.allocs := by
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_take]
        split
        · rename_i hi; exact hx.old i hi
        · rename_i hi; exact (List.getElem?_eq_none (by omega)).symm
      conv => lhs; rw [← List.take_append_drop m.allocs.length m'.allocs, this]
    have e : m' = { m with allocs := m.allocs ++ m'.allocs.drop m.allocs.length } := by
      rw [← hal]
      show (⟨m'.allocs, m'.limit, m'.events, m'.place, m'.frames, m'.floor, m'.devs⟩ : Mem) = _
      rw [hx.limit, hx.events, hx.place, hx.floor, hx.devs, h2]
    have hd : ∀ a ∈ m'.allocs.drop m.allocs.length, a.live = false ∧ a.kind = .object ∧
        (a.size : Int) ≤ ctx.dm.maxValue (Front.ptrKind ctx.dm) ∧ a.base + a.size ≤ m.limit ∧ a.bytes.length = a.size := by
      intro a ha
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
      rw [List.getElem?_drop] at hi
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      have := List.all_eq_true.1 h3 i (List.mem_range.2 (by omega))
      rw [hi] at this
      simp only [deadOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := this
      exact ⟨g1, g2, g3, hx.limit ▸ g4, g5⟩
    have hL : LeavesDead ctx name t ts args (v.ret t) m (m'.allocs.drop m.allocs.length) := by
      refine ⟨p, fuel, hp, fun f hf => ?_, hd⟩
      rw [← e, ← sameVal_eq h1]
      rw [Interp.callFun_mono _ _ _ hf m (by rw [hc]; simp)]; exact hc
    have he : ∃ as, LeavesDead ctx name t ts args (v.ret t) m as := ⟨_, hL⟩
    refine ⟨e, ?_, fun a ha => ⟨(hd a ha).1, (hd a ha).2.1⟩⟩
    rw [dite_eq_left he, he.choose_spec.unique hL]

end FpRun

open safecc.C FpRun

/-- The storage of an operation in the program `ctx` (`callStore`), computed:
the call of the function runs with the fuel `fuel` in the memory (`run`), and
what it added to that is the storage. -/
def fpStore (fuel : Nat) (ctx : Ctx Stmt) : FpStore := fun o m =>
  (FpRun.run memOps fuel ctx o m).map fun m' => m'.allocs.drop m.allocs.length

/-- The sizes of the frames of the functions in `ns`, in a list: that of a
compiled function is computed from its code each time (`Platform.frame`). -/
def frameTab (ns : List Ident) (f : Ident → Nat) : List (Ident × Nat) := ns.map fun n => (n, f n)

/-- The size of a frame from the list, or from `f`. -/
def frameOf (tab : List (Ident × Nat)) (f : Ident → Nat) (n : Ident) : Nat := (tab.lookup n).getD (f n)

theorem frameOf_eq (ns : List Ident) (f : Ident → Nat) : frameOf (frameTab ns f) f = f := by
  funext n
  unfold frameOf frameTab
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    simp only [List.map_cons, List.lookup_cons]
    split
    · rename_i h; rw [beq_iff_eq.1 h]; rfl
    · exact ih

/-- The context `ctx`, with the sizes of the frames of its functions in a
list. -/
def withFrameTab (ctx : Ctx Stmt) : Ctx Stmt :=
  let tab := frameTab (ctx.funcs.map (·.2.name)) ctx.platform.frame
  { ctx with platform := { ctx.platform with frame := frameOf tab ctx.platform.frame } }

theorem withFrameTab_eq (ctx : Ctx Stmt) : withFrameTab ctx = ctx := by
  unfold withFrameTab
  dsimp only
  rw [frameOf_eq]

/-- The same on the fast memory: the memory after the call. -/
def fpFast (fuel : Nat) (ctx : Ctx Stmt) : Fast.FStore := fun o m => FpRun.run fastOps fuel ctx o m

/-- **The storage computed is the program's** (`callStore`). -/
theorem fpStore_ok (fuel : Nat) (ctx : Ctx Stmt) : StoreOk ctx (fpStore fuel ctx) := by
  intro o m as h
  obtain ⟨m', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (run_ok h1).2.1

/-- The fast memory after an operation stands for the memory of the semantics
after it (`fpRun`). -/
theorem fpFast_eq (fuel : Nat) (ctx : Ctx Stmt) (o : FOp) (m : FMem) :
    (fpFast fuel ctx o m).map FMem.mem = (fpStore fuel ctx o m.mem).map (leave m.mem) := by
  have h := run_hom fast_hom fuel ctx o m
  unfold fpFast fpStore
  rw [← h, Option.map_map]
  cases hr : FpRun.run memOps fuel ctx o m.mem with
  | none => rfl
  | some m' =>
    obtain ⟨h1, -, h3⟩ := run_ok hr
    simp only [Option.map_some, Function.comp_def, leave_dead h3]
    rw [← h1]

instance (fuel : Nat) (ctx : Ctx Stmt) : Fast.StEq (fpFast fuel ctx) (fpStore fuel ctx) := ⟨fpFast_eq fuel ctx⟩

end safecc.Front.Sem
