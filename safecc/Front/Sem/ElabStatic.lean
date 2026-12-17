-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabStart
import safecc.Front.Sem.ConstVal
import safecc.Front.Sem.ElabLStmt

/-!
# The constant initializers of objects with static storage duration

An object with static storage duration is initialized before the program
starts (§5.1.2p1), with constant expressions (§6.7.9p4). The surface
semantics initializes an object of the fragment as a block initializes an
automatic one (`linitI`, `linitObjs`): a list zeroes the elements or
members it leaves out (§6.7.9p10, p21), then stores the others in order
(§6.7.9p17), each as by simple assignment (§6.7.9p11, §6.5.16.1p2). The
elaborator folds the leaves of the initializer to constants (`staticInit`,
`staticItems`, `Elab.constVal`), and the core start-up stores their items
in the object, which is all zero bytes (`storeItems`, `startProgram_globals`).

`staticInit_stores`: from an object whose bytes are zero, the start-up's
stores make the memory that `linitI` makes. Storing a zero in zero bytes
changes nothing (`Static.lstore_zero`), and each leaf stores the bytes of
its constant (`Static.store_leaf`): the value of its expression is what the
core evaluates its elaborated expression to (`elab_peff`), which is the
constant the elaborator folds it to (`constVal_eval`), whose bytes are
those of its item (`CValIs.encodePtr_some`, `CValIs.encodePtr_none`).
`staticInit_keeps`: what the elaboration of the initializer does to the
elaborator's state.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- No allocation of the memory has had its address exposed (TS 6010,
§6.3.2.3p5, p6): before the program starts, nothing has converted a
pointer to an integer. Then a pointer that the core makes from an integer
has no provenance. -/
def NoExposed (m : Mem) : Prop :=
  ∀ (id : AllocId) (a : Allocation), m.allocs[id]? = some a → a.exposed = false

/-- A store exposes no address. -/
theorem NoExposed.store {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hx : NoExposed m) (h : m.storeBytes p bs al = .ok m') : NoExposed m' := by
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  intro i b hb
  by_cases e : id = i
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
    cases hb
    exact hx id a ha
  · rw [List.getElem?_set_ne e] at hb
    exact hx i b hb

namespace Static

/-! ## The items of `staticItems` -/

/-- A loop of the elaborator over a list, by a relation `R` between the
elements done, the value and the state, that each step keeps. -/
theorem forIn_rel {α β : Type} (R : List α → β → Elab.St → Prop) {f : α → β → E (ForInStep β)} :
    ∀ (l done : List α) (b : β) (s s' : Elab.St) (r : β),
    (∀ a ∈ l, ∀ pre b1 s1 y s2, R pre b1 s1 → f a b1 s1 = .ok (y, s2) →
      ∃ b2, y = .yield b2 ∧ R (pre ++ [a]) b2 s2) →
    R done b s → forIn l b f s = .ok (r, s') → R (done ++ l) r s'
  | [], done, b, s, s', r, _, hR, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hR
  | a :: l, done, b, s, s', r, hf, hR, h => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    cases h1 : f a b s with
    | error e => rw [h1] at h; cases h
    | ok x =>
      obtain ⟨y, s2⟩ := x
      rw [h1] at h
      obtain ⟨b2, rfl, hR2⟩ := hf a (List.mem_cons_self ..) done b s y s2 hR h1
      have := forIn_rel R l (done ++ [a]) b2 s2 s' r
        (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hR2 h
      simpa using this

/-- The item that the start-up stores for a leaf of integer or pointer
type whose value is the constant `c` (`staticItems`, §6.7.9p4, §6.6p9). -/
def leafItem (dm : DataModel) (l : Leaf) : CVal → Option InitItem
  | .int _ v => match l.ty with
    | .int k => some (.int l.off k v)
    | _ => none
  | .addr (some x) d => match l.ty with
    | .pointer .. => if d < 0 then none else some (.addr l.off x d.toNat)
    | _ => none
  | .addr none v => match l.ty with
    | .pointer .. => some (.int l.off (sizeKind dm) v)
    | _ => none
  | .quad _ => none

/-- The leaf `l` folds, in the elaborator's state `s`, to a constant
(§6.6) whose item is `it`. -/
def LeafOk (s : Elab.St) (l : Leaf) (it : InitItem) : Prop :=
  ∃ c, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) l.val = some c ∧
    leafItem s.dm l c = some it

/-- The leaves `ls` have the items `its`, one each, in order (`LeafOk`). -/
def AllItems (s : Elab.St) : List Leaf → List InitItem → Prop
  | [], [] => True
  | l :: ls, it :: its => LeafOk s l it ∧ AllItems s ls its
  | _, _ => False

/-- One leaf more and its item. -/
theorem AllItems.snoc {s : Elab.St} {l : Leaf} {it : InitItem} :
    ∀ {ls : List Leaf} {its : List InitItem}, AllItems s ls its → LeafOk s l it →
    AllItems s (ls ++ [l]) (its ++ [it])
  | [], [], _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, h, h' => ⟨h.1, AllItems.snoc h.2 h'⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- A leaf of the fragment: a value, not a mark of a union, of an object
that is not a bit-field, and not of floating type (§6.7.9p17). -/
def ScalarLeaf (l : Leaf) : Prop :=
  l.pick = none ∧ l.bits = none ∧ isFloat l.ty = false

/-- `staticItems` on leaves of the fragment: the completed type, the names
whose address the constants take noted in `refs` (`noteRef`), and one
item for each leaf, the item of its constant, in order (§6.7.9p4). -/
theorem staticItems_scalar {t : QType} {leaves : List Leaf} {used : Nat} {s s' : Elab.St}
    {items : List InitItem} {ty : CType} (hl : ∀ l ∈ leaves, ScalarLeaf l)
    (h : staticItems t leaves used s = .ok ((items, ty), s')) :
    ty = completeArray t.ty used ∧ (∃ rs, s' = { s with refs := rs ++ s.refs }) ∧
      AllItems s leaves items := by
  unfold staticItems at h
  obtain ⟨⟨r0, s0⟩, h0, -⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := resolveUnions_none (fun l hl' => (hl l hl').1) h0
  rw [bind_of h0] at h
  dsimp only at h
  rw [bind_of (show (get : E Elab.St) s0 = .ok (s0, s0) from rfl)] at h
  obtain ⟨⟨⟨its, bytes⟩, s2⟩, h1, h⟩ := bind_ok.1 h
  have hR := forIn_rel (fun done (b : List InitItem × List (Nat × Nat)) st => b.2 = [] ∧
      (∃ rs, st = { s0 with refs := rs ++ s0.refs }) ∧ AllItems s0 done b.1)
      leaves [] ([], []) s0 s2
      (its, bytes) ?_ ⟨rfl, ⟨[], by simp⟩, trivial⟩ h1
  · obtain ⟨rfl, ⟨rs, rfl⟩, hA⟩ := hR
    simp only [List.reverse_nil, List.forIn_nil, pure, StateT.pure, Except.pure, bind,
      StateT.bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, ⟨rs, rfl⟩, by simpa using hA⟩
  · intro a ha pre b1 st y st2 hR hf
    obtain ⟨hb, ⟨rs, rfl⟩, hA⟩ := hR
    obtain ⟨hpk, hbits, hsc⟩ := hl a ha
    have hcv : Elab.cval a.val { s0 with refs := rs ++ s0.refs } =
        .ok (Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val,
          { s0 with refs := rs ++ s0.refs }) := rfl
    rw [bind_of hcv] at hf
    simp only [hbits] at hf
    rw [bind_of hcv] at hf
    generalize hc : Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val = oc at hf
    obtain ⟨off, aty, alv, aval, apick, abits⟩ := a
    cases aty <;> simp only [isFloat, Bool.true_eq_false] at hsc <;> dsimp only at hf hc ⊢
    all_goals rcases oc with _ | ⟨k', v⟩ | ⟨_ | x, d⟩ | b
    all_goals first
      | exact absurd hf err_ok
      | skip
    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, rfl, hb, ⟨rs, rfl⟩, AllItems.snoc hA ⟨_, hc, rfl⟩⟩
    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, rfl, hb, ⟨rs, rfl⟩, AllItems.snoc hA ⟨_, hc, rfl⟩⟩
    · by_cases hd : d < 0
      · simp only [hd, ↓reduceIte, bind, StateT.bind] at hf
        obtain ⟨_, h2, -⟩ := bind_ok.1 hf
        exact absurd h2 err_ok
      · simp only [hd, ↓reduceIte, noteRef, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        refine ⟨_, rfl, hb, ⟨x :: rs, rfl⟩, AllItems.snoc hA ⟨_, hc, ?_⟩⟩
        simp [leafItem, hd]

/-- A store that may be done with an alignment may be done without. -/
theorem storeBytes_one {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m.storeBytes p bs 1 = .ok m' := by
  obtain ⟨id, off, a, hc, ha, hro, rfl⟩ := storeBytes_ok h
  obtain ⟨a', ha', hp, hl, hk, hb1, hb2, -, hoff⟩ := Mem.check_some hc
  rw [ha] at ha'
  cases ha'
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.mp ha).1
  have n1 : ¬ p.addr < a.base := by omega
  have n2 : ¬ a.base + a.size < p.addr + bs.length := by omega
  have hc1 : m.check p bs.length 1 = .ok (id, off) := by
    simp [Mem.check, hp, hid, hl, hk, n1, n2, hoff, List.getElem?_eq_getElem hid ▸ ha, Nat.mod_one]
  simp [Mem.storeBytes, hc1, bind, Except.bind, ha, hro]

/-- The bytes of zero are zero (§6.2.6.2). -/
theorem leBytes_zero : ∀ n, Mem.leBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Mem.leBytes, leBytes_zero n, List.replicate_succ]

/-- The representation of the integer zero is zero bytes (§6.2.6.2). -/
theorem encodeInt_zero (n : Nat) : Mem.encodeInt n 0 = List.replicate n (.byte 0 .empty) := by
  simp [Mem.encodeInt, leBytes_zero]

/-- The representation of the null pointer is zero bytes (the target's). -/
theorem encodePtr_null (n : Nat) : Mem.encodePtr n .null = List.replicate n (.byte 0 .empty) := by
  simp [Mem.encodePtr, Pointer.null, leBytes_zero]

/-- Writing a run of a byte into a run of the same byte changes nothing. -/
theorem writeAt_replicate {z : MemByte} {n off k : Nat} (h : off + k ≤ n) :
    Mem.writeAt (List.replicate n z) off (List.replicate k z) = List.replicate n z := by
  simp only [Mem.writeAt, List.take_replicate, List.drop_replicate, List.length_replicate,
    List.replicate_append_replicate]
  congr 1
  omega

/-- Storing zero bytes in an allocation whose bytes are zero changes
nothing (§6.7.9p10: the object is already zero). -/
theorem storeBytes_zero {m m' : Mem} {q : Pointer} {k al : Nat} {id : AllocId} {a : Allocation}
    {z : MemByte} (hq : q.prov = .alloc id) (ha : m.allocs[id]? = some a)
    (hz : a.bytes = List.replicate a.size z)
    (h : m.storeBytes q (List.replicate k z) al = .ok m') : m' = m := by
  obtain ⟨id', off, a', hc, ha', -, rfl⟩ := storeBytes_ok h
  obtain ⟨a'', ha'', hp, -, -, hb1, hb2, -, hoff⟩ := Mem.check_some hc
  rw [hq] at hp
  cases hp
  rw [ha] at ha' ha''
  cases ha'
  cases ha''
  simp only [List.length_replicate] at hb2
  rw [hz, writeAt_replicate (by omega), ← hz]
  have : m.allocs.set id a = m.allocs := by
    apply List.ext_getElem?
    intro i
    by_cases e : id = i
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, ha]
    · rw [List.getElem?_set_ne e]
  cases a
  simp only at this ⊢
  rw [this]

/-! ## Stores of the surface semantics and of the start-up -/

section
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt}

/-- The value a store as by assignment stores in an object of type `t`:
an integer converted to the type of the object (§6.5.16.1p2, §6.3.1.3). -/
def storeV (dm : DataModel) (t : CType) (v : SV) : SV :=
  match t with
  | .int k => .int (dm.convert k v.toInt)
  | _ => v

/-- What a store as by assignment (`lstore`) does: the lvalue, the value,
then the store of the value, converted to the type of the object. -/
theorem lstore_ok {m m' : Mem} {t : CType} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h : lstore dm σ m t r1 r2 = .ok m') :
    ∃ pv m1 f1 v m2 f2, r1 m = .ok (pv, m1, f1) ∧ r2 m1 = .ok (v, m2, f2) ∧
      pstore dm σ m2 t pv.toPtr (storeV dm t v) = .ok m' := by
  unfold lstore at h
  obtain ⟨⟨w, m3, fp⟩, hq, rfl⟩ := map_ok h
  obtain ⟨pv, m1, f1, v, m2, f2, h1, h2, hg, -⟩ := qstore_ok hq
  obtain ⟨m4, hm4, hg⟩ := mbind_ok.1 hg
  obtain ⟨w1, -, hg⟩ := mbind_ok.1 hg
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨-, rfl⟩ := hg
  exact ⟨pv, m1, f1, v, m2, f2, h1, h2, hm4⟩

/-- The store of zero (`lzero`) in a scalar of an allocation whose bytes
are zero changes nothing (§6.7.9p10). -/
theorem lstore_zero {m m' : Mem} {t : CType} {r1 : Mem → Except Err (SV × Mem × BFoot)}
    {id : AllocId} {a : Allocation} (hsc : scalarTy t = true)
    (hr1 : ∀ x, r1 m = .ok x → x.2.1 = m ∧ x.1.toPtr.prov = .alloc id)
    (ha : m.allocs[id]? = some a) (hz : a.bytes = List.replicate a.size (.byte 0 .empty))
    (h : lstore dm σ m t r1 (fun m => .ok (lzero t, m, {})) = .ok m') : m' = m := by
  obtain ⟨pv, m1, f1, v, m2, f2, h1, h2, h⟩ := lstore_ok h
  obtain ⟨rfl, hp⟩ := hr1 _ h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  cases t with
  | int k =>
    simp only [pstore, storeV, lzero, SV.toInt, convert_zero, encodeInt_zero] at h
    exact storeBytes_zero hp ha hz h
  | pointer q u =>
    simp only [pstore, storeV, lzero, SV.toPtr, encodePtr_null] at h
    exact storeBytes_zero hp ha hz h
  | _ => simp [scalarTy] at hsc

/-- What the elaborator gives for an expression of the fragment that
initializes an object of type `t` (§6.7.9p11): the state kept, and for a
scalar a core expression whose value is the value of the expression,
converted as for simple assignment (§6.5.16.1p2). -/
theorem elab_leaf {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm)
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr} {e : Ast.Expr} {t : CType} {n : Nat}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ t e = true) (hot : objTy σ.tags t = true)
    (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo t v "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ (scalarTy t = true →
      QR dm ctx env val t (qmap (fun m => qval dm σ m e) fun _ w => .ok (storeV dm t w))) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := elab_peff hs hc e n ha hq h1
  obtain ⟨k2, -, -, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have nv := ev.rval_nv hs hc ha hq h2
  cases t <;> rcases hvt : cl.vt <;> simp only [hvt] at hok <;> (try cases hok)
  · rename_i k k'
    rw [hvt] at t2 ev2
    simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨k2, fun _ => QR.toKind (k := k) hs.sane hc t2 ev2⟩
  · rename_i qq u qq' u'
    simp only [beq_iff_eq] at hok
    rw [hok] at hvt
    rw [hvt] at t2 ev2
    simp only [objTy, Bool.and_eq_true, Bool.not_eq_true'] at hot
    simp only [convertTo, t2, nv, compatible_refl u hot.2, Bool.true_or, Bool.not_true,
      Bool.and_not_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨k2, fun _ => ?_⟩
    have e : (fun _ w => .ok (storeV dm (.pointer qq u) w) : Mem → SV → Except UB SV) =
        fun _ v => pure v := rfl
    rw [e, qmap_pure]
    exact ev2
  · rename_i k tag k' tag'
    simp only [beq_iff_eq] at hok
    rw [hok] at hvt
    rw [hvt] at t2
    simp only [convertTo, t2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨k2, fun h => by simp [scalarTy] at h⟩

/-- A store of a scalar is in an allocation, at or after its start. -/
theorem pstore_base {t : CType} {m m' : Mem} {q : Pointer} {v : SV} (hsc : scalarTy t = true)
    (h : pstore dm σ m t q v = .ok m') :
    ∃ id a, q.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base ≤ q.addr := by
  have : ∃ bs al, m.storeBytes q bs al = .ok m' := by
    cases t <;> simp only [scalarTy, Bool.false_eq_true] at hsc <;> exact ⟨_, _, h⟩
  obtain ⟨bs, al, h⟩ := this
  obtain ⟨id, off, a, hc, -, -, -⟩ := storeBytes_ok h
  obtain ⟨a', ha', hp, -, -, hb1, -⟩ := Mem.check_some hc
  exact ⟨id, a', hp, ha', hb1⟩

/-- A store of an item is a store of bytes. -/
theorem storeItem_bytes {gl fp : List (Ident × Pointer)} {p : Pointer} {m m' : Mem}
    {it : InitItem} (h : storeItem dm gl fp p m it = .ok m') :
    ∃ q bs, m.storeBytes q bs 1 = .ok m' := by
  cases it with
  | int => exact ⟨_, _, h⟩
  | addr off x delta =>
    simp only [storeItem] at h
    split at h
    · exact ⟨_, _, h⟩
    · cases h

/-- A store keeps each allocation where it is. -/
theorem storeBytes_base {m m' : Mem} {q : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes q bs al = .ok m') {id : AllocId} {a : Allocation}
    (ha : m'.allocs[id]? = some a) : ∃ a0, m.allocs[id]? = some a0 ∧ a0.base = a.base := by
  obtain ⟨id', off, a', -, ha', -, rfl⟩ := storeBytes_ok h
  by_cases e : id' = id
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1] at ha
    cases ha
    exact ⟨a', ha', rfl⟩
  · rw [List.getElem?_set_ne e] at ha
    exact ⟨a, ha, rfl⟩

/-- What a memory keeps of the object at `p` while its items are stored:
its allocation starts at `p` (§6.2.4p2: an object has a constant address). -/
def BaseAt (p : Pointer) (m : Mem) : Prop :=
  ∀ id a, p.prov = .alloc id → m.allocs[id]? = some a → a.base = p.addr

/-- A store keeps the object where it is. -/
theorem BaseAt.store {p q : Pointer} {m m' : Mem} {bs : List MemByte} {al : Nat}
    (hb : BaseAt p m) (h : m.storeBytes q bs al = .ok m') : BaseAt p m' := by
  intro id a hp ha
  obtain ⟨a0, ha0, e⟩ := storeBytes_base h ha
  rw [← e]
  exact hb id a0 hp ha0

/-- The elaboration of the expressions of a list for an array keeps the state. -/
theorem leaves_keeps {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm) {elem : CType}
    (hot : objTy σ.tags elem = true) {lv : Expr} {off : Nat} :
    ∀ (es : List Ast.Expr) (j : Nat) (S S' : Elab.St) (ls : List Leaf),
    LeavesOf elem lv off j es S ls S' → PAgrees dm σ S ctx env →
    (∀ e ∈ es, linitOk dm σ elem e = true) → PKeeps S S'
  | [], _, S, S', ls, hL, _, _ => by
    obtain ⟨rfl, rfl⟩ := hL
    exact PKeeps.refl _
  | e :: es, j, S, S', ls, hL, ha, hok => by
    obtain ⟨sz, n, v0, s1, v, s2, val, s3, ls', -, h1, h2, h3, rfl, hL'⟩ := hL
    have k1 := (elab_leaf hs hc ha (hok e (List.mem_cons_self ..)) hot h1 h2 h3).1
    exact k1.trans (leaves_keeps hs hc hot es (j + 1) s3 S' ls' hL' (ha.keep k1)
      fun e he => hok e (List.mem_cons_of_mem _ he))

/-- The elaboration of the expressions of a list for a structure keeps the
state. -/
theorem sleaves_keeps {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm) {tag : String}
    {lv : Expr} :
    ∀ (mos : List (Member × Nat)) (es : List Ast.Expr) (S S' : Elab.St) (ls : List Leaf),
    SLeavesOf tag lv mos es S ls S' → PAgrees dm σ S ctx env →
    (∀ x ∈ mos, objTy σ.tags x.1.ty = true) →
    (∀ x ∈ mos.zip es, linitOk dm σ x.1.1.ty x.2 = true) → PKeeps S S'
  | _, [], S, S', ls, hL, _, _, _ => by
    rw [SLeavesOf_nil] at hL
    obtain ⟨rfl, rfl⟩ := hL
    exact PKeeps.refl _
  | [], _ :: _, _, _, _, hL, _, _, _ => hL.elim
  | (mb, o) :: mos, e :: es, S, S', ls, hL, ha, hot, hok => by
    obtain ⟨n, v0, s1, v, s2, val, s3, ls', h1, h2, h3, rfl, hL'⟩ := hL
    have k1 := (elab_leaf hs hc ha (hok _ (List.mem_cons_self ..))
      (hot _ (List.mem_cons_self ..)) h1 h2 h3).1
    exact k1.trans (sleaves_keeps hs hc mos es s3 S' ls' hL' (ha.keep k1)
      (fun x hx => hot x (List.mem_cons_of_mem _ hx))
      (fun x hx => hok x (List.mem_cons_of_mem _ hx)))

/-- The size of a type, as the surface semantics and the elaborator have it. -/
theorem szOf_elim (E : TypeEnv) (t : CType) :
    szOf dm E t = (sizeAlign dm E t).elim 0 (·.1) := by
  unfold szOf
  cases sizeAlign dm E t <;> rfl

open safecc.C.Interp in
/-- **A leaf of a constant initializer.** A scalar object of type `t` at
`q` is initialized as `lstore` does (§6.7.9p11, §6.5.16.1p2) with the
value of a core expression `val` (`elab_leaf`) that folds to the constant
`c` (§6.6, §6.7.9p4); the start-up stores the item `it` of the constant
(`storeItem`): the same bytes, at the same place. -/
theorem store_leaf (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    {val : Expr} {e : Ast.Expr} {t : CType} (hsc : scalarTy t = true)
    (hQ : QR dm ctx [] val t (qmap (fun m => qval dm σ m e) fun _ w => .ok (storeV dm t w)))
    {static : Ident → Bool} {c : CVal} (hcv : Elab.constVal dm σ.tags static val = some c)
    (hte : ctx.tenv = σ.tags)
    {l : Leaf} {it : InitItem} (hlt : l.ty = t) (hit : leafItem dm l c = some it)
    {m m' : Mem} {p q : Pointer} (hm : Small dm ctx m) (hx : NoExposed m)
    (hqp : q.prov = p.prov)
    (hqa : (∃ id a, q.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base ≤ q.addr) →
      q.addr = p.addr + l.off)
    {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hr1 : ∀ x, r1 m = .ok x → x.1.toPtr = q ∧ x.2.1 = m)
    (hl : lstore dm σ m t r1 (fun m => qval dm σ m e) = .ok m') :
    storeItem dm ctx.globals ctx.funPtrs p m it = .ok m' := by
  obtain ⟨pv, m1, f1, w, m2, f2, e1, e2, e3⟩ := lstore_ok hl
  obtain ⟨hpv, hm1⟩ := hr1 _ e1
  simp only at hpv hm1
  rw [hm1] at e2
  obtain ⟨-, -, N, hN⟩ := hQ m hm _ _ _ (qmap_of e2 rfl)
  obtain ⟨hm2, hci, hce⟩ := (const_ok hc hte hsz (fun _ _ => rfl) hgf hfp N).1 _ _ _ _ _
    hcv (hN N (Nat.le_refl _))
  subst hm2
  have hqe : ({ p with addr := p.addr + l.off } : Pointer) = q := by
    have hqa' := hqa (by rw [← hpv]; exact pstore_base hsc e3)
    obtain ⟨qp, qa⟩ := q
    simp only at hqp hqa'
    subst hqp hqa'
    rfl
  cases t with
  | int k =>
    cases c with
    | int k' x =>
      simp only [CValIs, toVal, storeV, SV.toInt_int, Value.int.injEq] at hci
      obtain ⟨rfl, rfl⟩ := hci
      simp only [leafItem, hlt, Option.some.injEq] at hit
      subst hit
      simp only [pstore, storeV, hpv, SV.toInt_int, convert_convert hs.sane] at e3
      simp only [storeItem, hqe, convert_convert hs.sane]
      exact storeBytes_one e3
    | addr b d => cases b <;> simp [CValIs, toVal] at hci
    | quad _ => simp [leafItem] at hit
  | pointer qq u =>
    simp only [toVal, storeV] at hci hce
    simp only [pstore, storeV, hpv] at e3
    cases c with
    | int k' x => simp [CValIs] at hci
    | addr b d =>
      cases b with
      | some y =>
        simp only [leafItem, hlt] at hit
        by_cases hd : d < 0
        · simp [hd] at hit
        simp only [hd, ↓reduceIte, Option.some.injEq] at hit
        subst hit
        have ⟨p0, _, hl0, _⟩ := hci
        have henc := CValIs.encodePtr_some hci hl0 (by omega)
        rw [hc] at henc
        simp only [storeItem, hl0, hqe]
        rw [← henc]
        exact storeBytes_one e3
      | none =>
        simp only [leafItem, hlt, Option.some.injEq] at hit
        subst hit
        have hpr : w.toPtr.prov = .empty := by
          cases hpr : w.toPtr.prov with
          | empty => rfl
          | alloc id =>
            obtain ⟨a, ha', hex⟩ := hce id hpr
            rw [hx id a ha'] at hex
            cases hex
        have henc := CValIs.encodePtr_none hci hpr dm
        rw [hszp] at henc
        simp only [storeItem, hqe]
        rw [hszp, ← henc]
        exact storeBytes_one e3
    | quad _ => simp [leafItem] at hit
  | _ => simp [scalarTy] at hsc

/-- Element `i` of an array (`lelem`) is at `i` elements from its start,
in the same object (§6.5.2.1p2, §6.5.6p8), and finding it changes no
memory. -/
theorem lelem_ok {t : CType} {p : Pointer} {i : Nat} {m : Mem} {x : SV × Mem × BFoot}
    (h : lelem dm σ t p i m = .ok x) :
    x.2.1 = m ∧ x.1.toPtr = { p with addr := p.addr + i * szOf dm σ.tags t } := by
  unfold lelem qbin at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  rw [show ({} : BFoot).clash {} = false from rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte, SV.toPtr, SV.toInt_int, padd] at h
  cases hpa : m.ptrAdd p (i : Int) (szOf dm σ.tags t) with
  | error u => simp [hpa, lift, Except.mapError, Functor.map, Except.map] at h
  | ok q =>
    simp only [hpa, lift, Except.mapError, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    unfold Mem.ptrAdd at hpa
    simp only [bind, Except.bind] at hpa
    split at hpa
    · cases hpa
    · rename_i v _
      obtain ⟨_, a⟩ := v
      dsimp only at hpa
      split at hpa
      · cases hpa
      split at hpa
      · cases hpa
      simp only [pure, Except.pure, Except.ok.injEq] at hpa
      subst hpa
      simp only [SV.toPtr, Pointer.mk.injEq, true_and]
      omega

/-- The member at offset `o` of a structure (`lmem`). -/
theorem lmem_ok {p : Pointer} {o : Nat} {m : Mem} {x : SV × Mem × BFoot}
    (h : lmem dm p o m = .ok x) :
    x.2.1 = m ∧ x.1.toPtr = { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) } := by
  unfold lmem qmap at h
  simp only [bind, Except.bind, pure, Except.pure, lift, Except.mapError, Except.ok.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

/-- The elements given by a list of expressions, initialized one after
the other as `linits` says (§6.7.9p17), get the bytes the start-up stores
for the items of their leaves. -/
theorem linits_items (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    {elem : CType} (hsc : scalarTy elem = true) (hot : objTy σ.tags elem = true)
    {s0 : Elab.St} (hs0d : s0.dm = dm) (hs0t : s0.tenv = σ.tags) {lv : Expr} {p : Pointer} :
    ∀ (es : List Ast.Expr) (j : Nat) (S S' : Elab.St) (ls : List Leaf) (its : List InitItem)
      (m m1 : Mem),
    LeavesOf elem lv 0 j es S ls S' → PAgrees dm σ S ctx [] →
    (∀ e ∈ es, linitOk dm σ elem e = true) → AllItems s0 ls its →
    Small dm ctx m → NoExposed m → linits dm σ elem p j es m = .ok m1 →
    storeItems dm ctx.globals ctx.funPtrs p its m = .ok m1
  | [], _, S, S', ls, its, m, m1, hL, _, _, hA, _, _, h => by
    obtain ⟨rfl, rfl⟩ := hL
    cases its with
    | nil =>
      simp only [linits, Except.ok.injEq] at h
      subst h
      rfl
    | cons => exact hA.elim
  | e :: es, j, S, S', ls, its, m, m1, hL, ha, hok, hA, hm, hx, h => by
    obtain ⟨sz, n, v0, s1, v, s2, val, s3, ls', hsz', h1, h2, h3, rfl, hL'⟩ := hL
    rw [sizeOf_scalar hsc, ha.dm, ha.tenv] at hsz'
    simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at hsz'
    subst hsz'
    obtain ⟨it, its', rfl, ⟨c, hcv, hit⟩, hA'⟩ : ∃ it its', its = it :: its' ∧
        LeafOk s0 _ it ∧ AllItems s0 ls' its' := by
      cases its with
      | nil => exact hA.elim
      | cons it its' => exact ⟨it, its', rfl, hA.1, hA.2⟩
    rw [hs0d, hs0t] at hcv
    rw [hs0d] at hit
    obtain ⟨k1, hQ⟩ := elab_leaf hs hc ha (hok e (List.mem_cons_self ..)) hot h1 h2 h3
    simp only [linits] at h
    obtain ⟨m2, e2, h⟩ := bind_ok.1 h
    have hst := store_leaf (σ := σ) hs hc hsz hszp hgf hfp hsc (hQ hsc) hcv ha.ctenv rfl hit hm hx
      (p := p) (q := { p with addr := p.addr + j * szOf dm σ.tags elem }) rfl
      (fun _ => by simp only [szOf_elim, Nat.zero_add])
      (fun x hx => ⟨(lelem_ok hx).2, (lelem_ok hx).1⟩) e2
    simp only [storeItems, hst]
    obtain ⟨q, bs, hq⟩ := storeItem_bytes hst
    exact linits_items hs hc hsz hszp hgf hfp hsc hot hs0d hs0t es (j + 1) s3 S' ls' its' m2 m1 hL'
      (ha.keep k1) (fun e he => hok e (List.mem_cons_of_mem _ he)) hA'
      (storeItem_small hm hst) (hx.store hq) h

/-- The members given by a list of expressions, initialized one after
the other as `lminits` says (§6.7.9p17), get the bytes the start-up stores
for the items of their leaves. -/
theorem lminits_items (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none) {tag : String}
    {s0 : Elab.St} (hs0d : s0.dm = dm) (hs0t : s0.tenv = σ.tags) {lv : Expr} {p : Pointer} :
    ∀ (mos : List (Member × Nat)) (es : List Ast.Expr) (S S' : Elab.St) (ls : List Leaf)
      (its : List InitItem) (m m1 : Mem),
    SLeavesOf tag lv mos es S ls S' → PAgrees dm σ S ctx [] →
    (∀ x ∈ mos, scalarTy x.1.ty = true ∧ objTy σ.tags x.1.ty = true ∧
      x.2 < 2 ^ (8 * dm.sizeofPointer)) →
    (∀ x ∈ mos.zip es, linitOk dm σ x.1.1.ty x.2 = true) → AllItems s0 ls its →
    Small dm ctx m → NoExposed m → BaseAt p m → lminits dm σ p mos es m = .ok m1 →
    storeItems dm ctx.globals ctx.funPtrs p its m = .ok m1
  | mos, [], S, S', ls, its, m, m1, hL, _, _, _, hA, _, _, _, h => by
    rw [SLeavesOf_nil] at hL
    obtain ⟨rfl, rfl⟩ := hL
    cases its with
    | nil =>
      have : m1 = m := by
        cases mos with
        | nil => simp only [lminits, Except.ok.injEq] at h; exact h.symm
        | cons x mos => simp only [lminits, Except.ok.injEq] at h; exact h.symm
      subst this
      rfl
    | cons => exact hA.elim
  | [], _ :: _, _, _, _, _, _, _, hL, _, _, _, _, _, _, _, _ => hL.elim
  | (mb, o) :: mos, e :: es, S, S', ls, its, m, m1, hL, ha, hmo, hok, hA, hm, hx, hb, h => by
    obtain ⟨n, v0, s1, v, s2, val, s3, ls', h1, h2, h3, rfl, hL'⟩ := hL
    obtain ⟨it, its', rfl, ⟨c, hcv, hit⟩, hA'⟩ : ∃ it its', its = it :: its' ∧
        LeafOk s0 _ it ∧ AllItems s0 ls' its' := by
      cases its with
      | nil => exact hA.elim
      | cons it its' => exact ⟨it, its', rfl, hA.1, hA.2⟩
    rw [hs0d, hs0t] at hcv
    rw [hs0d] at hit
    obtain ⟨hsc, hot, ho⟩ := hmo _ (List.mem_cons_self ..)
    obtain ⟨k1, hQ⟩ := elab_leaf hs hc ha (hok _ (List.mem_cons_self ..)) hot h1 h2 h3
    simp only [lminits] at h
    obtain ⟨m2, e2, h⟩ := bind_ok.1 h
    have hst := store_leaf (σ := σ) hs hc hsz hszp hgf hfp hsc (hQ hsc) hcv ha.ctenv rfl hit hm hx
      (p := p) (q := { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) }) rfl
      (fun ⟨id, a, hp, ha', hle⟩ => by
        have hbase := hb id a hp ha'
        simp only at hle ⊢
        rw [hbase] at hle
        have hlt : p.addr + o < 2 ^ (8 * dm.sizeofPointer) := by
          rcases Nat.lt_or_ge (p.addr + o) (2 ^ (8 * dm.sizeofPointer)) with h' | hge
          · exact h'
          have e1 := Nat.mod_eq_sub_mod hge
          have e2 := Nat.mod_le (p.addr + o - 2 ^ (8 * dm.sizeofPointer))
            (2 ^ (8 * dm.sizeofPointer))
          omega
        exact Nat.mod_eq_of_lt hlt)
      (fun x hx => ⟨(lmem_ok hx).2, (lmem_ok hx).1⟩) e2
    simp only [storeItems, hst]
    obtain ⟨q, bs, hq⟩ := storeItem_bytes hst
    exact lminits_items hs hc hsz hszp hgf hfp hs0d hs0t mos es s3 S' ls' its' m2 m1 hL'
      (ha.keep k1) (fun x hx => hmo x (List.mem_cons_of_mem _ hx))
      (fun x hx => hok x (List.mem_cons_of_mem _ hx)) hA'
      (storeItem_small hm hst) (hx.store hq) (hb.store hq) h

/-- The zeros of the elements a list leaves out (`lzeros`) change nothing
in an object whose bytes are zero (§6.7.9p10, p21). -/
theorem lzeros_same {elem : CType} (hsc : scalarTy elem = true) {p : Pointer} {m : Mem}
    {id : AllocId} {a : Allocation} (hp : p.prov = .alloc id) (ha : m.allocs[id]? = some a)
    (hz : a.bytes = List.replicate a.size (.byte 0 .empty)) :
    ∀ (is : List Nat) (m1 : Mem), lzeros dm σ elem p is m = .ok m1 → m1 = m
  | [], m1, h => by simp only [lzeros, Except.ok.injEq] at h; exact h.symm
  | i :: is, m1, h => by
    simp only [lzeros] at h
    obtain ⟨m2, e2, h2⟩ := bind_ok.1 h
    have := lstore_zero hsc (fun x hx => ⟨(lelem_ok hx).1, by rw [(lelem_ok hx).2]; exact hp⟩)
      ha hz e2
    rw [this] at h2
    exact lzeros_same hsc hp ha hz is m1 h2

/-- The zeros of the members a list leaves out (`lmzeros`) change nothing
in an object whose bytes are zero (§6.7.9p10, p21). -/
theorem lmzeros_same {p : Pointer} {m : Mem} {id : AllocId} {a : Allocation}
    (hp : p.prov = .alloc id) (ha : m.allocs[id]? = some a)
    (hz : a.bytes = List.replicate a.size (.byte 0 .empty)) :
    ∀ (mos : List (Member × Nat)) (m1 : Mem), (∀ x ∈ mos, scalarTy x.1.ty = true) →
    lmzeros dm σ p mos m = .ok m1 → m1 = m
  | [], m1, _, h => by simp only [lmzeros, Except.ok.injEq] at h; exact h.symm
  | (mb, o) :: mos, m1, hsc, h => by
    simp only [lmzeros] at h
    obtain ⟨m2, e2, h2⟩ := bind_ok.1 h
    have := lstore_zero (hsc _ (List.mem_cons_self ..))
      (fun x hx => ⟨(lmem_ok hx).1, by rw [(lmem_ok hx).2]; exact hp⟩) ha hz e2
    rw [this] at h2
    exact lmzeros_same hp ha hz mos m1 (fun x hx => hsc x (List.mem_cons_of_mem _ hx)) h2

/-- The leaf of an expression that initializes a structure or union. -/
theorem initObject_comp {k : CompositeKind} {tag : String} {off n : Nat} {lv : Expr}
    {x : Ast.Expr} {s s' : Elab.St} {r : List Leaf × Nat}
    (h : initObject (n + 1) (.composite k tag) off lv (.expr x) s = .ok (r, s')) :
    ∃ val, r.1 = [{ off := off, ty := .composite k tag, lv := lv, val := val }] := by
  rw [initObject] at h
  obtain ⟨⟨v0, s1⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨v, s2⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨val, s3⟩, -, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨val, by rw [← h.1]⟩

/-- The item of one leaf. -/
theorem AllItems.one {s : Elab.St} {l : Leaf} {its : List InitItem} (h : AllItems s [l] its) :
    ∃ it, its = [it] ∧ LeafOk s l it := by
  rcases its with _ | ⟨it, _ | ⟨it', its⟩⟩
  · exact h.elim
  · exact ⟨it, rfl, h.1⟩
  · exact h.2.elim

end

end Static

section
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt}

open Static

/-- The leaves of a list for an array are values of its elements. -/
theorem LeavesOf.leaves {elem : CType} {lv : Expr} {off : Nat} :
    ∀ {j : Nat} {es : List Ast.Expr} {S S' : Elab.St} {ls : List Leaf},
    LeavesOf elem lv off j es S ls S' → ∀ l ∈ ls, l.ty = elem ∧ l.pick = none ∧ l.bits = none
  | _, [], _, _, _, hL, l, hl => by
    obtain ⟨rfl, rfl⟩ := hL
    cases hl
  | j, e :: es, S, S', ls, hL, l, hl => by
    obtain ⟨sz, n, v0, s1, v, s2, val, s3, ls', -, -, -, -, rfl, hL'⟩ := hL
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, rfl, rfl⟩
    · exact LeavesOf.leaves hL' l hl

/-- The leaves of a list for a structure are values of its members. -/
theorem SLeavesOf.leaves {tag : String} {lv : Expr} :
    ∀ {mos : List (Member × Nat)} {es : List Ast.Expr} {S S' : Elab.St} {ls : List Leaf},
    SLeavesOf tag lv mos es S ls S' →
      ∀ l ∈ ls, (∃ x ∈ mos, l.ty = x.1.ty) ∧ l.pick = none ∧ l.bits = none
  | mos, [], S, S', ls, hL, l, hl => by
    rw [SLeavesOf_nil] at hL
    obtain ⟨rfl, rfl⟩ := hL
    cases hl
  | [], _ :: _, _, _, _, hL, _, _ => hL.elim
  | (mb, o) :: mos, e :: es, S, S', ls, hL, l, hl => by
    obtain ⟨n, v0, s1, v, s2, val, s3, ls', -, -, -, rfl, hL'⟩ := hL
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨⟨(mb, o), List.mem_cons_self .., rfl⟩, rfl, rfl⟩
    · obtain ⟨⟨x, hx, e⟩, h2⟩ := SLeavesOf.leaves hL' l hl
      exact ⟨⟨x, List.mem_cons_of_mem _ hx, e⟩, h2⟩

/-- **The constant initializer of an object with static storage duration
of the fragment** (§6.7.9p4, p10, p11, p17, p21). Where the object at `p`
is an allocation of its own whose bytes are all zero, as it is at program
start-up (`ZeroObjs`, §6.7.9p10), the start-up's stores of the items that
the elaborator makes of its initializer (`staticInit`, `storeItems`) give
the memory that the initialization of the surface semantics gives
(`linitI`): a list zeroes the elements or members it leaves out, which
are zero already, and stores the others, in order, as the start-up stores
their items. The initializer of the source is `i0`; `ldecl` gives it as
`i`, without the braces of a scalar.

The hypotheses: the elaborator agrees with the identifiers of the surface
semantics at file scope; `size_t` has the size of `unsigned long` and of
a pointer (both targets); no function is also an object, and the
floating operations the elaborator folds are not functions of the
program (`constVal_eval`); the members of the structures have offsets in
the address space; the memory is small, and nothing in it has had its
address exposed (TS 6010), so that a pointer constant without an object
has no provenance.

The type is the type of the object, and the elaborator's state is what
the elaboration of the expressions of the initializer keeps (`PKeeps`),
with the names of the objects and functions the initializer takes the
address of noted in `refs` (`noteRef`). -/
theorem staticInit_stores (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    (hoff : ∀ ci ∈ σ.tags, ∀ o ∈ ci.offsets, o < 2 ^ (8 * dm.sizeofPointer))
    {s s' : Elab.St} {x : String} {qt : QType} {t : CType} {i0 i : Ast.Init}
    {items : List InitItem} {ty : CType}
    (ha : PAgrees dm σ s ctx []) (hqt : qt.ty = t) (hi : unbraceAt t i0 = i)
    (hok : ldeclOk dm σ x t = true) (hio : linitIOk dm σ t i = true)
    {p : Pointer} {id : AllocId} {a : Allocation} {m m1 : Mem}
    (hm : Small dm ctx m) (hx : NoExposed m)
    (hp : p.prov = .alloc id) (hal : m.allocs[id]? = some a) (hb : a.base = p.addr)
    (hzero : a.bytes = List.replicate a.size (.byte 0 .empty))
    (he : staticInit qt i0 s = .ok ((items, ty), s'))
    (hr : linitI dm σ m t p i = .ok m1) :
    ty = t ∧ storeItems dm ctx.globals ctx.funPtrs p items m = .ok m1 ∧
      ∃ s0 rs, PKeeps s s0 ∧ s' = { s0 with refs := rs ++ s0.refs } := by
  have hot : objTy σ.tags t = true := by
    simp only [ldeclOk, Bool.and_eq_true] at hok
    exact hok.1.2
  have hbase : BaseAt p m := fun id' a' hp' ha' => by
    rw [hp] at hp'
    cases hp'
    rw [hal] at ha'
    cases ha'
    exact hb
  unfold staticInit at he
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, hio0, hsi⟩ := bind_ok.1 he
  rw [show fuel = 99998 + 1 + 1 from rfl, hqt] at hio0
  cases i with
  | expr e =>
    have hio' : linitOk dm σ t e = true := hio
    by_cases hsc : scalarTy t = true
    · -- a scalar
      have hu : unbrace i0 = .expr e := by rw [← unbraceAt_scalar hsc, hi]
      obtain ⟨n', v0, s1, v, s2, val, h1, h2, h3, hr0⟩ := initObject_scalar _ hsc hu hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      obtain ⟨k1, hQ⟩ := elab_leaf hs hc ha hio' hot h1 h2 h3
      have ha0 := ha.keep k1
      obtain ⟨hty, ⟨rs, rfl⟩, hA⟩ := staticItems_scalar (fun l hl => by
        simp only [List.mem_singleton] at hl
        subst hl
        refine ⟨rfl, rfl, ?_⟩
        cases t <;> simp_all [scalarTy, isFloat]) hsi
      obtain ⟨it, rfl, c, hcv, hit⟩ := AllItems.one hA
      rw [ha0.dm, ha0.tenv] at hcv
      rw [ha0.dm] at hit
      have hst := store_leaf hs hc hsz hszp hgf hfp hsc (hQ hsc) hcv ha.ctenv rfl hit hm hx
        (p := p) (q := p) rfl (fun _ => by simp)
        (r1 := fun m => .ok (.ptr p, m, {})) (fun x hx => by cases hx; exact ⟨rfl, rfl⟩) hr
      refine ⟨?_, ?_, s0, rs, k1, rfl⟩
      · rw [hty, hqt]
        cases t <;> simp_all [scalarTy, completeArray]
      · simp only [storeItems, hst]
    · -- a structure or union: no constant of the fragment
      obtain ⟨k, tag, rfl⟩ : ∃ k tag, t = .composite k tag := by
        cases t <;> simp only [scalarTy, objTy, Bool.false_eq_true, not_true_eq_false] at hsc hot
        · simp [linitOk] at hio'
          split at hio' <;> simp_all
        · exact ⟨_, _, rfl⟩
      have hi0 : i0 = .expr e := by simpa [unbraceAt] using hi
      subst hi0
      obtain ⟨val, hl⟩ := initObject_comp hio0
      simp only at hl
      subst hl
      obtain ⟨-, -, hA⟩ := staticItems_scalar (fun l hl => by
        simp only [List.mem_singleton] at hl
        subst hl
        exact ⟨rfl, rfl, rfl⟩) hsi
      obtain ⟨it, -, c, -, hit⟩ := AllItems.one hA
      exfalso
      cases c with
      | addr b d => cases b <;> simp [leafItem] at hit
      | _ => simp [leafItem] at hit
  | list its0 b =>
    have hi0 : i0 = .list its0 b := by
      cases t with
      | array => simpa [unbraceAt] using hi
      | composite => simpa [unbraceAt] using hi
      | _ => simp [linitIOk] at hio
    subst hi0
    by_cases hst : ∃ tag, t = .composite .struct tag
    · -- a structure
      obtain ⟨tag, rfl⟩ := hst
      obtain ⟨ci, es, hci, hes, hio⟩ : ∃ ci es, σ.tags.find? .struct tag = some ci ∧
          listExprs its0 = some es ∧
          (ci.decl.members.all (fun mb => scalarTy mb.ty && objTy σ.tags mb.ty) && !es.isEmpty &&
            decide (es.length ≤ ci.decl.members.length) &&
            (ci.decl.members.zip es).all fun (mb, e) => linitOk dm σ mb.ty e) = true := by
        rcases hx : listExprs its0 with _ | es <;> simp only [linitIOk, hx] at hio
        · cases hio
        rcases hf : σ.tags.find? .struct tag with _ | ci <;> simp only [hf] at hio
        · cases hio
        exact ⟨ci, es, rfl, rfl, hio⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hio
      obtain ⟨⟨⟨hmem, -⟩, hle⟩, hok0⟩ := hio
      have hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true := fun m hm => (hmem m hm).1
      have hotm : ∀ m ∈ ci.decl.members, objTy σ.tags m.ty = true := fun m hm => (hmem m hm).2
      have hci' := List.mem_of_find?_eq_some hci
      have hrun := ha.noRun ci hci'
      obtain ⟨hlen, -, -⟩ := ha.lay tag ci hci
      obtain ⟨ls, u, hL, hr0⟩ := initObject_slist (n := 99998)
        (P := fun S => PAgrees dm σ S ctx []) (fun S hS => by rw [hS.tenv]; exact hci)
        hsc hrun hlen hes hle ha
        (fun i e mb S n v0 S1 v S2 val S3 he hmb hS h1 h2 h3 => by
          have hme : (mb, e) ∈ ci.decl.members.zip es :=
            List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hmb, he⟩⟩
          exact hS.keep (elab_leaf hs hc hS (hok0 _ hme)
            (hotm mb (List.mem_of_getElem? hmb)) h1 h2 h3).1)
        hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      let mos := ci.decl.members.zip ci.offsets
      have hok : ∀ y ∈ mos.zip es, linitOk dm σ y.1.1.ty y.2 = true := fun y hy =>
        hok0 _ (mem_zip_zip _ _ _ y hy)
      have k1 := sleaves_keeps hs hc mos es s s0 leaves hL ha
        (fun y hy => hotm _ (List.of_mem_zip hy).1) hok
      have ha0 := ha.keep k1
      obtain ⟨hty, ⟨rs, rfl⟩, hA⟩ := staticItems_scalar (fun l hl => by
        obtain ⟨⟨y, hy, hlt⟩, h2, h3⟩ := hL.leaves l hl
        refine ⟨h2, h3, ?_⟩
        have := hsc _ (List.of_mem_zip hy).1
        rw [hlt]
        revert this
        cases y.1.ty <;> simp [scalarTy, isFloat]) hsi
      simp only [linitI, hes, hci] at hr
      obtain ⟨m2, e2, hr⟩ := bind_ok.1 hr
      rw [lmzeros_same hp hal hzero _ _
        (fun y hy => hsc _ (List.of_mem_zip (List.mem_of_mem_drop hy)).1) e2] at hr
      refine ⟨by rw [hty, hqt]; rfl, ?_, s0, rs, k1, rfl⟩
      exact lminits_items hs hc hsz hszp hgf hfp ha0.dm ha0.tenv mos es s s0 leaves items m m1 hL ha
        (fun y hy => ⟨hsc _ (List.of_mem_zip hy).1, hotm _ (List.of_mem_zip hy).1,
          hoff ci hci' y.2 (List.of_mem_zip hy).2⟩) hok hA hm hx hbase hr
    · -- an array
      obtain ⟨elem, len, es, rfl, hes, hio⟩ : ∃ elem len es, t = .array elem len ∧
          listExprs its0 = some es ∧ (scalarTy elem && !es.isEmpty && decide (es.length ≤ len) &&
            es.all (linitOk dm σ elem)) = true := by
        cases t <;> rcases hx : listExprs its0 with _ | es <;>
          simp only [linitIOk, hx, Bool.false_eq_true] at hio
        · exact ⟨_, _, es, rfl, rfl, hio⟩
        · rename_i k tag
          cases k
          · exact absurd ⟨tag, rfl⟩ hst
          · simp only [Bool.false_eq_true] at hio
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hio
      obtain ⟨⟨⟨hsc, hne⟩, hle⟩, hok0⟩ := hio
      obtain ⟨len', rfl⟩ : ∃ l, len = l + 1 := by
        have := List.length_pos_iff.2 hne
        exact ⟨len - 1, by omega⟩
      have hstr : ∀ e ∈ es, asString e = none := fun e he => linitOk_asString (hok0 e he)
      have hotE : objTy σ.tags elem = true := by
        simp only [objTy, Bool.and_eq_true] at hot
        exact hot.2
      obtain ⟨ls, u, hL, hr0⟩ := initObject_list (n := 99998) hsc (by omega) hes hle hstr hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      have k1 := leaves_keeps hs hc hotE es 0 s s0 leaves hL ha hok0
      have ha0 := ha.keep k1
      obtain ⟨hty, ⟨rs, rfl⟩, hA⟩ := staticItems_scalar (fun l hl => by
        obtain ⟨h1, h2, h3⟩ := hL.leaves l hl
        refine ⟨h2, h3, ?_⟩
        rw [h1]
        revert hsc
        cases elem <;> simp [scalarTy, isFloat]) hsi
      simp only [linitI, hes] at hr
      obtain ⟨m2, e2, hr⟩ := bind_ok.1 hr
      rw [lzeros_same hsc hp hal hzero _ _ e2] at hr
      refine ⟨by rw [hty, hqt]; rfl, ?_, s0, rs, k1, rfl⟩
      exact linits_items hs hc hsz hszp hgf hfp hsc hotE ha0.dm ha0.tenv es 0 s s0 leaves items m m1
        hL ha hok0 hA hm hx hr

/-- What the elaboration of the constant initializer of an object with
static storage duration of the fragment does to the elaborator's state
(`staticInit`): it keeps what the elaboration of its expressions keeps
(`PKeeps`: the scopes, the types, the program, …), and notes in `refs`
the names of the objects and functions whose address it takes
(`noteRef`, §6.6p9); the type is that of the object (§6.7.9p22 does not
apply: the array of the fragment has a size). -/
theorem staticInit_keeps {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm)
    {s s' : Elab.St} {x : String} {qt : QType} {t : CType} {i0 i : Ast.Init}
    {items : List InitItem} {ty : CType}
    (ha : PAgrees dm σ s ctx env) (hqt : qt.ty = t) (hi : unbraceAt t i0 = i)
    (hok : ldeclOk dm σ x t = true) (hio : linitIOk dm σ t i = true)
    (he : staticInit qt i0 s = .ok ((items, ty), s')) :
    ty = t ∧ ∃ s0 rs, PKeeps s s0 ∧ s' = { s0 with refs := rs ++ s0.refs } := by
  have hot : objTy σ.tags t = true := by
    simp only [ldeclOk, Bool.and_eq_true] at hok
    exact hok.1.2
  unfold staticInit at he
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, hio0, hsi⟩ := bind_ok.1 he
  rw [show fuel = 99998 + 1 + 1 from rfl, hqt] at hio0
  cases i with
  | expr e =>
    have hio' : linitOk dm σ t e = true := hio
    by_cases hsc : scalarTy t = true
    · have hu : unbrace i0 = .expr e := by rw [← unbraceAt_scalar hsc, hi]
      obtain ⟨n', v0, s1, v, s2, val, h1, h2, h3, hr0⟩ := initObject_scalar _ hsc hu hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      obtain ⟨k1, -⟩ := elab_leaf hs hc ha hio' hot h1 h2 h3
      obtain ⟨hty, ⟨rs, rfl⟩, -⟩ := staticItems_scalar (fun l hl => by
        simp only [List.mem_singleton] at hl
        subst hl
        refine ⟨rfl, rfl, ?_⟩
        cases t <;> simp_all [scalarTy, isFloat]) hsi
      refine ⟨?_, s0, rs, k1, rfl⟩
      rw [hty, hqt]
      cases t <;> simp_all [scalarTy, completeArray]
    · obtain ⟨k, tag, rfl⟩ : ∃ k tag, t = .composite k tag := by
        cases t <;> simp only [scalarTy, objTy, Bool.false_eq_true, not_true_eq_false] at hsc hot
        · simp [linitOk] at hio'
          split at hio' <;> simp_all
        · exact ⟨_, _, rfl⟩
      have hi0 : i0 = .expr e := by simpa [unbraceAt] using hi
      subst hi0
      obtain ⟨val, hl⟩ := initObject_comp hio0
      simp only at hl
      subst hl
      obtain ⟨-, -, hA⟩ := staticItems_scalar (fun l hl => by
        simp only [List.mem_singleton] at hl
        subst hl
        exact ⟨rfl, rfl, rfl⟩) hsi
      obtain ⟨it, -, c, -, hit⟩ := AllItems.one hA
      exfalso
      cases c with
      | addr b d => cases b <;> simp [leafItem] at hit
      | _ => simp [leafItem] at hit
  | list its0 b =>
    have hi0 : i0 = .list its0 b := by
      cases t with
      | array => simpa [unbraceAt] using hi
      | composite => simpa [unbraceAt] using hi
      | _ => simp [linitIOk] at hio
    subst hi0
    by_cases hst : ∃ tag, t = .composite .struct tag
    · obtain ⟨tag, rfl⟩ := hst
      obtain ⟨ci, es, hci, hes, hio⟩ : ∃ ci es, σ.tags.find? .struct tag = some ci ∧
          listExprs its0 = some es ∧
          (ci.decl.members.all (fun mb => scalarTy mb.ty && objTy σ.tags mb.ty) && !es.isEmpty &&
            decide (es.length ≤ ci.decl.members.length) &&
            (ci.decl.members.zip es).all fun (mb, e) => linitOk dm σ mb.ty e) = true := by
        rcases hx : listExprs its0 with _ | es <;> simp only [linitIOk, hx] at hio
        · cases hio
        rcases hf : σ.tags.find? .struct tag with _ | ci <;> simp only [hf] at hio
        · cases hio
        exact ⟨ci, es, rfl, rfl, hio⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hio
      obtain ⟨⟨⟨hmem, -⟩, hle⟩, hok0⟩ := hio
      have hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true := fun m hm => (hmem m hm).1
      have hotm : ∀ m ∈ ci.decl.members, objTy σ.tags m.ty = true := fun m hm => (hmem m hm).2
      have hrun := ha.noRun ci (List.mem_of_find?_eq_some hci)
      obtain ⟨hlen, -, -⟩ := ha.lay tag ci hci
      obtain ⟨ls, u, hL, hr0⟩ := initObject_slist (n := 99998)
        (P := fun S => PAgrees dm σ S ctx env) (fun S hS => by rw [hS.tenv]; exact hci)
        hsc hrun hlen hes hle ha
        (fun i e mb S n v0 S1 v S2 val S3 he hmb hS h1 h2 h3 => by
          have hme : (mb, e) ∈ ci.decl.members.zip es :=
            List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hmb, he⟩⟩
          exact hS.keep (elab_leaf hs hc hS (hok0 _ hme)
            (hotm mb (List.mem_of_getElem? hmb)) h1 h2 h3).1)
        hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      have k1 := sleaves_keeps hs hc (ci.decl.members.zip ci.offsets) es s s0 leaves hL ha
        (fun y hy => hotm _ (List.of_mem_zip hy).1) (fun y hy => hok0 _ (mem_zip_zip _ _ _ y hy))
      obtain ⟨hty, ⟨rs, rfl⟩, -⟩ := staticItems_scalar (fun l hl => by
        obtain ⟨⟨y, hy, hlt⟩, h2, h3⟩ := hL.leaves l hl
        refine ⟨h2, h3, ?_⟩
        have := hsc _ (List.of_mem_zip hy).1
        rw [hlt]
        revert this
        cases y.1.ty <;> simp [scalarTy, isFloat]) hsi
      exact ⟨by rw [hty, hqt]; rfl, s0, rs, k1, rfl⟩
    · obtain ⟨elem, len, es, rfl, hes, hio⟩ : ∃ elem len es, t = .array elem len ∧
          listExprs its0 = some es ∧ (scalarTy elem && !es.isEmpty && decide (es.length ≤ len) &&
            es.all (linitOk dm σ elem)) = true := by
        cases t <;> rcases hx : listExprs its0 with _ | es <;>
          simp only [linitIOk, hx, Bool.false_eq_true] at hio
        · exact ⟨_, _, es, rfl, rfl, hio⟩
        · rename_i k tag
          cases k
          · exact absurd ⟨tag, rfl⟩ hst
          · simp only [Bool.false_eq_true] at hio
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hio
      obtain ⟨⟨⟨hsc, hne⟩, hle⟩, hok0⟩ := hio
      obtain ⟨len', rfl⟩ : ∃ l, len = l + 1 := by
        have := List.length_pos_iff.2 hne
        exact ⟨len - 1, by omega⟩
      have hstr : ∀ e ∈ es, asString e = none := fun e he => linitOk_asString (hok0 e he)
      have hotE : objTy σ.tags elem = true := by
        simp only [objTy, Bool.and_eq_true] at hot
        exact hot.2
      obtain ⟨ls, u, hL, hr0⟩ := initObject_list (n := 99998) hsc (by omega) hes hle hstr hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      have k1 := leaves_keeps hs hc hotE es 0 s s0 leaves hL ha hok0
      obtain ⟨hty, ⟨rs, rfl⟩, -⟩ := staticItems_scalar (fun l hl => by
        obtain ⟨h1, h2, h3⟩ := hL.leaves l hl
        refine ⟨h2, h3, ?_⟩
        rw [h1]
        revert hsc
        cases elem <;> simp [scalarTy, isFloat]) hsi
      exact ⟨by rw [hty, hqt]; rfl, s0, rs, k1, rfl⟩

/-- The start-up's stores expose no address. -/
theorem NoExposed.storeItems {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ {its : List InitItem} {m m' : Mem}, NoExposed m →
    storeItems dm gl fp p its m = .ok m' → NoExposed m'
  | [], m, m', hx, h => by cases h; exact hx
  | it :: its, m, m', hx, h => by
    simp only [Front.Sem.storeItems] at h
    split at h
    · rename_i m1 h1
      obtain ⟨q, bs, hq⟩ := storeItem_bytes h1
      exact NoExposed.storeItems (hx.store hq) h
    · cases h

/-- A new allocation is not exposed (TS 6010). -/
theorem NoExposed.alloc {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (hx : NoExposed m)
    (h : m.alloc k sz al ro init = some (m', id)) : NoExposed m' := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro i a ha
    rw [List.getElem?_append] at ha
    split at ha
    · exact hx i a ha
    · simp only [List.getElem?_singleton] at ha
      split at ha
      · cases ha; rfl
      · cases ha
  · cases h

end

end safecc.Front.Sem
