-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelInstr
import safecc.Compiler.RegProof

/-!
# Pass 4: instruction selection preserves behaviour

The forward simulation of the graph machine (`Cfg`) by the selection
machine (`Sel`) for a translated program (`docs/planning/04-compiler.md`,
pass 4). Memory is the same in both machines; temporaries and registers
match (`SelSim.RM`); each graph step is matched by the chain of operations
selected for it (`SelSim.chain`, `SelSim.sel_instr`).
-/

namespace safecc.Compiler.SelCorrect

open safecc.C (callable callable_int Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel Fun
  mainType startProgram Platform)
open safecc.C.Interp
open Flat (Temp Temps)
open Sel (Val Regs Op ofInt ofValue toValue)
open SelSim (VM RM DMOK AddrsOK chain trBody_node run_step sel_instr Op.isCall execOps
  convert_ofInt_eq convert_ofInt convert_convert ofInt_eq_zero ofInt_inj ofInt_lt ofInt_ofInt
  convert_ofInt_of)
open Kit (mapFun mapCtx bind_ok bind_ok_of pure_ok)

/-! ## Values -/

theorem stuck_ok {α : Type} {msg : String} {m : Mem} {r : α × Mem}
    (h : (stuck msg : Act α) m = .ok r) : False := nomatch h

/-- A C value whose integers fit registers is represented by its word. -/
theorem vm_ofValue {dm : DataModel} {X : Nat} {v : Value}
    (h : ∀ k x, v = .int k x → dm.inRange k x ∧ dm.width k ≤ X)
    (hp : ∀ p, v = .ptr p → p.addr < 2 ^ X) (hb : ∀ k x t, v ≠ .byte k x t) :
    VM dm X v (ofValue X v) := by
  cases v with
  | int k x => exact .int (h k x rfl).1 (h k x rfl).2
  | byte k x t => exact absurd rfl (hb k x t)
  | ptr p => exact .ptr (hp p rfl)
  | agg bs => exact .agg bs
  | void => exact .void _
  | missing => exact .missing

/-- The value stored from a register is stored as the C value it stands
for. -/
theorem encode_toValue {B : Type} {ctx : Ctx B} {X : Nat} {t : CType} {s : Nat} {v : Value}
    {w : Val} {m : Mem} {r : List safecc.C.MemByte × Mem} (hd : DMOK ctx.dm X)
    (hv : VM ctx.dm X v w) (ht : Select.fitsTy X ctx.dm t = true)
    (h : encodeVal ctx t s v m = .ok r) : encodeVal ctx t s (toValue ctx.dm t w) m = .ok r :=
  SelSim.encodeVal_vm hd ht hv h

theorem storeVal_toValue {B : Type} {ctx : Ctx B} {X : Nat} {t : CType} {p : Pointer}
    {v : Value} {w : Val} {m : Mem} {r : Unit × Mem} (hd : DMOK ctx.dm X)
    (hv : VM ctx.dm X v w) (ht : Select.fitsTy X ctx.dm t = true)
    (h : storeVal ctx t p v m = .ok r) : storeVal ctx t p (toValue ctx.dm t w) m = .ok r := by
  rw [RegProof.storeVal_eq] at h ⊢
  obtain ⟨sa, m1, h1, h⟩ := bind_ok h
  obtain ⟨s, a⟩ := sa
  obtain ⟨bs, m2, h2, h⟩ := bind_ok h
  exact bind_ok_of h1 (bind_ok_of (encode_toValue hd hv ht h2) h)


/-! ## Arguments -/

/-- Argument values and registers match. -/
inductive VMs (dm : DataModel) (X : Nat) : List Value → List Val → Prop
  | nil : VMs dm X [] []
  | cons {v : Value} {w : Val} {vs : List Value} {ws : List Val} :
      VM dm X v w → VMs dm X vs ws → VMs dm X (v :: vs) (w :: ws)

theorem VMs.length {dm : DataModel} {X : Nat} {vs : List Value} {ws : List Val}
    (h : VMs dm X vs ws) : vs.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem VMs.map {dm : DataModel} {X : Nat} {tmp : Temps} {r : Regs} (h : RM dm X tmp r) :
    ∀ (ts : List Temp), VMs dm X (ts.map tmp) (ts.map r)
  | [] => .nil
  | t :: ts => .cons (h t) (VMs.map h ts)

theorem argValues_nil (dm : DataModel) (ps : List (Ident × CType)) :
    Sel.argValues dm ps [] = [] := rfl

theorem argValues_cons (dm : DataModel) (p : Ident × CType) (ps : List (Ident × CType))
    (w : Val) (ws : List Val) :
    Sel.argValues dm (p :: ps) (w :: ws) = toValue dm p.2 w :: Sel.argValues dm ps ws := by
  simp [Sel.argValues, List.mapIdx_cons]

theorem argValues_length (dm : DataModel) (ps : List (Ident × CType)) (ws : List Val) :
    (Sel.argValues dm ps ws).length = ws.length := by
  simp [Sel.argValues]

theorem forIn_args {dm : DataModel} {X : Nat}
    (f : (Ident × CType) × Value → PUnit → Act (ForInStep PUnit))
    (hf : ∀ (p : Ident × CType) (v : Value) (w : Val) (m : Mem) (r : ForInStep PUnit × Mem),
      VM dm X v w → Select.fitsTy X dm p.2 = true → f (p, v) ⟨⟩ m = .ok r →
      f (p, toValue dm p.2 w) ⟨⟩ m = .ok r) :
    ∀ (ps : List (Ident × CType)) (vs : List Value) (ws : List Val), VMs dm X vs ws →
      (∀ p ∈ ps, Select.fitsTy X dm p.2 = true) → ∀ (m : Mem) (r : PUnit × Mem),
      forIn (ps.zip vs) ⟨⟩ f m = .ok r →
      forIn (ps.zip (Sel.argValues dm ps ws)) ⟨⟩ f m = .ok r
  | [], _, _, _, _, m, r, h => h
  | _ :: _, [], [], .nil, _, m, r, h => h
  | p :: ps, v :: vs, w :: ws, .cons hv hvs, hp, m, r, h => by
    rw [argValues_cons]
    simp only [List.zip_cons_cons, List.forIn_cons] at h ⊢
    obtain ⟨st, m1, h1, h2⟩ := bind_ok h
    refine bind_ok_of (hf p v w m (st, m1) hv (hp p (by simp)) h1) ?_
    cases st with
    | done b => exact h2
    | yield b =>
      exact forIn_args f hf ps vs ws hvs (fun q hq => hp q (List.mem_cons_of_mem _ hq)) m1 r h2


theorem bindParams_sel {B : Type} {ctx : Ctx B} {X : Nat} {fty fdty : CType}
    {ps : List (Ident × CType)} {vs : List Value} {ws : List Val} {m : Mem}
    {r : (Env × List AllocId) × Mem} (hd : DMOK ctx.dm X) (hv : VMs ctx.dm X vs ws)
    (hp : ∀ p ∈ ps, Select.fitsTy X ctx.dm p.2 = true)
    (h : bindParams ctx fty fdty ps vs m = .ok r) :
    bindParams ctx fty fdty ps (Sel.argValues ctx.dm ps ws) m = .ok r := by
  have hl : (Sel.argValues ctx.dm ps ws).length = vs.length := by
    rw [argValues_length, hv.length]
  unfold bindParams at h ⊢
  rw [hl]
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; cases h1
  rename_i hc
  simp only [hc, ↓reduceIte]
  dsimp only at h ⊢
  obtain ⟨ei, m2, h2, h⟩ := bind_ok h
  refine bind_ok_of h2 ?_
  obtain ⟨env, ids⟩ := ei
  obtain ⟨u3, m3, h3, h⟩ := bind_ok h
  refine bind_ok_of (forIn_args (X := X) _ ?_ ps vs ws hv hp m2 (u3, m3) h3) h
  intro p v w m r hvw ht hf
  obtain ⟨x, t⟩ := p
  dsimp only at hf ⊢
  cases hlk : List.lookup x env with
  | some q =>
    rw [hlk] at hf
    obtain ⟨u, m', hs, hf⟩ := bind_ok hf
    exact bind_ok_of (storeVal_toValue hd hvw ht hs) hf
  | none =>
    rw [hlk] at hf
    obtain ⟨_, _, hs, _⟩ := bind_ok hf
    exact (stuck_ok hs).elim


/-! ## Returns -/

theorem retCheck_sel {dm : DataModel} {X : Nat} {t : CType} {v : Value} {w : Val} {m : Mem}
    {r : Unit × Mem} (hd : DMOK dm X) (ht : t.isFloat = false) (hv : VM dm X v w)
    (h : retCheck t v m = .ok r) :
    retCheck t (toValue dm t w) m = .ok r ∧ VM dm X v (ofValue X (toValue dm t w)) := by
  cases hv with
  | @int k' x hr hw =>
    cases t with
    | int k =>
      simp only [retCheck] at h
      split at h
      · subst k'
        simp only [toValue, convert_ofInt_eq hd hr hw]
        exact ⟨by simp only [retCheck, ↓reduceIte]; exact h, by simp only [ofValue]; exact .int hr hw⟩
      · exact (stuck_ok h).elim
    | pointer => exact (stuck_ok h).elim
    | composite => exact (stuck_ok h).elim
    | float kf => cases ht
    | _ =>
      refine ⟨h, ?_⟩
      simp only [toValue, ofValue]
      rw [ofInt_ofInt]; exact .int hr hw
  | @byte k' x tg hc hr hw hz =>
    cases t with
    | int k =>
      simp only [retCheck] at h
      split at h
      · rename_i hk
        obtain ⟨rfl, -⟩ := hk
        simp only [toValue, hc, convert_ofInt_eq hd hr hw, ↓reduceIte]
        exact ⟨by simp only [retCheck, hc, and_self, ↓reduceIte]; exact h, by
          simp only [ofValue]; exact .byte hc hr hw hz⟩
      · exact (stuck_ok h).elim
    | pointer => exact (stuck_ok h).elim
    | composite => exact (stuck_ok h).elim
    | float kf => cases ht
    | _ =>
      refine ⟨h, ?_⟩
      simp only [toValue, ofValue]
      rw [ofInt_ofInt]; exact .byte hc hr hw hz
  | ptr hp => exact ⟨h, .ptr hp⟩
  | agg bs =>
    cases t with
    | float kf => cases ht
    | _ => exact ⟨h, .agg bs⟩
  | void w =>
    cases t with
    | float kf => cases ht
    | _ => exact (stuck_ok h).elim
  | missing => cases h

/-- Leaving a function: the selection machine returns the word of the
value the graph machine returns. -/
theorem leaveFun_sel {B : Type} {ctx : Ctx B} {X : Nat} {fd : Fun B} {ids : List AllocId}
    {t : Option Temp} {tmp : Temps} {regs : Regs} {m m' : Mem} {v : Value}
    (hd : DMOK ctx.dm X) (hf : fd.ret.isFloat = false) (hrm : RM ctx.dm X tmp regs)
    (h : leaveFun ctx fd ids (.ret (t.map tmp)) m = .ok (v, m')) :
    ∃ v', leaveFun ctx fd ids (.ret (t.map fun u => toValue ctx.dm fd.ret (regs u))) m =
      .ok (v', m') ∧ VM ctx.dm X v (ofValue X v') := by
  unfold leaveFun at h ⊢
  obtain ⟨_, m0, hpf, h⟩ := bind_ok h
  obtain ⟨_, m1, hk, h⟩ := bind_ok h
  cases t with
  | some u =>
    obtain ⟨_, m2, hc, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨hc', hv⟩ := retCheck_sel hd hf (hrm u) hc
    exact ⟨_, bind_ok_of hpf (bind_ok_of hk (bind_ok_of hc' rfl)), hv⟩
  | none =>
    simp only [Option.map_none] at h ⊢
    refine ⟨v, bind_ok_of hpf (bind_ok_of hk h), vm_ofValue ?_ ?_ ?_⟩
    · intro k x hx
      split at h
      · obtain ⟨rfl, -⟩ := pure_ok h; cases hx
      · split at h
        · obtain ⟨rfl, -⟩ := pure_ok h
          cases hx
          refine ⟨?_, hd.int⟩
          unfold DataModel.inRange DataModel.minValue DataModel.maxValue
          have : (0 : Int) < 2 ^ (ctx.dm.width .int - 1) := Int.pow_pos (by decide)
          simp [DataModel.isSigned]; omega
        · obtain ⟨rfl, -⟩ := pure_ok h; cases hx
    · intro p hx
      split at h
      · obtain ⟨rfl, -⟩ := pure_ok h; cases hx
      · split at h <;> (obtain ⟨rfl, -⟩ := pure_ok h; cases hx)
    · intro k x tg hx
      split at h
      · obtain ⟨rfl, -⟩ := pure_ok h; cases hx
      · split at h <;> (obtain ⟨rfl, -⟩ := pure_ok h; cases hx)


/-! ## Branches -/

theorem ptrEq_ok {m : Mem} {p q : Pointer} {b : Bool} (h : m.ptrEq p q = .ok b) :
    b = (p.addr == q.addr) := by
  unfold Mem.ptrEq at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem bits_int {X : Nat} (x : Int) : (Val.int (ofInt X x)).bits X = ofInt X x :=
  Nat.mod_eq_of_lt (ofInt_lt X x)

/-- A condition: the word is non-zero exactly when the scalar is true. -/
theorem truth_sel {dm : DataModel} {X : Nat} {v : Value} {w : Val} {m m' : Mem} {b : Bool}
    (hd : DMOK dm X) (hv : VM dm X v w) (h : truth v m = .ok (b, m')) :
    (w.bits X != 0) = b ∧ m' = m := by
  cases hv with
  | @byte k x t hc hr hw =>
    cases t with
    | indet => obtain ⟨_, _, h1, -⟩ := bind_ok h; cases h1
    | prov i =>
      obtain ⟨rfl, rfl⟩ := pure_ok (show (pure (x != 0) : Act Bool) m = _ from h)
      refine ⟨?_, rfl⟩
      rw [show (Val.byte (ofInt X x) (.prov i)).bits X = (Val.int (ofInt X x)).bits X from rfl,
        bits_int, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
      exact not_congr (ofInt_eq_zero hd hr hw)
  | @int k x hr hw =>
    simp only [truth] at h
    cases h
    refine ⟨?_, rfl⟩
    rw [bits_int, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    exact not_congr (ofInt_eq_zero hd hr hw)
  | @ptr p _ =>
    simp only [truth] at h
    obtain ⟨m0, m1, h0, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h0
    obtain ⟨e, m2, he, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    cases hpe : m.ptrEq p .null with
    | error u => simp [liftUB, hpe] at he; cases he
    | ok e' =>
      simp only [liftUB, hpe] at he
      obtain ⟨rfl, rfl⟩ := pure_ok he
      rw [ptrEq_ok hpe]
      simp only [Val.bits, safecc.C.Pointer.null]
      refine ⟨?_, trivial⟩
      rw [Bool.eq_iff_iff]; simp
  | agg => exact (stuck_ok h).elim
  | void => exact (stuck_ok h).elim
  | missing => cases h

/-- A case table: with every case value in range of the controlling
integer's kind, looking up its word finds the same node. -/
theorem lookup_sel {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} (hd : DMOK dm X)
    (hr : dm.inRange k x) (hw : dm.width k ≤ X) :
    ∀ (cases : List (Int × Nat)), (cases.all fun c => decide (dm.inRange k c.1)) = true →
      (cases.map fun (c, n) => (ofInt X c, n)).lookup (ofInt X x) = cases.lookup x
  | [], _ => rfl
  | (c, n) :: cs, hc => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : x = c
    · subst e; simp
    · have : ¬ ofInt X x = ofInt X c := fun h => e (ofInt_inj hd hr hc.1 hw h)
      have h1 : (ofInt X x == ofInt X c) = false := by simpa using this
      have h2 : (x == c) = false := by simpa using e
      rw [h1, h2]
      exact lookup_sel hd hr hw cs hc.2


/-! ## The scratch temporary -/

theorem foldl_max_le (l : List Temp) (a : Nat) :
    a ≤ l.foldl (fun m t => max m (t + 1)) a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons t l ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem lt_foldl_max (l : List Temp) (a : Nat) :
    ∀ t ∈ l, t < l.foldl (fun m t => max m (t + 1)) a := by
  induction l generalizing a with
  | nil => intro t h; cases h
  | cons u l ih =>
    intro t h
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        (foldl_max_le l _)
    · exact ih _ t h

theorem le_scratch_foldl (l : List Cfg.Instr) (a : Nat) :
    a ≤ l.foldl (fun m i => (Select.temps i).foldl (fun m t => max m (t + 1)) m) a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.le_trans (foldl_max_le _ _) (ih _)

theorem lt_scratch_foldl (l : List Cfg.Instr) (a : Nat) :
    ∀ i ∈ l, ∀ t ∈ Select.temps i,
      t < l.foldl (fun m i => (Select.temps i).foldl (fun m t => max m (t + 1)) m) a := by
  induction l generalizing a with
  | nil => intro i h; cases h
  | cons j l ih =>
    intro i h t ht
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (lt_foldl_max _ _ t ht) (le_scratch_foldl l _)
    · exact ih _ i h t ht

/-- Every temporary of a graph is below its scratch temporary. -/
theorem lt_scratch {g : Cfg.Graph} {n : Nat} {i : Cfg.Instr} (h : g.code[n]? = some i) :
    ∀ t ∈ Select.temps i, t < Select.scratch g := by
  unfold Select.scratch
  rw [← Array.foldl_toList]
  exact lt_scratch_foldl _ _ i (by
    have := Array.mem_of_getElem? h
    simpa using this)

theorem dest_mem (ins : Flat.Instr) : ins.dest ∈ Select.instrTemps ins := by
  cases ins <;> simp [Flat.Instr.dest, Select.instrTemps]

/-! ## Functions -/

theorem lookup_mem {α β : Type} [BEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → b ∈ l.map (·.2)
  | [], h => by cases h
  | (a', b') :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookupFun_mem {B : Type} {ctx : Ctx B} {p : Pointer} {m m' : Mem} {fd : Fun B}
    (h : lookupFun ctx p m = .ok (fd, m')) : fd ∈ ctx.funcs.map (·.2) := by
  unfold lookupFun at h
  cases hp : p.prov with
  | empty => simp [hp] at h; cases h
  | alloc id =>
    simp only [hp] at h
    cases hf : ctx.funcs.lookup id <;> cases ha : m.allocs[id]? <;>
      simp [hf, ha, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_ok (x := pushFrame ctx _) h
      cases h; exact lookup_mem hf
    · cases h


/-! ## Addresses of objects -/

theorem allocObject_addr {s a : Nat} {init : List safecc.C.MemByte} {m m' : Mem}
    {r : AllocId × Nat} (hb : m.Bounded) (h : allocObject s a init m = .ok (r, m')) : r.2 < m'.limit := by
  have hx := (grows_allocObject s a init).ext m r m' h
  unfold allocObject at h
  have e : ∀ {β : Type} (f : Mem → Act β), (get >>= f) m = f m m := fun _ => rfl
  rw [e] at h
  revert h
  cases hm : m.alloc safecc.C.AllocKind.object s a false init with
  | none => intro h; cases h
  | some p =>
    obtain ⟨m2, id⟩ := p
    intro h
    cases h
    obtain ⟨al, ha, -⟩ := Mem.alloc_slot hm
    have hq : (al.base, al.size) ∈ m'.places := by
      unfold Mem.places
      exact List.mem_map.2 ⟨al, List.mem_of_getElem? ha, rfl⟩
    have := hx.bounded hb _ hq
    dsimp only
    rw [getElem!_pos m'.allocs id (List.getElem?_eq_some_iff.1 ha).1]
    rw [(List.getElem?_eq_some_iff.1 ha).2]
    omega

theorem foldlM_addrs {X : Nat}
    (f : Env × List AllocId → Ident × CType → Act (Env × List AllocId))
    (hf : ∀ b d m m' r, m.Bounded → m.limit ≤ 2 ^ X → AddrsOK X b.1 → f b d m = .ok (r, m') →
      AddrsOK X r.1 ∧ Mem.Extends m m') :
    ∀ (decls : List (Ident × CType)) (b : Env × List AllocId) (m m' : Mem)
      (r : Env × List AllocId), m.Bounded → m.limit ≤ 2 ^ X → AddrsOK X b.1 →
      decls.foldlM f b m = .ok (r, m') → AddrsOK X r.1
  | [], b, m, m', r, _, _, he, h => by cases h; exact he
  | d :: decls, b, m, m', r, hb, hl, he, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨r1, m1, h1, h⟩ := bind_ok h
    obtain ⟨he1, hx⟩ := hf b d m m1 r1 hb hl he h1
    exact foldlM_addrs f hf decls r1 m1 m' r (hx.bounded hb) (by rw [hx.limit]; exact hl) he1 h

theorem allocObjects_addrs {B : Type} {ctx : Ctx B} {X : Nat} {env : Env}
    {decls : List (Ident × CType)} {m m' : Mem} {r : Env × List AllocId}
    (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X) (he : AddrsOK X env)
    (h : allocObjects ctx env decls m = .ok (r, m')) : AddrsOK X r.1 := by
  unfold allocObjects at h
  refine foldlM_addrs _ ?_ decls _ m m' r hb hl he h
  intro b d m m' r hb hl he h
  obtain ⟨env, ids⟩ := b
  obtain ⟨x, t⟩ := d
  obtain ⟨sa, m2, h2, h1⟩ := bind_ok h
  obtain ⟨ib, m3, h3, h1⟩ := bind_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  have hx2 := (grows_sizeAlignOf ctx t).ext m _ m2 h2
  have hx3 := (grows_allocObject _ _ _).ext m2 _ m3 h3
  have hlt := allocObject_addr (hx2.bounded hb) h3
  refine ⟨?_, hx2.trans hx3⟩
  intro e he'
  rcases List.mem_cons.1 he' with rfl | he'
  · show ib.2 < 2 ^ X
    rw [hx3.limit, hx2.limit] at hlt; omega
  · exact he e he'


/-- The variables in scope and the saved scopes have addresses below
`2^X`. -/
def ScopesOK (X : Nat) (env : Env) (scopes : List Cfg.Scope) : Prop :=
  AddrsOK X env ∧ ∀ sc ∈ scopes, AddrsOK X sc.2

theorem closeScopes_addrs {X : Nat} :
    ∀ (k : Nat) (env : Env) (scopes : List Cfg.Scope) (m m' : Mem) (r : Env × List Cfg.Scope),
      ScopesOK X env scopes → Cfg.closeScopes k env scopes m = .ok (r, m') → ScopesOK X r.1 r.2
  | 0, env, scopes, m, m', r, hs, h => by cases h; exact hs
  | _ + 1, _, [], _, _, _, _, h => (stuck_ok h).elim
  | k + 1, env, (ids, env') :: scopes, m, m', r, hs, h => by
    simp only [Cfg.closeScopes] at h
    obtain ⟨_, m1, _, h⟩ := bind_ok h
    exact closeScopes_addrs k env' scopes m1 m' r
      ⟨hs.2 _ List.mem_cons_self, fun sc h => hs.2 sc (List.mem_cons_of_mem _ h)⟩ h

theorem bindParams_addrs {B : Type} {ctx : Ctx B} {X : Nat} {fty fdty : CType}
    {ps : List (Ident × CType)} {vs : List Value} {m m' : Mem} {r : Env × List AllocId}
    (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (h : bindParams ctx fty fdty ps vs m = .ok (r, m')) : AddrsOK X r.1 := by
  unfold bindParams at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; cases h1
  dsimp only at h
  obtain ⟨ei, m2, h2, h⟩ := bind_ok h
  obtain ⟨env, ids⟩ := ei
  obtain ⟨_, m3, _, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact allocObjects_addrs hb hl (fun e h => by cases h) h2


/-! ## The simulation relation -/

/-- What the simulation needs of the program's context: the data model,
supported functions (`Select.funOk`), and addresses of named objects and
functions below `2^X`. Start-up establishes it (`ctxOK_start`). -/
structure CtxOK (ctx : Ctx Cfg.Graph) (X : Nat) : Prop where
  dm : DMOK ctx.dm X
  funs : ∀ fd ∈ ctx.funcs.map (·.2), Select.funOk X ctx.dm fd = true
  globals : AddrsOK X ctx.globals
  funPtrs : AddrsOK X ctx.funPtrs

variable (ctx : Ctx Cfg.Graph) (X : Nat)

/-- The context of the translated program. -/
abbrev sctx : Ctx Sel.Graph := mapCtx (Select.trBody X ctx.dm ctx.tenv) ctx

/-- The activation of the selection machine for an activation of the graph
machine, with registers `r`. -/
def selAct (a : Cfg.Activation) (r : Regs) : Sel.Activation :=
  { fd := mapFun (Select.trBody X ctx.dm ctx.tenv) a.fd, params := a.params, pc := a.pc,
    env := a.env, scopes := a.scopes, regs := r }

/-- An activation and registers match: temporaries and registers match, the
source never wrote the scratch temporaries, the function is supported, and
addresses of variables are below `2^X`. -/
structure AOK (a : Cfg.Activation) (r : Regs) : Prop where
  regs : RM ctx.dm X a.tmp r
  scratch : ∀ t, Select.scratch a.fd.body ≤ t → a.tmp t = .void
  ok : Select.funOk X ctx.dm a.fd = true
  addrs : ScopesOK X a.env a.scopes

inductive RS : Cfg.Stack → Sel.Stack → Prop
  | nil : RS [] []
  | cons {f : Cfg.Frame} {r : Regs} {stk : Cfg.Stack} {stk' : Sel.Stack} :
      AOK ctx X f.act r → f.d < Select.scratch f.act.fd.body → RS stk stk' →
      RS (f :: stk) (⟨f.d, selAct ctx X f.act r⟩ :: stk')

/-- A condition on the bottom of a stack: the bottom frame's function
returns `int` (it is `main`), or `p` if the stack is empty. -/
def Bot (stk : Cfg.Stack) (p : Prop) : Prop :=
  match stk.getLast? with
  | some f => f.act.fd.ret = .int .int
  | none => p

theorem Bot.push {stk : Cfg.Stack} {f : Cfg.Frame} {p : Prop}
    (h : Bot stk (f.act.fd.ret = .int .int)) : Bot (f :: stk) p := by
  unfold Bot at h ⊢
  cases stk with
  | nil => simpa using h
  | cons g stk => rw [List.getLast?_cons_cons]; exact h

theorem Bot.pop {stk : Cfg.Stack} {f : Cfg.Frame} {p : Prop}
    (h : Bot (f :: stk) p) : Bot stk (f.act.fd.ret = .int .int) := by
  unfold Bot at h ⊢
  cases stk with
  | nil => simpa using h
  | cons g stk => rw [List.getLast?_cons_cons] at h; exact h

theorem Bot.mono {stk : Cfg.Stack} {p q : Prop} (h : Bot stk p) (hpq : p → q) : Bot stk q := by
  unfold Bot at h ⊢
  revert h
  cases stk.getLast? with
  | some f => exact id
  | none => exact hpq

inductive MS : Cfg.State → Sel.State → Prop
  | run {a : Cfg.Activation} {r : Regs} {stk : Cfg.Stack} {stk' : Sel.Stack} :
      AOK ctx X a r → RS ctx X stk stk' → Bot stk (a.fd.ret = .int .int) →
      MS (.run a stk) (.run (selAct ctx X a r) stk')
  | call {fty : CType} {fv : Value} {w : Val} {vs : List Value} {ws : List Val}
      {stk : Cfg.Stack} {stk' : Sel.Stack} :
      VM ctx.dm X fv w → VMs ctx.dm X vs ws → RS ctx X stk stk' → Bot stk (fty = mainType) →
      MS (.call fty fv vs stk) (.call fty w ws stk')
  | ret {v : Value} {w : Val} {stk : Cfg.Stack} {stk' : Sel.Stack} :
      VM ctx.dm X v w → RS ctx X stk stk' → Bot stk (v = .missing ∨ ∃ x, v = .int .int x) →
      MS (.ret v stk) (.ret w stk')

/-- The simulation relation: same memory, which is bounded below `2^X`. -/
def R (s : Cfg.State × Mem) (t : Sel.State × Mem) : Prop :=
  MS ctx X s.1 t.1 ∧ t.2 = s.2 ∧ s.2.Bounded ∧ s.2.limit ≤ 2 ^ X


/-! ## Steps -/

section Steps

variable {ctx : Ctx Cfg.Graph} {X : Nat}

theorem sel_run1 {s s' : Sel.State} {m m' : Mem}
    (hf : (Sel.lts (sctx ctx X)).final (s, m) = none)
    (h : Sel.step (sctx ctx X) s m = .ok (s', m')) :
    (Sel.lts (sctx ctx X)).run (0 + 1) (s, m) = .ok (s', m') := by
  rw [run_step _ h hf 0]; rfl

theorem cfg_step_op {a : Cfg.Activation} {stk : Cfg.Stack} {ins : Flat.Instr} {s : Nat}
    (hh : a.fd.body.code[a.pc]? = some (.op ins s))
    (hc : ∀ d fty f args, ins ≠ .call d fty f args) (m : Mem) :
    Cfg.step ctx (.run a stk) m = (ins.eval ctx a.env a.tmp >>= fun v =>
      pure (.run { a with pc := s, tmp := a.tmp.set ins.dest v } stk)) m := by
  cases ins with
  | call d fty f args => exact absurd rfl (hc d fty f args)
  | _ => simp only [Cfg.step, hh]

theorem leaveFun_int {B : Type} {ctx : Ctx B} {fd : Fun B} {ids : List AllocId}
    {t : Option Value} {m m' : Mem} {v : Value} (hr : fd.ret = .int .int)
    (h : leaveFun ctx fd ids (.ret t) m = .ok (v, m')) :
    v = .missing ∨ ∃ x, v = .int .int x := by
  unfold leaveFun at h
  obtain ⟨_, m0, _, h⟩ := bind_ok h
  obtain ⟨_, m1, _, h⟩ := bind_ok h
  cases t with
  | some u =>
    obtain ⟨_, m2, hc, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [hr] at hc
    cases u with
    | int k x =>
      simp only [retCheck] at hc
      split at hc
      · subst k; exact .inr ⟨x, rfl⟩
      · exact (stuck_ok hc).elim
    | byte k x t =>
      simp only [retCheck] at hc
      split at hc
      · rename_i hk; cases hk.2
      · exact (stuck_ok hc).elim
    | missing => exact .inl rfl
    | _ => exact (stuck_ok hc).elim
  | none =>
    simp only [hr] at h
    split at h
    · rename_i hv
      exact absurd hv (by decide)
    · split at h
      · obtain ⟨rfl, -⟩ := pure_ok h; exact .inr ⟨0, rfl⟩
      · obtain ⟨rfl, -⟩ := pure_ok h; exact .inl rfl

theorem bindParams_type {B : Type} {ctx : Ctx B} {fty fdty : CType}
    {ps : List (Ident × CType)} {vs : List Value} {m m' : Mem} {r : Env × List AllocId}
    (h : bindParams ctx fty fdty ps vs m = .ok (r, m')) : callable fdty fty = true := by
  unfold bindParams at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; cases h1
  · rename_i hc
    simp only [not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
    exact hc.1


theorem step_run (hc : CtxOK ctx X) {a : Cfg.Activation} {r : Regs} {stk : Cfg.Stack}
    {stk' : Sel.Stack} (ha : AOK ctx X a r) (hst : RS ctx X stk stk')
    (hbot : Bot stk (a.fd.ret = .int .int)) {m m' : Mem} {s' : Cfg.State}
    (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (hs : Cfg.step ctx (.run a stk) m = .ok (s', m')) :
    ∃ n t', (Sel.lts (sctx ctx X)).run (n + 1) (.run (selAct ctx X a r) stk', m) = .ok (t', m') ∧
      MS ctx X s' t' := by
  have hX : Sel.xlen (sctx ctx X) = X := hc.dm.ptr
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Cfg.step, hi] at hs; exact (stuck_ok hs).elim
  | some i =>
  obtain ⟨next, hh, ht⟩ := trBody_node X ctx.dm ctx.tenv a.fd.body hi
  have hh' : (selAct ctx X a r).fd.body.code[(selAct ctx X a r).pc]? =
      some (Select.selNode X ctx.dm ctx.tenv (Select.scratch a.fd.body) next i).1 := hh
  cases i with
  | jump k s =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨cr, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, sel_run1 rfl ?_, .run ⟨ha.regs, ha.scratch, ha.ok,
      closeScopes_addrs k _ _ _ _ _ ha.addrs h1⟩ hst hbot⟩
    simp only [Select.selNode] at hh'
    simp only [Sel.step, hh']
    exact bind_ok_of h1 rfl
  | cond t s1 s2 =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨b, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨hbits, rfl⟩ := truth_sel hc.dm (ha.regs t) h1
    have hwt : ((selAct ctx X a r).regs t).isWord = true :=
      (SelSim.truth_ok hc.dm (ha.regs t) h1).2.2
    refine ⟨0, _, sel_run1 rfl ?_, .run ⟨ha.regs, ha.scratch, ha.ok, ha.addrs⟩ hst hbot⟩
    simp only [Select.selNode] at hh'
    simp only [Sel.step, hh', hX, hwt, ↓reduceIte]
    show (pure _ : Act Sel.State) _ = _
    rw [show (selAct ctx X a r).regs t = r t from rfl, hbits]
    rfl
  | jumpTable t cases dflt =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨x, m1, h1, h⟩ := bind_ok hs
    obtain ⟨⟨k, hk⟩, rfl⟩ := Kit.asPromInt_ok h1
    obtain ⟨u, m2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have hv := ha.regs t
    rw [hk] at hv h2
    generalize e : r t = w at hv
    cases hv with
    | int hr hw =>
    simp only [caseCheck] at h2
    split at h2
    · rename_i hcs
      obtain ⟨-, rfl⟩ := pure_ok h2
      have hcs' : (cases.all fun c => decide (ctx.dm.inRange k c.1)) = true := by
        simpa [List.all_map, Function.comp_def] using hcs
      refine ⟨0, _, sel_run1 rfl ?_, .run ⟨ha.regs, ha.scratch, ha.ok, ha.addrs⟩ hst hbot⟩
      have hwt : ((selAct ctx X a r).regs t).isWord = true := by
        show (r t).isWord = true; rw [e]; rfl
      simp only [Select.selNode] at hh'
      simp only [Sel.step, hh', hX, hwt, ↓reduceIte]
      show (pure _ : Act Sel.State) _ = _
      rw [show (selAct ctx X a r).regs t = r t from rfl, e, bits_int,
        lookup_sel hc.dm hr hw cases hcs']
      rfl
    · exact (stuck_ok h2).elim
  | enter decls s =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨er, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, sel_run1 rfl ?_, .run ⟨ha.regs, ha.scratch, ha.ok,
      ⟨allocObjects_addrs hb hl ha.addrs.1 h1, ?_⟩⟩ hst hbot⟩
    · simp only [Select.selNode] at hh'
      simp only [Sel.step, hh']
      exact bind_ok_of h1 rfl
    · intro sc hsc
      rcases List.mem_cons.1 hsc with rfl | hsc
      · exact ha.addrs.1
      · exact ha.addrs.2 sc hsc
  | uninit x ty s =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨u, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨0, _, sel_run1 rfl ?_, .run ⟨ha.regs, ha.scratch, ha.ok, ha.addrs⟩ hst hbot⟩
    simp only [Select.selNode] at hh'
    simp only [Sel.step, hh']
    exact bind_ok_of h1 rfl
  | ret t =>
    simp only [Cfg.step, hi] at hs
    obtain ⟨cr, m1, h1, h⟩ := bind_ok hs
    obtain ⟨v, m2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨v', h2', hv⟩ := leaveFun_sel hc.dm (by
      have := ha.ok
      simp only [Select.funOk, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1) ha.regs h2
    refine ⟨0, _, sel_run1 rfl ?_, .ret hv hst (hbot.mono fun e => leaveFun_int e h2)⟩
    simp only [Select.selNode] at hh'
    simp only [Sel.step, hh', hX]
    exact bind_ok_of h1 (bind_ok_of h2' rfl)
  | exit t =>
    simp only [Cfg.step, hi] at hs
    have hv := ha.regs t
    cases hw : a.tmp t with
    | int k x =>
      cases k with
      | int =>
        rw [hw] at hs hv
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        generalize e : r t = w at hv
        cases hv with
        | int hr hwd =>
          refine ⟨0, _, sel_run1 rfl ?_, .ret (.int hr hwd) .nil
            (by unfold Bot; exact .inr ⟨x, rfl⟩)⟩
          simp only [Select.selNode] at hh'
          simp only [Sel.step, hh']
          rw [show (selAct ctx X a r).regs t = r t from rfl, e]
          rfl
      | _ => rw [hw] at hs; exact (stuck_ok hs).elim
    | _ => rw [hw] at hs; exact (stuck_ok hs).elim
  | unreachable =>
    simp only [Cfg.step, hi] at hs
    exact (stuck_ok hs).elim
  | op ins s =>
    have hok : Select.instrOk X ctx.dm ins = true := by
      have := ha.ok
      simp only [Select.funOk, Bool.and_eq_true, Array.all_eq_true] at this
      have hlt := (Array.getElem?_eq_some_iff.1 hi).1
      have := this.2 a.pc hlt
      rw [(Array.getElem?_eq_some_iff.1 hi).2] at this
      exact this
    have hts : ∀ t ∈ Select.instrTemps ins, t < Select.scratch a.fd.body :=
      lt_scratch hi
    by_cases hcall : ∃ d fty f args, ins = .call d fty f args
    · obtain ⟨d, fty, f, args, rfl⟩ := hcall
      simp only [Cfg.step, hi] at hs
      obtain ⟨fv, m1, hf, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      obtain rfl := Flat.Callee.eval_mem hf
      -- the called function's address
      obtain ⟨w, hw, hfw⟩ : ∃ w, VM ctx.dm X fv w ∧
          Sel.callee (sctx ctx X) r f m1 = .ok (w, m1) := by
        cases f with
        | tmp t => cases hf; exact ⟨_, ha.regs t, rfl⟩
        | fn g =>
          have hf : funcVal ctx g m1 = .ok (fv, m1) := hf
          obtain ⟨p, rfl, hp, -⟩ := SelSim.funcVal_addr hc.funPtrs hf
          exact ⟨_, .ptr hp, bind_ok_of (show funcVal (sctx ctx X) g m1 = _ from hf) rfl⟩
      refine ⟨0, _, sel_run1 rfl ?_, .call hw (VMs.map ha.regs args)
        (.cons (f := ⟨d, { a with pc := s }⟩) ⟨ha.regs, ha.scratch, ha.ok, ha.addrs⟩
          (hts d (by simp [Select.instrTemps])) hst) (Bot.push hbot)⟩
      simp only [Select.selNode, Select.selInstr, Select.expand] at hh'
      simp only [Sel.step, hh']
      exact bind_ok_of hfw rfl
    · have hnc : ∀ d fty f args, ins ≠ .call d fty f args :=
        fun d fty f args e => hcall ⟨d, fty, f, args, e⟩
      rw [cfg_step_op hi hnc] at hs
      obtain ⟨v, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      have hsv := ha.scratch _ (Nat.le_refl _)
      obtain ⟨r', hx, hrm, hcs⟩ := sel_instr (g := Select.trBody X ctx.dm ctx.tenv) hc.dm hnc hok
        hts hsv (ha.scratch _ (Nat.le_succ _)) ha.regs hb hl ha.addrs.1 hc.globals hc.funPtrs h1
      obtain ⟨n, hn⟩ := chain (sctx ctx X) _ (selAct ctx X a r) stk' s next r' m m1 hcs rfl hh'
        ht hx
      refine ⟨n, _, hn, .run ⟨hrm, ?_, ha.ok, ha.addrs⟩ hst hbot⟩
      intro t ht'
      have hdl : ins.dest < Select.scratch a.fd.body := hts _ (dest_mem ins)
      have hne : t ≠ ins.dest := fun e => by
        subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hdl ht')
      show (if t = ins.dest then v else a.tmp t) = _
      simp only [hne, ↓reduceIte]
      exact ha.scratch t ht'


theorem bindParams_map {A B : Type} (g : A → B) (ctx : Ctx A) :
    bindParams (mapCtx g ctx) = bindParams ctx := rfl

theorem step_call (hc : CtxOK ctx X) {fty : CType} {fv : Value} {w : Val} {vs : List Value}
    {ws : List Val} {stk : Cfg.Stack} {stk' : Sel.Stack} (hv : VM ctx.dm X fv w)
    (hvs : VMs ctx.dm X vs ws) (hst : RS ctx X stk stk') (hbot : Bot stk (fty = mainType))
    {m m' : Mem} {s' : Cfg.State} (hb : m.Bounded) (hl : m.limit ≤ 2 ^ X)
    (hs : Cfg.step ctx (.call fty fv vs stk) m = .ok (s', m')) :
    ∃ n t', (Sel.lts (sctx ctx X)).run (n + 1) (.call fty w ws stk', m) = .ok (t', m') ∧
      MS ctx X s' t' := by
  simp only [Cfg.step] at hs
  obtain ⟨er, m1, h1, h⟩ := bind_ok hs
  obtain ⟨rfl, rfl⟩ := pure_ok h
  unfold enterFun at h1
  obtain ⟨p, m2, h2, h1⟩ := bind_ok h1
  obtain ⟨fd, m3, h3, h1⟩ := bind_ok h1
  obtain ⟨br, m4, h4, h1⟩ := bind_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h1
  cases hv with
  | int _ _ => exact (stuck_ok h2).elim
  | byte => exact (stuck_ok h2).elim
  | agg => exact (stuck_ok h2).elim
  | void => exact (stuck_ok h2).elim
  | missing => cases h2
  | ptr hp =>
  cases h2
  have hok := hc.funs fd (lookupFun_mem h3)
  have hps : ∀ q ∈ fd.params, Select.fitsTy X ctx.dm q.2 = true := by
    simp only [Select.funOk, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1.2
  have hx3 := (grows_lookupFun (ctx := ctx) _).ext _ _ _ h3
  let a0 : Cfg.Activation :=
    { fd := fd, params := br.2, pc := fd.body.entry, env := br.1, scopes := [], tmp := Temps.init }
  refine ⟨0, _, sel_run1 rfl ?_, .run (a := a0) ⟨RM.init _ _, fun _ _ => rfl, hok,
      ⟨bindParams_addrs (hx3.bounded hb) (by rw [hx3.limit]; exact hl) h4, fun _ h => nomatch h⟩⟩ hst
      (hbot.mono fun e => ?_)⟩
  · simp only [Sel.step]
    refine bind_ok_of rfl (bind_ok_of (Kit.lookupFun_map _ ctx h3) ?_)
    rw [bindParams_map]
    exact bind_ok_of (bindParams_sel hc.dm hvs hps h4) rfl
  · have := bindParams_type h4
    rw [e] at this
    exact callable_int this

theorem step_ret {v : Value} {w : Val} {stk : Cfg.Stack} {stk' : Sel.Stack}
    (hv : VM ctx.dm X v w) (hst : RS ctx X stk stk')
    (hbot : Bot stk (v = .missing ∨ ∃ x, v = .int .int x))
    {m m' : Mem} {s' : Cfg.State} (hs : Cfg.step ctx (.ret v stk) m = .ok (s', m')) :
    ∃ n t', (Sel.lts (sctx ctx X)).run (n + 1) (.ret w stk', m) = .ok (t', m') ∧
      MS ctx X s' t' := by
  cases hst with
  | nil => exact (stuck_ok hs).elim
  | @cons f r stk stk' ha hd hst =>
    simp only [Cfg.step] at hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine ⟨0, _, sel_run1 (by cases w <;> rfl) rfl,
      .run (a := { f.act with tmp := f.act.tmp.set f.d v })
      ⟨ha.regs.set hv, fun t ht => ?_, ha.ok, ha.addrs⟩ hst (Bot.pop hbot)⟩
    have hne : t ≠ f.d := fun e => by
      subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hd ht)
    show (if t = f.d then v else f.act.tmp t) = _
    simp only [hne, ↓reduceIte]
    exact ha.scratch t ht


theorem final_eq (hc : CtxOK ctx X) {s : Cfg.State} {t : Sel.State} (h : MS ctx X s t)
    (m : Mem) : (Sel.lts (sctx ctx X)).final (t, m) = (Cfg.lts ctx).final (s, m) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret v w stk stk' hv hst hbot =>
    cases hst with
    | nil =>
      simp only [Bot, List.getLast?_nil] at hbot
      rcases hbot with rfl | ⟨x, rfl⟩
      · cases hv; rfl
      · cases hv with
        | int hr hw =>
          show some (ctx.dm.convert .int (ofInt X x)) = some x
          rw [convert_ofInt_eq hc.dm hr hw]
    | cons => cases v <;> cases w <;> rfl

/-- The forward simulation of the graph machine by the selection machine. -/
def sim (hc : CtxOK ctx X) : FwdSim (Cfg.lts ctx) (Sel.lts (sctx ctx X)) where
  R := R ctx X
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨hm, he, -, -⟩ := h
    dsimp only at he
    subst m'
    exact final_eq hc hm m
  events := fun {a b} h => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨-, he, -, -⟩ := h
    dsimp only at he
    subst he
    rfl
  step := fun {a b a'} h _ hs => .inl (by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m0⟩ := b
    obtain ⟨s', m'⟩ := a'
    obtain ⟨hm, he, hb, hl⟩ := h
    dsimp only at he hb hl
    subst m0
    have hs' : Cfg.step ctx s m = .ok (s', m') := hs
    have hx := (Cfg.grows_step ctx s).ext m _ m' hs'
    have hinv : m'.Bounded ∧ m'.limit ≤ 2 ^ X := ⟨hx.bounded hb, by rw [hx.limit]; exact hl⟩
    cases hm with
    | run ha hst hbot =>
      obtain ⟨n, t', hn, hm'⟩ := step_run hc ha hst hbot hb hl hs'
      exact ⟨n, (t', m'), hn, hm', rfl, hinv⟩
    | call hv hvs hst hbot =>
      obtain ⟨n, t', hn, hm'⟩ := step_call hc hv hvs hst hbot hb hl hs'
      exact ⟨n, (t', m'), hn, hm', rfl, hinv⟩
    | ret hv hst hbot =>
      obtain ⟨n, t', hn, hm'⟩ := step_ret hv hst hbot hs'
      exact ⟨n, (t', m'), hn, hm', rfl, hinv⟩)

/-- Instruction selection preserves the behaviour of a program from the
call of `main`, given a context and memory that start-up establishes. -/
theorem sel_sim_correct (hc : CtxOK ctx X) {m : Mem} {p : Pointer} (hb : m.Bounded)
    (hl : m.limit ≤ 2 ^ X) (hp : p.addr < 2 ^ X)
    (hsafe : (Cfg.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    (Sel.lts (sctx ctx X)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Cfg.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Sel.lts (sctx ctx X)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Cfg.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Sel.lts (sctx ctx X)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Cfg.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Sel.lts (sctx ctx X)).Observes (.call mainType (.ptr p) [] [], m) tr) :=
  (sim hc).preserves (Sel.lts_eventsGrow _) ⟨.call (.ptr hp) .nil .nil rfl, rfl, hb, hl⟩ hsafe

end Steps

end safecc.Compiler.SelCorrect
