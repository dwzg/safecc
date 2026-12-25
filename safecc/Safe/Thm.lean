-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Sound
import safecc.Safe.Trap
import safecc.Safe.Room
import safecc.Compiler.Compile

/-!
# The safe profile: the theorem

A program the check accepts (`safecc.Safe.check`) for accesses to device
registers that the platform has (`dev`, with every access it allows one
`inDevice` allows) fails in the checked semantics of C
(`safecc.Compiler.cChecked`) only by running out of memory (§5.2.4.1):
`checked_fault`. Every other undefined behaviour is excluded
by the check, and the arithmetic operators applied where they are
undefined end the program with the status `trapStatus`.

So the theorem of the checked compiler (`compileChecked_correct`) holds
for such a program under one assumption on its execution, that it does not
run out of memory: `compileSafe_correct`.

A program whose functions do not call each other in a cycle has a bound
on the memory it takes (`memBound`, from `safecc.Safe.Room`). If the
layout has room for it (`bounded`), the program does not run out of
memory (`checked_room`), and no assumption on its execution is left:
`compileBounded_correct`.

Start-up (§5.1.2) gives the invariant of the proof for the call of `main`
(`startup_good`): the objects of static storage duration are objects of
their types, zero (§6.7.9p10) or with their initialisers stored, the
functions are allocated, and no allocation is exposed (`Hid`), so that a
pointer the program makes from an integer reaches a device and no object
(§6.3.2.3p5).

The proof joins three results. The interpreter stops a checked program
only for a permitted reason (`soundAll`). The interpreter and the C machine
agree (`safecc.C.Machine.simAll`). And the machine applies an arithmetic
operator where it is undefined only where the checked semantics ends the
program (`step_traps`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (State)
open safecc.Compiler (LTS cLTS cChecked cTrap frameTraps)

/-! ## Program start-up -/

/-- A loop over a list keeps a relation between the elements seen, last
first, and the state. -/
theorem forIn_rel {α σ ε : Type} {f : α → σ → Except ε (ForInStep σ)} (P : List α → σ → Prop)
    (Q : α → Prop)
    (hf : ∀ done a s r, Q a → P done s → f a s = .ok r → ∃ s', r = .yield s' ∧ P (a :: done) s') :
    ∀ (l : List α), (∀ a ∈ l, Q a) → ∀ done s0 s, P done s0 → forIn l s0 f = .ok s →
      P (l.reverse ++ done) s := by
  intro l
  induction l with
  | nil => intro _ done s0 s h e; cases e; exact h
  | cons a l ih =>
    intro hq done s0 s h e
    rw [List.forIn_cons] at e
    cases hfa : f a s0 with
    | error err => rw [hfa] at e; cases e
    | ok r =>
      rw [hfa] at e
      obtain ⟨s', rfl, hp⟩ := hf done a s0 r (hq a List.mem_cons_self) h hfa
      have := ih (fun b hb => hq b (List.mem_cons_of_mem _ hb)) (a :: done) s' s hp e
      rwa [List.reverse_cons, List.append_assoc]

/-- A new allocation is the last one, of the kind asked for (§6.2.4). -/
theorem alloc_last {m m' : Mem} {kind : AllocKind} {s al : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : m.alloc kind s al ro init = some (m', id)) :
    id = m.allocs.length ∧ ∃ a, m'.allocs = m.allocs ++ [a] ∧ a.kind = kind := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, _, rfl, rfl⟩
  · cases h

/-- The functions start-up has allocated (§6.3.2.1p4): their names, last
first, with the pointer and the allocation of each. -/
inductive FunsAt (m : Mem) : List Ident → List (Ident × Pointer) → List AllocId → Prop
  | nil : FunsAt m [] [] []
  | cons {f : Ident} {ns : List Ident} {ptrs : List (Ident × Pointer)} {ids : List AllocId}
      {id : AllocId} {a : Allocation} : FunsAt m ns ptrs ids → m.allocs[id]? = some a →
      a.kind = .function f → id ∉ ids → a.base < m.limit →
      FunsAt m (f :: ns) ((f, ⟨.alloc id, a.base⟩) :: ptrs) (id :: ids)

theorem FunsAt.mono {m m' : Mem} {ns : List Ident} {ptrs : List (Ident × Pointer)}
    {ids : List AllocId} (h : FunsAt m ns ptrs ids) (hl : m'.limit = m.limit)
    (hm : ∀ (id : Nat) a, m.allocs[id]? = some a → a.kind ≠ .object → m'.allocs[id]? = some a) :
    FunsAt m' ns ptrs ids := by
  induction h with
  | nil => exact .nil
  | cons _ ha hk hn hb ih => exact .cons ih (hm _ _ ha (by rw [hk]; nofun)) hk hn (hl ▸ hb)

theorem FunsAt.lt {m : Mem} {ns : List Ident} {ptrs : List (Ident × Pointer)}
    {ids : List AllocId} (h : FunsAt m ns ptrs ids) : ∀ id ∈ ids, id < m.allocs.length := by
  induction h with
  | nil => intro id hid; cases hid
  | cons _ ha _ _ _ ih =>
    intro id hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact (List.getElem?_eq_some_iff.1 ha).1
    · exact ih id hid

/-- Each function of a list with the names start-up has seen is where the
context says. -/
theorem FunsAt.find {m : Mem} {ns : List Ident} {ptrs : List (Ident × Pointer)}
    {ids : List AllocId} (h : FunsAt m ns ptrs ids) :
    ∀ fl : List FunDef, fl.map (·.name) = ns → ns.Nodup → ∀ fd ∈ fl,
      ∃ p id a, ptrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
        (ids.zip fl).lookup id = some fd ∧ id ∈ ids ∧ m.allocs[id]? = some a ∧
        a.base = p.addr ∧ a.kind ≠ .object ∧ a.base < m.limit := by
  induction h with
  | nil => intro fl hfl _ fd hfd; cases fl <;> simp_all
  | @cons f ns ptrs ids id a _ ha hk hn hb ih =>
    intro fl hfl hnd fd hfd
    cases fl with
    | nil => cases hfd
    | cons fd0 fl =>
      simp only [List.map_cons, List.cons.injEq] at hfl
      obtain ⟨hname, hrest⟩ := hfl
      obtain ⟨hfn, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hfd with rfl | hfd
      · refine ⟨⟨.alloc id, a.base⟩, id, a, ?_, rfl, ?_, List.mem_cons_self, ha, rfl,
          by rw [hk]; nofun, hb⟩
        · simp [List.lookup, hname]
        · simp
      · obtain ⟨p, id', a', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih fl hrest hnd' fd hfd
        have hne : (fd.name == f) = false := by
          apply beq_false_of_ne
          intro e
          exact hfn (by rw [← e, ← hrest]; exact List.mem_map_of_mem hfd)
        have hid : (id' == id) = false := by
          apply beq_false_of_ne
          intro e
          exact hn (e ▸ h4)
        refine ⟨p, id', a', ?_, h2, ?_, List.mem_cons_of_mem _ h4, h5, h6, h7, h8⟩
        · simp only [List.lookup, hne]; exact h1
        · simp only [List.zip_cons_cons, List.lookup, hid]; exact h3

theorem ptrInit_cases {dm : DataModel} {l : List InitItem} (h : ptrInit dm l = true) :
    l = [] ∨ (∃ x d, l = [.addr 0 x d]) ∨
      ∃ k, l = [.int 0 k 0] ∧ dm.sizeOf k = dm.sizeofPointer := by
  unfold ptrInit at h
  split at h
  · exact .inl rfl
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨_, rfl, beq_iff_eq.1 h⟩)
  · cases h

/-- An object of static storage duration the check accepts is the
elaborator's object for an address (`Var.adr`), of type `void *` and
without an initialiser, or it is an object of the program. -/
theorem globVar_split {dm : DataModel} {tenv : TypeEnv} {g : GlobalVar} {v : Var}
    (h : globVar dm tenv g = .ok v) :
    (v.adr = some .free ∧ v.agg = none ∧ g.ty = .pointer {} .void ∧ g.readOnly = false ∧
      g.init = []) ∨ v.adr = none := by
  unfold globVar at h
  split at h
  · split at h
    · cases h; exact .inr rfl
    · cases h
  · rename_i q U hty
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      cases h
      exact .inl ⟨rfl, rfl, hty, h1, h2⟩
    · split at h
      · split at h
        · cases h; exact .inr rfl
        · cases h
      · cases h
  · split at h
    · split at h
      · cases h; exact .inr rfl
      · cases h
    · cases h

/-- What the check of an object of static storage duration of the program
establishes (§6.2.4p3, §6.7.9): it is an integer with initialisers for all of it, an
aggregate of the profile with initialisers for integer objects of it, or
a pointer to an object of the profile that is not `const` itself, with no
initialiser or an address; and its entry says whether it is `const`. -/
theorem globVar_ok {dm : DataModel} {tenv : TypeEnv} {g : GlobalVar} {v : Var}
    (h : globVar dm tenv g = .ok v) (ha : v.adr = none) :
    (g.readOnly = true → v.ro = true) ∧ v.name = g.name ∧ v.init = true ∧
      ((v.agg = none ∧ g.ty = .int v.kind ∧ ∀ i ∈ g.init, ∃ x, i = InitItem.int 0 v.kind x) ∨
       (v.agg = some g.ty ∧ (okType dm tenv depth g.ty = true ∧ smallTy dm tenv g.ty = true) ∧
          ∀ i ∈ g.init, ∃ off k x, i = InitItem.int off k x ∧ Leaf dm tenv g.ty off k) ∨
       (∃ q U, g.ty = .pointer q U ∧ v.agg = some g.ty ∧ v.ro = q.const ∧ g.readOnly = false ∧
          okType dm tenv depth U = true ∧
          (g.init = [] ∨ (∃ x d, g.init = [.addr 0 x d]) ∨
            ∃ k, g.init = [.int 0 k 0] ∧ dm.sizeOf k = dm.sizeofPointer))) := by
  unfold globVar at h
  split at h
  · rename_i k hty
    split at h
    · rename_i hall
      cases h
      refine ⟨id, rfl, rfl, .inl ⟨rfl, hty, fun i hi => ?_⟩⟩
      have := List.all_eq_true.1 hall i hi
      cases i with
      | int off k' x =>
        simp only [decide_eq_true_eq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨x, rfl⟩
      | addr off y d => cases this
    · cases h
  · rename_i q U hty
    split at h
    · cases h; cases ha
    split at h
    · rename_i hok
      split at h
      · rename_i hi
        cases h
        refine ⟨fun e => absurd (hok.2 ▸ e) Bool.false_ne_true, rfl, rfl,
          .inr (.inr ⟨q, U, hty, by rw [hty], rfl, hok.2, hok.1, ?_⟩)⟩
        exact ptrInit_cases hi
      · cases h
    · cases h
  · split at h
    · rename_i hok
      split at h
      · rename_i hall
        cases h
        refine ⟨id, rfl, rfl, .inr (.inl ⟨rfl, hok, fun i hi => ?_⟩)⟩
        have := List.all_eq_true.1 hall i hi
        cases i with
        | int off k' x =>
          simp only [beq_iff_eq] at this
          exact ⟨off, k', x, rfl, leafKind_leaf _ _ _ _ this⟩
        | addr off y d => cases this
      · cases h
    · cases h

/-- `__counted_by` says nothing of an object of static storage duration. -/
theorem globVar_plain {dm : DataModel} {tenv : TypeEnv} {g : GlobalVar} {v : Var}
    (h : globVar dm tenv g = .ok v) :
    v.fix = false ∧ v.cnt = none ∧ v.out = false ∧ v.fn = false ∧ v.tgt = none ∧ v.name = g.name := by
  unfold globVar at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases h

/-- No pointer of static storage duration moves. -/
theorem globVar_mv {dm : DataModel} {tenv : TypeEnv} {g : GlobalVar} {v : Var} (h : globVar dm tenv g = .ok v) :
    v.mv = none := by
  unfold globVar at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem globVar_name {dm : DataModel} {tenv : TypeEnv} {g : GlobalVar} {v : Var}
    (h : globVar dm tenv g = .ok v) : v.name = g.name := (globVar_plain h).2.2.2.2.2

theorem globVars_noCounts {dm : DataModel} {tenv : TypeEnv} : ∀ {l : List GlobalVar} {Γ : Scope},
    globVars dm tenv l = .ok Γ → NoCounts Γ
  | [], _, h => by
    simp only [globVars, Except.ok.injEq] at h
    subst h
    exact fun _ hw => absurd hw List.not_mem_nil
  | g :: l, Γ, h => by
    simp only [globVars, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      split at h
      · cases h
      · rename_i Γ' hΓ'
        cases h
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · obtain ⟨h1, h2, h3, h4, -⟩ := globVar_plain hv
          refine ⟨h1, h2, h3, h4, fun r e => ?_, globVar_mv hv⟩
          rcases globVar_split hv with ⟨h, -⟩ | h <;> rw [h] at e <;> cases e
        · exact globVars_noCounts hΓ' w hw

/-- Each object of a checked list with distinct names (§6.9p5) that is one
of the program is found in the list's scope by its name. -/
theorem globVars_spec {dm : DataModel} {tenv : TypeEnv} : ∀ {l : List GlobalVar} {Γ : Scope},
    globVars dm tenv l = .ok Γ → (l.map (·.name)).Nodup →
    ∀ g ∈ l, ∃ v, globVar dm tenv g = .ok v ∧ (v.adr = none → Scope.find Γ g.name = some v)
  | [], _, _, _, g, hg => by cases hg
  | g0 :: l, Γ, h, hnd, g, hg => by
    simp only [globVars, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v0 hv0
    split at h
    · cases h
    rename_i Γ' hΓ'
    cases h
    have hname0 := globVar_name hv0
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨v0, hv0, fun ha => by simp [Scope.find, hname0, ha]⟩
    · obtain ⟨v, h1, h2⟩ := globVars_spec hΓ' hnd.2 g hg
      refine ⟨v, h1, ?_⟩
      have hne : (v0.name == g.name) = false := by
        rw [hname0]
        exact beq_false_of_ne fun e => hnd.1 (by rw [e]; exact List.mem_map_of_mem hg)
      rw [Scope.find_cons_ne hne]
      exact h2

/-! ## Objects of static storage duration of pointer type

Start-up stores the address an object of pointer type is initialised
with (§6.7.9p11) before it has stored the integers of the objects it may
point to, and before it makes the `const` ones read-only. So while it
runs the initialisers, the scope has the object as unassigned
(`Var.unptr`), and what the object holds is kept apart (`PtrsAt`): a null
pointer (§6.7.9p10) or its initialiser. -/

/-- An entry of the scope of the objects of static storage duration as
start-up has it while it runs the initialisers: an object of pointer
type counts as unassigned. -/
def Var.unptr (v : Var) : Var :=
  match v.agg with
  | some (.pointer _ _) => { v with init := false }
  | _ => v

theorem Var.unptr_name (v : Var) : v.unptr.name = v.name := by
  unfold Var.unptr; split <;> rfl

theorem Var.unptr_np {v : Var} (h : ∀ q U, v.agg ≠ some (.pointer q U)) : v.unptr = v := by
  unfold Var.unptr
  split
  · rename_i q U e; exact absurd e (h q U)
  · rfl

theorem Var.unptr_ptr {v : Var} {q : Quals} {U : CType} (h : v.agg = some (.pointer q U)) :
    v.unptr = { v with init := false } := by
  unfold Var.unptr; rw [h]

theorem Var.unptr_adr (v : Var) : v.unptr.adr = v.adr := by
  unfold Var.unptr; split <;> rfl

theorem Scope.find_unptr : ∀ (Γ : Scope) (x : Ident),
    Scope.find (Γ.map Var.unptr) x = (Scope.find Γ x).map Var.unptr
  | [], _ => rfl
  | v :: Γ, x => by
    simp only [Scope.find, List.map_cons, Var.unptr_name, Var.unptr_adr]
    split
    · split <;> rfl
    · exact Scope.find_unptr Γ x

theorem Le.unptr : ∀ {Γ : Scope}, (∀ v ∈ Γ, v.tgt = none) → Le (Γ.map Var.unptr) Γ
  | [], _ => trivial
  | v :: Γ, h => by
    have ht := Le.unptr (Γ := Γ) fun w hw => h w (List.mem_cons_of_mem _ hw)
    rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
    · rw [List.map_cons, Var.unptr_ptr hl]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun e => (by cases e), ht⟩
      · intro e; cases e
      · intro i hi
        simp only [Var.has, Bool.false_or] at hi
        simp only [Var.has, hi, Bool.or_true]
      · intro _ a ha
        have := h v List.mem_cons_self
        simp only at ha
        rw [this] at ha
        cases ha
    · rw [List.map_cons, Var.unptr_np hnp]
      exact ⟨rfl, rfl, rfl, rfl, id, fun _ => id, fun hi a ha => ⟨ha, hi⟩, fun _ => Fact.leAll_refl _, ht⟩

/-- A store of the bytes of a pointer into the object of an entry of
pointer type leaves it the room for a pointer, holding those bytes, and
changes no other allocation. -/
theorem cellP_store {dm : DataModel} {m m' : Mem} {id : AllocId} {p : Pointer}
    {bs : List MemByte} {al : Nat} (hc : CellP dm m id p)
    (hst : m.storeBytes ⟨p.prov, p.addr + 0⟩ bs al = .ok m')
    (hbs : bs.length = dm.sizeofPointer) :
    CellP dm m' id p ∧ (∃ a, m'.allocs[id]? = some a ∧ a.bytes = bs) ∧ Upd id m m' := by
  obtain ⟨id', off, a, hck, ha, rfl⟩ := storeBytes_inv hst
  obtain ⟨a', ha', hp, -, -, -, -, -, hoff⟩ := Mem.check_some hck
  obtain ⟨a0, ha0, rfl, hl, hk, hro, hs, hbl, hal⟩ := hc
  cases hp
  rw [ha0] at ha ha'
  cases ha
  cases ha'
  have hoff' : off = 0 := by rw [hoff]; simp
  subst hoff'
  have hw : Mem.writeAt a.bytes 0 bs = bs := by simp [Mem.writeAt, hbs, hbl]
  rw [hw]
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha0).1
  exact ⟨⟨{ a with bytes := bs }, by simp [hid], rfl, hl, hk, hro, hs, hbs, hal⟩,
    ⟨{ a with bytes := bs }, by simp [hid], rfl⟩, Upd.set ha0 bs (hbs.trans hbl.symm)⟩

/-- Distinct names of an environment of entries are distinct objects. -/
theorem Vars.lookup_ids {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem} :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → ∀ {x : Ident} {p : Pointer},
      env.lookup x = some p → ∃ id, p.prov = .alloc id ∧ id ∈ ids env
  | [], [], _, _, _, h => by cases h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (y, r) :: env, h, x, p, hl => by
    obtain ⟨-, ⟨id, hs, -⟩, ht⟩ := h
    simp only [List.lookup] at hl
    split at hl
    · cases hl
      exact ⟨id, hs.prov, by simp only [ids, hs.prov]; exact List.mem_cons_self⟩
    · obtain ⟨i, h1, h2⟩ := Vars.lookup_ids ht hl
      exact ⟨i, h1, by simp only [ids, hs.prov]; exact List.mem_cons_of_mem _ h2⟩

theorem Vars.lookup_inj {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem} :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → ∀ {x y : Ident} {p q : Pointer},
      env.lookup x = some p → env.lookup y = some q → p.prov = q.prov → x = y
  | [], [], _, _, _, _, _, h, _, _ => by cases h
  | [], _ :: _, h, _, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _, _ => h.elim
  | v :: Γ, (z, r) :: env, h, x, y, p, q, hx, hy, hpq => by
    obtain ⟨-, ⟨id, hs, hid, -⟩, ht⟩ := h
    simp only [List.lookup] at hx hy
    cases hxz : (x == z) <;> cases hyz : (y == z) <;> simp only [hxz, hyz] at hx hy
    · exact Vars.lookup_inj ht hx hy hpq
    · cases hy
      obtain ⟨i, h1, h2⟩ := Vars.lookup_ids ht hx
      rw [hs.prov, h1] at hpq
      cases hpq
      exact absurd h2 hid
    · cases hx
      obtain ⟨i, h1, h2⟩ := Vars.lookup_ids ht hy
      rw [hs.prov, h1] at hpq
      cases hpq
      exact absurd h2 hid
    · exact (beq_iff_eq.1 hxz).trans (beq_iff_eq.1 hyz).symm

/-- What the objects of static storage duration of pointer type hold
while start-up runs the initialisers: a null pointer (§6.7.9p10), or the
address the object is initialised with (§6.7.9p11). Of the elaborator's
object for an address, a `void *`, it says nothing. -/
def PtrsAt (dm : DataModel) (gs : List GlobalVar) (env : Env) (m : Mem) : Prop :=
  ∀ g ∈ gs, ∀ q U, g.ty = .pointer q U → U ≠ .void → ∀ id base,
    env.lookup g.name = some ⟨.alloc id, base⟩ →
    ∃ a qv, m.allocs[id]? = some a ∧ a.bytes = Mem.encodePtr dm.sizeofPointer qv ∧
      (qv = Pointer.null ∨ ∃ x d px, g.init = [.addr 0 x d] ∧ env.lookup x = some px ∧
        qv = { px with addr := px.addr + d })

theorem PtrsAt.mono {dm : DataModel} {gs : List GlobalVar} {env : Env} {m m' : Mem}
    (h : PtrsAt dm gs env m)
    (hb : ∀ g ∈ gs, ∀ q U, g.ty = .pointer q U → U ≠ .void → ∀ id base,
      env.lookup g.name = some ⟨.alloc id, base⟩ → ∀ a, m.allocs[id]? = some a →
        ∃ a', m'.allocs[id]? = some a' ∧ a'.bytes = a.bytes) :
    PtrsAt dm gs env m' := by
  intro g hg q U hty hU id base hl
  obtain ⟨a, qv, ha, hby, hq⟩ := h g hg q U hty hU id base hl
  obtain ⟨a', ha', hb'⟩ := hb g hg q U hty hU id base hl a ha
  exact ⟨a', qv, ha', hb'.trans hby, hq⟩

/-- The scope of a checked list has an entry for each object of the
list. -/
theorem globVars_mem {dm : DataModel} {tenv : TypeEnv} : ∀ {l : List GlobalVar} {Γ : Scope},
    globVars dm tenv l = .ok Γ → ∀ v ∈ Γ, ∃ g ∈ l, globVar dm tenv g = .ok v
  | [], Γ, h, v, hv => by
    simp only [globVars, Except.ok.injEq] at h
    subst h
    cases hv
  | g :: l, Γ, h, v, hv => by
    simp only [globVars, bind, Except.bind] at h
    split at h
    · cases h
    rename_i w hw
    split at h
    · cases h
    rename_i Γ' hΓ'
    cases h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨g, List.mem_cons_self, hw⟩
    · obtain ⟨g', h1, h2⟩ := globVars_mem hΓ' v hv
      exact ⟨g', List.mem_cons_of_mem _ h1, h2⟩

/-- What `globScope` establishes: the scope, and the address each object
of pointer type is initialised with checked (`globPtrOk`). -/
theorem globScope_ok {dm : DataModel} {tenv : TypeEnv} {gs : List GlobalVar} {G : Scope}
    (h : globScope dm tenv gs = .ok G) :
    globVars dm tenv gs.reverse = .ok G ∧ ∀ g ∈ gs, globPtrOk dm tenv G g = true := by
  unfold globScope at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i G' hG'
  split at h
  · cases h
  · rename_i hn
    cases h
    refine ⟨hG', fun g hg => ?_⟩
    have := List.find?_eq_none.1 hn g hg
    simpa using this

/-- The bytes of a null pointer (§6.7.9p10). -/
theorem encodePtr_null (s : Nat) :
    Mem.encodePtr s Pointer.null = List.replicate s (.byte 0 .empty) := by
  unfold Mem.encodePtr
  have : ∀ s, Mem.leBytes s 0 = List.replicate s 0 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => simp [Mem.leBytes, ih, List.replicate_succ]
  simp [this, Pointer.null, List.map_replicate]

/-- The bytes of the integer zero (§6.2.6.2), which are those of a null
pointer (§6.7.9p10). -/
theorem encodeInt_zero {dm : DataModel} (k : IntKind) :
    Mem.encodeInt (dm.sizeOf k) (dm.convert k 0) = List.replicate (dm.sizeOf k) (.byte 0 .empty) := by
  have hc : dm.convert k 0 = 0 := by
    unfold DataModel.convert
    split
    · simp
    · split <;> simp
  rw [hc, ← encodePtr_null]
  simp [Mem.encodeInt, Mem.encodePtr, Pointer.null]

theorem globVars_names {dm : DataModel} {tenv : TypeEnv} : ∀ {l : List GlobalVar} {Γ : Scope},
    globVars dm tenv l = .ok Γ → Γ.map (·.name) = l.map (·.name)
  | [], Γ, h => by
    simp only [globVars, Except.ok.injEq] at h
    subst h
    rfl
  | g :: l, Γ, h => by
    simp only [globVars, bind, Except.bind] at h
    split at h
    · cases h
    rename_i w hw
    split at h
    · cases h
    rename_i Γ' hΓ'
    cases h
    simp only [List.map_cons, globVar_name hw, globVars_names hΓ']

/-- Once start-up has run the initialisers: the scope of the objects of
static storage duration with its objects of pointer type assigned, from
what they hold, as of any allocation on. -/
theorem Vars.unptr_up {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {m : Mem} {N : Nat} :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ 0 m (Γ.map Var.unptr) env →
      (Γ.map (·.name)).Nodup →
      (∀ v ∈ Γ, (v.adr = none → v.init = true) ∧ v.cnt = none ∧ v.out = false ∧ v.fn = false ∧
        v.tgt = none ∧ v.mv = none) →
      (∀ v ∈ Γ, ∀ q U, v.agg = some (.pointer q U) → ∀ p, env.lookup v.name = some p →
        ∀ id, p.prov = .alloc id → ∃ qv, HoldsP dm m id qv ∧ PointeeN dm tenv Θ N m U v.ro qv) →
      Vars dm tenv Θ N m Γ env
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, hnd, hf, hp => by
    obtain ⟨hx, ⟨id, hs, hid, -⟩, ht⟩ := h
    rw [Var.unptr_name] at hx
    subst hx
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hi, hc, ho, hfn, htg, hmv⟩ := hf v List.mem_cons_self
    refine ⟨rfl, ⟨id, ?_, hid, AtOK.none (.inr htg)⟩,
      Vars.unptr_up ht ?_ (fun w hw => hf w (List.mem_cons_of_mem _ hw)) fun w hw q U hl r hr =>
        hp w (List.mem_cons_of_mem _ hw) q U hl r ?_⟩
    · rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
      · cases hadr : v.adr with
        | some r =>
          have := hs.adr_agg ((Var.unptr_adr v).trans hadr)
          rw [Var.unptr_ptr hl] at this
          cases hl.symm.trans this
        | none =>
        have hs := hs.slot ((Var.unptr_adr v).trans hadr)
        have hprov := hs.prov
        rw [Var.unptr_ptr hl] at hs
        have hro : v.ro = q.const := ((Slot.ptr_iffx (v := { v with init := false }) hl hmv).1 hs).2.2.2.2.1 q U hl
        obtain ⟨hty, hcell, -⟩ := (Slot.ptr_iff (v := { v with init := false }) hl hc ho hro hfn hmv).1 hs
        obtain ⟨qv, h1, h2⟩ := hp v List.mem_cons_self q U hl p
          (by simp [List.lookup]) id hprov
        exact .of_slot ((Slot.ptr_iff hl hc ho hro hfn hmv).2 ⟨hty, hcell, fun _ => ⟨qv, h1, h2⟩⟩) hadr
      · rw [Var.unptr_np hnp] at hs
        exact hs.mono_n (Nat.zero_le _)
    · exact hnd.2
    · have hne : (w.name == v.name) = false :=
        beq_false_of_ne fun e => hnd.1 ⟨w, hw, e⟩
      simpa [List.lookup, hne] using hr

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, h, a, b, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.1 ha with ha1 | ha1 <;> rcases List.mem_cons.1 hb with hb1 | hb1
    · rw [ha1, hb1]
    · subst ha1; exact absurd ⟨b, hb1, e.symm⟩ h.1
    · subst hb1; exact absurd ⟨a, ha1, e⟩ h.1
    · exact nodup_map_inj h.2 ha1 hb1 e

/-- What `globPtrOk` says of the address an object of pointer type is
initialised with: that of an object of static storage duration of the
scope that is not a pointer, with a subobject of the type the pointer
points to there (`subAt_sub`), and writable unless that type is
`const`. -/
theorem globPtrOk_spec {dm : DataModel} {tenv : TypeEnv} {G : Scope} {g : GlobalVar} {q : Quals}
    {U : CType} {x : Ident} {d : Nat} (h : globPtrOk dm tenv G g = true)
    (hty : g.ty = .pointer q U) (hi : g.init = [.addr 0 x d]) :
    ∃ w, Scope.find G x = some w ∧ isPtr w.ty = false ∧ w.hidden = false ∧
      Sub dm tenv w.ty d U ∧ (q.const = false → w.ro = false) := by
  unfold globPtrOk at h
  simp only [hty, hi] at h
  split at h
  · rename_i w hw
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨w, hw, h1, h2, subAt_sub _ _ _ _ h3, fun e => ?_⟩
    rw [e] at h4
    simpa using h4
  · cases h

/-- The structure and union types the check lays out are those of
start-up (`startup`, §6.7.2.1). -/
theorem typeEnv_go {dm : DataModel} : ∀ (cs : List CompositeDef) (e0 T r : TypeEnv),
    (cs.foldlM (init := e0) fun env d =>
      match TypeEnv.define dm env d with
      | some env' => (.ok env' : Except String TypeEnv)
      | none => .error s!"invalid composite definition {d.tag}") = .ok T →
    (cs.foldlM (init := e0) fun env d =>
      match TypeEnv.define dm env d with
      | some env' => (.ok env' : Except Stop TypeEnv)
      | none => .error (.stuck s!"invalid composite definition {d.tag}")) = .ok r → r = T
  | [], e0, T, r, h1, h2 => by cases h1; cases h2; rfl
  | d :: cs, e0, T, r, h1, h2 => by
    rw [List.foldlM_cons] at h1 h2
    cases hd : TypeEnv.define dm e0 d with
    | none => simp [hd, bind, Except.bind] at h1
    | some e1 =>
      simp only [hd, bind, Except.bind] at h1 h2
      exact typeEnv_go cs e1 T r h1 h2

/-- The end of the address range available to allocations is at most the
end of the address space. -/
theorem Platform.limit_le (pf : Platform) (top : Nat) : pf.limit top ≤ top := by
  unfold Platform.limit
  have : ∀ (ds : List (Nat × Nat)) (l : Nat),
      ds.foldl (fun l d => if pf.floor ≤ d.1 then min l d.1 else l) l ≤ l := by
    intro ds
    induction ds with
    | nil => intro l; exact Nat.le_refl _
    | cons d ds ih =>
      intro l
      rw [List.foldl_cons]
      refine Nat.le_trans (ih _) ?_
      split
      · exact Nat.min_le_left _ _
      · exact Nat.le_refl _
  exact this _ _

/-- Start-up (§5.1.2) of a program whose objects of static storage
duration the check accepts: they are objects of their types, assigned
(§6.7.9p10), the functions are allocated, and the allocations end below
the end of the address space. -/
theorem startup_good {dm : DataModel} {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar}
    {fs : List Ident} {pf : Platform} {r : Startup} {tenv : TypeEnv} {G : Scope}
    (hpos : ∀ k, 0 < dm.sizeOf k) (hptr : 0 < dm.sizeofPointer) (hx : xlen = 8 * dm.sizeofPointer)
    (hT : typeEnv dm cs = .ok tenv) (hG : globScope dm tenv gs = .ok G)
    (hgn : (gs.map (·.name)).Nodup) (h : startup dm xlen cs gs fs pf = .ok r) :
    r.tenv = tenv ∧ FunsAt r.mem fs.reverse r.funPtrs r.funIds ∧
      (∃ Θ : Typing, Vars dm tenv Θ r.mem.allocs.length r.mem G r.globals) ∧
      r.mem.limit ≤ 2 ^ (8 * dm.sizeofPointer) := by
  unfold startup at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i tenv' htenv
  have e := typeEnv_go cs [] tenv tenv' hT htenv
  subst e
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  split at h
  · cases h
  rename_i v2 hv2
  split at h
  · cases h
  rename_i v3 hv3
  split at h
  · cases h
  rename_i v4 hv4
  cases h
  obtain ⟨hG', hpok⟩ := globScope_ok hG
  have hgn' : (gs.reverse.map (·.name)).Nodup := by
    rw [List.map_reverse]
    exact List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hgn)
  have hspec : ∀ g ∈ gs, ∃ v, globVar dm tenv' g = .ok v ∧
      (v.adr = none → Scope.find G g.name = some v) :=
    fun g hg => globVars_spec hG' hgn' g (List.mem_reverse.2 hg)
  have hent : ∀ v ∈ G, ∃ g ∈ gs, globVar dm tenv' g = .ok v := fun v hv =>
    (globVars_mem hG' v hv).elim fun g ⟨hg, h⟩ => ⟨g, List.mem_reverse.1 hg, h⟩
  have htgt : ∀ v ∈ G, v.tgt = none := fun v hv =>
    (hent v hv).elim fun _ ⟨_, h⟩ => (globVar_plain h).2.2.2.2.1
  have hlim0 : pf.limit (2 ^ xlen) ≤ 2 ^ (8 * dm.sizeofPointer) := by
    rw [← hx]; exact Platform.limit_le pf _
  -- the objects (§6.2.4p3): zero, which for a pointer is a null pointer
  -- (§6.7.9p10)
  have h1 : ∃ (Γ : Scope) (Θ : Typing), globVars dm tenv' (gs.reverse ++ []) = .ok Γ ∧
      Vars dm tenv' Θ 0 v1.1 Γ v1.2.1 ∧
      (∀ x id, v1.2.2.lookup x = some id → ∃ p, v1.2.1.lookup x = some p ∧ p.prov = .alloc id) ∧
      v1.1.limit ≤ 2 ^ (8 * dm.sizeofPointer) := by
    refine forIn_rel (P := fun done s => ∃ (Γ : Scope) (Θ : Typing),
        globVars dm tenv' done = .ok Γ ∧ Vars dm tenv' Θ 0 s.1 Γ s.2.1 ∧
        (∀ x id, s.2.2.lookup x = some id → ∃ p, s.2.1.lookup x = some p ∧ p.prov = .alloc id) ∧
        s.1.limit ≤ 2 ^ (8 * dm.sizeofPointer))
      (Q := fun g => ∃ v, globVar dm tenv' g = .ok v) ?_ gs
      (fun g hg => (hspec g hg).elim fun v hv => ⟨v, hv.1⟩) [] _ _
      (by exact ⟨[], ⟨fun _ => .void, fun _ => 0, fun _ => Pointer.null, fun _ => none, none⟩, rfl, trivial, (fun x id h => by cases h), hlim0⟩) hv1
    rintro done g s r ⟨v, hv⟩ ⟨Γ, Θ, hΓ, hvars, hids, hlim⟩ hf
    obtain ⟨hfix, hcnt, hout, hfn, htg, hname⟩ := globVar_plain hv
    -- the names of the objects, with their pointers and with their allocations
    have hids' : ∀ (id : AllocId) (b : Nat) (x : Ident) (id' : AllocId),
        ((g.name, id) :: s.2.2).lookup x = some id' →
        ∃ p, ((g.name, (⟨.alloc id, b⟩ : Pointer)) :: s.2.1).lookup x = some p ∧
          p.prov = .alloc id' := by
      intro id b x id' h
      simp only [List.lookup] at h ⊢
      split at h
      · cases h; exact ⟨_, rfl, rfl⟩
      · exact hids x id' h
    -- an object of the type of its entry: of the profile, or a pointer; or
    -- the elaborator's object for an address
    have hnpc : (v.adr = some .free ∧ v.agg = none ∧ g.ty = .pointer {} .void) ∨ (v.adr = none ∧ v.ty = g.ty ∧
        (((okType dm tenv' depth g.ty = true ∧ smallTy dm tenv' g.ty = true) ∧ ∀ q U, v.agg ≠ some (.pointer q U)) ∨
          ∃ q U, g.ty = .pointer q U ∧ v.agg = some (.pointer q U) ∧ v.ro = q.const)) := by
      rcases globVar_split hv with ⟨h1, h2, h3, -⟩ | hadr
      · exact .inl ⟨h1, h2, h3⟩
      obtain ⟨-, -, -, hcase⟩ := globVar_ok hv hadr
      refine .inr ⟨hadr, ?_⟩
      rcases hcase with ⟨hlen, hty, -⟩ | ⟨hlen, hok, -⟩ | ⟨q, U, hty, hlen, hro', -⟩
      · exact ⟨by simp only [Var.ty, hlen, hty], .inl ⟨by rw [hty]; exact ⟨okType_int _, rfl⟩,
          fun q U e => by rw [hlen] at e; cases e⟩⟩
      · exact ⟨by simp only [Var.ty, hlen], .inl ⟨hok, fun q U e => by
          rw [hlen] at e
          rw [Option.some.inj e, okType_pointer] at hok
          cases hok.1⟩⟩
      · exact ⟨by simp only [Var.ty, hlen], .inr ⟨q, U, hty, by rw [hlen, hty], hro'⟩⟩
    obtain ⟨S, A, hS, hSpos, hApos⟩ : ∃ S A, sizeAlign dm tenv' g.ty = some (S, A) ∧ 0 < S ∧ 0 < A := by
      rcases hnpc with ⟨-, -, hty⟩ | ⟨-, -, ⟨⟨hok, -⟩, -⟩ | ⟨q, U, hty, -⟩⟩
      · exact ⟨_, _, by rw [hty]; rfl, hptr, hptr⟩
      · have hw := okType_wf _ _ hok
        obtain ⟨S, A, hS⟩ := hw.size
        exact ⟨S, A, hS, hw.pos hpos hS⟩
      · exact ⟨_, _, by rw [hty]; rfl, hptr, hptr⟩
    simp only [hS] at hf
    split at hf
    · rename_i m' id hal
      cases hf
      obtain ⟨hid, a, hm', hk, hl, hro, hs, hb, hbase⟩ := alloc_object_init hal
      obtain ⟨hl', a', hm'', hfit⟩ := alloc_limit hal
      rw [hm'] at hm''
      cases List.append_cancel_left hm''
      have hmax : max S 1 = S := by omega
      rw [hmax] at hs hb
      replace hbase : a.base % A = 0 := by
        have h0 : max (Nat.lcm A (max g.align 1)) 1 = Nat.lcm A (max g.align 1) :=
          Nat.max_eq_left (Nat.lcm_pos hApos (by omega))
        rw [h0] at hbase
        exact Nat.mod_eq_zero_of_dvd
          (Nat.dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_of_mod_eq_zero hbase))
      have hb' : a.bytes = List.replicate S (.byte 0 .empty) := by
        rw [hb]; exact List.take_left' (by simp)
      have hget : m'.allocs[id]? = some a := by rw [hm', hid]; simp
      have hget' : m'.allocs[id]! = a := by rw [hm', hid]; simp
      obtain ⟨T, hslot⟩ : ∃ T, Ent dm tenv' (setTy Θ id T) 0 m' v id ⟨.alloc id, m'.allocs[id]!.base⟩ := by
        rcases hnpc with ⟨hadr, hagg, hty⟩ | ⟨hadr, hvt, hnpc⟩
        · refine ⟨adrTy dm, .of_adr hagg ⟨?_, setTy_self _ _ _⟩ hadr⟩
          have hSA : S = dm.sizeofPointer ∧ A = dm.sizeofPointer := by
            rw [hty] at hS
            simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at hS
            exact ⟨hS.1.symm, hS.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hSA
          exact ⟨a, hget, by rw [hget'], hl, hk, hro, hs, by rw [hb']; simp, hbase⟩
        refine ⟨v.ty, .of_slot ?_ hadr⟩
        rcases hnpc with ⟨⟨hok, hsm⟩, hnp⟩ | ⟨q, U, hty, hla, hro'⟩
        · have hw := okType_wf _ _ hok
          refine (Slot.obj_iff hnp (Var.not_hidden_fix hfix)).2 ⟨setTy_self _ _ _, ?_⟩
          rw [hvt]
          refine ⟨a, S, A, hget, by rw [hget'], hl, hk, fun _ => hro, hok, hS, hs,
            by rw [hb']; simp, hbase, ⟨by omega, hsm⟩, fun o k hlf _ => ?_⟩
          obtain ⟨hle, -, -⟩ := hlf.bounds hw hS
          have e : ((a.bytes.drop o).take (dm.sizeOf k)) =
              List.replicate (dm.sizeOf k) (.byte 0 .empty) := by
            rw [hb', List.drop_replicate, List.take_replicate]
            congr 1
            omega
          rw [e]
          exact decode_zero dm k _
        · have hSA : S = dm.sizeofPointer ∧ A = dm.sizeofPointer := by
            rw [hty] at hS
            simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at hS
            exact ⟨hS.1.symm, hS.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hSA
          refine (Slot.ptr_iff hla hcnt hout hro' hfn (globVar_mv hv)).2 ⟨setTy_self _ _ _,
            ⟨a, hget, by rw [hget'], hl, hk, hro, hs, by rw [hb']; simp, hbase⟩,
            fun _ => ⟨Pointer.null, ⟨a, hget, by rw [hb', encodePtr_null], Nat.two_pow_pos _⟩, .inl rfl⟩⟩
      refine ⟨_, rfl, v :: Γ, setTy Θ id T, by simp [globVars, hv, hΓ, bind, Except.bind],
        ⟨hname, ⟨id, hslot, fun hmem => ?_, AtOK.none (.inr htg)⟩,
          (hvars.of_eq (fun i hi => ?_) fun i hi => absurd hi (Nat.not_lt_zero i)).retype
            (fun i hi => setTy_ne Θ T fun e => ?_) (fun i hi => absurd hi (Nat.not_lt_zero i))
            (fun _ => rfl) rfl rfl rfl⟩,
        hids' id _, by rw [hl']; exact hlim⟩
      · exact absurd (hid ▸ hvars.ids_lt id hmem) (Nat.lt_irrefl _)
      · rw [hm', List.getElem?_append_left (hvars.ids_lt i hi)]
      · subst e
        exact absurd (hid ▸ hvars.ids_lt _ hi) (Nat.lt_irrefl _)
    · cases hf
  obtain ⟨Γ, Θ, hΓ, hvars1, hids1, hlim1⟩ := h1
  rw [List.append_nil, hG'] at hΓ
  cases hΓ
  -- what the objects of pointer type hold: null pointers
  have hpa1 : PtrsAt dm gs v1.2.1 v1.1 := by
    intro g hg q U hty hU id base hlk
    obtain ⟨v, hv, hfind⟩ := hspec g hg
    have hadr : v.adr = none := (globVar_split hv).resolve_left fun ⟨_, _, h, _⟩ => by
      rw [hty] at h; cases h; exact hU rfl
    have hfind := hfind hadr
    obtain ⟨-, -, hinit, hcase⟩ := globVar_ok hv hadr
    obtain ⟨-, hcnt, hout, hfn, -⟩ := globVar_plain hv
    have hl : v.agg = some (.pointer q U) := by
      rcases hcase with ⟨hlen, hty', -⟩ | ⟨hlen, hok, -⟩ | ⟨q', U', hty', hlen, -⟩
      · rw [hty] at hty'; cases hty'
      · rw [hty, okType_pointer] at hok; cases hok.1
      · rw [hlen, hty]
    obtain ⟨id', p, hlk', hsl, -, -⟩ := hvars1.find hfind
    rw [hlk] at hlk'
    cases hlk'
    have hro := hsl.ro_ptr hl
    obtain ⟨-, -, hP⟩ := (Slot.ptr_iff hl hcnt hout hro hfn (globVar_mv hv)).1 hsl
    obtain ⟨qv, ⟨a, ha, hby, -⟩, hN⟩ := hP hinit
    have e : id' = id := (Provenance.alloc.inj hsl.prov).symm
    subst e
    refine ⟨a, qv, ha, hby, .inl ?_⟩
    rcases hN with h | ⟨idt, -, -, hlt, -⟩
    · exact h
    · exact absurd hlt (Nat.not_lt_zero _)
  have hvars1' : Vars dm tenv' Θ 0 v1.1 (G.map Var.unptr) v1.2.1 := hvars1.weaken (Le.unptr htgt)
  -- the functions (§6.3.2.1p4)
  have h2 : FunsAt v2.1 (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
      Vars dm tenv' Θ 0 v2.1 (G.map Var.unptr) v1.2.1 ∧
      v2.1.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 v2.1 := by
    refine forIn_rel (P := fun done s => FunsAt s.1 done s.2.1 s.2.2 ∧
        Vars dm tenv' Θ 0 s.1 (G.map Var.unptr) v1.2.1 ∧
        s.1.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 s.1)
      (Q := fun _ => True) ?_ fs (fun _ _ => trivial) [] _ _ ⟨.nil, hvars1', hlim1, hpa1⟩ hv2
    rintro done f s r - ⟨hs, hvs, hlim, hpa⟩ hf
    split at hf
    · rename_i m' id hal
      cases hf
      obtain ⟨hid, a, hm', hk⟩ := alloc_last hal
      refine ⟨_, rfl, ?_, hvs.of_eq (fun i hi => ?_) fun i hi => absurd hi (Nat.not_lt_zero i),
        by rw [(alloc_limit hal).1]; exact hlim, hpa.mono fun _ _ _ _ _ _ _ _ _ a0 ha0 =>
          ⟨a0, by rw [hm', List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha0).1]; exact ha0,
            rfl⟩⟩
      · have hget : m'.allocs[id]? = some a := by rw [hm', hid]; simp
        have hb : m'.allocs[id]! = a := by rw [hm', hid]; simp
        show FunsAt m' (f :: done) ((f, ⟨.alloc id, m'.allocs[id]!.base⟩) :: s.2.1) (id :: s.2.2)
        rw [hb]
        obtain ⟨hl', a', hm'', hb'⟩ := alloc_limit hal
        have ha' : a' = a := by
          have e : s.1.allocs ++ [a'] = s.1.allocs ++ [a] := hm''.symm.trans hm'
          simpa using e
        refine .cons (hs.mono hl' fun j b hj _ => ?_) hget hk (fun hmem => ?_)
          (by rw [hl', ← ha']; omega)
        · rw [hm', List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj
        · exact absurd (hid ▸ hs.lt id hmem) (Nat.lt_irrefl _)
      · rw [hm', List.getElem?_append_left (hvs.ids_lt i hi)]
    · cases hf
  -- the initialisers (§6.7.9p11)
  have h3 : FunsAt v3 (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
      Vars dm tenv' Θ 0 v3 (G.map Var.unptr) v1.2.1 ∧
      v3.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 v3 := by
    refine forIn_rel
      (P := fun _ s => FunsAt s (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
        Vars dm tenv' Θ 0 s (G.map Var.unptr) v1.2.1 ∧
        s.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 s)
      (Q := fun g => g ∈ gs ∧ ∃ v, globVar dm tenv' g = .ok v ∧
      (v.adr = none → Scope.find G g.name = some v)) ?_ gs
      (fun g hg => ⟨hg, hspec g hg⟩) [] _ _ h2 hv3
    rintro - g s r ⟨hgm, v, hv, hfind⟩ ⟨hfa, hvs, hlim, hpa⟩ hf
    rcases globVar_split hv with ⟨-, -, -, -, hini⟩ | hadr
    · -- the elaborator's object: no initialiser
      split at hf
      · split at hf
        · cases hf
        · rename_i m' hin
          cases hf
          rw [hini] at hin
          cases hin
          exact ⟨_, rfl, hfa, hvs, hlim, hpa⟩
      · cases hf
    have hfind := hfind hadr
    obtain ⟨-, -, hinit, hcase⟩ := globVar_ok hv hadr
    obtain ⟨hfix, hcnt, hout, hfn, htg, -⟩ := globVar_plain hv
    have hfind' : Scope.find (G.map Var.unptr) g.name = some v.unptr := by
      rw [Scope.find_unptr, hfind]; rfl
    obtain ⟨-, p, hlk, -⟩ := hvs.find hfind'
    simp only [hlk] at hf
    split at hf
    · cases hf
    · rename_i m' hin
      cases hf
      refine ⟨_, rfl, ?_⟩
      have hbs : ∀ k x, (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)).length = dm.sizeOf k :=
        fun k x => by simp [Mem.encodeInt, Mem.leBytes_length]
      -- a store into the object of `g` keeps the functions
      have hkeep : ∀ (s m2 : Mem) (w : Var) (id : AllocId), FunsAt s (fs.reverse ++ []) v2.2.1 v2.2.2 →
          Slot dm tenv' Θ 0 s w id p → Upd id s m2 → FunsAt m2 (fs.reverse ++ []) v2.2.1 v2.2.2 := by
        intro s m2 w id hfa hsl hu
        refine hfa.mono hu.3 fun j b hj hb => ?_
        obtain ⟨a0, ha0, -, hk0⟩ := hsl.alloc
        have hne : j ≠ id := fun e => hb (by
          rw [e, ha0] at hj
          cases hj
          exact hk0)
        rw [hu.2 j hne]
        exact hj
      -- and what the other objects of pointer type hold
      have hother : ∀ (s m2 : Mem) (id : AllocId), Vars dm tenv' Θ 0 s (G.map Var.unptr) v1.2.1 →
          p.prov = .alloc id → (∀ j, j ≠ id → m2.allocs[j]? = s.allocs[j]?) →
          (∀ g' ∈ gs, ∀ q U, g'.ty = .pointer q U → g' ≠ g) → PtrsAt dm gs v1.2.1 s →
          PtrsAt dm gs v1.2.1 m2 := by
        intro s m2 id hvs hp hsame hng hpa
        refine hpa.mono fun g' hg' q U hty _ id' base hl' a ha => ⟨a, ?_, rfl⟩
        have hne : id' ≠ id := by
          rintro rfl
          have := hvs.lookup_inj hl' hlk (by rw [hp])
          exact hng g' hg' q U hty (nodup_map_inj hgn hg' hgm this)
        rw [hsame id' hne]
        exact ha
      rcases hcase with ⟨hlen, hty, hitems⟩ | ⟨hlen, hok, hitems⟩ | ⟨q, U, hty, hlen, hro', -, -, hini⟩
      · have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hlen] at e; cases e
        rw [Var.unptr_np hnp] at hfind'
        have hng : ∀ g' ∈ gs, ∀ q U, g'.ty = .pointer q U → g' ≠ g := fun g' _ q U h e => by
          subst e; rw [hty] at h; cases h
        refine forIn_rel
          (P := fun _ s => FunsAt s (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
            Vars dm tenv' Θ 0 s (G.map Var.unptr) v1.2.1 ∧
            s.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 s)
          (Q := fun i => ∃ x, i = InitItem.int 0 v.kind x) ?_ g.init hitems [] _ _
          ⟨hfa, hvs, hlim, hpa⟩ hin
        rintro - i s r ⟨x, rfl⟩ ⟨hfa, hvs, hlim, hpa⟩ hf
        obtain ⟨id, p', hlk', hsl, -, hcont⟩ := hvs.find hfind'
        rw [hlk] at hlk'
        cases hlk'
        cases hst : s.storeBytes { prov := p.prov, addr := p.addr + 0 }
            (Mem.encodeInt (dm.sizeOf v.kind) (dm.convert v.kind x)) 1 with
        | error u => simp only [hst] at hf; cases hf
        | ok m2 =>
          simp only [hst] at hf
          cases hf
          obtain ⟨hsl', hu⟩ := slot_store hsl hlen (Var.not_hidden_fix hfix) hst (hbs _ x) (decode_encode dm v.kind _ x)
          exact ⟨_, rfl, hkeep s m2 v id hfa hsl hu, (hcont _ hu.2 (.inl (Nat.zero_le _))).2 hsl'
            fun _ _ _ => htg, by rw [hu.3]; exact hlim, hother s m2 id hvs hsl.prov hu.2 hng hpa⟩
      · have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by
          rw [hlen] at e
          rw [Option.some.inj e, okType_pointer] at hok
          cases hok.1
        rw [Var.unptr_np hnp] at hfind'
        have hng : ∀ g' ∈ gs, ∀ q U, g'.ty = .pointer q U → g' ≠ g := fun g' _ q U h e => by
          subst e; rw [h, okType_pointer] at hok; cases hok.1
        refine forIn_rel
          (P := fun _ s => FunsAt s (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
            Vars dm tenv' Θ 0 s (G.map Var.unptr) v1.2.1 ∧
            s.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 s)
          (Q := fun i => ∃ off k x, i = InitItem.int off k x ∧ Leaf dm tenv' g.ty off k) ?_
          g.init hitems [] _ _ ⟨hfa, hvs, hlim, hpa⟩ hin
        rintro - i s r ⟨off, k, x, rfl, hlf⟩ ⟨hfa, hvs, hlim, hpa⟩ hf
        obtain ⟨id, p', hlk', hsl, -, hcont⟩ := hvs.find hfind'
        rw [hlk] at hlk'
        cases hlk'
        cases hst : s.storeBytes { prov := p.prov, addr := p.addr + off }
            (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)) 1 with
        | error u => simp only [hst] at hf; cases hf
        | ok m2 =>
          simp only [hst] at hf
          cases hf
          obtain ⟨hsl', hu⟩ := slot_storeG hpos hsl hlen hlf hst (hbs k x)
            (decode_encode dm k _ x)
          exact ⟨_, rfl, hkeep s m2 v id hfa hsl hu, (hcont _ hu.2 (.inl (Nat.zero_le _))).2 hsl'
            fun _ _ _ => htg, by rw [hu.3]; exact hlim, hother s m2 id hvs hsl.prov hu.2 hng hpa⟩
      · -- an object of pointer type: a null pointer, or the address it is
        -- initialised with
        have hla : v.agg = some (.pointer q U) := by rw [hlen, hty]
        rw [Var.unptr_ptr hla] at hfind'
        refine forIn_rel
          (P := fun _ s => FunsAt s (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
            Vars dm tenv' Θ 0 s (G.map Var.unptr) v1.2.1 ∧
            s.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 s)
          (Q := fun i => (∃ x d, i = InitItem.addr 0 x d ∧ g.init = [.addr 0 x d]) ∨
            ∃ k, i = InitItem.int 0 k 0 ∧ dm.sizeOf k = dm.sizeofPointer) ?_
          g.init (fun i hi => by
            rcases hini with e | ⟨x, d, e⟩ | ⟨k, e, hk⟩
            · rw [e] at hi; cases hi
            · rw [e] at hi
              rw [List.mem_singleton.1 hi]
              exact .inl ⟨x, d, rfl, e⟩
            · rw [e] at hi
              rw [List.mem_singleton.1 hi]
              exact .inr ⟨k, rfl, hk⟩) [] _ _ ⟨hfa, hvs, hlim, hpa⟩ hin
        rintro - i s r hi ⟨hfa, hvs, hlim, hpa⟩ hf
        obtain ⟨id, p', hlk', hsl, -, hcont⟩ := hvs.find hfind'
        rw [hlk] at hlk'
        cases hlk'
        have hro : ({ v with init := false } : Var).ro = q.const := hro'
        obtain ⟨hΘ, hcell, -⟩ := (Slot.ptr_iff (v := { v with init := false }) hla hcnt hout hro hfn (show v.mv = none from globVar_mv hv)).1 hsl
        -- a store of the bytes of a pointer `g` may hold into its object
        have hstore : ∀ (bs : List MemByte) (m2 : Mem),
            s.storeBytes { prov := p.prov, addr := p.addr + 0 } bs 1 = .ok m2 →
            bs.length = dm.sizeofPointer →
            (∃ qv, bs = Mem.encodePtr dm.sizeofPointer qv ∧ (qv = Pointer.null ∨
              ∃ x d px, g.init = [.addr 0 x d] ∧ v1.2.1.lookup x = some px ∧
                qv = { px with addr := px.addr + d })) →
            FunsAt m2 (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
              Vars dm tenv' Θ 0 m2 (G.map Var.unptr) v1.2.1 ∧
              m2.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 m2 := by
          intro bs m2 hst hbl ⟨qv, hbq, hqv⟩
          obtain ⟨hcell', ⟨a2, ha2, hby⟩, hu⟩ := cellP_store hcell hst hbl
          have hsl' : Slot dm tenv' Θ 0 m2 { v with init := false } id p :=
            (Slot.ptr_iff (v := { v with init := false }) hla hcnt hout hro hfn (show v.mv = none from globVar_mv hv)).2
              ⟨hΘ, hcell', fun e => by cases e⟩
          refine ⟨hkeep s m2 _ id hfa hsl hu, (hcont _ hu.2 (.inl (Nat.zero_le _))).2 hsl'
            fun _ _ _ => htg, by rw [hu.3]; exact hlim, ?_⟩
          intro g' hg' q' U' hty' hU' id' base' hl'
          by_cases hgg : g' = g
          · subst hgg
            rw [hlk] at hl'
            cases hl'
            have e : id' = id := Provenance.alloc.inj hsl.prov
            subst e
            exact ⟨a2, qv, ha2, hby.trans hbq, hqv⟩
          · obtain ⟨a0, qv0, ha0, hby0, hq0⟩ := hpa g' hg' q' U' hty' hU' id' base' hl'
            have hne : id' ≠ id := by
              rintro rfl
              exact hgg (nodup_map_inj hgn hg' hgm (hvs.lookup_inj hl' hlk (by rw [hsl.prov])))
            exact ⟨a0, qv0, by rw [hu.2 id' hne]; exact ha0, hby0, hq0⟩
        rcases hi with ⟨x, d, rfl, hix⟩ | ⟨k, rfl, hk⟩
        · obtain ⟨w, hw, hnpw, -, -, -⟩ := globPtrOk_spec (hpok g hgm) hty hix
          have hnp : ∀ q U, w.agg ≠ some (.pointer q U) := fun q U e => by
            simp [Var.ty, e, isPtr] at hnpw
          obtain ⟨-, px, hpx, -⟩ := hvs.find (show Scope.find (G.map Var.unptr) x = some w by
            rw [Scope.find_unptr, hw]; simp [Var.unptr_np hnp])
          simp only [hpx, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hf
          cases hst : s.storeBytes { prov := p.prov, addr := p.addr + 0 }
              (Mem.encodePtr dm.sizeofPointer { px with addr := px.addr + d }) 1 with
          | error u => simp only [hst] at hf; cases hf
          | ok m2 =>
            simp only [hst] at hf
            cases hf
            exact ⟨_, rfl, hstore _ m2 hst (by simp [Mem.encodePtr, Mem.leBytes_length])
              ⟨_, rfl, .inr ⟨x, d, px, hix, hpx, rfl⟩⟩⟩
        · cases hst : s.storeBytes { prov := p.prov, addr := p.addr + 0 }
              (Mem.encodeInt (dm.sizeOf k) (dm.convert k 0)) 1 with
          | error u => simp only [hst] at hf; cases hf
          | ok m2 =>
            simp only [hst] at hf
            cases hf
            refine ⟨_, rfl, hstore _ m2 hst (by rw [hbs k 0, hk]) ⟨Pointer.null, ?_, .inl rfl⟩⟩
            rw [← hk, encodePtr_null, encodeInt_zero]
  -- the `const` objects become read-only (§6.7.3p6): the program does not
  -- assign them
  have h4 : FunsAt v4 (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
      Vars dm tenv' Θ 0 v4 (G.map Var.unptr) v1.2.1 ∧
      v4.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 v4 := by
    refine forIn_rel
      (P := fun _ s => FunsAt s (fs.reverse ++ []) v2.2.1 v2.2.2 ∧
        Vars dm tenv' Θ 0 s (G.map Var.unptr) v1.2.1 ∧
        s.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ PtrsAt dm gs v1.2.1 s)
      (Q := fun g => ∃ v, globVar dm tenv' g = .ok v ∧
      (v.adr = none → Scope.find G g.name = some v)) ?_ gs
      hspec [] _ _ h3 hv4
    rintro - g s r ⟨v, hv, hfind⟩ ⟨hfa, hvs, hlim, hpa⟩ hf
    rcases globVar_split hv with ⟨-, -, -, hgro, -⟩ | hadr
    · simp only [hgro, Bool.false_eq_true, ↓reduceIte] at hf
      cases hf
      exact ⟨_, rfl, hfa, hvs, hlim, hpa⟩
    have hfind := hfind hadr
    obtain ⟨hro, -, -, hcase⟩ := globVar_ok hv hadr
    -- the bytes of every allocation stay
    have hpa' : ∀ id', PtrsAt dm gs v1.2.1
        { s with allocs := s.allocs.modify id' fun a => { a with readOnly := true } } :=
      fun id' => hpa.mono fun _ _ _ _ _ _ j _ _ a0 ha0 => by
        rw [List.getElem?_modify, ha0]
        by_cases e : id' = j <;> simp [e]
    split at hf
    · rename_i hgro
      have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := by
        rcases hcase with ⟨hlen, -, -⟩ | ⟨hlen, hok, -⟩ | ⟨-, -, -, -, -, hgro', -⟩
        · exact fun q U e => by rw [hlen] at e; cases e
        · exact fun q U e => by
            rw [hlen] at e
            rw [Option.some.inj e, okType_pointer] at hok
            cases hok.1
        · rw [hgro] at hgro'; cases hgro'
      have hfind' : Scope.find (G.map Var.unptr) g.name = some v := by
        rw [Scope.find_unptr, hfind]; simp [Var.unptr_np hnp]
      split at hf
      · rename_i id hlook
        cases hf
        refine ⟨_, rfl, ?_⟩
        obtain ⟨p, hp, hprov⟩ := hids1 g.name id hlook
        obtain ⟨id', p', hlk', hsl, -, hcont⟩ := hvs.find hfind'
        rw [hp] at hlk'
        cases hlk'
        have e : id' = id := by
          have := hsl.prov
          rw [hprov] at this
          cases this
          rfl
        subst e
        obtain ⟨a, ha, -, hka⟩ := hsl.alloc
        have hid : id' < s.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
        have hother : ∀ j, j ≠ id' →
            (s.allocs.modify id' fun a => { a with readOnly := true })[j]? = s.allocs[j]? := by
          intro j hj
          rw [List.getElem?_modify]
          simp [Ne.symm hj]
        have hself : (s.allocs.modify id' fun a => { a with readOnly := true })[id']? =
            some { a with readOnly := true } := by
          rw [List.getElem?_modify, ha]
          simp
        refine ⟨hfa.mono rfl fun j b hj hb => ?_, (hcont _ hother (.inl (Nat.zero_le _))).2
          (hsl.readOnly hnp (hro hgro) ha hself) fun q U e => absurd e (hnp q U), hlim, hpa' id'⟩
        have hne : j ≠ id' := fun e => hb (by
          rw [e, ha] at hj
          cases hj
          exact hka)
        show (s.allocs.modify id' fun a => { a with readOnly := true })[j]? = some b
        rw [hother j hne]
        exact hj
      · cases hf
        exact ⟨_, rfl, hfa, hvs, hlim, hpa⟩
    · cases hf
      exact ⟨_, rfl, hfa, hvs, hlim, hpa⟩
  -- the objects of pointer type assigned: a null pointer, or a pointer to
  -- an object of static storage duration of the type they point to
  obtain ⟨hfa4, hvs4, hlim4, hpa4⟩ := h4
  refine ⟨rfl, by simpa using hfa4, ⟨Θ, Vars.unptr_up hvs4 ?_ ?_ ?_⟩, hlim4⟩
  · rw [globVars_names hG']; exact hgn'
  · intro v hv
    obtain ⟨g, -, hg⟩ := hent v hv
    obtain ⟨-, hc, ho, hfn, ht, -⟩ := globVar_plain hg
    exact ⟨fun ha => (globVar_ok hg ha).2.2.1, hc, ho, hfn, ht, globVar_mv hg⟩
  · intro v hv q U hl p hlp id hpid
    obtain ⟨g, hgm, hg⟩ := hent v hv
    have hadr : v.adr = none := (globVar_split hg).resolve_left fun ⟨_, h, _⟩ => by
      rw [hl] at h; cases h
    obtain ⟨-, hname, -, hcase⟩ := globVar_ok hg hadr
    obtain ⟨hty, hvro, hUok⟩ : g.ty = .pointer q U ∧ v.ro = q.const ∧ okType dm tenv' depth U = true := by
      rcases hcase with ⟨hlen, -, -⟩ | ⟨hlen, hok, -⟩ | ⟨q', U', hty', hlen, hro', -, hUok, -⟩
      · rw [hlen] at hl; cases hl
      · rw [hl] at hlen
        rw [← Option.some.inj hlen, okType_pointer] at hok
        cases hok.1
      · rw [hl, hty'] at hlen
        cases hlen
        exact ⟨hty', hro', hUok⟩
    rw [hname] at hlp
    obtain ⟨pv, pa⟩ := p
    simp only at hpid
    subst hpid
    obtain ⟨a, qv, ha, hby, hq⟩ := hpa4 g hgm q U hty (fun e => by rw [e, okType_void] at hUok; cases hUok) id pa hlp
    have hN : PointeeN dm tenv' Θ v4.allocs.length v4 U v.ro qv := by
      rcases hq with rfl | ⟨x, d, px, hix, hpx, rfl⟩
      · exact .inl rfl
      · obtain ⟨w, hw, hnpw, hfz, hsub, hc⟩ := globPtrOk_spec (hpok g hgm) hty hix
        obtain ⟨gw, -, hgw⟩ := hent w (Scope.find_mem hw)
        have hwi : w.init = true := (globVar_ok hgw (Scope.find_adr hw)).2.2.1
        have hnp : ∀ q U, w.agg ≠ some (.pointer q U) := fun q U e => by
          simp [Var.ty, e, isPtr] at hnpw
        obtain ⟨idx, px', hpx', hsl, -, -⟩ := hvs4.find (show Scope.find (G.map Var.unptr) x = some w by
          rw [Scope.find_unptr, hw]; simp [Var.unptr_np hnp])
        rw [hpx] at hpx'
        cases hpx'
        obtain ⟨hΘ, hHG⟩ := (Slot.obj_iff hnp hfz).1 hsl
        obtain ⟨aw, haw, hpe, -⟩ := hsl.alloc
        subst hpe
        refine .inr ⟨idx, aw.base, d, (List.getElem?_eq_some_iff.1 haw).1, rfl, by rw [hΘ]; exact hsub, ?_⟩
        rw [hΘ]
        refine (hHG.mono fun o k _ _ => ?_).mono_ro fun e => ?_
        · unfold Var.ini
          cases w.agg <;> simp [Var.has, hwi]
        · rw [hvro] at e; exact hc e
    exact ⟨qv, ⟨a, ha, hby, hN.addr_lt⟩, hN⟩

/-- What start-up gives a program whose objects of static storage
duration the check accepts, with distinct names of objects and of
functions (§6.9p3, §6.9p5): the target's data model and the layout of its
structures, the pointer to `main`, every function where the context says,
and the objects assigned. -/
theorem start_good {t : safecc.Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {p : Pointer} {tenv : TypeEnv} {G : Scope} (hpos : ∀ k, 0 < t.dataModel.sizeOf k)
    (hptr : 0 < t.dataModel.sizeofPointer) (hx : t.xlen = 8 * t.dataModel.sizeofPointer)
    (hT : typeEnv t.dataModel prog.composites = .ok tenv)
    (hG : globScope t.dataModel tenv prog.globals = .ok G)
    (hgn : (prog.globals.map (·.name)).Nodup)
    (hnd : (prog.funs.map (·.name)).Nodup) (h : startProgram t prog pf = .ok (ctx, m, p)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = tenv ∧ ctx.mainName = prog.main ∧
      ctx.funPtrs.lookup prog.main = some p ∧ FunMem ctx prog.funs m ∧
      (∃ Θ : Typing, Vars t.dataModel tenv Θ m.allocs.length m G ctx.globals) ∧
      m.limit ≤ 2 ^ (8 * t.dataModel.sizeofPointer) := by
  unfold startProgram initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · rename_i hm
    cases h
    obtain ⟨hte, hfa, hvars, hlim⟩ := startup_good hpos hptr hx hT hG hgn hsu
    have hhid : Hid su.mem :=
      safecc.Compiler.StackProof.startup_inv Hid (fun _ => fun _ hx => by simp [Mem.empty] at hx)
        (fun hm hal => Hid.alloc hal hm) (fun hm hst => Hid.storeBytes hst hm)
        (fun id hm => Hid.readOnly id hm) hsu
    refine ⟨rfl, hte, rfl, hm, ⟨fun g fd hfind => ?_, hhid⟩, hvars, hlim⟩
    have hmem : fd ∈ prog.funs.reverse := List.mem_reverse.2 (List.mem_of_find?_eq_some hfind)
    have hname : fd.name = g := by simpa using List.find?_some hfind
    obtain ⟨q, id, a, h1, h2, h3, -, h5, h6, h7, h8⟩ := hfa.find prog.funs.reverse
      (by rw [List.map_reverse]) (List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hnd)) fd hmem
    exact ⟨q, id, a, hname ▸ h1, h2, h3, h5, h6, h7,
      show a.base < 2 ^ (8 * t.dataModel.sizeofPointer) by omega⟩
  · cases h

/-! ## The check -/

theorem forM_ok {α : Type} {f : α → Except String Unit} :
    ∀ {l : List α}, l.forM f = .ok () → ∀ a ∈ l, f a = .ok ()
  | [], _, _, ha => by cases ha
  | b :: l, h, a, ha => by
    have h : (f b >>= fun _ => l.forM f) = .ok () := h
    cases hb : f b with
    | error e => rw [hb] at h; cases h
    | ok u =>
      rw [hb] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact forM_ok h a ha

/-- What the check has seen of the functions it takes as quiet
(`Sig.quiet`): they are among some functions `Q` of the program that call
only each other and pass the check with the elaborator's object for an
address out of reach (`Scope.lock`), and their parameters are no pointers. -/
def QuietChk (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope)
    (dev : Nat → Nat → Bool) (outs : Sig) (main : Ident) : Prop :=
  ∃ (Q : List FunDef) (M : Ident → List Ident), Q.Sublist funs ∧
    (∀ fd ∈ Q, chkFun dm tenv Q G.lock dev { outs := M } main fd = .ok ()) ∧
    ∀ g, outs.quiet g = true → ∃ fd ∈ Q, fd.name = g ∧ plainParams fd = true

theorem quietOf_iter {dm : DataModel} {tenv : TypeEnv} {G : Scope} {dev : Nat → Nat → Bool}
    {main : Ident} : ∀ (k : Nat) (fs : List FunDef),
    (quietOf.iter dm tenv G dev main k fs).Sublist fs ∧
      ∃ M, ∀ fd ∈ quietOf.iter dm tenv G dev main k fs,
        chkFun dm tenv (quietOf.iter dm tenv G dev main k fs) G.lock dev { outs := M } main fd = .ok ()
  | 0, fs => ⟨List.nil_sublist _, fun _ => [], fun _ h => by cases h⟩
  | k + 1, fs => by
    unfold quietOf.iter
    dsimp only
    split
    · rename_i hl
      refine ⟨List.Sublist.refl _, outsOf dm tenv fs G.lock dev (fun _ => false) main, fun fd hfd => ?_⟩
      have h := List.length_filter_eq_length_iff.1 hl fd hfd
      split at h
      · assumption
      · cases h
    · obtain ⟨h1, h2⟩ := quietOf_iter k (fs.filter fun fd =>
        match chkFun dm tenv fs G.lock dev
          { outs := outsOf dm tenv fs G.lock dev (fun _ => false) main } main fd with
        | .ok () => true
        | .error _ => false)
      exact ⟨h1.trans List.filter_sublist, h2⟩

theorem quietOf_ok {dm : DataModel} {tenv : TypeEnv} {funs : List FunDef} {G : Scope}
    {dev : Nat → Nat → Bool} {main : Ident} {outs : Sig}
    (h : ∀ g, outs.quiet g =
      (quietOf dm tenv funs G dev main).any fun fd => fd.name == g && plainParams fd) :
    QuietChk dm tenv funs G dev outs main := by
  obtain ⟨h1, M, h2⟩ : (quietOf dm tenv funs G dev main).Sublist funs ∧
      ∃ M, ∀ fd ∈ quietOf dm tenv funs G dev main,
        chkFun dm tenv (quietOf dm tenv funs G dev main) G.lock dev { outs := M } main fd = .ok () := by
    unfold quietOf
    split
    · exact ⟨List.nil_sublist _, fun _ => [], fun _ h => by cases h⟩
    · exact ⟨(quietOf_iter _ _).1.trans List.filter_sublist, (quietOf_iter _ _).2⟩
  refine ⟨_, M, h1, h2, fun g hg => ?_⟩
  rw [h, List.any_eq_true] at hg
  exact hg.imp fun fd h => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, h.2⟩

/-- What the check of a program establishes. -/
theorem checkCore_ok {t : safecc.Target} {prog : Program} {dev : Nat → Nat → Bool}
    (h : checkCore t prog dev = .ok ()) :
    ∃ tenv G outs, typeEnv t.dataModel prog.composites = .ok tenv ∧
      globScope t.dataModel tenv prog.globals = .ok G ∧ (prog.globals.map (·.name)).Nodup ∧
      (prog.funs.map (·.name)).Nodup ∧
      (∀ fd ∈ prog.funs, chkFun t.dataModel tenv prog.funs G dev outs prog.main fd = .ok ()) ∧
      QuietChk t.dataModel tenv prog.funs G dev outs prog.main ∧
      ∃ fd, prog.funs.find? (fun fd => fd.name == prog.main) = some fd ∧ fd.type = mainType := by
  unfold checkCore at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i tenv hT
  split at h
  · cases h
  rename_i G hG
  split at h
  · cases h
  rename_i hgn
  split at h
  · cases h
  rename_i hnd
  have hmain : ∀ (outs : Sig),
      (∀ fd ∈ prog.funs, chkFun t.dataModel tenv prog.funs G dev outs prog.main fd = .ok ()) →
      QuietChk t.dataModel tenv prog.funs G dev outs prog.main →
      (match prog.funs.find? (fun fd => fd.name == prog.main) with
        | some fd => if fd.type = mainType then Except.ok () else
            .error "main is not int main(void) (C17 5.1.2.2.1)"
        | none => .error "the program has no main function") = (.ok () : Except String Unit) →
      ∃ tenv G outs, typeEnv t.dataModel prog.composites = .ok tenv ∧
        globScope t.dataModel tenv prog.globals = .ok G ∧ (prog.globals.map (·.name)).Nodup ∧
        (prog.funs.map (·.name)).Nodup ∧
        (∀ fd ∈ prog.funs, chkFun t.dataModel tenv prog.funs G dev outs prog.main fd = .ok ()) ∧
        QuietChk t.dataModel tenv prog.funs G dev outs prog.main ∧
        ∃ fd, prog.funs.find? (fun fd => fd.name == prog.main) = some fd ∧ fd.type = mainType := by
    intro outs hall hq h
    split at h
    · rename_i fd hfind
      split at h
      · rename_i hty
        exact ⟨tenv, G, outs, hT, hG, by simpa using hgn, by simpa using hnd, hall, hq, fd, hfind, hty⟩
      · cases h
    · cases h
  split at h
  · rename_i hall
    exact hmain _ (forM_ok hall) (quietOf_ok fun _ => rfl) h
  · split at h
    · cases h
    · rename_i hall
      have hall' : prog.funs.forM (chkFun t.dataModel tenv prog.funs G dev
          { outs := fun _ => [],
            quiet := fun g => (quietOf t.dataModel tenv prog.funs G dev prog.main).any
              fun fd => fd.name == g && plainParams fd } prog.main) = .ok () := by
        revert hall
        cases prog.funs.forM (chkFun t.dataModel tenv prog.funs G dev
          { outs := fun _ => [],
            quiet := fun g => (quietOf t.dataModel tenv prog.funs G dev prog.main).any
              fun fd => fd.name == g && plainParams fd } prog.main) <;>
          simp [Except.mapError]
      exact hmain _ (forM_ok hall') (quietOf_ok fun _ => rfl) h

/-! ## The C machine and its labelled transition system -/

theorem final_isFinal {ctx : Ctx Stmt} {s : State} {m : Mem} {v : Int}
    (h : (cLTS ctx).final (s, m) = some v) : s.isFinal = true := by
  cases s with
  | retRv w k =>
    cases k with
    | nil => rfl
    | cons _ _ => cases h
  | _ => cases h

theorem step_final {ctx : Ctx Stmt} {s : State} (h : s.isFinal = true) (m : Mem) :
    Machine.step ctx s m = .error (.stuck "machine: empty continuation") := by
  obtain ⟨v, rfl⟩ := Machine.State.isFinal_iff.mp h
  rfl


/-- What the check of a program establishes: that of `checkCore`. -/
theorem check_ok {t : safecc.Target} {prog : Program} {dev : Nat → Nat → Bool}
    (h : check t prog dev = .ok ()) :
    ∃ tenv G outs, typeEnv t.dataModel prog.composites = .ok tenv ∧
      globScope t.dataModel tenv prog.globals = .ok G ∧ (prog.globals.map (·.name)).Nodup ∧
      (prog.funs.map (·.name)).Nodup ∧
      (∀ fd ∈ prog.funs, chkFun t.dataModel tenv prog.funs G dev outs prog.main fd = .ok ()) ∧
      QuietChk t.dataModel tenv prog.funs G dev outs prog.main ∧
      ∃ fd, prog.funs.find? (fun fd => fd.name == prog.main) = some fd ∧ fd.type = mainType := by
  unfold check at h
  cases hc : checkCore t prog dev with
  | error e => rw [hc] at h; cases h
  | ok u => exact checkCore_ok hc

/-- A run of the transition system is a run of the machine. -/
theorem machine_of_lts {ctx : Ctx Stmt} : ∀ (k : Nat) (s : State) (m : Mem) (s' : State)
    (m' : Mem), (cLTS ctx).run k (s, m) = .ok (s', m') → Machine.run ctx k s m = .ok (s', m') := by
  intro k
  induction k with
  | zero => intro s m s' m' h; cases h; rfl
  | succ k ih =>
    intro s m s' m' h
    cases hfin : (cLTS ctx).final (s, m) with
    | some v =>
      rw [LTS.run_final hfin] at h
      cases h
      exact Machine.run_final ctx (final_isFinal hfin) _ _
    | none =>
      cases hs : Machine.step ctx s m with
      | error f =>
        have hs' : (cLTS ctx).step (s, m) = .error f := hs
        simp [LTS.run, hfin, hs'] at h
      | ok r =>
        obtain ⟨s1, m1⟩ := r
        have hs' : (cLTS ctx).step (s, m) = .ok (s1, m1) := hs
        rw [LTS.run_succ hfin hs'] at h
        have hnf : s.isFinal = false := by
          cases hf : s.isFinal with
          | false => rfl
          | true => rw [step_final hf] at hs; cases hs
        rw [Machine.run_step ctx hnf hs]
        exact ih s1 m1 s' m' h

/-- A fault of a system with traps that lead to final states is a fault of
the system itself, at a state from which no trap leads on. -/
theorem withTraps_error {L : LTS} {trap : L.S → Fault → Option L.S}
    (hfin : ∀ s f t, trap s f = some t → ∃ v, L.final t = some v) :
    ∀ (n : Nat) (s : L.S) (f : Fault), (L.withTraps trap).run n s = .error f →
      ∃ k s', L.run k s = .ok s' ∧ L.final s' = none ∧ L.step s' = .error f ∧
        trap s' f = none := by
  intro n
  induction n with
  | zero => intro s f h; cases h
  | succ n ih =>
    intro s f h
    cases hf : L.final s with
    | some v => rw [LTS.run_final (L := L.withTraps trap) hf] at h; cases h
    | none =>
      cases hs : L.step s with
      | ok s1 =>
        rw [LTS.run_succ (L := L.withTraps trap) hf (LTS.withTraps_step_ok hs)] at h
        obtain ⟨k, s', hk, h1, h2, h3⟩ := ih s1 f h
        exact ⟨k + 1, s', by rw [LTS.run_succ hf hs]; exact hk, h1, h2, h3⟩
      | error g =>
        cases ht : trap s g with
        | some t =>
          rw [LTS.run_succ (L := L.withTraps trap) hf (LTS.withTraps_step_trap hs ht)] at h
          obtain ⟨v, hv⟩ := hfin s g t ht
          rw [LTS.run_final (L := L.withTraps trap) hv] at h
          cases h
        | none =>
          have : (L.withTraps trap).step s = .error g := by simp only [LTS.withTraps, hs, ht]
          have e : (L.withTraps trap).run (n + 1) s = .error g := by
            simp [LTS.run, show (L.withTraps trap).final s = none from hf, this]
          rw [e] at h
          cases h
          exact ⟨0, s, rfl, hf, hs, ht⟩

/-- Start-up gives the memory the platform's allocation oracle, and the
context the platform. -/
theorem start_place {t : safecc.Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    m.place = pf.place ∧ ctx.platform = pf := by
  unfold startProgram initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · cases h
    refine ⟨?_, rfl⟩
    refine safecc.Compiler.StackProof.startup_inv (fun m => m.place = pf.place) (fun _ => rfl)
      (fun hm hal => ?_)
      (fun hm hst => (safecc.Compiler.StackProof.storeBytes_place hst).trans hm)
      (fun _ hm => hm) hsu
    unfold Mem.alloc at hal
    dsimp only at hal
    split at hal
    · cases hal; exact hm
    · cases hal
  · cases h

/-! ## Quiet functions -/

theorem find?_of_mem {funs : List FunDef} (hnd : (funs.map (·.name)).Nodup) {fd : FunDef}
    (hm : fd ∈ funs) : funs.find? (fun f => f.name == fd.name) = some fd := by
  induction funs with
  | nil => cases hm
  | cons f funs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have hne : (f.name == fd.name) = false :=
        beq_false_of_ne fun e => hnd.1 ⟨fd, hm, e.symm⟩
      rw [List.find?_cons, hne]
      exact ih hnd.2 hm

/-- A value a function returns that is checked with the elaborator's object
out of reach (`Scope.lock`) is of its type for the other functions too. -/
theorem HasTy.unlock {ctx : Ctx Stmt} {G : Scope} {τ : Ty} {v : Value} (h : HasTy ctx G.lock τ v) :
    HasTy ctx G τ v := by
  cases τ with
  | ptr q U =>
    obtain ⟨qv, rfl, h⟩ := h
    refine ⟨qv, rfl, ?_⟩
    rcases h with h | ⟨i, w, x, id, base, o, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl h
    · refine .inr ⟨i, w, x, id, base, o, ?_, h2, h3, h4, h5, h6, h7⟩
      simp only [Scope.lock, List.getElem?_map, Option.map_eq_some_iff] at h1
      obtain ⟨v, hv, rfl⟩ := h1
      have ha : v.adr = none := by
        dsimp only at h6
        cases e : v.adr with
        | none => rfl
        | some a => rw [e] at h6; cases h6
      rw [hv]
      cases v
      simp only at ha
      subst ha
      rfl
  | _ => exact h

/-- A quiet function (`Sig.quiet`) runs without a failure while the
elaborator's object holds an address, and leaves it: it was checked so
(`QuietChk`, `soundAll`). -/
theorem quietOK_of {ctx : Ctx Stmt} {funs : List FunDef} {G : Scope} {dev : Nat → Nat → Bool}
    {outs : Sig} (hdev : DevOK ctx dev) (hpos : ∀ k, 0 < ctx.dm.sizeOf k)
    (hptr : 0 < ctx.dm.sizeofPointer) (hG : G.length = ctx.globals.length) (hplain : NoCounts G)
    (hnd : (funs.map (·.name)).Nodup)
    (h : QuietChk ctx.dm ctx.tenv funs G dev outs ctx.mainName) : QuietOK ctx funs G outs := by
  obtain ⟨Q, M, hsub, hchk, hq⟩ := h
  have hndQ : (Q.map (·.name)).Nodup := (hsub.map _).nodup hnd
  have hplain' : NoCounts G.lock := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h1, h2, h3, h4, -⟩ := hplain w hw
    refine ⟨h1, h2, h3, h4, fun r e => ?_, (hplain w hw).2.2.2.2.2⟩
    dsimp only at e
    cases ha : w.adr <;> rw [ha] at e <;> cases e
  intro fuel Θ n g fd p args m hg hfd hp hfm hv hn hlim hlen hargs τ hτ
  have hsound := soundAll (ctx := ctx) (funs := Q) (G := G.lock) (dev := dev)
    (outs := { outs := M }) (fun _ _ _ _ _ _ _ _ h => by cases h) hdev hpos hptr
    (by rw [Scope.lock_length]; exact hG) hplain' hchk fuel
  have hfdQ : fd ∈ Q ∧ fd.name = g ∧ plainParams fd = true := by
    obtain ⟨fd', hm, hname, hpl⟩ := hq g hg
    have := find?_of_mem hnd (hsub.subset hm)
    rw [hname, hfd] at this
    cases this
    exact ⟨hm, hname, hpl⟩
  have hnp : ∀ x q U, (x, CType.pointer q U) ∉ fd.params := fun x q U hm => by
    have := List.all_eq_true.1 hfdQ.2.2 _ hm
    simp [isPtr] at this
  have hfindQ : Q.find? (fun f => f.name == g) = some fd := by
    rw [← hfdQ.2.1]; exact find?_of_mem hndQ hfdQ.1
  have hfmQ : FunMem ctx Q m := by
    refine ⟨fun g' fd' h' => hfm.1 g' fd' ?_, hfm.2⟩
    have hname : fd'.name = g' := by simpa using List.find?_some h'
    rw [← hname]
    exact find?_of_mem hnd (hsub.subset (List.mem_of_find?_eq_some h'))
  refine (hsound.call Θ n g fd p args m hfindQ hp hfmQ hv hn hlim hlen (fun e he => ?_)
    (fun a c q U qv kc k y _ _ hma _ => absurd (List.of_mem_zip hma).1 (hnp a q U))
    (fun x q U p hm _ => absurd (List.of_mem_zip hm).1 (hnp x q U)) τ hτ).mono
    fun v m' ⟨h1, h2, _⟩ => ⟨h1.unlock, h2, fun e he hx => ?_⟩
  · have := hargs e he
    unfold ParOK at this ⊢
    split at this
    · obtain ⟨q, U, qv, ht, -⟩ := this
      exact absurd (ht ▸ (List.of_mem_zip he).1) (hnp e.1.1 q U)
    · split
      · rename_i hx
        obtain ⟨⟨q, U, ht, -⟩, -⟩ := chkFun_outs (hchk fd hfdQ.1) e.1.1 e.1.2 (List.of_mem_zip he).1 hx
        exact absurd (ht ▸ (List.of_mem_zip he).1) (hnp e.1.1 q U)
      · exact this
  · have := hargs e he
    unfold ParOK at this
    rw [ite_eq_left hx] at this
    obtain ⟨q, U, qv, ht, -⟩ := this
    exact absurd (ht ▸ (List.of_mem_zip he).1) (hnp e.1.1 q U)

/-! ## The theorem -/

/-- A failure of a program in the safe profile in the checked semantics
is running out of memory, and the call of `main` in the interpreter runs
out of memory too. -/
theorem checked_fault_call {t : safecc.Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {p : Pointer} {dev : Nat → Nat → Bool} (ht : t ∈ safecc.Target.all)
    (hc : check t prog dev = .ok ()) (hdev : ∀ a s, dev a s = true → inDevice pf a s = true)
    (h : startProgram t prog pf = .ok (ctx, m, p)) {n : Nat} {f : Fault}
    (hr : (cChecked ctx).run n (.call mainType (.ptr p) [] [], m) = .error f) :
    f = .outOfMemory ∧ ∃ k, callFun ctx k mainType (.ptr p) [] m = .error .outOfMemory := by
  obtain ⟨tenv, G, outs, hT, hG, hgn, hnd, hall, hquiet, fd, hfind, hty⟩ := check_ok hc
  have hpos' : ∀ k, 0 < t.dataModel.sizeOf k := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> intro k <;> cases k <;> decide
  have hx : t.xlen = 8 * t.dataModel.sizeofPointer := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  have hptr' : 0 < t.dataModel.sizeofPointer := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  obtain ⟨hdm, hte, hmain, hlook, hfm, ⟨Θ, hvars⟩, hlim⟩ := start_good hpos' hptr' hx hT hG hgn hnd h
  rw [← hdm, ← hte] at hvars
  rw [← hdm] at hlim
  have hpos : ∀ k, 0 < ctx.dm.sizeOf k := by rw [hdm]; exact hpos'
  have hptr : 0 < ctx.dm.sizeofPointer := by
    rw [hdm]
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  have hchk : ∀ fd ∈ prog.funs,
      chkFun ctx.dm ctx.tenv prog.funs G dev outs ctx.mainName fd = .ok () := by
    rw [hdm, hte, hmain]; exact hall
  have hdev : DevOK ctx dev := fun a s hd => by rw [(start_place h).2]; exact hdev a s hd
  obtain ⟨hret, hpar⟩ : fd.ret = .int .int ∧ fd.params = [] := by
    have := hty
    simp only [Fun.type, mainType, CType.function.injEq, List.map_eq_nil_iff] at this
    exact ⟨this.1, this.2.1⟩
  obtain ⟨k, ⟨s', m'⟩, hk, hfin, hstep, htrap⟩ := withTraps_error (L := cLTS ctx)
    (trap := cTrap ctx) (fun s f t ht => by
      obtain ⟨s, m⟩ := s
      cases s with
      | retRv v c =>
        cases c with
        | nil => cases ht
        | cons fr c =>
          have ht' : (if frameTraps ctx.dm v fr then some (safecc.Compiler.cTrapped m) else none)
            = some t := ht
          split at ht'
          · cases ht'; exact ⟨_, rfl⟩
          · cases ht'
      | _ => cases ht) n _ f hr
  have hm := machine_of_lts k _ _ _ _ hk
  have hstep : Machine.step ctx s' m' = .error f := hstep
  have hplain := globVars_noCounts (globScope_ok hG).1
  have hQ : QuietOK ctx prog.funs G outs := quietOK_of hdev hpos hptr hvars.length hplain hnd
    (by rw [hdm, hte, hmain]; exact hquiet)
  have hsound := (soundAll hQ hdev hpos hptr hvars.length hplain hchk (k + 2)).call Θ m.allocs.length
    prog.main fd p [] m hfind
    hlook hfm hvars (Nat.le_refl _) hlim (by rw [hpar]; rfl)
    (by intro e he; rw [List.zip_nil_right] at he; cases he)
    (by intro a c q U qv kc k y hc hU hma; rw [List.zip_nil_right] at hma; cases hma)
    (by intro x q U qv hm; rw [List.zip_nil_right] at hm; cases hm)
    (.int .int) (by rw [hret]; rfl)
  rw [hty] at hsound
  have hsim := (Machine.simAll (ctx := ctx) (k + 2)).call mainType (.ptr p) [] [] m
  cases hF : s'.isFinal with
  | true =>
    obtain ⟨v, rfl⟩ := Machine.State.isFinal_iff.mp hF
    rcases hcall : callFun ctx (k + 2) mainType (.ptr p) [] m with e | ⟨v', m''⟩
    · by_cases he : e = .outOfFuel
      · subst he
        obtain ⟨n', s1, m1, hn', hr', hs'⟩ := hsim.2.2 hcall
        exact (Machine.run_ended_longer hr' hs' (by omega) (Or.inl ⟨_, m', rfl, hm⟩)).elim
      · obtain ⟨g, rfl⟩ := Stop.eq_toStop e he
        obtain ⟨n', hn'⟩ := hsim.2.1 g hcall
        exact (Machine.run_final_error rfl hm hn').elim
    · obtain ⟨n', hn'⟩ := hsim.1 v' m'' hcall
      obtain ⟨he, -⟩ := Machine.run_final_unique rfl rfl hm hn'
      cases he
      rw [hcall] at hsound
      obtain ⟨x, rfl⟩ := hsound.1.elim_int
      cases hfin
  | false =>
    have hrun : Machine.run ctx (k + 1) (.call mainType (.ptr p) [] []) m = .error f := by
      rw [Machine.run_add_ok ctx hm]
      exact Machine.run_step_error ctx hF hstep 0
    rcases hcall : callFun ctx (k + 2) mainType (.ptr p) [] m with e | ⟨v', m''⟩
    · by_cases he : e = .outOfFuel
      · subst he
        obtain ⟨n', s1, m1, hn', hr', hs'⟩ := hsim.2.2 hcall
        exact (Machine.run_ended_longer hr' hs' (by omega) (Or.inr ⟨f, hrun⟩)).elim
      · obtain ⟨g, rfl⟩ := Stop.eq_toStop e he
        obtain ⟨n', hn'⟩ := hsim.2.1 g hcall
        have := Machine.run_error_unique hrun hn'
        subst this
        rw [hcall] at hsound
        have hb : BenignS f.toStop := hsound
        cases f with
        | outOfMemory => exact ⟨rfl, k + 2, hcall⟩
        | stuck msg => exact hb.elim
        | ub u =>
          have htr := step_traps hstep hb
          cases s' with
          | retRv v c =>
            cases c with
            | nil => cases hF
            | cons fr c =>
              have ht' : (if frameTraps ctx.dm v fr then some (safecc.Compiler.cTrapped m')
                else none) = none := htrap
              rw [show frameTraps ctx.dm v fr = true from htr] at ht'
              cases ht'
          | _ => exact htr.elim
    · obtain ⟨n', hn'⟩ := hsim.1 v' m'' hcall
      exact (Machine.run_final_error rfl hn' hrun).elim

/-- A program in the safe profile, for accesses to device registers that
the platform `pf` has (`dev`: every access it allows, `inDevice` allows;
`inDevice pf` itself, or none), fails in the checked semantics only by
running out of memory (§5.2.4.1): the room for its objects, or for the
frames of its calls. No behaviour of it is undefined, except that of an
arithmetic operator (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4),
where the checked semantics ends the program with the status
`trapStatus`. -/
theorem checked_fault {t : safecc.Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {p : Pointer} {dev : Nat → Nat → Bool} (ht : t ∈ safecc.Target.all)
    (hc : check t prog dev = .ok ()) (hdev : ∀ a s, dev a s = true → inDevice pf a s = true)
    (h : startProgram t prog pf = .ok (ctx, m, p)) {n : Nat} {f : Fault}
    (hr : (cChecked ctx).run n (.call mainType (.ptr p) [] [], m) = .error f) :
    f = .outOfMemory :=
  (checked_fault_call ht hc hdev h hr).1

/-- A program in the safe profile that does not run out of memory does not
fail in the checked semantics. -/
theorem checked_safe {t : safecc.Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {p : Pointer} {dev : Nat → Nat → Bool} (ht : t ∈ safecc.Target.all)
    (hc : check t prog dev = .ok ()) (hdev : ∀ a s, dev a s = true → inDevice pf a s = true)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hroom : ∀ n, (cChecked ctx).run n (.call mainType (.ptr p) [] [], m) ≠ .error .outOfMemory) :
    (cChecked ctx).Safe (.call mainType (.ptr p) [] [], m) := by
  intro n f hr
  have := checked_fault ht hc hdev h hr
  subst this
  exact hroom n hr

open safecc.Compiler in
/-- **The safe profile, from C to the executable.** Let the check accept
the program for accesses to device registers that the executable's
platform has (`check`, `dev`, `inDevice`), and let its execution in the checked semantics not
run out of memory (§5.2.4.1). Then the conclusion of
`compileChecked_correct` holds with no assumption on the behaviour of the
program: the machine running the executable of `compileChecked` does not
fail; it calls `exit` exactly when the C program terminates in the checked
semantics, with its exit status, which is `trapStatus` after a trap, and
its accesses to devices as the trace; it runs forever exactly when the C
program does; and its traces are the prefixes of the C program's device
events. -/
theorem compileSafe_correct {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    {dev : Nat → Nat → Bool} (ht : t ∈ safecc.Target.all) (hchk : check t prog dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hroom : ∀ n, (cChecked ctx).run n (.call mainType (.ptr p) [] [], m) ≠ .error .outOfMemory)
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cChecked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cChecked ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) :=
  compileChecked_correct ht hc h (checked_safe ht (pf := Stk.stackPlatform o.pf o.top) hchk hdev h hroom)
    hp hs

open safecc.Compiler in
/-- The devices of the layout are those of the executable's platform: a
check for the layout's devices (`inDevice` of `Layout.platform`, as the
driver makes it) gives the hypothesis on `dev` of `compileSafe_correct`
and `compileBounded_correct`. -/
theorem compileChecked_inDevice {t : safecc.Target} {prog : Program} {ly : Layout}
    {o : Compiled} (hc : compileChecked t prog ly = .ok o) (fr : Ident → Nat) (a s : Nat)
    (h : inDevice (ly.platform fr) a s = true) : inDevice o.pf a s = true := by
  obtain ⟨hd, ha, -⟩ := compileCfg_platform hc
  simpa [inDevice, hd, ha, Layout.platform] using h

/-! ## The bound on memory -/

/-- What the program takes at most, from the call of `main` on: bytes of
objects with automatic storage duration below the stack pointer, and
bytes of frames (`needOf`, after as many rounds as the program has
functions). There is none if a function is called through an expression
other than its name, or if the functions call each other in a cycle
(§6.5.2.2p11). -/
def memNeed (ctx : Ctx Stmt) (prog : Program) : Option (Nat × Nat) :=
  needOf ctx.dm ctx.tenv ctx.platform.frame prog.funs prog.funs.length prog.main

/-- Whether the memory at start-up has room for the need `n` (`Room`),
with the stack below `top`. -/
def hasRoom (top : Nat) (ctx : Ctx Stmt) (m : Mem) (n : Nat × Nat) : Bool :=
  decide (top ≤ m.limit ∧ max 4096 m.floor + n.1 ≤ Placement.sp top m.slots ∧
    m.frames + n.2 ≤ ctx.platform.frameRoom)

open safecc.Compiler in
/-- The bound on the memory the program takes (`memNeed`), if it has one
that the platform `pf` has room for, with the stack below `top`
(§5.2.4.1): bytes of objects with automatic storage duration, and bytes
of frames. Otherwise, why not. -/
def memBound (t : safecc.Target) (prog : Program) (pf : Platform) (top : Nat) :
    Except String (Nat × Nat) :=
  match startProgram t prog (Stk.stackPlatform pf top) with
  | .ok (ctx, m, _) =>
    match memNeed ctx prog with
    | some n =>
      if hasRoom top ctx m n then .ok n
      else .error s!"the program takes up to {n.1} bytes of automatic objects and {n.2} bytes of frames, more than there is room for"
    | none => .error "a function is called through a pointer, or functions call each other in a cycle"
  | .error _ => .error "the program does not start"

/-- Whether the program has a bound on the memory it takes that the
platform `pf` has room for, with the stack below `top` (`memBound`). -/
def bounded (t : safecc.Target) (prog : Program) (pf : Platform) (top : Nat) : Bool :=
  match memBound t prog pf top with
  | .ok _ => true
  | .error _ => false

open safecc.Compiler in
/-- **A program in the safe profile within its bound does not run out of
memory** in the checked semantics. -/
theorem checked_room {t : safecc.Target} {prog : Program} {pf : Platform} {top : Nat}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    {dev : Nat → Nat → Bool} (hc : check t prog dev = .ok ()) (hdev : ∀ a s, dev a s = true → inDevice pf a s = true)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hb : bounded t prog pf top = true) (n : Nat) :
    (cChecked ctx).run n (.call mainType (.ptr p) [] [], m) ≠ .error .outOfMemory := by
  intro hr
  obtain ⟨-, k, hcall⟩ := checked_fault_call ht (pf := Stk.stackPlatform pf top) hc hdev h hr
  obtain ⟨tenv, G, -, hT, hG, hgn, hnd, -, -, -, -, -⟩ := check_ok hc
  have hpos' : ∀ k, 0 < t.dataModel.sizeOf k := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> intro k <;> cases k <;> decide
  have hx : t.xlen = 8 * t.dataModel.sizeofPointer := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  have hptr' : 0 < t.dataModel.sizeofPointer := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  obtain ⟨-, -, -, hlook, hfm, -, -⟩ := start_good hpos' hptr' hx hT hG hgn hnd h
  obtain ⟨hplace, hpf⟩ := start_place h
  have htab : FunTable ctx prog.funs := fun g fd hfind => by
    obtain ⟨q, id, a, h1, h2, h3, -⟩ := hfm.1 g fd hfind
    exact ⟨q, id, h1, h2, h3⟩
  unfold bounded memBound at hb
  rw [h] at hb
  dsimp only at hb
  cases hnd' : memNeed ctx prog with
  | none => rw [hnd'] at hb; cases hb
  | some nd =>
    rw [hnd'] at hb
    dsimp only at hb
    by_cases hfit : hasRoom top ctx m nd = true
    · simp only [hasRoom, decide_eq_true_eq] at hfit
      have hroom : Room top ctx.platform.frameRoom m nd := ⟨⟨_, hplace⟩, hfit.1, hfit.2.1, hfit.2.2⟩
      have := (fineAll (top := top) htab k).call prog.funs.length prog.main p mainType [] nd hlook
        ⟨nd, hnd', Nat.le_refl _, Nat.le_refl _⟩ m hroom
      rw [hcall] at this
      exact this rfl
    · simp only [hfit] at hb
      cases hb

open safecc.Compiler in
/-- **The safe profile within its bound, from C to the executable.** Let
the check accept the program for accesses to device registers that the
executable's platform has (`check`, `dev`, `inDevice`), and let the program have a bound
on its memory that the layout has room for (`bounded`). Then the
conclusion of `compileChecked_correct` holds with no assumption on the
behaviour of the program at all: the machine running the executable of
`compileChecked` does not fail; it calls `exit` exactly when the C
program terminates in the checked semantics, with its exit status, which
is `trapStatus` after a trap, and its accesses to devices as the trace;
it runs forever exactly when the C program does; and its traces are the
prefixes of the C program's device events. -/
theorem compileBounded_correct {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    {dev : Nat → Nat → Bool} (ht : t ∈ safecc.Target.all) (hchk : check t prog dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t prog o.pf o.top = true)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cChecked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cChecked ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) :=
  compileSafe_correct ht hchk hdev hc h (checked_room ht hchk hdev h hb) hp hs

end safecc.Safe
