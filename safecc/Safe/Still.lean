-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Idle
import safecc.Safe.Move

/-!
# The safe profile: expressions without side effects

An argument `n - i` of a call says how many elements are left from the argument `a + i`
on, if the two are evaluated with the same values of `n` and `i`. The check takes them so
where no argument has a side effect (`still`, §5.1.2.3p2): then the arguments are
evaluated in one memory (`still_mem`), and the integer objects that the pointers that move
are related to are counts for that long (`Scope.still`, `Good.still`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

section

variable [PtrInv] {ctx : Ctx Stmt}

omit [PtrInv] in
/-- The value of an expression of integer form is no pointer. -/
theorem intForm_ok {env : Env} {e : Expr} (h : intForm e = true) {fuel : Nat} {m m' : Mem} {v : Value}
    (he : evalRv ctx env fuel e m = .ok (v, m')) : ∀ p, v ≠ .ptr p := by
  have fin : ∀ {x : Act Value} {m : Mem}, NoPtr x → act x m = .ok (v, m') → ∀ p, v ≠ .ptr p :=
    fun hx h => hx.run _ _ _ (act_ok h)
  cases fuel with
  | zero => cases he
  | succ F =>
  unfold intForm at h
  split at h
  · exact fin (by unfold constVal; noptr) he
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨hk, -⟩ := loadVal_int_inv (act_ok h2)
    rcases hk with ⟨y, rfl⟩ | ⟨y, t, rfl⟩ <;> simp
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    exact fin (by unfold unopVal; noptr) h2
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    exact fin (by unfold lnotVal intVal; noptr) h2
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨p, m2, -, h3⟩ := M_bind_ok h2
    obtain ⟨p, m3, -, h4⟩ := M_bind_ok h3
    exact fin (by unfold binopVal; noptr) h4
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨p, m2, -, h3⟩ := M_bind_ok h2
    obtain ⟨p, m3, -, h4⟩ := M_bind_ok h3
    exact fin (by unfold cmpVal; noptr) h4
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨p, m2, -, h3⟩ := M_bind_ok h2
    obtain ⟨p, m3, -, h4⟩ := M_bind_ok h3
    exact fin (by unfold ptrCmpVal intVal; noptr) h4
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨p, m2, -, h3⟩ := M_bind_ok h2
    obtain ⟨p, m3, -, h4⟩ := M_bind_ok h3
    exact fin (by unfold ptrDiffVal; noptr) h4
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    exact fin (noPtr_castVal _ _) h2
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨b, m2, -, h3⟩ := M_bind_ok h2
    cases b with
    | true =>
      obtain ⟨p, m3, -, h4⟩ := M_bind_ok h3
      exact fin (by unfold truthVal intVal; noptr) h4
    | false => cases h3; simp [intVal]
  · obtain ⟨p, m1, -, h2⟩ := M_bind_ok he
    obtain ⟨b, m2, -, h3⟩ := M_bind_ok h2
    cases b with
    | false =>
      obtain ⟨p, m3, -, h4⟩ := M_bind_ok h3
      exact fin (by unfold truthVal intVal; noptr) h4
    | true => cases h3; simp [intVal]
  · cases h

omit [PtrInv] in
theorem still_mem {env : Env} : ∀ (fuel : Nat) (e : Expr), still e = true →
    IdleM (evalRv ctx env fuel e) ∧ IdleM (evalLv ctx env fuel e) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ => ⟨idleM_fuel, idleM_fuel⟩
  | succ F ih =>
    intro e h
    have two : ∀ {a b : Expr} {α : Type} {f : Value → Act α} {g : α → Value → Act Value},
        still a = true → still b = true → (∀ v, Idle (f v)) → (∀ x v, Idle (g x v)) →
        IdleM (evalRv ctx env F a >>= fun v1 => act (f v1) >>= fun x => evalRv ctx env F b >>= fun v2 => act (g x v2)) :=
      fun ha hb hf hg => idleM_bind (ih _ ha).1 fun v => idleM_bind (idleM_act (hf v)) fun x =>
        idleM_bind (ih _ hb).1 fun w => idleM_act (hg x w)
    have nolv : ∀ msg, IdleM (act (stuck msg : Act Pointer)) := fun _ => idleM_act (idle_stuck _)
    unfold still at h
    split at h
    · exact ⟨idleM_act (idle_constVal _ _), nolv _⟩
    · exact ⟨idleM_pure _, nolv _⟩
    · exact ⟨idleM_act (idle_funcVal _), nolv _⟩
    · exact ⟨idleM_act (idle_stuck _), idleM_act (idle_lookupVar _ _)⟩
    · exact ⟨idleM_act (idle_stuck _), idleM_bind (ih _ h).1 fun _ => idleM_act (idle_asPtr _)⟩
    · exact ⟨idleM_act (idle_stuck _), idleM_bind (ih _ h).2 fun _ => idleM_act (idle_memberPtr _ _ _ _)⟩
    · exact ⟨idleM_bind (ih _ h).2 fun _ => idleM_act (idle_loadVal _ _), nolv _⟩
    · exact ⟨idleM_bind (ih _ h).2 fun _ => idleM_pure _, nolv _⟩
    · exact ⟨idleM_bind (ih _ h).2 fun _ => idleM_pure _, nolv _⟩
    · exact ⟨idleM_bind (ih _ h).1 fun _ => idleM_act (idle_unopVal _ _ _), nolv _⟩
    · exact ⟨idleM_bind (ih _ h).1 fun _ => idleM_act (idle_lnotVal _), nolv _⟩
    · cases h
    · rename_i s k e
      rw [Bool.and_eq_true] at h
      refine ⟨⟨fun m v m' he => ?_⟩, nolv _⟩
      obtain ⟨w, m1, h1, h2⟩ := M_bind_ok he
      exact ((idle_castVal _ _ (.inl (intForm_ok h.2 h1))).run _ _ _ (act_ok h2)).trans ((ih _ h.1).1.run _ _ _ h1)
    · rename_i s t e hs ht
      exact ⟨idleM_bind (ih _ h).1 fun _ => idleM_act (idle_castVal _ _ (.inr fun k e => ht k e)), nolv _⟩
    all_goals try simp only [Bool.and_eq_true] at h
    · exact ⟨two h.1 h.2 (idle_asIntOf _) fun _ _ => idle_binopVal _ _ _ _, nolv _⟩
    · exact ⟨two h.1 h.2 (idle_asIntOf _) fun _ _ => idle_cmpVal _ _ _ _, nolv _⟩
    · exact ⟨two h.1 h.2 idle_asPtr fun _ _ => idle_ptrCmpVal _ _ _, nolv _⟩
    · exact ⟨two h.1 h.2 idle_asPtr fun _ _ => idle_ptrAddVal _ _ _, nolv _⟩
    · exact ⟨two h.1 h.2 idle_asPtr fun _ _ => idle_ptrDiffVal _ _ _, nolv _⟩
    · refine ⟨idleM_bind (ih _ h.1).1 fun _ => idleM_bind (idleM_act (idle_truth _)) fun b => ?_, nolv _⟩
      cases b
      · exact idleM_pure _
      · exact idleM_bind (ih _ h.2).1 fun _ => idleM_act (idle_truthVal _)
    · refine ⟨idleM_bind (ih _ h.1).1 fun _ => idleM_bind (idleM_act (idle_truth _)) fun b => ?_, nolv _⟩
      cases b
      · exact idleM_bind (ih _ h.2).1 fun _ => idleM_act (idle_truthVal _)
      · exact idleM_pure _
    · exact ⟨idleM_bind (ih _ h.1).1 fun _ => (ih _ h.2).1, nolv _⟩
    · refine ⟨idleM_bind (ih _ h.1.1).1 fun _ => idleM_bind (idleM_act (idle_truth _)) fun b => ?_, nolv _⟩
      cases b
      · exact (ih _ h.2).1
      · exact (ih _ h.1.2).1
    · cases h

omit [PtrInv] in
theorem still_args {env : Env} : ∀ (es : List Expr) (fuel : Nat), es.all still = true →
    IdleM (evalArgs ctx env fuel es)
  | _, 0, _ => idleM_fuel
  | [], _ + 1, _ => idleM_pure _
  | e :: es, F + 1, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact idleM_bind (still_mem F e h.1).1 fun _ => idleM_bind (still_args es F h.2) fun _ => idleM_pure _

/-! ## The scope and the typing of one evaluation -/

variable {Θ : Typing} {N : Nat} {funs : List FunDef}

omit [PtrInv] in
theorem Var.stills_spec {Γ : Scope} {v : Var} (h : v.stills Γ = true) :
    v.hidden = true ∧ v.ro = false ∧ v.init = true ∧ v.val = none ∧ v.adr = none ∧ v.name ≠ movName ∧
      (Γ.filter fun w => w.name == v.name).length = 1 ∧
      ∀ w ∈ Γ, w.cnt ≠ some v.name ∧ ∀ x k c b e, Fact.base x k c b e ∈ w.facts → c ≠ v.name := by
  simp only [Var.stills, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun w hw => ?_⟩
  have := List.all_eq_true.1 h8 w hw
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  refine ⟨this.1, fun x k c b e hf => ?_⟩
  have := List.all_eq_true.1 this.2 _ hf
  simpa using this

omit [PtrInv] in
/-- Its name is not that of a constant (`szOf`). -/
theorem Var.stills_sz {Γ : Scope} {v : Var} (h : v.stills Γ = true) : szOf v.name = none := by
  simp only [Var.stills, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.1.2

omit [PtrInv] in
/-- The entry of a name that only one entry has. -/
theorem Scope.pos_unique {x : Ident} : ∀ {Γ : Scope} {j : Nat} {v : Var}, (Γ.filter fun w => w.name == x).length = 1 →
    Γ.reverse[j]? = some v → v.name = x → v.adr = none → Γ.pos x = some j ∧ Γ.find x = some v
  | [], _, _, h, _, _, _ => by simp at h
  | w :: Γ, j, v, h, hj, hn, ha => by
    rw [List.reverse_cons] at hj
    by_cases hw : (w.name == x) = true
    · simp only [List.filter_cons, hw, ↓reduceIte, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at h
      by_cases hlt : j < Γ.length
      · rw [List.getElem?_append_left (by simpa using hlt)] at hj
        have hm := List.mem_reverse.1 (List.mem_of_getElem? hj)
        have := List.filter_eq_nil_iff.1 h v hm
        simp [hn] at this
      · rw [List.getElem?_append_right (by simpa using hlt)] at hj
        simp only [List.length_reverse] at hj
        cases e : j - Γ.length with
        | succ k => rw [e] at hj; simp at hj
        | zero =>
          rw [e] at hj
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          have : j = Γ.length := by omega
          subst this
          simp [Scope.pos, Scope.find, hw, ha]
    · simp only [List.filter_cons, hw, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : j < Γ.length
      · rw [List.getElem?_append_left (by simpa using hlt)] at hj
        obtain ⟨h1, h2⟩ := Scope.pos_unique h hj hn ha
        simp [Scope.pos, Scope.find, hw, h1, h2]
      · rw [List.getElem?_append_right (by simpa using hlt)] at hj
        simp only [List.length_reverse] at hj
        cases e : j - Γ.length with
        | succ k => rw [e] at hj; simp at hj
        | zero =>
          rw [e] at hj
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          simp [hn] at hw

/-- The allocations of the integer objects that are counts for one evaluation. -/
def StillAt (Γ : Scope) (env : Env) (i : AllocId) : Prop :=
  ∃ (j : Nat) (v : Var) (x : Ident) (p : Pointer), Γ.reverse[j]? = some v ∧ v.stills Γ = true ∧
    env.reverse[j]? = some (x, p) ∧ p.prov = .alloc i

/-- The value `x` has, if it is one of these. -/
def StillVal (dm : DataModel) (m : Mem) (Γ : Scope) (env : Env) (x : Ident) (K : Int) : Prop :=
  ∃ (j : Nat) (v : Var) (id : AllocId) (p : Pointer), Γ.reverse[j]? = some v ∧ v.stills Γ = true ∧ v.name = x ∧
    env.reverse[j]? = some (x, p) ∧ p.prov = .alloc id ∧ Fixed dm m v.kind K id

open Classical in
/-- The typing in which these objects are counts, with the values they have. -/
noncomputable def Typing.still (Θ : Typing) (dm : DataModel) (m : Mem) (Γ : Scope) (env : Env) : Typing :=
  { Θ with
    ty := fun i => if StillAt Γ env i then .void else Θ i
    cnt0 := fun x => if h : ∃ K, StillVal dm m Γ env x K then h.choose else Θ.cnt0 x }

section

variable {m : Mem} {Γ : Scope} {env : Env}

omit [PtrInv] in
theorem Typing.still_eq {i : AllocId} (h : ¬ StillAt Γ env i) : Θ.still ctx.dm m Γ env i = Θ i := ite_eq_right h

omit [PtrInv] in
theorem Typing.still_void {i : AllocId} (h : StillAt Γ env i) : Θ.still ctx.dm m Γ env i = .void := ite_eq_left h

theorem Vars.name_at (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) : ∀ {j : Nat} {v : Var} {x : Ident} {p : Pointer},
    Γ.reverse[j]? = some v → env.reverse[j]? = some (x, p) → v.name = x := by
  induction Γ generalizing env with
  | nil => intro j v x p h; simp at h
  | cons w Γ ih =>
    intro j v x p h1 h2
    cases env with
    | nil => exact hv.elim
    | cons e env =>
      obtain ⟨y, q⟩ := e
      obtain ⟨hy, -, ht⟩ := hv
      have hlen := Vars.len ht
      rw [List.reverse_cons] at h1 h2
      by_cases hj : j < Γ.length
      · rw [List.getElem?_append_left (by simpa using hj)] at h1
        rw [List.getElem?_append_left (by simpa [← hlen] using hj)] at h2
        exact ih ht h1 h2
      · rw [List.getElem?_append_right (by simpa using hj)] at h1
        rw [List.getElem?_append_right (by simpa [← hlen] using hj)] at h2
        simp only [List.length_reverse, ← hlen] at h1 h2
        cases e : j - Γ.length with
        | zero => rw [e] at h1 h2; simp at h1 h2; rw [← h1, ← h2.1, hy]
        | succ k => rw [e] at h1; simp at h1

/-- Such an object is an integer object that no pointer points to (`trkTy`). -/
theorem StillAt.ty (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) {i : AllocId} (h : StillAt Γ env i) : Θ i = trkTy := by
  obtain ⟨j, v, x, p, h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, -, -, g5, -⟩ := Var.stills_spec h2
  obtain ⟨id, he⟩ := hv.ent_at h1 h3
  have : id = i := by have := he.prov; rw [h4] at this; cases this; rfl
  subst this
  have hs := he.slot g5
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [Var.hidden_agg g1] at e; cases e
  rw [((Slot.obj_iffx hnp).1 hs).1.1, Var.gty_trk g1 g2]

theorem still_agree (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) :
    Agree ctx.dm ctx.tenv Θ (Θ.still ctx.dm m Γ env) N m := fun i _ => by
  by_cases h : StillAt Γ env i
  · refine .inr fun b ro p hh => ?_
    have := hh.ok
    rw [h.ty hv, okType_trkTy] at this
    cases this
  · exact .inl (Typing.still_eq h)

theorem still_agree' : Agree ctx.dm ctx.tenv (Θ.still ctx.dm m Γ env) Θ N m := fun i _ => by
  by_cases h : StillAt Γ env i
  · refine .inr fun b ro p hh => ?_
    have := hh.ok
    rw [Typing.still_void h, okType_void] at this
    cases this
  · exact .inl (Typing.still_eq h).symm

omit [PtrInv] in
theorem still_cnt {x : Ident} (h : ∀ v ∈ Γ, v.stills Γ = true → v.name ≠ x) :
    (Θ.still ctx.dm m Γ env).cnt x = Θ.cnt x := by
  unfold Typing.cnt
  split
  · rfl
  refine dite_eq_right ?_
  rintro ⟨K, j, v, id, p, h1, h2, h3, -⟩
  exact h v (List.mem_reverse.1 (List.mem_of_getElem? h1)) h2 h3

omit [PtrInv] in
theorem still_val {j : Nat} {v : Var} {x : Ident} {id : AllocId} {p : Pointer} {K : Int}
    (h1 : Γ.reverse[j]? = some v) (h2 : v.stills Γ = true) (h3 : v.name = x)
    (h4 : env.reverse[j]? = some (x, p)) (h5 : p.prov = .alloc id) (h6 : Fixed ctx.dm m v.kind K id) :
    (Θ.still ctx.dm m Γ env).cnt x = K := by
  have h : ∃ K, StillVal ctx.dm m Γ env x K := ⟨K, j, v, id, p, h1, h2, h3, h4, h5, h6⟩
  have e : (Θ.still ctx.dm m Γ env).cnt x = h.choose := by
    unfold Typing.cnt
    have hz : szOf x = none := h3 ▸ Var.stills_sz h2
    simp only [hz]
    exact dite_eq_left h
  rw [e]
  obtain ⟨j', v', id', p', g1, g2, g3, g4, g5, g6⟩ := h.choose_spec
  subst h3
  obtain ⟨-, -, -, -, a5, -, a7, -⟩ := Var.stills_spec h2
  obtain ⟨-, -, -, -, b5, -⟩ := Var.stills_spec g2
  have c1 := (Scope.pos_unique a7 h1 rfl a5).1
  have c2 := (Scope.pos_unique a7 g1 g3 b5).1
  rw [c1] at c2; cases c2
  rw [h1] at g1; cases g1
  rw [h4] at g4; cases g4
  rw [h5] at g5; cases g5
  exact Fixed.unique g6 h6

/-- A scope whose entries `f` changes, but for their names. -/
theorem Vars.map_ent {Θ' : Typing} {f : Var → Var} (hn : ∀ v, (f v).name = v.name)
    (ha : ∀ v, (f v).init = v.init ∧ (f v).out = v.out ∧ (f v).tgt = v.tgt ∧ (f v).agg = v.agg) :
    ∀ {Γ : Scope} {env : Env}, Vars ctx.dm ctx.tenv Θ N m Γ env →
      (∀ (j : Nat) (v : Var) (x : Ident) (p : Pointer) (id : AllocId), Γ.reverse[j]? = some v → env.reverse[j]? = some (x, p) → Ent ctx.dm ctx.tenv Θ N m v id p →
        Ent ctx.dm ctx.tenv Θ' N m (f v) id p) → Vars ctx.dm ctx.tenv Θ' N m (Γ.map f) env
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | v :: Γ, (x, p) :: env, h, he => by
    obtain ⟨hx, ⟨id, hh, hid, hat⟩, ht⟩ := h
    have hlen := Vars.len ht
    refine ⟨(hn v).trans hx, ⟨id, he Γ.length v x p id ?_ ?_ hh, hid, fun hi ho y k htg => ?_⟩,
      Vars.map_ent hn ha ht fun j w y q i h1 h2 => he j w y q i ?_ ?_⟩
    · rw [List.reverse_cons, List.getElem?_append_right (by simp)]; simp
    · rw [List.reverse_cons, hlen, List.getElem?_append_right (by simp)]; simp
    · obtain ⟨a1, a2, a3, a4⟩ := ha v
      rw [a1] at hi; rw [a2] at ho; rw [a3] at htg; rw [a4]
      exact hat hi ho y k htg
    · have := (List.getElem?_eq_some_iff.1 h1).1
      rw [List.reverse_cons, List.getElem?_append_left this]; exact h1
    · have := (List.getElem?_eq_some_iff.1 h2).1
      rw [List.reverse_cons, List.getElem?_append_left this]; exact h2

theorem Vars.still (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) :
    Vars ctx.dm ctx.tenv (Θ.still ctx.dm m Γ env) N m Γ.still env := by
  refine hv.map_ent (fun v => by split <;> rfl) (fun v => by split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    fun j v x p id h1 h2 he => ?_
  have hnm := hv.name_at h1 h2
  have hmem := List.mem_reverse.1 (List.mem_of_getElem? h1)
  split
  · rename_i hs
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := Var.stills_spec hs
    have hl := Var.hidden_agg g1
    have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
    have hsl := he.slot g5
    obtain ⟨⟨h3, h4⟩, h5⟩ := (Slot.obj_iffx hnp).1 hsl
    have hat : StillAt Γ env id := ⟨j, v, x, p, h1, hs, h2, he.prov⟩
    have hR := hsl.toR hl
    rw [g3] at hR
    obtain ⟨a, h6, -, -, -, -, -, -, h7⟩ := hR
    obtain ⟨K, h8⟩ := h7 rfl
    have hfx : Fixed ctx.dm m v.kind K id := ⟨a, h6, h8⟩
    have hfr : ({ v with ro := true } : Var).frozen = true := by
      simp only [Var.hidden, Bool.and_eq_true] at g1
      simp [Var.frozen, g1.1, hl]
    refine .of_slot (v := { v with ro := true }) ((Slot.obj_iffx (v := { v with ro := true }) hnp).2
      ⟨⟨(Typing.still_void hat).trans (Var.gty_frozen hfr).symm, h4.toR⟩, fun _ => ?_, ?_⟩) g5
    · rw [show (({ v with ro := true } : Var).val) = none from g4, Option.getD_none]
      show Fixed ctx.dm m v.kind ((Θ.still ctx.dm m Γ env).cnt v.name) id
      rw [still_val h1 hs rfl (by rw [hnm]; exact h2) he.prov hfx]
      exact hfx
    · exact ⟨fun _ q U _ _ e => absurd e (hnp q U), fun q U _ e => absurd e (hnp q U), fun q U e => absurd e (hnp q U),
        fun q U _ e => absurd e (hnp q U), fun q U _ e => absurd e (hnp q U)⟩
  · rename_i hs
    have hat : ¬ StillAt Γ env id := by
      rintro ⟨j', v', x', p', g1, g2, g3, g4⟩
      obtain rfl := hv.ids_inj g3 h2 g4 he.prov
      rw [h1] at g1; cases g1
      exact hs g2
    have hag := still_agree (ctx := ctx) hv
    cases ha : v.adr with
    | some r =>
      refine .of_adr (he.adr_agg ha) ?_ ha
      have h' := he.adr ha
      cases r with
      | free => exact ⟨h'.1, (Typing.still_eq hat).trans h'.2⟩
      | held r => exact ⟨h'.1, (Typing.still_eq hat).trans h'.2.1, h'.2.2⟩
      | far U ro => exact ⟨h'.1, (Typing.still_eq hat).trans h'.2.1, h'.2.2⟩
      | lock => exact ⟨h'.1, (Typing.still_eq hat).trans h'.2⟩
    | none =>
      have hsl := he.slot ha
      have hx := hsl.extra
      refine .of_slot (hsl.retype_with (Typing.still_eq hat) hag ⟨fun hf => ?_, fun c q U hm hc hl hi => ?_,
        fun q U ho hl => ⟨(hx.2.2.1 q U ho hl).1, (hx.2.2.1 q U ho hl).2.agree hag rfl⟩, hx.2.2.2.1, hx.2.2.2.2.1,
        hx.2.2.2.2.2⟩) ha
      · rw [still_cnt fun w hw hws hwn => ?_]
        · exact hx.1 hf
        · -- the other object of the name
          obtain ⟨-, -, -, -, g5, -, g7, -⟩ := Var.stills_spec hws
          obtain ⟨j', h3⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hw)
          have c1 := (Scope.pos_unique g7 h3 rfl g5).2
          have c2 := (Scope.pos_unique g7 h1 hwn.symm ha).2
          rw [c1] at c2; cases c2
          exact hs hws
      · obtain ⟨h3, h4⟩ := hx.2.1 c q U hm hc hl hi
        rw [still_cnt fun w hw hws hwn => ?_]
        · exact ⟨h3.agree hag, h4⟩
        · obtain ⟨-, -, -, -, -, -, -, g8⟩ := Var.stills_spec hws
          exact (g8 v hmem).1 (by rw [hc, hwn])

theorem MvsOK.still (hv : Vars ctx.dm ctx.tenv Θ N m Γ env) (h : MvsOK ctx.dm ctx.tenv Θ N m Γ env) :
    MvsOK ctx.dm ctx.tenv (Θ.still ctx.dm m Γ env) N m Γ.still env := by
  have hat : ∀ {j : Nat} {w : Var}, Γ.still.reverse[j]? = some w → ∃ v, Γ.reverse[j]? = some v ∧ w.agg = v.agg ∧
      w.mv = v.mv ∧ w.hidden = v.hidden ∧ w.init = v.init := by
    intro j w hw
    rw [Scope.still, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at hw
    obtain ⟨v, h1, rfl⟩ := hw
    refine ⟨v, h1, ?_⟩
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hag := still_agree (ctx := ctx) hv
  have hty : ∀ {i}, Θ i ≠ trkTy → Θ.still ctx.dm m Γ env i = Θ i := fun h => Typing.still_eq fun e => h (e.ty hv)
  have hint : ∀ {k x t v}, IntAt ctx.dm ctx.tenv Θ m env k x t v →
      IntAt ctx.dm ctx.tenv (Θ.still ctx.dm m Γ env) m env k x t v := fun ⟨p, id, h1, h2, h3, h4⟩ => by
    refine ⟨p, id, h1, h2, ?_, h4⟩
    by_cases e : StillAt Γ env id
    · rw [Typing.still_void e]; exact ⟨okType_void, by intro e; cases e⟩
    · rw [Typing.still_eq e]; exact h3
  refine ⟨fun j w x p id hw hp hh => ?_, fun j w hw hm => ?_, fun j w x p fs hw hp hm hi => ?_⟩
  · obtain ⟨v, h1, -, h3, h4, -⟩ := hat hw
    exact h.own j v x p id h1 hp (by rw [← h3, ← h4]; exact hh)
  · obtain ⟨v, h1, h2, h3, -⟩ := hat hw
    rw [h2]; exact h.ptr j v h1 (by rw [← h3]; exact hm)
  obtain ⟨v, h1, h2, h3, -, h5⟩ := hat hw
  obtain ⟨q, U, id, qv, s, h6, h7, h8, h9⟩ := h.pt j v x p fs h1 hp (h3 ▸ hm) (h5 ▸ hi)
  have hin : InEnv ctx.dm ctx.tenv Θ env j qv → InEnv ctx.dm ctx.tenv (Θ.still ctx.dm m Γ env) env j qv := by
    rintro ⟨k, x, id, base, S, A, g1, g2, g3, g4, g5, g6, g7⟩
    have e := hty fun e => by rw [e, okType_trkTy] at g4; cases g4
    exact ⟨k, x, id, base, S, A, g1, g2, g3, by rw [e]; exact g4, by rw [e]; exact g5, by rw [e]; exact g6, g7⟩
  refine ⟨q, U, id, qv, s, h2.trans h6, h7, h8, h9.size, h9.lt, h9.valid.imp_right fun h => h.imp (·.agree hag) hin,
    fun f hf => ?_⟩
  · have hfo := h9.facts f hf
    have hfwd : ∀ {U c s q K}, Fwd ctx.dm ctx.tenv Θ N m U c s q K →
        Fwd ctx.dm ctx.tenv (Θ.still ctx.dm m Γ env) N m U c s q K := fun h i hi => (h i hi).agree hag
    cases f with
    | arr r k b e =>
      obtain ⟨id, base, o, n, i, g1, g2, g3, g4, g5, g6⟩ := hfo
      exact ⟨id, base, o, n, i, g1, g2, (hty fun e => by rw [← g3, e, okType_trkTy] at g4; cases g4).trans g3, g4, g5, g6⟩
    | base y k cn b e =>
      obtain ⟨p, id, q0, i, g1, g2, ⟨qx, g3⟩, g4, g5, g6, g7, g8, g9⟩ := hfo
      have hcn : (Θ.still ctx.dm m Γ env).cnt cn = Θ.cnt cn := still_cnt fun w hw hws hwn => by
        obtain ⟨-, -, -, -, -, -, -, a8⟩ := Var.stills_spec hws
        have hmv : v.mv = some fs := h3 ▸ hm
        exact (a8 v (List.mem_reverse.1 (List.mem_of_getElem? h1))).2 y k cn b e (by simpa [Var.facts, hmv] using hf) hwn.symm
      exact ⟨p, id, q0, i, g1, g2, ⟨qx, (hty fun e => by rw [g3] at e; cases e).trans g3⟩, g4, g5, g6,
        by rw [hcn]; exact g7, by rw [hcn]; exact hfwd g8, g9⟩
    | upto y k e z =>
      obtain ⟨p, id, qx, i, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hfo
      exact ⟨p, id, qx, i, g1, g2, by rw [hty fun e => by rw [e] at g3; cases g3]; exact g3, g4, g5, g6, hfwd g7, g8⟩
    | own e => exact hfwd hfo
    | lin y k i t d e =>
      obtain ⟨g0, vn, vi, g1, g2, g3, g4⟩ := hfo
      refine ⟨g0, vn, vi, hint g1, ?_, g3, hfwd g4⟩
      cases i with
      | none => exact g2
      | some i => exact hint g2

theorem Good.still {env : Env} (hg : Good ctx funs Θ N m Γ env) :
    Good ctx funs (Θ.still ctx.dm m Γ (env ++ ctx.globals)) N m Γ.still env := by
  refine ⟨hg.vars.still, hg.2, hg.3, hg.own, hg.bound, hg.glob, hg.fnp, fun r q e => ?_, hg.mvs.still hg.vars⟩
  obtain ⟨q0, o, hroot, h2⟩ := hg.adr r q e
  refine ⟨q0, o, ?_, h2⟩
  obtain ⟨px, id, h1, h3, h4⟩ := hroot
  have hag := still_agree (ctx := ctx) hg.vars
  have hty : ∀ {i}, Θ i ≠ trkTy → Θ.still ctx.dm m Γ (env ++ ctx.globals) i = Θ i :=
    fun h => Typing.still_eq fun e => h (e.ty hg.vars)
  refine ⟨px, id, h1, h3, ?_⟩
  rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5, qv, h6, h7⟩
  · exact .inl ⟨by rw [hty fun e => by rw [e, okType_trkTy] at h4; cases h4]; exact h4, h5⟩
  · have hne : Θ id ≠ trkTy := by
      intro e
      rcases h7 with ⟨-, -, h7, -⟩ | ⟨q', U, idt, base, o', ⟨h7, -⟩ | h7, -⟩
      · rw [e] at h7; cases h7
      · rw [h7] at e; cases e
      · rw [h7] at e; cases e
    rw [hty hne]
    refine .inr ⟨h4, h5, qv, h6, h7.imp (fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, fun e => ?_⟩)
      fun ⟨q', U, idt, base, o', a1, a2, a3, a4, a5, a6⟩ => ?_⟩
    · obtain ⟨q', U, b1, b2⟩ := a4 e
      exact ⟨q', U, b1, b2.agree hag⟩
    · have := hty (i := idt) fun e => by have := a6.ok; rw [e, okType_trkTy] at this; cases this
      exact ⟨q', U, idt, base, o', a1, a2, a3, a4, by rw [this]; exact a5, by rw [this]; exact a6⟩

/-! ## The typing of a call

A function that is called reaches neither the pointers that move of its callers nor the
integer objects these are related to: no pointer points to them. So in the typing it runs
under they are as counts are (`void`), and nothing changes them. -/

/-- The typing under which a function that is called runs. -/
def Typing.calm (Θ : Typing) : Typing := { Θ with ty := fun i => if isMv (Θ i) then .void else Θ i }

omit [PtrInv] in
theorem Typing.calm_mv {i : AllocId} (h : isMv (Θ i) = true) : Θ.calm i = .void := ite_eq_left h
omit [PtrInv] in
theorem Typing.calm_eq {i : AllocId} (h : isMv (Θ i) = false) : Θ.calm i = Θ i :=
  ite_eq_right (by rw [h]; exact Bool.false_ne_true)

theorem calm_agree {n : Nat} {m : Mem} : Agree ctx.dm ctx.tenv Θ Θ.calm n m := fun i _ => by
  cases h : isMv (Θ i) with
  | true => exact .inr fun b ro p hh => by have := isMv_ok hh.ok; rw [h] at this; cases this
  | false => exact .inl (Typing.calm_eq h)

theorem calm_agree' {n : Nat} {m : Mem} : Agree ctx.dm ctx.tenv Θ.calm Θ n m := fun i _ => by
  cases h : isMv (Θ i) with
  | true =>
    refine .inr fun b ro p hh => ?_
    have := hh.ok
    rw [Typing.calm_mv h, okType_void] at this
    cases this
  | false => exact .inl (Typing.calm_eq h).symm

/-- What a call that runs under that typing leaves: every object that holds a pointer or that no
pointer points to is as it was, and the rest is as after an expression. -/
theorem Frame.calm {n : Nat} {m m' : Mem} (h : Frame ctx.dm ctx.tenv Θ.calm n m m') :
    Frame ctx.dm ctx.tenv Θ n m m' ∧
      ∀ i, okType ctx.dm ctx.tenv depth (Θ i) = false → i < m.allocs.length → m'.allocs[i]? = m.allocs[i]? := by
  have hall : ∀ i, okType ctx.dm ctx.tenv depth (Θ i) = false → i < m.allocs.length →
      m'.allocs[i]? = m.allocs[i]? := fun i hk hi => by
    cases hv : isMv (Θ i) with
    | true => exact h.ptr i hi (by rw [Typing.calm_mv hv]; exact okType_void) (by rw [Typing.calm_mv hv]; rfl)
    | false => exact h.ptr i hi (by rw [Typing.calm_eq hv]; exact hk) (by rw [Typing.calm_eq hv]; exact hv)
  refine ⟨⟨h.len, fun j hj => ?_, h.limit, fun j hj hk _ => hall j hk hj, fun j q hv hP => ⟨q, hP.of_eq (hall j ?_ hP.lt), rfl⟩,
    h.fn, h.hid, h.cell⟩, hall⟩
  · cases hv : isMv (Θ j) with
    | true => exact fun b ro p hh => by have := isMv_ok hh.ok; rw [hv] at this; cases this
    | false => have := h.pres j hj; rwa [Typing.calm_eq hv] at this
  · cases hk : okType ctx.dm ctx.tenv depth (Θ j) with
    | false => rfl
    | true => have := isMv_ok hk; rw [isMvp_isMv hv] at this; cases this

theorem ValOK.agree {Θ' : Typing} {n : Nat} {m : Mem} {t : CType} {v : Value} (h : ValOK ctx.dm ctx.tenv Θ n m t v)
    (ha : Agree ctx.dm ctx.tenv Θ Θ' n m) : ValOK ctx.dm ctx.tenv Θ' n m t v := by
  unfold ValOK at h ⊢
  split
  · obtain ⟨qv, h1, h2⟩ := h
    exact ⟨qv, h1, h2.agree ha⟩
  · exact h
  · rename_i h1 h2
    split at h
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _)
    · exact h

theorem ParOK.agree {Θ' : Typing} {n : Nat} {m : Mem} {os : List Ident} {cs : List (Ident × Ident)}
    {p : Ident × CType} {v : Value} (h : ParOK ctx.dm ctx.tenv Θ n m os cs p v)
    (ha : Agree ctx.dm ctx.tenv Θ Θ' n m) : ParOK ctx.dm ctx.tenv Θ' n m os cs p v := by
  unfold ParOK at h ⊢
  split
  · rename_i h1
    simp only [h1, ↓reduceIte] at h
    obtain ⟨q, U, qv, h2, h3, h4⟩ := h
    exact ⟨q, U, qv, h2, h3, h4.imp_right fun h => h.agree ha⟩
  · rename_i h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split
    · rename_i h2
      simp only [h2, ↓reduceIte] at h
      exact h
    · rename_i h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      exact h.agree ha

theorem CntArgs.agree {Θ' : Typing} {n : Nat} {m : Mem} {params : List (Ident × CType)} {cs : List (Ident × Ident)}
    {args : List Value} (h : CntArgs ctx.dm ctx.tenv Θ n m params cs args) (ha : Agree ctx.dm ctx.tenv Θ Θ' n m) :
    CntArgs ctx.dm ctx.tenv Θ' n m params cs args := by
  intro a c q U qv K h1 h2 h3 h4
  obtain ⟨s, al, h5, h6, h7, h8⟩ := h a c q U qv K h1 h2 h3 h4
  exact ⟨s, al, h5, h6, h7.imp_right fun h => h.agree ha, fun i hi => (h8 i hi).agree ha⟩

theorem OutPost.agree {Θ' : Typing} {n : Nat} {m : Mem} {os : List Ident} {params : List (Ident × CType)}
    {args : List Value} (h : OutPost ctx.dm ctx.tenv Θ n m os params args) (ha : Agree ctx.dm ctx.tenv Θ Θ' n m) :
    OutPost ctx.dm ctx.tenv Θ' n m os params args := by
  intro e he hx
  obtain ⟨q, U, qv, h1, h2, h3⟩ := h e he hx
  exact ⟨q, U, qv, h1, h2, h3.imp_right fun h => h.agree ha⟩

/-- A pointer that is valid in the caller is one in the function it calls. -/
theorem Lives.inObj {m : Mem} {Γ : Scope} {env : Env} (hg : Good ctx funs Θ N m Γ env) {q : Pointer}
    (h : Lives ctx Θ N m (env ++ ctx.globals) q) :
    q = Pointer.null ∨ InObj ctx.dm ctx.tenv Θ m.allocs.length m q := by
  refine h.imp_right fun h => ?_
  rcases h with h | ⟨k', x, id, base, S, A, h1, h2, h3, h4, h5, h6, h7⟩
  · exact h.mono_n hg.bound
  · obtain ⟨b, ro, hh⟩ := hg.vars.obj_at h1 h3 h4
    exact ⟨id, base, S, A, hh.lt, h2, h5, h6, h7, (hh.mono fun _ _ _ e => by cases e).toR⟩

/-- The objects of static storage duration are none that a function has for itself. -/
theorem Good.glob_mv {m : Mem} {Γ : Scope} {env : Env} (hg : Good ctx funs Θ N m Γ env) :
    ∀ i ∈ ids ctx.globals, isMv (Θ i) = false := by
  have key : ∀ {l : Env} {i : AllocId}, i ∈ ids l → ∃ (j : Nat) (x : Ident) (p : Pointer), l.reverse[j]? = some (x, p) ∧
      p.prov = .alloc i ∧ j < l.length := by
    intro l i hi
    induction l with
    | nil => simp [ids] at hi
    | cons e l ih =>
      obtain ⟨y, q⟩ := e
      have low : ∀ {j : Nat} {x : Ident} {p : Pointer}, l.reverse[j]? = some (x, p) → j < l.length →
          ((y, q) :: l).reverse[j]? = some (x, p) := fun h1 h2 => by
        rw [List.reverse_cons, List.getElem?_append_left (by simpa using h2)]; exact h1
      simp only [ids] at hi
      split at hi
      · rename_i i' hq
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨l.length, y, q, by rw [List.reverse_cons, List.getElem?_append_right (by simp)]; simp, hq, by simp⟩
        · obtain ⟨j, x, p, h1, h2, h3⟩ := ih hi
          exact ⟨j, x, p, low h1 h3, h2, Nat.lt_succ_of_lt h3⟩
      · obtain ⟨j, x, p, h1, h2, h3⟩ := ih hi
        exact ⟨j, x, p, low h1 h3, h2, Nat.lt_succ_of_lt h3⟩
  intro i hi
  obtain ⟨j, x, p, h1, h2, h3⟩ := key hi
  have h4 : (env ++ ctx.globals).reverse[j]? = some (x, p) := by
    rw [List.reverse_append, List.getElem?_append_left (by simpa using h3)]; exact h1
  have hlen : Γ.length = (env ++ ctx.globals).length := Vars.len hg.vars
  obtain ⟨v, hv⟩ : ∃ v, Γ.reverse[j]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse, hlen, List.length_append]; omega)⟩
  obtain ⟨id, he⟩ := hg.vars.ent_at hv h4
  have : id = i := by have := he.prov; rw [h2] at this; cases this; rfl
  subst this
  have hlt := hg.glob id hi
  have hno : ¬ (v.hidden = true ∨ v.mv ≠ none) := fun h => by
    exact absurd (hg.mvs.own j v x p id hv h4 h h2) (Nat.not_le_of_lt hlt)
  cases ha : v.adr with
  | some r =>
    have h' := he.adr ha
    cases r with
    | free => rw [show Θ id = _ from h'.2]; exact isMv_ok (okType_adrTy (tenv := ctx.tenv))
    | held r => rw [show Θ id = _ from h'.2.1]; rfl
    | far U ro => rw [show Θ id = _ from h'.2.1]; rfl
    | lock => rw [show Θ id = _ from h'.2]; rfl
  | none =>
    have hs := he.slot ha
    have hh : v.hidden = false := by simpa using fun h => hno (.inl h)
    have hm : v.mv = none := Classical.byContradiction fun h => hno (.inr h)
    rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
    · rw [((Slot.ptr_iffg hl).1 hs).1.1, Var.gty_eq hh (.inl hm)]
      simp [Var.ty, hl, isMv]
    · obtain ⟨h5, h6⟩ := (Slot.obj_iff hnp hh).1 hs
      rw [h5]; exact isMv_ok h6.ok

theorem Vars.calm {m : Mem} {Γ : Scope} {env : Env} (h : Vars ctx.dm ctx.tenv Θ N m Γ env)
    (hi : ∀ i ∈ ids env, isMv (Θ i) = false) : Vars ctx.dm ctx.tenv Θ.calm N m Γ env := by
  have := h.map_ent (Θ' := Θ.calm) (f := id) (fun _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun j v x p id h1 h2 he => by
    have hid : id ∈ ids env := by
      have hm := List.mem_reverse.1 (List.mem_of_getElem? h2)
      have hp := he.prov
      clear h h1 h2 he hi
      induction env with
      | nil => cases hm
      | cons e env ih =>
        obtain ⟨y, q⟩ := e
        rcases List.mem_cons.1 hm with e | hm
        · cases e; simp [ids, hp]
        · simp only [ids]; split
          · exact List.mem_cons_of_mem _ (ih hm)
          · exact ih hm
    have e : Θ.calm id = Θ id := Typing.calm_eq (hi id hid)
    cases ha : v.adr with
    | some r =>
      refine .of_adr (he.adr_agg ha) ?_ ha
      have h' := he.adr ha
      cases r with
      | free => exact ⟨h'.1, e.trans h'.2⟩
      | held r => exact ⟨h'.1, e.trans h'.2.1, h'.2.2⟩
      | far U ro => exact ⟨h'.1, e.trans h'.2.1, h'.2.2⟩
      | lock => exact ⟨h'.1, e.trans h'.2⟩
    | none => exact .of_slot ((he.slot ha).agree e calm_agree (fun _ => rfl) rfl rfl) ha
  simpa using this

/-! ## Scopes with the same pointers that move -/

omit [PtrInv] in
/-- A scope in which the first entry of a name is another one. -/
theorem SameMv.first {f : Var → Var} {op : Scope → Scope} (h0 : op [] = [])
    (h1 : ∀ v Γ, op (v :: Γ) = f v :: Γ ∨ op (v :: Γ) = v :: op Γ) {Γ : Scope}
    (hf : ∀ (j : Nat) (v : Var), Γ.reverse[j]? = some v → (f v).hidden = v.hidden ∧ (f v).mv = v.mv ∧ (f v).agg = v.agg ∧
      (v.mv ≠ none → (f v).init = true → v.init = true)) : SameMv Γ (op Γ) := by
  have len : ∀ Γ : Scope, (op Γ).length = Γ.length := by
    intro Γ
    induction Γ with
    | nil => rw [h0]
    | cons v Γ ih => rcases h1 v Γ with e | e <;> rw [e] <;> simp [ih]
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
  induction Γ with
  | nil => intro j w hw; rw [h0] at hw; simp at hw
  | cons v Γ ih =>
    have low : ∀ {j : Nat} {u : Var}, j < Γ.length → Γ.reverse[j]? = some u → (v :: Γ).reverse[j]? = some u := fun hj hu => by
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]; exact hu
    have top : (v :: Γ).reverse[Γ.length]? = some v := by
      rw [List.reverse_cons, List.getElem?_append_right (by simp)]; simp
    have ih := ih fun j u hu => hf j u (low (by simpa using (List.getElem?_eq_some_iff.1 hu).1) hu)
    intro j w hw hm
    rcases h1 v Γ with e | e <;> rw [e] at hw
    · rcases cons hw with ⟨hj, hu⟩ | ⟨rfl, rfl⟩
      · exact ⟨w, low hj hu, rfl, rfl, rfl, fun _ h => h⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hf _ v top
        exact ⟨v, top, a3.symm, a2.symm, a1.symm, fun h1 h2 => a4 (a2 ▸ h1) h2⟩
    · rcases cons hw with ⟨hj, hu⟩ | ⟨hj, rfl⟩
      · obtain ⟨u, h3, h4⟩ := ih j w hu hm
        exact ⟨u, low (by rwa [len] at hj) h3, h4⟩
      · rw [len] at hj; subst hj
        exact ⟨w, top, rfl, rfl, rfl, fun _ h => h⟩

omit [PtrInv] in
theorem Var.mark_mv {dm : DataModel} {tenv : TypeEnv} (v : Var) (c : Option Nat)
    (hp : v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U)) :
    (v.mark dm tenv c).hidden = v.hidden ∧ (v.mark dm tenv c).mv = v.mv ∧ (v.mark dm tenv c).agg = v.agg ∧
      (v.mv ≠ none → (v.mark dm tenv c).init = true → v.init = true) := by
  unfold Var.mark
  split
  · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  · split
    · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
    · split
      · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
      · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
    · rename_i T hnp hT
      have hno : v.mv ≠ none → False := fun h => by
        obtain ⟨q, U, e⟩ := hp h
        rw [hT] at e; cases e
        exact hnp _ _ rfl
      split
      · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
      · split
        · exact ⟨rfl, rfl, rfl, fun h => (hno h).elim⟩
        · exact ⟨rfl, rfl, rfl, fun _ h => h⟩

omit [PtrInv] in
theorem Var.fill_mv {dm : DataModel} {tenv : TypeEnv} (v : Var) (o : Option Nat) (U : CType)
    (hp : v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U)) :
    (v.fill dm tenv o U).hidden = v.hidden ∧ (v.fill dm tenv o U).mv = v.mv ∧ (v.fill dm tenv o U).agg = v.agg ∧
      (v.mv ≠ none → (v.fill dm tenv o U).init = true → v.init = true) := by
  refine Var.fill_ind (P := fun w => w.hidden = v.hidden ∧ w.mv = v.mv ∧ w.agg = v.agg ∧
    (v.mv ≠ none → w.init = true → v.init = true)) (fun w c h => ?_) v o U ⟨rfl, rfl, rfl, fun _ h => h⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := Var.mark_mv (dm := dm) (tenv := tenv) w c (by rw [h2, h3]; exact hp)
  exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, fun a b => h4 a (g4 (h2 ▸ a) b)⟩

omit [PtrInv] in
theorem SameMv.mark {dm : DataModel} {tenv : TypeEnv} {Γ : Scope}
    (hp : ∀ (j : Nat) (v : Var), Γ.reverse[j]? = some v → v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U))
    (x : Ident) (c : Option Nat) : SameMv Γ (Scope.mark dm tenv Γ x c) :=
  .first (f := fun v => v.mark dm tenv c) (op := fun Γ => Scope.mark dm tenv Γ x c) rfl
    (fun v Γ => by simp only [Scope.mark]; split <;> simp) fun j v h => Var.mark_mv v c (hp j v h)

omit [PtrInv] in
theorem SameMv.fill {dm : DataModel} {tenv : TypeEnv} {Γ : Scope}
    (hp : ∀ (j : Nat) (v : Var), Γ.reverse[j]? = some v → v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U))
    (x : Ident) (c : Option Nat) (U : CType) : SameMv Γ (Scope.fill dm tenv Γ x c U) :=
  .first (f := fun v => v.fill dm tenv c U) (op := fun Γ => Scope.fill dm tenv Γ x c U) rfl
    (fun v Γ => by simp only [Scope.fill]; split <;> simp) fun j v h => Var.fill_mv v c U (hp j v h)

omit [PtrInv] in
/-- The pointers that move are pointers in such a scope too. -/
theorem SameMv.ptr {Γ Δ : Scope} (h : SameMv Γ Δ)
    (hp : ∀ (j : Nat) (v : Var), Γ.reverse[j]? = some v → v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U)) :
    ∀ (j : Nat) (v : Var), Δ.reverse[j]? = some v → v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U) :=
  fun j w hw hm => by
    obtain ⟨v, h1, h2, h3, -⟩ := h j w hw (.inr hm)
    rw [← h2]; exact hp j v h1 (h3 ▸ hm)

omit [PtrInv] in
/-- An integer object that is assigned. -/
theorem SameMv.assign {Γ : Scope} {x : Ident} {v : Var}
    (hp : ∀ (j : Nat) (v : Var), Γ.reverse[j]? = some v → v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U))
    (hf : Γ.find x = some v) (hl : v.agg = none) : SameMv Γ (Γ.assign x) := by
  obtain ⟨k, hk⟩ := Scope.find_pos hf
  have h3 := Scope.pos_entry hk hf
  have hmv : v.mv = none := Classical.byContradiction fun e => by
    obtain ⟨q, U, e'⟩ := hp k v h3 e
    rw [hl] at e'; cases e'
  intro j w hw _
  obtain ⟨u, h7, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.assign_entry hk hw
  · exact ⟨_, h7, rfl, rfl, rfl, fun _ h => h⟩
  · rw [h3] at h7; cases h7
    exact ⟨v, h3, rfl, rfl, rfl, fun e => absurd hmv e⟩

omit [PtrInv] in
theorem SameMv.fillAll {dm : DataModel} {tenv : TypeEnv} : ∀ (fs : Fills) {Γ : Scope},
    (∀ (j : Nat) (v : Var), Γ.reverse[j]? = some v → v.mv ≠ none → ∃ q U, v.agg = some (.pointer q U)) →
    SameMv Γ (Γ.fillAll dm tenv fs)
  | [], Γ, _ => .refl Γ
  | f :: fs, Γ, hp => by
    have h1 : SameMv Γ (Γ.fillOne dm tenv f) := by
      unfold Scope.fillOne
      split
      · rename_i w hf
        split
        · exact .assign hp hf (by assumption)
        · exact .fill hp _ _ _
      · exact .refl Γ
    exact h1.trans (SameMv.fillAll fs (h1.ptr hp))

end

end

end safecc.Safe
