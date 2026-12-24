-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegProof

/-!
# Pass 3: the simulation relation

Syntactic facts about the translation (`Registerise.trCode`,
`Registerise.trStmt`), and the relation between a flat state and the state
of the registerised program (`RS`).
-/

namespace safecc.Compiler.RegSim

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps Frame Cont State)
open Registerise
open RegMem RegAct RegProof

/-! ## The translation of code -/

theorem trCode_addrOf_none {σ : Subst} {d : Temp} {x : Ident} (rest : Code)
    (h : σ.find x = none) :
    trCode σ (.seq (.instr (.addrOf d x)) rest) = .seq (.instr (.addrOf d x)) (trCode σ rest) := by
  simp only [trCode, h]

theorem trCode_seq {σ : Subst} {c1 c2 : Code} (h : ∀ d x, c1 ≠ .instr (.addrOf d x)) :
    trCode σ (.seq c1 c2) = .seq (trCode σ c1) (trCode σ c2) := by
  cases c1 with
  | instr i =>
    cases i with
    | addrOf d x => exact absurd rfl (h d x)
    | _ => rfl
  | _ => rfl

theorem trCode_load {σ : Subst} {d d' a : Temp} {x : Ident} {r : Temp} {t t' : CType}
    (h : σ.find x = some (r, t)) :
    trCode σ (.seq (.instr (.addrOf d x)) (.instr (.load d' t' a))) = .instr (.copy d r) := by
  simp only [trCode, h]

theorem trCode_store {σ : Subst} {d d' a b : Temp} {x : Ident} {r : Temp} {t t' : CType}
    {e : Code} (h : σ.find x = some (r, t)) :
    trCode σ (.seq (.instr (.addrOf d x)) (.seq e (.instr (.store d' t' a b)))) =
      .seq (trCode σ e) (.seq (.instr (.norm r t' b)) (.instr (.copy d r))) := by
  simp only [trCode, h]

theorem trCode_assignOp {σ : Subst} {d o a b d' a' o' : Temp} {x : Ident} {r : Temp}
    {t : CType} {lk : safecc.C.IntKind} {op : safecc.C.DataModel.ArithOp}
    {ck lk2 : safecc.C.IntKind} {post : Bool} {e : Code} (h : σ.find x = some (r, t)) :
    trCode σ (.seq (.instr (.addrOf d x)) (.seq e (.seq (.instr (.loadInt o lk a))
      (.instr (.assignOp d' lk2 op ck post a' o' b))))) =
      .seq (trCode σ e) (.seq (.instr (.copy o r))
        (.seq (.instr (.cast d (.int ck) o)) (.seq (.instr (.binop d op ck d b))
          (.seq (.instr (.cast d (.int lk2) d)) (.seq (.instr (.norm r (.int lk2) d))
            (if post then .instr (.copy d o) else .skip)))))) := by
  simp only [trCode, h]

theorem trCode_ptrAssignAdd {σ : Subst} {d o a b d' a' o' : Temp} {x : Ident} {r : Temp}
    {t elem elem' : CType} {post : Bool} {e : Code} (h : σ.find x = some (r, t)) :
    trCode σ (.seq (.instr (.addrOf d x)) (.seq e (.seq (.instr (.loadPtr o elem a))
      (.instr (.ptrAssignAdd d' elem' post a' o' b))))) =
      .seq (trCode σ e) (.seq (.instr (.copy o r))
        (.seq (.instr (.ptrAdd d elem' o b)) (.seq (.instr (.norm r (.pointer {} elem') d))
          (if post then .instr (.copy d o) else .skip)))) := by
  simp only [trCode, h]

/-! ## The translation of statements keeps labels -/

theorem hasLabel_trStmt (σ : Subst) (n : Nat) (s : Stmt) (l : Label) :
    (trStmt σ n s).hasLabel l = s.hasLabel l := by
  induction s generalizing σ n with
  | seq s1 s2 ih1 ih2 => simp only [trStmt, Stmt.hasLabel, ih1, ih2]
  | ite c t s1 s2 ih1 ih2 => simp only [trStmt, Stmt.hasLabel, ih1, ih2]
  | «while» c t b ih => simp only [trStmt, Stmt.hasLabel, ih]
  | doWhile b c t ih => simp only [trStmt, Stmt.hasLabel, ih]
  | «for» cond st b ih => simp only [trStmt, Stmt.hasLabel, ih]
  | block decls b ih => simp only [trStmt, Stmt.hasLabel, ih]
  | labeled l' b ih => simp only [trStmt, Stmt.hasLabel, ih]
  | switch k c t b ih => simp only [trStmt, Stmt.hasLabel, ih]
  | uninit x t => simp only [trStmt]; split <;> rfl
  | _ => rfl

theorem caseLabels_trStmt (σ : Subst) (n : Nat) (s : Stmt) :
    (trStmt σ n s).caseLabels = s.caseLabels := by
  induction s generalizing σ n with
  | seq s1 s2 ih1 ih2 => simp only [trStmt, Stmt.caseLabels, ih1, ih2]
  | ite c t s1 s2 ih1 ih2 => simp only [trStmt, Stmt.caseLabels, ih1, ih2]
  | «while» c t b ih => simp only [trStmt, Stmt.caseLabels, ih]
  | doWhile b c t ih => simp only [trStmt, Stmt.caseLabels, ih]
  | «for» cond st b ih => simp only [trStmt, Stmt.caseLabels, ih]
  | block decls b ih => simp only [trStmt, Stmt.caseLabels, ih]
  | labeled l' b ih => simp only [trStmt, Stmt.caseLabels, ih]
  | switch k c t b _ => simp only [trStmt, Stmt.caseLabels]
  | uninit x t => simp only [trStmt]; split <;> rfl
  | _ => rfl

theorem catches_trStmt (σ : Subst) (n : Nat) (s : Stmt) (l : Ident) :
    (trStmt σ n s).catches l = s.catches l := by
  cases s with
  | seq s1 s2 =>
    simp only [Stmt.catches]
    exact hasLabel_trStmt σ n (.seq s1 s2) _
  | ite c t s1 s2 =>
    simp only [Stmt.catches]
    exact hasLabel_trStmt σ n (.ite c t s1 s2) _
  | labeled l' b => rfl
  | block decls b => rfl
  | uninit x t => simp only [trStmt]; split <;> rfl
  | _ => rfl

/-! ## Scopes -/

theorem lookup_cons' {β : Type} (k a : Ident) (b : β) (l : List (Ident × β)) :
    ((k, b) :: l).lookup a = if a = k then some b else l.lookup a := by
  rw [List.lookup_cons]
  cases h : a == k
  · simp only [beq_eq_false_iff_ne] at h; simp [h]
  · simp only [beq_iff_eq] at h; simp [h]

theorem find_cons (y x : Ident) (e : Option (Temp × CType)) (σ : Subst) :
    Subst.find ((y, e) :: σ) x = if x = y then e else σ.find x := by
  unfold Subst.find
  rw [lookup_cons']
  split <;> rfl

/-- The temporaries of the registerised variables in scope. -/
def regTemps : Subst → List Temp
  | [] => []
  | (_, some (r, _)) :: σ => r :: regTemps σ
  | (_, none) :: σ => regTemps σ

theorem PG.transfer {R R1 : AllocId → Bool} {m m1 : Mem} {pr : safecc.C.Provenance}
    (h : PG R m pr) (hR1 : ∀ j, j < m.allocs.length → R1 j = R j)
    (hl : m.allocs.length ≤ m1.allocs.length) : PG R1 m1 pr := by
  cases pr with
  | empty => trivial
  | alloc j => exact ⟨Nat.lt_of_lt_of_le h.1 hl, (hR1 j h.1).trans h.2⟩

theorem VG.transfer {R R1 : AllocId → Bool} {m m1 : Mem} {v : Value}
    (h : VG R m v) (hR1 : ∀ j, j < m.allocs.length → R1 j = R j)
    (hl : m.allocs.length ≤ m1.allocs.length) : VG R1 m1 v := by
  cases v with
  | ptr p => exact PG.transfer (m := m) h hR1 hl
  | agg bs =>
    intro b hb
    have := h b hb
    cases b with
    | uninit | indet => trivial
    | byte _ pr => exact PG.transfer (m := m) this hR1 hl
  | byte k x t =>
    cases t with
    | prov i => exact PG.transfer (m := m) (pr := .alloc i) h hR1 hl
    | indet => trivial
  | _ => trivial

/-- `Align R ctx m tmp' base own σ env`: the scope `σ` of the translation
matches the variables `env` of the running activation. A variable in memory
has a good address; a registerised variable has an allocation of its own
in `R` (its phantom object, owned by the activation: `own`), whose bytes
hold the value of its temporary in the target (`RegObj`). The outermost
scope, the parameters, is in memory. -/
inductive Align (R : AllocId → Bool) (ctx : Ctx Stmt) (m : Mem) (tmp' : Temps) (base : Nat)
    (own : AllocId → Prop) : Subst → Env → Prop
  | top {env : Env} : EnvG R m env → Align R ctx m tmp' base own [] env
  | mem {σ : Subst} {env : Env} {x : Ident} {p : Pointer} :
      Align R ctx m tmp' base own σ env → PG R m p.prov →
      Align R ctx m tmp' base own ((x, none) :: σ) ((x, p) :: env)
  | reg {σ : Subst} {env : Env} {x : Ident} {r : Temp} {t : CType} {i : AllocId} {b : Nat}
      {a : safecc.C.Allocation} :
      Align R ctx m tmp' base own σ env → regType t = true → base ≤ r → r ∉ regTemps σ →
      R i = true → own i → (∀ y q, (y, q) ∈ env → q.prov ≠ .alloc i) →
      m.allocs[i]? = some a → a.base = b → RegObj ctx t (tmp' r) a →
      Align R ctx m tmp' base own ((x, some (r, t)) :: σ) ((x, ⟨.alloc i, b⟩) :: env)

variable {R : AllocId → Bool} {ctx : Ctx Stmt} {m : Mem} {tmp' : Temps} {base : Nat}
  {own : AllocId → Prop}

theorem Align.base_le {σ : Subst} {env : Env} (h : Align R ctx m tmp' base own σ env) :
    ∀ r ∈ regTemps σ, base ≤ r := by
  induction h with
  | top _ => intro r hr; cases hr
  | mem _ _ ih => exact ih
  | reg _ _ hb _ _ _ _ _ _ _ ih =>
    intro r hr
    simp only [regTemps, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact ih r hr

/-- A variable in memory, or not in scope, has a good address. -/
theorem Align.find_none {σ : Subst} {env : Env} (h : Align R ctx m tmp' base own σ env)
    {x : Ident} (hx : σ.find x = none) {q : Pointer} (hq : env.lookup x = some q) :
    PG R m q.prov := by
  induction h with
  | top he => exact he.lookup hq
  | @mem σ env y p _ hp ih =>
    rw [lookup_cons'] at hq
    rw [find_cons] at hx
    split at hq
    · cases hq; exact hp
    · rename_i hne; simp only [hne, ↓reduceIte] at hx; exact ih hx hq
  | @reg σ env y r t i b a _ _ _ _ _ _ _ _ _ _ ih =>
    rw [find_cons] at hx
    rw [lookup_cons'] at hq
    split at hx
    · cases hx
    · rename_i hne; simp only [hne, ↓reduceIte] at hq; exact ih hx hq

/-- A registerised variable's object. -/
theorem Align.find_some {σ : Subst} {env : Env} (h : Align R ctx m tmp' base own σ env)
    {x : Ident} {r : Temp} {t : CType} (hx : σ.find x = some (r, t)) :
    ∃ i a, env.lookup x = some ⟨.alloc i, a.base⟩ ∧ R i = true ∧ own i ∧
      m.allocs[i]? = some a ∧ RegObj ctx t (tmp' r) a ∧ regType t = true ∧
      r ∈ regTemps σ := by
  induction h with
  | top _ => cases hx
  | @mem σ env y p _ _ ih =>
    rw [find_cons] at hx
    split at hx
    · cases hx
    · rename_i hne
      obtain ⟨i, a, h1, h2⟩ := ih hx
      exact ⟨i, a, by rw [lookup_cons']; simp only [hne, ↓reduceIte]; exact h1, h2⟩
  | @reg σ env y r' t' i b a _ ht _ _ hR ho _ ha hb hr ih =>
    rw [find_cons] at hx
    split at hx
    · rename_i hxy
      cases hx
      subst hb
      exact ⟨i, a, by rw [lookup_cons']; simp [hxy], hR, ho, ha, hr, ht, by simp [regTemps]⟩
    · rename_i hne
      obtain ⟨i', a', h1, h2, h3, h4, h5, h6, h7⟩ := ih hx
      exact ⟨i', a', by rw [lookup_cons']; simp only [hne, ↓reduceIte]; exact h1, h2, h3, h4, h5,
        h6, by simp [regTemps, h7]⟩

theorem regObj_congr {t : CType} {T : Value} {a a' : safecc.C.Allocation} (hb : a'.bytes = a.bytes)
    (h : RegObj ctx t T a) : RegObj ctx t T a' := by
  unfold RegObj at h ⊢; rw [hb]; exact h

theorem EnvG.transfer {R1 : AllocId → Bool} {m1 : Mem} {env : Env} (h : EnvG R m env)
    (hR1 : ∀ j, j < m.allocs.length → R1 j = R j) (hl : m.allocs.length ≤ m1.allocs.length) :
    EnvG R1 m1 env := fun x q hq => PG.transfer (h x q hq) hR1 hl

/-- `Align` survives a change of memory, temporaries and `R` that keeps the
registerised objects and temporaries, and only adds allocations to `R`. -/
theorem Align.frame {R1 : AllocId → Bool} {m1 : Mem} {tmp1 : Temps} {σ : Subst} {env : Env}
    (h : Align R ctx m tmp' base own σ env)
    (hR : ∀ j, R j = true → R1 j = true) (hR1 : ∀ j, j < m.allocs.length → R1 j = R j)
    (hl : m.allocs.length ≤ m1.allocs.length)
    (hk : ∀ y j b, (y, (⟨.alloc j, b⟩ : Pointer)) ∈ env → R j = true → own j →
      (m1.allocs[j]?).map baseBytes = (m.allocs[j]?).map baseBytes)
    (ht : ∀ r ∈ regTemps σ, tmp1 r = tmp' r) :
    Align R1 ctx m1 tmp1 base own σ env := by
  induction h with
  | top he => exact .top (EnvG.transfer he hR1 hl)
  | mem _ hp ih =>
    exact .mem (ih (fun y j b hm => hk y j b (List.mem_cons_of_mem _ hm)) ht)
      (PG.transfer hp hR1 hl)
  | @reg σ env x r t i b a _ hty hb hr hR' ho hd ha hab hobj ih =>
    have hk' := hk x i b List.mem_cons_self hR' ho
    rw [ha] at hk'
    obtain ⟨a1, ha1, he⟩ : ∃ a1, m1.allocs[i]? = some a1 ∧ baseBytes a1 = baseBytes a := by
      cases h1 : m1.allocs[i]? with
      | none => rw [h1] at hk'; cases hk'
      | some a1 => rw [h1] at hk'; exact ⟨a1, rfl, Option.some.inj hk'⟩
    simp only [baseBytes, Prod.mk.injEq] at he
    refine .reg (ih (fun y j b hm => hk y j b (List.mem_cons_of_mem _ hm))
      (fun r' hr' => ht r' (by simp [regTemps, hr']))) hty hb hr (hR i hR') ho hd ha1
      (he.1.trans hab) ?_
    rw [ht r (by simp [regTemps])]
    exact regObj_congr he.2 hobj

theorem Align.mono_own {own' : AllocId → Prop} {σ : Subst} {env : Env}
    (h : Align R ctx m tmp' base own σ env) (ho : ∀ i, R i = true → own i → own' i) :
    Align R ctx m tmp' base own' σ env := by
  induction h with
  | top he => exact .top he
  | mem _ hp ih => exact .mem ih hp
  | reg _ hty hb hr hR' hown hd ha hab hobj ih =>
    exact .reg ih hty hb hr hR' (ho _ hR' hown) hd ha hab hobj

/-- The scopes of an enclosing block. -/
theorem Align.drop : ∀ (σn : Subst) (en : Env) {σ0 : Subst} {env0 : Env},
    σn.length = en.length → Align R ctx m tmp' base own (σn ++ σ0) (en ++ env0) →
    Align R ctx m tmp' base own σ0 env0
  | [], [], _, _, _, h => h
  | _ :: σn, _ :: en, _, _, hl, h => by
    cases h with
    | mem h _ => exact Align.drop σn en (by simpa using hl) h
    | reg h _ _ _ _ _ _ _ _ _ => exact Align.drop σn en (by simpa using hl) h

theorem mem_of_lookup {β : Type} {l : List (Ident × β)} {x : Ident} {b : β}
    (h : l.lookup x = some b) : (x, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp h
  rw [e]; simp

/-- Writing a registerised variable: its object and temporary change
together. -/
theorem Align.update {σ : Subst} {env : Env} {x : Ident} {r : Temp} {t : CType} {i : AllocId}
    {a1 : safecc.C.Allocation} {m1 : Mem} {tmp1 : Temps}
    (h : Align R ctx m tmp' base own σ env) (hx : σ.find x = some (r, t))
    (hq : env.lookup x = some ⟨.alloc i, a1.base⟩)
    (hm : ∀ j, j ≠ i → m1.allocs[j]? = m.allocs[j]?) (hl : m.allocs.length ≤ m1.allocs.length)
    (hi : m1.allocs[i]? = some a1) (ht : ∀ r', r' ≠ r → tmp1 r' = tmp' r')
    (hr : RegObj ctx t (tmp1 r) a1) : Align R ctx m1 tmp1 base own σ env := by
  have hsame : ∀ j, j < m.allocs.length → R j = R j := fun _ _ => rfl
  induction h with
  | top _ => cases hx
  | @mem σ env y p h0 hp ih =>
    rw [find_cons] at hx
    rw [lookup_cons'] at hq
    split at hx
    · cases hx
    · rename_i hne
      simp only [hne, ↓reduceIte] at hq
      exact .mem (ih hx hq) (PG.transfer hp hsame hl)
  | @reg σ env y r' t' i' b a h0 hty hb hr' hR' hown hd ha hab hobj ih =>
    rw [find_cons] at hx
    rw [lookup_cons'] at hq
    split at hx
    · rename_i hxy
      simp only [hxy, ↓reduceIte, Option.some.injEq, Pointer.mk.injEq,
        safecc.C.Provenance.alloc.injEq] at hq
      cases hx
      obtain ⟨rfl, rfl⟩ := hq
      refine .reg (h0.frame (fun _ h => h) hsame hl (fun y j b hmem _ _ => ?_)
        (fun r'' hr'' => ht r'' fun e => hr' (e ▸ hr''))) hty hb hr' hR' hown hd hi rfl hr
      rw [hm j fun e => hd y _ hmem (by rw [e])]
    · rename_i hne
      simp only [hne, ↓reduceIte] at hq
      have hri := (h0.find_some hx).choose_spec.choose_spec.2.2.2.2.2.2
      have hii : i' ≠ i := fun e => hd x _ (mem_of_lookup hq) (by rw [e])
      refine .reg (ih hx hq) hty hb hr' hR' hown hd (by rw [hm i' hii]; exact ha) hab ?_
      rw [ht r' fun e => hr' (e ▸ hri)]
      exact hobj

/-! ## The relation -/

/-- A pattern under way: its address temporary `d` holds `&x` in the source;
for a compound assignment on an integer, `o` holds the old value, of kind
`lk`. -/
abbrev Pend := Temp × Ident × Option (Temp × safecc.C.IntKind)

/-- The temporaries the code inside a pattern must not mention. -/
def Hides (H : List Pend) (t : Temp) : Prop :=
  ∃ p ∈ H, p.1 = t ∨ p.2.2.map Prod.fst = some t

/-- Code a function may run at a point with scope `σ` and patterns `H` under
way: its temporaries are the function's, it does not touch the patterns'
temporaries, and it uses the registerised variables only in patterns. -/
def COK (fd : Flat.FunDef) (σ : Subst) (H : List Pend) (c : Code) : Prop :=
  c.bound ≤ fd.body.bound ∧ (∀ t, c.mentions t = true → ¬ Hides H t) ∧
    ∀ x r t, σ.find x = some (r, t) → okCode x t c = true

/-- As `COK`, for a statement. -/
def SOK (fd : Flat.FunDef) (σ : Subst) (s : Stmt) : Prop :=
  s.bound ≤ fd.body.bound ∧ ∀ x r t, σ.find x = some (r, t) → okStmt x t s = true

/-- The rest of a compound assignment in the target. -/
def tailA (d r : Temp) (lk : safecc.C.IntKind) (op : safecc.C.DataModel.ArithOp)
    (ck : safecc.C.IntKind) (post : Bool) (o b : Temp) : Code :=
  .seq (.instr (.cast d (.int ck) o)) (.seq (.instr (.binop d op ck d b))
    (.seq (.instr (.cast d (.int lk) d)) (.seq (.instr (.norm r (.int lk) d))
      (if post then .instr (.copy d o) else .skip))))

/-- The rest of `+=` on a pointer in the target. -/
def tailP (d r : Temp) (elem : CType) (post : Bool) (o b : Temp) : Code :=
  .seq (.instr (.ptrAdd d elem o b)) (.seq (.instr (.norm r (.pointer {} elem) d))
    (if post then .instr (.copy d o) else .skip))

/-- The instruction that reads the old value of a compound assignment into
`o` through the address in `d`, the type of the variable, and what the
pattern then holds in `o` (`Pend`). -/
inductive Rd (d o : Temp) : Instr → CType → Option (Temp × safecc.C.IntKind) → Prop
  | int {lk} : Rd d o (.loadInt o lk d) (.int lk) (some (o, lk))
  | ptr {elem} : Rd d o (.loadPtr o elem d) (.pointer {} elem) none

/-- What a pattern does after the code `e` in it, and its translation: the
last instruction, and for a compound assignment the read of the old value
before it (`read`). -/
inductive Tail (σ : Subst) : Pend → Code → Code → Prop
  | store {d x r t b} : σ.find x = some (r, t) → b ≠ d →
      Tail σ (d, x, none) (.instr (.store d t d b)) (.seq (.instr (.norm r t b)) (.instr (.copy d r)))
  | assign {d x r lk op ck post o b} : σ.find x = some (r, .int lk) → b ≠ d → o ≠ d →
      Tail σ (d, x, some (o, lk)) (.instr (.assignOp d lk op ck post d o b))
        (tailA d r lk op ck post o b)
  | ptr {d x r elem post o b} : σ.find x = some (r, .pointer {} elem) → b ≠ d → o ≠ d →
      Tail σ (d, x, none) (.instr (.ptrAssignAdd d elem post d o b)) (tailP d r elem post o b)
  | read {d x r t o i opt j c'} : σ.find x = some (r, t) → Rd d o i t opt → o ≠ d →
      Tail σ (d, x, opt) (.instr j) c' →
      Tail σ (d, x, none) (.seq (.instr i) (.instr j)) (.seq (.instr (.copy o r)) c')

/-- The state of an activation: the temporaries agree below the function's
bound except for the address temporaries of patterns under way, which hold
the address of a registerised variable in the source; the source's other
temporaries are good; the scope matches the variables. -/
structure LevelOK (R : AllocId → Bool) (ctx : Ctx Stmt) (m : Mem) (fd : Flat.FunDef)
    (own : AllocId → Prop) (σ : Subst) (env : Env) (n : Nat) (H : List Pend)
    (tmp tmp' : Temps) : Prop where
  temps : ∀ t, t < fd.body.bound → t ∉ H.map Prod.fst → tmp' t = tmp t
  good : ∀ t, t ∉ H.map Prod.fst → VG R m (tmp t)
  pend : ∀ p ∈ H, (σ.find p.2.1).isSome ∧ (∃ q, env.lookup p.2.1 = some q ∧ tmp p.1 = .ptr q) ∧
    ∀ o lk, p.2.2 = some (o, lk) → (tmp o).hasKind lk
  align : Align R ctx m tmp' fd.body.bound own σ env
  below : ∀ r ∈ regTemps σ, r < n
  base : fd.body.bound ≤ n

mutual

/-- `MatchK R ctx m fd L σ env n H k k'`: the frames `k` of the source and
`k'` of the target, up to the return frame of the function `fd`, wait at a
point with scope `σ` (next temporary `n`) and variables `env`, with the
patterns `H` under way. The activation owns the allocations from `L` on. -/
inductive MatchK (R : AllocId → Bool) (ctx : Ctx Stmt) (m : Mem) :
    Flat.FunDef → Nat → Subst → Env → Nat → List Pend → Cont → Cont → Prop
  | retF {fd L env ids k k'} : MatchStack R ctx m L k k' →
      MatchK R ctx m fd L [] env fd.body.bound [] (.retF fd ids :: k) (.retF (trFun fd) ids :: k')
  | blockF {fd L σ0 env0 n0 σ env n ids k k'} (σn : Subst) (en : Env) :
      MatchK R ctx m fd L σ0 env0 n0 [] k k' → σ = σn ++ σ0 → env = en ++ env0 →
      σn.length = en.length → (∀ r ∈ regTemps σ0, r < n0) → fd.body.bound ≤ n0 →
      MatchK R ctx m fd L σ env n [] (.blockF ids :: k) (.blockF ids :: k')
  | catchF {fd L σ env n s k k'} : SOK fd σ s → MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.catchF env s :: k) (.catchF env (trStmt σ n s) :: k')
  | seqF {fd L σ env n s2 k k'} : SOK fd σ s2 → MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.seqF env s2 :: k) (.seqF env (trStmt σ n s2) :: k')
  | whileF {fd L σ env n c t body k k'} : SOK fd σ (.while c t body) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.whileF env c t body :: k)
        (.whileF env (trCode σ c) t (trStmt σ n body) :: k')
  | doWhileF {fd L σ env n body c t k k'} : SOK fd σ (.doWhile body c t) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.doWhileF env body c t :: k)
        (.doWhileF env (trStmt σ n body) (trCode σ c) t :: k')
  | forF {fd L σ env n cond st body k k'} : SOK fd σ (.for cond st body) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.forF env cond st body :: k)
        (.forF env (trTest σ cond) (st.map (trCode σ)) (trStmt σ n body) :: k')
  | switchBodyF {fd L σ env n k k'} : MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.switchBodyF :: k) (.switchBodyF :: k')
  | codeSeqF {fd L σ env n H c k k'} : COK fd σ H c → MatchK R ctx m fd L σ env n H k k' →
      MatchK R ctx m fd L σ env n H (.codeSeqF env c :: k) (.codeSeqF env (trCode σ c) :: k')
  | iteF {fd L σ env n t s1 s2 k k'} : SOK fd σ s1 → SOK fd σ s2 → t < fd.body.bound →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.iteF env t s1 s2 :: k)
        (.iteF env t (trStmt σ n s1) (trStmt σ n s2) :: k')
  | whileCondF {fd L σ env n c t body k k'} : SOK fd σ (.while c t body) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.whileCondF env c t body :: k)
        (.whileCondF env (trCode σ c) t (trStmt σ n body) :: k')
  | doWhileCondF {fd L σ env n body c t k k'} : SOK fd σ (.doWhile body c t) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.doWhileCondF env body c t :: k)
        (.doWhileCondF env (trStmt σ n body) (trCode σ c) t :: k')
  | forCondF {fd L σ env n c t st body k k'} : SOK fd σ (.for (some (c, t)) st body) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.forCondF env c t st body :: k)
        (.forCondF env (trCode σ c) t (st.map (trCode σ)) (trStmt σ n body) :: k')
  | forStepF {fd L σ env n cond st body k k'} : SOK fd σ (.for cond st body) →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.forStepF env cond st body :: k)
        (.forStepF env (trTest σ cond) (st.map (trCode σ)) (trStmt σ n body) :: k')
  | switchF {fd L σ env n t body k k'} : SOK fd σ body → t < fd.body.bound →
      MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.switchF env t body :: k)
        (.switchF env t (trStmt σ n body) :: k')
  | returnF {fd L σ env n t k k'} : t < fd.body.bound → MatchK R ctx m fd L σ env n [] k k' →
      MatchK R ctx m fd L σ env n [] (.returnF t :: k) (.returnF t :: k')
  /-- The end of a pattern waits for the code before it. -/
  | patF {fd L σ env n H p c c' k k'} : Tail σ p c c' → COK fd σ H c →
      MatchK R ctx m fd L σ env n H k k' →
      MatchK R ctx m fd L σ env n (p :: H) (.codeSeqF env c :: k) (.codeSeqF env c' :: k')

/-- `MatchStack R ctx m U k k'`: suspended callers, owning allocations
below `U`. -/
inductive MatchStack (R : AllocId → Bool) (ctx : Ctx Stmt) (m : Mem) : Nat → Cont → Cont → Prop
  | nil {U} : MatchStack R ctx m U [] []
  | resumeF {U fd L σ env n H d tmp tmp' k k'} : MatchK R ctx m fd L σ env n H k k' →
      LevelOK R ctx m fd (fun i => L ≤ i ∧ i < U) σ env n H tmp tmp' →
      d < fd.body.bound → ¬ Hides H d → L ≤ U →
      MatchStack R ctx m U (.resumeF d tmp :: k) (.resumeF d tmp' :: k')

end

/-- The current activation: its frames wait with the patterns `HK` under
way, and its temporaries have the patterns `HL` under way. -/
def Cur (R : AllocId → Bool) (ctx : Ctx Stmt) (m : Mem) (fd : Flat.FunDef) (L : Nat)
    (σ : Subst) (env : Env) (n : Nat) (HK HL : List Pend) (tmp tmp' : Temps) (k k' : Cont) :
    Prop :=
  MatchK R ctx m fd L σ env n HK k k' ∧ LevelOK R ctx m fd (L ≤ ·) σ env n HL tmp tmp' ∧
    L ≤ m.allocs.length

/-- `RSt R ctx m s s'`: the source state `s` and the target state `s'` match.
Inside a pattern, the source takes steps the target does not (`pre1` to
`pre3`), and the target catches up at its end (`tail`, `reading`). -/
inductive RSt (R : AllocId → Bool) (ctx : Ctx Stmt) (m : Mem) : State → State → Prop
  | stmt {fd L σ env n s tgt tmp tmp' k k'} : SOK fd σ s →
      Cur R ctx m fd L σ env n [] [] tmp tmp' k k' →
      RSt R ctx m (.stmt env s tgt tmp k) (.stmt env (trStmt σ n s) tgt tmp' k')
  | code {fd L σ env n H c tmp tmp' k k'} : COK fd σ H c →
      Cur R ctx m fd L σ env n H H tmp tmp' k k' →
      RSt R ctx m (.code env c tmp k) (.code env (trCode σ c) tmp' k')
  | out {fd L σ env n H o tmp tmp' k k'} : Cur R ctx m fd L σ env n H H tmp tmp' k k' →
      (H = [] ∨ o = .normal) → OutG R m o →
      RSt R ctx m (.out o tmp k) (.out o tmp' k')
  | pre1 {fd L σ env n H d x rest tmp tmp' k k'} : (σ.find x).isSome →
      COK fd σ H (.seq (.instr (.addrOf d x)) rest) →
      Cur R ctx m fd L σ env n H H tmp tmp' k k' →
      RSt R ctx m (.code env (.instr (.addrOf d x)) tmp (.codeSeqF env rest :: k))
        (.code env (trCode σ (.seq (.instr (.addrOf d x)) rest)) tmp' k')
  | pre2 {fd L σ env n H d x rest tmp tmp' k k'} : (σ.find x).isSome →
      COK fd σ H (.seq (.instr (.addrOf d x)) rest) →
      Cur R ctx m fd L σ env n H ((d, x, none) :: H) tmp tmp' k k' →
      RSt R ctx m (.out .normal tmp (.codeSeqF env rest :: k))
        (.code env (trCode σ (.seq (.instr (.addrOf d x)) rest)) tmp' k')
  | pre3 {fd L σ env n H d x rest tmp tmp' k k'} : (σ.find x).isSome →
      COK fd σ H (.seq (.instr (.addrOf d x)) rest) →
      Cur R ctx m fd L σ env n H ((d, x, none) :: H) tmp tmp' k k' →
      RSt R ctx m (.code env rest tmp k)
        (.code env (trCode σ (.seq (.instr (.addrOf d x)) rest)) tmp' k')
  | reading {fd L σ env n H d x r t o i opt j c' tmp tmp' k k'} : σ.find x = some (r, t) →
      Rd d o i t opt → o ≠ d → o < fd.body.bound → ¬ Hides H o →
      Tail σ (d, x, opt) (.instr j) c' → COK fd σ H (.instr j) →
      Cur R ctx m fd L σ env n H ((d, x, none) :: H) tmp tmp' k k' →
      RSt R ctx m (.code env (.instr i) tmp (.codeSeqF env (.instr j) :: k))
        (.code env (.instr (.copy o r)) tmp' (.codeSeqF env c' :: k'))
  | tail {fd L σ env n H p c c' tmp tmp' k k'} : Tail σ p c c' → COK fd σ H c →
      Cur R ctx m fd L σ env n H (p :: H) tmp tmp' k k' →
      RSt R ctx m (.code env c tmp k) (.code env c' tmp' k')
  | call {U fty fv vs k k'} : MatchStack R ctx m U k k' → U ≤ m.allocs.length → VG R m fv →
      (∀ v ∈ vs, VG R m v) → RSt R ctx m (.call fty fv vs k) (.call fty fv vs k')
  | ret {U v k k'} : MatchStack R ctx m U k k' → U ≤ m.allocs.length → VG R m v →
      RSt R ctx m (.ret v k) (.ret v k')

/-! ## The measure: the source's steps inside a pattern -/

def csz : Code → Nat
  | .skip | .instr _ | .exit _ => 1
  | .seq c1 c2 => csz c1 + csz c2 + 2
  | .ite _ c1 c2 => csz c1 + csz c2 + 1

def kw : Cont → Nat
  | [] => 0
  | .codeSeqF _ c :: k => csz c + 1 + kw k
  | _ :: k => kw k

def measure : State → Nat
  | .code _ c _ k => csz c + kw k
  | .out _ _ k => kw k
  | _ => 0

/-! ## Changes of memory -/

/-- A step's change of memory and `R`: allocations are only added, and `R`
only grows by fresh allocations. -/
structure Trans (R R1 : AllocId → Bool) (m m1 : Mem) : Prop where
  sub : ∀ j, R j = true → R1 j = true
  old : ∀ j, j < m.allocs.length → R1 j = R j
  len : m.allocs.length ≤ m1.allocs.length

/-- The registerised objects owned by `own` are unchanged. -/
def Kept (R : AllocId → Bool) (own : AllocId → Prop) (m m1 : Mem) : Prop :=
  ∀ i, R i = true → own i → (m1.allocs[i]?).map baseBytes = (m.allocs[i]?).map baseBytes

theorem Trans.refl (R : AllocId → Bool) (m : Mem) : Trans R R m m :=
  ⟨fun _ h => h, fun _ _ => rfl, Nat.le_refl _⟩

theorem Trans.of_len {m m1 : Mem} (h : m.allocs.length ≤ m1.allocs.length) : Trans R R m m1 :=
  ⟨fun _ h => h, fun _ _ => rfl, h⟩

theorem Kept.of_keep {m m1 : Mem} (h : Keep R m m1) (own : AllocId → Prop) : Kept R own m m1 :=
  fun i hi _ => h i hi

theorem LevelOK.transfer {R1 : AllocId → Bool} {m1 : Mem} {fd : Flat.FunDef} {σ : Subst}
    {env : Env} {n : Nat} {H : List Pend} {tmp tmp1 : Temps}
    (h : LevelOK R ctx m fd own σ env n H tmp tmp1) (ht : Trans R R1 m m1)
    (hk : Kept R own m m1) : LevelOK R1 ctx m1 fd own σ env n H tmp tmp1 :=
  { temps := h.temps
    good := fun t ht' => VG.transfer (h.good t ht') ht.old ht.len
    pend := h.pend
    align := h.align.frame ht.sub ht.old ht.len (fun _ j _ _ hR ho => hk j hR ho) (fun _ _ => rfl)
    below := h.below
    base := h.base }

theorem LevelOK.mono_own {own' : AllocId → Prop} {fd : Flat.FunDef} {σ : Subst}
    {env : Env} {n : Nat} {H : List Pend} {tmp tmp1 : Temps}
    (h : LevelOK R ctx m fd own σ env n H tmp tmp1) (ho : ∀ i, R i = true → own i → own' i) :
    LevelOK R ctx m fd own' σ env n H tmp tmp1 :=
  { h with align := h.align.mono_own ho }

mutual

theorem MatchK.transfer {R1 : AllocId → Bool} {m1 : Mem} {fd : Flat.FunDef} {L : Nat}
    {σ : Subst} {env : Env} {n : Nat} {H : List Pend} {k k' : Cont}
    (ht : Trans R R1 m m1) (hk : Kept R (· < L) m m1) :
    MatchK R ctx m fd L σ env n H k k' → MatchK R1 ctx m1 fd L σ env n H k k'
  | .retF h => .retF (MatchStack.transfer ht hk h)
  | .blockF σn en h e1 e2 e3 e4 e5 => .blockF σn en (MatchK.transfer ht hk h) e1 e2 e3 e4 e5
  | .catchF h1 h => .catchF h1 (MatchK.transfer ht hk h)
  | .seqF h1 h => .seqF h1 (MatchK.transfer ht hk h)
  | .whileF h1 h => .whileF h1 (MatchK.transfer ht hk h)
  | .doWhileF h1 h => .doWhileF h1 (MatchK.transfer ht hk h)
  | .forF h1 h => .forF h1 (MatchK.transfer ht hk h)
  | .switchBodyF h => .switchBodyF (MatchK.transfer ht hk h)
  | .codeSeqF h1 h => .codeSeqF h1 (MatchK.transfer ht hk h)
  | .iteF h1 h2 h3 h => .iteF h1 h2 h3 (MatchK.transfer ht hk h)
  | .whileCondF h1 h => .whileCondF h1 (MatchK.transfer ht hk h)
  | .doWhileCondF h1 h => .doWhileCondF h1 (MatchK.transfer ht hk h)
  | .forCondF h1 h => .forCondF h1 (MatchK.transfer ht hk h)
  | .forStepF h1 h => .forStepF h1 (MatchK.transfer ht hk h)
  | .switchF h1 h2 h => .switchF h1 h2 (MatchK.transfer ht hk h)
  | .returnF h1 h => .returnF h1 (MatchK.transfer ht hk h)
  | .patF h1 h2 h => .patF h1 h2 (MatchK.transfer ht hk h)

theorem MatchStack.transfer {R1 : AllocId → Bool} {m1 : Mem} {U : Nat} {k k' : Cont}
    (ht : Trans R R1 m m1) (hk : Kept R (· < U) m m1) :
    MatchStack R ctx m U k k' → MatchStack R1 ctx m1 U k k'
  | .nil => .nil
  | .resumeF h hl hd hh hLU =>
    .resumeF (MatchK.transfer ht (fun i hi hiL => hk i hi (Nat.lt_of_lt_of_le hiL hLU)) h)
      (hl.transfer ht fun i hi ho => hk i hi ho.2) hd hh hLU

end

end safecc.Compiler.RegSim
