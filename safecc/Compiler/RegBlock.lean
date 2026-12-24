-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegFrame

/-!
# Pass 3: entering a block

Both programs allocate every declared object of a block (§6.2.4p6,
§6.8p3); the target never accesses the objects of the registerised
variables, so they join `R` while still uninitialised and the erased
memories agree. One declaration at a time, the scope of the source's
block body (`Registerise.enter`) matches its environment (`RegSim.Align`).
-/

namespace safecc.Compiler.RegBlock

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps Frame Cont State)
open Registerise
open RegMem RegAct RegProof RegSim RegStep RegFrame
open Kit (bind_ok bind_ok_of pure_ok)

variable {R : AllocId → Bool} {ctx : Ctx Stmt}

/-! ## The two folds -/

/-- One declaration of `allocObjects`. -/
def allocStep (c : Ctx Stmt) : Env × List AllocId → Ident × CType → Act (Env × List AllocId) :=
  fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf c t
    let (id, base) ← allocObject s a (freshBytes t s)
    return ((x, ⟨.alloc id, base⟩) :: env, id :: ids)

theorem allocObjects_eq (c : Ctx Stmt) (env : Env) (decls : List (Ident × CType)) :
    allocObjects c env decls = decls.foldlM (allocStep c) (env, []) := rfl

/-- One declaration of `Registerise.enter`. -/
def enterStep (decls : List (Ident × CType)) (b : Stmt) : Subst × Nat → Ident × CType → Subst × Nat :=
  fun (σ, n) (x, t) =>
    if regDecl decls b x t then ((x, some (n, t)) :: σ, n + 1) else ((x, none) :: σ, n)

theorem enter_eq (b : Stmt) (decls : List (Ident × CType)) (σ : Subst) (n : Nat) :
    enter b decls σ n = decls.foldl (enterStep decls b) (σ, n) := rfl

/-! ## Changes of `R` and memory -/

theorem _root_.safecc.Compiler.RegSim.Trans.trans {R1 R2 : AllocId → Bool} {m m1 m2 : Mem} (h1 : Trans R R1 m m1)
    (h2 : Trans R1 R2 m1 m2) : Trans R R2 m m2 :=
  ⟨fun j h => h2.sub j (h1.sub j h),
    fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.len)).trans (h1.old j hj),
    Nat.le_trans h1.len h2.len⟩

/-- The environment of `Align` refers to existing allocations. -/
theorem _root_.safecc.Compiler.RegSim.Align.env_lt {m : Mem} {tmp' : Temps} {base : Nat} {own : AllocId → Prop} {σ : Subst}
    {env : Env} (h : Align R ctx m tmp' base own σ env) :
    ∀ y q i, (y, q) ∈ env → q.prov = .alloc i → i < m.allocs.length := by
  induction h with
  | top he =>
    intro y q i hq hi
    have := he y q hq
    rw [hi] at this
    exact this.1
  | mem _ hp ih =>
    intro y q i hq hi
    rcases List.mem_cons.mp hq with e | hq
    · cases e; rw [hi] at hp; exact hp.1
    · exact ih y q i hq hi
  | reg _ _ _ _ _ _ _ ha _ _ ih =>
    intro y q i hq hi
    rcases List.mem_cons.mp hq with e | hq
    · cases e; cases hi
      exact (List.getElem?_eq_some_iff.mp ha).1
    · exact ih y q i hq hi

/-- The state of block entry after the declarations `pre`. -/
structure BInv (R0 : AllocId → Bool) (ctx : Ctx Stmt) (m0 : Mem) (L : Nat) (tmp' : Temps)
    (fd : Flat.FunDef) (σ0 : Subst) (env0 : Env) (n0 : Nat) (decls : List (Ident × CType))
    (b : Stmt) (R1 : AllocId → Bool) (m1 : Mem) (σ1 : Subst) (n1 : Nat) (env1 : Env)
    (pre : List (Ident × CType)) : Prop where
  ok : Ok R1 m1
  tr : Trans R0 R1 m0 m1
  old : ∀ j, j < m0.allocs.length → m1.allocs[j]? = m0.allocs[j]?
  align : Align R1 ctx m1 tmp' fd.body.bound (L ≤ ·) σ1 env1
  split : ∃ σn en, σ1 = σn ++ σ0 ∧ env1 = en ++ env0 ∧ σn.length = en.length
  below : ∀ r ∈ regTemps σ1, r < n1
  mono : n0 ≤ n1
  sok : ∀ x r t, σ1.find x = some (r, t) →
    okStmt x t b = true ∨ (σ0.find x = some (r, t) ∧ ∀ t', (x, t') ∉ pre)

section Step

variable {R0 : AllocId → Bool} {m0 : Mem} {L : Nat} {tmp' : Temps} {fd : Flat.FunDef}
  {σ0 : Subst} {env0 : Env} {n0 : Nat} {decls : List (Ident × CType)} {b : Stmt}
  {R1 : AllocId → Bool} {m1 : Mem} {σ1 : Subst} {n1 : Nat} {env1 : Env}
  {pre : List (Ident × CType)}

theorem alloc_facts {s al id base : Nat} {init : List safecc.C.MemByte} {m2 : Mem}
    (h : allocObject s al init m1 = .ok ((id, base), m2)) :
    ∃ a : safecc.C.Allocation, id = m1.allocs.length ∧ m2.allocs = m1.allocs ++ [a] ∧
      a.base = base ∧ a.size = max s 1 ∧
      a.bytes = (init ++ List.replicate (max s 1) safecc.C.MemByte.uninit).take (max s 1) ∧ a.exposed = false ∧ m1.allocs.length ≤ m2.allocs.length ∧
      (∀ j, j < m1.allocs.length → m2.allocs[j]? = m1.allocs[j]?) ∧ m2.allocs[id]? = some a := by
  obtain ⟨hid, a, hm2, hb, hs, hby, hex⟩ := allocObject_shape h
  refine ⟨a, hid, hm2, hb, hs, hby, hex, by simp [hm2], fun j hj => ?_, ?_⟩
  · rw [hm2, List.getElem?_append_left hj]
  · rw [hm2, hid, List.getElem?_append_right (Nat.le_refl _)]; simp

theorem BInv.frame_align (h : BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b R1 m1 σ1 n1 env1 pre)
    {R2 : AllocId → Bool} {m2 : Mem} (hR : ∀ j, R1 j = true → R2 j = true)
    (hR1 : ∀ j, j < m1.allocs.length → R2 j = R1 j) (hl : m1.allocs.length ≤ m2.allocs.length)
    (hold : ∀ j, j < m1.allocs.length → m2.allocs[j]? = m1.allocs[j]?) :
    Align R2 ctx m2 tmp' fd.body.bound (L ≤ ·) σ1 env1 :=
  h.align.frame hR hR1 hl (fun _ j _ _ hRj _ => by rw [hold j (h.ok.bounded j hRj)])
    fun _ _ => rfl

theorem BInv.step_mem (h : BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b R1 m1 σ1 n1 env1 pre)
    {x : Ident} {t : CType} {s al id base : Nat} {m2 : Mem}
    (ha : allocObject s al (freshBytes t s) m1 = .ok ((id, base), m2)) :
    BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b R1 m2 ((x, none) :: σ1) n1
      ((x, ⟨.alloc id, base⟩) :: env1) (pre ++ [(x, t)]) := by
  obtain ⟨a, hid, hm2, hab, hsz, hby, hex, hl, hold, hget⟩ := alloc_facts ha
  have hQ := (commQ_allocObject (R := R1) (P := fun _ => True) s al (freshBytes_good · t s)) m1 h.ok trivial
  obtain ⟨ho2, -, -, hpg⟩ := hQ.2 _ m2 ha
  obtain ⟨σn, en, e1, e2, e3⟩ := h.split
  exact
    { ok := ho2
      tr := h.tr.trans (Trans.of_len hl)
      old := fun j hj => (hold j (Nat.lt_of_lt_of_le hj h.tr.len)).trans (h.old j hj)
      align := .mem (h.frame_align (fun _ h => h) (fun _ _ => rfl) hl hold) hpg
      split := ⟨(x, none) :: σn, (x, ⟨.alloc id, base⟩) :: en, by rw [e1]; rfl, by rw [e2]; rfl,
        by simp [e3]⟩
      below := h.below
      mono := h.mono
      sok := fun y r t' hy => by
        rw [find_cons] at hy
        split at hy
        · cases hy
        · rename_i hne
          rcases h.sok y r t' hy with h1 | ⟨h1, h2⟩
          · exact .inl h1
          · refine .inr ⟨h1, fun t'' hm => ?_⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact h2 t'' hm
            · simp only [List.mem_singleton, Prod.mk.injEq] at hm; exact hne hm.1 }

theorem BInv.step_reg (hdm : DMPos ctx.dm) (hL : L ≤ m0.allocs.length)
    (hb0 : fd.body.bound ≤ n0)
    (h : BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b R1 m1 σ1 n1 env1 pre)
    {x : Ident} {t : CType} {s al id base : Nat} {m2 : Mem}
    (hsa : safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, al))
    (ha : allocObject s al (freshBytes t s) m1 = .ok ((id, base), m2)) (hreg : regDecl decls b x t = true) :
    BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b (fun j => R1 j || j == m1.allocs.length) m2
      ((x, some (n1, t)) :: σ1) (n1 + 1) ((x, ⟨.alloc id, base⟩) :: env1) (pre ++ [(x, t)]) ∧
      erase (fun j => R1 j || j == m1.allocs.length) m2 = erase R1 m2 := by
  obtain ⟨a, hid, hm2, hab, hsz, hby, hex, hl, hold, hget⟩ := alloc_facts ha
  have hrt : regType t = true ∧ okStmt x t b = true := by
    unfold regDecl at hreg
    simp only [Bool.and_eq_true] at hreg
    exact ⟨hreg.1.1, hreg.2⟩
  have hs0 := regType_size hdm hrt.1 hsa
  have hsz' : a.size = s := by omega
  have hby : a.bytes = List.replicate a.size (startByte a.size) := by
    rw [hby, freshBytes_scalar hrt.1 hs0, hsz]
  obtain ⟨ho2, he⟩ := Ok.add h.ok hm2 hby hex
  obtain ⟨σn, en, e1, e2, e3⟩ := h.split
  have hR1 : ∀ j, j < m1.allocs.length → (R1 j || j == m1.allocs.length) = R1 j := fun j hj => by
    simp [Nat.ne_of_lt hj]
  have hobj : RegObj ctx t (tmp' n1) a := by
    refine regObj_uninit _ hdm hrt.1 fun s' al' hs' => ?_
    rw [hsa] at hs'
    cases hs'
    obtain ⟨s0, hs1⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
    exact ⟨List.replicate s0 (startByte s), by
      rw [hby, hsz', List.take_replicate, Nat.min_self, hs1, List.replicate_succ]⟩
  refine ⟨{ ok := ho2
            tr := h.tr.trans ⟨fun j hj => by simp [hj], hR1, hl⟩
            old := fun j hj => (hold j (Nat.lt_of_lt_of_le hj h.tr.len)).trans (h.old j hj)
            align := .reg (h.frame_align (fun j hj => by simp [hj]) hR1 hl hold) hrt.1
              (Nat.le_trans hb0 h.mono) (fun hm => Nat.lt_irrefl _ (h.below _ hm))
              (by simp [hid]) (by show L ≤ id; rw [hid]; exact Nat.le_trans hL h.tr.len)
              (fun y q hq e => by
                have := h.align.env_lt y q id hq e
                rw [hid] at this; exact Nat.lt_irrefl _ this)
              hget hab hobj
            split := ⟨(x, some (n1, t)) :: σn, (x, ⟨.alloc id, base⟩) :: en, by rw [e1]; rfl,
              by rw [e2]; rfl, by simp [e3]⟩
            below := fun r hr => by
              simp only [regTemps, List.mem_cons] at hr
              rcases hr with rfl | hr
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (h.below r hr)
            mono := Nat.le_succ_of_le h.mono
            sok := fun y r t' hy => by
              rw [find_cons] at hy
              split at hy
              · rename_i hxy; cases hy; subst hxy; exact .inl hrt.2
              · rename_i hne
                rcases h.sok y r t' hy with h1 | ⟨h1, h2⟩
                · exact .inl h1
                · refine .inr ⟨h1, fun t'' hm => ?_⟩
                  rcases List.mem_append.mp hm with hm | hm
                  · exact h2 t'' hm
                  · simp only [List.mem_singleton, Prod.mk.injEq] at hm; exact hne hm.1 }, he⟩

end Step

/-- Block entry: the target allocates the same objects, and the erased
memories agree once the registerised objects join `R`. -/
theorem block_fold {R0 : AllocId → Bool} {m0 : Mem} {L : Nat} {tmp' : Temps} {fd : Flat.FunDef}
    {σ0 : Subst} {env0 : Env} {n0 : Nat} {decls : List (Ident × CType)} {b : Stmt}
    (hdm : DMPos ctx.dm) (hL : L ≤ m0.allocs.length) (hb0 : fd.body.bound ≤ n0) :
    ∀ (ds pre : List (Ident × CType)) (R1 : AllocId → Bool) (m1 : Mem) (σ1 : Subst) (n1 : Nat)
      (env1 : Env) (ids1 : List AllocId) (r : Env × List AllocId) (mF : Mem),
    BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b R1 m1 σ1 n1 env1 pre →
    ds.foldlM (allocStep ctx) (env1, ids1) m1 = .ok (r, mF) →
    ∃ RF, ds.foldlM (allocStep ctx) (env1, ids1) (erase R1 m1) = .ok (r, erase RF mF) ∧
      BInv R0 ctx m0 L tmp' fd σ0 env0 n0 decls b RF mF
        (ds.foldl (enterStep decls b) (σ1, n1)).1 (ds.foldl (enterStep decls b) (σ1, n1)).2 r.1
        (pre ++ ds)
  | [], pre, R1, m1, σ1, n1, env1, ids1, r, mF, h, hf => by
    obtain ⟨e1, e2⟩ := pure_ok hf
    subst e1 e2
    exact ⟨R1, rfl, by simpa using h⟩
  | (x, t) :: ds, pre, R1, m1, σ1, n1, env1, ids1, r, mF, h, hf => by
    rw [List.foldlM_cons] at hf ⊢
    obtain ⟨r1, m2, h1, h2⟩ := bind_ok hf
    obtain ⟨⟨s, al⟩, m1', hsz, h3⟩ := bind_ok h1
    obtain ⟨hsa, e1⟩ := sizeAlignOf_ok hsz
    subst m1'
    obtain ⟨⟨id, base⟩, m2', hal, h4⟩ := bind_ok h3
    obtain ⟨e2, e3⟩ := pure_ok h4
    subst r1 m2'
    have hQ := (commQ_allocObject (R := R1) (P := fun _ => True) s al (freshBytes_good · t s)) m1 h.ok trivial
    have et : allocStep ctx (env1, ids1) (x, t) (erase R1 m1) =
        .ok (((x, ⟨.alloc id, base⟩) :: env1, id :: ids1), erase R1 m2) :=
      bind_ok_of (sizeAlignOf_some hsa _) (bind_ok_of (hQ.1.trans (by rw [hal]; rfl)) rfl)
    have hpre : pre ++ (x, t) :: ds = (pre ++ [(x, t)]) ++ ds := by simp
    cases hreg : regDecl decls b x t
    · have h' := h.step_mem (x := x) (t := t) hal
      obtain ⟨RF, e, hF⟩ := block_fold hdm hL hb0 ds _ _ _ _ _ _ _ r mF h' h2
      refine ⟨RF, bind_ok_of et e, ?_⟩
      simp only [List.foldl_cons, enterStep, hreg, Bool.false_eq_true, ↓reduceIte, hpre]
      exact hF
    · obtain ⟨h', he⟩ := h.step_reg hdm hL hb0 hsa hal hreg
      obtain ⟨RF, e, hF⟩ := block_fold hdm hL hb0 ds _ _ _ _ _ _ _ r mF h' h2
      rw [he] at e
      refine ⟨RF, bind_ok_of et e, ?_⟩
      simp only [List.foldl_cons, enterStep, hreg, ↓reduceIte, hpre]
      exact hF

end safecc.Compiler.RegBlock
