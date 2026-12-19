-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Fun

/-!
# Translation units of the fragment

What `lunit` reads from each external declaration of a translation unit
(`lunit_decl`, `lunit_fn`), and what it then says of the functions and
the objects of the unit: their identifiers are distinct and declared by
no declaration before them (§6.9p3, p5, §6.7p3), none is a name of the
implementation, and each is of the fragment in its scope (§6.2.1p4,
p7). A definition of a structure or union type (`ltagDecl`, §6.7.2.1,
§6.7.2.3p6) declares no identifier; a declaration of enumeration
constants (`lenumDecl`, §6.7.2.2) declares neither a function nor an
object.
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel}

theorem bind_ids_ne {σ : PEnv} {x y : String} {d : PDen} (h : y ≠ x) :
    (σ.bind x d).ids y = σ.ids y := by
  simp [PEnv.bind, h]

theorem bind_ids_self {σ : PEnv} {x : String} {d : PDen} : (σ.bind x d).ids x = some d := by
  simp [PEnv.bind]

/-! ## Definitions of structure and union types -/

theorem names_sublist (σ : PEnv) : ∀ ms : List LMem,
    (ms.filterMap LMem.name?).Sublist (ms.flatMap (LMem.names σ))
  | [] => List.Sublist.slnil
  | .plain x t c :: ms => by
    simpa [LMem.name?, LMem.names] using names_sublist σ ms
  | .bits x k w :: ms => by
    cases x with
    | none =>
      simp only [List.filterMap_cons, LMem.name?, LMem.names, List.flatMap_cons, Option.toList,
        List.nil_append]
      exact names_sublist σ ms
    | some y => simpa [LMem.name?, LMem.names] using names_sublist σ ms
  | .anon t :: ms => by
    simp only [List.filterMap_cons, LMem.name?, List.flatMap_cons]
    exact (names_sublist σ ms).trans (List.sublist_append_right _ _)

theorem defCore_some {σ σ1 : PEnv} {k : CompositeKind} {y c : String}
    {ms : List LMem} (h : σ.defCore dm k y c ms = some σ1) :
    implTag c = false ∧
    (∀ m ∈ ms, lmemOk dm σ.tags m = true) ∧ (ms.filterMap LMem.name?).Nodup ∧
    ∃ p E, lpack dm σ.tags (k == .union) {} ms = some p ∧
      TypeEnv.define dm σ.tags { kind := k, tag := c, members := p.final, align := p.align } =
        some E ∧
      σ1 = { σ with
        tags := E
        stags := fun z => if z = y then some (k, c) else σ.stags z
        cq := fun k' tg f =>
          if k' = k ∧ tg = c then (((plainsOf ms).lookup f).map (·.2)).getD false
          else σ.cq k' tg f
        bits := if p.bfs.isEmpty then σ.bits else ((k, c), p.bfs) :: σ.bits } := by
  unfold PEnv.defCore at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    split at h
    · rename_i p hp
      obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hc.1.1, hc.1.2, (names_sublist σ ms).nodup hc.2, p, E, hp, hE, rfl⟩
    · cases h
  · cases h

/-- What `lfields` reads from one member declaration (§6.7.2.1p1): the
identifiers in scope after it, with the type it defines, if any
(§6.2.1p4), and its member. -/
def lfstep (dm : DataModel) (σ : PEnv) : Ast.StructDecl → Option (PEnv × LMem)
  | .field specs ds =>
    match (match specs with
      | [.su u tag ms] =>
        (ldefine dm σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) with
    | some (σ1, d) =>
      match lfield σ1.stags σ1.tds d with
      | some m => if lmemOk dm σ1.tags m then some (σ1, m) else none
      | none => none
    | none => none
  | .assert .. => none

theorem lfields_cons_eq (σ : PEnv) (d : Ast.StructDecl) (rest : List Ast.StructDecl) :
    lfields dm σ (d :: rest) =
      (lfstep dm σ d).bind fun r => (lfields dm r.1 rest).map fun r' => (r'.1, r.2 :: r'.2) := by
  cases d with
  | assert => simp [lfields, lfstep]
  | field specs ds =>
    have hsimp : ∀ (σ1 : PEnv) (d : Ast.StructDecl), (match lfield σ1.stags σ1.tds d with
        | some m => if lmemOk dm σ1.tags m then
            (lfields dm σ1 rest).map fun (r : PEnv × List LMem) => (r.1, m :: r.2) else none
        | none => none) = ((match lfield σ1.stags σ1.tds d with
          | some m => if lmemOk dm σ1.tags m then some (σ1, m) else none
          | none => none).bind fun (r : PEnv × LMem) =>
            (lfields dm r.1 rest).map fun (r' : PEnv × List LMem) => (r'.1, r.2 :: r'.2)) := by
      intro σ1 d
      cases lfield σ1.stags σ1.tds d with
      | none => rfl
      | some m => simp only; split <;> simp
    by_cases hn : ∃ u tag ms, specs = [.su u tag ms]
    · obtain ⟨u, tag, ms, rfl⟩ := hn
      rw [lfields.eq_2]
      simp only [lfstep]
      cases ldefine dm σ u tag ms with
      | none => rfl
      | some σ1 => exact hsimp σ1 _
    · rw [lfields.eq_3 _ _ _ _ _ (fun u tag ms h => hn ⟨u, tag, ms, h⟩)]
      simp only [lfstep]
      have e : (match specs with
          | [.su u tag ms] =>
            (ldefine dm σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
          | _ => some (σ, .field specs ds)) = some (σ, .field specs ds) := by
        split
        · rename_i u tag ms
          exact absurd ⟨u, tag, ms, rfl⟩ hn
        · rfl
      rw [e]
      exact hsimp σ _

/-- What `lfields` reads from a member declaration: a member declaration
of the fragment, or one that defines a type (`ldefine`) and declares a
member of it, as with its name. -/
theorem lfstep_some {σ σ1 : PEnv} {d : Ast.StructDecl} {m : LMem}
    (h : lfstep dm σ d = some (σ1, m)) :
    ∃ d', lfield σ1.stags σ1.tds d' = some m ∧ lmemOk dm σ1.tags m = true ∧
      ((σ1 = σ ∧ d' = d) ∨ ∃ u tag members ds, d = .field [.su u tag members] ds ∧
        ldefine dm σ u tag members = some σ1 ∧ d' = .field [.suRef u (tagOf tag)] ds) := by
  cases d with
  | assert => simp [lfstep] at h
  | field specs ds =>
  have key : ∀ σ1 d', (match specs with
      | [.su u tag ms] =>
        (ldefine dm σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) = some (σ1, d') →
      ((σ1 = σ ∧ d' = .field specs ds) ∨ ∃ u tag members ds', Ast.StructDecl.field specs ds =
        .field [.su u tag members] ds' ∧
        ldefine dm σ u tag members = some σ1 ∧ d' = .field [.suRef u (tagOf tag)] ds') := by
    intro σ1 d' hst
    split at hst
    · rename_i u tag members
      obtain ⟨σ1', h1, he⟩ := Option.map_eq_some_iff.1 hst
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr ⟨u, tag, members, ds, rfl, h1, rfl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact .inl ⟨rfl, rfl⟩
  simp only [lfstep] at h
  generalize hst : (match specs with
      | [.su u tag ms] =>
        (ldefine dm σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) = o at h
  rcases o with _ | ⟨σ1', d'⟩
  · cases h
  · simp only at h
    rcases hm : lfield σ1'.stags σ1'.tds d' with _ | m'
    · rw [hm] at h; cases h
    · rw [hm] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨d', hm, hok, key _ d' hst⟩
      · cases h

/-- What `lfields` reads from a member declaration and those after it. -/
theorem lfields_cons {σ σ2 : PEnv} {d : Ast.StructDecl}
    {rest : List Ast.StructDecl} {ms : List LMem} (h : lfields dm σ (d :: rest) = some (σ2, ms)) :
    ∃ σ1 m ms', lfstep dm σ d = some (σ1, m) ∧
      lfields dm σ1 rest = some (σ2, ms') ∧ ms = m :: ms' := by
  rw [lfields_cons_eq] at h
  obtain ⟨⟨σ1, m⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨σ3, ms'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨σ1, m, ms', h1, h3, rfl⟩

theorem lfields_append :
    ∀ (σ : PEnv) (l1 l2 : List Ast.StructDecl),
    lfields dm σ (l1 ++ l2) = (lfields dm σ l1).bind fun r =>
      (lfields dm r.1 l2).map fun r' => (r'.1, r.2 ++ r'.2)
  | σ, [], l2 => by
    simp only [List.nil_append, lfields, Option.bind_some, List.nil_append]
    cases lfields dm σ l2 <;> simp
  | σ, d :: l1, l2 => by
    rw [List.cons_append, lfields_cons_eq, lfields_cons_eq]
    cases lfstep dm σ d with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, lfields_append r.1 l1 l2]
      cases lfields dm r.1 l1 with
      | none => rfl
      | some r1 =>
        simp only [Option.bind_some, Option.map_some]
        cases lfields dm r1.1 l2 <;> simp

mutual
/-- A definition of a structure or union type declares no identifier
(§6.7.2.3p6), even with the types its members define. -/
theorem ldefine_ids : ∀ {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm σ u tag members = some σ1 →
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call
  | σ, σ1, u, some x, members, h => by
    unfold ldefine at h
    split at h
    · split at h
      · rename_i σ' ms hf
        obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some h
        exact lfields_ids (σ := σ.openTag x _ x) (σ2 := σ') hf
      · cases h
    · cases h
  | σ, σ1, u, none, members, h => by
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some h
      exact lfields_ids (σ := ({ σ with ntag := σ.ntag + 1 } : PEnv).openTag _ _ _) (σ2 := σ') hf
    · cases h

theorem lfields_ids : ∀ {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm σ members = some (σ2, ms) →
    σ2.ids = σ.ids ∧ σ2.ret = σ.ret ∧ σ2.call = σ.call
  | σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    have h2 := lfields_ids hr
    obtain ⟨d', -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, ds, rfl, h1, -⟩
    · exact h2
    · have h1' := ldefine_ids h1
      exact ⟨h2.1.trans h1'.1, h2.2.1.trans h1'.2.1, h2.2.2.trans h1'.2.2⟩
end

theorem ltagDecl_some {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : Option (String × CType × Bool × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    ∃ u tag members ds, dcl = .decl [.su u tag members] ds ∧
      ldefine dm σ u tag members = some σ1 ∧
      ((ds = [] ∧ tag.isSome = true ∧ r = none) ∨
        (ds ≠ [] ∧ ∃ r', r = some r' ∧
          ldecl dm σ1.ecs σ1.stags (fun _ => none) (.decl [.suRef u (tagOf tag)] ds) = some r')) := by
  unfold ltagDecl at h
  split at h
  · rename_i u tag members ds
    refine ⟨u, tag, members, ds, rfl, ?_⟩
    split at h
    · rename_i σ2 h2
      split at h
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h2, .inl ⟨rfl, ht, rfl⟩⟩
      · cases h
    · rename_i dsx σ2 h2 hne
      obtain ⟨r', h3, h4⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨h2, .inr ⟨hne, r', rfl, h3⟩⟩
    · cases h
  · cases h

theorem ltagDecl_ids {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : Option (String × CType × Bool × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  obtain ⟨u, tag, members, ds, _, h2, _⟩ := ltagDecl_some h
  exact ldefine_ids h2

theorem ltdefAgain_eq {σ : PEnv} {x : String} {t : CType} {c : Bool}
    (h : ltdefAgain σ x t c = true) : σ.ids x = some (.tdef t c) := by
  unfold ltdefAgain at h
  split at h
  · rename_i t' c' he
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact he
  · cases h

theorem ltagTdef_ids {σ σ1 : PEnv} {dcl : Ast.Decl} {x : String} {t : CType} {c : Bool}
    (h : ltagTdef dm σ dcl = some (σ1, x, t, c)) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  unfold ltagTdef at h
  split at h
  · split at h
    · rename_i σ1' hd
      obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      exact ldefine_ids hd
    · cases h
  · cases h

/-! ## Types of objects declared more than once -/

theorem lfill_of (t : CType) (h : lincomplete t = false) : lfill t = t := by
  cases t with
  | array e n => cases n <;> simp_all [lincomplete, lfill]
  | _ => rfl

theorem objTy_lincomplete {E : TypeEnv} {t : CType} (h : objTy E t = true) :
    lincomplete t = false := by
  cases t with
  | array e n => cases n <;> simp_all [lincomplete, objTy]
  | _ => rfl

theorem ldeclOk_lincomplete {σ : PEnv} {x : String} {t : CType} (h : ldeclOk dm σ x t = true) :
    lincomplete t = false := by
  simp only [ldeclOk, Bool.and_eq_true] at h
  exact objTy_lincomplete h.1.2

theorem lcomposite_of {t t' : CType} (h : lincomplete t = false) : lcomposite t t' = t := by
  simp [lcomposite, h]

/-- Compatible complete types are the same type (§6.2.7p1, §6.7.6.2p6). -/
theorem lcompat_eq {t t' : CType} (h : lcompat t t' = true) (h1 : lincomplete t = false)
    (h2 : lincomplete t' = false) : t = t' := by
  cases t with
  | array e n =>
    cases t' with
    | array e' n' =>
      simp only [lcompat, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      cases n <;> cases n' <;> simp_all [lincomplete]
    | _ => simp [lcompat] at h
  | _ => simpa [lcompat] using h

/-- The composite of compatible types the second of which is complete is
that type (§6.2.7p3). -/
theorem lcomposite_complete {t t' : CType} (h : lcompat t t' = true) (h2 : lincomplete t' = false) :
    lcomposite t t' = t' := by
  unfold lcomposite
  split
  · rfl
  · rename_i h1
    exact lcompat_eq h (by simpa using h1) h2

/-! ## What `lunit` reads from an external declaration -/

theorem ldeclOk_bind {σ : PEnv} {y x : String} {d : PDen} {t : CType} :
    ldeclOk dm (σ.bind y d) x t = ldeclOk dm σ x t := rfl

theorem lupd_name (x : String) (C : CType) (init : Option Ast.Init) (σ' : PEnv) (ext : Bool)
    (p : LObj × Bool) : (lupd x C init σ' ext p).1.name = p.1.name := by
  unfold lupd; split <;> rfl

theorem lupd_names (x : String) (C : CType) (init : Option Ast.Init) (σ' : PEnv) (ext : Bool)
    (os : List (LObj × Bool)) : (os.map (lupd x C init σ' ext)).map (·.1.name) = os.map (·.1.name) := by
  simp [List.map_map, Function.comp_def, lupd_name]

/-- The object a declaration at file scope declares, of the identifier
`x`, the type `t`, `const`-qualified if `c`, with the initializer
`init`, with `extern` if `ext`, where the identifiers in scope `σ1` are
those of `σ`, or those after the definition of the structure or union
type the declaration defines (§6.7.2.3p6). -/
def LObjDecl (dm : DataModel) (σ : PEnv) (dcl : Ast.Decl) (σ1 : PEnv)
    (r : String × CType × Bool × Option Ast.Init × Bool) : Prop :=
  lprotoOf σ.stags σ.tds dcl = none ∧
    ((lfileDecl dm σ.ecs σ.stags σ.tds dcl = some r ∧ σ1 = σ) ∨
      (lfileDecl dm σ.ecs σ.stags σ.tds dcl = none ∧ r.2.2.2.2 = false ∧
        ltagDecl dm σ dcl = some (σ1, some (r.1, r.2.1, r.2.2.1, r.2.2.2.1))))

theorem LObjDecl.ids {σ σ1 : PEnv} {dcl : Ast.Decl} {r : String × CType × Bool × Option Ast.Init × Bool}
    (h : LObjDecl dm σ dcl σ1 r) : σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  rcases h.2 with ⟨_, rfl⟩ | ⟨_, _, h⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ltagDecl_ids h

variable {frame : String → Nat} {ptrs : String → Pointer}

/-- What `lobjDecl` does: the first declaration of the identifier
(`lnewObj`), or another declaration of the object it denotes
(`lredecl`, §6.2.2p2, §6.7p4, §6.2.7p3). -/
theorem lobjDecl_some {σ σ1 : PEnv} {os os1 : List (LObj × Bool)} {x : String} {t : CType}
    {c : Bool} {init : Option Ast.Init} {ext : Bool}
    (h : lobjDecl dm ptrs σ os x t c init ext = some (σ1, os1)) :
    (σ.ids x = none ∧
      ldeclOk dm σ x (if init.isSome then ldim dm (σ.ecsIn x) σ.tags t init else lfill (ldim dm (σ.ecsIn x) σ.tags t init))
        = true ∧
      init.all (linitIOk dm (σ.bind x (.obj t c (ptrs x))) (ldim dm (σ.ecsIn x) σ.tags t init)) = true ∧
      init.all (lstaticOk (ldim dm (σ.ecsIn x) σ.tags t init)) = true ∧ implName x = false ∧
      σ1 = σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags t init) c (ptrs x)) ∧
      os1 = os ++ [({ name := x, ty := ldim dm (σ.ecsIn x) σ.tags t init, init := init,
                      σ := σ.bind x (.obj t c (ptrs x)), const := c }, !ext)]) ∨
    (∃ T0 p0, σ.ids x = some (.obj T0 c p0) ∧ lcompat T0 (ldim dm (σ.ecsIn x) σ.tags t init) = true ∧
      ldeclOk dm σ x (if init.isSome then ldim dm (σ.ecsIn x) σ.tags t init
        else lfill (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags t init))) = true ∧
      init.all (linitIOk dm (σ.bind x (.obj (lcomposite T0 t) c (ptrs x)))
        (ldim dm (σ.ecsIn x) σ.tags t init)) = true ∧
      init.all (lstaticOk (ldim dm (σ.ecsIn x) σ.tags t init)) = true ∧
      (init.isSome = true → ∀ p ∈ os, p.1.name = x → p.1.init = none) ∧
      σ1 = σ.bind x (.obj (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags t init)) c (ptrs x)) ∧
      os1 = os.map (lupd x (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags t init)) init
        (σ.bind x (.obj (lcomposite T0 t) c (ptrs x))) ext)) := by
  unfold lobjDecl at h
  split at h
  · rename_i hx
    unfold lnewObj at h
    dsimp only at h
    rw [Option.ite_none_right_eq_some] at h
    obtain ⟨hc, h⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨hx, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, rfl, rfl⟩
  · rename_i T0 c0 p0 hx
    unfold lredecl at h
    dsimp only at h
    rw [Option.ite_none_right_eq_some] at h
    obtain ⟨hc, h⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine .inr ⟨T0, p0, hx, h1, h2, h3, h4, fun hi p hp hn => ?_, rfl, rfl⟩
    rw [hi] at h5
    simp only [Bool.true_and, List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
      Option.isSome_iff_ne_none, not_and, Decidable.not_not] at h5
    exact h5 p hp hn
  · cases h

/-- What `lunitA` reads from a declaration at file scope: a declaration of
a function that is not a definition, of a new identifier or of one
declared as the same function; a declaration of an object (`LObjDecl`,
`lobjDecl`); or the definition of a structure or union type without a
declarator. -/
theorem lunitA_decl {σ : PEnv} {os : List (LObj × Bool)} {l : Nat} {dcl : Ast.Decl}
    {rest : Ast.TransUnit} {fs : List (String × LFun)} {os' : List LObj}
    (h : lunitA dm frame ptrs σ os (.decl l dcl :: rest) = some (fs, os')) :
    (∃ x ret tys, lprotoOf σ.stags σ.tds dcl = some (x, ret, tys) ∧
      ((σ.ids x = none ∧ lunitA dm frame ptrs (σ.bind x (.fn x ret tys)) os rest = some (fs, os') ∧
          ∃ f, fs.lookup x = some f ∧ f.ret = ret ∧ f.params.map (·.2) = tys) ∨
        ((σ.ids x).isSome = true ∧ ldeclared σ x ret tys = true ∧
          lunitA dm frame ptrs σ os rest = some (fs, os')))) ∨
    (∃ σ1 x t c init ext σ2 os2, LObjDecl dm σ dcl σ1 (x, t, c, init, ext) ∧
      lobjDecl dm ptrs σ1 os x t c init ext = some (σ2, os2) ∧
      lunitA dm frame ptrs σ2 os2 rest = some (fs, os')) ∨
    (∃ σ1, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl dm σ.ecs σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = some (σ1, none) ∧ lunitA dm frame ptrs σ1 os rest = some (fs, os')) ∨
    (∃ σ1, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl dm σ.ecs σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = none ∧ lenumDecl dm σ dcl = some σ1 ∧
      (lenumDeclIds dcl).all (fun y => (σ.ids y).isNone) = true ∧
      lunitA dm frame ptrs σ1 os rest = some (fs, os')) ∨
    (∃ x t c, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl dm σ.ecs σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = none ∧ lenumDecl dm σ dcl = none ∧ ltdef dm σ dcl = some (x, t, c) ∧
      (σ.ids x = none ∨ σ.ids x = some (.tdef t c)) ∧
      lunitA dm frame ptrs (σ.bind x (.tdef t c)) os rest = some (fs, os')) ∨
    (∃ σ1 x t c, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl dm σ.ecs σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = none ∧ lenumDecl dm σ dcl = none ∧ ltdef dm σ dcl = none ∧
      ltagTdef dm σ dcl = some (σ1, x, t, c) ∧ σ1.ids x = none ∧
      lunitA dm frame ptrs (σ1.bind x (.tdef t c)) os rest = some (fs, os')) := by
  simp only [lunitA] at h
  split at h
  · rename_i x ret tys hp
    split at h
    · rename_i hx
      simp only [Option.isNone_iff_eq_none] at hx
      obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · rename_i f hf
        split at h2
        · rename_i hc
          cases h2
          exact .inl ⟨x, ret, tys, hp, .inl ⟨hx, h1, f, hf, hc.1, hc.2⟩⟩
        · cases h2
      · cases h2
    · rename_i hx
      split at h
      · rename_i hd
        simp only [Option.isNone_iff_eq_none] at hx
        exact .inl ⟨x, ret, tys, hp, .inr ⟨Option.isSome_iff_ne_none.2 hx, hd, h⟩⟩
      · cases h
  · rename_i hp
    split at h
    · rename_i x t c init ext hd
      split at h
      · rename_i σ2 os2 ho
        exact .inr (.inl ⟨σ, x, t, c, init, ext, σ2, os2, ⟨hp, .inl ⟨hd, rfl⟩⟩, ho, h⟩)
      · cases h
    · rename_i hd
      split at h
      · rename_i σ1 ht
        exact .inr (.inr (.inl ⟨σ1, hp, hd, ht, h⟩))
      · rename_i σ1 x t c init ht
        split at h
        · rename_i σ2 os2 ho
          exact .inr (.inl ⟨σ1, x, t, c, init, false, σ2, os2, ⟨hp, .inr ⟨hd, rfl, ht⟩⟩, ho, h⟩)
        · cases h
      · rename_i ht
        split at h
        · rename_i σ1 he
          split at h
          · rename_i hf
            exact .inr (.inr (.inr (.inl ⟨σ1, hp, hd, ht, he, hf, h⟩)))
          · cases h
        · rename_i he
          split at h
          · rename_i x t c htd
            split at h
            · rename_i hx
              simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hx
              exact .inr (.inr (.inr (.inr (.inl ⟨x, t, c, hp, hd, ht, he, htd,
                hx.imp_right ltdefAgain_eq, h⟩))))
            · cases h
          · rename_i htd
            split at h
            · rename_i σ1 x t c htt
              split at h
              · rename_i hx
                simp only [Option.isNone_iff_eq_none] at hx
                exact .inr (.inr (.inr (.inr (.inr ⟨σ1, x, t, c, hp, hd, ht, he, htd, htt, hx, h⟩))))
              · cases h
            · cases h

/-- What `lunitA` reads from a function definition (§6.9.1): a definition
with a prototype, of a new identifier or of one declared as the same
function. -/
theorem lunitA_fn {σ : PEnv} {os : List (LObj × Bool)} {l : Nat} {specs : List Ast.Spec}
    {d : Ast.Declarator} {kr : List Ast.Decl} {body : List Ast.BlockItem} {rest : Ast.TransUnit}
    {fs : List (String × LFun)} {os' : List LObj}
    (h : lunitA dm frame ptrs σ os (.fn l specs d kr body :: rest) = some (fs, os')) :
    kr = [] ∧ ∃ x ret params fs', lfunDecl dm σ.ecs σ.stags σ.tds specs d = some (x, ret, params) ∧
      ((σ.ids x).isNone || ldeclared σ x ret (params.map (·.2))) = true ∧
      lfunOk dm (σ.bind x (.fn x ret (params.map (·.2)))) ret params body = true ∧
      implName x = false ∧
      lunitA dm frame ptrs (tagsS dm (σ.bind x (.fn x ret (params.map (·.2)))) (.compound body))
        os rest = some (fs', os') ∧
      x ∉ fs'.map (·.1) ∧
      fs = (x, LFun.mk (σ.bind x (.fn x ret (params.map (·.2)))) ret params body (frame x)) ::
        fs' := by
  cases kr with
  | cons _ _ => simp [lunitA] at h
  | nil =>
    refine ⟨rfl, ?_⟩
    simp only [lunitA] at h
    split at h
    · rename_i x ret params hd
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨x, ret, params, r.1, hd, hc.1.1, hc.1.2, hc.2, h1, hx, rfl⟩
      · cases h
    · cases h

theorem lunitA_nil {σ : PEnv} {os : List (LObj × Bool)} {fs : List (String × LFun)}
    {os' : List LObj} (h : lunitA dm frame ptrs σ os [] = some (fs, os')) :
    fs = [] ∧ os.all (·.2) = true ∧ os' = os.map fun p => { p.1 with ty := lfill p.1.ty } := by
  simp only [lunitA, lfinish] at h
  split at h
  · rename_i ha
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, ha, h.2.symm⟩
  · cases h

/-! ## The functions and objects of a translation unit -/

/-- The function definitions of a translation unit of the fragment have
distinct identifiers (§6.9p3, p5). -/
theorem lunitA_names :
    ∀ (tu : Ast.TransUnit) (σ : PEnv) (os : List (LObj × Bool)) (fs : List (String × LFun))
      (os' : List LObj), lunitA dm frame ptrs σ os tu = some (fs, os') → (fs.map (·.1)).Nodup
  | [], _, _, fs, os', h => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp
  | .decl _ _ :: rest, _, _, _, _, h => by
    rcases lunitA_decl h with ⟨_, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, h1⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ <;>
    exact lunitA_names rest _ _ _ _ h1
  | .fn .. :: rest, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, _, h1, hx, rfl⟩ := lunitA_fn h
    exact List.nodup_cons.2 ⟨hx, lunitA_names rest _ _ _ _ h1⟩

/-- The functions `lunitA` reads from a translation unit: each takes the
frame `frame` gives for its identifier, and is of the fragment. -/
theorem lunitA_mem :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
    ∀ x f, fs.lookup x = some f → f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.body = true
  | _, _, [], fs, os', h, x, f, hx => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp at hx
  | _, _, .decl _ _ :: _, _, _, h, x, f, hx => by
    rcases lunitA_decl h with ⟨_, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, h1⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ <;>
    exact lunitA_mem h1 x f hx
  | _, _, .fn .. :: _, _, _, h, x, f, hx => by
    obtain ⟨_, y, _, _, _, _, _, hok, _, h1, _, rfl⟩ := lunitA_fn h
    simp only [List.lookup_cons] at hx
    split at hx
    · cases hx
      simp only [beq_iff_eq] at *
      rename_i hb
      subst hb
      exact ⟨rfl, hok⟩
    · exact lunitA_mem h1 x f hx

/-- No function of a translation unit of the fragment has a name of the
implementation (`implName`): of its floating helper functions
(§7.1.3p1), or `.start`. -/
theorem lunitA_noImpl :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → ∀ y ∈ fs.map (·.1), implName y = false
  | _, _, [], fs, os', h, y, hy => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp at hy
  | _, _, .decl _ _ :: _, _, _, h, y, hy => by
    rcases lunitA_decl h with ⟨_, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, h1⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ <;>
    exact lunitA_noImpl h1 y hy
  | _, _, .fn .. :: _, _, _, h, y, hy => by
    obtain ⟨_, x, _, _, _, _, _, _, hi, h1, _, rfl⟩ := lunitA_fn h
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hi
    · exact lunitA_noImpl h1 y hy

/-- What the objects declared so far have (`lunitA`): each is denoted by
its identifier in scope, with its type and qualification, at its pointer
(§6.2.1p4); it is in a scope in which its identifier denotes an object
at its pointer (§6.2.1p7); it is of the fragment once complete
(`lfill`, §6.9.2p2); with an initializer, its type is complete
(§6.7.9p22) and the initializer is of the fragment; and its identifier
is no name of the implementation. -/
def AccOk (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) :
    Prop :=
  ∀ p ∈ os, σ.ids p.1.name = some (.obj p.1.ty p.1.const (ptrs p.1.name)) ∧
    (∃ t c, p.1.σ.ids p.1.name = some (.obj t c (ptrs p.1.name))) ∧
    ldeclOk dm p.1.σ p.1.name (lfill p.1.ty) = true ∧
    (∀ i, p.1.init = some i → lincomplete p.1.ty = false ∧ linitIOk dm p.1.σ p.1.ty i = true ∧
      lstaticOk p.1.ty i = true) ∧
    implName p.1.name = false

theorem AccOk.ne {σ : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os) {x : String}
    (hx : ∀ t c q, σ.ids x ≠ some (.obj t c q)) : ∀ p ∈ os, p.1.name ≠ x :=
  fun p hp e => hx _ _ _ (by rw [← e]; exact (h p hp).1)

theorem AccOk.bindNe {σ : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os) {x : String}
    {d : PDen} (hx : ∀ t c q, σ.ids x ≠ some (.obj t c q)) : AccOk dm ptrs (σ.bind x d) os :=
  fun p hp => ⟨by rw [bind_ids_ne (h.ne hx p hp)]; exact (h p hp).1, (h p hp).2⟩

theorem AccOk.ids {σ σ' : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os)
    (he : σ'.ids = σ.ids) : AccOk dm ptrs σ' os :=
  fun p hp => ⟨by rw [he]; exact (h p hp).1, (h p hp).2⟩

/-- A declaration of enumeration constants none of whose identifiers is
declared before it (§6.7p3) keeps what the objects declared so far have
(`AccOk`). -/
theorem AccOk.enum {σ σ1 : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os)
    {d : Ast.Decl} (he : lenumDecl dm σ d = some σ1)
    (hf : (lenumDeclIds d).all (fun y => (σ.ids y).isNone) = true) : AccOk dm ptrs σ1 os :=
  fun p hp => ⟨by rw [lenumDecl_keep he hf _ (by rw [(h p hp).1]; rfl)]; exact (h p hp).1,
    (h p hp).2⟩

/-- A declaration of an object keeps what the objects declared so far
have (`AccOk`). -/
theorem AccOk.objDecl {σ σ1 : PEnv} {os os1 : List (LObj × Bool)} {x : String} {t : CType}
    {c : Bool} {init : Option Ast.Init} {ext : Bool} (h : AccOk dm ptrs σ os)
    (hd : lobjDecl dm ptrs σ os x t c init ext = some (σ1, os1)) : AccOk dm ptrs σ1 os1 := by
  rcases lobjDecl_some hd with ⟨hx, hok, hio, hst, hi, rfl, rfl⟩ |
    ⟨T0, p0, hx, hcp, hok, hio, hst, -, rfl, rfl⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (h.bindNe (by simp [hx])) p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp [PEnv.bind], ⟨t, c, by simp [PEnv.bind]⟩, ?_, fun i hii => ?_, hi⟩
      · cases init with
        | none => simpa [ldeclOk_bind] using hok
        | some i =>
          simp only [Option.isSome_some, ↓reduceIte] at hok
          simp only [lfill_of _ (ldeclOk_lincomplete hok)]
          exact hok
      · simp only at hii
        subst hii
        simp only [Option.isSome_some, ↓reduceIte] at hok
        exact ⟨ldeclOk_lincomplete hok, by simpa using hio, by simpa using hst⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
    unfold lupd
    by_cases hn : q.1.name = x
    · simp only [hn, ↓reduceIte]
      rw [hn, hx] at h1
      simp only [Option.some.injEq, PDen.obj.injEq] at h1
      obtain ⟨rfl, hc, -⟩ := h1
      refine ⟨by rw [← hc]; simp [PEnv.bind], ?_, ?_, ?_, by rw [← hn]; exact h5⟩
      · cases init with
        | some i => exact ⟨lcomposite q.1.ty t, c, by simp [PEnv.bind]⟩
        | none =>
          cases hqi : q.1.init with
          | some j => simpa [hqi, hn] using h2
          | none => exact ⟨lcomposite q.1.ty t, c, by simp [PEnv.bind]⟩
      · cases init with
        | some i =>
          simp only [Option.isSome_some, ↓reduceIte] at hok
          have hT := ldeclOk_lincomplete hok
          simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            lcomposite_complete hcp hT, lfill_of _ hT]
          exact hok
        | none =>
          cases hqi : q.1.init with
          | some j =>
            obtain ⟨hT0, -, -⟩ := h4 j hqi
            simp only [Option.isNone_none, Option.isSome_some, Bool.and_self, ↓reduceIte,
              lcomposite_of hT0]
            rw [← hn]; exact h3
          | none => simpa [hqi, ldeclOk_bind] using hok
      · intro i hii
        cases init with
        | some i' =>
          simp only [Option.some_or, Option.some.injEq] at hii
          subst hii
          simp only [Option.isSome_some, ↓reduceIte] at hok
          have hT := ldeclOk_lincomplete hok
          simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            lcomposite_complete hcp hT]
          exact ⟨hT, by simpa using hio, by simpa using hst⟩
        | none =>
          simp only [Option.none_or] at hii
          obtain ⟨hT0, h6, h7⟩ := h4 i hii
          simp only [Option.isNone_none, hii, Option.isSome_some, Bool.and_self, ↓reduceIte,
            lcomposite_of hT0]
          exact ⟨hT0, h6, h7⟩
    · simp only [hn, ↓reduceIte]
      exact ⟨by rw [bind_ids_ne hn]; exact h1, h2, h3, h4, h5⟩

/-- The objects `lunitA` reads from a translation unit: each is in a scope
in which its identifier denotes an object at its pointer (§6.2.1p7), its
declaration is of the fragment, and so is its initializer, if it has
one; its identifier is no name of the implementation. -/
theorem lunitA_objs :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → AccOk dm ptrs σ os →
    ∀ o ∈ os', ((∃ t c, o.σ.ids o.name = some (.obj t c (ptrs o.name))) ∧
      ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitIOk dm o.σ o.ty i = true ∧ lstaticOk o.ty i = true) ∧
      implName o.name = false
  | _, _, [], fs, os', h, ha, o, ho => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    obtain ⟨-, h2, h3, h4, h5⟩ := ha p hp
    refine ⟨⟨h2, h3, fun i hi => ?_⟩, h5⟩
    obtain ⟨hT, h6, h7⟩ := h4 i hi
    simp only [lfill_of _ hT]
    exact ⟨h6, h7⟩
  | σ, _, .decl _ _ :: _, _, _, h, ha, o, ho => by
    rcases lunitA_decl h with ⟨x, _, _, _, ⟨hx, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩
    · exact lunitA_objs h1 (ha.bindNe (by simp [hx])) o ho
    · exact lunitA_objs h1 ha o ho
    · exact lunitA_objs h1 ((ha.ids hld.ids.1).objDecl hd) o ho
    · exact lunitA_objs h1 (ha.ids (ltagDecl_ids ht).1) o ho
    · exact lunitA_objs h1 (ha.enum he hfr) o ho
    · exact lunitA_objs h1 (ha.bindNe (by rcases hx with hx | hx <;> simp [hx])) o ho
    · exact lunitA_objs h1 ((ha.ids (ltagTdef_ids htt).1).bindNe (by simp [hx])) o ho
  | σ, _, .fn .. :: _, _, _, h, ha, o, ho => by
    obtain ⟨_, x, ret, params, _, _, hc, _, _, h1, _, rfl⟩ := lunitA_fn h
    refine lunitA_objs h1 ((ha.bindNe fun t c q he => ?_).ids (tagsS_ids _ _ _)) o ho
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hc
    rcases hc with hn | hd
    · rw [hn] at he; cases he
    · simp only [ldeclared, he] at hd; cases hd

/-- The objects of a translation unit are those declared before it, or
have identifiers no declaration before it declares (§6.9.2). -/
theorem lunitA_objFresh :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
      ∀ o ∈ os', o.name ∈ os.map (·.1.name) ∨ σ.ids o.name = none
  | _, _, [], fs, os', h, o, ho => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    exact .inl (List.mem_map_of_mem hp)
  | σ, os, .decl _ _ :: _, _, _, h, o, ho => by
    rcases lunitA_decl h with ⟨x, _, _, _, ⟨hx, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩
    · rcases lunitA_objFresh h1 o ho with h2 | h2
      · exact .inl h2
      · by_cases e : o.name = x
        · rw [e, bind_ids_self] at h2; cases h2
        · rw [bind_ids_ne e] at h2; exact .inr h2
    · exact lunitA_objFresh h1 o ho
    · rw [← hld.ids.1]
      rcases lunitA_objFresh h1 o ho with h2 | h2
      · rcases lobjDecl_some hd with ⟨hx, -, -, -, -, rfl, rfl⟩ | ⟨T0, p0, hx, -, -, -, -, -, rfl, rfl⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at h2
          rcases h2 with h2 | h2
          · exact .inl h2
          · rw [h2]; exact .inr hx
        · left
          rwa [lupd_names] at h2
      · rcases lobjDecl_some hd with ⟨hx, -, -, -, -, rfl, -⟩ | ⟨T0, p0, hx, -, -, -, -, -, rfl, -⟩
        · by_cases e : o.name = x
          · rw [e, bind_ids_self] at h2; cases h2
          · rw [bind_ids_ne e] at h2; exact .inr h2
        · by_cases e : o.name = x
          · rw [e, bind_ids_self] at h2; cases h2
          · rw [bind_ids_ne e] at h2; exact .inr h2
    · rw [← (ltagDecl_ids ht).1]
      exact lunitA_objFresh h1 o ho
    · rcases lunitA_objFresh h1 o ho with h2 | h2
      · exact .inl h2
      · rcases (lenumDecl_ids he).choose_spec.2 o.name with e | ⟨v, e⟩ <;> rw [e] at h2
        · exact .inr h2
        · cases h2
    · rcases lunitA_objFresh h1 o ho with h2 | h2
      · exact .inl h2
      · by_cases e : o.name = x
        · rw [e, bind_ids_self] at h2; cases h2
        · rw [bind_ids_ne e] at h2; exact .inr h2
    · rw [← (ltagTdef_ids htt).1]
      rcases lunitA_objFresh h1 o ho with h2 | h2
      · exact .inl h2
      · by_cases e : o.name = x
        · rw [e, bind_ids_self] at h2; cases h2
        · rw [bind_ids_ne e] at h2; exact .inr h2
  | σ, _, .fn .. :: _, _, _, h, o, ho => by
    obtain ⟨_, x, _, _, _, _, _, _, _, h1, _, rfl⟩ := lunitA_fn h
    rcases lunitA_objFresh h1 o ho with h2 | h2
    · exact .inl h2
    · by_cases e : o.name = x
      · rw [tagsS_ids, e, bind_ids_self] at h2; cases h2
      · rw [tagsS_ids, bind_ids_ne e] at h2; exact .inr h2

/-- The objects declared before a translation unit are objects of it. -/
theorem lunitA_objSub :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
      ∀ p ∈ os, p.1.name ∈ os'.map (·.name)
  | _, _, [], fs, os', h, p, hp => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    rw [List.map_map]
    exact List.mem_map_of_mem (f := fun p => p.1.name) hp
  | σ, os, .decl _ _ :: _, _, _, h, p, hp => by
    rcases lunitA_decl h with ⟨x, _, _, _, ⟨hx, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩
    · exact lunitA_objSub h1 p hp
    · exact lunitA_objSub h1 p hp
    · rcases lobjDecl_some hd with ⟨-, -, -, -, -, -, rfl⟩ | ⟨T0, p0, -, -, -, -, -, -, -, rfl⟩
      · exact lunitA_objSub h1 p (List.mem_append_left _ hp)
      · have := lunitA_objSub h1 _ (List.mem_map_of_mem (f := lupd x (lcomposite T0
          (ldim dm (σ1.ecsIn x) σ1.tags t init)) init (σ1.bind x (.obj (lcomposite T0 t) c (ptrs x))) ext) hp)
        unfold lupd at this
        split at this <;> exact this
    · exact lunitA_objSub h1 p hp
    · exact lunitA_objSub h1 p hp
    · exact lunitA_objSub h1 p hp
    · exact lunitA_objSub h1 p hp
  | σ, _, .fn .. :: _, _, _, h, p, hp => by
    obtain ⟨_, x, _, _, _, _, _, _, _, h1, _, rfl⟩ := lunitA_fn h
    exact lunitA_objSub h1 p hp

/-- The functions a translation unit defines are declared by no
declaration before it, or as functions (§6.9.1, §6.2.2p2). -/
theorem lunitA_funFresh :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
      ∀ y ∈ fs.map (·.1), σ.ids y = none ∨ ∃ r ps, σ.ids y = some (.fn y r ps)
  | _, _, [], fs, os', h, y, hy => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp at hy
  | σ, _, .decl _ _ :: _, _, _, h, y, hy => by
    rcases lunitA_decl h with ⟨x, _, _, _, ⟨hn, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩
    · have := lunitA_funFresh h1 y hy
      by_cases e : y = x
      · subst e; exact .inl hn
      · rwa [bind_ids_ne e] at this
    · exact lunitA_funFresh h1 y hy
    · rw [← hld.ids.1]
      have := lunitA_funFresh h1 y hy
      rcases lobjDecl_some hd with ⟨-, -, -, -, -, rfl, -⟩ | ⟨T0, p0, -, -, -, -, -, -, rfl, -⟩ <;>
      · by_cases e : y = x
        · subst e; rw [bind_ids_self] at this
          rcases this with h | ⟨_, _, h⟩ <;> cases h
        · rwa [bind_ids_ne e] at this
    · rw [← (ltagDecl_ids ht).1]
      exact lunitA_funFresh h1 y hy
    · have := lunitA_funFresh h1 y hy
      rcases (lenumDecl_ids he).choose_spec.2 y with e | ⟨v, e⟩ <;> rw [e] at this
      · exact this
      · rcases this with h | ⟨_, _, h⟩ <;> cases h
    · have := lunitA_funFresh h1 y hy
      by_cases e : y = x
      · subst e; rw [bind_ids_self] at this
        rcases this with h | ⟨_, _, h⟩ <;> cases h
      · rwa [bind_ids_ne e] at this
    · rw [← (ltagTdef_ids htt).1]
      have := lunitA_funFresh h1 y hy
      by_cases e : y = x
      · subst e; rw [bind_ids_self] at this
        rcases this with h | ⟨_, _, h⟩ <;> cases h
      · rwa [bind_ids_ne e] at this
  | σ, _, .fn .. :: _, _, _, h, y, hy => by
    obtain ⟨_, x, ret, params, fs', _, hc, _, _, h1, _, rfl⟩ := lunitA_fn h
    have hx : σ.ids x = none ∨ ∃ r ps, σ.ids x = some (.fn x r ps) := by
      simp only [Bool.or_eq_true] at hc
      rcases hc with hn | hd
      · exact .inl (by simpa using hn)
      · right
        simp only [ldeclared] at hd
        split at hd
        · rename_i y' r ts he
          simp only [decide_eq_true_eq] at hd
          obtain ⟨rfl, _, _⟩ := hd
          exact ⟨r, ts, he⟩
        · cases hd
    by_cases e : y = x
    · subst e; exact hx
    · have hy' : y ∈ fs'.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at hy
        exact hy.resolve_left e
      have := lunitA_funFresh h1 y hy'
      rwa [tagsS_ids, bind_ids_ne e] at this

/-- The objects of a translation unit have distinct identifiers, and no
function has the identifier of an object (§6.9p3, §6.9p5, §6.7p3). -/
theorem lunitA_distinct :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → AccOk dm ptrs σ os →
      (os.map (·.1.name)).Nodup →
      (os'.map (·.name)).Nodup ∧ ∀ y ∈ fs.map (·.1), ∀ o ∈ os', y ≠ o.name
  | _, _, [], fs, os', h, _, hn => by
    obtain ⟨rfl, -, rfl⟩ := lunitA_nil h
    refine ⟨?_, by simp⟩
    rw [List.map_map]
    exact hn
  | σ, os, .decl _ _ :: _, _, _, h, ha, hn => by
    rcases lunitA_decl h with ⟨x, _, _, _, ⟨hx, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩
    · exact lunitA_distinct h1 (ha.bindNe (by simp [hx])) hn
    · exact lunitA_distinct h1 ha hn
    · have ha1 := ha.ids hld.ids.1
      refine lunitA_distinct h1 (ha1.objDecl hd) ?_
      rcases lobjDecl_some hd with ⟨hx, -, -, -, -, -, rfl⟩ | ⟨T0, p0, -, -, -, -, -, -, -, rfl⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨hn, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun a ha' b hb => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'
        exact ha1.ne (by simp [hx]) p hp
      · rw [lupd_names]; exact hn
    · exact lunitA_distinct h1 (ha.ids (ltagDecl_ids ht).1) hn
    · exact lunitA_distinct h1 (ha.enum he hfr) hn
    · exact lunitA_distinct h1 (ha.bindNe (by rcases hx with hx | hx <;> simp [hx])) hn
    · exact lunitA_distinct h1 ((ha.ids (ltagTdef_ids htt).1).bindNe (by simp [hx])) hn
  | σ, os, .fn .. :: _, _, _, h, ha, hn => by
    obtain ⟨_, x, ret, params, _, _, hc, _, _, h1, _, rfl⟩ := lunitA_fn h
    have hxo : ∀ t c q, σ.ids x ≠ some (.obj t c q) := by
      intro t c q he
      simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hc
      rcases hc with hn | hd
      · rw [hn] at he; cases he
      · simp only [ldeclared, he] at hd; cases hd
    obtain ⟨hn', hd⟩ := lunitA_distinct h1 ((ha.bindNe hxo).ids (tagsS_ids _ _ _)) hn
    refine ⟨hn', fun y hy o ho => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · intro e
      rcases lunitA_objFresh h1 o ho with h2 | h2
      · obtain ⟨p, hp, hpn⟩ := List.mem_map.1 h2
        exact ha.ne hxo p hp (by rw [hpn]; exact e.symm)
      · rw [tagsS_ids, ← e, bind_ids_self] at h2
        cases h2
    · exact hd y hy o ho

/-! ## Translation units, from the implementation's own object on -/

theorem lunit_some {σ : PEnv} {tu : Ast.TransUnit} {r : List (String × LFun) × List LObj}
    (h : lunit dm frame ptrs σ tu = some r) :
    ldeclOk dm (scratchObj (ptrs scratchId)).σ scratchId (.int .ullong) = true ∧
      lunitA dm frame ptrs (withScratch σ (ptrs scratchId)) [(scratchObj (ptrs scratchId), true)] tu
        = some r := by
  unfold lunit at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- The implementation's own object has what the objects declared so far
have (`AccOk`). -/
theorem accOk_scratch {σ : PEnv}
    (h : ldeclOk dm (scratchObj (ptrs scratchId)).σ scratchId (.int .ullong) = true) :
    AccOk dm ptrs (withScratch σ (ptrs scratchId)) [(scratchObj (ptrs scratchId), true)] := by
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  refine ⟨bind_ids_self, ⟨_, _, bind_ids_self⟩, h, ?_, by simp [scratchObj, scratchId, implName]; decide⟩
  intro i hi
  simp [scratchObj] at hi

theorem lunit_names (tu : Ast.TransUnit) (σ : PEnv) (fs : List (String × LFun)) (os : List LObj)
    (h : lunit dm frame ptrs σ tu = some (fs, os)) : (fs.map (·.1)).Nodup :=
  lunitA_names tu _ _ fs os (lunit_some h).2

theorem lunit_mem {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ x f, fs.lookup x = some f → f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.body = true :=
  lunitA_mem (lunit_some h).2

theorem lunit_noImpl {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) : ∀ y ∈ fs.map (·.1), implName y = false :=
  lunitA_noImpl (lunit_some h).2

/-- The objects `lunit` reads from a translation unit: each is in a scope
in which its identifier denotes an object at its pointer (§6.2.1p7), its
declaration is of the fragment, with its type after the unit (§6.9.2p2),
and so is its initializer, if it has one. -/
theorem lunit_objs {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ o ∈ os, (∃ t c, o.σ.ids o.name = some (.obj t c (ptrs o.name))) ∧
      ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitIOk dm o.σ o.ty i = true ∧ lstaticOk o.ty i = true :=
  fun o ho => (lunitA_objs (lunit_some h).2 (accOk_scratch (lunit_some h).1) o ho).1

/-- No object of a translation unit of the fragment has a name of the
implementation (`implName`), such as `.argv`. -/
theorem lunit_objImpl {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ o ∈ os, implName o.name = false :=
  fun o ho => (lunitA_objs (lunit_some h).2 (accOk_scratch (lunit_some h).1) o ho).2

/-- The objects of a translation unit have distinct identifiers, and no
function has the identifier of an object (§6.9p3, §6.9p5, §6.7p3). -/
theorem lunit_distinct {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    (os.map (·.name)).Nodup ∧ ∀ y ∈ fs.map (·.1), ∀ o ∈ os, y ≠ o.name :=
  lunitA_distinct (lunit_some h).2 (accOk_scratch (lunit_some h).1) (by simp)

end safecc.Front.Sem
