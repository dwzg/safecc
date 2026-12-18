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
§6.7.2.3p6) declares no identifier.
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

theorem defTag_some {σ σ1 : PEnv} {k : CompositeKind} {tag : String}
    {ms : List (String × CType × Bool)} (h : σ.defTag dm k tag ms = some σ1) :
    σ.stags tag = none ∧ implTag tag = false ∧
    (∀ m ∈ ms, objTy σ.tags m.2.1 = true ∧ Elab.isRunMember m.1 = false) ∧
    ∃ E, TypeEnv.define dm σ.tags
        { kind := k, tag := tag, members := ms.map fun m => { name := m.1, ty := m.2.1 } } =
        some E ∧
      σ1 = { σ with
        tags := E
        stags := fun y => if y = tag then some (k, tag) else σ.stags y
        cq := fun k' tg f =>
          if k' = k ∧ tg = tag then ((ms.lookup f).map (·.2)).getD false else σ.cq k' tg f } := by
  unfold PEnv.defTag at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
      Bool.not_eq_true'] at hc
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨hc.1.1, hc.1.2, hc.2, E, hE, rfl⟩
  · cases h

/-- A definition of a structure or union type declares no identifier
(§6.7.2.3p6). -/
theorem defTag_ids {σ σ1 : PEnv} {k : CompositeKind} {tag : String}
    {ms : List (String × CType × Bool)} (h : σ.defTag dm k tag ms = some σ1) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  obtain ⟨_, _, _, E, _, rfl⟩ := defTag_some h
  exact ⟨rfl, rfl, rfl⟩

theorem ltagDecl_some {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : Option (String × CType × Bool × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    ∃ u tag members ms ds, dcl = .decl [.su u (some tag) members] ds ∧
      members.mapM (lmember σ.stags) = some ms ∧
      σ.defTag dm (if u then .union else .struct) tag ms = some σ1 ∧
      ((ds = [] ∧ r = none) ∨
        (ds ≠ [] ∧ ∃ r', r = some r' ∧ ldecl σ1.stags (.decl [.suRef u tag] ds) = some r')) := by
  unfold ltagDecl at h
  split at h
  · rename_i specs ds
    split at h
    · rename_i u tag ms hs
      unfold ltagSpec at hs
      split at hs
      · rename_i u' tag' members
        obtain ⟨ms', hm, he⟩ := Option.map_eq_some_iff.1 hs
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨u', tag', members, ms', ds, rfl, hm, ?_⟩
        split at h
        · rename_i σ2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨h2, .inl ⟨rfl, rfl⟩⟩
        · rename_i dsx σ2 h2 hne
          obtain ⟨r', h3, h4⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h4
          obtain ⟨rfl, rfl⟩ := h4
          exact ⟨h2, .inr ⟨hne, r', rfl, h3⟩⟩
        · cases h
      · cases hs
    · cases h
  · cases h

theorem ltagDecl_ids {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : Option (String × CType × Bool × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  obtain ⟨u, tag, members, ms, ds, _, _, h2, _⟩ := ltagDecl_some h
  exact defTag_ids h2

/-- A declaration that defines a structure or union type is no
declaration of a function or of an object alone. -/
theorem ltagDecl_others {σ σ1 : PEnv} {dcl : Ast.Decl} {l : Nat}
    {r : Option (String × CType × Bool × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    noTagDefs [.decl l dcl] = false := by
  obtain ⟨u, tag, members, _, ds, rfl, _⟩ := ltagDecl_some h
  rfl

/-! ## What `lunit` reads from an external declaration -/

/-- The object a declaration at file scope declares, of the identifier
`x`, the type `t`, `const`-qualified if `c`, with the initializer
`init`, where the identifiers in scope `σ1` are those of `σ`, or those
after the definition of the structure or union type the declaration
defines (§6.7.2.3p6). -/
def LObjDecl (dm : DataModel) (σ : PEnv) (dcl : Ast.Decl) (σ1 : PEnv)
    (r : String × CType × Bool × Option Ast.Init) : Prop :=
  lprotoOf σ.stags dcl = none ∧
    ((ldecl σ.stags dcl = some r ∧ σ1 = σ) ∨
      (ldecl σ.stags dcl = none ∧ ltagDecl dm σ dcl = some (σ1, some r)))

theorem LObjDecl.ids {σ σ1 : PEnv} {dcl : Ast.Decl} {r : String × CType × Bool × Option Ast.Init}
    (h : LObjDecl dm σ dcl σ1 r) : σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  rcases h.2 with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ltagDecl_ids h

variable {frame : String → Nat} {ptrs : String → Pointer}

/-- What `lunit` reads from a declaration at file scope: a declaration of
a function that is not a definition, of a new identifier or of one
declared as the same function, after which no structure or union type is
defined; a declaration of an object (`LObjDecl`); or the definition of a
structure or union type without a declarator. -/
theorem lunit_decl {σ : PEnv} {l : Nat} {dcl : Ast.Decl} {rest : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ (.decl l dcl :: rest) = some (fs, os)) :
    (∃ x ret tys, lprotoOf σ.stags dcl = some (x, ret, tys) ∧ noTagDefs rest = true ∧
      ((σ.ids x = none ∧ lunit dm frame ptrs (σ.bind x (.fn x ret tys)) rest = some (fs, os) ∧
          ∃ f, fs.lookup x = some f ∧ f.ret = ret ∧ f.params.map (·.2) = tys) ∨
        ((σ.ids x).isSome = true ∧ ldeclared σ x ret tys = true ∧
          lunit dm frame ptrs σ rest = some (fs, os)))) ∨
    (∃ σ1 x t c init os', LObjDecl dm σ dcl σ1 (x, t, c, init) ∧ σ1.ids x = none ∧
      ldeclOk dm σ1 x (ldim dm σ1.tags t init) = true ∧
      init.all (linitIOk dm (σ1.bind x (.obj t c (ptrs x))) (ldim dm σ1.tags t init)) = true ∧
      init.all (lstaticOk (ldim dm σ1.tags t init)) = true ∧ implName x = false ∧
      lunit dm frame ptrs (σ1.bind x (.obj (ldim dm σ1.tags t init) c (ptrs x))) rest =
        some (fs, os') ∧
      os = { name := x, ty := ldim dm σ1.tags t init, init := init,
             σ := σ1.bind x (.obj t c (ptrs x)), const := c } :: os') ∨
    (∃ σ1, lprotoOf σ.stags dcl = none ∧ ldecl σ.stags dcl = none ∧
      ltagDecl dm σ dcl = some (σ1, none) ∧ lunit dm frame ptrs σ1 rest = some (fs, os)) := by
  simp only [lunit] at h
  split at h
  · rename_i x ret tys hp
    split at h
    · rename_i hn
      split at h
      · rename_i hx
        simp only [Option.isNone_iff_eq_none] at hx
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · rename_i f hf
          split at h2
          · rename_i hc
            cases h2
            exact .inl ⟨x, ret, tys, hp, hn, .inl ⟨hx, h1, f, hf, hc.1, hc.2⟩⟩
          · cases h2
        · cases h2
      · rename_i hx
        split at h
        · rename_i hd
          simp only [Option.isNone_iff_eq_none] at hx
          exact .inl ⟨x, ret, tys, hp, hn, .inr ⟨Option.isSome_iff_ne_none.2 hx, hd, h⟩⟩
        · cases h
    · cases h
  · rename_i hp
    split at h
    · rename_i x t c init hd
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
        obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact .inr (.inl ⟨σ, x, t, c, init, r.2, ⟨hp, .inl ⟨hd, rfl⟩⟩, hc.1.1.1.1, hc.1.1.1.2,
          hc.1.1.2, hc.1.2, hc.2, h1, rfl⟩)
      · cases h
    · rename_i hd
      split at h
      · rename_i σ1 ht
        exact .inr (.inr ⟨σ1, hp, hd, ht, h⟩)
      · rename_i σ1 x t c init ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
          obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact .inr (.inl ⟨σ1, x, t, c, init, r.2, ⟨hp, .inr ⟨hd, ht⟩⟩, hc.1.1.1.1, hc.1.1.1.2,
            hc.1.1.2, hc.1.2, hc.2, h1, rfl⟩)
        · cases h
      · cases h

/-- What `lunit` reads from a function definition (§6.9.1): a definition
with a prototype, of a new identifier or of one declared as the same
function, after which no structure or union type is defined. -/
theorem lunit_fn {σ : PEnv} {l : Nat} {specs : List Ast.Spec} {d : Ast.Declarator}
    {kr : List Ast.Decl} {body : List Ast.BlockItem} {rest : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ (.fn l specs d kr body :: rest) = some (fs, os)) :
    kr = [] ∧ ∃ x ret params fs', lfunDecl σ.stags specs d = some (x, ret, params) ∧
      ((σ.ids x).isNone || ldeclared σ x ret (params.map (·.2))) = true ∧
      lfunOk dm (σ.bind x (.fn x ret (params.map (·.2)))) ret params body = true ∧
      implName x = false ∧ noTagDefs rest = true ∧
      lunit dm frame ptrs (σ.bind x (.fn x ret (params.map (·.2)))) rest = some (fs', os) ∧
      x ∉ fs'.map (·.1) ∧
      fs = (x, LFun.mk (σ.bind x (.fn x ret (params.map (·.2)))) ret params body (frame x)) ::
        fs' := by
  cases kr with
  | cons _ _ => simp [lunit] at h
  | nil =>
    refine ⟨rfl, ?_⟩
    simp only [lunit] at h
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
          exact ⟨x, ret, params, r.1, hd, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, h1, hx, rfl⟩
      · cases h
    · cases h

/-! ## The functions and objects of a translation unit -/

/-- The function definitions of a translation unit of the fragment have
distinct identifiers (§6.9p3, p5). -/
theorem lunit_names :
    ∀ (tu : Ast.TransUnit) (σ : PEnv) (fs : List (String × LFun)) (os : List LObj),
      lunit dm frame ptrs σ tu = some (fs, os) → (fs.map (·.1)).Nodup
  | [], _, fs, os, h => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp
  | .decl _ _ :: rest, _, _, _, h => by
    rcases lunit_decl h with ⟨_, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, rfl⟩ | ⟨_, _, _, _, h1⟩ <;>
    exact lunit_names rest _ _ _ h1
  | .fn .. :: rest, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, hx, rfl⟩ := lunit_fn h
    exact List.nodup_cons.2 ⟨hx, lunit_names rest _ _ _ h1⟩

/-- The functions `lunit` reads from a translation unit: each takes the
frame `frame` gives for its identifier, and is of the fragment. -/
theorem lunit_mem :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) →
    ∀ x f, fs.lookup x = some f → f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.body = true
  | _, [], fs, os, h, x, f, hx => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp at hx
  | _, .decl _ _ :: _, _, _, h, x, f, hx => by
    rcases lunit_decl h with ⟨_, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, rfl⟩ | ⟨_, _, _, _, h1⟩ <;>
    exact lunit_mem h1 x f hx
  | _, .fn .. :: _, _, _, h, x, f, hx => by
    obtain ⟨_, y, _, _, _, _, _, hok, _, _, h1, _, rfl⟩ := lunit_fn h
    simp only [List.lookup_cons] at hx
    split at hx
    · cases hx
      simp only [beq_iff_eq] at *
      rename_i hb
      subst hb
      exact ⟨rfl, hok⟩
    · exact lunit_mem h1 x f hx

/-- The objects `lunit` reads from a translation unit: each is in a scope
in which its identifier denotes it, at its pointer, with the declared
type (§6.2.1p7), which its initializer completes to its type (`ldim`,
§6.7.9p22), its declaration is of the fragment, and so is its
initializer, if it has one. -/
theorem lunit_objs :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) →
    ∀ o ∈ os, (∃ t, o.σ.ids o.name = some (.obj t o.const (ptrs o.name)) ∧
        ldim dm o.σ.tags t o.init = o.ty) ∧
      ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitIOk dm o.σ o.ty i = true ∧ lstaticOk o.ty i = true
  | _, [], fs, os, h, o, ho => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; simp at ho
  | _, .decl _ _ :: _, _, _, h, o, ho => by
    rcases lunit_decl h with ⟨_, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, os', _, _, hok, hio, hst, _, h1, rfl⟩ | ⟨_, _, _, _, h1⟩
    · exact lunit_objs h1 o ho
    · exact lunit_objs h1 o ho
    · rcases List.mem_cons.1 ho with rfl | ho
      · refine ⟨⟨t, by simp [PEnv.bind], rfl⟩, by simpa [ldeclOk, PEnv.bind] using hok,
          fun i hi => ?_⟩
        have hi' : init = some i := hi
        subst hi'
        exact ⟨by simpa using hio, by simpa using hst⟩
      · exact lunit_objs h1 o ho
    · exact lunit_objs h1 o ho
  | _, .fn .. :: _, _, _, h, o, ho => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, _, rfl⟩ := lunit_fn h
    exact lunit_objs h1 o ho

/-- The objects of a translation unit are declared by no declaration
before it (§6.9.2, the identifiers of the fragment's units). -/
theorem lunit_objFresh :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) → ∀ o ∈ os, σ.ids o.name = none
  | _, [], fs, os, h, o, ho => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; simp at ho
  | σ, .decl _ _ :: _, _, _, h, o, ho => by
    rcases lunit_decl h with ⟨x, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, os', hd, hx, _, _, _, _, h1, rfl⟩ | ⟨σ1, _, _, ht, h1⟩
    · have := lunit_objFresh h1 o ho
      by_cases e : o.name = x
      · rw [e, bind_ids_self] at this; cases this
      · rwa [bind_ids_ne e] at this
    · exact lunit_objFresh h1 o ho
    · rw [← hd.ids.1]
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hx
      · have := lunit_objFresh h1 o ho
        by_cases e : o.name = x
        · rw [e, bind_ids_self] at this; cases this
        · rwa [bind_ids_ne e] at this
    · rw [← (ltagDecl_ids ht).1]
      exact lunit_objFresh h1 o ho
  | σ, .fn .. :: _, _, _, h, o, ho => by
    obtain ⟨_, x, _, _, _, _, _, _, _, _, h1, _, rfl⟩ := lunit_fn h
    have := lunit_objFresh h1 o ho
    by_cases e : o.name = x
    · rw [e, bind_ids_self] at this; cases this
    · rwa [bind_ids_ne e] at this

/-- The functions a translation unit defines are declared by no
declaration before it, or as functions (§6.9.1, §6.2.2p2). -/
theorem lunit_funFresh :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) →
      ∀ y ∈ fs.map (·.1), σ.ids y = none ∨ ∃ r ps, σ.ids y = some (.fn y r ps)
  | _, [], fs, os, h, y, hy => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp at hy
  | σ, .decl _ _ :: _, _, _, h, y, hy => by
    rcases lunit_decl h with ⟨x, _, _, _, _, ⟨hn, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, os', hd, hx, _, _, _, _, h1, rfl⟩ | ⟨σ1, _, _, ht, h1⟩
    · have := lunit_funFresh h1 y hy
      by_cases e : y = x
      · subst e; exact .inl hn
      · rwa [bind_ids_ne e] at this
    · exact lunit_funFresh h1 y hy
    · rw [← hd.ids.1]
      have := lunit_funFresh h1 y hy
      by_cases e : y = x
      · subst e; rw [bind_ids_self] at this
        rcases this with h | ⟨_, _, h⟩ <;> cases h
      · rwa [bind_ids_ne e] at this
    · rw [← (ltagDecl_ids ht).1]
      exact lunit_funFresh h1 y hy
  | σ, .fn .. :: _, _, _, h, y, hy => by
    obtain ⟨_, x, ret, params, fs', _, hc, _, _, _, h1, _, rfl⟩ := lunit_fn h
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
      have := lunit_funFresh h1 y hy'
      rwa [bind_ids_ne e] at this

/-- No function of a translation unit of the fragment has a name of the
implementation (`implName`): of its floating helper functions
(§7.1.3p1), or `.start`. -/
theorem lunit_noImpl :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) → ∀ y ∈ fs.map (·.1), implName y = false
  | _, [], fs, os, h, y, hy => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp at hy
  | _, .decl _ _ :: _, _, _, h, y, hy => by
    rcases lunit_decl h with ⟨_, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, rfl⟩ | ⟨_, _, _, _, h1⟩ <;>
    exact lunit_noImpl h1 y hy
  | _, .fn .. :: _, _, _, h, y, hy => by
    obtain ⟨_, x, _, _, _, _, _, _, hi, _, h1, _, rfl⟩ := lunit_fn h
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hi
    · exact lunit_noImpl h1 y hy

/-- No object of a translation unit of the fragment has a name of the
implementation (`implName`), such as `.argv`. -/
theorem lunit_objImpl :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) → ∀ o ∈ os, implName o.name = false
  | _, [], fs, os, h, o, ho => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; simp at ho
  | _, .decl _ _ :: _, _, _, h, o, ho => by
    rcases lunit_decl h with ⟨_, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hi, h1, rfl⟩ | ⟨_, _, _, _, h1⟩
    · exact lunit_objImpl h1 o ho
    · exact lunit_objImpl h1 o ho
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact hi
      · exact lunit_objImpl h1 o ho
    · exact lunit_objImpl h1 o ho
  | _, .fn .. :: _, _, _, h, o, ho => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, _, rfl⟩ := lunit_fn h
    exact lunit_objImpl h1 o ho

/-- The objects of a translation unit have distinct identifiers, and no
function has the identifier of an object (§6.9p3, §6.9p5, §6.7p3). -/
theorem lunit_distinct :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) →
      (os.map (·.name)).Nodup ∧ ∀ y ∈ fs.map (·.1), ∀ o ∈ os, y ≠ o.name
  | _, [], fs, os, h => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | _, .decl _ _ :: _, _, _, h => by
    rcases lunit_decl h with ⟨_, _, _, _, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩ |
      ⟨σ1, x, t, c, init, os', _, _, _, _, _, _, h1, rfl⟩ | ⟨_, _, _, _, h1⟩
    · exact lunit_distinct h1
    · exact lunit_distinct h1
    · obtain ⟨hn, hd⟩ := lunit_distinct h1
      have hf := lunit_objFresh h1
      refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hn⟩, fun y hy o ho => ?_⟩
      · obtain ⟨o, ho, he⟩ := List.mem_map.1 hm
        have := hf o ho
        rw [he, bind_ids_self] at this
        cases this
      · rcases List.mem_cons.1 ho with rfl | ho
        · intro e
          have := lunit_funFresh h1 y hy
          rw [e, bind_ids_self] at this
          rcases this with h | ⟨_, _, h⟩ <;> cases h
        · exact hd y hy o ho
    · exact lunit_distinct h1
  | _, .fn .. :: _, _, _, h => by
    obtain ⟨_, x, _, _, _, _, _, _, _, _, h1, _, rfl⟩ := lunit_fn h
    obtain ⟨hn, hd⟩ := lunit_distinct h1
    refine ⟨hn, fun y hy o ho => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · intro e
      have := lunit_objFresh h1 o ho
      rw [← e, bind_ids_self] at this
      cases this
    · exact hd y hy o ho

end safecc.Front.Sem
