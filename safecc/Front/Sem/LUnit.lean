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

theorem ldefine_stat0 {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefine dm blk σ u tag members = some σ1) :
    ∃ σ0 y c σ' ms, lfields dm blk σ0 members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) y c ms = some σ1 ∧ σ0.stats = σ.stats := by
  cases tag with
  | some x =>
    cases blk
    · simp only [ldefine, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
      · cases h
    · simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
  | none =>
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
    · cases h

mutual
/-- A definition of a structure or union type declares no object
(§6.7.2.3p6). -/
theorem ldefine_stats : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm blk σ u tag members = some σ1 → σ1.stats = σ.stats
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, hd, h1⟩ := ldefine_stat0 h
    obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some hd
    exact (lfields_stats hf).trans h1

theorem lfields_stats : ∀ {blk : Bool} {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm blk σ members = some (σ2, ms) → σ2.stats = σ.stats
  | blk, σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    have h2 := lfields_stats hr
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, pre, -, rfl, h1, -, hlt⟩
    · exact h2
    exact h2.trans (ldefine_stats h1)
end

theorem ldefine_file0 {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefine dm blk σ u tag members = some σ1) :
    ∃ σ0 y c σ' ms, lfields dm blk σ0 members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) y c ms = some σ1 ∧ σ0.file = σ.file := by
  cases tag with
  | some x =>
    cases blk
    · simp only [ldefine, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
      · cases h
    · simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
  | none =>
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
    · cases h

mutual
/-- A definition of a structure or union type changes no object of
file scope (§6.7.2.3p6). -/
theorem ldefine_file : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm blk σ u tag members = some σ1 → σ1.file = σ.file
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, hd, h1⟩ := ldefine_file0 h
    obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some hd
    exact (lfields_file hf).trans h1

theorem lfields_file : ∀ {blk : Bool} {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm blk σ members = some (σ2, ms) → σ2.file = σ.file
  | blk, σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    have h2 := lfields_file hr
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, pre, -, rfl, h1, -, hlt⟩
    · exact h2
    exact h2.trans (ldefine_file h1)
end

theorem ldefine_fst0 {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefine dm blk σ u tag members = some σ1) :
    ∃ σ0 y c σ' ms, lfields dm blk σ0 members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) y c ms = some σ1 ∧ σ0.fst = σ.fst := by
  cases tag with
  | some x =>
    cases blk
    · simp only [ldefine, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
      · cases h
    · simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
  | none =>
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
    · cases h

mutual
/-- A definition of a structure or union type leaves the storage of the
operations on floating types. -/
theorem ldefine_fst : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm blk σ u tag members = some σ1 → σ1.fst = σ.fst
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, hd, h1⟩ := ldefine_fst0 h
    obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some hd
    exact (lfields_fst hf).trans h1

theorem lfields_fst : ∀ {blk : Bool} {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm blk σ members = some (σ2, ms) → σ2.fst = σ.fst
  | blk, σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    have h2 := lfields_fst hr
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, pre, -, rfl, h1, -, hlt⟩
    · exact h2
    exact h2.trans (ldefine_fst h1)
end

theorem ldefine_pf0 {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefine dm blk σ u tag members = some σ1) :
    ∃ σ0 y c σ' ms, lfields dm blk σ0 members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) y c ms = some σ1 ∧ σ0.pf = σ.pf := by
  cases tag with
  | some x =>
    cases blk
    · simp only [ldefine, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
      · cases h
    · simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
        · cases h
  | none =>
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      exact ⟨_, _, _, σ', ms, hf, h, rfl⟩
    · cases h

mutual
/-- A definition of a structure or union type leaves the devices (`PEnv.pf`). -/
theorem ldefine_pf : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm blk σ u tag members = some σ1 → σ1.pf = σ.pf
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, hd, h1⟩ := ldefine_pf0 h
    obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some hd
    exact (lfields_pf hf).trans h1

theorem lfields_pf : ∀ {blk : Bool} {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm blk σ members = some (σ2, ms) → σ2.pf = σ.pf
  | blk, σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    have h2 := lfields_pf hr
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, pre, -, rfl, h1, -, hlt⟩
    · exact h2
    exact h2.trans (ldefine_pf h1)
end

theorem ltagStatic_some {σ σ1 : PEnv} {pre : List Ast.Spec} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} {ds : List Ast.InitDeclarator}
    {r : Option (String × CType × Qual × Option Ast.Init)}
    (h : ltagStatic dm σ pre u tag members ds = some (σ1, r)) :
    ldefineT dm σ u tag members = some σ1 ∧ ds ≠ [] ∧ ∃ r', r = some r' ∧
      ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre ++ [.suRef u (tagOf tag)]) ds) = some r' ∧
      (r'.2.2.2.isNone && lincomplete r'.2.1) = false := by
  unfold ltagStatic at h
  split at h
  · cases h
  · rename_i dsx σ2 h2 hne
    split at h
    · rename_i r' h3
      split at h
      · cases h
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h2, hne, r', rfl, h3, by simpa using hn⟩
    · cases h
  · cases h

/-- The definition of a structure or union type at file scope declares no
identifier (§6.7.2.3p6, `ldefine_ids`). -/
theorem ldefineT_ids {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefineT dm σ u tag members = some σ1) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call ∧ σ1.sigs = σ.sigs := by
  have hr : ∀ (k : CompositeKind) (o : Option String), (σ.reopen k o).ids = σ.ids ∧
      (σ.reopen k o).ret = σ.ret ∧ (σ.reopen k o).call = σ.call ∧ (σ.reopen k o).sigs = σ.sigs := by
    intro k o
    unfold PEnv.reopen
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := ldefine_ids h
  obtain ⟨e1, e2, e3, e4⟩ := hr (if u then .union else .struct) tag
  exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4⟩

theorem ldefineT_stats {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefineT dm σ u tag members = some σ1) :
    σ1.stats = σ.stats := by
  have hr : ∀ k o, (σ.reopen k o).stats = σ.stats := by
    intro k o
    unfold PEnv.reopen
    split
    · split <;> rfl
    · rfl
  exact (ldefine_stats h).trans (hr _ _)

theorem ldefineT_file {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefineT dm σ u tag members = some σ1) :
    σ1.file = σ.file := by
  have hr : ∀ k o, (σ.reopen k o).file = σ.file := by
    intro k o
    unfold PEnv.reopen
    split
    · split <;> rfl
    · rfl
  exact (ldefine_file h).trans (hr _ _)

theorem ldefineT_fst {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefineT dm σ u tag members = some σ1) :
    σ1.fst = σ.fst := by
  have hr : ∀ k o, (σ.reopen k o).fst = σ.fst := by
    intro k o
    unfold PEnv.reopen
    split
    · split <;> rfl
    · rfl
  exact (ldefine_fst h).trans (hr _ _)

theorem ldefineT_pf {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefineT dm σ u tag members = some σ1) :
    σ1.pf = σ.pf := by
  have hr : ∀ k o, (σ.reopen k o).pf = σ.pf := by
    intro k o
    unfold PEnv.reopen
    split
    · split <;> rfl
    · rfl
  exact (ldefine_pf h).trans (hr _ _)

/-- Nor does the declaration of a tag (§6.7.2.3p7). -/
theorem fwdFile_ids {σ σ1 : PEnv} {k : CompositeKind} {x : String}
    (h : σ.fwdFile k x = some σ1) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  unfold PEnv.fwdFile at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem ltagDecl_some {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : Option (String × CType × Qual × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    (∃ u x, dcl = .decl [.suRef u x] [] ∧ r = none ∧
      σ.fwdFile (if u then .union else .struct) x = some σ1) ∨
    ∃ u tag members ds pre, SuPre pre ∧ ldefineT dm σ u tag members = some σ1 ∧
      ((dcl = .decl (pre ++ [.su u tag members]) ds ∧
        ((pre = [] ∧ ds = [] ∧ tag.isSome = true ∧ r = none) ∨
          (ds ≠ [] ∧ ∃ r', r = some r' ∧
            ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre ++ [.suRef u (tagOf tag)]) ds) = some r'))) ∨
       (dcl = .decl (.storage "static" :: (pre ++ [.su u tag members])) ds ∧ ds ≠ [] ∧ ∃ r', r = some r' ∧
          ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre ++ [.suRef u (tagOf tag)]) ds) = some r' ∧
          (r'.2.2.2.isNone && lincomplete r'.2.1) = false)) := by
  unfold ltagDecl at h
  split at h
  · rename_i u x
    obtain ⟨σ2, h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    exact .inl ⟨u, x, rfl, rfl, h2⟩
  · rename_i specs ds
    split at h
    · rename_i pre u tag members hsu
      obtain ⟨rfl, hp⟩ := lsuDef_some hsu
      obtain ⟨h1, h2⟩ := ltagStatic_some h
      exact .inr ⟨u, tag, members, ds, pre, hp, h1, .inr ⟨rfl, h2⟩⟩
    · cases h
  · rename_i specs ds _ _
    split at h
    · rename_i pre u tag members hsu
      obtain ⟨rfl, hp⟩ := lsuDef_some hsu
      refine .inr ⟨u, tag, members, ds, pre, hp, ?_⟩
      split at h
      · have h2 := ‹ldefineT dm σ u tag members = some _›
        split at h
        · rename_i ht
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, List.isEmpty_iff] at ht
          exact ⟨h2, .inl ⟨rfl, .inl ⟨ht.1, rfl, ht.2, rfl⟩⟩⟩
        · cases h
      · have h2 := ‹ldefineT dm σ u tag members = some _›
        have hne := ‹_ = [] → False›
        obtain ⟨r', h3, h4⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact ⟨h2, .inl ⟨rfl, .inr ⟨hne, r', rfl, h3⟩⟩⟩
      · cases h
    · cases h
  · cases h

theorem ltagDecl_ids {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : Option (String × CType × Qual × Option Ast.Init)} (h : ltagDecl dm σ dcl = some (σ1, r)) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  rcases ltagDecl_some h with ⟨_, _, _, _, h2⟩ | ⟨u, tag, members, ds, _, _, h2, _⟩
  · exact fwdFile_ids h2
  · exact (ldefineT_ids h2).imp id (.imp id (·.1))

theorem lenumObj_some {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : String × CType × Qual × Option Ast.Init} (h : lenumObj dm σ dcl = some (σ1, r)) :
    ∃ o items c d, dcl = .decl [.enum o items c] [d] ∧
      lenumDecl dm σ (.decl [.enum o items c] []) = some σ1 ∧
      (lenumDeclIds (.decl [.enum o items c] [])).all (fun y => (σ.ids y).isNone) = true ∧
      ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.prim "int"] [d]) = some r := by
  unfold lenumObj at h
  split at h
  · rename_i o items c d
    split at h
    · rename_i σ2 h2
      split at h
      · rename_i hf
        obtain ⟨r', h3, h4⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact ⟨o, items, c, d, rfl, h2, hf, h3⟩
      · cases h
    · cases h
  · cases h

theorem ltdefAgain_eq {σ : PEnv} {x : String} {t : CType} {c : Qual}
    (h : ltdefAgain σ x t c = true) : σ.ids x = some (.tdef t c) := by
  unfold ltdefAgain at h
  split at h
  · rename_i t' c' he
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact he
  · cases h

theorem ltagTdef_ids {σ σ1 : PEnv} {dcl : Ast.Decl} {x : String} {t : CType} {c : Qual}
    (h : ltagTdef dm σ dcl = some (σ1, x, t, c)) :
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  unfold ltagTdef at h
  split at h
  · split at h
    · rename_i hd
      obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      exact fwdFile_ids hd
    · cases h
  · split at h
    · split at h
      · rename_i hd
        obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        exact (ldefineT_ids hd).imp id (.imp id (·.1))
      · cases h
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

theorem lupd_name (x : String) (C : CType) (init : Option Ast.Init) (σ' : PEnv) (ext : Bool) (al : Nat)
    (p : LObj × Bool) : (lupd x C init σ' ext al p).1.name = p.1.name := by
  unfold lupd; split <;> rfl

theorem lupd_names (x : String) (C : CType) (init : Option Ast.Init) (σ' : PEnv) (ext : Bool) (al : Nat)
    (os : List (LObj × Bool)) : (os.map (lupd x C init σ' ext al)).map (·.1.name) = os.map (·.1.name) := by
  simp [List.map_map, Function.comp_def, lupd_name]

/-- The object a declaration at file scope declares, of the identifier
`x`, the type `t`, `const`-qualified if `c`, with the initializer
`init`, with `extern` if `ext`, where the identifiers in scope `σ1` are
those of `σ`, or those after the definition of the structure or union
type the declaration defines (§6.7.2.3p6). -/
def LObjDecl (dm : DataModel) (σ : PEnv) (dcl : Ast.Decl) (σ1 : PEnv)
    (r : String × CType × Qual × Option Ast.Init × Bool) : Prop :=
  lprotoOf σ.stags σ.tds dcl = none ∧
    ((lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = some r ∧ σ1 = σ) ∨
      (lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = none ∧ r.2.2.2.2 = false ∧
        ltagDecl dm σ dcl = some (σ1, some (r.1, r.2.1, r.2.2.1, r.2.2.2.1))))

theorem LObjDecl.ids {σ σ1 : PEnv} {dcl : Ast.Decl} {r : String × CType × Qual × Option Ast.Init × Bool}
    (h : LObjDecl dm σ dcl σ1 r) : σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call := by
  rcases h.2 with ⟨_, rfl⟩ | ⟨_, _, h⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ltagDecl_ids h

variable {frame : String → Nat} {ptrs : String → Pointer}

/-- What `lobjDecl` does: the first declaration of the identifier
(`lnewObj`), or another declaration of the object it denotes
(`lredecl`, §6.2.2p2, §6.7p4, §6.2.7p3). -/
theorem lobjDecl_some {σ σ1 : PEnv} {os os1 : List (LObj × Bool)} {x : String} {t : CType}
    {c : Qual} {init : Option Ast.Init} {ext : Bool} {al : Nat}
    (h : lobjDecl dm ptrs σ os x t c init ext al = some (σ1, os1)) :
    (σ.ids x = none ∧
      ldeclOk dm σ x (if init.isSome then ldim dm (σ.ecsIn x) σ.tags σ.bits t init else lfill (ldim dm (σ.ecsIn x) σ.tags σ.bits t init))
        = true ∧
      init.all (linitSOk dm (σ.bind x (.obj t c (ptrs x))) (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true ∧
      init.all (lstaticOk σ.tags (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true ∧ implName x = false ∧
      lknown os x = false ∧
      σ1 = σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t init) c (ptrs x)) ∧
      os1 = os ++ [({ name := x, ty := ldim dm (σ.ecsIn x) σ.tags σ.bits t init, init := init,
                      σ := σ.bind x (.obj t c (ptrs x)), const := c.const, volatile := c.volatile,
                      align := al }, !ext)]) ∨
    (∃ T0 p0, σ.ids x = some (.obj T0 c p0) ∧ lcompat T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init) = true ∧
      ldeclOk dm σ x (if init.isSome then ldim dm (σ.ecsIn x) σ.tags σ.bits t init
        else lfill (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init))) = true ∧
      init.all (linitSOk dm (σ.bind x (.obj (lcomposite T0 t) c (ptrs x)))
        (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true ∧
      init.all (lstaticOk σ.tags (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true ∧
      (init.isSome = true → ∀ p ∈ os, p.1.name = x → p.1.init = none) ∧
      σ1 = σ.bind x (.obj (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) c (ptrs x)) ∧
      os1 = os.map (lupd x (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) init
        (σ.bind x (.obj (lcomposite T0 t) c (ptrs x))) ext al)) := by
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
    exact .inl ⟨hx, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2, rfl, rfl⟩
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

/-- What `lalObj` reads: a declaration of an object, but for its alignment
specifiers. -/
theorem lalObj_some {σ σ1 : PEnv} {os os1 : List (LObj × Bool)} {rest : Ast.TransUnit}
    {dcl : Ast.Decl} (h : lalObj dm ptrs σ os rest dcl = some (σ1, os1)) :
    ∃ specs ds al ss x t c init ext, dcl = .decl specs ds ∧ σ.oalign dm specs = some (some al, ss) ∧
      lfileDecl (lsizeT dm σ) σ.stags σ.tds (.decl ss ds) = some (x, t, c, init, ext) ∧
      lobjDecl dm ptrs σ os x t c init ext al = some (σ1, os1) := by
  unfold lalObj at h
  split at h
  · rename_i specs ds
    split at h
    · rename_i al ss hal
      split at h
      · rename_i x t c init ext hd
        split at h
        · exact ⟨specs, ds, al, ss, x, t, c, init, ext, rfl, hal, hd, h⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- An identifier that is declared as a function of the return and parameter types (`ldeclared`), with a prototype or
without one. -/
theorem ldeclared_some {σ : PEnv} {x : String} {ret : CType} {tys : List CType} (h : ldeclared σ x ret tys = true) :
    ∃ w, σ.ids x = some (.fn x ret tys w) := by
  unfold ldeclared at h
  split at h
  · rename_i y r ts w he
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨w, he⟩
  · cases h

/-- What `lunitA` reads from a declaration at file scope: a declaration of
a function that is not a definition, of a new identifier or of one
declared as the same function; a declaration of an object (`LObjDecl`,
`lobjDecl`); or the definition of a structure or union type without a
declarator. -/
theorem lunitA_decl {σ : PEnv} {os : List (LObj × Bool)} {l : Nat} {dcl : Ast.Decl}
    {rest : Ast.TransUnit} {fs : List (String × LFun)} {os' : List LObj}
    (h : lunitA dm frame ptrs σ os (.decl l dcl :: rest) = some (fs, os')) :
    (∃ x ret tys v, lprotoOf σ.stags σ.tds dcl = some (x, ret, tys) ∧ v = lcompV σ x (lnoProtoD dcl) ∧
      ((σ.ids x = none ∧ lknown os x = false ∧
          lunitA dm frame ptrs (σ.bind x (.fn x ret tys v)) os rest = some (fs, os') ∧
          ∃ f, fs.lookup x = some f ∧ f.ret = ret ∧ f.params.map (·.2) = tys) ∨
        ((∃ w, σ.ids x = some (.fn x ret tys w)) ∧
          lunitA dm frame ptrs (σ.bind x (.fn x ret tys v)) os rest = some (fs, os')))) ∨
    (∃ σ1 x t c init ext σ2 os2, LObjDecl dm σ dcl σ1 (x, t, c, init, ext) ∧
      lobjDecl dm ptrs σ1 os x t c init ext = some (σ2, os2) ∧
      lunitA dm frame ptrs σ2 os2 rest = some (fs, os')) ∨
    (∃ σ1, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = some (σ1, none) ∧ lunitA dm frame ptrs σ1 os rest = some (fs, os')) ∨
    (∃ σ1, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = none ∧ lenumDecl dm σ dcl = some σ1 ∧
      (lenumDeclIds dcl).all (fun y => (σ.ids y).isNone) = true ∧
      (lenumDeclIds dcl).all (fun y => !lknown os y) = true ∧
      lunitA dm frame ptrs σ1 os rest = some (fs, os')) ∨
    (∃ x t c, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = none ∧ lenumDecl dm σ dcl = none ∧ ltdef dm σ dcl = some (x, t, c) ∧
      ((σ.ids x = none ∧ lknown os x = false) ∨ σ.ids x = some (.tdef t c)) ∧
      lunitA dm frame ptrs (σ.bind x (.tdef t c)) os rest = some (fs, os')) ∨
    (∃ σ1 x t c, lprotoOf σ.stags σ.tds dcl = none ∧ lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = none ∧
      ltagDecl dm σ dcl = none ∧ lenumDecl dm σ dcl = none ∧ ltdef dm σ dcl = none ∧
      ltagTdef dm σ dcl = some (σ1, x, t, c) ∧ (σ1.ids x = none ∧ lknown os x = false) ∧
      lunitA dm frame ptrs (σ1.bind x (.tdef t c)) os rest = some (fs, os')) ∨
    (∃ σ1 x t c init σ2 os2, lenumObj dm σ dcl = some (σ1, (x, t, c, init)) ∧
      (lenumObjIds dcl).all (fun y => !lknown os y) = true ∧
      lobjDecl dm ptrs σ1 os x t c init false = some (σ2, os2) ∧
      lunitA dm frame ptrs σ2 os2 rest = some (fs, os')) ∨
    (∃ x t c, lprotoOf σ.stags σ.tds dcl = none ∧
      lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = some (x, t, c, none, true) ∧
      σ.ids x = none ∧ lknown os x = false ∧ implName x = false ∧
      lunitA dm frame ptrs σ (os ++ [(lextObj σ x t c, false)]) rest = some (fs, os')) ∨
    (∃ x t c, lprotoOf σ.stags σ.tds dcl = none ∧
      lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = some (x, t, c, none, true) ∧
      σ.ids x = none ∧ lextKnown os x t c = true ∧
      lunitA dm frame ptrs σ os rest = some (fs, os')) ∨
    (lassertOk dm σ dcl = true ∧ lunitA dm frame ptrs σ os rest = some (fs, os')) ∨
    (∃ specs ds al ss x t c init ext σ2 os2, dcl = .decl specs ds ∧
      σ.oalign dm specs = some (some al, ss) ∧
      lfileDecl (lsizeT dm σ) σ.stags σ.tds (.decl ss ds) = some (x, t, c, init, ext) ∧
      lobjDecl dm ptrs σ os x t c init ext al = some (σ2, os2) ∧
      lunitA dm frame ptrs σ2 os2 rest = some (fs, os')) := by
  simp only [lunitA] at h
  split at h
  · rename_i x ret tys hp
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hx
      obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · rename_i f hf
        split at h2
        · rename_i hc
          cases h2
          exact .inl ⟨x, ret, tys, _, hp, rfl, .inl ⟨hx.1, hx.2, h1, f, hf, hc.1, hc.2⟩⟩
        · cases h2
      · cases h2
    · rename_i hx
      split at h
      · rename_i hd
        exact .inl ⟨x, ret, tys, _, hp, rfl, .inr ⟨ldeclared_some hd, h⟩⟩
      · cases h
  · rename_i hp
    split at h
    · rename_i x t c init ext hd
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hc
        obtain ⟨⟨⟨⟨⟨he, hi⟩, hx⟩, hk⟩, hn⟩, -⟩ := hc
        subst he
        cases init with
        | some _ => cases hi
        | none =>
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, t, c, hp, hd, hx, hk, hn, h⟩)))))))
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          obtain ⟨⟨⟨he, hi⟩, hx⟩, hk⟩ := hc
          subst he
          cases init with
          | some _ => cases hi
          | none =>
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, t, c, hp, hd, hx, hk, h⟩))))))))
        · split at h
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
            simp only [Bool.and_eq_true] at hf
            exact .inr (.inr (.inr (.inl ⟨σ1, hp, hd, ht, he, hf.1, hf.2, h⟩)))
          · cases h
        · rename_i he
          split at h
          · rename_i σ1 x t c init heo
            split at h
            · rename_i hk
              split at h
              · rename_i σ2 os2 ho
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨σ1, x, t, c, init, σ2, os2, heo, hk,
                  ho, h⟩))))))
              · cases h
            · cases h
          · rename_i heo
            split at h
            · rename_i x t c htd
              split at h
              · rename_i hx
                simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none,
                  Bool.not_eq_true'] at hx
                exact .inr (.inr (.inr (.inr (.inl ⟨x, t, c, hp, hd, ht, he, htd,
                  hx.imp_right ltdefAgain_eq, h⟩))))
              · cases h
            · rename_i htd
              split at h
              · rename_i σ1 x t c htt
                split at h
                · rename_i hx
                  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hx
                  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨σ1, x, t, c, hp, hd, ht, he, htd, htt, hx,
                    h⟩)))))
                · cases h
              · split at h
                · rename_i hla
                  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hla, h⟩)))))))))
                · split at h
                  · rename_i hal
                    obtain ⟨specs, ds, al, ss, x, t, c, init, ext, h1, h2, h3, h4⟩ := lalObj_some hal
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨specs, ds, al, ss,
                      x, t, c, init, ext, _, _, h1, h2, h3, h4, h⟩)))))))))
                  · cases h

/-- What `lunitA` reads from a function definition (§6.9.1): a definition
with a prototype or an empty list (`lvoidPars`), `static` or not (`lnoStatic`, §6.2.2p3), of a new
identifier or of one declared as the same function. -/
theorem lunitA_fn {σ : PEnv} {os : List (LObj × Bool)} {l : Nat} {specs : List Ast.Spec}
    {d : Ast.Declarator} {kr : List Ast.Decl} {body : List Ast.BlockItem} {rest : Ast.TransUnit}
    {fs : List (String × LFun)} {os' : List LObj}
    (h : lunitA dm frame ptrs σ os (.fn l specs d kr body :: rest) = some (fs, os')) :
    kr = [] ∧ ∃ x ret params quals fs' v, v = lcompV σ x (lnoProto d) ∧
      lfunDecl dm σ.ecs σ.stags σ.tds (lnoStatic specs) (lvoidPars d) = some (x, ret, params, quals) ∧
      ((σ.ids x).isNone && !lknown os x || ldeclared σ x ret (params.map (·.2))) = true ∧
      lfunOk dm ((σ.bind x (.fn x ret (params.map (·.2)) v)).withStats ptrs (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params quals body)) ret params quals body = true ∧
      implName x = false ∧
      lunitA dm frame ptrs (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params quals body)
        (os ++ (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params quals body).map (·, true)) rest = some (fs', os') ∧
      x ∉ fs'.map (·.1) ∧
      fs = (x, LFun.mk ((σ.bind x (.fn x ret (params.map (·.2)) v)).withStats ptrs (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params quals body)) ret params body (frame x) quals (lregs d)) ::
        fs' ∧
      lstatsOk dm (σ.bind x (.fn x ret (params.map (·.2)) v)) os (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params quals body) = true := by
  cases kr with
  | cons _ _ => simp [lunitA] at h
  | nil =>
    refine ⟨rfl, ?_⟩
    simp only [lunitA] at h
    split at h
    · rename_i x ret params quals hd
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨x, ret, params, quals, r.1, _, rfl, hd, hc.1.1.1, hc.1.1.2, hc.1.2, h1, hx, rfl, hc.2⟩
      · cases h
    · cases h

theorem lunitA_nil {σ : PEnv} {os : List (LObj × Bool)} {fs : List (String × LFun)}
    {os' : List LObj} (h : lunitA dm frame ptrs σ os [] = some (fs, os')) :
    fs = [] ∧ os.all (fun p => p.2 || (σ.ids p.1.name).isNone) = true ∧
      os' = (os.filter (·.2)).map fun p => { p.1 with ty := lfill p.1.ty } := by
  simp only [lunitA, lfinish] at h
  split at h
  · rename_i ha
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, ha, h.2.symm⟩
  · cases h

/-! ## The functions and objects of a translation unit -/

/-- After a declaration at file scope, `lunitA` reads the rest of the
translation unit, with the same function definitions. -/
theorem lunitA_rest {σ : PEnv} {os : List (LObj × Bool)} {l : Nat} {dcl : Ast.Decl}
    {rest : Ast.TransUnit} {fs : List (String × LFun)} {os' : List LObj}
    (h : lunitA dm frame ptrs σ os (.decl l dcl :: rest) = some (fs, os')) :
    ∃ σ1 os1, lunitA dm frame ptrs σ1 os1 rest = some (fs, os') := by
  rcases lunitA_decl h with ⟨_, _, _, _, _, _, ⟨_, _, h1, _⟩ | ⟨_, h1⟩⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1⟩ |
    ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1⟩ <;>
  exact ⟨_, _, h1⟩

/-- The function definitions of a translation unit of the fragment have
distinct identifiers (§6.9p3, p5). -/
theorem lunitA_names :
    ∀ (tu : Ast.TransUnit) (σ : PEnv) (os : List (LObj × Bool)) (fs : List (String × LFun))
      (os' : List LObj), lunitA dm frame ptrs σ os tu = some (fs, os') → (fs.map (·.1)).Nodup
  | [], _, _, fs, os', h => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp
  | .decl _ _ :: rest, _, _, _, _, h => by
    obtain ⟨_, _, h1⟩ := lunitA_rest h
    exact lunitA_names rest _ _ _ _ h1
  | .fn .. :: rest, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, v, _, _, _, _, _, h1, hx, rfl, -⟩ := lunitA_fn h
    exact List.nodup_cons.2 ⟨hx, lunitA_names rest _ _ _ _ h1⟩

/-- The functions `lunitA` reads from a translation unit: each takes the
frame `frame` gives for its identifier, and is of the fragment. -/
theorem lunitA_mem :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
    ∀ x f, fs.lookup x = some f → f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.quals f.body = true
  | _, _, [], fs, os', h, x, f, hx => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp at hx
  | _, _, .decl _ _ :: _, _, _, h, x, f, hx => by
    obtain ⟨_, _, h1⟩ := lunitA_rest h
    exact lunitA_mem h1 x f hx
  | _, _, .fn .. :: _, _, _, h, x, f, hx => by
    obtain ⟨_, y, _, _, _, _, v, _, _, _, hok, _, h1, _, rfl, -⟩ := lunitA_fn h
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
    obtain ⟨_, _, h1⟩ := lunitA_rest h
    exact lunitA_noImpl h1 y hy
  | _, _, .fn .. :: _, _, _, h, y, hy => by
    obtain ⟨_, x, _, _, _, _, v, _, _, _, _, hi, h1, _, rfl, -⟩ := lunitA_fn h
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hi
    · exact lunitA_noImpl h1 y hy

/-- What an object declared so far and in scope has (`lunitA`): it is
denoted by its identifier, with its type and qualification, at its
pointer (§6.2.1p4); it is in a scope in which its identifier denotes an
object at its pointer (§6.2.1p7); it is of the fragment once complete
(`lfill`, §6.9.2p2); with an initializer, its type is complete
(§6.7.9p22) and the initializer is of the fragment; and its identifier
is no name of the implementation. -/
def AccOk1 (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (p : LObj × Bool) : Prop :=
  σ.ids p.1.name = some (.obj p.1.ty p.1.qual (ptrs p.1.name)) ∧
    (∃ t c, p.1.σ.ids p.1.name = some (.obj t c (ptrs p.1.name))) ∧
    ldeclOk dm p.1.σ p.1.name (lfill p.1.ty) = true ∧
    (∀ i, p.1.init = some i → lincomplete p.1.ty = false ∧ linitSOk dm p.1.σ p.1.ty i = true ∧
      lstaticOk p.1.σ.tags p.1.ty i = true) ∧
    implName p.1.name = false

/-- What an object that a block declares with static storage duration has
(`lstatsOk`): a complete type of the fragment (§6.7p7), an initializer of
the fragment, if any, and a name that is none of the implementation's. -/
def StatOk (dm : DataModel) (o : LObj) : Prop :=
  ldeclOk dm o.σ o.name o.ty = true ∧
    (∀ i, o.init = some i → linitSOk dm o.σ o.ty i = true ∧ lstaticOk o.σ.tags o.ty i = true) ∧
    implName o.name = false

/-- What `lstatsOk` checks. -/
theorem lstatsOk_some {σ : PEnv} {os : List (LObj × Bool)} {B : List LObj}
    (h : lstatsOk dm σ os B = true) :
    (∀ o ∈ B, StatOk dm o ∧ lknown os o.name = false ∧ σ.ids o.name = none) ∧
      (B.map (·.name)).Nodup := by
  simp only [lstatsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  refine ⟨fun o ho => ?_, h.2⟩
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h.1 o ho
  exact ⟨⟨h1, fun i hi => ⟨by simpa [hi] using h2, by simpa [hi] using h3⟩, h4⟩, h5, h6⟩

/-- What the objects declared so far have (`lunitA`): each is in scope
(`AccOk1`), or its name is no identifier in scope, and it is an object
the translation unit does not define (`lextObj`), or one with static
storage duration of a block (`StatOk`). -/
def AccOk (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) :
    Prop :=
  ∀ p ∈ os, AccOk1 dm ptrs σ p ∨ (σ.ids p.1.name = none ∧ (p.2 = false ∨ StatOk dm p.1))

theorem lknown_of {os : List (LObj × Bool)} {p : LObj × Bool} (hp : p ∈ os) :
    lknown os p.1.name = true :=
  List.any_eq_true.2 ⟨p, hp, by simp⟩

theorem AccOk.ne {σ : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os) {x : String}
    (hx : ∀ t c q, σ.ids x ≠ some (.obj t c q)) (hk : σ.ids x ≠ none ∨ lknown os x = false) :
    ∀ p ∈ os, p.1.name ≠ x := fun p hp e => by
  rcases h p hp with h1 | ⟨h1, -⟩
  · exact hx _ _ _ (by rw [← e]; exact h1.1)
  · rcases hk with hk | hk
    · exact hk (by rw [← e]; exact h1)
    · have := lknown_of hp
      rw [e, hk] at this
      cases this

theorem AccOk.bindNe {σ : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os) {x : String}
    {d : PDen} (hx : ∀ t c q, σ.ids x ≠ some (.obj t c q))
    (hk : σ.ids x ≠ none ∨ lknown os x = false) : AccOk dm ptrs (σ.bind x d) os := fun p hp => by
  have hne := h.ne hx hk p hp
  rcases h p hp with h1 | h1
  · exact .inl ⟨by rw [bind_ids_ne hne]; exact h1.1, h1.2⟩
  · exact .inr ⟨by rw [bind_ids_ne hne]; exact h1.1, h1.2⟩

theorem AccOk.ids {σ σ' : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os)
    (he : σ'.ids = σ.ids) : AccOk dm ptrs σ' os := fun p hp => by
  rcases h p hp with h1 | h1
  · exact .inl ⟨by rw [he]; exact h1.1, h1.2⟩
  · exact .inr ⟨by rw [he]; exact h1.1, h1.2⟩

/-- A declaration of enumeration constants keeps what the identifiers
that are not among them denote (§6.2.1p4). -/
theorem lenumDecl_other {σ σ1 : PEnv} {d : Ast.Decl} (h : lenumDecl dm σ d = some σ1) (y : String)
    (hy : y ∉ lenumDeclIds d) : σ1.ids y = σ.ids y := by
  obtain ⟨o, items, c, rfl, h⟩ := lenumDecl_some h
  rw [← PEnv.enumTag_ids σ o]
  exact lenumerators_other h y hy

/-- A declaration of enumeration constants none of whose identifiers is
declared before it (§6.7p3) keeps what the objects declared so far have
(`AccOk`). -/
theorem AccOk.enum {σ σ1 : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os)
    {d : Ast.Decl} (he : lenumDecl dm σ d = some σ1)
    (hf : (lenumDeclIds d).all (fun y => (σ.ids y).isNone) = true)
    (hk : (lenumDeclIds d).all (fun y => !lknown os y) = true) : AccOk dm ptrs σ1 os :=
  fun p hp => by
    rcases h p hp with h1 | h1
    · exact .inl ⟨by rw [lenumDecl_keep he hf _ (by rw [h1.1]; rfl)]; exact h1.1, h1.2⟩
    · refine .inr ⟨?_, h1.2⟩
      rw [lenumDecl_other he _ (fun hm => ?_)]
      · exact h1.1
      · have := List.all_eq_true.1 hk _ hm
        rw [lknown_of hp] at this
        cases this

/-- A declaration of an object keeps what the objects declared so far
have (`AccOk`). -/
theorem AccOk.objDecl {σ σ1 : PEnv} {os os1 : List (LObj × Bool)} {x : String} {t : CType}
    {c : Qual} {init : Option Ast.Init} {ext : Bool} {al : Nat} (h : AccOk dm ptrs σ os)
    (hd : lobjDecl dm ptrs σ os x t c init ext al = some (σ1, os1)) : AccOk dm ptrs σ1 os1 := by
  rcases lobjDecl_some hd with ⟨hx, hok, hio, hst, hi, hk, rfl, rfl⟩ |
    ⟨T0, p0, hx, hcp, hok, hio, hst, -, rfl, rfl⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (h.bindNe (by simp [hx]) (.inr hk)) p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      refine .inl ⟨by simp [PEnv.bind], ⟨t, c, by simp [PEnv.bind]⟩, ?_, fun i hii => ?_, hi⟩
      · cases init with
        | none => simpa [ldeclOk_bind] using hok
        | some i =>
          simp only [Option.isSome_some, ↓reduceIte] at hok
          simp only [lfill_of _ (ldeclOk_lincomplete hok)]
          exact hok
      · simp only at hii
        subst hii
        simp only [Option.isSome_some, ↓reduceIte] at hok
        exact ⟨ldeclOk_lincomplete hok, by simpa using hio, by simpa [PEnv.bind] using hst⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases h q hq with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
    · left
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
            exact ⟨hT, by simpa using hio, by simpa [PEnv.bind] using hst⟩
          | none =>
            simp only [Option.none_or] at hii
            obtain ⟨hT0, h6, h7⟩ := h4 i hii
            simp only [Option.isNone_none, hii, Option.isSome_some, Bool.and_self, ↓reduceIte,
              lcomposite_of hT0]
            exact ⟨hT0, h6, h7⟩
      · simp only [hn, ↓reduceIte]
        exact ⟨by rw [bind_ids_ne hn]; exact h1, h2, h3, h4, h5⟩
    · have hn : q.1.name ≠ x := fun e => by rw [e, hx] at h1; cases h1
      right
      simp only [lupd, hn, ↓reduceIte]
      exact ⟨by rw [bind_ids_ne hn]; exact h1, h2⟩

/-- An object the translation unit does not define (`lextObj`) keeps what
the objects declared so far have (`AccOk`). -/
theorem AccOk.ext {σ : PEnv} {os : List (LObj × Bool)} (h : AccOk dm ptrs σ os) {x : String}
    {t : CType} {c : Qual} (hx : σ.ids x = none) :
    AccOk dm ptrs σ (os ++ [(lextObj σ x t c, false)]) := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact .inr ⟨hx, .inl rfl⟩

/-- The objects with static storage duration of the blocks of a function
keep what the objects declared so far have (`AccOk`). -/
theorem AccOk.stats {σ σ' : PEnv} {os : List (LObj × Bool)} {B : List LObj} (h : AccOk dm ptrs σ os)
    (hB : lstatsOk dm σ os B = true) (he : σ'.ids = σ.ids) :
    AccOk dm ptrs σ' (os ++ B.map (·, true)) := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact (h.ids he) p hp
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, -, h2⟩ := (lstatsOk_some hB).1 o ho
    exact .inr ⟨by rw [he]; exact h2, .inr h1⟩

/-- What the objects declared so far are not known by stays so as a
function is declared. -/
theorem lstatsOk_nodup {σ : PEnv} {os : List (LObj × Bool)} {B : List LObj}
    (hB : lstatsOk dm σ os B = true) (hn : (os.map (·.1.name)).Nodup) :
    ((os ++ B.map (·, true)).map (·.1.name)).Nodup := by
  obtain ⟨h1, h2⟩ := lstatsOk_some hB
  rw [List.map_append, List.map_map]
  refine List.nodup_append.2 ⟨hn, h2, fun a ha b hb => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
  intro e
  have := lknown_of hp
  simp only [Function.comp_apply] at e
  rw [e, (h1 o ho).2.1] at this
  cases this

/-- The objects `lunitA` reads from a translation unit: the declaration
of each is of the fragment, and so is its initializer, if it has
one; its identifier is no name of the implementation. -/
theorem lunitA_objs :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → AccOk dm ptrs σ os →
    ∀ o ∈ os', (ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitSOk dm o.σ o.ty i = true ∧ lstaticOk o.σ.tags o.ty i = true) ∧
      implName o.name = false
  | _, _, [], fs, os', h, ha, o, ho => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    obtain ⟨hp, hd⟩ := List.mem_filter.1 hp
    rcases ha p hp with ⟨-, h2, h3, h4, h5⟩ | ⟨-, h2 | ⟨h3, h4, h5⟩⟩
    · refine ⟨⟨h3, fun i hi => ?_⟩, h5⟩
      obtain ⟨hT, h6, h7⟩ := h4 i hi
      simp only [lfill_of _ hT]
      exact ⟨h6, h7⟩
    · rw [h2] at hd; cases hd
    · dsimp only
      rw [lfill_of _ (ldeclOk_lincomplete h3)]
      exact ⟨⟨h3, h4⟩, h5⟩
  | σ, _, .decl _ _ :: _, _, _, h, ha, o, ho => by
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, hk, h1, _⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, hk, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, hk, hd, h1⟩ | ⟨x, t, c, _, _, hx, hk, _, h1⟩ |
      ⟨x, t, c, _, _, hx, hk, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · exact lunitA_objs h1 (ha.bindNe (by simp [hx]) (.inr hk)) o ho
    · exact lunitA_objs h1 (ha.bindNe (by simp [hw]) (.inl (by simp [hw]))) o ho
    · exact lunitA_objs h1 ((ha.ids hld.ids.1).objDecl hd) o ho
    · exact lunitA_objs h1 (ha.ids (ltagDecl_ids ht).1) o ho
    · exact lunitA_objs h1 (ha.enum he hfr hk) o ho
    · exact lunitA_objs h1 (ha.bindNe (by rcases hx with ⟨hx, -⟩ | hx <;> simp [hx])
        (by rcases hx with ⟨-, hx⟩ | hx <;> simp [hx])) o ho
    · exact lunitA_objs h1 ((ha.ids (ltagTdef_ids htt).1).bindNe (by simp [hx.1]) (.inr hx.2)) o ho
    · obtain ⟨o0, it0, c0, d0, rfl, he, hfr, -⟩ := lenumObj_some heo
      exact lunitA_objs h1 ((ha.enum he hfr hk).objDecl hd) o ho
    · exact lunitA_objs h1 (ha.ext hx) o ho
    · exact lunitA_objs h1 ha o ho
    · exact lunitA_objs h1 ha o ho
    · exact lunitA_objs h1 (ha.objDecl hd) o ho
  | σ, _, .fn .. :: _, _, _, h, ha, o, ho => by
    obtain ⟨_, x, ret, params, _, _, v, _, _, hc, _, _, h1, _, rfl, hB⟩ := lunitA_fn h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at hc
    refine lunitA_objs h1 ((ha.bindNe (fun t c q he => ?_) ?_).stats hB (tagsF_ids _ _ _ _ _)) o ho
    · rcases hc with ⟨hn, -⟩ | hd
      · rw [hn] at he; cases he
      · simp only [ldeclared, he] at hd; cases hd
    · rcases hc with ⟨-, hk⟩ | hd
      · exact .inr hk
      · left; intro he; simp only [ldeclared, he] at hd; cases hd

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
    exact .inl (List.mem_map_of_mem (List.mem_filter.1 hp).1)
  | σ, os, .decl _ _ :: _, _, _, h, o, ho => by
    have hbind : ∀ {x : String} {d : PDen} {τ : PEnv} (he : τ.ids = σ.ids),
        o.name ∈ os.map (·.1.name) ∨ (τ.bind x d).ids o.name = none →
        o.name ∈ os.map (·.1.name) ∨ σ.ids o.name = none := by
      intro x d τ he h2
      rcases h2 with h2 | h2
      · exact .inl h2
      · by_cases e : o.name = x
        · rw [e, bind_ids_self] at h2; cases h2
        · rw [bind_ids_ne e, he] at h2; exact .inr h2
    have hobj : ∀ {σ1 σ2 : PEnv} {os2 : List (LObj × Bool)} {x : String} {t : CType} {c : Qual}
        {init : Option Ast.Init} {ext : Bool} {al : Nat}, lobjDecl dm ptrs σ1 os x t c init ext al = some (σ2, os2) →
        (o.name ∈ os2.map (·.1.name) ∨ σ2.ids o.name = none) →
        o.name ∈ os.map (·.1.name) ∨ σ1.ids o.name = none := by
      intro σ1 σ2 os2 x t c init ext al hd h2
      rcases h2 with h2 | h2
      · rcases lobjDecl_some hd with ⟨hx, -, -, -, -, -, rfl, rfl⟩ |
          ⟨T0, p0, hx, -, -, -, -, -, rfl, rfl⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at h2
          rcases h2 with h2 | h2
          · exact .inl h2
          · rw [h2]; exact .inr hx
        · left
          rwa [lupd_names] at h2
      · rcases lobjDecl_some hd with ⟨hx, -, -, -, -, -, rfl, -⟩ | ⟨T0, p0, hx, -, -, -, -, -, rfl, -⟩
        · by_cases e : o.name = x
          · rw [e, bind_ids_self] at h2; cases h2
          · rw [bind_ids_ne e] at h2; exact .inr h2
        · by_cases e : o.name = x
          · rw [e, bind_ids_self] at h2; cases h2
          · rw [bind_ids_ne e] at h2; exact .inr h2
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, -, h1, _⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, -, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, -, hd, h1⟩ | ⟨x, t, c, _, _, hx, -, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · exact hbind rfl (lunitA_objFresh h1 o ho)
    · exact hbind rfl (lunitA_objFresh h1 o ho)
    · rw [← hld.ids.1]
      exact hobj hd (lunitA_objFresh h1 o ho)
    · rw [← (ltagDecl_ids ht).1]
      exact lunitA_objFresh h1 o ho
    · rcases lunitA_objFresh h1 o ho with h2 | h2
      · exact .inl h2
      · rcases (lenumDecl_ids he).choose_spec.2 o.name with e | ⟨v, e⟩ <;> rw [e] at h2
        · exact .inr h2
        · cases h2
    · exact hbind rfl (lunitA_objFresh h1 o ho)
    · exact hbind (ltagTdef_ids htt).1 (lunitA_objFresh h1 o ho)
    · obtain ⟨o0, it0, c0, d0, -, he, -, -⟩ := lenumObj_some heo
      rcases hobj hd (lunitA_objFresh h1 o ho) with H | H
      · exact .inl H
      · rcases (lenumDecl_ids he).choose_spec.2 o.name with e | ⟨v, e⟩ <;> rw [e] at H
        · exact .inr H
        · cases H
    · rcases lunitA_objFresh h1 o ho with h2 | h2
      · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at h2
        rcases h2 with h2 | h2
        · exact .inl h2
        · rw [h2]; exact .inr hx
      · exact .inr h2
    · exact lunitA_objFresh h1 o ho
    · exact lunitA_objFresh h1 o ho
    · exact hobj hd (lunitA_objFresh h1 o ho)
  | σ, _, .fn .. :: _, _, _, h, o, ho => by
    obtain ⟨_, x, _, _, _, _, v, _, _, _, _, _, h1, _, rfl, hB⟩ := lunitA_fn h
    have hbn : ∀ (d : PDen) y, (σ.bind x d).ids y = none → σ.ids y = none := fun d y hy => by
      by_cases e : y = x
      · rw [e, bind_ids_self] at hy; cases hy
      · rwa [bind_ids_ne e] at hy
    rcases lunitA_objFresh h1 o ho with h2 | h2
    · rw [List.map_append, List.mem_append, List.map_map] at h2
      rcases h2 with h2 | h2
      · exact .inl h2
      · obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h2
        have := ((lstatsOk_some hB).1 b hb).2.2
        simp only [Function.comp_apply] at hbe
        rw [hbe] at this
        exact .inr (hbn _ _ this)
    · by_cases e : o.name = x
      · rw [tagsF_ids, e, bind_ids_self] at h2; cases h2
      · rw [tagsF_ids, bind_ids_ne e] at h2; exact .inr h2

theorem bind_isSome_of {σ : PEnv} {x y : String} {d : PDen} (h : (σ.ids y).isSome = true) :
    ((σ.bind x d).ids y).isSome = true := by
  by_cases e : y = x
  · rw [e, bind_ids_self]; rfl
  · rw [bind_ids_ne e]; exact h

/-- The objects declared before a translation unit whose identifiers are
in scope are objects of it: the unit defines them (§6.9.2p2). -/
theorem lunitA_objSub :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
      ∀ p ∈ os, (σ.ids p.1.name).isSome = true → p.1.name ∈ os'.map (·.name)
  | σ, _, [], fs, os', h, p, hp, hs => by
    obtain ⟨-, hall, rfl⟩ := lunitA_nil h
    have hd : p.2 = true := by
      have := List.all_eq_true.1 hall p hp
      rw [Option.isSome_iff_ne_none] at hs
      simpa [Option.isNone_iff_eq_none, hs] using this
    rw [List.map_map]
    exact List.mem_map_of_mem (f := fun p => p.1.name) (List.mem_filter.2 ⟨hp, hd⟩)
  | σ, os, .decl _ _ :: _, _, _, h, p, hp, hs => by
    have hobj : ∀ {σ1 σ2 : PEnv} {os2 : List (LObj × Bool)} {x : String} {t : CType} {c : Qual}
        {init : Option Ast.Init} {ext : Bool} {al : Nat} {os'' : List LObj},
        lobjDecl dm ptrs σ1 os x t c init ext al = some (σ2, os2) → (σ1.ids p.1.name).isSome = true →
        (∀ q ∈ os2, (σ2.ids q.1.name).isSome = true → q.1.name ∈ os''.map (·.name)) →
        p.1.name ∈ os''.map (·.name) := by
      intro σ1 σ2 os2 x t c init ext al os'' hd hs1 ih
      rcases lobjDecl_some hd with ⟨-, -, -, -, -, -, rfl, rfl⟩ |
        ⟨T0, p0, -, -, -, -, -, -, rfl, rfl⟩
      · exact ih p (List.mem_append_left _ hp) (bind_isSome_of hs1)
      · have := ih _ (List.mem_map_of_mem (f := lupd x (lcomposite T0
          (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t init)) init (σ1.bind x (.obj (lcomposite T0 t) c (ptrs x)))
          ext al) hp) (by rw [lupd_name]; exact bind_isSome_of hs1)
        rwa [lupd_name] at this
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, -, h1, _⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, -, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, -, hd, h1⟩ | ⟨x, t, c, _, _, hx, -, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · exact lunitA_objSub h1 p hp (bind_isSome_of hs)
    · exact lunitA_objSub h1 p hp (bind_isSome_of hs)
    · exact hobj hd (by rw [hld.ids.1]; exact hs) (fun q hq hq' => lunitA_objSub h1 q hq hq')
    · exact lunitA_objSub h1 p hp (by rw [(ltagDecl_ids ht).1]; exact hs)
    · exact lunitA_objSub h1 p hp (by rw [lenumDecl_keep he hfr _ hs]; exact hs)
    · exact lunitA_objSub h1 p hp (bind_isSome_of hs)
    · exact lunitA_objSub h1 p hp (bind_isSome_of (by rw [(ltagTdef_ids htt).1]; exact hs))
    · obtain ⟨o0, it0, c0, d0, -, he, hfr, -⟩ := lenumObj_some heo
      exact hobj hd (by rw [lenumDecl_keep he hfr _ hs]; exact hs)
        (fun q hq hq' => lunitA_objSub h1 q hq hq')
    · exact lunitA_objSub h1 p (List.mem_append_left _ hp) hs
    · exact lunitA_objSub h1 p hp hs
    · exact lunitA_objSub h1 p hp hs
    · exact hobj hd hs (fun q hq hq' => lunitA_objSub h1 q hq hq')
  | σ, _, .fn .. :: _, _, _, h, p, hp, hs => by
    obtain ⟨_, x, _, _, _, _, v, _, _, _, _, _, h1, _, rfl, -⟩ := lunitA_fn h
    exact lunitA_objSub h1 p (List.mem_append_left _ hp) (by rw [tagsF_ids]; exact bind_isSome_of hs)

/-- The objects defined before a translation unit are objects of it
(§6.9.2), whatever their names denote: those of the blocks of functions
are in no scope of the unit (§6.2.2p6). -/
theorem lunitA_defSub :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
      ∀ p ∈ os, p.2 = true → p.1.name ∈ os'.map (·.name)
  | σ, _, [], fs, os', h, p, hp, hs => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    rw [List.map_map]
    exact List.mem_map_of_mem (f := fun p => p.1.name) (List.mem_filter.2 ⟨hp, hs⟩)
  | σ, os, .decl _ _ :: _, _, _, h, p, hp, hs => by
    have hobj : ∀ {σ1 σ2 : PEnv} {os2 : List (LObj × Bool)} {x : String} {t : CType} {c : Qual}
        {init : Option Ast.Init} {ext : Bool} {al : Nat} {os'' : List LObj},
        lobjDecl dm ptrs σ1 os x t c init ext al = some (σ2, os2) →
        (∀ q ∈ os2, q.2 = true → q.1.name ∈ os''.map (·.name)) →
        p.1.name ∈ os''.map (·.name) := by
      intro σ1 σ2 os2 x t c init ext al os'' hd ih
      rcases lobjDecl_some hd with ⟨-, -, -, -, -, -, rfl, rfl⟩ |
        ⟨T0, p0, -, -, -, -, -, -, rfl, rfl⟩
      · exact ih p (List.mem_append_left _ hp) hs
      · have := ih _ (List.mem_map_of_mem (f := lupd x (lcomposite T0
          (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t init)) init (σ1.bind x (.obj (lcomposite T0 t) c (ptrs x)))
          ext al) hp) (by unfold lupd; split <;> simp [hs])
        rwa [lupd_name] at this
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, -, h1, _⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, -, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, -, hd, h1⟩ | ⟨x, t, c, _, _, hx, -, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · exact lunitA_defSub h1 p hp hs
    · exact lunitA_defSub h1 p hp hs
    · exact hobj hd (fun q hq hq' => lunitA_defSub h1 q hq hq')
    · exact lunitA_defSub h1 p hp hs
    · exact lunitA_defSub h1 p hp hs
    · exact lunitA_defSub h1 p hp hs
    · exact lunitA_defSub h1 p hp hs
    · exact hobj hd (fun q hq hq' => lunitA_defSub h1 q hq hq')
    · exact lunitA_defSub h1 p (List.mem_append_left _ hp) hs
    · exact lunitA_defSub h1 p hp hs
    · exact lunitA_defSub h1 p hp hs
    · exact hobj hd (fun q hq hq' => lunitA_defSub h1 q hq hq')
  | σ, _, .fn .. :: _, _, _, h, p, hp, hs => by
    obtain ⟨_, x, _, _, _, _, v, _, _, _, _, _, h1, _, rfl, -⟩ := lunitA_fn h
    exact lunitA_defSub h1 p (List.mem_append_left _ hp) hs

/-- The functions a translation unit defines are declared by no
declaration before it, or as functions (§6.9.1, §6.2.2p2). -/
theorem lunitA_funFresh :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') →
      ∀ y ∈ fs.map (·.1), σ.ids y = none ∨ ∃ r ps v, σ.ids y = some (.fn y r ps v)
  | _, _, [], fs, os', h, y, hy => by
    obtain ⟨rfl, -⟩ := lunitA_nil h; simp at hy
  | σ, _, .decl _ _ :: _, _, _, h, y, hy => by
    have hbind : ∀ {x : String} {d : PDen} {τ : PEnv} (he : τ.ids = σ.ids),
        (∀ g r ps v, d ≠ .fn g r ps v) →
        ((τ.bind x d).ids y = none ∨ ∃ r ps v, (τ.bind x d).ids y = some (.fn y r ps v)) →
        σ.ids y = none ∨ ∃ r ps v, σ.ids y = some (.fn y r ps v) := by
      intro x d τ he hd h2
      by_cases e : y = x
      · subst e; rw [bind_ids_self] at h2
        rcases h2 with h | ⟨r, ps, v, h⟩
        · cases h
        · cases h; exact absurd rfl (hd _ _ _ _)
      · rwa [bind_ids_ne e, he] at h2
    have hobj : ∀ {σ1 σ2 : PEnv} {os1 os2 : List (LObj × Bool)} {x : String} {t : CType}
        {c : Qual} {init : Option Ast.Init} {ext : Bool} {al : Nat},
        lobjDecl dm ptrs σ1 os1 x t c init ext al = some (σ2, os2) →
        (σ2.ids y = none ∨ ∃ r ps v, σ2.ids y = some (.fn y r ps v)) →
        σ1.ids y = none ∨ ∃ r ps v, σ1.ids y = some (.fn y r ps v) := by
      intro σ1 σ2 os1 os2 x t c init ext al hd h2
      rcases lobjDecl_some hd with ⟨-, -, -, -, -, -, rfl, -⟩ | ⟨T0, p0, -, -, -, -, -, -, rfl, -⟩ <;>
      · by_cases e : y = x
        · subst e; rw [bind_ids_self] at h2
          rcases h2 with h | ⟨_, _, _, h⟩ <;> cases h
        · rwa [bind_ids_ne e] at h2
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hn, -, h1, _⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, -, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, -, hd, h1⟩ | ⟨x, t, c, _, _, hx, -, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · have := lunitA_funFresh h1 y hy
      by_cases e : y = x
      · subst e; exact .inl hn
      · rwa [bind_ids_ne e] at this
    · have := lunitA_funFresh h1 y hy
      by_cases e : y = x
      · subst e; exact .inr ⟨_, _, _, hw⟩
      · rwa [bind_ids_ne e] at this
    · rw [← hld.ids.1]
      exact hobj hd (lunitA_funFresh h1 y hy)
    · rw [← (ltagDecl_ids ht).1]
      exact lunitA_funFresh h1 y hy
    · have := lunitA_funFresh h1 y hy
      rcases (lenumDecl_ids he).choose_spec.2 y with e | ⟨v, e⟩ <;> rw [e] at this
      · exact this
      · rcases this with h | ⟨_, _, _, h⟩ <;> cases h
    · exact hbind rfl (fun _ _ _ _ e => by cases e) (lunitA_funFresh h1 y hy)
    · exact hbind (ltagTdef_ids htt).1 (fun _ _ _ _ e => by cases e) (lunitA_funFresh h1 y hy)
    · obtain ⟨o0, it0, c0, d0, -, he, -, -⟩ := lenumObj_some heo
      have := hobj hd (lunitA_funFresh h1 y hy)
      rcases (lenumDecl_ids he).choose_spec.2 y with e | ⟨v, e⟩ <;> rw [e] at this
      · exact this
      · rcases this with h | ⟨_, _, _, h⟩ <;> cases h
    · exact lunitA_funFresh h1 y hy
    · exact lunitA_funFresh h1 y hy
    · exact lunitA_funFresh h1 y hy
    · exact hobj hd (lunitA_funFresh h1 y hy)
  | σ, _, .fn .. :: _, _, _, h, y, hy => by
    obtain ⟨_, x, ret, params, _, fs', v, _, _, hc, _, _, h1, _, rfl, -⟩ := lunitA_fn h
    have hx : σ.ids x = none ∨ ∃ r ps v, σ.ids x = some (.fn x r ps v) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hn | hd
      · exact .inl (by simpa using hn.1)
      · right
        obtain ⟨w, he⟩ := ldeclared_some hd
        exact ⟨_, _, _, he⟩
    by_cases e : y = x
    · subst e; exact hx
    · have hy' : y ∈ fs'.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at hy
        exact hy.resolve_left e
      have := lunitA_funFresh h1 y hy'
      rwa [tagsF_ids, bind_ids_ne e] at this

/-- The objects of a translation unit have distinct identifiers, and no
function has the identifier of an object (§6.9p3, §6.9p5, §6.7p3). -/
theorem lunitA_distinct :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → AccOk dm ptrs σ os →
      (os.map (·.1.name)).Nodup →
      (os'.map (·.name)).Nodup ∧ ∀ y ∈ fs.map (·.1), ∀ o ∈ os', y ≠ o.name
  | _, os, [], fs, os', h, _, hn => by
    obtain ⟨rfl, -, rfl⟩ := lunitA_nil h
    refine ⟨?_, by simp⟩
    rw [List.map_map]
    exact hn.sublist ((List.filter_sublist (p := (·.2)) (l := os)).map _)
  | σ, os, .decl _ _ :: _, _, _, h, ha, hn => by
    have hobj : ∀ {σ1 σ2 : PEnv} {os2 : List (LObj × Bool)} {x : String} {t : CType} {c : Qual}
        {init : Option Ast.Init} {ext : Bool} {al : Nat}, AccOk dm ptrs σ1 os →
        lobjDecl dm ptrs σ1 os x t c init ext al = some (σ2, os2) → (os2.map (·.1.name)).Nodup := by
      intro σ1 σ2 os2 x t c init ext al ha1 hd
      rcases lobjDecl_some hd with ⟨hx, -, -, -, -, hk, -, rfl⟩ |
        ⟨T0, p0, -, -, -, -, -, -, -, rfl⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨hn, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun a ha' b hb => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'
        exact ha1.ne (by simp [hx]) (.inr hk) p hp
      · rw [lupd_names]; exact hn
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, hk, h1, _⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, hfr, hk, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, hk, hd, h1⟩ | ⟨x, t, c, _, _, hx, hk, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · exact lunitA_distinct h1 (ha.bindNe (by simp [hx]) (.inr hk)) hn
    · exact lunitA_distinct h1 (ha.bindNe (by simp [hw]) (.inl (by simp [hw]))) hn
    · have ha1 := ha.ids hld.ids.1
      exact lunitA_distinct h1 (ha1.objDecl hd) (hobj ha1 hd)
    · exact lunitA_distinct h1 (ha.ids (ltagDecl_ids ht).1) hn
    · exact lunitA_distinct h1 (ha.enum he hfr hk) hn
    · exact lunitA_distinct h1 (ha.bindNe (by rcases hx with ⟨hx, -⟩ | hx <;> simp [hx])
        (by rcases hx with ⟨-, hx⟩ | hx <;> simp [hx])) hn
    · exact lunitA_distinct h1 ((ha.ids (ltagTdef_ids htt).1).bindNe (by simp [hx.1]) (.inr hx.2))
        hn
    · obtain ⟨o0, it0, c0, d0, rfl, he, hfr, -⟩ := lenumObj_some heo
      have ha1 := ha.enum he hfr hk
      exact lunitA_distinct h1 (ha1.objDecl hd) (hobj ha1 hd)
    · refine lunitA_distinct h1 (ha.ext hx) ?_
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨hn, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha' b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'
      intro e
      have := lknown_of hp
      rw [e] at this
      simp [hk] at this
    · exact lunitA_distinct h1 ha hn
    · exact lunitA_distinct h1 ha hn
    · exact lunitA_distinct h1 (ha.objDecl hd) (hobj ha hd)
  | σ, os, .fn .. :: _, _, _, h, ha, hn => by
    obtain ⟨_, x, ret, params, _, _, v, _, _, hc, _, _, h1, _, rfl, hB⟩ := lunitA_fn h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at hc
    have hxo : ∀ t c q, σ.ids x ≠ some (.obj t c q) := by
      intro t c q he
      rcases hc with ⟨hn, -⟩ | hd
      · rw [hn] at he; cases he
      · simp only [ldeclared, he] at hd; cases hd
    have hxk : σ.ids x ≠ none ∨ lknown os x = false := by
      rcases hc with ⟨-, hk⟩ | hd
      · exact .inr hk
      · left; intro he; simp only [ldeclared, he] at hd; cases hd
    obtain ⟨hn', hd⟩ := lunitA_distinct h1 ((ha.bindNe hxo hxk).stats hB (tagsF_ids _ _ _ _ _))
      (lstatsOk_nodup hB hn)
    refine ⟨hn', fun y hy o ho => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · intro e
      rcases lunitA_objFresh h1 o ho with h2 | h2
      · rw [List.map_append, List.mem_append, List.map_map] at h2
        rcases h2 with h2 | h2
        · obtain ⟨p, hp, hpn⟩ := List.mem_map.1 h2
          exact ha.ne hxo hxk p hp (by rw [hpn]; exact e.symm)
        · obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h2
          have := ((lstatsOk_some hB).1 b hb).2.2
          simp only [Function.comp_apply] at hbe
          rw [hbe, ← e, bind_ids_self] at this
          cases this
      · rw [tagsF_ids, ← e, bind_ids_self] at h2
        cases h2
    · exact hd y hy o ho

/-! ## Translation units -/

theorem lunit_some {σ : PEnv} {tu : Ast.TransUnit} {r : List (String × LFun) × List LObj}
    (h : lunit dm frame ptrs σ tu = some r) : lunitA dm frame ptrs σ [] (Ast.unitDecls tu) = some r := by
  unfold lunit at h
  obtain ⟨r', h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · cases h2; exact h1
  · cases h2

/-- No object has been declared before the unit (`AccOk`). -/
theorem accOk_nil {σ : PEnv} : AccOk dm ptrs σ [] := fun p hp => by cases hp

theorem lunit_names (tu : Ast.TransUnit) (σ : PEnv) (fs : List (String × LFun)) (os : List LObj)
    (h : lunit dm frame ptrs σ tu = some (fs, os)) : (fs.map (·.1)).Nodup :=
  lunitA_names (Ast.unitDecls tu) _ _ fs os (lunit_some h)

theorem lunit_mem {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ x f, fs.lookup x = some f → f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.quals f.body = true :=
  lunitA_mem (lunit_some h)

theorem lunit_noImpl {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) : ∀ y ∈ fs.map (·.1), implName y = false :=
  lunitA_noImpl (lunit_some h)

/-- The objects `lunit` reads from a translation unit: the declaration of
each is of the fragment, with its type after the unit (§6.9.2p2),
and so is its initializer, if it has one. -/
theorem lunit_objs {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ o ∈ os, ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitSOk dm o.σ o.ty i = true ∧ lstaticOk o.σ.tags o.ty i = true :=
  fun o ho => (lunitA_objs (lunit_some h) accOk_nil o ho).1

/-- No object of a translation unit of the fragment has a name of the
implementation (`implName`), such as `.argv`. -/
theorem lunit_objImpl {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ o ∈ os, implName o.name = false :=
  fun o ho => (lunitA_objs (lunit_some h) accOk_nil o ho).2

/-- The objects of a translation unit have distinct identifiers, and no
function has the identifier of an object (§6.9p3, §6.9p5, §6.7p3). -/
theorem lunit_distinct {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    (os.map (·.name)).Nodup ∧ ∀ y ∈ fs.map (·.1), ∀ o ∈ os, y ≠ o.name :=
  lunitA_distinct (lunit_some h) accOk_nil (by simp)

/-! ## The functions in scope of the initializers -/

/-- The identifiers `σ` that denote functions denote functions of `fns`. -/
def FnsIn (fns : List String) (σ : PEnv) : Prop :=
  ∀ x g r ps v, σ.ids x = some (.fn g r ps v) → g ∈ fns

theorem FnsIn.bind {F : List String} {σ : PEnv} (h : FnsIn F σ) {x : String} {d : PDen}
    (hd : ∀ g r ps v, d = .fn g r ps v → g ∈ F) : FnsIn F (σ.bind x d) := by
  intro y g r ps v hy
  simp only [PEnv.bind] at hy
  split at hy
  · cases hy; exact hd _ _ _ _ rfl
  · exact h y g r ps v hy

theorem FnsIn.enum {F : List String} {σ σ1 : PEnv} {d : Ast.Decl} (h : FnsIn F σ)
    (hd : lenumDecl dm σ d = some σ1) : FnsIn F σ1 := by
  intro y g r ps v hy
  obtain ⟨o, -, h2⟩ := lenumDecl_ids hd
  rcases h2 y with h2 | ⟨v, h2⟩
  · rw [h2] at hy; exact h y g r ps v hy
  · rw [h2] at hy; cases hy

theorem FnsIn.of_ids {F : List String} {σ σ1 : PEnv} (h : FnsIn F σ) (hi : σ1.ids = σ.ids) :
    FnsIn F σ1 := by
  intro y g r ps v hy; rw [hi] at hy; exact h y g r ps v hy

mutual
/-- The objects with static storage duration that a statement declares see
only functions that are in scope at it (§6.2.1p4). -/
theorem statsS_fnsIn {F : List String} : ∀ (σ : PEnv) (nm : String → Option String) (s : Ast.Stmt),
    FnsIn F σ → ∀ o ∈ statsS dm σ nm s, FnsIn F o.σ
  | σ, nm, .compound items, h, o, ho => statsI_fnsIn σ.enter nm items h o (by simpa [statsS] using ho)
  | σ, nm, .ifThen _ t, h, o, ho | σ, nm, .while _ t, h, o, ho | σ, nm, .doWhile t _, h, o, ho
  | σ, nm, .for _ _ _ t, h, o, ho | σ, nm, .labeled _ t, h, o, ho | σ, nm, .case _ t, h, o, ho
  | σ, nm, .default t, h, o, ho | σ, nm, .switch _ t, h, o, ho =>
    statsS_fnsIn σ nm t h o (by simpa [statsS] using ho)
  | σ, nm, .ifElse _ t e, h, o, ho => by
    simp only [statsS, List.mem_append] at ho
    rcases ho with ho | ho
    · exact statsS_fnsIn σ nm t h o ho
    · exact statsS_fnsIn _ nm e (h.of_ids (tagsS_ids _ _ _)) o ho
  | σ, nm, .forDecl d _ _ b, h, o, ho => by
    simp only [statsS] at ho
    split at ho
    · exact statsS_fnsIn _ _ b (FnsIn.bind (σ := σ.enter) h (fun _ _ _ _ e => by cases e)) o ho
    · cases ho
  | _, _, .expr _, _, _, ho | _, _, .goto _, _, _, ho | _, _, .continue, _, _, ho
  | _, _, .break, _, _, ho | _, _, .return _, _, _, ho => by simp [statsS] at ho

theorem statsI_fnsIn {F : List String} : ∀ (σ : PEnv) (nm : String → Option String)
    (items : List Ast.BlockItem), FnsIn F σ → ∀ o ∈ statsI dm σ nm items, FnsIn F o.σ
  | _, _, [], _, _, ho => by simp [statsI] at ho
  | σ, nm, .stmt _ s :: rest, h, o, ho => by
    simp only [statsI, List.mem_append] at ho
    rcases ho with ho | ho
    · exact statsS_fnsIn σ nm s h o ho
    · exact statsI_fnsIn _ nm rest (h.of_ids (tagsS_ids _ _ _)) o ho
  | σ, nm, .decl _ d :: rest, h, o, ho => by
    simp only [statsI] at ho
    split at ho
    · exact statsI_fnsIn _ _ rest (h.bind (fun _ _ _ _ e => by cases e)) o ho
    split at ho
    · rename_i ht
      exact statsI_fnsIn _ _ rest ((h.of_ids (ltagItem_ids ht)).bind (fun _ _ _ _ e => by cases e)) o ho
    · rename_i ht
      exact statsI_fnsIn _ _ rest (h.of_ids (ltagItem_ids ht)) o ho
    split at ho
    · rename_i he
      exact statsI_fnsIn _ _ rest (h.enum he) o ho
    split at ho
    · rename_i he
      obtain ⟨x, t, c, -, rfl⟩ := ltdefDecl_some he
      exact statsI_fnsIn _ _ rest (h.bind (fun _ _ _ _ e => by cases e)) o ho
    split at ho
    · rename_i hs
      have h1 := FnsIn.of_ids h (lstatDecl_ids hs)
      rcases List.mem_cons.1 ho with rfl | ho
      · exact FnsIn.bind (σ := PEnv.nextStat _) h1 (fun _ _ _ _ e => by cases e)
      · exact statsI_fnsIn _ _ rest (FnsIn.bind (σ := PEnv.nextStat _) h1
          (fun _ _ _ _ e => by cases e)) o ho
    split at ho
    · exact statsI_fnsIn _ _ rest (h.bind (fun _ _ _ _ e => by cases e)) o ho
    · split at ho
      · exact statsI_fnsIn σ nm rest h o ho
      · cases ho
end

theorem lfunIn_fnsIn {F : List String} {ret : CType} {cs : List (String × Qual)} :
    ∀ (params : List (String × CType)) {σ : PEnv}, FnsIn F σ →
      FnsIn F (params.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) σ)
  | [], _, h => h
  | _ :: ps, _, h => lfunIn_fnsIn (ret := ret) ps (h.bind (fun _ _ _ _ e => by cases e))

theorem lfunStats_fnsIn {F : List String} {σ : PEnv} {ret : CType} {params : List (String × CType)}
    {cs : List (String × Qual)} {body : List Ast.BlockItem} (h : FnsIn F σ) :
    ∀ o ∈ lfunStats dm ptrs σ ret params cs body, FnsIn F o.σ := by
  intro o ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  exact statsI_fnsIn _ _ body (lfunIn_fnsIn (ret := ret) params (by exact h)) o' ho'

/-- The objects of a translation unit see only functions that it defines
(§6.9p5; `lunitA` takes no other declaration of a function): where those
in scope `σ` and those that the objects so far see are of `F`, which has
the functions the rest of the unit defines. -/
theorem lunitA_fnsIn {F : List String} :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → (∀ g ∈ fs.map (·.1), g ∈ F) → FnsIn F σ →
      (∀ p ∈ os, FnsIn F p.1.σ) → ∀ o ∈ os', FnsIn F o.σ
  | σ, _, [], fs, os', h, _, _, hos, o, ho => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    rw [List.mem_map] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    exact hos p (List.mem_filter.1 hp).1
  | σ, os, .decl _ _ :: _, fs, os', h, hF, hσ, hos, o, ho => by
    have hobj : ∀ {σ1 σ2 : PEnv} {os2 : List (LObj × Bool)} {x : String} {t : CType} {c : Qual}
        {init : Option Ast.Init} {ext : Bool} {al : Nat},
        lobjDecl dm ptrs σ1 os x t c init ext al = some (σ2, os2) → FnsIn F σ1 →
        FnsIn F σ2 ∧ ∀ p ∈ os2, FnsIn F p.1.σ := by
      intro σ1 σ2 os2 x t c init ext al hd hs1
      have hb : ∀ {T : CType} {c : Qual} {p : Pointer}, FnsIn F (σ1.bind x (.obj T c p)) :=
        hs1.bind (fun _ _ _ _ e => by cases e)
      rcases lobjDecl_some hd with ⟨-, -, -, -, -, -, rfl, rfl⟩ |
        ⟨T0, p0, -, -, -, -, -, -, rfl, rfl⟩
      · refine ⟨hb, fun p hp => ?_⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact hos p hp
        · simp only [List.mem_singleton] at hp
          subst hp; exact hb
      · refine ⟨hb, fun p hp => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        unfold lupd
        split
        · dsimp only
          split
          · exact hos q hq
          · exact hb
        · exact hos q hq
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, -, h1, f, hl, -⟩ | ⟨⟨w, hw⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, -, -, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, -, hd, h1⟩ | ⟨x, t, c, _, _, hx, -, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · refine lunitA_fnsIn h1 hF (hσ.bind fun g r ps v e => ?_) hos o ho
      cases e
      obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hl
      exact hF _ (List.mem_map.2 ⟨(x, f), by simp [e], rfl⟩)
    · exact lunitA_fnsIn h1 hF (hσ.bind fun g r ps v e => by cases e; exact hσ _ _ _ _ _ hw) hos o ho
    · obtain ⟨h2, h3⟩ := hobj hd (hσ.of_ids hld.ids.1)
      exact lunitA_fnsIn h1 hF h2 h3 o ho
    · exact lunitA_fnsIn h1 hF (hσ.of_ids (ltagDecl_ids ht).1) hos o ho
    · exact lunitA_fnsIn h1 hF (hσ.enum he) hos o ho
    · exact lunitA_fnsIn h1 hF (hσ.bind (fun _ _ _ _ e => by cases e)) hos o ho
    · exact lunitA_fnsIn h1 hF ((hσ.of_ids (ltagTdef_ids htt).1).bind (fun _ _ _ _ e => by cases e))
        hos o ho
    · obtain ⟨o0, it0, c0, d0, -, he, -, -⟩ := lenumObj_some heo
      obtain ⟨h2, h3⟩ := hobj hd (hσ.enum he)
      exact lunitA_fnsIn h1 hF h2 h3 o ho
    · refine lunitA_fnsIn h1 hF hσ (fun p hp => ?_) o ho
      rcases List.mem_append.1 hp with hp | hp
      · exact hos p hp
      · simp only [List.mem_singleton] at hp
        subst hp; exact hσ
    · exact lunitA_fnsIn h1 hF hσ hos o ho
    · exact lunitA_fnsIn h1 hF hσ hos o ho
    · obtain ⟨h2, h3⟩ := hobj hd hσ
      exact lunitA_fnsIn h1 hF h2 h3 o ho
  | σ, _, .fn .. :: _, _, _, h, hF, hσ, hos, o, ho => by
    obtain ⟨_, x, ret, params, cs, _, v, _, _, _, _, _, h1, _, rfl, -⟩ := lunitA_fn h
    have hb : FnsIn F (σ.bind x (.fn x ret (params.map (·.2)) v)) := hσ.bind fun g r ps v e => by
      cases e
      exact hF _ (List.mem_cons_self ..)
    refine lunitA_fnsIn h1 (fun g hg => hF g (List.mem_cons_of_mem _ hg))
      (hb.of_ids (by rw [tagsF_ids])) (fun p hp => ?_) o ho
    rcases List.mem_append.1 hp with hp | hp
    · exact hos p hp
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hp
      exact lfunStats_fnsIn hb b hb'

/-- The objects of a translation unit see only functions it defines. -/
theorem lunit_fnsIn {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs { ids := fun _ => none } tu = some (fs, os)) :
    ∀ o ∈ os, FnsIn (fs.map (·.1)) o.σ := by
  exact lunitA_fnsIn (lunit_some h) (fun _ h => h) (fun _ _ _ _ _ h => by cases h) fun p hp => by cases hp

end safecc.Front.Sem
