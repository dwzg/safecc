-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LUnit
import safecc.Front.Split

/-!
# The fragment has declarations with one declarator each

The declarations and member declarations the surface semantics reads
(`ldecl`, `lmember`, `lfield`, `lprotoOf`, `ltagDecl`, `ltagItem`) have
at most one declarator each (§6.7p1, §6.7.2.1p1). So a translation unit
of the fragment (`lunit`) is its own `Ast.splitUnit` (`lunit_single`),
and `lunit` takes it as it takes its `Ast.splitUnit` (`lunit_splitUnit`):
the end-to-end theorems, whose hypothesis is on the `Ast.splitUnit` of
the unit, hold of every unit `lunit` takes.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Ast

theorem qualSpecs_single : ∀ (ss : List Ast.Spec) (r : Qual), qualSpecs ss = some r → specsSingle ss = true
  | [], _, _ => rfl
  | .qual q :: ss, r, h => by
    obtain ⟨c, r', -, h', -⟩ := qualSpecs_qual.1 h
    simp [specsSingle, specSingle, qualSpecs_single ss r' h']
  | .storage _ :: _, _, h | .prim _ :: _, _, h | .func _ :: _, _, h | .su .. :: _, _, h | .suRef .. :: _, _, h
  | .enum .. :: _, _, h | .enumRef _ :: _, _, h | .typedefName _ :: _, _, h | .alignasT _ :: _, _, h
  | .alignasE _ :: _, _, h => by simp [qualSpecs] at h

theorem primSpecs_single : ∀ (ss : List Ast.Spec) (r : List String × Qual),
    primSpecs ss = some r → specsSingle ss = true
  | [], _, _ => rfl
  | .prim k :: ss, r, h => by
    simp only [primSpecs, Option.map_eq_some_iff] at h
    obtain ⟨r', h', -⟩ := h
    simp [specsSingle, specSingle, primSpecs_single ss r' h']
  | .qual q :: ss, r, h => by
    obtain ⟨c, r', -, h', -⟩ := primSpecs_qual.1 h
    simp [specsSingle, specSingle, primSpecs_single ss r' h']
  | .storage _ :: _, _, h | .func _ :: _, _, h | .su .. :: _, _, h | .suRef .. :: _, _, h
  | .enum .. :: _, _, h | .enumRef _ :: _, _, h | .typedefName _ :: _, _, h
  | .alignasT _ :: _, _, h | .alignasE _ :: _, _, h => by simp [primSpecs] at h

theorem suSpecs_single : ∀ (ss : List Ast.Spec) (r : Bool × String × Qual),
    suSpecs ss = some r → specsSingle ss = true
  | [], _, h => by simp [suSpecs] at h
  | .suRef u tag :: ss, r, h => by
    obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 h
    simp [specsSingle, specSingle, qualSpecs_single ss c hc]
  | .qual q :: ss, r, h => by
    obtain ⟨c, r', -, h', -⟩ := suSpecs_qual.1 h
    simp [specsSingle, specSingle, suSpecs_single ss r' h']
  | .storage _ :: _, _, h | .prim _ :: _, _, h | .func _ :: _, _, h | .su .. :: _, _, h
  | .enum .. :: _, _, h | .enumRef _ :: _, _, h | .typedefName _ :: _, _, h
  | .alignasT _ :: _, _, h | .alignasE _ :: _, _, h => by simp [suSpecs] at h

theorem tdSpecs_single : ∀ (ss : List Ast.Spec) (r : String × Qual),
    tdSpecs ss = some r → specsSingle ss = true
  | [], _, h => by simp [tdSpecs] at h
  | .typedefName y :: ss, r, h => by
    obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 h
    simp [specsSingle, specSingle, qualSpecs_single ss c hc]
  | .qual q :: ss, r, h => by
    obtain ⟨c, r', -, h', -⟩ := tdSpecs_qual.1 h
    simp [specsSingle, specSingle, tdSpecs_single ss r' h']
  | .storage _ :: _, _, h | .prim _ :: _, _, h | .func _ :: _, _, h | .su .. :: _, _, h
  | .enum .. :: _, _, h | .enumRef _ :: _, _, h | .suRef .. :: _, _, h
  | .alignasT _ :: _, _, h | .alignasE _ :: _, _, h => by simp [tdSpecs] at h

theorem enumSpecs_single : ∀ (ss : List Ast.Spec) (r : String × Qual),
    enumSpecs ss = some r → specsSingle ss = true
  | [], _, h => by simp [enumSpecs] at h
  | .enumRef tag :: ss, r, h => by
    obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 h
    simp [specsSingle, specSingle, qualSpecs_single ss c hc]
  | .qual q :: ss, r, h => by
    obtain ⟨c, r', -, h', -⟩ := enumSpecs_qual.1 h
    simp [specsSingle, specSingle, enumSpecs_single ss r' h']
  | .storage _ :: _, _, h | .prim _ :: _, _, h | .func _ :: _, _, h | .su .. :: _, _, h
  | .enum .. :: _, _, h | .suRef .. :: _, _, h | .typedefName _ :: _, _, h
  | .alignasT _ :: _, _, h | .alignasE _ :: _, _, h => by simp [enumSpecs] at h

theorem lbase_single {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {r : CType × Qual} (h : lbase st td specs = some r) : specsSingle specs = true := by
  unfold lbase at h
  rcases hp : primSpecs specs with _ | r1
  · rcases hs : suSpecs specs with _ | r2
    · rcases ht : tdSpecs specs with _ | r3
      · rcases he : enumSpecs specs with _ | r4
        · simp [hp, hs, ht, he] at h
        · exact enumSpecs_single _ _ he
      · exact tdSpecs_single _ _ ht
    · exact suSpecs_single _ _ hs
  · exact primSpecs_single _ _ hp

theorem lbaseP_single {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {r : CType × Qual} (h : lbaseP st td specs ptrs = some r) :
    specsSingle specs = true := by
  unfold lbaseP at h
  rcases hb : lbase st td specs with _ | r1
  · rcases hp : primSpecs specs with _ | r2
    · simp [hb, hp] at h
    · exact primSpecs_single _ _ hp
  · exact lbase_single hb

theorem voidSpecs_single {specs : List Ast.Spec} (h : voidSpecs specs = true) :
    specsSingle specs = true := by
  unfold voidSpecs at h
  split at h
  · rfl
  · cases h

theorem ldecl_single {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)}
    {d : Ast.Decl} {r : String × CType × Qual × Option Ast.Init} (h : ldecl sz st td d = some r) :
    declSingle d = true := by
  unfold ldecl at h
  split at h
  · obtain ⟨r', h, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨ps, tc, hb⟩ := ldeclr_lbaseP h
    simp [declSingle, lbaseP_single hb]
  · cases h

/-- The declaration of an object has specifiers that define no type. -/
theorem ldecl_specs {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ds : List Ast.InitDeclarator}
    {r : String × CType × Qual × Option Ast.Init} (h : ldecl sz st td (.decl specs ds) = some r) :
    ds.length ≤ 1 ∧ specsSingle specs = true := by
  unfold ldecl at h
  split at h
  · rename_i he
    cases he
    obtain ⟨r', h, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨ps, tc, hb⟩ := ldeclr_lbaseP h
    exact ⟨by simp, lbaseP_single hb⟩
  · cases h

/-- A declaration with at most one declarator (`declSingle`), as `extSingle`
asks. -/
theorem declSingle_ext {d : Ast.Decl} (h : declSingle d = true) :
    (d.enumObj || declSingle d) = true := by simp [h]

theorem ltdef_single {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {r : String × CType × Qual}
    (h : ltdef dm σ d = some r) : declSingle d = true := by
  obtain ⟨x, t, c⟩ := r
  obtain ⟨specs, dr, rfl, hd, -⟩ := ltdef_some h
  obtain ⟨ps, tc, hb⟩ := ltdeclr_lbaseP hd
  simp [declSingle, specsSingle, specSingle, lbaseP_single hb]

theorem ltdefDecl_single {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : ltdefDecl dm σ d = some σ1) : declSingle d = true := by
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 h
  exact ltdef_single hr

theorem lmember_single {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {m : Ast.StructDecl}
    {r : String × CType × Qual} (h : lmember sz st td m = some r) : fieldsSingle [m] = true := by
  unfold lmember at h
  split at h
  · obtain ⟨ps, tc, hb⟩ := ldeclr_lbaseP h
    simp [fieldsSingle, lbaseP_single hb]
  · cases h

theorem lfield_single {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {al : Option Nat} {m : Ast.StructDecl}
    {r : LMem} (h : lfield al sz st td m = some r) : fieldsSingle [m] = true := by
  unfold lfield at h
  split at h
  · obtain ⟨r', h1, -⟩ := Option.map_eq_some_iff.1 h
    unfold lmdeclr at h1
    split at h1
    · rename_i hr
      obtain ⟨ps, tc, hb⟩ := ldeclr_lbaseP hr
      simp [fieldsSingle, lbaseP_single hb]
    · split at h1
      · rename_i hb _
        simp [fieldsSingle, lbase_single hb]
      · cases h1
  · rename_i specs dd we
    split at h
    · rename_i hb _
      simp [fieldsSingle, lbase_single hb]
    · cases h
  · split at h
    · split at h
      · split at h
        · rename_i hb
          simp [fieldsSingle, lbase_single hb]
        · cases h
      · cases h
    · cases h
  · cases h

theorem mapM_fieldsSingle {α : Type} {f : Ast.StructDecl → Option α}
    (hf : ∀ m r, f m = some r → fieldsSingle [m] = true) :
    ∀ (ms : List Ast.StructDecl) (rs : List α), ms.mapM f = some rs → fieldsSingle ms = true
  | [], _, _ => rfl
  | m :: ms, rs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, h1, rs', h2, -⟩ := h
    have h3 := hf m r h1
    have h4 := mapM_fieldsSingle hf ms rs' h2
    cases m with
    | field ss ds =>
      simp only [fieldsSingle, Bool.and_true, Bool.and_eq_true] at h3
      simp [fieldsSingle, h3.1, h3.2, h4]
    | assert => simp [fieldsSingle, h4]

theorem specsSingle_lnoStatic {specs : List Ast.Spec}
    (h : specsSingle (lnoStatic specs) = true) : specsSingle specs = true := by
  unfold lnoStatic at h
  split at h
  · simpa [specsSingle, specSingle] using h
  · exact h

theorem lprotoOf_single {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {d : Ast.Decl}
    {r : String × CType × List CType} (h : lprotoOf st td d = some r) : declSingle d = true := by
  obtain ⟨specs, dr, x, r, tys, rfl, rfl, hp⟩ := lprotoOf_some h
  obtain ⟨ps, tc, hb⟩ := hp.lbaseP
  simp [declSingle, specsSingle_lnoStatic (lbaseP_single hb)]

theorem ldecl_suRef_len {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)}
    {u : Bool} {x : String} {ds : List Ast.InitDeclarator}
    {r : String × CType × Qual × Option Ast.Init}
    {pre : List Ast.Spec} (_ : SuPre pre)
    (h : ldecl sz st td (.decl (pre ++ [.suRef u x]) ds) = some r) : ds.length ≤ 1 := by
  have := ldecl_single h
  simp only [declSingle, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- Alignment specifiers define no type. -/
theorem lalign_single {f : Ast.Spec → Option Nat} : ∀ {ss : List Ast.Spec} {o : Option Nat}
    {ss' : List Ast.Spec}, lalign f ss = some (o, ss') → specsSingle ss' = true → specsSingle ss = true
  | [], _, _, _, _ => rfl
  | s :: ss, o, ss', h, h' => by
    unfold lalign at h
    split at h
    · rename_i hs
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := lalign_single h1 h'
        cases s <;> simp_all [isAl, specsSingle, specSingle]
      · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact h'
      · obtain ⟨⟨o1, ss1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨-, rfl⟩ := h2
        simp only [specsSingle, Bool.and_eq_true] at h' ⊢
        exact ⟨h'.1, lalign_single h1 h'.2⟩

mutual
/-- The member declarations of a definition of the fragment have one
member declarator each, those of the types they define too. -/
theorem ldefine_single {dm : DataModel} : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool}
    {tag : Option String} {members : List Ast.StructDecl},
    ldefine dm blk σ u tag members = some σ1 → fieldsSingle members = true
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, -⟩ := ldefine_some h
    exact lfields_single hf

theorem lfields_single {dm : DataModel} : ∀ {blk : Bool} {σ σ2 : PEnv}
    {members : List Ast.StructDecl} {ms : List LMem},
    lfields dm blk σ members = some (σ2, ms) → fieldsSingle members = true
  | _, σ, σ2, [], ms, h => rfl
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    obtain ⟨d', al, specs, ss, ds, hm, -, -, rfl, hal, hd⟩ := lfstep_some hs
    have h2 := lfields_single hr
    have h1 := lfield_single hm
    rcases hd with ⟨-, rfl⟩ | ⟨u, x, members, pre, hpre, rfl, hx, rfl, hlt⟩
    · simp only [fieldsSingle, Bool.and_true, Bool.and_eq_true] at h1
      simp [fieldsSingle, lalign_single hal h1.2, h1.1, h2]
    rcases hpre with rfl | rfl | rfl | rfl | rfl <;>
    · have h3 := ldefine_single hx
      simp only [fieldsSingle, Bool.and_true, Bool.and_eq_true] at h1
      have h4 : specsSingle specs = true := lalign_single hal (by simp [specsSingle, specSingle, h3])
      simp [fieldsSingle, h4, h1.1, h2]
end

theorem ltagDecl_single {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {o : Option (String × CType × Qual × Option Ast.Init)} (h : ltagDecl dm σ d = some (σ1, o)) :
    declSingle d = true := by
  rcases ltagDecl_some h with ⟨_, _, rfl, -, -⟩ | ⟨u, tag, members, ds, pr, hpr, hd,
    ⟨rfl, hr⟩ | ⟨rfl, -, r', -, hr, -⟩⟩
  · rfl
  · have hf := ldefine_single hd
    have hl : ds.length ≤ 1 := by
      rcases hr with ⟨-, rfl, -, -⟩ | ⟨-, r', -, hr⟩
      · simp
      · exact ldecl_suRef_len hpr hr
    rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [declSingle, specsSingle, specSingle, hf, hl]
  · have hf := ldefine_single hd
    have hl : ds.length ≤ 1 := ldecl_suRef_len hpr hr
    rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp [declSingle, specsSingle, specSingle, hf, hl]

theorem ltagTdef_single {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} {x : String} {t : CType}
    {c : Qual} (h : ltagTdef dm σ d = some (σ1, x, t, c)) : declSingle d = true := by
  unfold ltagTdef at h
  split at h
  · simp [declSingle, specsSingle, specSingle]
  · split at h
    · rename_i hsu
      obtain ⟨rfl, hpr⟩ := lsuDef_some hsu
      split at h
      · rename_i hd
        rcases hpr with rfl | rfl | rfl | rfl | rfl <;>
          simp [declSingle, specsSingle, specSingle, ldefine_single hd]
      · cases h
    · cases h
  · cases h

theorem defBlock_single {dm : DataModel} {σ σ2 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (hd : σ.defBlock dm u x members = some σ2) :
    fieldsSingle members = true := by
  cases x with
  | some x =>
    by_cases hx : x ∈ σ.here
    · simp only [PEnv.defBlock, hx, ↓reduceIte] at hd
      unfold PEnv.defAgain at hd
      split at hd
      · rename_i hm _
        exact mapM_fieldsSingle (fun m r h => lmember_single h) members _ hm
      · cases hd
    · simp only [PEnv.defBlock, hx, ↓reduceIte] at hd
      exact ldefine_single hd
  | none => exact ldefine_single hd

theorem ltagItem_single {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {o : Option (String × CType × Qual × Option Ast.Init)} (h : ltagItem dm σ d = some (σ1, o)) :
    declSingle d = true := by
  unfold ltagItem at h
  split at h
  · rfl
  · rename_i u x members ds
    split at h
    · rename_i hd
      simp [declSingle, specsSingle, specSingle, defBlock_single hd]
    · rename_i hd _
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, -⟩ := h
      simp [declSingle, specsSingle, specSingle, defBlock_single hd, ldecl_suRef_len (pre := []) (.inl rfl) hr]
    · cases h
  · split at h
    · rename_i hd
      obtain ⟨specs, ds, a, ss, x, t, c, i, ty, rfl, -, hal, rfl, h3, -⟩ := lalignD_some hd
      obtain ⟨hl, hs⟩ := ldecl_specs h3
      simp [declSingle, hl, lalign_single hal hs]
    · cases h

/-- A declaration of an object with static storage duration in a block of
the fragment has one declarator. -/
theorem lstatItem_single {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) : declSingle d = true := by
  obtain ⟨σ2, x, t, c, i, p, h1, -⟩ := lstatItem_some h
  obtain ⟨d', h2, h3⟩ := lstatDecl_some h1
  obtain ⟨specs, ds, al, ss, rfl, hal, ⟨-, rfl⟩ | ⟨pre, u, o, members, hpre, rfl, hb, rfl⟩⟩ := lstatTy_some h2
  · obtain ⟨hl, hs⟩ := ldecl_specs h3
    simp [declSingle, specsSingle, specSingle, hl, lalign_single hal hs]
  · have hl := ldecl_suRef_len hpre h3
    have hs : specsSingle specs = true := lalign_single hal (by
      rcases hpre with rfl | rfl | rfl | rfl | rfl <;> simp [specsSingle, specSingle, defBlock_single hb])
    simp [declSingle, specsSingle, specSingle, hs, hl]

/-- A declaration of the fragment in a block with `extern` has one declarator. -/
theorem lextItem_single {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lextItem dm σ d = some σ1) : declSingle d = true := by
  obtain ⟨x, t, c, p, h1, -⟩ := lextItem_some h
  obtain ⟨specs, ds, rfl, h3⟩ := lextDecl_some h1
  obtain ⟨hl, hs⟩ := ldecl_specs h3
  simp_all [declSingle, specsSingle, specSingle]

/-- The block items after a declaration of block items of the fragment
are of the fragment, with some identifiers; and the declaration has at
most one declarator. -/
theorem litemsOk_declSingle {dm : DataModel} {σ : PEnv} {l : Nat} {d : Ast.Decl}
    {rest : List Ast.BlockItem} (h : litemsOk dm σ (.decl l d :: rest) = true) :
    declSingle d = true ∧ ∃ σ', litemsOk dm σ' rest = true := by
  simp only [litemsOk] at h
  split at h
  · rename_i hd
    simp only [Bool.and_eq_true] at h
    exact ⟨ldecl_single hd, _, h.2⟩
  · rename_i hd
    simp only [Bool.and_eq_true] at h
    exact ⟨ldecl_single hd, _, h.2⟩
  · split at h
    · rename_i ht; exact ⟨ltagItem_single ht, _, h⟩
    · rename_i ht
      simp only [Bool.and_eq_true] at h
      exact ⟨ltagItem_single ht, _, h.2⟩
    · rename_i ht
      simp only [Bool.and_eq_true] at h
      exact ⟨ltagItem_single ht, _, h.2⟩
    · split at h
      · rename_i he
        obtain ⟨o, items, c, rfl, -⟩ := lenumDecl_some he
        exact ⟨rfl, _, h⟩
      · split at h
        · rename_i he
          exact ⟨ltdefDecl_single he, _, h⟩
        · split at h
          · rename_i he
            exact ⟨lstatItem_single he, _, h⟩
          · split at h
            · rename_i he
              exact ⟨lextItem_single he, _, h⟩
            · simp only [Bool.and_eq_true] at h
              obtain ⟨e, msg, -, -, rfl, -⟩ := lassertOk_some h.1
              exact ⟨rfl, _, h.2⟩

mutual
/-- A statement of the fragment has declarations with at most one
declarator each. -/
theorem lstmtOk_single {dm : DataModel} : ∀ (σ : PEnv) (s : Ast.Stmt),
    lstmtOk dm σ s = true → stmtSingle s = true
  | σ, .labeled _ b, h | σ, .default b, h => by
    simp only [lstmtOk] at h; simpa [stmtSingle] using lstmtOk_single σ b h
  | σ, .switch _ b, h => by
    simp only [lstmtOk, Bool.and_eq_true] at h
    simpa [stmtSingle] using lstmtOk_single σ b h.1.2
  | σ, .case _ b, h | σ, .ifThen _ b, h | σ, .while _ b, h
  | σ, .doWhile b _, h => by
    simp only [lstmtOk, Bool.and_eq_true] at h
    simpa [stmtSingle] using lstmtOk_single σ b h.2
  | σ, .for _ _ _ b, h => by
    simp only [lstmtOk, Bool.and_eq_true] at h
    simpa [stmtSingle] using lstmtOk_single σ b h.2
  | σ, .ifElse _ t e, h => by
    simp only [lstmtOk, Bool.and_eq_true] at h
    simp [stmtSingle, lstmtOk_single σ t h.1.2, lstmtOk_single _ e h.2]
  | σ, .compound items, h => by
    simp only [lstmtOk] at h
    simpa [stmtSingle] using litemsOk_single σ.enter items h
  | σ, .forDecl d c st b, h => by
    simp only [lstmtOk] at h
    simp only [stmtSingle]
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at h
      simp [lstmtOk_single _ b h.2.2, forSplit_single (ldecl_single hd)]
    · rename_i hd
      simp only [Bool.and_eq_true] at h
      simp [lstmtOk_single _ b h.2.2, forSplit_single (ldecl_single hd)]
    · cases h
  | _, .expr _, _ | _, .goto _, _ | _, .continue, _ | _, .break, _ | _, .return _, _ => rfl

/-- Block items of the fragment have declarations with at most one
declarator each. -/
theorem litemsOk_single {dm : DataModel} : ∀ (σ : PEnv) (items : List Ast.BlockItem),
    litemsOk dm σ items = true → itemsSingle items = true
  | _, [], _ => rfl
  | σ, .stmt _ s :: rest, h => by
    obtain ⟨h1, h2⟩ := litemsOk_stmt.1 h
    simp [itemsSingle, lstmtOk_single σ s h1, litemsOk_single _ rest h2]
  | σ, .decl l d :: rest, h => by
    obtain ⟨h1, σ', h2⟩ := litemsOk_declSingle h
    simp [itemsSingle, h1, litemsOk_single σ' rest h2]
end

theorem lfunDecl_single {dm : DataModel} {ec : String → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)}
    {specs : List Ast.Spec} {d : Ast.Declarator} {r : String × CType × List (String × CType) × List (String × Qual)}
    (h : lfunDecl dm ec st td specs d = some r) : specsSingle specs = true := by
  unfold lfunDecl at h
  split at h
  · split at h
    · rename_i hb; exact lbaseP_single hb
    · split at h
      · rename_i hv
        simp only [Bool.and_eq_true] at hv
        exact voidSpecs_single hv.1
      · cases h
  · split at h
    · rename_i hf
      obtain ⟨r', h2, -⟩ := Option.map_eq_some_iff.1 hf
      obtain ⟨ps, tc, hb⟩ := lprotoDecl_lbaseP h2
      exact lbaseP_single hb
    · cases h
  · cases h

theorem lfileDecl_single {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)}
    {d : Ast.Decl} {r : String × CType × Qual × Option Ast.Init × Bool}
    (h : lfileDecl sz st td d = some r) : declSingle d = true := by
  unfold lfileDecl at h
  split at h
  · rename_i hd; exact ldecl_single hd
  · split at h
    · rename_i d' he
      split at h
      · rename_i hd
        unfold lextern at he
        split at he
        · rename_i specs ds
          simp only [Option.some.injEq] at he
          subst he
          obtain ⟨h1, h2⟩ := ldecl_specs hd
          simp [declSingle, specsSingle, specSingle, h1, h2]
        · cases he
      · cases h
    · split at h
      · rename_i d' he
        split at h
        · rename_i hd
          unfold lstatic at he
          split at he
          · rename_i specs ds
            simp only [Option.some.injEq] at he
            subst he
            obtain ⟨h1, h2⟩ := ldecl_specs hd
            simp [declSingle, specsSingle, specSingle, h1, h2]
          · cases he
        · cases h
      · cases h

/-- A declaration of an object of the fragment, but for its alignment
specifiers, has one declarator. -/
theorem declSingle_oalign {dm : DataModel} {σ : PEnv} {sz : Ast.Expr → Option Int}
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    {specs ss : List Ast.Spec} {ds : List Ast.InitDeclarator} {al : Option Nat}
    {r : String × CType × Qual × Option Ast.Init × Bool} (h1 : σ.oalign dm specs = some (al, ss))
    (h2 : lfileDecl sz st td (.decl ss ds) = some r) : declSingle (.decl specs ds) = true := by
  have key : ds.length ≤ 1 ∧ specsSingle ss = true := by
    unfold lfileDecl at h2
    split at h2
    · rename_i hd
      exact ldecl_specs hd
    · split at h2
      · rename_i d he
        unfold lextern at he
        split at he
        · rename_i specs' ds' heq
          cases heq
          cases he
          split at h2
          · rename_i hd
            obtain ⟨h3, h4⟩ := ldecl_specs hd
            exact ⟨h3, by simp [specsSingle, specSingle, h4]⟩
          · cases h2
        · cases he
      · split at h2
        · rename_i d he
          unfold lstatic at he
          split at he
          · rename_i specs' ds' heq
            cases heq
            cases he
            split at h2
            · rename_i hd
              obtain ⟨h3, h4⟩ := ldecl_specs hd
              exact ⟨h3, by simp [specsSingle, specSingle, h4]⟩
            · cases h2
          · cases he
        · cases h2
  simp [declSingle, key.1, lalign_single h1 key.2]

/-- **A translation unit of the fragment has declarations with at most
one declarator each** (§6.7p1, §6.7.2.1p1). -/
theorem lunitA_single {dm : DataModel} {frame : String → Nat} {ptrs : String → Pointer} :
    ∀ (σ : PEnv) (os : List (LObj × Bool)) (tu : Ast.TransUnit)
      (r : List (String × LFun) × List LObj),
      lunitA dm frame ptrs σ os tu = some r → tu.all extSingle = true
  | _, _, [], _, _ => rfl
  | σ, os, .decl l dcl :: rest, r, h => by
    simp only [lunitA] at h
    simp only [List.all_cons, extSingle, Bool.and_eq_true]
    split at h
    · rename_i x ret tys hp
      refine ⟨declSingle_ext (lprotoOf_single hp), ?_⟩
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨r', h1, -⟩ := h
        exact lunitA_single _ _ rest r' h1
      · split at h
        · exact lunitA_single _ _ rest r h
        · cases h
    · split at h
      · rename_i x t c init ext hd
        refine ⟨declSingle_ext (lfileDecl_single hd), ?_⟩
        split at h
        · exact lunitA_single _ _ rest r h
        · split at h
          · exact lunitA_single _ _ rest r h
          · split at h
            · exact lunitA_single _ _ rest r h
            · cases h
      · split at h
        · rename_i σ1 ht
          exact ⟨declSingle_ext (ltagDecl_single ht), lunitA_single _ _ rest r h⟩
        · rename_i σ1 x t c init ht
          refine ⟨declSingle_ext (ltagDecl_single ht), ?_⟩
          split at h
          · exact lunitA_single _ _ rest r h
          · cases h
        · split at h
          · rename_i he
            obtain ⟨o, items, c, rfl, -⟩ := lenumDecl_some he
            split at h
            · exact ⟨rfl, lunitA_single _ _ rest r h⟩
            · cases h
          · split at h
            · rename_i heo
              obtain ⟨o, items, c, d, rfl, -⟩ := lenumObj_some heo
              split at h
              · split at h
                · exact ⟨rfl, lunitA_single _ _ rest r h⟩
                · cases h
              · cases h
            · split at h
              · rename_i x t c he
                split at h
                · exact ⟨declSingle_ext (ltdef_single he), lunitA_single _ _ rest r h⟩
                · cases h
              · split at h
                · rename_i he
                  split at h
                  · exact ⟨declSingle_ext (ltagTdef_single he), lunitA_single _ _ rest r h⟩
                  · cases h
                · split at h
                  · rename_i hla
                    obtain ⟨e, msg, -, -, rfl, -⟩ := lassertOk_some hla
                    exact ⟨rfl, lunitA_single _ _ rest r h⟩
                  · split at h
                    · rename_i hal
                      obtain ⟨specs, ds, al, ss, x, t, c, init, ext, rfl, h1, h2, -⟩ := lalObj_some hal
                      exact ⟨declSingle_ext (declSingle_oalign h1 h2),
                        lunitA_single _ _ rest r h⟩
                    · cases h
  | σ, os, .fn l specs d kr body :: rest, r, h => by
    cases kr with
    | cons _ _ => simp [lunitA] at h
    | nil =>
    simp only [lunitA] at h
    split at h
    · rename_i x ret params hf
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨r', h1, -⟩ := h
        have hb := hok.1.1.2
        unfold lfunOk at hb
        simp only [Bool.and_eq_true] at hb
        simp [extSingle, specsSingle_lnoStatic (lfunDecl_single hf), litemsOk_single _ body hb.2,
          lunitA_single _ _ rest r' h1]
      · cases h
    · cases h

theorem lunit_single {dm : DataModel} {frame : String → Nat} {ptrs : String → Pointer}
    (σ : PEnv) (tu : Ast.TransUnit) (r : List (String × LFun) × List LObj)
    (h : lunit dm frame ptrs σ tu = some r) : tu.all extSingle = true := by
  have h1 := lunitA_single _ _ _ r (lunit_some h)
  simp only [Ast.unitDecls, List.all_append, Bool.and_eq_true] at h1
  by_cases hs : tu.all extSingle = true
  · exact hs
  · have hs : tu.all extSingle = false := by simpa using hs
    have hx : (Ast.funcUnit (Ast.fwdUnit [] tu)).all extSingle = false := by rw [funcUnit_single, fwdUnit_single, hs]
    rw [parenUnit_multi hs, voidUnit_multi hs, volUnit_multi hs, threadUnit_multi hs, hoistUnit_multi hs, idleUnit_multi hs, laterUnit_multi hs, dimUnit_multi hs, typeUnit_multi hs, oldUnit_multi hs, storeUnit_multi hs, packUnit_multi hx, protoUnit_multi hx, statUnit_multi hx] at h1
    simp only [Ast.nameUnit, keepUnit_single, hx, Bool.false_eq_true, ↓reduceIte] at h1
    exact h1.2.elim

/-- A translation unit of the fragment is its own `Ast.splitUnit`. -/
theorem lunit_splitUnit_eq {dm : DataModel} {frame : String → Nat} {ptrs : String → Pointer}
    {σ : PEnv} {tu : Ast.TransUnit} {r : List (String × LFun) × List LObj}
    (h : lunit dm frame ptrs σ tu = some r) : Ast.splitUnit tu = tu :=
  splitUnit_single tu (lunit_single σ tu r h)

/-- **`lunit` takes the `Ast.splitUnit` of every unit it takes**, as it
takes the unit: the hypothesis of the end-to-end theorems on the
`Ast.splitUnit` of a unit is no stronger than that on the unit. -/
theorem lunit_splitUnit {dm : DataModel} {frame : String → Nat} {ptrs : String → Pointer}
    {σ : PEnv} {tu : Ast.TransUnit} {r : List (String × LFun) × List LObj}
    (h : lunit dm frame ptrs σ tu = some r) : lunit dm frame ptrs σ (Ast.splitUnit tu) = some r := by
  rw [lunit_splitUnit_eq h]; exact h

end safecc.Front.Sem
