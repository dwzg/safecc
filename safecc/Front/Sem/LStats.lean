-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabClaim
import safecc.Front.Sem.LUnit

/-!
# The objects with static storage duration of the blocks of a function

What `statsS` and `statsI` give (§6.2.4p3): which objects a function
declares in its blocks does not depend on where they are
(`statsI_stats`), so `lunitA` may give the function their pointers after
it has read them (`lfunStats_with`); and each is in a scope whose types
are types of the unit after the function (`statsI_facts`).
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel}

section
variable (S : String → Option Pointer)

theorem stats_sim (σ : PEnv) : ({ σ with stats := S } : PEnv).Sim σ := ⟨fun _ => rfl, rfl⟩

theorem tagsS_stats (σ : PEnv) (st : Ast.Stmt) :
    tagsS dm { σ with stats := S } st = { tagsS dm σ st with stats := S } := by
  rw [tagsS_eq dm { σ with stats := S } st, (tagsS_sim (stats_sim S σ) st).withTy_eq,
    tagsS_eq dm σ st]
  rfl

theorem ltagItem_stats (σ : PEnv) (d : Ast.Decl) : ltagItem dm { σ with stats := S } d =
    (ltagItem dm σ d).map fun r => ({ r.1 with stats := S }, r.2) := by
  rw [show ({ σ with stats := S } : PEnv) = ({ σ with stats := S } : PEnv).withTy σ from rfl,
    ltagItem_withTy dm { σ with stats := S } σ d (stats_sim S σ).ids]
  rcases h : ltagItem dm σ d with _ | ⟨σ1, o⟩
  · rfl
  · simp only [Option.map_some]
    rw [ltagItem_eq h]
    rfl

theorem lenumerators_stats : ∀ (σ : PEnv) (items : List Ast.Enumerator) (n : Int),
    lenumerators dm { σ with stats := S } items n =
      (lenumerators dm σ items n).map fun r => { r with stats := S }
  | σ, [], n => rfl
  | σ, .mk x v :: rest, n => by
    simp only [lenumerators, iceT_sim (stats_sim S σ)]
    split
    · split
      · exact lenumerators_stats (σ.bind x (.enumC _)) rest _
      · rfl
    · rfl

theorem lenumDecl_stats (σ : PEnv) (d : Ast.Decl) : lenumDecl dm { σ with stats := S } d =
    (lenumDecl dm σ d).map fun r => { r with stats := S } := by
  unfold lenumDecl
  split
  · rename_i o _ _
    rw [show ({ σ with stats := S } : PEnv).enumTag o = { σ.enumTag o with stats := S } by
      cases o <;> rfl]
    exact lenumerators_stats S _ _ 0
  · rfl

theorem ltdefDecl_stats (σ : PEnv) (d : Ast.Decl) : ltdefDecl dm { σ with stats := S } d =
    (ltdefDecl dm σ d).map fun r => { r with stats := S } := by
  unfold ltdefDecl
  rw [show ltdef dm { σ with stats := S } d = ltdef dm σ d from ltdef_sim (stats_sim S σ) d]
  rcases ltdef dm σ d with _ | ⟨x, t, c⟩ <;> rfl

theorem lstatDecl_stats (σ : PEnv) (d : Ast.Decl) : lstatDecl dm { σ with stats := S } d =
    (lstatDecl dm σ d).map fun r => ({ r.1 with stats := S }, r.2) := by
  rw [show ({ σ with stats := S } : PEnv) = ({ σ with stats := S } : PEnv).withTy σ from rfl,
    lstatDecl_withTy dm { σ with stats := S } σ d (stats_sim S σ).ids]
  rcases h : lstatDecl dm σ d with _ | ⟨σ1, r⟩
  · rfl
  · obtain ⟨d', h1, -⟩ := lstatDecl_some h
    simp only [Option.map_some]
    rw [lstatTy_eq h1]
    rfl

theorem lstatDecl_stats_eq {σ σ1 : PEnv} {d : Ast.Decl}
    {r : String × CType × Qual × Option Ast.Init} (h : lstatDecl dm σ d = some (σ1, r)) :
    σ1.stats = σ.stats ∧ (σ1.call, σ1.fst) = (σ.call, σ.fst) := by
  obtain ⟨d', h1, -⟩ := lstatDecl_some h
  rw [lstatTy_eq h1]; exact ⟨rfl, rfl⟩

/-- The object `o` with the pointers `S` in its scope. -/
def LObj.setStats (o : LObj) : LObj := { o with σ := { o.σ with stats := S } }

mutual
/-- The objects that a statement declares with static storage duration do
not depend on where they are, but in the scopes: with pointers that are
the same for them, they are the same. -/
theorem statsS_stats : ∀ (σ : PEnv) (nm : String → Option String) (st : Ast.Stmt),
    (∀ o ∈ statsS dm σ nm st, S o.name = σ.stats o.name) →
      statsS dm { σ with stats := S } nm st = (statsS dm σ nm st).map (·.setStats S)
  | σ, nm, .compound items, h => by
    simp only [statsS] at h ⊢
    exact statsI_stats σ.enter nm items h
  | σ, nm, .ifThen _ t, h | σ, nm, .while _ t, h | σ, nm, .doWhile t _, h
  | σ, nm, .for _ _ _ t, h | σ, nm, .labeled _ t, h | σ, nm, .case _ t, h | σ, nm, .default t, h
  | σ, nm, .switch _ t, h => by
    simp only [statsS] at h ⊢
    exact statsS_stats σ nm t h
  | σ, nm, .ifElse _ t e, h => by
    simp only [statsS, List.mem_append] at h ⊢
    rw [statsS_stats σ nm t fun o ho => h o (.inl ho), tagsS_stats,
      statsS_stats (tagsS dm σ t) nm e fun o ho => by rw [h o (.inr ho), tagsS_eq]; rfl, List.map_append]
  | σ, nm, .forDecl d _ _ b, h => by
    simp only [statsS] at h ⊢
    rw [show lsizeT dm ({ σ with stats := S } : PEnv) = lsizeT dm σ from lsizeT_sim (stats_sim S σ),
      show ({ σ with stats := S } : PEnv).tds = σ.tds from rfl]
    split
    · rename_i x t c i hd
      rw [hd] at h
      exact statsS_stats (σ.enter.bind x _) _ b h
    · rfl
  | _, _, .expr _, _ | _, _, .goto _, _ | _, _, .continue, _ | _, _, .break, _
  | _, _, .return _, _ => by simp [statsS]

theorem statsI_stats : ∀ (σ : PEnv) (nm : String → Option String) (items : List Ast.BlockItem),
    (∀ o ∈ statsI dm σ nm items, S o.name = σ.stats o.name) →
      statsI dm { σ with stats := S } nm items = (statsI dm σ nm items).map (·.setStats S)
  | _, _, [], _ => by simp [statsI]
  | σ, nm, .stmt _ s :: rest, h => by
    simp only [statsI, List.mem_append] at h ⊢
    rw [statsS_stats σ nm s fun o ho => h o (.inl ho), tagsS_stats,
      statsI_stats (tagsS dm σ s) nm rest fun o ho => by rw [h o (.inr ho), tagsS_eq]; rfl, List.map_append]
  | σ, nm, .decl _ d :: rest, h => by
    simp only [statsI] at h ⊢
    rw [show lsizeT dm ({ σ with stats := S } : PEnv) = lsizeT dm σ from lsizeT_sim (stats_sim S σ),
      show ({ σ with stats := S } : PEnv).tds = σ.tds from rfl]
    split
    · rename_i x t c i hd
      rw [hd] at h
      exact statsI_stats (σ.bind x _) _ rest h
    · rename_i hd
      rw [hd] at h
      rw [ltagItem_stats]
      rcases ht : ltagItem dm σ d with _ | ⟨σ1, _ | ⟨x, t, c, i⟩⟩ <;> rw [ht] at h
      · simp only [Option.map_none]
        rw [lenumDecl_stats]
        rcases he : lenumDecl dm σ d with _ | σ1 <;> rw [he] at h
        · simp only [Option.map_none]
          rw [ltdefDecl_stats]
          rcases htd : ltdefDecl dm σ d with _ | σ1 <;> rw [htd] at h
          · simp only [Option.map_none]
            rw [lstatDecl_stats]
            rcases hs : lstatDecl dm σ d with _ | ⟨σ1, x, t, c, i⟩ <;> rw [hs] at h
            · simp only [Option.map_none, lextDecl_sim (stats_sim S σ)]
              rcases hx : lextDecl dm σ d with _ | ⟨x, t, c⟩ <;> rw [hx] at h
              · cases d with
                | assert => exact statsI_stats σ nm rest h
                | decl => rfl
              · exact statsI_stats (σ.bind x _) _ rest h
            · simp only [Option.map_some]
              have e1 := (lstatDecl_stats_eq hs).1
              have h0 : S (Elab.statName x σ1.ntag) = σ1.stats (Elab.statName x σ1.ntag) := by
                rw [e1]; exact h _ (List.mem_cons_self ..)
              have e0 : lstatAl dm { σ with stats := S } d = lstatAl dm σ d :=
                lstatAl_sim (stats_sim S σ) d
              simp only [List.map_cons, e0]
              congr 1
              · simp only [lstatObj, LObj.setStats, h0]; rfl
              · rw [h0]
                exact statsI_stats (σ1.nextStat.bind x _) _ rest fun o ho => by
                  rw [h o (List.mem_cons_of_mem _ ho), ← e1]; rfl
          · obtain ⟨x, t, c, -, rfl⟩ := ltdefDecl_some htd
            exact statsI_stats (σ.bind x _) nm rest h
        · obtain ⟨o', items, c, rfl, he'⟩ := lenumDecl_some he
          obtain ⟨f, rfl, -⟩ := lenumerators_some he'
          exact statsI_stats _ nm rest fun o ho => by rw [h o ho]; cases o' <;> rfl
      · exact statsI_stats σ1 nm rest fun o ho => by rw [h o ho, ltagItem_eq ht]; rfl
      · exact statsI_stats (σ1.bind x _) _ rest fun o ho => by rw [h o ho, ltagItem_eq ht]; rfl
end
end

/-- A statement changes neither what calls mean nor the storage of the
operations on floating types. -/
theorem tagsS_run (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) :
    ((tagsS dm σ s).call, (tagsS dm σ s).fst) = (σ.call, σ.fst) := by
  rw [tagsS_eq]; rfl

mutual
/-- Each object that a statement declares with static storage duration is
in a scope of the types of the unit after the statement (§6.2.1p4), where
calls mean what they mean at the statement. -/
theorem statsS_facts : ∀ (σ : PEnv) (nm : String → Option String) (st : Ast.Stmt),
    ∀ o ∈ statsS dm σ nm st, (o.σ.call, o.σ.fst) = (σ.call, σ.fst) ∧ TExt o.σ.tags (tagsS dm σ st).tags
  | σ, nm, .compound items, o, h => by
    simp only [statsS] at h
    simp only [tagsS]
    exact statsI_facts σ.enter nm items o h
  | σ, nm, .ifThen _ t, o, h | σ, nm, .while _ t, o, h | σ, nm, .doWhile t _, o, h
  | σ, nm, .for _ _ _ t, o, h | σ, nm, .labeled _ t, o, h | σ, nm, .case _ t, o, h
  | σ, nm, .default t, o, h | σ, nm, .switch _ t, o, h => by
    simp only [statsS] at h
    simp only [tagsS]
    exact statsS_facts σ nm t o h
  | σ, nm, .ifElse _ t e, o, h => by
    simp only [statsS, List.mem_append] at h
    simp only [tagsS]
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := statsS_facts σ nm t o h
      exact ⟨h1, h2.trans (tagsS_ext _ e)⟩
    · obtain ⟨h1, h2⟩ := statsS_facts (tagsS dm σ t) nm e o h
      exact ⟨h1.trans (tagsS_run dm σ t), h2⟩
  | σ, nm, .forDecl d _ _ b, o, h => by
    simp only [statsS] at h
    split at h
    · rename_i x t c i hd
      obtain ⟨h1, h2⟩ := statsS_facts _ _ b o h
      have hd' : ldecl (lsizeT dm σ.enter) σ.enter.stags σ.enter.tds d = some (x, t, c, i) := by
        rw [lsizeT_enter]; exact hd
      simp only [tagsS, scopeD_ldecl dm hd']
      exact ⟨h1, h2⟩
    · cases h
  | _, _, .expr _, _, h | _, _, .goto _, _, h | _, _, .continue, _, h | _, _, .break, _, h
  | _, _, .return _, _, h => by simp [statsS] at h

theorem statsI_facts : ∀ (σ : PEnv) (nm : String → Option String) (items : List Ast.BlockItem),
    ∀ o ∈ statsI dm σ nm items, (o.σ.call, o.σ.fst) = (σ.call, σ.fst) ∧ TExt o.σ.tags (tagsI dm σ items).tags
  | _, _, [], _, h => by simp [statsI] at h
  | σ, nm, .stmt _ s :: rest, o, h => by
    simp only [statsI, List.mem_append] at h
    simp only [tagsI]
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := statsS_facts σ nm s o h
      exact ⟨h1, h2.trans (tagsI_ext _ rest)⟩
    · obtain ⟨h1, h2⟩ := statsI_facts (tagsS dm σ s) nm rest o h
      exact ⟨h1.trans (tagsS_run dm σ s), h2⟩
  | σ, nm, .decl _ d :: rest, o, h => by
    simp only [statsI] at h
    simp only [tagsI]
    split at h
    · rename_i x t c i hd
      obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
      rw [scopeD_ldecl dm hd]
      exact ⟨h1, h2⟩
    split at h
    · rename_i σ1 x t c i ht
      obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
      rw [scopeD_itemO ht]
      exact ⟨h1.trans (by rw [ltagItem_eq ht]; rfl), h2⟩
    · rename_i σ1 ht
      obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
      rw [scopeD_item ht]
      exact ⟨h1.trans (by rw [ltagItem_eq ht]; rfl), h2⟩
    split at h
    · rename_i σ1 he
      obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
      obtain ⟨o', items, c, rfl, he'⟩ := lenumDecl_some he
      rw [scopeD_enum dm he']
      refine ⟨h1.trans ?_, h2⟩
      obtain ⟨f, rfl, -⟩ := lenumerators_some he'
      cases o' <;> rfl
    split at h
    · rename_i σ1 htd
      obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
      obtain ⟨x, t, c, htd', rfl⟩ := ltdefDecl_some htd
      rw [scopeD_tdef dm htd']
      exact ⟨h1, h2⟩
    split at h
    · rename_i σ1 x t c i hs
      rw [scopeD_stat hs]
      have ec := (lstatDecl_stats_eq hs).2
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨ec, (tagsI_ext (σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default)) rest :)⟩
      · obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
        refine ⟨h1.trans ec, ?_⟩
        rw [← (tagsI_sim (σ1.nextStat.bind_sim x _ c _ default) rest).tags]
        exact h2
    split at h
    · rename_i x t c hx
      obtain ⟨h1, h2⟩ := statsI_facts _ _ rest o h
      rw [scopeD_extern hx]
      refine ⟨h1, ?_⟩
      rw [← (tagsI_sim (σ.bind_sim x _ c _ default) rest).tags]
      exact h2
    · split at h
      · rw [scopeD_assert]; exact statsI_facts σ _ rest o h
      · cases h
end

theorem lfunIn_stats (S : String → Option Pointer) (σ : PEnv) (ret : CType)
    (params : List (String × CType)) (cs : List String) :
    lfunIn { σ with stats := S } ret params cs = { lfunIn σ ret params cs with stats := S } := by
  unfold lfunIn
  suffices h : ∀ (l : List (String × CType)) (τ : PEnv),
      l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 { const := cs.contains xt.1 } default)) { τ with stats := S } =
        { l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 { const := cs.contains xt.1 } default)) τ with stats := S } from
    h params { σ with ret := ret, here := [], file := σ.fileObjs }
  intro l
  induction l with
  | nil => intro τ; rfl
  | cons a l ih => intro τ; exact ih (τ.bind a.1 _)

/-- The objects of the blocks of a function that `lunitA` reads are, but
for the pointers in their scopes, those it declares with the pointers
that `lunitA` then gives it (`PEnv.withStats`). -/
theorem lfunStats_with {ptrs : String → Pointer} {σ : PEnv} {ret : CType}
    {params : List (String × CType)} {cs : List String} {body : List Ast.BlockItem} :
    lfunStats dm ptrs σ ret params cs body =
      (statsI dm (lfunIn (σ.withStats ptrs (lfunStats dm ptrs σ ret params cs body)) ret params cs)
        (fun y => if y ∈ params.map (·.1) then none else some y) body).map
          (·.setStats fun _ => none) := by
  generalize hB : lfunStats dm ptrs σ ret params cs body = B
  unfold lfunStats at hB
  have h0 := lfunIn_stats (fun y => some (ptrs y)) σ ret params cs
  have h1 : lfunIn (σ.withStats ptrs B) ret params cs = { lfunIn { σ with stats := fun y => some (ptrs y) }
      ret params cs with stats := (σ.withStats ptrs B).stats } := by
    rw [h0]
    exact lfunIn_stats _ σ ret params cs
  rw [h1, statsI_stats _ _ _ _ fun o ho => ?_, List.map_map, ← hB]
  · rfl
  · have hm : o.name ∈ B.map (·.name) := by
      rw [← hB, List.map_map]; exact List.mem_map_of_mem (f := fun o => o.name) ho
    rw [h0]
    simp only [PEnv.withStats, hm, ↓reduceIte]

/-- Each object of the blocks of a function is in a scope of the types of
the unit after the function, where calls mean what they mean at it. -/
theorem lfunStats_facts {ptrs : String → Pointer} {σ : PEnv} {ret : CType}
    {params : List (String × CType)} {cs : List String} {body : List Ast.BlockItem} :
    ∀ o ∈ lfunStats dm ptrs σ ret params cs body, (o.σ.call, o.σ.fst) = (σ.call, σ.fst) ∧
      TExt o.σ.tags (tagsF dm σ params cs body).tags := by
  intro o ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  obtain ⟨h1, h2⟩ := statsI_facts _ _ body o' ho'
  have key : ∀ (l : List (String × CType)) (τ : PEnv),
      (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 { const := cs.contains xt.1 } default)) τ).call = τ.call ∧
        (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 { const := cs.contains xt.1 } default)) τ).fst = τ.fst := by
    intro l
    induction l with
    | nil => intro τ; exact ⟨rfl, rfl⟩
    | cons a l ih => intro τ; exact ih (τ.bind a.1 (.obj a.2 { const := cs.contains a.1 } default))
  refine ⟨h1.trans (Prod.ext (key params _).1 (key params _).2), ?_⟩
  rw [(tagsI_sim (lfunIn_sim (stats_sim _ σ) ret .void params cs) body).tags] at h2
  exact h2

end safecc.Front.Sem
