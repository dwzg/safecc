-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabBExt

/-!
# The elaborator on statements

The induction on the fuel of the elaborator, for statements and block
items, with the cases of `safecc.Front.Sem.ElabLStmt` and
`safecc.Front.Sem.ElabBStat`; and the theorem, `elab_lstmt`.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ps : List Pointer} {ctx : Ctx Stmt} {env : C.Env}

/-- Where a call that is an expression statement comes to a loop (`StmtTurns.call`), the core call that the elaborator gives for it does. -/
theorem elabEffect_loop (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {s s' : Elab.St} {ce : Expr}
    (ha : PAgrees dm σ s ctx env) (hok : peffOk dm σ e = true) (he : elabEffect e s = .ok (ce, s')) {K : CallLoops} (hK : KOk dm ctx K)
    (m : Mem) (n : Nat) (m' : Mem) (hm : Small dm ctx m) (h : StmtTurns dm K σ m (.expr (some e)) n m') :
    Machine.LoopAt ctx env (.expr ce) m n m' := by
  cases h with
  | @call _ _ f args g r ps vs m1 fp _ _ hf hq hk =>
    unfold elabEffect at he
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
    obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
    rcases h2 : rval v0 s1 with _ | ⟨v, s2⟩ <;> rw [h2] at he <;> cases he
    obtain ⟨N, hN⟩ : ∃ N, fuel = N + 2 := ⟨fuel - 2, by decide⟩
    rw [hN] at h1
    have hok : discOk dm σ (.call f args) = true := by simpa only [peffOk] using hok
    rcases discOk_call hok with ⟨g', r', ps', hf', hpt, hqa⟩ | ⟨hf', -⟩
    rotate_left
    · rw [hf] at hf'; cases hf'
    rw [hf] at hf'
    cases hf'
    obtain ⟨x, _, hfx, hr, hσ⟩ := fnId_some hf
    obtain ⟨p, hx, ⟨h8, hw⟩, hp, -⟩ := ha.fn x g r ps _ hσ
    obtain ⟨named, hargs, rfl⟩ :=
      elabExpr_call hx hw hr ha.guard (qtyArgs_length args ps hqa) h8 (qtyArgs_callForm hqa h8) hfx h1
    rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have k0 : PKeeps s { s with refs := g :: s.refs } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩
    obtain ⟨-, hes, hQ⟩ := argsOf_qargsB hs hc (elabBelow hs hc _) args ps 1 _ _ named (ha.keep k0) hqa hpt hargs
    rw [hes, ite_self]
    obtain ⟨fvs, hm1, N1, hN1⟩ := hQ m hm vs m1 fp hq
    obtain ⟨fd, env1, ids, m2, h3, h4⟩ := hK g r ps vs m1 n m' hm1 fvs hk p hp
    refine .call (f := 1) (g := N1) (fv := .ptr p) ?_ (hN1 N1 (Nat.le_refl _)) h3 h4
    rw [evalRv]
    simp only [funcVal, hp, act, pure, StateT.pure, Except.pure]

/-- The claim for statements and block items at one fuel of the
elaborator. -/
def LStmtClaim (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (n : Nat) : Prop :=
  (∀ st s cs s', lstmtOk dm σ st = true → PAgrees dm σ s ctx env →
    TExt (tagsS dm σ st).tags ctx.tenv → elabStmt n st s = .ok (cs, s') →
      SKeeps σ (tagsS dm σ st) s s' ∧ AgreeL dm σ (topK s) ctx env cs st ∧
        NewsN dm ctx (fun nm => statsS dm σ nm st) s s') ∧
  (∀ items s css s' B bs, litemsOk dm σ items = true → PAgrees dm σ s ctx env → HereAg σ s →
    TExt (tagsI dm σ items).tags ctx.tenv → s.blocks = B :: bs → 2 ≤ s.ids.length →
      elabItems n items s = .ok (css, s') → ItemsC dm ctx σ items s css s' B bs)

theorem lstmtClaim_zero : LStmtClaim dm σ ctx env 0 := by
  refine ⟨fun st s cs s' _ _ _ he => ?_, fun items s css s' _ _ _ _ _ _ _ _ he => ?_⟩
  · rw [elabStmt.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  · rw [elabItems.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he

theorem lstmtClaim_succ (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat}
    (ihA : ∀ σ env, LStmtClaim dm σ ctx env n) : LStmtClaim dm σ ctx env (n + 1) := by
  have ih := ihA σ env
  refine ⟨fun st s cs s' hok ha htx he => ?_,
    fun items s css s' B bs hok ha hh htx hB hl2 he => ?_⟩
  · have hσ : ∀ st' : Ast.Stmt, tagsS dm σ st' = σ → SKeeps σ σ s s' → SKeeps σ (tagsS dm σ st') s s' :=
      fun st' e k => by rw [e]; exact k
    rw [elabStmt.eq_def] at he
    cases st with
    | compound items =>
      simp only [lstmtOk] at hok
      rw [tagsS_compound] at htx ⊢
      dsimp only at he
      obtain ⟨k, hw, D, css, hcs, hD, hn, hf, hag⟩ := inBlockD_ok (σ' := tagsI dm σ.enter items)
        (os := fun nm => statsI dm σ.enter nm items)
        (Q := fun D css =>
          D.map (·.2) = blockTys dm σ.enter items ∧ (D.map (·.1)).Nodup ∧
          (∀ c ∈ D.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false) ∧
          ∀ env' ps, PAgrees dm σ s ctx env' → Pend env' D ps →
            AgreeLI dm σ.enter ps (topK s) ctx env' (seqs css) items) ha
        (fun s1 css s2 hA hH ht hb hl hu hg hp => by
          obtain ⟨k, hw, D, hb2, hD, hn, hf, -, hag⟩ :=
            (ihA σ.enter env).2 items s1 css s2 [] s.blocks hok (hA env ha) hH htx hb hl hp
          exact ⟨k, hw, D, by simpa using hb2, hD, hn, fun c hc => by
              rw [← hu, ← hg c]; exact hf c hc,
            fun env' ps ha' hpe => (hag env' ps (hA env' ha') hpe).retop ht⟩) he
      refine ⟨k, ?_, hw.congr fun nm => by simp [statsS]⟩
      rcases hcs with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact agreeL_block hD.symm (hag env [] ha trivial)
      · exact agreeL_blockD hc htx hD (litemsOk_sizes hs (TExt.refl _) k.ty.pos hok)
          (fun ps hl => hag _ ps (ha.fresh hf ps) (benv_new D ps env hn hl))
    | expr e =>
      dsimp only at he
      cases e with
      | none =>
        simp only [pure, StateT.pure, Except.pure] at he
        cases he; exact ⟨hσ _ rfl ((PKeeps.refl _).skeeps ha.tyAg), agreeL_null, (PKeeps.refl _).news.congr fun nm => by simp [statsS]⟩
      | some e =>
        simp only [lstmtOk] at hok
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨ce, s1⟩ := v
        cases he
        obtain ⟨k, hd⟩ := elabEffectP_ok hs hc ha hok heq
        exact ⟨hσ _ rfl (k.skeeps ha.tyAg), agreeL_expr hd (elabEffect_loop hs hc ha hok heq), k.news.congr fun nm => by simp [statsS]⟩
    | ifThen c t =>
      simp only [lstmtOk] at hok
      dsimp only at he
      refine oneBlockL_ok ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCondP_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ct, s2⟩ := v
      cases he
      obtain ⟨k2, ht, hw⟩ := bodyL_ok (ha.keep k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hok ha1 htx hp) heq2
      exact ⟨k1.sthen ha.tyAg k2, agreeL_ifThen hc1 (ht.retop k1.topK),
        (hw.after k1.objs k1.unit).congr fun nm => by simp [statsS]⟩
    | ifElse c t e =>
      simp only [lstmtOk] at hok
      dsimp only at he
      refine oneBlockL_ok ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hkc, hokt⟩, hoke⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCondP_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ct, s2⟩ := v
      have htt : TExt (tagsS dm σ t).tags ctx.tenv := (tagsS_ext _ e).trans htx
      obtain ⟨k2, ht, hw⟩ := bodyL_ok (ha.keep k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hokt ha1 htt hp) heq2
      split at he
      · cases he
      rename_i v heq3
      obtain ⟨cf, s3⟩ := v
      cases he
      have k12 := k1.sthen ha.tyAg k2
      obtain ⟨k3, hf, hw'⟩ := bodyL_ok (ha.adopt k12 htt)
        (fun s1 cs s2 ha1 hp => (ihA (tagsS dm σ t) env).1 e s1 cs s2 hoke ha1 htx hp) heq3
      exact ⟨k12.trans k3, agreeL_ifElse hc1 (ht.retop k1.topK)
        (hf.retop k12.ikeeps.topK),
        ((hw.after k1.objs k1.unit).append hw' k12.unit).congr fun nm => by simp [statsS]⟩
    | «while» c b =>
      simp only [lstmtOk] at hok
      dsimp only at he
      refine oneBlockL_ok ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCondP_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨cb, s2⟩ := v
      cases he
      obtain ⟨k2, hb, hw⟩ := inLoopL_ok (Q := fun cb => AgreeL dm σ (topK s1) ctx env cb b)
        (ha.keep k1) (fun s1' x s2 ha1 ht hp =>
          let ⟨kk, hh, hw⟩ := bodyL_ok ha1 (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 htx hp) hp
          ⟨kk, hh.retop ht, hw⟩) heq2
      exact ⟨k1.sthen ha.tyAg k2, agreeL_while hc1 (hb.retop k1.topK),
        (hw.after k1.objs k1.unit).congr fun nm => by simp [statsS]⟩
    | doWhile b c =>
      simp only [lstmtOk] at hok
      dsimp only at he
      refine oneBlockL_ok ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨cb, s1⟩ := v
      obtain ⟨k1, hb, hw⟩ := inLoopL_ok (Q := fun cb => AgreeL dm σ (topK s) ctx env cb b) ha
        (fun s1' x s2 ha1 ht hp =>
          let ⟨kk, hh, hw⟩ := bodyL_ok ha1 (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 htx hp) hp
          ⟨kk, hh.retop ht, hw⟩) heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ce, s2⟩ := v
      cases he
      obtain ⟨k2, hc1⟩ := elabCondP_ok hs hc (ha.adopt k1 htx) hkc heq2
      exact ⟨k1.pkeeps k2, agreeL_do hc1 hb, (hw.before k2.objs).congr fun nm => by simp [statsS]⟩
    | forDecl d c st b =>
      obtain ⟨hd0, hok⟩ := lstmtOk_forDecl hok
      have hts : tagsS dm σ (.forDecl d c st b) =
          σ.adopt (tagsI dm σ.enter (forBlock d c st b)) := by simp [tagsS, tagsI, forBlock]
      rw [hts] at htx ⊢
      dsimp only at he
      obtain ⟨k, hw, D, css, hcs, hD, hn, hf, hag⟩ := inBlockD_ok
        (os := fun nm => statsI dm σ.enter nm (forBlock d c st b))
        (σ' := tagsI dm σ.enter (forBlock d c st b)) (Q := fun D css =>
          D.map (·.2) = blockTys dm σ.enter (forBlock d c st b) ∧ (D.map (·.1)).Nodup ∧
          (∀ c ∈ D.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false) ∧
          ∀ env' ps, PAgrees dm σ s ctx env' → Pend env' D ps →
            AgreeLI dm σ.enter ps (topK s) ctx env' (seqs css) (forBlock d c st b)) ha
        (fun s1 css s2 hA hH ht hb hl hu hg hp => by
          obtain ⟨x, t, q, i, hd, -, hrest⟩ := litemsOk_decl hok (by rw [lsizeT_enter]; exact hd0)
          obtain ⟨specs, dr, i0, rfl, -, hdr⟩ := ldecl_some hd
          obtain ⟨ps0, ⟨t0, c0⟩, hps⟩ := ldeclr_lbaseP hdr
          simp only at hp
          split at hp
          · rename_i hany
            obtain ⟨y, hy, hy'⟩ := List.any_eq_true.1 hany
            rcases lbase_mem hps hy with ⟨k1, rfl⟩ | ⟨q1, rfl⟩ | ⟨u, tag, rfl⟩ | ⟨y, rfl⟩ | ⟨tag, rfl⟩ <;> simp at hy'
          simp only [bind, StateT.bind] at hp
          obtain ⟨⟨out, s3⟩, heq, hp⟩ := bind_ok.1 hp
          obtain ⟨⟨f, s6⟩, hf, hp⟩ := bind_ok.1 hp
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          have heq2 : (do let f ← forStmt none c st (elabStmt n b); pure [f] : E (List Stmt)) s3 =
              .ok ([f], s6) := by
            simp only [bind, StateT.bind, Except.bind, hf]
            rfl
          have H := itemsC_decl hs hc (σ := σ.enter) (l := 0) (rest := [.stmt 0 (.for none c st b)]) (by rw [lsizeT_enter]; exact hd0) hok
            (hA env ha) hH htx hb hl heq (q := (do let f ← forStmt none c st (elabStmt n b); pure [f]))
            (fun σ' env' s1 r s2' B' hr ha' hh' htx' hb' hl' hq => by
              simp only [bind, StateT.bind] at hq
              obtain ⟨⟨f, s7⟩, hf, hq⟩ := bind_ok.1 hq
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hq
              obtain ⟨rfl, rfl⟩ := hq
              simp only [litemsOk, Bool.and_true] at hr
              have htb : TExt (tagsS dm σ' b).tags ctx.tenv := by
                simpa [tagsI, tagsS] using htx'
              exact itemsC_one hb' (forL_ok hs hc hr ha'
                  (fun s1 cs s2 hob ha1 hp => ((ihA σ' env').1 b s1 cs s2 hob ha1 htb hp)) hf).1
                (forL_ok hs hc hr ha'
                  (fun s1 cs s2 hob ha1 hp => ((ihA σ' env').1 b s1 cs s2 hob ha1 htb hp)) hf).2.2
                fun env'' ha'' => (forL_ok hs hc hr ha''
                  (fun s1 cs s2 hob ha1 hp => ((ihA σ' env'').1 b s1 cs s2 hob ha1 htb hp)) hf).2.1)
            heq2
          obtain ⟨k, hw, D, hb2, hD, hn, hf, -, hag⟩ := H
          exact ⟨k, hw, D, by simpa using hb2, hD, hn, fun c hc => by
              rw [← hu, ← hg c]; exact hf c hc,
            fun env' ps ha' hpe => (hag env' ps (hA env' ha') hpe).retop ht⟩) he
      refine ⟨k, agreeL_forDecl ?_, hw.congr fun nm => by
        obtain ⟨⟨x, t, q, i⟩, hd⟩ := Option.isSome_iff_exists.1 hd0
        have hd' : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, q, i) := hd
        simp only [statsS, forBlock, statsI, lsizeT_enter, PEnv.enter_stags, PEnv.enter_tds, hd',
          List.append_nil]
        rfl⟩
      rcases hcs with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact agreeL_block hD.symm (hag env [] ha trivial)
      · exact agreeL_blockD hc htx hD (litemsOk_sizes hs (TExt.refl _) k.ty.pos hok)
          (fun ps hl => hag _ ps (ha.fresh hf ps) (benv_new D ps env hn hl))
    | «for» i c st b =>
      exact oneBlockL_ok ha (fun s cs s' ha he =>
        forL_ok hs hc hok ha (fun s1 cs s2 hob ha1 hp => ih.1 b s1 cs s2 hob ha1 htx hp) he) he
    | «continue» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨hσ _ rfl ((PKeeps.refl _).skeeps ha.tyAg), agreeL_continue,
          (PKeeps.refl _).news.congr fun nm => by simp [statsS]⟩
    | «break» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨hσ _ rfl ((PKeeps.refl _).skeeps ha.tyAg), agreeL_break,
          (PKeeps.refl _).news.congr fun nm => by simp [statsS]⟩
    | labeled l b =>
      simp only [lstmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
        modifyGet, MonadStateOf.modifyGet, pure, Except.pure] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · simp only [StateT.modifyGet, Except.bind, StateT.bind, StateT.pure, pure, Except.pure, bind] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨cb, s2⟩ := v
        cases he
        obtain ⟨k, hb, hw⟩ := ih.1 b _ cb s2 hok (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩) htx heq
        exact ⟨⟨k.ids, k.dm, k.blocks, k.guard, k.swk, k.ret, k.used, k.glob, k.tags, k.prog, k.ty,
          k.ext, k.same, k.stags, k.here, k.undot⟩, agreeL_labeled hb,
          hw.congr fun nm => by simp [statsS]⟩
    | case e b =>
      simp only [lstmtOk, Bool.and_eq_true] at hok
      obtain ⟨hcv, hok⟩ := hok
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hcv
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at he
      rcases hsw : s.switches with _ | ⟨⟨k, cs0, dflt, outer⟩, rest⟩ <;> simp only [hsw] at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · simp only [StateT.bind, bind, Except.bind] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨⟨k0, w'⟩, s1⟩ := v
        obtain ⟨hw', hs1⟩ := elabICE_caseValE hs.sane hw ha.ice.ofEcs heq
        simp only at hw'
        subst hw' s1
        simp only at he
        split at he
        · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
        · simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.bind,
            StateT.pure, bind, Except.bind, pure, Except.pure] at he
          split at he
          · cases he
          rename_i v heq2
          obtain ⟨cb, s2⟩ := v
          cases he
          obtain ⟨k1, hb, hwN⟩ := ih.1 b _ cb s2 hok
            (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hsw], rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩) htx heq2
          have htop : topK s = k := by simp [topK, hsw]
          refine ⟨⟨k1.ids, k1.dm, k1.blocks, k1.guard, by rw [k1.swk]; simp [hsw], k1.ret, k1.used,
            k1.glob, k1.tags, k1.prog, k1.ty, k1.ext, k1.same, k1.stags, k1.here, k1.undot⟩, ?_,
            hwN.congr fun nm => by simp [statsS]⟩
          rw [htop, ha.dm]
          exact agreeL_case hw (dm.convert_inRange k _ (hs.sane.width k)) (hb.retop rfl)
    | «default» b =>
      simp only [lstmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at he
      rcases hsw : s.switches with _ | ⟨⟨k, cs0, dflt, outer⟩, rest⟩ <;> simp only [hsw] at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · split at he
        · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
        · simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.bind,
            StateT.pure, bind, Except.bind, pure, Except.pure] at he
          split at he
          · cases he
          rename_i v heq2
          obtain ⟨cb, s2⟩ := v
          cases he
          obtain ⟨k1, hb, hw⟩ := ih.1 b _ cb s2 hok
            (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hsw], rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩) htx heq2
          refine ⟨⟨k1.ids, k1.dm, k1.blocks, k1.guard, by rw [k1.swk]; simp [hsw], k1.ret, k1.used,
            k1.glob, k1.tags, k1.prog, k1.ty, k1.ext, k1.same, k1.stags, k1.here, k1.undot⟩, ?_,
            hw.congr fun nm => by simp [statsS]⟩
          exact agreeL_default (hb.retop (by simp [topK, hsw]))
    | switch c b =>
      rw [show tagsS dm σ (.switch c b) = tagsS dm σ b by simp [tagsS]] at htx ⊢
      simp only [lstmtOk, Bool.and_eq_true] at hok
      obtain ⟨⟨hks, hok⟩, -⟩ := hok
      obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 hks
      have hk0 := hk
      unfold swKind at hk0
      rcases hq : qty dm σ c with _ | cl <;> simp only [hq] at hk0
      · cases hk0
      rcases hvt : cl.vt with _ | k0 <;> simp only [hvt] at hk0 <;> try cases hk0
      dsimp only at he
      refine oneBlockL_ok ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind] at he
      obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v, s2⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨k1, -, -, tv, hr⟩ := QResB.rval hs hc ha hq (elab_peff hs hc c _ ha hq h1) h2
      rw [hvt] at tv hr
      have ha2 := ha.keep k1
      simp only [get, getThe, MonadStateOf.get, StateT.get, kindOf_int tv, set, MonadStateOf.set,
        StateT.set, pure, Except.pure, StateT.pure] at he
      split at he
      · cases he
      rename_i v4 heq
      obtain ⟨cb, s4⟩ := v4
      simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
        Except.pure] at he
      cases he
      obtain ⟨k2, hb, hw⟩ := bodyL_ok (by exact ha2.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl)
        (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 htx hp) heq
      have hdm : s2.dm = dm := ha2.dm
      refine ⟨k1.sthen ha.tyAg ⟨k2.ids, k2.dm, k2.blocks, k2.guard, ?_, k2.ret, k2.used, k2.glob,
        k2.tags, k2.prog, k2.ty.of rfl rfl rfl rfl rfl rfl rfl, k2.ext, k2.same, k2.stags, k2.here,
        k2.undot⟩, ?_, NewsN.congr (hw.after k1.objs k1.unit) fun nm => by simp [statsS]⟩
      · simp only [List.map_drop, k2.swk, List.map_cons, List.drop_succ_cons, List.drop_zero]
      · rw [hdm]
        have hk' : swKind dm σ c = some (dm.promote k0) := by
          simp only [swKind, hq, hvt]
        exact agreeL_switch hs hc hk' tv hr (hb.retop (by simp [topK, hdm]))
    | goto l =>
      dsimp only at he
      simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
        Except.bind, pure, StateT.pure, Except.pure] at he
      cases he
      refine ⟨hσ _ rfl (PKeeps.skeeps ?_ ha.tyAg), agreeL_goto,
        (NewsN.nil rfl).congr fun nm => by simp [statsS]⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩
    | «return» e =>
      cases e with
      | some e =>
        simp only [lstmtOk] at hok
        unfold retOk at hok
        rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
        · cases hok
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure, Except.pure] at he
        split at he
        · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
        · simp only [StateT.bind] at he
          obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
          obtain ⟨⟨v, s2⟩, h2, he⟩ := bind_ok.1 he
          have hq1 := elab_peff hs hc e _ ha hq h1
          obtain ⟨k1, lv1, fv1, tv, hr⟩ := QResB.rval hs hc ha hq hq1 h2
          have nv := QResB.rval_nv hs hc ha hq hq1 h2
          obtain ⟨⟨ce, s3⟩, h3, he⟩ := bind_ok.1 he
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hw := (qty_wf e hq).vt
          rw [ha.ret] at h3
          by_cases hfl : cnv σ.ret cl.vt = true
          · -- a conversion between arithmetic types, one of them a floating type
            have hot : objTy σ.tags σ.ret = true := fltConv_obj hfl fun k' hk => by
              cases hv : cl.vt <;> rw [hk, hv] at hok hfl <;> first | exact hok | cases hfl
            obtain ⟨k3, q3⟩ := convertTo_cnv hs hc (ha.keep k1) hq hfl hot tv hr h3
            refine ⟨hσ _ rfl ((k1.trans k3).skeeps ha.tyAg), agreeL_retv ?_,
              (k1.trans k3).news.congr fun nm => by simp [statsS]⟩
            intro m hm w m' fp hw'
            obtain ⟨hfit, hsm, N, hN⟩ := q3 m hm w m' fp hw'
            refine ⟨hsm, N, fun f hf => ?_⟩
            have e1 : retConv dm σ.ret w = w := by
              rcases hrt : σ.ret with _ | ik | fk | _ | _ | _ | _ <;> rw [hrt] at hfl hfit <;> try (cases hfl; done)
              · exact retConv_fits hs hfit
              · obtain ⟨b, rfl, hb⟩ := hfit.flt
                simp [retConv, SV.toBits, Nat.mod_eq_of_lt hb]
            rw [e1]
            exact hN f hf
          replace hfl : cnv σ.ret cl.vt = false := by simpa using hfl
          rw [convertTo_src (by rw [tv]; exact cnv_flt hfl)] at h3
          cases hrt : σ.ret <;> cases hvt : cl.vt <;> simp only [hrt, hvt] at hok hfl <;>
            (try cases hok) <;> (try cases hfl) <;> (try exact (cnv_no hok hfl).elim)
          · -- an integer
            rename_i k k0
            rw [hrt] at h3
            simp only [convertTo, tv, hvt, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            rw [hvt] at tv hr
            refine ⟨hσ _ rfl (k1.skeeps ha.tyAg), agreeL_retv ?_,
              k1.news.congr fun nm => by simp [statsS]⟩
            have hq2 := QR.toKindC (k := k) hs.sane hc tv hr
            refine fun m hm w m' fp hw' => ?_
            rw [hrt] at hw'
            rw [ptrConvRun_int _ (by rw [hq, Option.map_some, hvt])] at hw'
            obtain ⟨-, hsm, N, hN⟩ := hq2 m hm _ m' fp (qmap_of hw' rfl)
            exact ⟨hsm, N, fun f hf => by rw [hrt, retConv_numFor hw']; exact hN f hf⟩
          · -- a null pointer constant (§6.3.2.3p3)
            rw [hvt] at tv hr
            rw [hrt] at h3
            obtain ⟨rfl, ev3⟩ := QR.nullConvert hs hc (ha.keep k1) tv lv1 fv1 (NVOk.int nv tv) hr h3
            refine ⟨hσ _ rfl (k1.skeeps ha.tyAg), agreeL_retv ?_,
              k1.news.congr fun nm => by simp [statsS]⟩
            refine fun m hm w m' fp hw' => ?_
            have hmap : (qty dm σ e).map Cl.vt = some cl.vt := by rw [hq]; rfl
            rw [hvt] at hmap
            rw [hrt, ptrConvRun_nullc _ hmap] at hw'
            obtain ⟨-, hsm, N, hN⟩ := ev3 m hm _ m' fp (qmap_of hw' rfl)
            exact ⟨hsm, N, fun f hf => by rw [hrt]; exact hN f hf⟩
          · -- a pointer, converted as if by assignment (§6.8.6.4p3, §6.5.16.1p1)
            rename_i q t q' t'
            rw [hvt] at tv hr
            rw [hrt] at h3
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
            obtain ⟨rfl, ev⟩ := QR.ptrConvert hc hq (ha.keep k1) nv hvt tv hr hok.1
              (fun h => nv_voidNull hs.sane ha.ice h1 h2 nv (by simpa using h)) hok.2 h3
            refine ⟨hσ _ rfl (k1.skeeps ha.tyAg), agreeL_retv ?_,
              k1.news.congr fun nm => by simp [statsS]⟩
            refine fun m hm w m' fp hw' => ?_
            rw [hrt] at hw'
            obtain ⟨-, hsm, N, hN⟩ := ev m hm w m' fp hw'
            refine ⟨hsm, N, fun f hf => ?_⟩
            rw [hrt, show toVal (.pointer q t) (retConv dm (.pointer q t) w) =
              toVal (.pointer q t) w from rfl]
            exact hN f hf
          · -- a structure or union
            rename_i ck tag ck' tag'
            rw [beq_iff_eq] at hok
            rw [← hok] at hvt
            rw [hvt] at tv hr
            rw [hrt] at h3
            simp only [convertTo, tv, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            refine ⟨hσ _ rfl (k1.skeeps ha.tyAg), agreeL_retv ?_,
              k1.news.congr fun nm => by simp [statsS]⟩
            refine fun m hm w m' fp hw' => ?_
            rw [hrt] at hw'
            rw [ptrConvRun_nptr _ (vt := cl.vt) (by rw [hq]; rfl) (by rw [hvt]; rfl) (by simp) (by simp)] at hw'
            obtain ⟨hfw, hsm, N, hN⟩ := hr m hm w m' fp hw'
            refine ⟨hsm, N, fun f hf => ?_⟩
            cases w with
            | agg bs =>
              rw [hrt, show retConv dm (.composite ck tag) (.agg bs) = .agg bs from rfl]
              exact hN f hf
            | _ => cases hfw
      | none =>
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
          MonadStateOf.get, StateT.get] at he
        split at he
        · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
        · cases he; exact ⟨hσ _ rfl ((PKeeps.refl _).skeeps ha.tyAg), agreeL_ret,
          (PKeeps.refl _).news.congr fun nm => by simp [statsS]⟩
  · rw [elabItems.eq_def] at he
    cases items with
    | nil =>
      dsimp only at he
      simp only [pure, StateT.pure, Except.pure] at he
      cases he
      exact ⟨(PKeeps.refl _).ikeeps ha.tyAg, (NewsN.nil rfl).congr fun nm => by simp [statsI], [], by simp [hB], rfl, List.nodup_nil, by simp,
        by simp, fun _ ps _ hpe => by
          cases ps with
          | nil => exact agreeL_items_nil
          | cons _ _ => cases hpe⟩
    | cons it rest =>
      have kl : ∀ l, PKeeps s { s with line := l } := fun _ =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩
      cases it with
      | decl l d =>
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨out, s2⟩ := v
        split at he
        · cases he
        rename_i v heq2
        obtain ⟨cr, s3⟩ := v
        cases he
        have hq : ItemsH dm ctx rest (elabItems n rest) bs :=
          fun σ' env' s1 r s2' B' hr ha' hh' htx' hb' hl' hq =>
            (ihA σ' env').2 rest s1 r s2' B' bs hr ha' hh' htx' hb' hl' hq
        have ha1 := ha.keep (kl l)
        have hh1 : HereAg σ { s with line := l } := hh.congr rfl rfl rfl
        rcases hd : ldecl (lsizeT dm σ) σ.stags σ.tds d with _ | r
        · have hok' := hok
          simp only [litemsOk, hd] at hok'
          rcases ht : ltagItem dm σ d with _ | ⟨σ1, o⟩
          · rw [ht] at hok'
            rcases hen : lenumDecl dm σ d with _ | σ1
            · rw [hen] at hok'
              rcases htd : ltdefDecl dm σ d with _ | σ2
              · rw [htd] at hok'
                rcases hst : lstatItem dm σ d with _ | σ3
                · rw [hst] at hok'
                  rcases hxt : lextItem dm σ d with _ | σ4
                  rotate_left
                  · exact (itemsC_extern hs (s := { s with line := l }) hxt hok ha1 hh1 htx hB hl2 heq hq
                      heq2).unline
                  rw [hxt] at hok'
                  simp only [Bool.and_eq_true] at hok'
                  obtain ⟨e, msg, -, -, rfl, -⟩ := lassertOk_some hok'.1
                  exact (itemsC_assert hs (s := { s with line := l }) hok'.1 hok'.2 ha1 hh1 htx hB hl2 heq hq
                    heq2).unline
                exact (itemsC_stat hs hc (s := { s with line := l }) hst hok ha1 hh1 htx hB hl2 heq hq
                  heq2).unline
              obtain ⟨x, t, c, htd', -⟩ := ltdefDecl_some htd
              exact (itemsC_tdef hs (s := { s with line := l }) htd' hok ha1 hh1 htx hB hl2 heq hq
                heq2).unline
            obtain ⟨o, items, c, rfl, hen'⟩ := lenumDecl_some hen
            exact (itemsC_enum hs (s := { s with line := l }) hen' hok ha1 hh1 htx hB hl2 heq hq
              heq2).unline
          have hshape : (∃ u x, d = .decl [.suRef u x] []) ∨
              (∃ u x members ds, d = .decl [.su u x members] ds) ∨
              ∃ σ2 d', lalignD dm σ d = some (σ2, d') := by
            unfold ltagItem at ht
            split at ht
            · exact .inl ⟨_, _, rfl⟩
            · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
            · split at ht
              · exact .inr (.inr ⟨_, _, ‹_›⟩)
              · cases ht
          rcases hshape with ⟨u, x, rfl⟩ | ⟨u, x, members, ds, rfl⟩ | ⟨σ2, d', hal⟩
          · exact (itemsC_fwd (s := { s with line := l }) hok ha1 hh1 htx hB hl2 heq hq heq2).unline
          · exact (itemsC_tagDef hs hc (s := { s with line := l }) hok ha1 hh1 htx hB hl2 heq hq
              heq2).unline
          · exact (itemsC_align hs hc (s := { s with line := l }) hal hok ha1 hh1 htx hB hl2 heq hq
              heq2).unline
        · exact (itemsC_decl hs hc (s := { s with line := l }) (by simp [hd]) hok ha1 hh1 htx hB hl2
            heq hq heq2).unline
      | stmt l st =>
        obtain ⟨hst, hrest⟩ := litemsOk_stmt.1 hok
        have htI : tagsI dm σ (.stmt l st :: rest) = tagsI dm (tagsS dm σ st) rest := by
          simp [tagsI]
        unfold ItemsC ItemsT
        rw [htI] at htx ⊢
        have htxs : TExt (tagsS dm σ st).tags ctx.tenv := (tagsI_ext _ rest).trans htx
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨c, s2⟩ := v
        obtain ⟨k1, -, hw1⟩ := ih.1 st _ c s2 hst (ha.keep (kl _)) htxs heq
        split at he
        · cases he
        rename_i v heq2
        obtain ⟨cr, s3⟩ := v
        cases he
        have k1' : SKeeps σ (tagsS dm σ st) s s2 := (kl _).sthen ha.tyAg k1
        have hh2 : HereAg (tagsS dm σ st) s2 := hh.congr k1'.tags (tagsS_here _ _ _) (tagsS_stags _ _ _)
        have hb2 : s2.blocks = B :: bs := by rw [k1'.blocks]; exact hB
        have hl2' : 2 ≤ s2.ids.length := by rw [k1'.ids]; exact hl2
        obtain ⟨k2, hw2, D, hb3, hD, hn, hf, hu, -⟩ :=
          (ihA (tagsS dm σ st) env).2 rest s2 cr s3 B bs hrest (ha.adopt k1' htxs) hh2 htx hb2 hl2'
            heq2
        refine ⟨k1'.ikeeps.trans k2, (NewsN.append (s1 := s) hw1 hw2 k1'.unit).congr fun nm => by
          simp [statsI], D, hb3, by simpa [blockTys] using hD, hn,
          fun c' hc' => ?_, hu, ?_⟩
        · obtain ⟨h1, h2⟩ := hf c' hc'
          refine ⟨fun h => h1 (k1'.used _ h), ?_⟩
          cases hg : s.isGlobalName c'
          · rfl
          · rw [k1'.glob _ hg] at h2; cases h2
        · intro env' ps ha' hpe
          obtain ⟨-, h1, -⟩ := (ihA σ env').1 st _ c s2 hst (ha'.keep (kl _)) htxs heq
          obtain ⟨-, -, D', hb3', -, -, -, -, hag⟩ :=
            (ihA (tagsS dm σ st) env').2 rest s2 cr s3 B bs hrest (ha'.adopt k1' htxs) hh2 htx hb2
              hl2' heq2
          rw [hb3] at hb3'
          simp only [List.cons.injEq, List.append_cancel_left_eq, and_true] at hb3'
          subst hb3'
          have h1 := h1.retop (show topK _ = topK s from rfl)
          have h2 := (hag env' ps (ha'.adopt k1' htxs) hpe).retop k1'.ikeeps.topK
          cases cr with
          | nil => exact agreeL_items_one' h1 h2
          | cons c2 cr =>
            show AgreeLI dm σ _ _ ctx env' (.seq c (seqs (c2 :: cr))) _
            exact agreeL_items_cons h1 h2

theorem lstmtClaim (hs : PSane dm) (hc : ctx.dm = dm) :
    ∀ n (σ : PEnv) (env : C.Env), LStmtClaim dm σ ctx env n
  | 0, _, _ => lstmtClaim_zero
  | n + 1, _, _ => lstmtClaim_succ hs hc (lstmtClaim hs hc n)

/-- The elaborator on `switch`, labels, `goto` and `return`, over
expressions with pointers and side effects: where its
scopes agree with the identifiers of the semantics, every execution of a
statement of the fragment from a small memory that ends without a
failure, the core statement it gives ends in the same way with the same
memory, for some fuel: it completes normally, or by `break` or
`continue` (§6.8.6.2p2, §6.8.6.3p2), or it jumps out by `return`
(§6.8.6.4p2), with the same value converted to the return type
(§6.8.6.4p3), or by a `goto` to a label outside it (§6.8.6.1p2). A
`switch` and a `goto` jump to the same label in the core statement as in
the semantics (§6.8.4.2p4, p5). A block allocates the objects it
declares as it is entered and their lifetimes end with it (§6.2.4p6),
in the core statement as in the semantics. The structure and union
types the statement declares in its blocks (§6.7.2.3, `tagsS`) are types
of the core program (`ctx.tenv`). -/
theorem elab_lstmtT (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : lstmtOk dm σ st = true) (ha : PAgrees dm σ s ctx env)
    (htx : TExt (tagsS dm σ st).tags ctx.tenv)
    (he : elabStmt n st s = .ok (cs, s')) {m : Mem} {r : LRes} (hm : Small dm ctx m)
    (hr : LRun dm σ m st none r) (hf : r.bad = false) :
    SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs none m = lcoreOut r :=
  ((lstmtClaim hs hc n σ env).1 st s cs s' hok ha htx he).2.1.fwdN hm hr hf

/-- Whether a declaration specifier defines a structure or union type
(§6.7.2.1p1). -/
def isSu : Ast.Spec → Bool
  | .su .. => true
  | _ => false

/-- Whether a declaration may declare a tag (`ltagItem`):
`struct S;`, one whose specifier defines a structure or union type,
with a tag or without, or an enumeration with a tag (§6.7.2.3p6, p7); or a type for
the storage of an object with alignment specifiers (`lalignD`, §6.7.5p6). -/
def declTag : Ast.Decl → Bool
  | .decl [.suRef ..] [] => true
  | .decl [.su ..] _ => true
  | .decl (.storage "static" :: specs) _ => specs.any isSu
  | .decl [.enum (some _) _ _] [] => true
  | .decl specs _ => specs.any isAl
  | _ => false

theorem ltagItem_none_of {σ : PEnv} {d : Ast.Decl} (h : declTag d = false) :
    ltagItem dm σ d = none := by
  unfold ltagItem
  split
  · simp [declTag] at h
  · simp [declTag] at h
  · rcases h1 : lalignD dm σ d with _ | r
    · rfl
    exfalso
    have hd := h1
    obtain ⟨specs, ds, _, _, _, _, _, _, _, rfl, hal, -⟩ := lalignD_some (σ1 := r.1) (d' := r.2) h1
    unfold declTag at h
    split at h
    · cases h
    · cases h
    · rename_i he; rw [he, lalignD_storage] at hd; cases hd
    · cases h
    · rename_i he; cases he; rw [hal] at h; cases h
    · rename_i hn; exact hn _ _ rfl

theorem scopeD_noTag {σ : PEnv} {d : Ast.Decl} (h : declTag d = false) :
    (scopeD dm σ d).tags = σ.tags := by
  unfold scopeD
  rw [ltagItem_none_of h]
  split
  · rfl
  · dsimp only
    split
    · rename_i h1
      obtain ⟨o, items, c, rfl, h2⟩ := lenumDecl_some h1
      obtain ⟨f, rfl, -⟩ := lenumerators_some h2
      simp
    · split
      · rename_i h1
        obtain ⟨x, t, c, -, rfl⟩ := ltdefDecl_some h1
        rfl
      · split
        · rename_i h1
          obtain ⟨d', h2, -⟩ := lstatDecl_some h1
          obtain ⟨specs, ds, al, ss, rfl, hal, ⟨rfl, -⟩ | ⟨pre, u, o, members, hpre, rfl, -, -⟩⟩ :=
            lstatTy_some h2
          · rfl
          · have h3 : specs.any isSu = true := by
              rw [lalign_any (by intro x hx; cases x <;> first | rfl | cases hx) hal]
              rcases hpre with rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [declTag, h3] at h
            cases h
        · split
          · rfl
          split
          · simp [declTag] at h
          · rfl

mutual
/-- A statement no block of which declares a tag (`declTag`):
the statements of the fragment before structure and union types could
be declared in blocks (§6.7.2.3). -/
def noTagDecl : Ast.Stmt → Bool
  | .compound items => noTagDeclI items
  | .ifThen _ t | .while _ t | .doWhile t _ | .for _ _ _ t | .labeled _ t | .case _ t
  | .default t | .switch _ t => noTagDecl t
  | .ifElse _ t e => noTagDecl t && noTagDecl e
  | .forDecl d _ _ b => !declTag d && noTagDecl b
  | .expr _ | .goto _ | .continue | .break | .return _ => true

/-- `noTagDecl` for block items. -/
def noTagDeclI : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => noTagDecl s && noTagDeclI rest
  | .decl _ d :: rest => !declTag d && noTagDeclI rest
end

mutual
/-- A statement that declares no tag declares no type: the types after
it are those before it. -/
theorem tagsS_noTag : ∀ (σ : PEnv) (st : Ast.Stmt), noTagDecl st = true →
    (tagsS dm σ st).tags = σ.tags
  | σ, .compound items, h => by
    simp only [noTagDecl] at h
    simp only [tagsS, PEnv.adopt]
    exact tagsI_noTag σ.enter items h
  | σ, .ifThen _ t, h | σ, .while _ t, h | σ, .doWhile t _, h | σ, .for _ _ _ t, h
  | σ, .labeled _ t, h | σ, .case _ t, h | σ, .default t, h | σ, .switch _ t, h => by
    simp only [noTagDecl] at h
    simp only [tagsS]; exact tagsS_noTag σ t h
  | σ, .ifElse _ t e, h => by
    simp only [noTagDecl, Bool.and_eq_true] at h
    simp only [tagsS]; rw [tagsS_noTag _ e h.2, tagsS_noTag σ t h.1]
  | σ, .forDecl d _ _ b, h => by
    simp only [noTagDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [tagsS, PEnv.adopt]
    rw [tagsS_noTag _ b h.2, scopeD_noTag h.1]; rfl
  | σ, .expr _, _ | σ, .goto _, _ | σ, .continue, _ | σ, .break, _ | σ, .return _, _ => by
    simp [tagsS]

theorem tagsI_noTag : ∀ (σ : PEnv) (items : List Ast.BlockItem), noTagDeclI items = true →
    (tagsI dm σ items).tags = σ.tags
  | σ, [], _ => rfl
  | σ, .stmt _ s :: rest, h => by
    simp only [noTagDeclI, Bool.and_eq_true] at h
    simp only [tagsI]; rw [tagsI_noTag _ rest h.2, tagsS_noTag σ s h.1]
  | σ, .decl _ d :: rest, h => by
    simp only [noTagDeclI, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [tagsI]; rw [tagsI_noTag _ rest h.2, scopeD_noTag h.1]
end

/-- **`elab_lstmt`**: `elab_lstmtT` for a statement no block of which
declares a structure or union tag (`noTagDecl`), whose types are those
of the identifiers in scope, which the core program has
(`PAgrees.ctenv`). -/
theorem elab_lstmt (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : lstmtOk dm σ st = true) (ha : PAgrees dm σ s ctx env)
    (hnt : noTagDecl st = true)
    (he : elabStmt n st s = .ok (cs, s')) {m : Mem} {r : LRes} (hm : Small dm ctx m)
    (hr : LRun dm σ m st none r) (hf : r.bad = false) :
    SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs none m = lcoreOut r :=
  elab_lstmtT hs hc hok ha (by rw [tagsS_noTag σ st hnt]; exact ha.ctenv) he hm hr hf

end safecc.Front.Sem
