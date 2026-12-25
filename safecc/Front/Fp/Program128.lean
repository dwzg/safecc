-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Checked128
import safecc.Front.Fp.Program
import safecc.Front.Fp.Front

/-!
# The functions for `long double` in the programs that the elaborator gives

`fp_correct128` for the core program that `elabProgram` gives. A program
that uses one of the functions has the structure that holds a `long
double` (`Elab.Fp.ldDef`, `elabProgram_ld`), as `elabUnits` adds it
(`Elab.elabUnits`, `withLd`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

/-- What a definition adds: a type that was not there, with this
definition. -/
theorem define_cons {dm : DataModel} {env env' : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm env d = some env') :
    env.find? d.kind d.tag = none ∧ ∃ ci, env' = ci :: env ∧ ci.decl = d := by
  unfold TypeEnv.define at h
  split at h
  · cases h
  rename_i h0
  refine ⟨by simpa using h0, ?_⟩
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl, rfl⟩
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl, rfl⟩

/-- A definition leaves the types that were defined before. -/
theorem define_keep {dm : DataModel} {env env' : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm env d = some env') {ci : CompositeInfo} {k : CompositeKind} {tag : String}
    (hf : env.find? k tag = some ci) : env'.find? k tag = some ci := by
  obtain ⟨h0, c, rfl, hc⟩ := define_cons h
  unfold TypeEnv.find? at *
  rw [List.find?_cons]
  split
  · rename_i hk
    rw [hc] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    rw [hk.1, hk.2, hf] at h0
    cases h0
  · exact hf

/-- What the definition of the structure that holds a `long double` gives. -/
def LdInfo (ci : CompositeInfo) : Prop :=
  ci.decl = Elab.Fp.ldDef ∧ ci.offsets = [0, 8] ∧ ci.size = 16 ∧ ci.align = 16

/-- The size and alignment of the structure that holds a `long double`
(RISC-V ELF psABI: 16 bytes). -/
theorem define_ld {dm : DataModel} (hd : DmOk dm) {env env' : TypeEnv}
    (h : TypeEnv.define dm env Elab.Fp.ldDef = some env') :
    ∃ ci, env'.find? .struct ".ld" = some ci ∧ LdInfo ci := by
  unfold TypeEnv.define at h
  split at h
  · cases h
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
  have e : structOffsets dm env Elab.Fp.ldDef.members 0 Elab.Fp.ldDef.align = some ([0, 8], 16, 16) := by
    simp [Elab.Fp.ldDef, structOffsets, sizeAlign, DataModel.sizeOf, hd.llong, alignUp]
  simp only [e, show Elab.Fp.ldDef.kind = .struct from rfl] at h
  cases h
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem fold_ld {dm : DataModel} (hd : DmOk dm) : ∀ (ds : List CompositeDef) (env env' : TypeEnv),
    ds.foldlM (init := env) (fun env d => match TypeEnv.define dm env d with
      | some env' => (.ok env' : Except Stop TypeEnv)
      | none => .error (.stuck s!"invalid composite definition {d.tag}")) = .ok env' →
    (Elab.Fp.ldDef ∈ ds ∨ ∃ ci, env.find? .struct ".ld" = some ci ∧ LdInfo ci) →
    ∃ ci, env'.find? .struct ".ld" = some ci ∧ LdInfo ci
  | [], env, env', h, hl => by
    cases h
    rcases hl with hl | hl
    · cases hl
    · exact hl
  | d :: ds, env, env', h, hl => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i e he
    split at he
    · rename_i e' hdef
      cases he
      refine fold_ld hd ds e env' h ?_
      rcases hl with hl | ⟨ci, h1, h2⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact .inr (define_ld hd hdef)
        · exact .inl hl
      · exact .inr ⟨ci, define_keep hdef h1, h2⟩
    · cases he

/-- After program start-up the structure that holds a `long double` has
its size and alignment, if the program defines it. -/
theorem startProgram_ld {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt} {m : Mem}
    {mainPtr : Pointer} (hd : DmOk t.dataModel) (hc : Elab.Fp.ldDef ∈ prog.composites)
    (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) : LdOk ctx := by
  unfold startProgram initProgram startup at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i v hv
  split at hv
  · cases hv
  rename_i w hw
  split at hw
  · cases hw
  rename_i E hE
  have key : ctx.dm = t.dataModel ∧ ctx.tenv = E := by
    split at hw
    · cases hw
    split at hw
    · cases hw
    split at hw
    · cases hw
    split at hw
    · cases hw
    split at hw
    · cases hw
    cases hw
    cases hv
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  obtain ⟨ci, h1, h2, h3, h4, h5⟩ := fold_ld hd _ _ _ hE (.inl hc)
  unfold LdOk
  rw [key.1, key.2]
  refine ⟨?_, ?_, ?_⟩
  · show (TypeEnv.find? E .struct ".ld").map _ = _
    rw [h1, Option.map_some, h4, h5]
  all_goals
    unfold memberOffset?
    rw [h1]
    show memberOffset?.go _ ci.decl.members ci.offsets = _
    rw [h2, h3]
    rfl

/-- The functions of the signatures are those `ldOk` asks about. -/
theorem sigsQ_ldFuns : ∀ x ∈ sigsQ, x.1 ∈ ldFuns := by decide

/-- A program that `elabProgram` gives, and that uses a function on `long
double`, defines the structure that holds one. -/
theorem elabProgram_ld {t : Target} {tus : List (String × Ast.TransUnit)} {guard : Bool}
    {p p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard = .ok p)
    (h0 : Elab.elabUnits t.dataModel tus guard = .ok (p0, used)) {name : String} (hu : name ∈ used)
    (hn : name ∈ ldFuns) : Elab.Fp.ldDef ∈ p.composites := by
  unfold Elab.elabProgram at h
  simp only [h0, bind, Except.bind] at h
  have hok := elabUnits_ldOk h0
  have hc : Elab.Fp.ldDef ∈ (Elab.Fp.coreProgram p0).composites := by
    simp only [ldOk, Bool.or_eq_true, Bool.and_eq_true,
      List.all_eq_true] at hok
    rcases hok with h1 | ⟨-, h2⟩
    · simp only [hasLd, beq_iff_eq] at h1
      have : Elab.Fp.ldDef ∈ p0.composites := List.mem_of_mem_head? (by rw [h1]; rfl)
      exact List.mem_map.2 ⟨_, this, by decide⟩
    · have := h2 name hu
      simp [hn] at this
  split at h
  · cases h; exact hc
  · split at h
    · cases h
    · cases h; exact hc

/-- **A program that the elaborator gives computes `long double`
arithmetic as the model says.** As `fp_program`, for a function `name` of
`sigsQ` that the program uses: in every memory that the functions can be called in, a
call for arguments for which the model gives the value `r`
(`Elab.Fp.eval`) returns `r` and leaves the memory as it was (`After`),
or finds no room for an object or a frame. -/
theorem fp_program128 {t : Target} (ht : t = .rv64 ∨ t = .rv32) {tus : List (String × Ast.TransUnit)}
    {guard : Bool} {p p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard = .ok p)
    (h0 : Elab.elabUnits t.dataModel tus guard = .ok (p0, used))
    (hn : (p.funs.map (·.name)).Nodup) {pf : Platform} {ctx : Ctx Stmt} {m0 : Mem} {mainPtr : Pointer}
    (hs : startProgram t p pf = .ok (ctx, m0, mainPtr)) :
    Base ctx m0 ∧ ∀ {name : String}, name ∈ used → ∀ {ty : CType} {ts : List CType}, (name, ty, ts) ∈ sigsQ →
      ∀ {args : List Int} {r : Elab.Fp.Val}, args.length = ts.length →
      (∀ x ∈ ts.zip args, argOk ctx.dm x.1 x.2) → Elab.Fp.eval name args = some r →
      ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some q ∧ ∀ m, Base ctx m → ∃ N,
        (∀ f, N ≤ f → callFun ctx f (.function ty ts false) (.ptr q)
          (List.zipWith argVal ts args) m = .error .outOfMemory) ∨
        ∃ m', (∀ f, N ≤ f → callFun ctx f (.function ty ts false) (.ptr q)
          (List.zipWith argVal ts args) m = .ok (resVal r, m')) ∧ After m m' := by
  have hx : t.xlen ≤ 8 * t.dataModel.sizeofPointer := by rcases ht with rfl | rfl <;> decide
  have hd : DmOk t.dataModel := by
    rcases ht with rfl | rfl
    · exact dmOk_lp64
    · exact dmOk_ilp32
  obtain ⟨e, hb, hl⟩ := startProgram_linked hx hn hs
  refine ⟨hb, fun hu ty ts h1 args r h2 hr hv => ?_⟩
  have hld := elabProgram_ld h h0 hu (sigsQ_ldFuns _ h1)
  exact fp_correct128 (e ▸ hd) (startProgram_ld hd hld hs)
    (fun fd hfd => hl fd (elabProgram_needed h h0 fd hfd)) hu h1 h2 hr hv

/-- **A program converts `long double` to integer types as the model says, or
traps**: `fp_checked128` for the core program `p` that the elaborator gives for some
translation units, for either target, in every memory in which its functions can be called
(`Base`, as that of start-up is). -/
theorem fp_program_checked128 {t : Target} (ht : t = .rv64 ∨ t = .rv32) {tus : List (String × Ast.TransUnit)}
    {guard : Bool} {p p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard = .ok p)
    (h0 : Elab.elabUnits t.dataModel tus guard = .ok (p0, used))
    (hn : (p.funs.map (·.name)).Nodup) {pf : Platform} {ctx : Ctx Stmt} {m0 : Mem} {mainPtr : Pointer}
    (hs : startProgram t p pf = .ok (ctx, m0, mainPtr)) {k : IntKind} (hu : ckNameQ ctx.dm k ∈ used)
    {a : Nat} (ha : a < 2 ^ 128) :
    let res := viaKind ctx.dm k
    let ps := Elab.Fp.limPos Ieee.binary128 (ctx.dm.isSigned k) (ctx.dm.width k)
    let ng := Elab.Fp.limNeg Ieee.binary128 (ctx.dm.isSigned k) (ctx.dm.width k)
    let call := fun fuel q => callFun ctx fuel
      (.function (.int res) [ldTy, .int .ullong, .int .ullong, .int .ullong] false) (.ptr q)
      [ldVal a, .int .ullong (ps / 2 ^ 64 : Nat), .int .ullong (ng / 2 ^ 64 : Nat), .int .ullong (ng % 2 ^ 64 : Nat)]
    Base ctx m0 ∧ ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ ckNameQ ctx.dm k) = some q ∧
      ∀ m, Base ctx m → ∃ N,
      (∀ fuel, N ≤ fuel → call fuel q m = .error .outOfMemory) ∨
      (∃ v m', Ieee.toInt Ieee.binary128 a = some v ∧ ctx.dm.inRange k v ∧
        (∀ fuel, N ≤ fuel → call fuel q m = .ok (.int res v, m')) ∧ After m m') ∨
      ((¬ ∃ v, Ieee.toInt Ieee.binary128 a = some v ∧ ctx.dm.inRange k v) ∧
        ∀ fuel, N ≤ fuel → call fuel q m = .error (.ub .divByZero)) := by
  have hx : t.xlen ≤ 8 * t.dataModel.sizeofPointer := by rcases ht with rfl | rfl <;> decide
  have hd : DmOk t.dataModel := by
    rcases ht with rfl | rfl
    · exact dmOk_lp64
    · exact dmOk_ilp32
  obtain ⟨e, hb, hl⟩ := startProgram_linked hx hn hs
  have hk : 1 ≤ ctx.dm.width k ∧ ctx.dm.width k ≤ 64 := by
    rw [e]; rcases ht with rfl | rfl <;> cases k <;> decide
  have hld := elabProgram_ld h h0 hu (by unfold ckNameQ; split <;> decide)
  exact ⟨hb, fp_checked128 (e ▸ hd) (startProgram_ld hd hld hs)
    (fun fd hfd => hl fd (elabProgram_needed h h0 fd hfd)) hk hu ha⟩

/-- Every function of the model has a signature here or in `sigs`. -/
theorem eval_sig {name : String} {args : List Int} {r : Elab.Fp.Val} (h : Elab.Fp.eval name args = some r) :
    (∃ t ts, (name, t, ts) ∈ sigsQ ∧ args.length = ts.length) ∨
    ∃ k v, r = .int k v ∧ Elab.Fp.evalInt name args = some (k, v) := by
  unfold Elab.Fp.eval at h
  simp only at h
  split at h
  case h_24 =>
    right
    obtain ⟨⟨k, v⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨k, v, h2.symm, h1⟩
  all_goals
    left
    first
      | exact ⟨ldTy, [ldTy, ldTy], by decide, rfl⟩ | exact ⟨.int .int, [ldTy, ldTy], by decide, rfl⟩
      | exact ⟨ldTy, [ldTy], by decide, rfl⟩ | exact ⟨.int .int, [ldTy], by decide, rfl⟩
      | exact ⟨.int .ullong, [ldTy], by decide, rfl⟩ | exact ⟨.int .uint, [ldTy], by decide, rfl⟩
      | exact ⟨.int .llong, [ldTy], by decide, rfl⟩
      | exact ⟨ldTy, [.int .ullong, .int .ullong], by decide, rfl⟩ | exact ⟨ldTy, [.int .uint], by decide, rfl⟩
      | exact ⟨ldTy, [.int .ullong], by decide, rfl⟩ | exact ⟨ldTy, [.int .llong], by decide, rfl⟩

end safecc.Front.Fp
