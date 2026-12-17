-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabStart
import safecc.Front.Sem.ElabUnit

/-!
# The elaborator proved on programs

What a program of the fragment returns from `main`, the core program the
elaborator gives returns.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable {dm : DataModel}

/-- The facts of a definition of the fragment that `lcall_core` takes:
the return type and the parameters are scalar, of object types of the
fragment whose sizes fit in `ptrdiff_t`, and there are at most eight
parameters. -/
theorem lfunOk_facts {σ : PEnv} {ret : CType} {params : List (String × CType)}
    {body : List Ast.BlockItem} (h : lfunOk dm σ ret params body = true) :
    scalarTy ret = true ∧ params.length ≤ 8 ∧
      ∀ t ∈ params.map (·.2), scalarTy t = true ∧ objTy σ.tags t = true ∧
        (szOf dm σ.tags t : Int) ≤ dm.maxValue (pdKind dm) := by
  simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hr, h8⟩, -⟩, hp⟩, -⟩ := h
  refine ⟨hr, h8, fun t ht => ?_⟩
  obtain ⟨⟨x, t'⟩, hm, rfl⟩ := List.mem_map.1 ht
  have h1 := hp _ hm
  simp only [Bool.and_eq_true, ldeclOk, Bool.not_eq_true'] at h1
  obtain ⟨hs, ⟨-, ho⟩, hz⟩ := h1
  refine ⟨hs, ho, ?_⟩
  simp only [Option.any_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨sz, a⟩, he, hz⟩ := hz
  simp only [szOf, he, Option.map_some, Option.getD_some]
  exact hz

/-- The functions `lunit` reads from a translation unit whose identifiers
at file scope declare no structure or union type: each is in a scope
without such types, takes the frame `frame` gives for its identifier,
and is of the fragment. -/
theorem lunit_mem {frame : String → Nat} :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)},
    lunit dm frame σ tu = some fs → σ.tags = [] →
    ∀ x f, fs.lookup x = some f →
      f.σ.tags = [] ∧ f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.body = true
  | _, [], fs, h, _, x, f, hx => by
    simp only [lunit, Option.some.injEq] at h
    subst h; simp at hx
  | σ, .fn _ specs d [] body :: rest, fs, h, ht, x, f, hx => by
    simp only [lunit] at h
    split at h
    · rename_i y ret params _
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨fs', h', rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [List.lookup_cons] at hx
        split at hx
        · rename_i hb
          cases hx
          simp only [beq_iff_eq] at hb
          subst hb
          exact ⟨ht, rfl, hc.2⟩
        · exact lunit_mem h' ht x f hx
      · cases h
    · cases h
  | _, .fn _ _ _ (_ :: _) _ :: _, _, h, _, _, _, _ | _, .decl .. :: _, _, h, _, _, _, _ => by
    simp [lunit] at h

variable {ctx : Ctx Stmt}

/-- What the core program has of each function of the program `fs`: a
pointer to a core function of the same identifier, return type and
parameter types, with distinct parameters, whose body agrees with the
body of the function when the core calls compute the calls (`CallOk`).
-/
def CoreFuns (dm : DataModel) (ctx : Ctx Stmt) (fs : List (String × LFun)) : Prop :=
  ∀ x f, fs.lookup x = some f → ∃ p id fd, ctx.funPtrs.lookup x = some p ∧
    p.prov = .alloc id ∧ ctx.funcs.lookup id = some fd ∧ fd.name = x ∧ fd.ret = f.ret ∧
    fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
    ∀ call' : String → List SV → Mem → Except Err (SV × Mem),
      (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
        CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
      ∀ qs : List Pointer, qs.length = f.params.length →
        AgreeL dm (f.env call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body)

/-- The core pointer to the function `g`. -/
def corePtr (ctx : Ctx Stmt) (g : String) : Pointer := (ctx.funPtrs.lookup g).getD default

/-- A key that a list of pairs looks up is one of its keys. -/
theorem lookup_mem_keys {α β : Type} [BEq α] [LawfulBEq α] {x : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup x = some b → x ∈ l.map (·.1)
  | [], h => by simp at h
  | (k, v) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hb; simp only [beq_iff_eq] at hb; simp [hb]
    · simp [lookup_mem_keys h]

/-- The core program has each function of `fs` (`CoreFuns`) when its
functions are those of `fs`, each at its pointer, and the body of each
agrees with the body of its function. -/
theorem coreFuns_of {fs : List (String × LFun)} {funs : List (Fun Stmt)}
    (hnames : funs.map (·.name) = fs.map (·.1))
    (hptr : ∀ fd ∈ funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd)
    (hel : ∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (SV × Mem)),
        ctx.dm = dm → ctx.tenv = [] →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body))
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = []) : CoreFuns dm ctx fs := by
  intro x f hx
  have hm : x ∈ funs.map (·.name) := by
    rw [hnames]
    exact lookup_mem_keys hx
  obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hm
  obtain ⟨p, id, hp, hpid, hf⟩ := hptr fd hfd
  obtain ⟨f', hf', hret, hpt, hnd, hbody⟩ := hel fd hfd
  rw [hx] at hf'
  cases hf'
  exact ⟨p, id, fd, hp, hpid, hf, rfl, hret, hpt, hnd, fun call' hok qs hq =>
    hbody ctx call' hdm htenv hok qs hq⟩

/-- The core function of each function of a program of the fragment
computes each call of it that returns, when the core calls compute the
calls in its body (§6.5.2.2p5, §6.9.1p10). -/
theorem prog_bodiesOk (hs : PSane dm) (hc : ctx.dm = dm) {frame : String → Nat} {σ : PEnv}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {room : Nat}
    (hu : lunit dm frame σ tu = some fs) (hσt : σ.tags = []) (hcf : CoreFuns dm ctx fs)
    (hfr : ctx.platform.frame = frame) (hroom : ctx.platform.frameRoom = room)
    (htenv : ctx.tenv = []) (call' : String → List SV → Mem → Except Err (SV × Mem))
    (hok : CallsOk dm ctx (LProg.ofList fs room) (corePtr ctx) call') :
    BodiesOk dm ctx (LProg.ofList fs room) (corePtr ctx) call' := by
  intro g f hf
  obtain ⟨ht, hfm, hlok⟩ := lunit_mem hu hσt g f hf
  obtain ⟨hrt, h8, hty⟩ := lfunOk_facts hlok
  obtain ⟨p, id, fd, hp, hpid, hfd, hname, hret, hpt, hnd, hbody⟩ := hcf g f hf
  have hptr : corePtr ctx g = p := by simp [corePtr, hp]
  rw [hptr]
  refine lcall_core hs hc (htenv.trans ht.symm) (by simp [ht]) hp hpid hfd
    (by rw [hfr, hname, hfm]) hroom hret hrt hpt hnd (fun t h => ⟨(hty t h).1, (hty t h).2.1⟩)
    (fun t h => (hty t h).2.2) h8 (hbody call' fun g' f' hf' => ?_)
  obtain ⟨p', -, -, hp', -⟩ := hcf g' f' hf'
  refine ⟨p', hp', ?_⟩
  have := hok g' f' hf'
  rwa [show corePtr ctx g' = p' by simp [corePtr, hp']] at this

/-- What a program of the fragment returns from `main` (`LProg.Returns`),
the core call of `main` returns, with enough fuel (§5.1.2.2.3,
§6.5.2.2p5): by induction on the depth of calls, the core calls compute
the meaning of the calls at that depth (`justified_callOk`). -/
theorem prog_main (hs : PSane dm) (hc : ctx.dm = dm) {frame : String → Nat} {σ : PEnv}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {room : Nat}
    (hu : lunit dm frame σ tu = some fs) (hσt : σ.tags = []) (hcf : CoreFuns dm ctx fs)
    (hfr : ctx.platform.frame = frame) (hroom : ctx.platform.frameRoom = room)
    (htenv : ctx.tenv = [])
    (hmain : ∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧ f.params = [])
    {m m' : Mem} {v : SV} (hm : Small dm ctx m)
    (hr : (LProg.ofList fs room).Returns dm m v m') :
    Fits dm (.int .int) v ∧ ∃ N, ∀ n, N ≤ n →
      callFun ctx n mainType (.ptr (corePtr ctx "main")) [] m = .ok (toVal (.int .int) v, m') := by
  obtain ⟨d, call, f, hJ, hf, hl⟩ := hr
  obtain ⟨f', hf', hret, hps⟩ := hmain
  have hf2 : fs.lookup "main" = some f := hf
  rw [hf2] at hf'
  cases hf'
  have hB := prog_bodiesOk hs hc hu hσt hcf hfr hroom htenv call
    (justified_callOk (prog_bodiesOk hs hc hu hσt hcf hfr hroom htenv) d call hJ)
  have htys : f.tys = [] := by simp [LFun.tys, hps]
  obtain ⟨hv, -, N, hN⟩ := hB "main" f hf m hm [] (by rw [htys]; trivial) v m' hl
  rw [hret] at hv
  refine ⟨hv, N, fun n hn => ?_⟩
  have := hN n hn
  rwa [htys, hret] at this

/-- A core program of the functions of a translation unit of the
fragment returns from `main` what the translation unit returns, and
exits with it (§5.1.2.2.3), with enough fuel: the start-up gives each
function its allocation (`startProgram_funs`), and the core call of
`main` computes what `main` returns (`prog_main`). The facts of the core
program are those the elaborator gives (`hnames`, `hel`). -/
theorem prog_run {t : Target} {pf : Platform} {frame : String → Nat} {σ : PEnv}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {prog : Program}
    {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer}
    (hs : PSane t.dataModel) (hu : lunit t.dataModel frame σ tu = some fs) (hσt : σ.tags = [])
    (hg : prog.globals = []) (hco : prog.composites = []) (hmn : prog.main = "main")
    (hnames : prog.funs.map (·.name) = fs.map (·.1))
    (hel : ∀ fd ∈ prog.funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (SV × Mem)),
        ctx.dm = t.dataModel → ctx.tenv = [] →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk t.dataModel ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys
            (call' g)) →
        ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL t.dataModel (f.env call' qs) .int ctx (benv fd.params qs []) fd.body
            (.compound f.body))
    (hmain : ∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧ f.params = [])
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {v : SV} {m' : Mem} (hr : (LProg.ofList fs pf.frameRoom).Returns t.dataModel m v m') :
    t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n pf = .ok v.toInt := by
  have hn : (prog.funs.map (·.name)).Nodup := by
    rw [hnames]; exact (lunit_names _ _ _ hu).1
  obtain ⟨hdm, htenv, -, hpf, -, hmp, hsm, hptr⟩ := startProgram_funs hs hg hco hn hst
  rw [hmn] at hmp
  have hcf := coreFuns_of hnames hptr hel hdm htenv
  obtain ⟨hv, N, hN⟩ := prog_main hs hdm hu hσt hcf (by rw [hpf, hfr]) (by rw [hpf]) htenv
    hmain hsm hr
  have hptr' : corePtr ctx "main" = mainPtr := by simp [corePtr, hmp]
  rw [hptr'] at hN
  refine ⟨?_, N, fun n hn => ?_⟩
  · cases v <;> first | exact hv | exact hv.elim
  have e : runMain t prog pf n = .ok (.int .int v.toInt, m') := by
    simp only [runMain, hst, bind, Except.bind]
    exact hN n hn
  refine ⟨e, ?_⟩
  simp only [runProgram, e, bind, Except.bind, exitStatus]

/-- **The elaborator proved on programs of functions.** A translation
unit of function definitions of the fragment (`lunit`), with `int
main(void)`, means what the core program the elaborator gives for it
computes (§5.1.1.2, §5.1.2.2): when the core program starts (the
start-up may fail on a lack of memory, §5.2.4.1) and `main` returns `v`
in the surface semantics (`LProg.Returns`, at some depth of calls), the
core program returns `v` from `main`, a value of `int`, and exits with
it (§5.1.2.2.3), with enough fuel. -/
theorem elabUnit_run {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {prog : Program} {used : List String}
    {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hu : lunit t.dataModel frame { ids := fun _ => none } tu = some fs)
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {v : SV} {m' : Mem} (hr : (LProg.ofList fs pf.frameRoom).Returns t.dataModel m v m') :
    t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n pf = .ok v.toInt := by
  obtain ⟨hg, hco, hmn, hnames, hm, hel⟩ := elabUnit_funs hs frame hu hmain he
  exact prog_run hs hu rfl hg hco hmn hnames hel hm hst hfr hr

end safecc.Front.Sem
