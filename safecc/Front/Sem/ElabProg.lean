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
the return type is scalar, a structure or union, or `void`, the
parameters are of scalar, structure or union types, of object types of the
fragment whose sizes fit in `ptrdiff_t`, and there are at most eight
parameters. -/
theorem lfunOk_facts {σ : PEnv} {ret : CType} {params : List (String × CType)}
    {cs : List (String × Qual)} {body : List Ast.BlockItem} (h : lfunOk dm σ ret params cs body = true) :
    (valTy ret = true ∨ ret = .void) ∧ params.length ≤ 8 ∧
      ∀ t ∈ params.map (·.2), valTy t = true ∧ objTy σ.tags t = true ∧
        (szOf dm σ.tags t : Int) ≤ dm.maxValue (pdKind dm) := by
  simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hr, h8⟩, -⟩, hp⟩, -⟩ := h
  refine ⟨by cases ret <;> simp_all [lretTy, valTy], h8, fun t ht => ?_⟩
  obtain ⟨⟨x, t'⟩, hm, rfl⟩ := List.mem_map.1 ht
  have h1 := hp _ hm
  simp only [Bool.and_eq_true, ldeclOk, Bool.not_eq_true'] at h1
  obtain ⟨hs, ⟨-, ho⟩, hz⟩ := h1
  refine ⟨hs, ho, ?_⟩
  simp only [Option.any_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨sz, a⟩, he, hz⟩ := hz
  simp only [szOf, he, Option.map_some, Option.getD_some]
  exact hz

variable {ctx : Ctx Stmt}

/-- What the core program has of each function of the program `fs`: a
pointer to a core function of the same identifier, return type and
parameter types, with distinct parameters, whose body agrees with the
body of the function on its `return`s and on its completions, for
`main` (§5.1.2.2.3p1) or another function (§6.9.1p12), when the core
calls compute the calls (`CallOk`). -/
def CoreFuns (dm : DataModel) (ctx : Ctx Stmt) (fs : List (String × LFun)) : Prop :=
  ∀ x f, fs.lookup x = some f → ∃ p id fd, ctx.funPtrs.lookup x = some p ∧
    p.prov = .alloc id ∧ ctx.funcs.lookup id = some fd ∧ fd.name = x ∧ fd.ret = f.ret ∧
    fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
    ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
      (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
        CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
      ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
        AgreeRet dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body) ∧
        (x = "main" →
          AgreeEnd dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.name fd.body (.compound f.body)) ∧
        (x ≠ "main" →
          AgreeNorm dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body))

/-- The core pointer to the function `g`. -/
def corePtr (ctx : Ctx Stmt) (g : String) : Pointer := (ctx.funPtrs.lookup g).getD default

/-- The core program has each function of `fs` (`CoreFuns`) when its
functions are those of `fs`, each at its pointer, and the body of each
agrees with the body of its function; the core's `main` is `main`. -/
theorem coreFuns_of {E : TypeEnv} {fs : List (String × LFun)} {funs : List (Fun Stmt)}
    (hnames : funs.map (·.name) = fs.map (·.1))
    (hptr : ∀ fd ∈ funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd)
    (hel : ∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs st pf) .int ctx (benv fd.params qs []) fd.body (.compound f.body))
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = E) (hmn : ctx.mainName = "main") :
    CoreFuns dm ctx fs := by
  intro x f hx
  have hm : x ∈ funs.map (·.name) := by
    rw [hnames]
    exact lookup_mem_keys hx
  obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hm
  obtain ⟨p, id, hp, hpid, hf⟩ := hptr fd hfd
  obtain ⟨f', hf', hret, hpt, hnd, hbody⟩ := hel fd hfd
  rw [hx] at hf'
  cases hf'
  exact ⟨p, id, fd, hp, hpid, hf, rfl, hret, hpt, hnd, fun call' hok st hst pf hpf qs hq =>
    ⟨(hbody ctx call' hdm htenv hok st hst pf hpf qs hq).ret, fun hx =>
      (hbody ctx call' hdm htenv hok st hst pf hpf qs hq).agreeEnd (by rw [hx, hmn]),
      fun _ => (hbody ctx call' hdm htenv hok st hst pf hpf qs hq).agreeNorm⟩⟩

/-- The core function of each function of a program of the fragment
computes each call of it that returns, when the core calls compute the
calls in its body (§6.5.2.2p5, §6.9.1p10). -/
theorem prog_bodiesOk (hs : PSane dm) (hc : ctx.dm = dm) {frame : String → Nat} {σ : PEnv}
    {ptrs : String → Pointer} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    {P : LProg} (hu : lunit dm frame ptrs σ tu = some (fs, os)) {E : TypeEnv}
    (hft : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size)
    (hcf : CoreFuns dm ctx fs) (hP : P.funs = fun g => fs.lookup g)
    (hfr : ctx.platform.frame = frame) (hroom : ctx.platform.frameRoom = P.room)
    (htenv : ctx.tenv = E) (hfst : StoreOk ctx P.fst) (hdev : DevOk P.pf ctx.platform) (call' : String → List SV → Mem → Except Err (Option SV × Mem))
    (hok : CallsOk dm ctx P (corePtr ctx) call') :
    BodiesOk dm ctx P (corePtr ctx) call' := by
  have hsg : P.sigs = sigsOf fs := by
    funext g; simp [LProg.sigs, sigsOf, hP, LFun.tys]
  intro g f hf
  rw [hP] at hf
  obtain ⟨hfm, hlok⟩ := lunit_mem hu g f hf
  have ht := hft g f hf
  obtain ⟨hrt, h8, hty⟩ := lfunOk_facts hlok
  obtain ⟨p, id, fd, hp, hpid, hfd, hname, hret, hpt, hnd, hbody⟩ := hcf g f hf
  have hptr : corePtr ctx g = p := by simp [corePtr, hp]
  rw [hptr]
  have hok' : ∀ g' f', fs.lookup g' = some f' → ∃ p, ctx.funPtrs.lookup g' = some p ∧
      CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g') := by
    intro g' f' hf'
    obtain ⟨p', -, -, hp', -⟩ := hcf g' f' hf'
    refine ⟨p', hp', ?_⟩
    have := hok g' f' (by rw [hP]; exact hf')
    rwa [show corePtr ctx g' = p' by simp [corePtr, hp']] at this
  exact lcall_coreR hs hc (by rw [htenv]; exact ht.1) ht.2 hp hpid hfd
    (by rw [hfr, hname, hfm]) hroom hret hrt hpt hnd (fun t h => ⟨(hty t h).1, (hty t h).2.1⟩)
    (fun t h => (hty t h).2.2) h8 (fun qs hq => by rw [hsg]; exact (hbody call' hok' _ hfst _ hdev qs hq).1)
    (fun hg qs hq => by rw [hsg]; exact (hbody call' hok' _ hfst _ hdev qs hq).2.1 hg)
    fun hg qs hq => by rw [hsg]; exact (hbody call' hok' _ hfst _ hdev qs hq).2.2 hg

/-- What a program of the fragment returns from `main` (`LProg.Returns`),
the core call of `main` returns, with enough fuel (§5.1.2.2.3,
§6.5.2.2p5): by induction on the depth of calls, the core calls compute
the meaning of the calls at that depth (`justified_callOk`). -/
theorem prog_main (hs : PSane dm) (hc : ctx.dm = dm) {frame : String → Nat} {σ : PEnv}
    {ptrs : String → Pointer} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    {P : LProg} (hu : lunit dm frame ptrs σ tu = some (fs, os)) {E : TypeEnv}
    (hft : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size)
    (hcf : CoreFuns dm ctx fs) (hP : P.funs = fun g => fs.lookup g)
    (hfr : ctx.platform.frame = frame) (hroom : ctx.platform.frameRoom = P.room)
    (htenv : ctx.tenv = E) (hfst : StoreOk ctx P.fst) (hdev : DevOk P.pf ctx.platform)
    (hmain : ∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧ f.params = [])
    {argv : Pointer} {m m' : Mem} {v : SV} (hm : Small dm ctx m)
    (hr : P.Returns dm argv m v m') :
    Fits dm (.int .int) v ∧ ∃ N, ∀ n, N ≤ n →
      callFun ctx n mainType (.ptr (corePtr ctx "main")) [] m = .ok (toVal (.int .int) v, m') := by
  obtain ⟨d, call, f, hJ, hf, hl⟩ := hr
  obtain ⟨f', hf', hret, hps⟩ := hmain
  have hf2 : fs.lookup "main" = some f := by rw [hP] at hf; exact hf
  rw [hf2] at hf'
  cases hf'
  rw [hps] at hl
  have hB := prog_bodiesOk hs hc hu hft hcf hP hfr hroom htenv hfst hdev call
    (justified_callOk (prog_bodiesOk hs hc hu hft hcf hP hfr hroom htenv hfst hdev) d call hJ)
  have htys : f.tys = [] := by simp [LFun.tys, hps]
  obtain ⟨-, w, N, hN, hw⟩ := hB "main" f hf m hm [] (by rw [htys]; trivial) _ m' hl
  obtain ⟨hv, rfl⟩ := hw v rfl
  rw [hret] at hv
  refine ⟨hv, N, fun n hn => ?_⟩
  have := hN _ (callable_refl ..) n hn
  rwa [htys, hret] at this

end safecc.Front.Sem
