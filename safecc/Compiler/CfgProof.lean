-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.CfgSpec
import safecc.Compiler.Kit

/-!
# Pass 2 is correct: a forward simulation

The flat machine (`Flat.lts`) is simulated by the graph machine
(`Cfg.lts`) running the translated program, in the sense of `FwdSim`.

## The invariant

A flat state is related to a graph state with the same memory, the same
temporaries and the same variables in scope, and

* a statement being executed (or sought into, for a label) corresponds to
  the entry node of its translation (or the seek point of the label), as
  `CfgSpec.TrS` describes it;
* an outcome being passed outwards corresponds to the node the translation
  of the statement that produced it continues at (`OutAt`);
* each flat continuation frame corresponds to the translation context
  `TCtx` and successor node of the point where it waits (`MatchK` for
  statements, `MatchC` for code); block frames correspond to the open
  scopes of the activation; a function's return frame, to its activation;
  and the frames of suspended callers, to the graph machine's stack
  (`MatchStack`).

Most flat steps that only take a statement apart, or pass an outcome
through a frame, have no graph counterpart; a measure on flat states
decreases on them.
-/

namespace safecc.Compiler.CfgProof

open safecc.C
open safecc.C.Interp
open Cfg (Node Instr Activation Stack Scope)
open CfgGen
open CfgSpec
open Kit
open Flat (Temp Temps Code)

/-- The graph of a flat function. -/
abbrev gr (fd : Flat.FunDef) : Nodes := (trBody fd.body).code

/-- The labels a statement catches (`Flat.Stmt.catches`). -/
def catchLabels : Flat.Stmt → List Ident
  | .seq s1 s2 => namedLabels (.seq s1 s2)
  | .ite c t s1 s2 => namedLabels (.ite c t s1 s2)
  | .labeled l _ => labelCatch l
  | _ => []

/-- Every target of a translation context lies outside the scopes opened
since: a jump to it closes scopes, never opens them. -/
structure WF (tc : TCtx) : Prop where
  brk : ∀ t, tc.brk = some t → t.2 ≤ tc.depth
  cont : ∀ t, tc.cont = some t → t.2 ≤ tc.depth
  gotos : ∀ l t, tc.gotos.lookup l = some t → t.2 ≤ tc.depth

/-- Where the graph machine is while the flat machine passes the outcome
`o` outwards from a point with context `tc` and successor `nxt`. -/
def OutAt (g : Nodes) (tc : TCtx) (nxt : Node) (tmp : Temps) : Outcome → Node → Prop
  | .normal, n => n = nxt
  | .brk, n => JumpTo g tc tc.brk n
  | .cont, n => JumpTo g tc tc.cont n
  | .goto l, n => JumpTo g tc (tc.gotos.lookup l) n
  | .ret v, n => ∃ t r, v = t.map tmp ∧ g[r]? = some (.ret t) ∧ Exit g n tc.depth r

mutual

/-- `MatchK fd ids stk tc nxt env scopes k`: the flat frames `k`, up to
and including the return frame of the function `fd` whose parameters are
`ids`, wait for a statement at a point with translation context `tc` and
successor `nxt`; the graph activation there has the variables `env` and
the open scopes `scopes`, and the suspended callers `stk`. -/
inductive MatchK : Flat.FunDef → List AllocId → Stack → TCtx → Node → Env → List Scope →
    Flat.Cont → Prop
  | retF {fd : Flat.FunDef} {ids : List AllocId} {stk : Stack} {u r : Node} {env : Env}
      {k : Flat.Cont} :
      MatchStack k stk → (gr fd)[r]? = some (.ret none) →
      MatchK fd ids stk { stop := u } r env [] (.retF fd ids :: k)
  | blockF {fd ids stk tc nxt out env env' scopes ids' k} :
      MatchK fd ids stk tc nxt env' scopes k → (gr fd)[out]? = some (.jump 1 nxt) →
      MatchK fd ids stk tc.deeper out env ((ids', env') :: scopes) (.blockF ids' :: k)
  | catchF {fd ids stk tc nxt n env scopes s ts ks k} :
      TrS (gr fd) tc s nxt n ks → CatchTs (gr fd) (catchLabels s) ts ks →
      MatchK fd ids stk tc nxt env scopes k →
      MatchK fd ids stk (tc.push ts) nxt env scopes (.catchF env s :: k)
  | seqF {fd ids stk tc nxt n2 env scopes s2 k2 k} :
      TrS (gr fd) tc s2 nxt n2 k2 → MatchK fd ids stk tc nxt env scopes k →
      MatchK fd ids stk tc n2 env scopes (.seqF env s2 :: k)
  | whileF {fd ids stk tc nxt env scopes c t body e kb back k} :
      TrS (gr fd) tc (.while c t body) nxt e kb → (gr fd)[back]? = some (.jump 0 e) →
      MatchK fd ids stk tc nxt env scopes k →
      MatchK fd ids stk (tc.loop nxt back) back env scopes (.whileF env c t body :: k)
  | doWhileF {fd ids stk tc nxt env scopes body c t nb kb test ce k} :
      TrS (gr fd) tc (.doWhile body c t) nxt nb kb → (gr fd)[test]? = some (.cond t nb nxt) →
      TrC (gr fd) c test ce → MatchK fd ids stk tc nxt env scopes k →
      MatchK fd ids stk (tc.loop nxt ce) ce env scopes (.doWhileF env body c t :: k)
  | forF {fd ids stk tc nxt env scopes cond st body e kb back se k} :
      TrS (gr fd) tc (.for cond st body) nxt e kb → (gr fd)[back]? = some (.jump 0 e) →
      TrStep (gr fd) st back se → MatchK fd ids stk tc nxt env scopes k →
      MatchK fd ids stk (tc.loop nxt se) se env scopes (.forF env cond st body :: k)
  | switchBodyF {fd ids stk tc nxt env scopes k} :
      MatchK fd ids stk tc nxt env scopes k →
      MatchK fd ids stk (tc.withBrk nxt) nxt env scopes (.switchBodyF :: k)

/-- `MatchC`: as `MatchK`, for frames waiting for code to complete. -/
inductive MatchC : Flat.FunDef → List AllocId → Stack → TCtx → Node → Env → List Scope →
    Flat.Cont → Prop
  | stmtK {fd ids stk tc nxt env scopes k} :
      MatchK fd ids stk tc nxt env scopes k → MatchC fd ids stk tc nxt env scopes k
  | codeSeqF {fd ids stk tc nxt n env scopes c k} :
      TrC (gr fd) c nxt n → MatchC fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc n env scopes (.codeSeqF env c :: k)
  | iteF {fd ids stk tc nxt env scopes t s1 s2 n1 n2 k1 k2 nc k} :
      (gr fd)[nc]? = some (.cond t n1 n2) → TrS (gr fd) tc s1 nxt n1 k1 →
      TrS (gr fd) tc s2 nxt n2 k2 → MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc nc env scopes (.iteF env t s1 s2 :: k)
  | whileCondF {fd ids stk tc nxt env scopes c t body e kb back nc nb kb' k} :
      TrS (gr fd) tc (.while c t body) nxt e kb → (gr fd)[back]? = some (.jump 0 e) →
      (gr fd)[nc]? = some (.cond t nb nxt) → TrS (gr fd) (tc.loop nxt back) body back nb kb' →
      MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc nc env scopes (.whileCondF env c t body :: k)
  | doWhileCondF {fd ids stk tc nxt env scopes body c t nb kb test k} :
      TrS (gr fd) tc (.doWhile body c t) nxt nb kb → (gr fd)[test]? = some (.cond t nb nxt) →
      MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc test env scopes (.doWhileCondF env body c t :: k)
  | forCondF {fd ids stk tc nxt env scopes c t st body e kb back se nc nb kb' k} :
      TrS (gr fd) tc (.for (some (c, t)) st body) nxt e kb → (gr fd)[back]? = some (.jump 0 e) →
      TrStep (gr fd) st back se → (gr fd)[nc]? = some (.cond t nb nxt) →
      TrS (gr fd) (tc.loop nxt se) body se nb kb' → MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc nc env scopes (.forCondF env c t st body :: k)
  | forStepF {fd ids stk tc nxt env scopes cond st body e kb back k} :
      TrS (gr fd) tc (.for cond st body) nxt e kb → (gr fd)[back]? = some (.jump 0 e) →
      MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc back env scopes (.forStepF env cond st body :: k)
  | switchF {fd ids stk tc nxt env scopes t body nb kb j k} :
      TrS (gr fd) (tc.withBrk nxt) body nxt nb kb →
      (gr fd)[j]? = some (.jumpTable t (caseTable kb) ((kb.lookup .defaultCase).getD nxt)) →
      MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc j env scopes (.switchF env t body :: k)
  | returnF {fd ids stk tc nxt env scopes t r j k} :
      (gr fd)[r]? = some (.ret (some t)) → Exit (gr fd) j tc.depth r →
      MatchK fd ids stk tc nxt env scopes k →
      MatchC fd ids stk tc j env scopes (.returnF t :: k)

/-- Suspended callers. -/
inductive MatchStack : Flat.Cont → Stack → Prop
  | nil : MatchStack [] []
  | resumeF {d tmp k fd ids stk tc pc env scopes} :
      MatchC fd ids stk tc pc env scopes k →
      MatchStack (.resumeF d tmp :: k)
        (⟨d, { fd := trFun fd, params := ids, pc, env, scopes, tmp }⟩ :: stk)

end

/-- The state relation. -/
inductive RS : Flat.State → Cfg.State → Prop
  | stmt {fd ids stk tc nxt env s n ks tmp scopes k} :
      TrS (gr fd) tc s nxt n ks → MatchK fd ids stk tc nxt env scopes k →
      RS (.stmt env s none tmp k)
        (.run { fd := trFun fd, params := ids, pc := n, env, scopes, tmp } stk)
  | seek {fd ids stk tc nxt env s n ks l m tmp scopes k} :
      TrS (gr fd) tc s nxt n ks → ks.lookup l = some m → MatchK fd ids stk tc nxt env scopes k →
      RS (.stmt env s (some l) tmp k)
        (.run { fd := trFun fd, params := ids, pc := m, env, scopes, tmp } stk)
  | code {fd ids stk tc nxt env c n tmp scopes k} :
      TrC (gr fd) c nxt n → MatchC fd ids stk tc nxt env scopes k →
      RS (.code env c tmp k)
        (.run { fd := trFun fd, params := ids, pc := n, env, scopes, tmp } stk)
  | outC {fd ids stk tc nxt env tmp scopes k} :
      MatchC fd ids stk tc nxt env scopes k →
      RS (.out .normal tmp k)
        (.run { fd := trFun fd, params := ids, pc := nxt, env, scopes, tmp } stk)
  | outK {fd ids stk tc nxt env o n tmp scopes k} :
      OutAt (gr fd) tc nxt tmp o n → MatchK fd ids stk tc nxt env scopes k →
      RS (.out o tmp k)
        (.run { fd := trFun fd, params := ids, pc := n, env, scopes, tmp } stk)
  | call {fty fv vs k stk} : MatchStack k stk → RS (.call fty fv vs k) (.call fty fv vs stk)
  | ret {v k stk} : MatchStack k stk → RS (.ret v k) (.ret v stk)

/-! ## Translation contexts -/

theorem WF.top (u : Node) : WF { stop := u } :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem WF.deeper {tc : TCtx} (h : WF tc) : WF tc.deeper :=
  ⟨fun t ht => Nat.le_succ_of_le (h.brk t ht), fun t ht => Nat.le_succ_of_le (h.cont t ht),
    fun l t ht => Nat.le_succ_of_le (h.gotos l t ht)⟩

theorem WF.loop {tc : TCtx} (h : WF tc) (b c : Node) : WF (tc.loop b c) :=
  ⟨fun t ht => by cases ht; exact Nat.le_refl _, fun t ht => by cases ht; exact Nat.le_refl _,
    fun l t ht => h.gotos l t ht⟩

theorem WF.withBrk {tc : TCtx} (h : WF tc) (b : Node) : WF (tc.withBrk b) :=
  ⟨fun t ht => by cases ht; exact Nat.le_refl _, fun t ht => h.cont t ht,
    fun l t ht => h.gotos l t ht⟩

theorem lookup_push (tc : TCtx) (ts : List (Ident × Node)) (l : Ident) :
    (tc.push ts).gotos.lookup l =
      ((ts.lookup l).map fun n => (n, tc.depth)).or (tc.gotos.lookup l) := by
  simp only [TCtx.push, List.lookup_append]
  congr 1
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨l', n⟩ := p
    simp only [List.map_cons, lookup_cons']
    by_cases h : l = l'
    · simp [h]
    · simp only [h, ite_false]; exact ih

theorem WF.push {tc : TCtx} (h : WF tc) (ts : List (Ident × Node)) : WF (tc.push ts) :=
  ⟨fun t ht => h.brk t ht, fun t ht => h.cont t ht, fun l t ht => by
    rw [lookup_push] at ht
    cases hl : ts.lookup l with
    | none => rw [hl] at ht; exact h.gotos l t ht
    | some n => rw [hl] at ht; cases ht; exact Nat.le_refl _⟩

theorem WF.target_le {tc : TCtx} {x : Option CfgGen.Target}
    (h : ∀ t, x = some t → t.2 ≤ tc.depth) : (tc.target x).2 ≤ tc.depth := by
  cases x with
  | none => exact Nat.zero_le _
  | some t => exact h t rfl

mutual

theorem MatchK.wf : ∀ {fd ids stk tc nxt env scopes k},
    MatchK fd ids stk tc nxt env scopes k → WF tc
  | _, _, _, _, _, _, _, _, .retF _ _ => WF.top _
  | _, _, _, _, _, _, _, _, .blockF h _ => (MatchK.wf h).deeper
  | _, _, _, _, _, _, _, _, .catchF _ _ h => (MatchK.wf h).push _
  | _, _, _, _, _, _, _, _, .seqF _ h => MatchK.wf h
  | _, _, _, _, _, _, _, _, .whileF _ _ h => (MatchK.wf h).loop _ _
  | _, _, _, _, _, _, _, _, .doWhileF _ _ _ h => (MatchK.wf h).loop _ _
  | _, _, _, _, _, _, _, _, .forF _ _ _ h => (MatchK.wf h).loop _ _
  | _, _, _, _, _, _, _, _, .switchBodyF h => (MatchK.wf h).withBrk _

end

/-! ## The measure -/

def csz : Code → Nat
  | .skip | .instr _ | .exit _ => 1
  | .seq c1 c2 => csz c1 + csz c2 + 2
  | .ite _ c1 c2 => csz c1 + csz c2 + 1

def optsz : Option Code → Nat
  | some c => csz c
  | none => 0

def condsz : Option (Code × Temp) → Nat
  | some (c, _) => csz c
  | none => 0

def sz : Flat.Stmt → Nat
  | .code c => csz c + 1
  | .seq s1 s2 => sz s1 + sz s2 + 3
  | .ite c _ s1 s2 => csz c + sz s1 + sz s2 + 2
  | .while c _ b => csz c + sz b + 2
  | .doWhile b c _ => sz b + csz c + 2
  | .for cond st b => condsz cond + sz b + optsz st + 2
  | .return (some (c, _)) => csz c + 2
  | .labeled _ s => sz s + 2
  | .switch _ c _ b => csz c + sz b + 2
  | _ => 1

def fw : Flat.Frame → Nat
  | .codeSeqF _ c => csz c + 1
  | .catchF .. => 1
  | .seqF _ s2 => sz s2 + 1
  | .whileF .. => 1
  | .doWhileF _ _ c _ => csz c + 1
  | .forF _ _ st _ => optsz st + 1
  | .switchBodyF => 1
  | .returnF _ => 1
  | _ => 0

def contW : Flat.Cont → Nat
  | [] => 0
  | f :: k => fw f + contW k

def measure : Flat.State → Nat
  | .code _ c _ k => csz c + contW k
  | .stmt _ s _ _ k => sz s + contW k
  | .out _ _ k => contW k
  | _ => 0

theorem csz_pos (c : Code) : 0 < csz c := by cases c <;> simp [csz]
theorem sz_pos (s : Flat.Stmt) : 0 < sz s := by
  cases s with
  | «return» e => rcases e with _ | ⟨c, t⟩ <;> simp [sz]
  | _ => simp [sz]

/-! ## Steps of the graph machine -/

section
variable (ctx : Ctx Flat.Stmt)

/-- The context of the translated program. -/
abbrev cctx : Ctx Cfg.Graph := mapCtx trBody ctx

/-- The outcome of one flat step: the graph machine takes a step, or stays
while the measure decreases. -/
def Next (s : Flat.State) (cs : Cfg.State) (m : Mem) (s' : Flat.State) (m' : Mem) : Prop :=
  (∃ cs', Cfg.step (cctx ctx) cs m = .ok (cs', m') ∧ RS s' cs') ∨
    (measure s' < measure s ∧ m' = m ∧ RS s' cs)

variable {ctx}

theorem stutter {s s' : Flat.State} {cs : Cfg.State} {m : Mem} (hlt : measure s' < measure s)
    (hr : RS s' cs) : Next ctx s cs m s' m := .inr ⟨hlt, rfl, hr⟩

theorem matched {s s' : Flat.State} {cs cs' : Cfg.State} {m m' : Mem}
    (hc : Cfg.step (cctx ctx) cs m = .ok (cs', m')) (hr : RS s' cs') : Next ctx s cs m s' m' :=
  .inl ⟨cs', hc, hr⟩

theorem code_trFun (fd : Flat.FunDef) : (trFun fd).body.code = gr fd := rfl

/-- An activation of a translated function. -/
abbrev act (fd : Flat.FunDef) (ids : List AllocId) (pc : Node) (env : Env)
    (scopes : List Scope) (tmp : Temps) : Activation :=
  { fd := trFun fd, params := ids, pc, env, scopes, tmp }

theorem cstep_jump0 {fd ids n s env scopes tmp stk m} (h : (gr fd)[n]? = some (.jump 0 s)) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.run (act fd ids s env scopes tmp) stk, m) := by
  simp only [Cfg.step, code_trFun, h, Cfg.closeScopes]
  rfl

theorem cstep_jump1 {fd ids n s env env' ids' scopes tmp stk m m'}
    (h : (gr fd)[n]? = some (.jump 1 s)) (hk : killAll ids' m = .ok ((), m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env ((ids', env') :: scopes) tmp) stk) m =
      .ok (.run (act fd ids s env' scopes tmp) stk, m') := by
  simp only [Cfg.step, code_trFun, h, Cfg.closeScopes]
  rw [Act_bind_apply, Act_bind_apply, hk]
  rfl

theorem cstep_cond {fd ids n t s1 s2 env scopes tmp stk m m' b}
    (h : (gr fd)[n]? = some (.cond t s1 s2)) (hb : truth (tmp t) m = .ok (b, m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.run (act fd ids (if b then s1 else s2) env scopes tmp) stk, m') := by
  simp only [Cfg.step, code_trFun, h]
  rw [Act_bind_apply, hb]
  rfl

theorem cstep_exit {fd ids n t env scopes tmp stk m x}
    (h : (gr fd)[n]? = some (.exit t)) (hw : tmp t = .int .int x) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.ret (.int .int x) [], m) := by
  simp only [Cfg.step, code_trFun, h]
  rw [hw]
  rfl

theorem cstep_table {fd ids n t cases dflt env scopes tmp stk m m' x}
    (h : (gr fd)[n]? = some (.jumpTable t cases dflt)) (hx : asPromInt (tmp t) m = .ok (x, m'))
    (hc : caseCheck ctx.dm (cases.map (·.1)) (tmp t) m' = .ok ((), m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.run (act fd ids ((cases.lookup x).getD dflt) env scopes tmp) stk, m') := by
  simp only [Cfg.step, code_trFun, h]
  rw [Act_bind_apply, hx]
  dsimp only
  rw [Act_bind_apply]
  erw [hc]
  rfl

theorem cstep_enter {fd ids n decls s env scopes tmp stk m m' r}
    (h : (gr fd)[n]? = some (.enter decls s)) (ha : allocObjects ctx env decls m = .ok (r, m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.run (act fd ids s r.1 ((r.2, env) :: scopes) tmp) stk, m') := by
  simp only [Cfg.step, code_trFun, h]
  rw [Act_bind_apply, allocObjects_map, ha]
  rfl

theorem cstep_uninit {fd ids n x ty s env scopes tmp stk m m'}
    (h : (gr fd)[n]? = some (.uninit x ty s)) (hu : uninitVar ctx env x ty m = .ok ((), m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.run (act fd ids s env scopes tmp) stk, m') := by
  simp only [Cfg.step, code_trFun, h]
  rw [Act_bind_apply, uninitVar_map, hu]
  rfl

theorem eval_map (env : Env) (tmp : Temps) (i : Flat.Instr) :
    i.eval (cctx ctx) env tmp = i.eval ctx env tmp := by
  cases i <;> rfl

theorem cstep_op {fd ids n i s env scopes tmp stk m m' v}
    (h : (gr fd)[n]? = some (.op i s)) (hi : ∀ d fty f args, i ≠ .call d fty f args)
    (hv : i.eval ctx env tmp m = .ok (v, m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.run (act fd ids s env scopes (tmp.set i.dest v)) stk, m') := by
  simp only [Cfg.step, code_trFun, h]
  cases i with
  | call d fty f args => exact absurd rfl (hi d fty f args)
  | _ => rw [Act_bind_apply, eval_map, hv]; rfl

theorem cstep_call {fd ids n d fty f args s env scopes tmp stk m m' fv}
    (h : (gr fd)[n]? = some (.op (.call d fty f args) s)) (hf : f.eval ctx tmp m = .ok (fv, m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m =
      .ok (.call fty fv (args.map tmp) (⟨d, act fd ids s env scopes tmp⟩ :: stk), m') := by
  simp only [Cfg.step, code_trFun, h]
  have hf' : f.eval (cctx ctx) tmp m = .ok (fv, m') := by cases f <;> exact hf
  exact bind_ok_of hf' rfl

theorem cstep_ret {fd ids n t env tmp stk m m' v}
    (h : (gr fd)[n]? = some (.ret t))
    (hl : leaveFun ctx fd ids (.ret (t.map tmp)) m = .ok (v, m')) :
    Cfg.step (cctx ctx) (.run (act fd ids n env [] tmp) stk) m = .ok (.ret v stk, m') := by
  simp only [Cfg.step, code_trFun, h, Cfg.closeScopes, List.length_nil]
  rw [Act_bind_apply]
  show (leaveFun (cctx ctx) (mapFun trBody fd) ids (.ret (t.map tmp)) >>= _) m = _
  rw [leaveFun_map, Act_bind_apply, hl]
  rfl

end

/-! ## The simulation, case by case -/

/-- Close a goal `measure s' < measure s`. -/
macro "msr" : tactic =>
  `(tactic| (simp only [measure, sz, contW, fw, condsz, optsz, csz] at *; omega))

section
variable {ctx : Ctx Flat.Stmt}

/-- Executing a statement. -/
theorem sim_stmt {fd ids stk tc nxt env s n ks tmp scopes k s' m m'}
    (h : TrS (gr fd) tc s nxt n ks) (hk : MatchK fd ids stk tc nxt env scopes k)
    (hs : Flat.step ctx (.stmt env s none tmp k) m = .ok (s', m')) :
    Next ctx (.stmt env s none tmp k) (.run (act fd ids n env scopes tmp) stk) m s' m' := by
  cases h with
  | skip =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outK rfl hk)
  | code hc =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.code hc (.stmtK hk))
  | seq hc h2 h1 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr)
      (.stmt h1 (.seqF h2 (.catchF (.seq hc h2 h1) hc hk)))
  | ite hc h1 h2 h3 h4 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr)
      (.code h4 (.iteF h3 h1 h2 (.catchF (.ite hc h1 h2 h3 h4) hc hk)))
  | «while» h1 h2 h3 h4 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr)
      (.code h2 (.whileCondF (.while h1 h2 h3 h4) h1 h3 h4 hk))
  | doWhile h1 h2 h3 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr)
      (.stmt h3 (.doWhileF (.doWhile h1 h2 h3) h1 h2 hk))
  | @«for» _ cond st body _ _ _ _ _ _ h1 h2 h3 h4 =>
    match cond, h4 with
    | none, h4 =>
      cases h4
      simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact stutter (by msr)
        (.stmt h3 (.forF (.for h1 h2 h3 rfl) h1 h2 hk))
    | some (c, t), ⟨nc, h5, h6⟩ =>
      simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact stutter (by msr)
        (.code h6 (.forCondF (.for h1 h2 h3 ⟨nc, h5, h6⟩) h1 h2 h5 h3 hk))
  | brk h1 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outK h1 hk)
  | cont h1 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outK h1 hk)
  | goto h1 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outK h1 hk)
  | retNone h1 h2 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outK ⟨none, _, rfl, h1, h2⟩ hk)
  | retSome h1 h2 h3 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.code h3 (.returnF h1 h2 hk))
  | block h1 h2 h3 h4 =>
    simp only [Flat.step] at hs
    obtain ⟨r, m1, ha, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact matched (cstep_enter h3 ha) (.stmt h2 (.blockF hk h1))
  | labeled h1 h2 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.stmt h2 (.catchF (.labeled h1 h2) h1 hk))
  | switch h1 h2 h3 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.code h3 (.switchF h1 h2 hk))
  | uninit h1 =>
    simp only [Flat.step] at hs
    obtain ⟨u, m1, hu, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact matched (cstep_uninit h1 hu) (.outK rfl hk)

/-- Seeking a label. -/
theorem sim_seek {fd ids stk tc nxt env s n ks l pc tmp scopes k s' m m'}
    (h : TrS (gr fd) tc s nxt n ks) (hl : ks.lookup l = some pc)
    (hk : MatchK fd ids stk tc nxt env scopes k)
    (hs : Flat.step ctx (.stmt env s (some l) tmp k) m = .ok (s', m')) :
    Next ctx (.stmt env s (some l) tmp k) (.run (act fd ids pc env scopes tmp) stk) m s' m' := by
  cases h with
  | skip | code _ | brk _ | cont _ | goto _ | retNone _ _ | retSome _ _ _ | uninit _ => cases hl
  | @seq _ s1 s2 _ _ _ _ k1 k2 hc h2 h1 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    by_cases e : s1.hasLabel l = true
    · obtain ⟨m1, hm1⟩ := h1.seek_of_hasLabel e
      rw [lookup_append_of_some hm1] at hl; cases hl
      simp only [e, ite_true]
      exact stutter (by msr) (.seek h1 hm1 (.seqF h2 (.catchF (.seq hc h2 h1) hc hk)))
    · rw [lookup_append_of_none (h1.seek_none e)] at hl
      simp only [Bool.not_eq_true] at e
      simp only [e, Bool.false_eq_true, ite_false]
      exact stutter (by msr) (.seek h2 hl (.catchF (.seq hc h2 h1) hc hk))
  | @ite _ c t s1 s2 _ _ _ _ _ _ k1 k2 hc h1 h2 h3 h4 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    by_cases e : s1.hasLabel l = true
    · obtain ⟨m1, hm1⟩ := h1.seek_of_hasLabel e
      rw [lookup_append_of_some hm1] at hl; cases hl
      simp only [e, ite_true]
      exact stutter (by msr) (.seek h1 hm1 (.catchF (.ite hc h1 h2 h3 h4) hc hk))
    · rw [lookup_append_of_none (h1.seek_none e)] at hl
      simp only [Bool.not_eq_true] at e
      simp only [e, Bool.false_eq_true, ite_false]
      exact stutter (by msr) (.seek h2 hl (.catchF (.ite hc h1 h2 h3 h4) hc hk))
  | «while» h1 h2 h3 h4 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.seek h4 hl (.whileF (.while h1 h2 h3 h4) h1 hk))
  | doWhile h1 h2 h3 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.seek h3 hl (.doWhileF (.doWhile h1 h2 h3) h1 h2 hk))
  | @«for» _ cond st body _ _ _ _ _ _ h1 h2 h3 h4 =>
    rcases cond with _ | ⟨c, t⟩ <;>
    · simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact stutter (by msr) (.seek h3 hl (.forF (.for h1 h2 h3 h4) h1 h2 hk))
  | block h1 h2 h3 h4 =>
    obtain ⟨m0, hm0, he⟩ := h4.lookup hl
    simp only [Flat.step] at hs
    obtain ⟨r, m1, ha, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact matched (cstep_enter he ha) (.seek h2 hm0 (.blockF hk h1))
  | @labeled _ l' _ _ _ _ k' h1 h2 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    rw [lookup_cons'] at hl
    by_cases e : l = l'
    · subst e
      simp only [ite_true] at hl; cases hl
      simp only [beq_self_eq_true, ite_true]
      exact stutter (by msr) (.stmt h2 (.catchF (.labeled h1 h2) h1 hk))
    · simp only [e, ite_false] at hl
      have : (l' == l) = false := by simp [Ne.symm e]
      simp only [this]
      exact stutter (by msr) (.seek h2 hl (.catchF (.labeled h1 h2) h1 hk))
  | switch h1 h2 h3 =>
    cases l with
    | named x =>
      rw [namedSeeks_lookup] at hl
      simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact stutter (by msr) (.seek h1 hl (.switchBodyF hk))
    | caseOf v => rw [namedSeeks_lookup_none _ _ (by simp)] at hl; cases hl
    | defaultCase => rw [namedSeeks_lookup_none _ _ (by simp)] at hl; cases hl

/-- Running code. -/
theorem sim_code {fd ids stk tc nxt env c n tmp scopes k s' m m'}
    (h : TrC (gr fd) c nxt n) (hk : MatchC fd ids stk tc nxt env scopes k)
    (hs : Flat.step ctx (.code env c tmp k) m = .ok (s', m')) :
    Next ctx (.code env c tmp k) (.run (act fd ids n env scopes tmp) stk) m s' m' := by
  cases h with
  | skip =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outC hk)
  | @instr i _ _ hi =>
    cases i with
    | call d fty f args =>
      simp only [Flat.step] at hs
      obtain ⟨fv, m1, hf, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact matched (cstep_call hi hf) (.call (.resumeF hk))
    | _ =>
      simp only [Flat.step] at hs
      obtain ⟨v, m1, hv, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact matched (cstep_op hi (fun _ _ _ _ h => by cases h) hv) (.outC hk)
  | seq h2 h1 =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.code h1 (.codeSeqF h2 hk))
  | ite h1 h2 hc =>
    simp only [Flat.step] at hs
    obtain ⟨b, m1, hb, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine matched (cstep_cond hc hb) ?_
    cases b
    · exact .code h2 hk
    · exact .code h1 hk
  | @exit t _ _ he =>
    simp only [Flat.step] at hs
    cases hw : tmp t with
    | int k x =>
      cases k with
      | int =>
        rw [hw] at hs
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        exact matched (cstep_exit he hw) (.ret .nil)
      | _ => rw [hw] at hs; cases hs
    | _ => rw [hw] at hs; cases hs

/-! ### Passing outcomes outwards -/

@[simp] theorem target_some (tc : TCtx) (t : CfgGen.Target) : tc.target (some t) = t := rfl
@[simp] theorem loop_brk (tc : TCtx) (b c : Node) : (tc.loop b c).brk = some (b, tc.depth) := rfl
@[simp] theorem loop_cont (tc : TCtx) (b c : Node) : (tc.loop b c).cont = some (c, tc.depth) :=
  rfl
@[simp] theorem loop_depth (tc : TCtx) (b c : Node) : (tc.loop b c).depth = tc.depth := rfl
@[simp] theorem withBrk_brk (tc : TCtx) (b : Node) : (tc.withBrk b).brk = some (b, tc.depth) :=
  rfl
@[simp] theorem push_depth (tc : TCtx) (ts : List (Ident × Node)) :
    (tc.push ts).depth = tc.depth := rfl
@[simp] theorem withBrk_depth (tc : TCtx) (b : Node) : (tc.withBrk b).depth = tc.depth := rfl

theorem Exit.zero_eq {g : Nodes} {n t : Node} (h : Exit g n 0 t) : n = t := by
  cases h; rfl

/-- Leaving a block towards a target outside it. -/
theorem Exit.pred {g : Nodes} {n t : Node} {d e : Nat} (h : Exit g n (d + 1 - e) t) (he : e ≤ d) :
    ∃ n', g[n]? = some (.jump 1 n') ∧ Exit g n' (d - e) t := by
  rw [show d + 1 - e = (d - e) + 1 by omega] at h
  cases h with
  | succ h1 h2 => exact ⟨_, h1, h2⟩

theorem leaveFun_normal (fd : Flat.FunDef) (ids : List AllocId) :
    leaveFun ctx fd ids .normal = leaveFun ctx fd ids (.ret none) := rfl

theorem leaveFun_fails {fd : Flat.FunDef} {ids : List AllocId} {o : Outcome} {m m' : Mem}
    {v : Value} (ho : o = .brk ∨ o = .cont ∨ ∃ l, o = .goto l)
    (h : leaveFun ctx fd ids o m = .ok (v, m')) : False := by
  unfold leaveFun at h
  obtain ⟨u, m0, _, h⟩ := bind_ok h
  obtain ⟨u, m1, _, h⟩ := bind_ok h
  rcases ho with rfl | rfl | ⟨l, rfl⟩ <;> cases h

theorem catches_iff (s : Flat.Stmt) (l : Ident) : s.catches l = true ↔ l ∈ catchLabels s := by
  cases s with
  | seq s1 s2 => simp only [Flat.Stmt.catches, catchLabels, mem_namedLabels]
  | ite c t s1 s2 => simp only [Flat.Stmt.catches, catchLabels, mem_namedLabels]
  | labeled l' s =>
    cases l' with
    | named x =>
      by_cases h : l = x
      · subst h; simp [Flat.Stmt.catches, catchLabels, labelCatch]
      · simp [Flat.Stmt.catches, catchLabels, labelCatch, h, Ne.symm h]
    | _ => simp [Flat.Stmt.catches, catchLabels, labelCatch]
  | _ => simp [Flat.Stmt.catches, catchLabels]

theorem lookup_of_labels {ts : List (Ident × Node)} {ls : List Ident} (h : ts.map (·.1) = ls)
    {l : Ident} (hl : l ∈ ls) : ∃ r, ts.lookup l = some r ∧ (l, r) ∈ ts := by
  subst h
  induction ts with
  | nil => cases hl
  | cons p ts ih =>
    obtain ⟨l', r⟩ := p
    rw [lookup_cons']
    by_cases e : l = l'
    · subst e; exact ⟨r, by simp, List.mem_cons_self⟩
    · simp only [e, ite_false]
      simp only [List.map_cons, List.mem_cons, e, false_or] at hl
      obtain ⟨r', h1, h2⟩ := ih hl
      exact ⟨r', h1, List.mem_cons_of_mem _ h2⟩

theorem lookup_of_not_labels {ts : List (Ident × Node)} {ls : List Ident} (h : ts.map (·.1) = ls)
    {l : Ident} (hl : l ∉ ls) : ts.lookup l = none := by
  subst h
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨l', r⟩ := p
    rw [lookup_cons']
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [hl.1, ite_false]
    exact ih hl.2

/-- Passing an outcome through a statement frame. -/
theorem sim_outK {fd ids stk tc nxt env o n tmp scopes k s' m m'}
    (ho : OutAt (gr fd) tc nxt tmp o n) (hk : MatchK fd ids stk tc nxt env scopes k)
    (hs : Flat.step ctx (.out o tmp k) m = .ok (s', m')) :
    Next ctx (.out o tmp k) (.run (act fd ids n env scopes tmp) stk) m s' m' := by
  cases hk with
  | retF hst hr =>
    simp only [Flat.step] at hs
    obtain ⟨v, m1, hl, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal =>
      cases ho
      exact matched (cstep_ret (t := none) hr (by rw [Option.map_none, ← leaveFun_normal]; exact hl))
        (.ret hst)
    | ret v0 =>
      obtain ⟨t, r', rfl, hr', hx⟩ := ho
      cases Exit.zero_eq hx
      exact matched (cstep_ret hr' hl) (.ret hst)
    | brk => exact (leaveFun_fails (.inl rfl) hl).elim
    | cont => exact (leaveFun_fails (.inr (.inl rfl)) hl).elim
    | goto l => exact (leaveFun_fails (.inr (.inr ⟨l, rfl⟩)) hl).elim
  | @blockF _ _ _ tc' nxt' _ _ _ _ _ _ hk' hout =>
    simp only [Flat.step] at hs
    obtain ⟨u, m1, hkill, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    have wf := hk'.wf
    cases o with
    | normal => cases ho; exact matched (cstep_jump1 hout hkill) (.outK rfl hk')
    | brk =>
      obtain ⟨n', h1, h2⟩ := Exit.pred ho (WF.target_le wf.brk)
      exact matched (cstep_jump1 h1 hkill) (.outK h2 hk')
    | cont =>
      obtain ⟨n', h1, h2⟩ := Exit.pred ho (WF.target_le wf.cont)
      exact matched (cstep_jump1 h1 hkill) (.outK h2 hk')
    | goto l =>
      obtain ⟨n', h1, h2⟩ := Exit.pred ho (WF.target_le (wf.gotos l))
      exact matched (cstep_jump1 h1 hkill) (.outK h2 hk')
    | ret v =>
      obtain ⟨t, r, hv, hr, hx⟩ := ho
      obtain ⟨n', h1, h2⟩ := Exit.pred (e := 0) hx (Nat.zero_le _)
      exact matched (cstep_jump1 h1 hkill) (.outK ⟨t, r, hv, hr, h2⟩ hk')
  | @catchF _ _ _ tc' _ _ _ _ s ts ks _ htr hct hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | goto l =>
      by_cases hc : s.catches l = true
      · simp only [hc, ite_true]
        obtain ⟨r, hr, hm⟩ := lookup_of_labels hct.labels ((catches_iff s l).mp hc)
        obtain ⟨m0, hm0, hj⟩ := hct.filled l r hm
        have : n = r := by
          simp only [OutAt, JumpTo] at ho
          rw [lookup_push, hr, Option.map_some, Option.some_or, target_some] at ho
          exact Exit.zero_eq (by simpa only [push_depth, Nat.sub_self] using ho)
        subst this
        exact matched (cstep_jump0 hj) (.seek htr hm0 hk')
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ite_false]
        have hn := lookup_of_not_labels hct.labels (fun h => by
          rw [← catches_iff] at h; rw [hc] at h; cases h)
        refine stutter (by msr) (.outK ?_ hk')
        simp only [OutAt, JumpTo] at ho ⊢
        rw [lookup_push, hn, Option.map_none, Option.none_or] at ho
        exact ho
    | normal => exact stutter (by msr) (.outK (by exact ho) hk')
    | brk => exact stutter (by msr) (.outK (by exact ho) hk')
    | cont => exact stutter (by msr) (.outK (by exact ho) hk')
    | ret v => exact stutter (by msr) (.outK (by exact ho) hk')
  | seqF htr hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal => cases ho; exact stutter (by msr) (.stmt htr hk')
    | brk => exact stutter (by msr) (.outK (by exact ho) hk')
    | cont => exact stutter (by msr) (.outK (by exact ho) hk')
    | goto l => exact stutter (by msr) (.outK (by exact ho) hk')
    | ret v => exact stutter (by msr) (.outK (by exact ho) hk')
  | whileF htr hback hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal => cases ho; exact matched (cstep_jump0 hback) (.stmt htr hk')
    | cont =>
      simp only [OutAt, JumpTo, loop_cont, target_some, loop_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho; exact matched (cstep_jump0 hback) (.stmt htr hk')
    | brk =>
      simp only [OutAt, JumpTo, loop_brk, target_some, loop_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho; exact stutter (by msr) (.outK rfl hk')
    | goto l => exact stutter (by msr) (.outK (by exact ho) hk')
    | ret v => exact stutter (by msr) (.outK (by exact ho) hk')
  | doWhileF htr htest hce hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal => cases ho; exact stutter (by msr) (.code hce (.doWhileCondF htr htest hk'))
    | cont =>
      simp only [OutAt, JumpTo, loop_cont, target_some, loop_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho; exact stutter (by msr) (.code hce (.doWhileCondF htr htest hk'))
    | brk =>
      simp only [OutAt, JumpTo, loop_brk, target_some, loop_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho; exact stutter (by msr) (.outK rfl hk')
    | goto l => exact stutter (by msr) (.outK (by exact ho) hk')
    | ret v => exact stutter (by msr) (.outK (by exact ho) hk')
  | @forF _ _ _ _ _ _ _ cond st body _ _ _ _ _ htr hback hstep hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal =>
      cases ho
      cases st with
      | some c => exact stutter (by msr) (.code hstep (.forStepF htr hback hk'))
      | none => cases hstep; exact matched (cstep_jump0 hback) (.stmt htr hk')
    | cont =>
      simp only [OutAt, JumpTo, loop_cont, target_some, loop_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho
      cases st with
      | some c => exact stutter (by msr) (.code hstep (.forStepF htr hback hk'))
      | none => cases hstep; exact matched (cstep_jump0 hback) (.stmt htr hk')
    | brk =>
      simp only [OutAt, JumpTo, loop_brk, target_some, loop_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho; exact stutter (by msr) (.outK rfl hk')
    | goto l => exact stutter (by msr) (.outK (by exact ho) hk')
    | ret v => exact stutter (by msr) (.outK (by exact ho) hk')
  | switchBodyF hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | brk =>
      simp only [OutAt, JumpTo, withBrk_brk, target_some, withBrk_depth, Nat.sub_self] at ho
      cases Exit.zero_eq ho; exact stutter (by msr) (.outK rfl hk')
    | normal => exact stutter (by msr) (.outK (by exact ho) hk')
    | cont => exact stutter (by msr) (.outK (by exact ho) hk')
    | goto l => exact stutter (by msr) (.outK (by exact ho) hk')
    | ret v => exact stutter (by msr) (.outK (by exact ho) hk')

/-- Passing the completion of code to the frame waiting for it. -/
theorem sim_outC {fd ids stk tc nxt env tmp scopes k s' m m'}
    (hk : MatchC fd ids stk tc nxt env scopes k)
    (hs : Flat.step ctx (.out .normal tmp k) m = .ok (s', m')) :
    Next ctx (.out .normal tmp k) (.run (act fd ids nxt env scopes tmp) stk) m s' m' := by
  cases hk with
  | stmtK hk' => exact sim_outK rfl hk' hs
  | codeSeqF htc hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.code htc hk')
  | iteF hnc h1 h2 hk' =>
    simp only [Flat.step] at hs
    obtain ⟨b, m1, hb, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine matched (cstep_cond hnc hb) ?_
    cases b
    · exact .stmt h2 hk'
    · exact .stmt h1 hk'
  | whileCondF htr hback hnc hbody hk' =>
    simp only [Flat.step] at hs
    obtain ⟨b, m1, hb, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine matched (cstep_cond hnc hb) ?_
    cases b
    · exact .outK rfl hk'
    · exact .stmt hbody (.whileF htr hback hk')
  | doWhileCondF htr htest hk' =>
    simp only [Flat.step] at hs
    obtain ⟨b, m1, hb, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine matched (cstep_cond htest hb) ?_
    cases b
    · exact .outK rfl hk'
    · exact .stmt htr hk'
  | forCondF htr hback hstep hnc hbody hk' =>
    simp only [Flat.step] at hs
    obtain ⟨b, m1, hb, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine matched (cstep_cond hnc hb) ?_
    cases b
    · exact .outK rfl hk'
    · exact .stmt hbody (.forF htr hback hstep hk')
  | forStepF htr hback hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact matched (cstep_jump0 hback) (.stmt htr hk')
  | @switchF _ _ _ _ _ _ _ t body _ kb _ _ hbody hj hk' =>
    simp only [Flat.step] at hs
    obtain ⟨lo, m1, hst, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    unfold Flat.switchTarget at hst
    obtain ⟨x, m2, hx, hst⟩ := bind_ok hst
    obtain ⟨-, e2⟩ := Kit.asPromInt_ok hx
    subst m2
    obtain ⟨u, m3, hc, hst⟩ := bind_ok hst
    obtain ⟨e3, hcall⟩ := caseCheck_ok hc
    subst m3
    have hm : m1 = m := by
      split at hst
      · exact (pure_ok hst).2.symm
      · split at hst <;> exact (pure_ok hst).2.symm
    subst m1
    have hc' : caseCheck ctx.dm ((caseTable kb).map (·.1)) (tmp t) m = .ok ((), m) :=
      caseCheck_sub (fun c hm => (Flat.Stmt.mem_caseLabels c body).2
        ((hbody.lookup_isSome _).symm.trans (caseTable_keys kb c hm))) (hcall m)
    refine matched (cstep_table hj hx hc') ?_
    rw [caseTable_lookup]
    by_cases h1 : body.hasLabel (.caseOf x) = true
    · simp only [h1, ite_true] at hst
      obtain ⟨rfl, -⟩ := pure_ok hst
      obtain ⟨m0, hm0⟩ := hbody.seek_of_hasLabel h1
      rw [hm0]
      exact .seek hbody hm0 (.switchBodyF hk')
    · rw [hbody.seek_none h1, Option.getD_none]
      simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ite_false] at hst
      by_cases h2 : body.hasLabel .defaultCase = true
      · simp only [h2, ite_true] at hst
        obtain ⟨rfl, -⟩ := pure_ok hst
        obtain ⟨m0, hm0⟩ := hbody.seek_of_hasLabel h2
        rw [hm0, Option.getD_some]
        exact .seek hbody hm0 (.switchBodyF hk')
      · rw [hbody.seek_none h2, Option.getD_none]
        simp only [Bool.not_eq_true] at h2
        simp only [h2, Bool.false_eq_true, ite_false] at hst
        obtain ⟨rfl, -⟩ := pure_ok hst
        exact .outK rfl hk'
  | returnF hr hj hk' =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact stutter (by msr) (.outK ⟨some _, _, rfl, hr, hj⟩ hk')

/-- Calling a function. -/
theorem sim_call {fty fv vs k stk s' m m'} (hst : MatchStack k stk)
    (hs : Flat.step ctx (.call fty fv vs k) m = .ok (s', m')) :
    Next ctx (.call fty fv vs k) (.call fty fv vs stk) m s' m' := by
  simp only [Flat.step] at hs
  obtain ⟨r, m1, he, hs⟩ := bind_ok hs
  obtain ⟨rfl, rfl⟩ := pure_ok hs
  obtain ⟨h0, ks, htr⟩ := trBody_spec r.1.body
  refine matched (cs' := .run (act r.1 r.2.2 (trBody r.1.body).entry r.2.1 [] Temps.init) stk)
    ?_ (.stmt htr (.retF hst h0))
  simp only [Cfg.step]
  rw [Act_bind_apply, enterFun_map trBody ctx he]
  rfl

/-- Returning to a caller. -/
theorem sim_ret {v k stk s' m m'} (hst : MatchStack k stk)
    (hs : Flat.step ctx (.ret v k) m = .ok (s', m')) :
    Next ctx (.ret v k) (.ret v stk) m s' m' := by
  cases hst with
  | nil => simp only [Flat.step] at hs; cases hs
  | resumeF hc =>
    simp only [Flat.step] at hs; obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact matched rfl (.outC hc)

theorem rs_step {s s' : Flat.State} {cs : Cfg.State} {m m' : Mem} (hr : RS s cs)
    (hs : Flat.step ctx s m = .ok (s', m')) : Next ctx s cs m s' m' := by
  cases hr with
  | stmt h hk => exact sim_stmt h hk hs
  | seek h hl hk => exact sim_seek h hl hk hs
  | code h hk => exact sim_code h hk hs
  | outC hk => exact sim_outC hk hs
  | outK ho hk => exact sim_outK ho hk hs
  | call hst => exact sim_call hst hs
  | ret hst => exact sim_ret hst hs

end

/-! ## The simulation -/

theorem final_eq (ctx : Ctx Flat.Stmt) {s : Flat.State} {cs : Cfg.State} {m : Mem} (hr : RS s cs) :
    (Cfg.lts (cctx ctx)).final (cs, m) = (Flat.lts ctx).final (s, m) := by
  cases hr with
  | ret hst => cases hst <;> rfl
  | _ => rfl

/-- The graph machine simulates the flat machine. -/
def sim (ctx : Ctx Flat.Stmt) : FwdSim (Flat.lts ctx) (Cfg.lts (cctx ctx)) where
  R a b := a.2 = b.2 ∧ RS a.1 b.1
  measure a := measure a.1
  final := by
    rintro ⟨s, m⟩ ⟨cs, m'⟩ ⟨h, hr⟩ -
    cases h
    exact final_eq ctx hr
  events := by
    rintro ⟨s, m⟩ ⟨cs, m'⟩ ⟨h, _⟩
    cases h
    rfl
  step := by
    rintro ⟨s, m⟩ ⟨cs, m0⟩ ⟨s', m'⟩ ⟨h, hr⟩ hf hs
    cases h
    rcases rs_step hr hs with ⟨cs', hc, hr'⟩ | ⟨hlt, rfl, hr'⟩
    · refine .inl ⟨0, (cs', m'), ?_, rfl, hr'⟩
      rw [LTS.run_succ ((final_eq ctx hr).trans hf) hc]
      rfl
    · exact .inr ⟨hlt, rfl, hr'⟩

theorem trProg_eq (prog : Flat.Program) : CfgGen.trProg prog = mapProg trBody prog := rfl

/-- The translated program starts up as the flat program does, with the
same memory. -/
theorem cfg_start {t : safecc.Target} {prog : Flat.Program} {pf : Platform}
    {ctx : Ctx Flat.Stmt} {m : Mem} {p : Pointer}
    (h : startProgram t prog pf = .ok (ctx, m, p)) :
    startProgram t (CfgGen.trProg prog) pf = .ok (cctx ctx, m, p) := by
  rw [trProg_eq, startProgram_map, h]; rfl

/-- **Pass 2 is correct.** If the flat program starts up, so does the
translated program, with the same memory; and if the flat program does not
fail, then neither does the translated program, which terminates exactly
when the flat program does, with the same exit status and trace, and
otherwise produces the same trace prefixes. -/
theorem cfg_correct {t : safecc.Target} {prog : Flat.Program} {pf : Platform}
    {ctx : Ctx Flat.Stmt} {m : Mem} {p : Pointer}
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Flat.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (CfgGen.trProg prog) pf = .ok (cctx ctx, m, p) ∧
    (Cfg.lts (cctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Flat.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Cfg.lts (cctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Flat.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Cfg.lts (cctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Flat.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Cfg.lts (cctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  exact ⟨cfg_start h, (sim ctx).preserves (Cfg.lts_eventsGrow _) ⟨rfl, .call .nil⟩ hsafe⟩

end safecc.Compiler.CfgProof
