-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Fun

/-!
# An evaluator for the surface semantics

The surface semantics says what a program of the fragment means: the
expressions are functions of the memory (`qrun`), the execution of a
statement is a relation (`LExec`, `LRun`, `LItems`, §6.8), and so are a
call (`LCall`, §6.9.1) and the run of a program (`LProg.Returns`,
`LProg.RunsFrom`, §5.1.2.2.3). Here are functions that compute them. They
take fuel, so they are total; where they give a result, the relation has
it (`evalR_sound`, `evalCalls_justified`, `evalMain_sound`,
`evalProg_sound`). So the semantics can be run: on a real program, and
where a theorem supposes that `main` returns `v` in the surface semantics,
the evaluator computes it.

The evaluator follows the rules of the relation one by one and has no
meaning of its own. Where no rule applies, it says so (`Halt.stuck`); that
is not an undefined behaviour of the semantics, but a construct outside the
fragment, or a statement started from a label that is not in it.

The fuel bounds how deep the evaluation nests, where a loop nests once for
each iteration and a block once for each item; the calls have a bound of
their own, the depth `d` of `Justified`.
-/

namespace safecc.Front.Sem

open safecc.C

/-- Why the evaluator stops without an answer of the semantics: it ran out
of fuel or depth, or no rule of the semantics applies. -/
inductive Halt where
  | fuel
  | stuck
  deriving DecidableEq, Repr

variable (dm : DataModel)

mutual
/-- The execution of a statement from its beginning or from a label, as the
rules of `LExec` give it (§6.8). -/
def evalX : Nat → PEnv → Mem → Ast.Stmt → Option Tgt → Except Halt LRes
  | 0, _, _, _, _ => .error .fuel
  | n + 1, σ, m, s, t =>
    match s with
    | .expr e =>
      match t, e with
      | some _, _ => .error .stuck
      | none, none => .ok (.ok .normal m)
      | none, some e =>
        match peff dm σ m e with
        | .ok m' => .ok (.ok .normal m')
        | .error x => .ok (lofErr x)
    | .break => if t.isSome then .error .stuck else .ok (.ok .brk m)
    | .continue => if t.isSome then .error .stuck else .ok (.ok .cont m)
    | .goto l => if t.isSome then .error .stuck else .ok (.jump (.goto l) m)
    | .return e =>
      match t, e with
      | some _, _ => .error .stuck
      | none, none => .ok (.jump (.ret none) m)
      | none, some e =>
        match ptrConvRun dm (σ.fpAt dm e) σ.ret (qty dm σ e) (fun m => qval dm σ m e) m with
        | .ok (v, m', _) => .ok (.jump (.ret (some (σ.ret, retConv dm σ.ret v))) m')
        | .error x => .ok (lofErr x)
    | .ifThen c b =>
      match t with
      | some t => if hasL dm σ t b then evalR n σ m b (some t) else .error .stuck
      | none =>
        match pcval dm σ m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) => if x = 0 then .ok (.ok .normal m1) else evalR n σ m1 b none
    | .ifElse c a b =>
      match t with
      | some t =>
        if hasL dm σ t a then evalR n σ m a (some t) else evalR n (tagsS dm σ a) m b (some t)
      | none =>
        match pcval dm σ m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) => if x = 0 then evalR n (tagsS dm σ a) m1 b none else evalR n σ m1 a none
    | .while c b =>
      match t with
      | some t =>
        match evalR n σ m b (some t) with
        | .error h => .error h
        | .ok (.ok .brk m') => .ok (.ok .normal m')
        | .ok (.ok _ m') => evalX n σ m' (.while c b) none
        | .ok r => .ok r
      | none =>
        match pcval dm σ m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) =>
          if x = 0 then .ok (.ok .normal m1)
          else
            match evalR n σ m1 b none with
            | .error h => .error h
            | .ok (.ok .brk m') => .ok (.ok .normal m')
            | .ok (.ok _ m') => evalX n σ m' (.while c b) none
            | .ok r => .ok r
    | .doWhile b c =>
      match evalR n σ m b t with
      | .error h => .error h
      | .ok (.ok .brk m') => .ok (.ok .normal m')
      | .ok (.ok _ m') =>
        match pcval dm (tagsS dm σ b) m' c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) => if x = 0 then .ok (.ok .normal m1) else evalX n σ m1 (.doWhile b c) none
      | .ok r => .ok r
    | .for (some i) c st b =>
      match t with
      | some t => evalX n σ m (.for none c st b) (some t)
      | none =>
        match peff dm σ m i with
        | .ok m1 => evalX n σ m1 (.for none c st b) none
        | .error x => .ok (lofErr x)
    | .for none c st b =>
      match t with
      | some t =>
        match evalR n σ m b (some t) with
        | .error h => .error h
        | .ok (.ok .brk m') => .ok (.ok .normal m')
        | .ok (.ok _ m') =>
          match stepv (peff dm σ) m' st with
          | .error y => .ok (lofErr y)
          | .ok m'' => evalX n σ m'' (.for none c st b) none
        | .ok r => .ok r
      | none =>
        match condv (pcval dm σ) m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) =>
          if x = 0 then .ok (.ok .normal m1)
          else
            match evalR n σ m1 b none with
            | .error h => .error h
            | .ok (.ok .brk m') => .ok (.ok .normal m')
            | .ok (.ok _ m') =>
              match stepv (peff dm σ) m' st with
              | .error y => .ok (lofErr y)
              | .ok m'' => evalX n σ m'' (.for none c st b) none
            | .ok r => .ok r
    | .compound items =>
      match lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) with
      | none => .ok .oom
      | some (m1, ps) =>
        match evalIR n σ.enter ps m1 items t with
        | .error h => .error h
        | .ok r => .ok (lkill ps r)
    | .forDecl d c st b => evalX n σ m (.compound [.decl 0 d, .stmt 0 (.for none c st b)]) t
    | .labeled l b =>
      match t with
      | none => evalR n σ m b none
      | some t => if t = .named l then evalR n σ m b none else evalR n σ m b (some t)
    | .case e b =>
      match t with
      | none => evalR n σ m b none
      | some t => if hitCase dm σ.ecs e t then evalR n σ m b none else evalR n σ m b (some t)
    | .default b =>
      match t with
      | none => evalR n σ m b none
      | some t => if t = .dflt then evalR n σ m b none else evalR n σ m b (some t)
    | .switch c b =>
      match t with
      | some (.named l) =>
        match evalR n σ m b (some (.named l)) with
        | .error h => .error h
        | .ok r => .ok (brkN r)
      | some _ => .error .stuck
      | none =>
        match pcval dm σ m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) =>
          match swKind dm σ c with
          | none => .error .stuck
          | some k =>
            if hasL dm σ (.case k (dm.convert k x)) b then
              match evalR n σ m1 b (some (.case k (dm.convert k x))) with
              | .error h => .error h
              | .ok r => .ok (brkN r)
            else if hasL dm σ .dflt b then
              match evalR n σ m1 b (some .dflt) with
              | .error h => .error h
              | .ok r => .ok (brkN r)
            else .ok (.ok .normal m1)

/-- The execution of a statement, which a `goto` to a label in it runs again
from that label (`LRun`, §6.8.6.1p2). -/
def evalR : Nat → PEnv → Mem → Ast.Stmt → Option Tgt → Except Halt LRes
  | 0, _, _, _, _ => .error .fuel
  | n + 1, σ, m, s, t =>
    match evalX n σ m s t with
    | .ok (.jump (.goto l) m') =>
      if hasL dm σ (.named l) s then evalR n σ m' s (some (.named l)) else .ok (.jump (.goto l) m')
    | r => r

/-- The execution of block items from their beginning or from a label in
them, as the rules of `LItems` give it (§6.8.2). -/
def evalI : Nat → PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → Except Halt LRes
  | 0, _, _, _, _, _ => .error .fuel
  | n + 1, σ, ps, m, items, t =>
    match items with
    | [] =>
      match t, ps with
      | none, [] => .ok (.ok .normal m)
      | _, _ => .error .stuck
    | .stmt _ s :: rest =>
      match t with
      | none =>
        match evalR n σ m s none with
        | .ok (.ok .normal m') => evalIR n (tagsS dm σ s) ps m' rest none
        | r => r
      | some t =>
        if hasL dm σ t s then
          match evalR n σ m s (some t) with
          | .ok (.ok .normal m') => evalIR n (tagsS dm σ s) ps m' rest none
          | r => r
        else evalIR n (tagsS dm σ s) ps m rest (some t)
    | .decl l d :: rest =>
      match ldecl (lsizeT dm σ) σ.stags σ.tds d with
      | some (x, ty, c, i) =>
        match ps with
        | [] => .error .stuck
        | p :: ps =>
          match t with
          | some tg =>
            evalIR n (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits ty i) c p)) ps m rest (some tg)
          | none =>
            match i with
            | none =>
              match lundefB dm (σ.bind x (.obj ty c p)) m p ty with
              | .error u => .ok (lofErr u)
              | .ok m1 => evalIR n (σ.bind x (.obj ty c p)) ps m1 rest none
            | some i =>
              match linitD dm (σ.bind x (.obj ty c p)) m x
                  (ldim dm (σ.ecsIn x) σ.tags σ.bits ty (some i)) p i with
              | .error u => .ok (lofErr u)
              | .ok m1 =>
                evalIR n (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits ty (some i)) c p)) ps m1
                  rest none
      | none =>
        match d with
        | .decl [.suRef u x] [] =>
          evalIR n (σ.fwdTag (if u then .union else .struct) x) ps m rest t
        | .decl [.su u o members] ds =>
          match σ.defBlock dm u o members with
          | some σ1 => evalI n σ1 ps m (.decl l (.decl [.suRef u (tagOf o)] ds) :: rest) t
          | none => .error .stuck
        | .decl [.enum o es _] [] =>
          match lenumerators dm (σ.enumTag o) es 0 with
          | some σ1 => evalIR n σ1 ps m rest t
          | none => .error .stuck
        | .assert _ _ => evalIR n σ ps m rest t
        | d =>
          match ltdef dm σ d with
          | some (x, ty, c) => evalIR n (σ.bind x (.tdef ty c)) ps m rest t
          | none =>
            match lstatItem dm σ d with
            | some σ1 => evalIR n σ1 ps m rest t
            | none =>
              match lextItem dm σ d with
              | some σ1 => evalIR n σ1 ps m rest t
              | none =>
                match lalignD dm σ d with
                | some (σ1, d') => evalI n σ1 ps m (.decl l d' :: rest) t
                | none => .error .stuck

/-- `evalR` for block items (`LItemsRun`, §6.8.6.1p2). -/
def evalIR : Nat → PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → Except Halt LRes
  | 0, _, _, _, _, _ => .error .fuel
  | n + 1, σ, ps, m, items, t =>
    match evalI n σ ps m items t with
    | .ok (.jump (.goto l) m') =>
      if hasLI dm σ (.named l) items then evalIR n σ ps m' items (some (.named l))
      else .ok (.jump (.goto l) m')
    | r => r
end

/-- Why the evaluation of a call or of a program gives no value: the
semantics gives none, for the reason `Err` says (an undefined behaviour, a
limit of the implementation), or the evaluator stopped. -/
inductive Why where
  | err (e : Err)
  | halt (h : Halt)

/-- A call of the function `f`, of the name `g`, as `LCall` says (§6.9.1,
§6.5.2.2), where the calls in the body mean what `call` says. -/
def evalCall (P : LProg) (call : String → List SV → Mem → Except Err (Option SV × Mem)) (fuel : Nat)
    (g : String) (f : LFun) (vs : List SV) (m : Mem) : Except Why (Option SV × Mem) :=
  if m.frames + f.frame ≤ P.room then
    match lalloc dm f.σ.tags { m with frames := m.frames + f.frame } (f.params.map (·.2)) with
    | none => .error (.err .room)
    | some (m1, ps) =>
      match lstores dm f.σ (f.params.map (·.2)) ps vs m1 with
      | .error u => .error (.err (.ub u))
      | .ok m2 =>
        match evalR dm fuel (f.env P.sigs call ps P.fst P.pf) m2 (.compound f.body) none with
        | .error h => .error (.halt h)
        | .ok (.jump (.ret (some (t, w))) m3) =>
          if f.ret ≠ .void ∧ t = f.ret then
            .ok (some w, lkillM ps { m3 with frames := m3.frames - f.frame })
          else .error (.halt .stuck)
        | .ok (.jump (.ret none) m3) =>
          if f.ret = .void then .ok (none, lkillM ps { m3 with frames := m3.frames - f.frame })
          else .error (.halt .stuck)
        | .ok (.ok .normal m3) =>
          if g = "main" then
            if f.ret = .int .int then
              .ok (some (.int 0), lkillM ps { m3 with frames := m3.frames - f.frame })
            else .error (.halt .stuck)
          else .ok (none, lkillM ps { m3 with frames := m3.frames - f.frame })
        | .ok (.ub u) => .error (.err (.ub u))
        | .ok .unseq => .error (.err .unseq)
        | .ok .oom => .error (.err .room)
        | .ok .clobbered => .error (.err .clobbered)
        | .ok (.ok _ _) | .ok (.jump (.goto _) _) => .error (.halt .stuck)
  else .error (.err .room)

/-- The meaning of the calls of the program `P` at the depth `d`
(`Justified`, §6.5.2.2p11), computed: a call runs the body of the function,
where the calls mean what they mean at the depth before. A meaning may make
any call fail, and has only the reasons `Err` for it: where the evaluator
stops, the call fails with the reason that `bad` gives. -/
def evalCalls (P : LProg) (bad : Halt → Err) (fuel : Nat) :
    Nat → String → List SV → Mem → Except Err (Option SV × Mem)
  | 0 => fun _ _ _ => .error (bad .fuel)
  | d + 1 => fun g vs m =>
    match P.funs g with
    | none => .error (bad .stuck)
    | some f =>
      match evalCall dm P (evalCalls P bad fuel d) fuel g f vs m with
      | .ok r => .ok r
      | .error (.err e) => .error e
      | .error (.halt h) => .error (bad h)

/-- What a call of `main` returns, from the memory `m` in which the objects
are initialized, as `LProg.Returns` says (§5.1.2.2.1, §5.1.2.2.3). -/
def evalMain (P : LProg) (bad : Halt → Err) (fuel d : Nat) (argv : Pointer) (m : Mem) :
    Except Why (SV × Mem) :=
  match P.funs "main" with
  | none => .error (.halt .stuck)
  | some f =>
    match f.params with
    | [] =>
      match evalCall dm P (evalCalls dm P bad fuel d) fuel "main" f [] m with
      | .ok (some v, m') => .ok (v, m')
      | .ok (none, _) => .error (.halt .stuck)
      | .error e => .error e
    | _ :: _ =>
      match evalCall dm P (evalCalls dm P bad fuel d) fuel "main" f [.int 0, .ptr argv]
          { m with frames := m.frames + P.startFrame } with
      | .ok (some v, m1) => .ok (v, { m1 with frames := m1.frames - P.startFrame })
      | .ok (none, _) => .error (.halt .stuck)
      | .error e => .error e

/-- What the program returns from `main` and the memory then, from the
memory `m0` with its objects at `ptrs`, as `LProg.RunsFrom` says
(§5.1.2p1): the objects are initialized, those that are `const` are
protected, and `main` is called. -/
def evalFrom (P : LProg) (bad : Halt → Err) (fuel d : Nat) (ptrs : String → Pointer) (m0 : Mem) :
    Except Why (SV × Mem) :=
  match linitObjs dm ptrs P.objs m0 with
  | .error e => .error (.err e)
  | .ok m1 => evalMain dm P bad fuel d (ptrs ".argv") (lprotect ptrs P.objs m1)

/-- **The evaluator of a program** (`LProg.RunsFrom`, §5.1.2.2.3), with the
reason where it gives no value. A call has no reason but those of `Err`, so
where the evaluator stops in a call the program fails with a stand-in for
it, `Err.room`; the program is then evaluated again with other stand-ins,
which shows whether the reason is a stand-in, and for what. -/
def evalProg (P : LProg) (fuel d : Nat) (ptrs : String → Pointer) (m0 : Mem) :
    Except Why (SV × Mem) :=
  match evalFrom dm P (fun _ => .room) fuel d ptrs m0 with
  | .error (.err .room) =>
    match evalFrom dm P (fun h => if h = .fuel then .unseq else .room) fuel d ptrs m0 with
    | .error (.err .unseq) => .error (.halt .fuel)
    | _ =>
      match evalFrom dm P (fun h => if h = .stuck then .unseq else .room) fuel d ptrs m0 with
      | .error (.err .unseq) => .error (.halt .stuck)
      | _ => .error (.err .room)
  | r => r

/-! ## Soundness: what the evaluator computes, the semantics has -/

variable {dm : DataModel}

/-- How a statement ends that ended with `r`, where `r` is no completion. -/
theorem LRes.failed_of {r : LRes} (h : ∀ o m, r = .ok o m → False) : r.failed = true := by
  cases r <;> first | rfl | exact (h _ _ rfl).elim

/-- The four functions of the evaluator, with the fuel `n`, give only what
the semantics has. -/
def EvalOk (dm : DataModel) (n : Nat) : Prop :=
  (∀ σ m s t r, evalX dm n σ m s t = .ok r → LExec dm σ m s t r) ∧
  (∀ σ m s t r, evalR dm n σ m s t = .ok r → LRun dm σ m s t r) ∧
  (∀ σ ps m items t r, evalI dm n σ ps m items t = .ok r → LItems dm σ ps m items t r) ∧
  (∀ σ ps m items t r, evalIR dm n σ ps m items t = .ok r → LItemsRun dm σ ps m items t r)

theorem evalX_step {n : Nat} (ih : EvalOk dm n) (σ : PEnv) (m : Mem) (s : Ast.Stmt) (t : Option Tgt)
    (r : LRes) (h : evalX dm (n + 1) σ m s t = .ok r) : LExec dm σ m s t r := by
  obtain ⟨ihX, ihR, -, ihIR⟩ := ih
  cases s with
  | expr e =>
    cases t <;> cases e <;> simp only [evalX] at h
    · cases h; exact .null
    · split at h <;> cases h
      · exact .expr ‹_›
      · exact .exprErr ‹_›
    · cases h
    · cases h
  | «break» => cases t <;> simp [evalX] at h; subst h; exact .brk
  | «continue» => cases t <;> simp [evalX] at h; subst h; exact .cont
  | goto l => cases t <;> simp [evalX] at h; subst h; exact .goto
  | «return» e =>
    cases t <;> cases e <;> simp only [evalX] at h
    · cases h; exact .ret
    · split at h <;> cases h
      · exact .retv ‹_›
      · exact .retvErr ‹_›
    · cases h
    · cases h
  | ifThen c b =>
    cases t <;> simp only [evalX] at h
    · split at h
      · cases h; exact .ifThenErr ‹_›
      · split at h
        · subst_vars; cases h; exact .ifThenF ‹_›
        · exact .ifThenT ‹_› ‹_› (ihR _ _ _ _ _ h)
    · split at h
      · exact .ifThenL ‹_› (ihR _ _ _ _ _ h)
      · cases h
  | ifElse c a b =>
    cases t <;> simp only [evalX] at h
    · split at h
      · cases h; exact .ifElseErr ‹_›
      · split at h
        · subst_vars; exact .ifElseF ‹_› (ihR _ _ _ _ _ h)
        · exact .ifElseT ‹_› ‹_› (ihR _ _ _ _ _ h)
    · split at h
      · exact .ifElseL1 ‹_› (ihR _ _ _ _ _ h)
      · exact .ifElseL2 (Bool.eq_false_iff.2 ‹_›) (ihR _ _ _ _ _ h)
  | «while» c b =>
    cases t <;> simp only [evalX] at h
    · split at h
      · cases h; exact .whileErr ‹_›
      · split at h
        · subst_vars; cases h; exact .whileF ‹_›
        · split at h
          · cases h
          · cases h; exact .whileBrk ‹_› ‹_› (ihR _ _ _ _ _ ‹_›)
          · rename_i hn he
            exact .whileNext ‹_› ‹_› (ihR _ _ _ _ _ he) hn (ihX _ _ _ _ _ h)
          · rename_i hn he
            cases h
            exact .whileBodyErr ‹_› ‹_› (ihR _ _ _ _ _ he) (LRes.failed_of fun o m e => hn o m (by rw [e]))
    · split at h
      · cases h
      · cases h; exact .whileLBrk (ihR _ _ _ _ _ ‹_›)
      · rename_i hn he
        exact .whileLNext (ihR _ _ _ _ _ he) hn (ihX _ _ _ _ _ h)
      · rename_i hn he
        cases h
        exact .whileLErr (ihR _ _ _ _ _ he) (LRes.failed_of fun o m e => hn o m (by rw [e]))
  | doWhile b c =>
    simp only [evalX] at h
    split at h
    · cases h
    · cases h
      cases t with
      | none => exact .doBrk (ihR _ _ _ _ _ ‹_›)
      | some t => exact .doLBrk (ihR _ _ _ _ _ ‹_›)
    · rename_i hn he
      have hb := ihR _ _ _ _ _ he
      split at h
      · cases h
        cases t with
        | none => exact .doCondErr hb hn ‹_›
        | some t => exact .doLCondErr hb hn ‹_›
      · split at h
        · subst_vars
          cases h
          cases t with
          | none => exact .doF hb hn ‹_›
          | some t => exact .doLF hb hn ‹_›
        · cases t with
          | none => exact .doNext hb hn ‹_› ‹_› (ihX _ _ _ _ _ h)
          | some t => exact .doLNext hb hn ‹_› ‹_› (ihX _ _ _ _ _ h)
    · rename_i hn he
      cases h
      cases t with
      | none => exact .doBodyErr (ihR _ _ _ _ _ he) (LRes.failed_of fun o m e => hn o m (by rw [e]))
      | some t => exact .doLErr (ihR _ _ _ _ _ he) (LRes.failed_of fun o m e => hn o m (by rw [e]))
  | «for» i c st b =>
    cases i with
    | some i =>
      cases t <;> simp only [evalX] at h
      · split at h
        · exact .forInit ‹_› (ihX _ _ _ _ _ h)
        · cases h; exact .forInitErr ‹_›
      · exact .forInitL (ihX _ _ _ _ _ h)
    | none =>
      cases t <;> simp only [evalX] at h
      · split at h
        · cases h; exact .forCondErr ‹_›
        · split at h
          · subst_vars; cases h; exact .forF ‹_›
          · split at h
            · cases h
            · cases h; exact .forBrk ‹_› ‹_› (ihR _ _ _ _ _ ‹_›)
            · rename_i hn he
              split at h
              · cases h; exact .forStepErr ‹_› ‹_› (ihR _ _ _ _ _ he) hn ‹_›
              · exact .forNext ‹_› ‹_› (ihR _ _ _ _ _ he) hn ‹_› (ihX _ _ _ _ _ h)
            · rename_i hn he
              cases h
              exact .forBodyErr ‹_› ‹_› (ihR _ _ _ _ _ he)
                (LRes.failed_of fun o m e => hn o m (by rw [e]))
      · split at h
        · cases h
        · cases h; exact .forLBrk (ihR _ _ _ _ _ ‹_›)
        · rename_i hn he
          split at h
          · cases h; exact .forLStepErr (ihR _ _ _ _ _ he) hn ‹_›
          · exact .forLNext (ihR _ _ _ _ _ he) hn ‹_› (ihX _ _ _ _ _ h)
        · rename_i hn he
          cases h
          exact .forLErr (ihR _ _ _ _ _ he) (LRes.failed_of fun o m e => hn o m (by rw [e]))
  | compound items =>
    simp only [evalX] at h
    split at h
    · cases h; exact .blockOom ‹_›
    · split at h
      · cases h
      · cases h
        cases t with
        | none => exact .block ‹_› (ihIR _ _ _ _ _ _ ‹_›)
        | some t => exact .blockL ‹_› (ihIR _ _ _ _ _ _ ‹_›)
  | forDecl d c st b =>
    simp only [evalX] at h
    exact .forDecl (ihX _ _ _ _ _ h)
  | labeled l b =>
    cases t <;> simp only [evalX] at h
    · exact .labeled (ihR _ _ _ _ _ h)
    · split at h
      · subst_vars; exact .labeledHit (ihR _ _ _ _ _ h)
      · exact .labeledL ‹_› (ihR _ _ _ _ _ h)
  | case e b =>
    cases t <;> simp only [evalX] at h
    · exact .case (ihR _ _ _ _ _ h)
    · split at h
      · exact .caseHit ‹_› (ihR _ _ _ _ _ h)
      · exact .caseL (Bool.eq_false_iff.2 ‹_›) (ihR _ _ _ _ _ h)
  | default b =>
    cases t <;> simp only [evalX] at h
    · exact .default (ihR _ _ _ _ _ h)
    · split at h
      · subst_vars; exact .defaultHit (ihR _ _ _ _ _ h)
      · exact .defaultL ‹_› (ihR _ _ _ _ _ h)
  | switch c b =>
    cases t with
    | none =>
      simp only [evalX] at h
      split at h
      · cases h; exact .switchErr ‹_›
      · split at h
        · cases h
        · split at h
          · split at h
            · cases h
            · cases h; exact .switchCase ‹_› ‹_› ‹_› (ihR _ _ _ _ _ ‹_›)
          · have h1 := Bool.eq_false_iff.2 ‹¬ _›
            split at h
            · split at h
              · cases h
              · cases h; exact .switchDflt ‹_› ‹_› h1 ‹_› (ihR _ _ _ _ _ ‹_›)
            · cases h; exact .switchNone ‹_› ‹_› h1 (Bool.eq_false_iff.2 ‹_›)
    | some t =>
      cases t with
      | named l =>
        simp only [evalX] at h
        split at h
        · cases h
        · cases h; exact .switchL (ihR _ _ _ _ _ ‹_›)
      | _ => simp [evalX] at h

theorem evalR_step {n : Nat} (ih : EvalOk dm n) (σ : PEnv) (m : Mem) (s : Ast.Stmt) (t : Option Tgt)
    (r : LRes) (h : evalR dm (n + 1) σ m s t = .ok r) : LRun dm σ m s t r := by
  obtain ⟨ihX, ihR, -, -⟩ := ih
  simp only [evalR] at h
  split at h
  · rename_i l m' he
    split at h
    · exact .run (ihX _ _ _ _ _ he) (.again ‹_› (ihR _ _ _ _ _ h))
    · cases h
      exact .run (ihX _ _ _ _ _ he) (.pass fun _ _ e => by cases e; exact Bool.eq_false_iff.2 ‹_›)
  · rename_i hn
    exact .run (ihX _ _ _ _ _ h) (.pass fun l m e => (hn l m (by rw [h, e])).elim)

theorem evalI_step {n : Nat} (ih : EvalOk dm n) (σ : PEnv) (ps : List Pointer) (m : Mem)
    (items : List Ast.BlockItem) (t : Option Tgt) (r : LRes)
    (h : evalI dm (n + 1) σ ps m items t = .ok r) : LItems dm σ ps m items t r := by
  obtain ⟨-, ihR, ihI, ihIR⟩ := ih
  cases items with
  | nil =>
    simp only [evalI] at h
    split at h
    · cases h; exact .nil
    · cases h
  | cons it rest =>
    cases it with
    | stmt l s =>
      cases t <;> simp only [evalI] at h
      · split at h
        · exact .next (ihR _ _ _ _ _ ‹_›) (ihIR _ _ _ _ _ _ h)
        · rename_i hn
          exact .stop (ihR _ _ _ _ _ h) fun m' e => hn m' (by rw [h, e])
      · split at h
        · split at h
          · exact .nextL ‹_› (ihR _ _ _ _ _ ‹_›) (ihIR _ _ _ _ _ _ h)
          · rename_i hn
            exact .stopL ‹_› (ihR _ _ _ _ _ h) fun m' e => hn m' (by rw [h, e])
        · exact .skipL (Bool.eq_false_iff.2 ‹_›) (ihIR _ _ _ _ _ _ h)
    | decl l d =>
      simp only [evalI] at h
      split at h
      · rename_i x ty c i hd
        cases ps with
        | nil => cases h
        | cons p ps =>
          cases t with
          | some tg => exact .declL hd (ihIR _ _ _ _ _ _ h)
          | none =>
            cases i with
            | none =>
              dsimp only at h
              split at h
              · cases h; exact .declErr hd ‹_›
              · exact .decl hd ‹_› (ihIR _ _ _ _ _ _ h)
            | some i =>
              dsimp only at h
              split at h
              · cases h; exact .declIErr hd ‹_›
              · exact .declI hd ‹_› (ihIR _ _ _ _ _ _ h)
      · split at h
        · exact .fwd (ihIR _ _ _ _ _ _ h)
        · split at h
          · exact .tagDef ‹_› (ihI _ _ _ _ _ _ h)
          · cases h
        · split at h
          · exact .enumD ‹_› (ihIR _ _ _ _ _ _ h)
          · cases h
        · exact .assertD (ihIR _ _ _ _ _ _ h)
        · split at h
          · exact .tdefD ‹_› (ihIR _ _ _ _ _ _ h)
          · split at h
            · exact .statD ‹_› (ihIR _ _ _ _ _ _ h)
            · split at h
              · exact .extD ‹_› (ihIR _ _ _ _ _ _ h)
              · split at h
                · exact .alignD ‹_› (ihI _ _ _ _ _ _ h)
                · cases h

theorem evalIR_step {n : Nat} (ih : EvalOk dm n) (σ : PEnv) (ps : List Pointer) (m : Mem)
    (items : List Ast.BlockItem) (t : Option Tgt) (r : LRes)
    (h : evalIR dm (n + 1) σ ps m items t = .ok r) : LItemsRun dm σ ps m items t r := by
  obtain ⟨-, -, ihI, ihIR⟩ := ih
  simp only [evalIR] at h
  split at h
  · rename_i l m' he
    split at h
    · exact .run (ihI _ _ _ _ _ _ he) (.again ‹_› (ihIR _ _ _ _ _ _ h))
    · cases h
      exact .run (ihI _ _ _ _ _ _ he) (.pass fun _ _ e => by cases e; exact Bool.eq_false_iff.2 ‹_›)
  · rename_i hn
    exact .run (ihI _ _ _ _ _ _ h) (.pass fun l m e => (hn l m (by rw [h, e])).elim)

theorem evalOk : ∀ n, EvalOk dm n
  | 0 => ⟨fun _ _ _ _ _ h => by simp [evalX] at h, fun _ _ _ _ _ h => by simp [evalR] at h,
      fun _ _ _ _ _ _ h => by simp [evalI] at h, fun _ _ _ _ _ _ h => by simp [evalIR] at h⟩
  | n + 1 => ⟨evalX_step (evalOk n), evalR_step (evalOk n), evalI_step (evalOk n),
      evalIR_step (evalOk n)⟩

/-- **The evaluator of statements is sound** (§6.8): where it says how the
execution of a statement ends, the semantics has an execution that ends so,
for any meaning of the calls in it. -/
theorem evalR_sound {fuel : Nat} {σ : PEnv} {m : Mem} {s : Ast.Stmt} {t : Option Tgt} {r : LRes}
    (h : evalR dm fuel σ m s t = .ok r) : LRun dm σ m s t r := (evalOk fuel).2.1 _ _ _ _ _ h

/-- Where the evaluator says what a call returns, the semantics has it
(`LCall`, §6.9.1). -/
theorem evalCall_sound {P : LProg} {call : String → List SV → Mem → Except Err (Option SV × Mem)}
    {fuel : Nat} {g : String} {f : LFun} {vs : List SV} {m m' : Mem} {v : Option SV}
    (h : evalCall dm P call fuel g f vs m = .ok (v, m')) : LCall dm P call g f vs m v m' := by
  unfold evalCall at h
  split at h
  case isFalse => cases h
  refine ⟨‹_›, ?_⟩
  split at h
  · cases h
  rename_i m1 ps ha
  split at h
  · cases h
  rename_i m2 hs
  split at h
  · cases h
  · rename_i t w m3 he
    split at h
    · rename_i hc
      obtain ⟨h1, rfl⟩ := hc
      cases h
      exact ⟨m1, ps, m2, m3, ha, hs, .inl ⟨w, rfl, h1, evalR_sound he⟩, rfl⟩
    · cases h
  · rename_i m3 he
    split at h
    · cases h
      exact ⟨m1, ps, m2, m3, ha, hs, .inr (.inl ⟨rfl, ‹_›, evalR_sound he⟩), rfl⟩
    · cases h
  · rename_i m3 he
    split at h
    · rename_i hg
      split at h
      · cases h
        exact ⟨m1, ps, m2, m3, ha, hs, .inr (.inr ⟨by simpa only [hg, ite_true, and_true] using ‹_›, evalR_sound he⟩), rfl⟩
      · cases h
    · rename_i hg
      cases h
      exact ⟨m1, ps, m2, m3, ha, hs, .inr (.inr ⟨by simp only [hg, ite_false], evalR_sound he⟩), rfl⟩
  all_goals cases h

/-- **The evaluator gives a meaning of the calls of a program** at each depth
(`Justified`, §6.5.2.2p11): a call returns only what the body of the
function returns. -/
theorem evalCalls_justified (P : LProg) (bad : Halt → Err) (fuel : Nat) :
    ∀ d, Justified dm P d (evalCalls dm P bad fuel d)
  | 0 => fun _ _ _ _ h => by simp [evalCalls] at h
  | d + 1 => ⟨_, evalCalls_justified P bad fuel d, fun g vs m v m' h => by
      simp only [evalCalls] at h
      split at h
      · cases h
      · rename_i f hf
        split at h
        · cases h; exact ⟨f, hf, evalCall_sound ‹_›⟩
        · cases h
        · cases h⟩

/-- **The evaluator of `main` is sound**: the value and the memory it gives
are those that the program returns (`LProg.Returns`, §5.1.2.2.3). -/
theorem evalMain_sound {P : LProg} {bad : Halt → Err} {fuel d : Nat} {argv : Pointer} {m m' : Mem}
    {v : SV} (h : evalMain dm P bad fuel d argv m = .ok (v, m')) : P.Returns dm argv m v m' := by
  unfold evalMain at h
  split at h
  · cases h
  rename_i f hf
  refine ⟨d, _, f, evalCalls_justified P bad fuel d, hf, ?_⟩
  split at h
  · rename_i hp
    split at h <;> cases h
    rw [hp]
    exact evalCall_sound ‹_›
  · rename_i hp
    split at h <;> cases h
    rw [hp]
    exact ⟨_, evalCall_sound ‹_›, rfl⟩

/-- `evalProg_sound`, for one evaluation. -/
theorem evalFrom_sound {P : LProg} {bad : Halt → Err} {fuel d : Nat} {ptrs : String → Pointer}
    {m0 m' : Mem} {v : SV} (h : evalFrom dm P bad fuel d ptrs m0 = .ok (v, m')) :
    P.RunsFrom dm ptrs m0 v m' := by
  unfold evalFrom at h
  split at h
  · cases h
  · exact ⟨_, ‹_›, evalMain_sound h⟩

theorem evalFrom_of_evalProg {P : LProg} {fuel d : Nat} {ptrs : String → Pointer} {m0 : Mem}
    {r : SV × Mem} (h : evalProg dm P fuel d ptrs m0 = .ok r) :
    evalFrom dm P (fun _ => .room) fuel d ptrs m0 = .ok r := by
  unfold evalProg at h
  split at h
  · split at h
    · cases h
    · split at h <;> cases h
  · exact h

/-- **The evaluator of a program is sound**: where it gives the value `v` and
the memory `m'`, the program, from the memory `m0`, returns `v` from `main`
with the memory `m'` in the surface semantics (`LProg.RunsFrom`,
§5.1.2.2.3), the relation that the end-to-end theorems suppose. -/
theorem evalProg_sound {P : LProg} {fuel d : Nat} {ptrs : String → Pointer} {m0 m' : Mem} {v : SV}
    (h : evalProg dm P fuel d ptrs m0 = .ok (v, m')) : P.RunsFrom dm ptrs m0 v m' :=
  evalFrom_sound (evalFrom_of_evalProg h)

end safecc.Front.Sem
