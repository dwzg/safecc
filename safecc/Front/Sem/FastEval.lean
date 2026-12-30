-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Written by scripts/gen-fast.py. Do not edit.
import safecc.Front.Sem.FastExpr

/-!
# The evaluator on a fast memory

`safecc.Front.Sem.Eval`, word for word, on an `FMem`, as
`safecc.Front.Sem.FastExpr` has the expressions. `safecc.Front.Sem.FastEq`
proves that `Fast.evalProg` gives what `evalProg` gives.
-/

namespace safecc.Front.Sem.Fast

open safecc.C

variable (dm : DataModel)

/-- `LRes`, with an `FMem`. -/
inductive Res where
  | ok (o : Out) (m : FMem)
  | jump (j : Jump) (m : FMem)
  | ub (u : UB)
  | unseq
  | oom
  | clobbered

/-- `Sem.lofErr`, for `Res`. -/
def lofErr : Err → Res
  | .ub u => .ub u
  | .unseq => .unseq
  | .room => .oom
  | .clobbered => .clobbered

/-- `Sem.brkN`, for `Res`. -/
def brkN : Res → Res
  | .ok .brk m => .ok .normal m
  | r => r

/-- `Sem.lalloc`, on an `FMem`. -/
def lalloc (E : TypeEnv) : FMem → List CType → Option (FMem × List Pointer)
  | m, [] => some (m, [])
  | m, t :: ts =>
    match sizeAlign dm E t with
    | some (sz, a) =>
      match m.alloc sz a (Interp.readable t sz) with
      | some (m', id, base) => (lalloc E m' ts).map fun r => (r.1, ⟨.alloc id, base⟩ :: r.2)
      | none => none
    | none => none

/-- `Sem.lkillM`, on an `FMem`. -/
def lkillM (ps : List Pointer) (m : FMem) : FMem :=
  ps.foldr (fun p m => match p.prov with
    | .alloc id => m.kill id
    | .empty => m) m

/-- `Sem.lkill`, for `Res`. -/
def lkill (ps : List Pointer) : Res → Res
  | .ok o m => .ok o (lkillM ps m)
  | .jump j m => .jump j (lkillM ps m)
  | r => r

/-- `Sem.protectAt`, on an `FMem`. -/
def protectAt (p : Pointer) (m : FMem) : FMem :=
  match p.prov with
  | .alloc id => m.protect id
  | .empty => m

/-- `Sem.lprotect`, on an `FMem`. -/
def lprotect (ptrs : String → Pointer) (objs : List LObj) (m : FMem) : FMem :=
  objs.foldl (fun m o => if o.const then protectAt (ptrs o.name) m else m) m

/-- No call returns: what a call in the initializer of an object with static
storage duration means (`PEnv.call`), of which there is none (§6.7.9p4). -/
def nocall : String → List SV → FMem → Except Err (Option SV × FMem) := fun _ _ _ => .error .unseq

section
variable (fstF : FStore) (callF : String → List SV → FMem → Except Err (Option SV × FMem))

mutual
/-- `Sem.evalX`, on an `FMem`. -/
def evalX : Nat → PEnv → FMem → Ast.Stmt → Option Tgt → Except Halt Res
  | 0, _, _, _, _ => .error .fuel
  | n + 1, σ, m, s, t =>
    match s with
    | .expr e =>
      match t, e with
      | some _, _ => .error .stuck
      | none, none => .ok (.ok .normal m)
      | none, some e =>
        match peff dm σ fstF callF m e with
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
        match ptrConvRun dm (σ.fpAt dm e) (fstF.fpAt dm e) σ.ret (qty dm σ e) (fun m => qval dm σ fstF callF m e) m with
        | .ok (v, m', _) => .ok (.jump (.ret (some (σ.ret, retConv dm σ.ret v))) m')
        | .error x => .ok (lofErr x)
    | .ifThen c b =>
      match t with
      | some t => if hasL dm σ t b then evalR n σ m b (some t) else .error .stuck
      | none =>
        match pcval dm σ fstF callF m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) => if x = 0 then .ok (.ok .normal m1) else evalR n σ m1 b none
    | .ifElse c a b =>
      match t with
      | some t =>
        if hasL dm σ t a then evalR n σ m a (some t) else evalR n (tagsS dm σ a) m b (some t)
      | none =>
        match pcval dm σ fstF callF m c with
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
        match pcval dm σ fstF callF m c with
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
        match pcval dm (tagsS dm σ b) fstF callF m' c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) => if x = 0 then .ok (.ok .normal m1) else evalX n σ m1 (.doWhile b c) none
      | .ok r => .ok r
    | .for (some i) c st b =>
      match t with
      | some t => evalX n σ m (.for none c st b) (some t)
      | none =>
        match peff dm σ fstF callF m i with
        | .ok m1 => evalX n σ m1 (.for none c st b) none
        | .error x => .ok (lofErr x)
    | .for none c st b =>
      match t with
      | some t =>
        match evalR n σ m b (some t) with
        | .error h => .error h
        | .ok (.ok .brk m') => .ok (.ok .normal m')
        | .ok (.ok _ m') =>
          match stepv (peff dm σ fstF callF) m' st with
          | .error y => .ok (lofErr y)
          | .ok m'' => evalX n σ m'' (.for none c st b) none
        | .ok r => .ok r
      | none =>
        match condv (pcval dm σ fstF callF) m c with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) =>
          if x = 0 then .ok (.ok .normal m1)
          else
            match evalR n σ m1 b none with
            | .error h => .error h
            | .ok (.ok .brk m') => .ok (.ok .normal m')
            | .ok (.ok _ m') =>
              match stepv (peff dm σ fstF callF) m' st with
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
        match pcval dm σ fstF callF m c with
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

/-- `Sem.evalR`, on an `FMem`. -/
def evalR : Nat → PEnv → FMem → Ast.Stmt → Option Tgt → Except Halt Res
  | 0, _, _, _, _ => .error .fuel
  | n + 1, σ, m, s, t =>
    match evalX n σ m s t with
    | .ok (.jump (.goto l) m') =>
      if hasL dm σ (.named l) s then evalR n σ m' s (some (.named l)) else .ok (.jump (.goto l) m')
    | r => r

/-- `Sem.evalI`, on an `FMem`. -/
def evalI : Nat → PEnv → List Pointer → FMem → List Ast.BlockItem → Option Tgt → Except Halt Res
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
              match lundefB dm (σ.bind x (.obj ty c p)) fstF m p ty with
              | .error u => .ok (lofErr u)
              | .ok m1 => evalIR n (σ.bind x (.obj ty c p)) ps m1 rest none
            | some i =>
              match linitD dm (σ.bind x (.obj ty c p)) fstF callF m x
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

/-- `Sem.evalIR`, on an `FMem`. -/
def evalIR : Nat → PEnv → List Pointer → FMem → List Ast.BlockItem → Option Tgt → Except Halt Res
  | 0, _, _, _, _, _ => .error .fuel
  | n + 1, σ, ps, m, items, t =>
    match evalI n σ ps m items t with
    | .ok (.jump (.goto l) m') =>
      if hasLI dm σ (.named l) items then evalIR n σ ps m' items (some (.named l))
      else .ok (.jump (.goto l) m')
    | r => r
end
end

variable (fstF : FStore)

/-- `Sem.evalCall`, on an `FMem`. -/
def evalCall (P : LProg) (call : String → List SV → Mem → Except Err (Option SV × Mem))
    (callF : String → List SV → FMem → Except Err (Option SV × FMem)) (fuel : Nat)
    (g : String) (f : LFun) (vs : List SV) (m : FMem) : Except Why (Option SV × FMem) :=
  if m.frames + f.frame ≤ P.room then
    match lalloc dm f.σ.tags (m.withFrames (m.frames + f.frame)) (f.params.map (·.2)) with
    | none => .error (.err .room)
    | some (m1, ps) =>
      match lstores dm f.σ (f.params.map (·.2)) ps vs m1 with
      | .error u => .error (.err (.ub u))
      | .ok m2 =>
        match evalR dm fstF callF fuel (f.env P.sigs call ps P.fst P.pf) m2 (.compound f.body) none with
        | .error h => .error (.halt h)
        | .ok (.jump (.ret (some (t, w))) m3) =>
          if f.ret ≠ .void ∧ t = f.ret then
            .ok (some w, lkillM ps (m3.withFrames (m3.frames - f.frame)))
          else .error (.halt .stuck)
        | .ok (.jump (.ret none) m3) =>
          if f.ret = .void then .ok (none, lkillM ps (m3.withFrames (m3.frames - f.frame)))
          else .error (.halt .stuck)
        | .ok (.ok .normal m3) =>
          if g = "main" then
            if f.ret = .int .int then
              .ok (some (.int 0), lkillM ps (m3.withFrames (m3.frames - f.frame)))
            else .error (.halt .stuck)
          else .ok (none, lkillM ps (m3.withFrames (m3.frames - f.frame)))
        | .ok (.ub u) => .error (.err (.ub u))
        | .ok .unseq => .error (.err .unseq)
        | .ok .oom => .error (.err .room)
        | .ok .clobbered => .error (.err .clobbered)
        | .ok (.ok _ _) | .ok (.jump (.goto _) _) => .error (.halt .stuck)
  else .error (.err .room)

/-- `Sem.evalCalls`, on an `FMem`. -/
def evalCalls (P : LProg) (bad : Halt → Err) (fuel : Nat) :
    Nat → String → List SV → FMem → Except Err (Option SV × FMem)
  | 0 => fun _ _ _ => .error (bad .fuel)
  | d + 1 => fun g vs m =>
    match P.funs g with
    | none => .error (bad .stuck)
    | some f =>
      match evalCall dm fstF P (Sem.evalCalls dm P bad fuel d) (evalCalls P bad fuel d) fuel g f vs m with
      | .ok r => .ok r
      | .error (.err e) => .error e
      | .error (.halt h) => .error (bad h)

/-- `Sem.evalMain`, on an `FMem`. -/
def evalMain (P : LProg) (bad : Halt → Err) (fuel d : Nat) (argv : Pointer) (m : FMem) :
    Except Why (SV × FMem) :=
  match P.funs "main" with
  | none => .error (.halt .stuck)
  | some f =>
    match f.params with
    | [] =>
      match evalCall dm fstF P (Sem.evalCalls dm P bad fuel d) (evalCalls dm fstF P bad fuel d) fuel "main" f [] m with
      | .ok (some v, m') => .ok (v, m')
      | .ok (none, _) => .error (.halt .stuck)
      | .error e => .error e
    | _ :: _ =>
      match evalCall dm fstF P (Sem.evalCalls dm P bad fuel d) (evalCalls dm fstF P bad fuel d) fuel "main" f [.int 0, .ptr argv]
          (m.withFrames (m.frames + P.startFrame)) with
      | .ok (some v, m1) => .ok (v, (m1.withFrames (m1.frames - P.startFrame)))
      | .ok (none, _) => .error (.halt .stuck)
      | .error e => .error e

/-- `Sem.evalFrom`, on an `FMem`. -/
def evalFrom (P : LProg) (bad : Halt → Err) (fuel d : Nat) (ptrs : String → Pointer) (m0 : FMem) :
    Except Why (SV × FMem) :=
  match linitObjs dm .no nocall ptrs P.objs m0 with
  | .error e => .error (.err e)
  | .ok m1 => evalMain dm fstF P bad fuel d (ptrs ".argv") (lprotect ptrs P.objs m1)

/-- `Sem.evalProg`, on an `FMem`. -/
def evalProg (P : LProg) (fuel d : Nat) (ptrs : String → Pointer) (m0 : FMem) :
    Except Why (SV × FMem) :=
  match evalFrom dm fstF P (fun _ => .room) fuel d ptrs m0 with
  | .error (.err .room) =>
    match evalFrom dm fstF P (fun h => if h = .fuel then .unseq else .room) fuel d ptrs m0 with
    | .error (.err .unseq) => .error (.halt .fuel)
    | _ =>
      match evalFrom dm fstF P (fun h => if h = .stuck then .unseq else .room) fuel d ptrs m0 with
      | .error (.err .unseq) => .error (.halt .stuck)
      | _ => .error (.err .room)
  | r => r

end safecc.Front.Sem.Fast
