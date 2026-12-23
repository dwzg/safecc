-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Source
import safecc.Compiler.Flatten

/-!
# Pass 1 is correct: a forward simulation

The C machine (`cLTS`) is simulated by the flat machine (`Flat.lts`) running
the flattened program, in the sense of `FwdSim`.

## The invariant

A C state is related to a flat state with the same memory, and

* a C expression being evaluated at depth `d` corresponds to its
  translation at depth `d` (`Flatten.trRv d e`);
* a value the C machine returns to a frame is in temporary `d` of the flat
  machine;
* each C continuation frame corresponds to zero or one flat frames, and
  the values C frames hold (the left operand of a binary operator, an
  lvalue's address, …) are in the flat temporaries below `d`
  (`MatchE`, `MatchA`, `MatchS`, `MatchC`).

Writing temporary `d` or above therefore never breaks the invariant of the
frames waiting for depth `d` (`MatchE.mono`): this is why the translation
allocates temporaries by depth.

A few C steps have no flat counterpart (entering `*e` or `&e`, dropping an
expression statement's value, collecting an argument); a measure on C
states decreases on them.
-/

namespace safecc.Compiler.FlattenProof

open safecc.C
open safecc.C.Interp
open Flatten
open Flat (Temp Temps Code Instr)

/-! ## Actions -/

theorem Act_bind_apply {α β : Type} (x : Act α) (d : α → Act β) (m : Mem) :
    (x >>= d) m =
      (match x m with
       | .ok (a, m') => d a m'
       | .error f => .error f) := by
  show (do let (a, m') ← x m; d a m') = _
  cases x m <;> rfl

theorem bind_ok {α β : Type} {x : Act α} {f : α → Act β} {m m' : Mem} {b : β}
    (h : (x >>= f) m = .ok (b, m')) : ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m') := by
  rw [Act_bind_apply] at h
  revert h
  cases x m with
  | error e => intro h; cases h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem bind_ok_of {α β : Type} {x : Act α} {f : α → Act β} {m m1 m' : Mem} {a : α} {b : β}
    (h1 : x m = .ok (a, m1)) (h2 : f a m1 = .ok (b, m')) : (x >>= f) m = .ok (b, m') := by
  rw [Act_bind_apply, h1]; exact h2

theorem pure_ok {α : Type} {a b : α} {m m' : Mem} (h : (pure a : Act α) m = .ok (b, m')) :
    a = b ∧ m = m' := by
  cases h; exact ⟨rfl, rfl⟩

theorem asInt_ok {v : Value} {a : Int} {m m' : Mem} (h : asInt v m = .ok (a, m')) :
    (∃ k, v = .int k a) ∧ m = m' := by
  cases v with
  | int k x => cases h; exact ⟨⟨k, rfl⟩, rfl⟩
  | _ => cases h

theorem asIntOf_ok {k : IntKind} {v : Value} {a : Int} {m m' : Mem}
    (h : asIntOf k v m = .ok (a, m')) : v = .int k a ∧ m = m' := by
  cases v with
  | int k' x =>
    by_cases hk : k' = k
    · subst hk; simp only [asIntOf_self] at h; cases h; exact ⟨rfl, rfl⟩
    · simp [asIntOf, hk, stuck, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
      cases h
  | _ => cases h

theorem asPtr_ok {v : Value} {p : Pointer} {m m' : Mem} (h : asPtr v m = .ok (p, m')) :
    v = .ptr p ∧ m = m' := by
  cases v with
  | ptr q => cases h; exact ⟨rfl, rfl⟩
  | _ => cases h

/-! ## Contexts -/

/-- The context of the flattened program: that of the C program with
translated functions. -/
def mapCtx (ctx : Ctx safecc.C.Stmt) : Ctx Flat.Stmt :=
  { ctx with funcs := ctx.funcs.map fun (id, f) => (id, trFun f) }

section
variable (ctx : Ctx safecc.C.Stmt)

/-! The primitive actions that do not look up functions do not depend on
the function bodies. -/

@[simp] theorem constVal_map : constVal (mapCtx ctx) = constVal ctx := rfl
@[simp] theorem lookupVar_map : lookupVar (mapCtx ctx) = lookupVar ctx := rfl
@[simp] theorem funcVal_map : funcVal (mapCtx ctx) = funcVal ctx := rfl
@[simp] theorem memberPtr_map : memberPtr (mapCtx ctx) = memberPtr ctx := rfl
@[simp] theorem loadVal_map : loadVal (mapCtx ctx) = loadVal ctx := rfl
@[simp] theorem unopVal_map : unopVal (mapCtx ctx) = unopVal ctx := rfl
@[simp] theorem castVal_map : castVal (mapCtx ctx) = castVal ctx := rfl
@[simp] theorem binopVal_map : binopVal (mapCtx ctx) = binopVal ctx := rfl
@[simp] theorem ptrAddVal_map : ptrAddVal (mapCtx ctx) = ptrAddVal ctx := rfl
@[simp] theorem ptrDiffVal_map : ptrDiffVal (mapCtx ctx) = ptrDiffVal ctx := rfl
@[simp] theorem assignVal_map : assignVal (mapCtx ctx) = assignVal ctx := rfl
@[simp] theorem loadInt_map : Interp.loadInt (mapCtx ctx) = Interp.loadInt ctx := rfl
@[simp] theorem loadPtr_map : Interp.loadPtr (mapCtx ctx) = Interp.loadPtr ctx := rfl
@[simp] theorem assignOpVal_map : assignOpVal (mapCtx ctx) = assignOpVal ctx := rfl
@[simp] theorem ptrAssignAddVal_map : ptrAssignAddVal (mapCtx ctx) = ptrAssignAddVal ctx := rfl
@[simp] theorem volatileLoad_map : volatileLoad (mapCtx ctx) = volatileLoad ctx := rfl
@[simp] theorem volatileStore_map : volatileStore (mapCtx ctx) = volatileStore ctx := rfl
@[simp] theorem allocObjects_map : allocObjects (mapCtx ctx) = allocObjects ctx := rfl
@[simp] theorem uninitVar_map : uninitVar (mapCtx ctx) = uninitVar ctx := rfl

theorem leaveFun_map (fd : FunDef) : leaveFun (mapCtx ctx) (trFun fd) = leaveFun ctx fd := rfl

theorem lookup_map_trFun (l : List (AllocId × FunDef)) (id : AllocId) :
    (l.map fun (i, f) => (i, trFun f)).lookup id = (l.lookup id).map trFun := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i, f⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    cases h : id == i <;> simp [ih]

theorem lookupFun_map {p : Pointer} {m m' : Mem} {fd : FunDef}
    (h : lookupFun ctx p m = .ok (fd, m')) : lookupFun (mapCtx ctx) p m = .ok (trFun fd, m') := by
  unfold lookupFun at h ⊢
  cases hp : p.prov with
  | empty => simp [hp] at h; cases h
  | alloc id =>
    simp only [hp] at h ⊢
    simp only [mapCtx, lookup_map_trFun]
    cases hf : ctx.funcs.lookup id <;> cases ha : m.allocs[id]? <;>
      simp [hf, ha, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h ⊢
    all_goals (split at h <;> simp_all)
    · obtain ⟨u, m1, h1, h2⟩ := bind_ok (x := pushFrame ctx _) h
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      exact bind_ok_of (x := pushFrame ctx _) h1 rfl
    · cases h

theorem enterFun_map {fty : CType} {fv : Value} {vs : List Value} {m m' : Mem}
    {r : FunDef × Env × List AllocId} (h : enterFun ctx fty fv vs m = .ok (r, m')) :
    enterFun (mapCtx ctx) fty fv vs m = .ok ((trFun r.1, r.2.1, r.2.2), m') := by
  unfold enterFun at h ⊢
  obtain ⟨p, m1, h1, h⟩ := bind_ok h
  obtain ⟨fd, m2, h2, h⟩ := bind_ok h
  obtain ⟨r', m3, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact bind_ok_of h1 (bind_ok_of (lookupFun_map ctx h2) (bind_ok_of h3 rfl))

end

/-! ## Labels -/

theorem hasLabel_trStmt (l : Label) (s : safecc.C.Stmt) :
    (trStmt s).hasLabel l = s.hasLabel l := by
  induction s with
  | labeled l' s ih => simp [trStmt, Flat.Stmt.hasLabel, safecc.C.Stmt.hasLabel, ih]
  | seq s1 s2 ih1 ih2 | ite _ s1 s2 ih1 ih2 =>
    simp [trStmt, Flat.Stmt.hasLabel, safecc.C.Stmt.hasLabel, ih1, ih2]
  | «while» _ b ih | doWhile b _ ih | «for» _ _ b ih | block _ b ih =>
    simp [trStmt, Flat.Stmt.hasLabel, safecc.C.Stmt.hasLabel, ih]
  | switch _ _ b ih => cases l <;> simp [trStmt, Flat.Stmt.hasLabel, safecc.C.Stmt.hasLabel, ih]
  | _ => rfl

theorem catches_trStmt (s : safecc.C.Stmt) (l : Ident) : (trStmt s).catches l = s.catches l := by
  cases s <;> simp [trStmt, Flat.Stmt.catches, safecc.C.Stmt.catches, ← hasLabel_trStmt] <;> rfl

theorem caseLabels_trStmt (s : safecc.C.Stmt) : (trStmt s).caseLabels = s.caseLabels := by
  induction s with
  | labeled l' s ih => cases l' <;> simp [trStmt, Flat.Stmt.caseLabels, safecc.C.Stmt.caseLabels, ih]
  | seq s1 s2 ih1 ih2 | ite _ s1 s2 ih1 ih2 =>
    simp [trStmt, Flat.Stmt.caseLabels, safecc.C.Stmt.caseLabels, ih1, ih2]
  | «while» _ b ih | doWhile b _ ih | «for» _ _ b ih | block _ b ih =>
    simp [trStmt, Flat.Stmt.caseLabels, safecc.C.Stmt.caseLabels, ih]
  | _ => rfl

theorem switchTarget_trStmt (dm : safecc.C.DataModel) (body : safecc.C.Stmt) :
    Flat.switchTarget dm (trStmt body) = switchTarget dm body := by
  funext v
  simp only [Flat.switchTarget, switchTarget, hasLabel_trStmt, caseLabels_trStmt]

/-! ## The invariant -/

/-- The callee `c` of a call whose function pointer the C machine holds as
`fv`: the value in temporary `d`, or the address of the function named, in
a program whose functions have the addresses `P`. -/
def CalleeIs (P : List (Ident × Pointer)) (d : Nat) (tmp : Temps) (c : Flat.Callee) (fv : Value) :
    Prop :=
  (c = .tmp d ∧ tmp d = fv) ∨ ∃ g p, c = .fn g ∧ P.lookup g = some p ∧ fv = .ptr p

theorem CalleeIs.eval {ctx : Ctx safecc.C.Stmt} {d : Nat} {tmp : Temps} {c : Flat.Callee} {fv : Value}
    (h : CalleeIs ctx.funPtrs d tmp c fv) (m : Mem) :
    c.eval (mapCtx ctx) tmp m = .ok (fv, m) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨g, p, rfl, h, rfl⟩
  · rfl
  · show funcVal ctx g m = _
    unfold funcVal; rw [h]; rfl

variable {P : List (Ident × Pointer)}

open Machine (Frame) in
mutual

/-- Statement continuations, waiting for an outcome. -/
inductive MatchS (P : List (Ident × Pointer)) : Machine.Cont → Flat.Cont → Prop
  | catchF {env s k K} : MatchS P k K → MatchS P (.catchF env s :: k) (.catchF env (trStmt s) :: K)
  | seqF {env s2 k K} : MatchS P k K → MatchS P (.seqF env s2 :: k) (.seqF env (trStmt s2) :: K)
  | whileF {env c body k K} : MatchS P k K →
      MatchS P (.whileF env c body :: k) (.whileF env (trRv 0 c) 0 (trStmt body) :: K)
  | doWhileF {env body c k K} : MatchS P k K →
      MatchS P (.doWhileF env body c :: k) (.doWhileF env (trStmt body) (trRv 0 c) 0 :: K)
  | forF {env cond st body k K} : MatchS P k K →
      MatchS P (.forF env cond st body :: k)
        (.forF env (trCond cond) (trStep st) (trStmt body) :: K)
  | switchBodyF {k K} : MatchS P k K → MatchS P (.switchBodyF :: k) (.switchBodyF :: K)
  | blockF {ids k K} : MatchS P k K → MatchS P (.blockF ids :: k) (.blockF ids :: K)
  | retF {fd ids k K} : MatchC P k K → MatchS P (.retF fd ids :: k) (.retF (trFun fd) ids :: K)

/-- Continuations of a function call, waiting for the returned value. -/
inductive MatchC (P : List (Ident × Pointer)) : Machine.Cont → Flat.Cont → Prop
  | top : MatchC P [] []
  | resume {d tmp k K} : MatchE P d tmp k K → MatchC P k (.resumeF d tmp :: K)

/-- Expression continuations, waiting for a value (or an lvalue's address)
in temporary `d`; the values they hold are in the temporaries `tmp` below
`d`. -/
inductive MatchE (P : List (Ident × Pointer)) : Nat → Temps → Machine.Cont → Flat.Cont → Prop
  -- tests and values of statements, at depth 0
  | exprF {tmp k K} : MatchS P k K → MatchE P 0 tmp (.exprF :: k) K
  | returnF {tmp k K} : MatchS P k K → MatchE P 0 tmp (.returnF :: k) (.returnF 0 :: K)
  | iteF {tmp env s1 s2 k K} : MatchS P k K →
      MatchE P 0 tmp (.iteF env s1 s2 :: k) (.iteF env 0 (trStmt s1) (trStmt s2) :: K)
  | whileCondF {tmp env c body k K} : MatchS P k K →
      MatchE P 0 tmp (.whileCondF env c body :: k) (.whileCondF env (trRv 0 c) 0 (trStmt body) :: K)
  | doWhileCondF {tmp env body c k K} : MatchS P k K →
      MatchE P 0 tmp (.doWhileCondF env body c :: k)
        (.doWhileCondF env (trStmt body) (trRv 0 c) 0 :: K)
  | forCondF {tmp env c st body k K} : MatchS P k K →
      MatchE P 0 tmp (.forCondF env c st body :: k)
        (.forCondF env (trRv 0 c) 0 (trStep st) (trStmt body) :: K)
  | forStepF {tmp env cond st body k K} : MatchS P k K →
      MatchE P 0 tmp (.forStepF env cond st body :: k)
        (.forStepF env (trCond cond) (trStep st) (trStmt body) :: K)
  | switchF {tmp env body k K} : MatchS P k K →
      MatchE P 0 tmp (.switchF env body :: k) (.switchF env 0 (trStmt body) :: K)
  -- frames waiting for an lvalue
  | derefF {d tmp k K} : MatchE P d tmp k K → MatchE P d tmp (.derefF :: k) K
  | addrF {d tmp k K} : MatchE P d tmp k K → MatchE P d tmp (.addrF :: k) K
  | memberF {d tmp k K env kd tag f} : MatchE P d tmp k K →
      MatchE P d tmp (.memberF kd tag f :: k) (.codeSeqF env (.instr (.member d d kd tag f)) :: K)
  | loadF {d tmp k K env t} : MatchE P d tmp k K →
      MatchE P d tmp (.loadF t :: k) (.codeSeqF env (.instr (.load d t d)) :: K)
  | vloadF {d tmp k K env ik} : MatchE P d tmp k K →
      MatchE P d tmp (.vloadF ik :: k) (.codeSeqF env (.instr (.vload d ik d)) :: K)
  | vstore1F {d tmp k K env ik rhs} : MatchE P d tmp k K →
      MatchE P d tmp (.vstore1F ik env rhs :: k)
        (.codeSeqF env (.seq (trRv (d + 1) rhs) (.instr (.vstore d ik d (d + 1)))) :: K)
  | assign1F {d tmp k K env t rhs} : MatchE P d tmp k K →
      MatchE P d tmp (.assign1F t env rhs :: k)
        (.codeSeqF env (.seq (trRv (d + 1) rhs) (.instr (.store d t d (d + 1)))) :: K)
  | assignOp1F {d tmp k K env lk op ck post rhs} : MatchE P d tmp k K →
      MatchE P d tmp (.assignOp1F lk op ck post env rhs :: k)
        (.codeSeqF env (.seq (trRv (d + 2) rhs) (.seq (.instr (.loadInt (d + 1) lk d))
          (.instr (.assignOp d lk op ck post d (d + 1) (d + 2))))) :: K)
  | ptrAssign1F {d tmp k K env elem post n} : MatchE P d tmp k K →
      MatchE P d tmp (.ptrAssign1F elem post env n :: k)
        (.codeSeqF env (.seq (trRv (d + 2) n) (.seq (.instr (.loadPtr (d + 1) elem d))
          (.instr (.ptrAssignAdd d elem post d (d + 1) (d + 2))))) :: K)
  -- frames waiting for a value
  | unopF {d tmp k K env op ik} : MatchE P d tmp k K →
      MatchE P d tmp (.unopF op ik :: k) (.codeSeqF env (.instr (.unop d op ik d)) :: K)
  | lnotF {d tmp k K env} : MatchE P d tmp k K →
      MatchE P d tmp (.lnotF :: k) (.codeSeqF env (.instr (.lnot d d)) :: K)
  | castF {d tmp k K env dst} : MatchE P d tmp k K →
      MatchE P d tmp (.castF dst :: k) (.codeSeqF env (.instr (.cast d dst d)) :: K)
  | truthF {d tmp k K env} : MatchE P d tmp k K →
      MatchE P d tmp (.truthF :: k) (.codeSeqF env (.instr (.truth d d)) :: K)
  | binop1F {d tmp k K env op ik e2} : MatchE P d tmp k K →
      MatchE P d tmp (.binop1F op ik env e2 :: k)
        (.codeSeqF env (.seq (trRv (d + 1) e2) (.instr (.binop d op ik d (d + 1)))) :: K)
  | binop2F {d tmp k K env op ik a} : MatchE P d tmp k K → tmp d = .int ik a →
      MatchE P (d + 1) tmp (.binop2F op ik a :: k)
        (.codeSeqF env (.instr (.binop d op ik d (d + 1))) :: K)
  | cmp1F {d tmp k K env op ik e2} : MatchE P d tmp k K →
      MatchE P d tmp (.cmp1F op ik env e2 :: k)
        (.codeSeqF env (.seq (trRv (d + 1) e2) (.instr (.cmp d op ik d (d + 1)))) :: K)
  | cmp2F {d tmp k K env op ik a} : MatchE P d tmp k K → tmp d = .int ik a →
      MatchE P (d + 1) tmp (.cmp2F op ik a :: k)
        (.codeSeqF env (.instr (.cmp d op ik d (d + 1))) :: K)
  | ptrCmp1F {d tmp k K env op e2} : MatchE P d tmp k K →
      MatchE P d tmp (.ptrCmp1F op env e2 :: k)
        (.codeSeqF env (.seq (trRv (d + 1) e2) (.instr (.ptrCmp d op d (d + 1)))) :: K)
  | ptrCmp2F {d tmp k K env op p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 1) tmp (.ptrCmp2F op p :: k)
        (.codeSeqF env (.instr (.ptrCmp d op d (d + 1))) :: K)
  | ptrAdd1F {d tmp k K env elem e2} : MatchE P d tmp k K →
      MatchE P d tmp (.ptrAdd1F elem env e2 :: k)
        (.codeSeqF env (.seq (trRv (d + 1) e2) (.instr (.ptrAdd d elem d (d + 1)))) :: K)
  | ptrAdd2F {d tmp k K env elem p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 1) tmp (.ptrAdd2F elem p :: k)
        (.codeSeqF env (.instr (.ptrAdd d elem d (d + 1))) :: K)
  | ptrDiff1F {d tmp k K env elem e2} : MatchE P d tmp k K →
      MatchE P d tmp (.ptrDiff1F elem env e2 :: k)
        (.codeSeqF env (.seq (trRv (d + 1) e2) (.instr (.ptrDiff d elem d (d + 1)))) :: K)
  | ptrDiff2F {d tmp k K env elem p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 1) tmp (.ptrDiff2F elem p :: k)
        (.codeSeqF env (.instr (.ptrDiff d elem d (d + 1))) :: K)
  | andF {d tmp k K env e2} : MatchE P d tmp k K →
      MatchE P d tmp (.andF env e2 :: k)
        (.codeSeqF env (.ite d (.seq (trRv d e2) (.instr (.truth d d)))
          (.instr (.bool d false))) :: K)
  | orF {d tmp k K env e2} : MatchE P d tmp k K →
      MatchE P d tmp (.orF env e2 :: k)
        (.codeSeqF env (.ite d (.instr (.bool d true))
          (.seq (trRv d e2) (.instr (.truth d d)))) :: K)
  | condF {d tmp k K env e1 e2} : MatchE P d tmp k K →
      MatchE P d tmp (.condF env e1 e2 :: k) (.codeSeqF env (.ite d (trRv d e1) (trRv d e2)) :: K)
  | assign2F {d tmp k K env t p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 1) tmp (.assign2F t p :: k)
        (.codeSeqF env (.instr (.store d t d (d + 1))) :: K)
  | assignOp2F {d tmp k K env lk op ck post p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 2) tmp (.assignOp2F lk op ck post p :: k)
        (.codeSeqF env (.seq (.instr (.loadInt (d + 1) lk d))
          (.instr (.assignOp d lk op ck post d (d + 1) (d + 2)))) :: K)
  | assignOp3F {d tmp k K env lk op ck post p old} : MatchE P d tmp k K → tmp d = .ptr p →
      tmp (d + 1) = .int lk old →
      MatchE P (d + 2) tmp (.assignOp3F lk op ck post p old :: k)
        (.codeSeqF env (.instr (.assignOp d lk op ck post d (d + 1) (d + 2))) :: K)
  | ptrAssign2F {d tmp k K env elem post p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 2) tmp (.ptrAssign2F elem post p :: k)
        (.codeSeqF env (.seq (.instr (.loadPtr (d + 1) elem d))
          (.instr (.ptrAssignAdd d elem post d (d + 1) (d + 2)))) :: K)
  | ptrAssign3F {d tmp k K env elem post p old} : MatchE P d tmp k K → tmp d = .ptr p →
      tmp (d + 1) = .ptr old →
      MatchE P (d + 2) tmp (.ptrAssign3F elem post p old :: k)
        (.codeSeqF env (.instr (.ptrAssignAdd d elem post d (d + 1) (d + 2))) :: K)
  | vstore2F {d tmp k K env ik p} : MatchE P d tmp k K → tmp d = .ptr p →
      MatchE P (d + 1) tmp (.vstore2F ik p :: k)
        (.codeSeqF env (.instr (.vstore d ik d (d + 1))) :: K)
  | commaF {d tmp k K env e2} : MatchE P d tmp k K →
      MatchE P d tmp (.commaF env e2 :: k) (.codeSeqF env (trRv d e2) :: K)
  | call1F {d tmp k K env fty as} : MatchE P d tmp k K →
      MatchE P d tmp (.call1F fty env as :: k)
        (.codeSeqF env (.seq (trArgs (d + 1) as)
          (.instr (.call d fty (.tmp d) (List.range' (d + 1) as.length)))) :: K)
  | arg1F {d tmp k K env es} : MatchA P d (es.length + 1) tmp k K →
      MatchE P d tmp (.arg1F env es :: k) (.codeSeqF env (trArgs (d + 1) es) :: K)

/-- Argument continuations, waiting for `n` values in the temporaries
`d`, …, `d + n - 1`. -/
inductive MatchA (P : List (Ident × Pointer)) : Nat → Nat → Temps → Machine.Cont → Flat.Cont → Prop
  | call2F {d n tmp k K env fty fv c} : MatchE P d tmp k K → CalleeIs P d tmp c fv →
      MatchA P (d + 1) n tmp (.call2F fty fv :: k)
        (.codeSeqF env (.instr (.call d fty c (List.range' (d + 1) n))) :: K)
  | arg2F {d n tmp k K v} : MatchA P d (n + 1) tmp k K → tmp d = v →
      MatchA P (d + 1) n tmp (.arg2F v :: k) K

end

/-- Two temporaries agree below `d`. -/
def Agree (d : Nat) (tmp tmp' : Temps) : Prop := ∀ i, i < d → tmp' i = tmp i

theorem Agree.set (tmp : Temps) {d i : Nat} (v : Value) (h : d ≤ i) : Agree d tmp (tmp.set i v) := by
  intro j hj
  simp only [Temps.set]
  split
  · rename_i h'; subst h'; exfalso; omega
  · rfl

theorem Agree.le {d d' : Nat} {tmp tmp' : Temps} (h : Agree d tmp tmp') (hd : d' ≤ d) :
    Agree d' tmp tmp' := fun i hi => h i (by omega)

mutual

theorem MatchE.mono {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont}
    (h : MatchE P d tmp k K) {tmp' : Temps} (ha : Agree d tmp tmp') : MatchE P d tmp' k K :=
  match h with
  | .exprF h => .exprF h
  | .returnF h => .returnF h
  | .iteF h => .iteF h
  | .whileCondF h => .whileCondF h
  | .doWhileCondF h => .doWhileCondF h
  | .forCondF h => .forCondF h
  | .forStepF h => .forStepF h
  | .switchF h => .switchF h
  | .derefF h => .derefF (h.mono ha)
  | .addrF h => .addrF (h.mono ha)
  | .memberF h => .memberF (h.mono ha)
  | .loadF h => .loadF (h.mono ha)
  | .vloadF h => .vloadF (h.mono ha)
  | .vstore1F h => .vstore1F (h.mono ha)
  | .assign1F h => .assign1F (h.mono ha)
  | .assignOp1F h => .assignOp1F (h.mono ha)
  | .ptrAssign1F h => .ptrAssign1F (h.mono ha)
  | .unopF h => .unopF (h.mono ha)
  | .lnotF h => .lnotF (h.mono ha)
  | .castF h => .castF (h.mono ha)
  | .truthF h => .truthF (h.mono ha)
  | .binop1F h => .binop1F (h.mono ha)
  | .binop2F h h1 => .binop2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .cmp1F h => .cmp1F (h.mono ha)
  | .cmp2F h h1 => .cmp2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .ptrCmp1F h => .ptrCmp1F (h.mono ha)
  | .ptrCmp2F h h1 => .ptrCmp2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .ptrAdd1F h => .ptrAdd1F (h.mono ha)
  | .ptrAdd2F h h1 => .ptrAdd2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .ptrDiff1F h => .ptrDiff1F (h.mono ha)
  | .ptrDiff2F h h1 => .ptrDiff2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .andF h => .andF (h.mono ha)
  | .orF h => .orF (h.mono ha)
  | .condF h => .condF (h.mono ha)
  | .assign2F h h1 => .assign2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .assignOp2F h h1 => .assignOp2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .assignOp3F h h1 h2 =>
    .assignOp3F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
      (by rw [ha _ (by omega), h2])
  | .ptrAssign2F h h1 => .ptrAssign2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .ptrAssign3F h h1 h2 =>
    .ptrAssign3F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
      (by rw [ha _ (by omega), h2])
  | .vstore2F h h1 => .vstore2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])
  | .commaF h => .commaF (h.mono ha)
  | .call1F h => .call1F (h.mono ha)
  | .arg1F h => .arg1F (h.mono ha)

theorem MatchA.mono {d n : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont}
    (h : MatchA P d n tmp k K) {tmp' : Temps} (ha : Agree d tmp tmp') : MatchA P d n tmp' k K :=
  match h with
  | .call2F h h1 => .call2F (h.mono (ha.le (by omega)))
    (h1.imp (fun h1 => ⟨h1.1, by rw [ha _ (by omega), h1.2]⟩) id)
  | .arg2F h h1 => .arg2F (h.mono (ha.le (by omega))) (by rw [ha _ (by omega), h1])

end

/-- The state invariant. -/
inductive Match (P : List (Ident × Pointer)) : Machine.State × Mem → Flat.State × Mem → Prop
  | lv {d tmp k K env e m} : MatchE P d tmp k K → Match P (.lv env e k, m) (.code env (trLv d e) tmp K, m)
  | rv {d tmp k K env e m} : MatchE P d tmp k K → Match P (.rv env e k, m) (.code env (trRv d e) tmp K, m)
  | args {d tmp k K env es m} : MatchA P d es.length tmp k K →
      Match P (.args env es k, m) (.code env (trArgs d es) tmp K, m)
  | retLv {d tmp k K p m} : MatchE P d tmp k K → tmp d = .ptr p →
      Match P (.retLv p k, m) (.out .normal tmp K, m)
  | retRv {d tmp k K v m} : MatchE P d tmp k K → tmp d = v →
      Match P (.retRv v k, m) (.out .normal tmp K, m)
  | retArgs {d tmp k K vs m} : MatchA P d vs.length tmp k K → (List.range' d vs.length).map tmp = vs →
      Match P (.retArgs vs k, m) (.out .normal tmp K, m)
  | stmt {tmp k K env s tgt m} : MatchS P k K →
      Match P (.stmt env s tgt k, m) (.stmt env (trStmt s) tgt tmp K, m)
  | out {tmp k K o m} : MatchS P k K → Match P (.out o k, m) (.out o tmp K, m)
  | call {k K fty fv vs m} : MatchC P k K → Match P (.call fty fv vs k, m) (.call fty fv vs K, m)
  /-- A call of a function by its name: the C machine evaluates the
  function designator, for which there is no code. -/
  | named {d tmp k K env g fty as m} : MatchE P d tmp k K →
      Match P (.rv env (.funcAddr g) (.call1F fty env as :: k), m)
        (.code env .skip tmp (.codeSeqF env (.seq (trArgs (d + 1) as)
          (.instr (.call d fty (.fn g) (List.range' (d + 1) as.length)))) :: K), m)
  /-- Then it holds the function's address. -/
  | addr {d tmp k K env g p fty as m} : MatchE P d tmp k K → P.lookup g = some p →
      Match P (.retRv (.ptr p) (.call1F fty env as :: k), m)
        (.out .normal tmp (.codeSeqF env (.seq (trArgs (d + 1) as)
          (.instr (.call d fty (.fn g) (List.range' (d + 1) as.length)))) :: K), m)
  | final {v m} : Match P (.retRv v [], m) (.ret v [], m)

theorem MatchE.set {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont}
    (h : MatchE P d tmp k K) (v : Value) : MatchE P d (tmp.set d v) k K :=
  h.mono (Agree.set tmp v (Nat.le_refl d))

@[simp] theorem Temps.set_same (tmp : Temps) (d : Temp) (v : Value) : tmp.set d v d = v := by
  simp [Temps.set]

theorem Temps.set_ne (tmp : Temps) {d i : Temp} (v : Value) (h : i ≠ d) : tmp.set d v i = tmp i := by
  simp [Temps.set, h]

/-! ## The measure -/

/-- Frames the flat machine has no counterpart for. -/
def frameW : Machine.Frame → Nat
  | .derefF | .addrF | .exprF | .arg2F _ => 1
  | _ => 0

def contW (k : Machine.Cont) : Nat := (k.map frameW).sum

/-- Nesting of `*`, `&` and array decay, which the flat code does not
spell out. -/
def peel : Expr → Nat
  | .deref e | .addrOf e | .decay e => peel e + 1
  | _ => 0

/-- Decreases on the C steps the flat machine does not match. -/
def measure : Machine.State × Mem → Nat
  | (.lv _ e k, _) | (.rv _ e k, _) => 2 * peel e + 2 + contW k
  | (.stmt _ _ _ k, _) | (.args _ _ k, _) | (.call _ _ _ k, _) | (.retLv _ k, _)
  | (.retRv _ k, _) | (.retArgs _ k, _) | (.out _ k, _) => contW k

@[simp] theorem contW_cons (f : Machine.Frame) (k : Machine.Cont) :
    contW (f :: k) = frameW f + contW k := by
  simp [contW]

/-! ## Simulation of one step -/

section Step

variable (ctx : Ctx safecc.C.Stmt)

/-- What one C step from `a` to `a'` must be matched by, from `b`. -/
def Next (a a' : Machine.State × Mem) (b : Flat.State × Mem) : Prop :=
  (∃ n b', (Flat.lts (mapCtx ctx)).run (n + 1) b = .ok b' ∧ Match ctx.funPtrs a' b') ∨
    (measure a' < measure a ∧ Match ctx.funPtrs a' b)

theorem frefl {c : Ctx Flat.Stmt} {x : Flat.State × Mem} : (Flat.lts c).run 0 x = .ok x := rfl

/-- One flat step, then a run. -/
theorem fstep {c : Ctx Flat.Stmt} {s s1 : Flat.State} {m m1 : Mem} {n : Nat}
    {y : Flat.State × Mem} (h : Flat.step c s m = .ok (s1, m1))
    (rest : (Flat.lts c).run n (s1, m1) = .ok y)
    (hf : (Flat.lts c).final (s, m) = none := by rfl) :
    (Flat.lts c).run (n + 1) (s, m) = .ok y := by
  rw [LTS.run_succ hf h]; exact rest

theorem step_instr {env : Env} {tmp : Temps} {K : Flat.Cont} {i : Instr} {m m' : Mem} {v : Value}
    (hi : ∀ d fty f args, i ≠ .call d fty f args)
    (h : i.eval (mapCtx ctx) env tmp m = .ok (v, m')) :
    Flat.step (mapCtx ctx) (.code env (.instr i) tmp K) m =
      .ok (.out .normal (tmp.set i.dest v) K, m') := by
  cases i
  case call d fty f args => exact absurd rfl (hi d fty f args)
  all_goals exact bind_ok_of h rfl

/-- Close the goal of an instruction's evaluation from the C step's
action `h`, once the temporaries are rewritten. -/
macro "eval_ok " h:term : tactic => `(tactic| first
  | exact $h
  | exact bind_ok_of $h rfl
  | exact bind_ok_of rfl $h
  | exact bind_ok_of rfl (bind_ok_of $h rfl)
  | exact bind_ok_of rfl (bind_ok_of rfl $h)
  | exact bind_ok_of rfl (bind_ok_of rfl (bind_ok_of $h rfl)))

theorem MatchE.ne_nil {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont}
    (h : MatchE ctx.funPtrs d tmp k K) : k ≠ [] := by
  cases h <;> nofun

theorem sim_lv {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {env : Env} {e : Expr}
    {m m' : Mem} {s' : Machine.State} (hk : MatchE ctx.funPtrs d tmp k K)
    (hs : Machine.step ctx (.lv env e k) m = .ok (s', m')) :
    Next ctx (.lv env e k, m) (s', m') (.code env (trLv d e) tmp K, m) := by
  cases e with
  | var x =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨0, _, fstep (step_instr ctx (by intros; nofun) (by exact bind_ok_of h1 rfl)) frefl,
      .retLv (hk.set _) (Temps.set_same ..)⟩
  | deref e =>
    cases hs
    exact .inr ⟨by simp [measure, peel, frameW]; omega, .rv (.derefF hk)⟩
  | member e kd tag f =>
    cases hs
    exact .inl ⟨0, _, fstep rfl frefl, .lv (.memberF hk)⟩
  | _ => cases hs

theorem sim_rv {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {env : Env} {e : Expr}
    {m m' : Mem} {s' : Machine.State} (hk : MatchE ctx.funPtrs d tmp k K)
    (hs : Machine.step ctx (.rv env e k) m = .ok (s', m')) :
    Next ctx (.rv env e k, m) (s', m') (.code env (trRv d e) tmp K, m) := by
  cases e with
  | intConst ik v =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨0, _, fstep (step_instr ctx (by intros; nofun) (by exact h1)) frefl,
      .retRv (hk.set r) (Temps.set_same ..)⟩
  | nullPtr _ =>
    cases hs
    exact .inl ⟨0, _, fstep (step_instr ctx (by intros; nofun) rfl) frefl,
      .retRv (hk.set _) (Temps.set_same ..)⟩
  | funcAddr f =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨0, _, fstep (step_instr ctx (by intros; nofun) (by exact h1)) frefl,
      .retRv (hk.set r) (Temps.set_same ..)⟩
  | load t e => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .lv (.loadF hk)⟩
  | addrOf e =>
    cases hs
    exact .inr ⟨by simp [measure, peel, frameW]; omega, .lv (.addrF hk)⟩
  | decay e =>
    cases hs
    exact .inr ⟨by simp [measure, peel, frameW]; omega, .lv (.addrF hk)⟩
  | unop op ik e => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.unopF hk)⟩
  | lnot e => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.lnotF hk)⟩
  | binop op ik e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.binop1F hk)⟩
  | cmp op ik e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.cmp1F hk)⟩
  | ptrCmp op e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.ptrCmp1F hk)⟩
  | ptrAdd elem e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.ptrAdd1F hk)⟩
  | ptrDiff elem e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.ptrDiff1F hk)⟩
  | cast src dst e => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.castF hk)⟩
  | logAnd e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.andF hk)⟩
  | logOr e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.orF hk)⟩
  | cond c e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.condF hk)⟩
  | assign t lhs rhs => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .lv (.assign1F hk)⟩
  | assignOp lk op ck post lhs rhs =>
    cases hs; exact .inl ⟨0, _, fstep rfl frefl, .lv (.assignOp1F hk)⟩
  | ptrAssignAdd elem post lhs n =>
    cases hs; exact .inl ⟨0, _, fstep rfl frefl, .lv (.ptrAssign1F hk)⟩
  | vload ik e => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .lv (.vloadF hk)⟩
  | vstore ik lhs rhs => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .lv (.vstore1F hk)⟩
  | comma e1 e2 => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.commaF hk)⟩
  | call fty f as =>
    cases hs
    cases f
    case funcAddr g => exact .inl ⟨0, _, fstep rfl frefl, .named hk⟩
    all_goals exact .inl ⟨0, _, fstep rfl frefl, .rv (.call1F hk)⟩
  | var _ => cases hs
  | deref _ => cases hs
  | member _ _ _ _ => cases hs

theorem sim_args {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {env : Env}
    {es : List Expr} {m m' : Mem} {s' : Machine.State} (hk : MatchA ctx.funPtrs d es.length tmp k K)
    (hs : Machine.step ctx (.args env es k) m = .ok (s', m')) :
    Next ctx (.args env es k, m) (s', m') (.code env (trArgs d es) tmp K, m) := by
  cases es with
  | nil => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .retArgs hk rfl⟩
  | cons e es => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.arg1F hk)⟩

theorem sim_retLv {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {p : Pointer}
    {m m' : Mem} {s' : Machine.State} (hk : MatchE ctx.funPtrs d tmp k K) (hp : tmp d = .ptr p)
    (hs : Machine.step ctx (.retLv p k) m = .ok (s', m')) :
    Next ctx (.retLv p k, m) (s', m') (.out .normal tmp K, m) := by
  cases hk with
  | memberF h =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨1, _, fstep rfl (fstep (step_instr ctx (by intros; nofun)
      (by simp only [Flat.Instr.eval, hp]; eval_ok h1)) frefl),
      .retLv (h.set _) (Temps.set_same ..)⟩
  | loadF h =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨1, _, fstep rfl (fstep (step_instr ctx (by intros; nofun)
      (by simp only [Flat.Instr.eval, hp]; eval_ok h1)) frefl),
      .retRv (h.set _) (Temps.set_same ..)⟩
  | addrF h =>
    cases hs
    exact .inr ⟨by simp [measure, frameW], .retRv h hp⟩
  | vloadF h =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨1, _, fstep rfl (fstep (step_instr ctx (by intros; nofun)
      (by simp only [Flat.Instr.eval, hp]; eval_ok h1)) frefl),
      .retRv (h.set _) (Temps.set_same ..)⟩
  | vstore1F h =>
    cases hs
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.vstore2F h hp)⟩
  | assign1F h =>
    cases hs
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.assign2F h hp)⟩
  | assignOp1F h =>
    cases hs
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.assignOp2F h hp)⟩
  | ptrAssign1F h =>
    cases hs
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.ptrAssign2F h hp)⟩
  | _ => cases hs

theorem sim_retArgs {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {vs : List Value}
    {m m' : Mem} {s' : Machine.State} (hk : MatchA ctx.funPtrs d vs.length tmp k K)
    (hvs : (List.range' d vs.length).map tmp = vs)
    (hs : Machine.step ctx (.retArgs vs k) m = .ok (s', m')) :
    Next ctx (.retArgs vs k, m) (s', m') (.out .normal tmp K, m) := by
  cases hk with
  | call2F h hfv =>
    cases hs
    refine .inl ⟨1, _, fstep rfl (fstep (bind_ok_of (hfv.eval m) rfl) frefl), ?_⟩
    rw [hvs]
    exact .call (.resume h)
  | arg2F h hv =>
    cases hs
    refine .inr ⟨by simp [measure, frameW], .retArgs h ?_⟩
    rw [List.length_cons, List.range'_succ, List.map_cons, hv, hvs]

theorem sim_call {k : Machine.Cont} {K : Flat.Cont} {fty : CType} {fv : Value} {vs : List Value}
    {m m' : Mem} {s' : Machine.State} (hk : MatchC ctx.funPtrs k K)
    (hs : Machine.step ctx (.call fty fv vs k) m = .ok (s', m')) :
    Next ctx (.call fty fv vs k, m) (s', m') (.call fty fv vs K, m) := by
  obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  exact .inl ⟨0, _, fstep (bind_ok_of (enterFun_map ctx h1) rfl) frefl,
    .stmt (tmp := Temps.init) (.retF hk)⟩

set_option hygiene false in
/-- A C step `retRv v (f :: k)` that applies an operator to the value. -/
macro "op_step " hs:ident h:ident : tactic => `(tactic| (
  obtain ⟨r, m1, h1, h2⟩ := bind_ok $hs
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  exact .inl ⟨1, _, fstep rfl (fstep (step_instr _ (by intros; nofun)
    (by simp only [Flat.Instr.eval, asIntOf_self, *] <;> eval_ok h1)) frefl),
    .retRv (MatchE.set $h _) (Temps.set_same ..)⟩))

theorem sim_retRv {d : Nat} {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {v : Value}
    {m m' : Mem} {s' : Machine.State} (hk : MatchE ctx.funPtrs d tmp k K) (hv : tmp d = v)
    (hs : Machine.step ctx (.retRv v k) m = .ok (s', m')) :
    Next ctx (.retRv v k, m) (s', m') (.out .normal tmp K, m) := by
  subst hv
  cases hk with
  | exprF h =>
    cases hs
    exact .inr ⟨by simp [measure, frameW], .out h⟩
  | returnF h =>
    cases hs
    exact .inl ⟨0, _, fstep rfl frefl, .out h⟩
  | iteF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b <;> exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .stmt h⟩
  | whileCondF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b
    · exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .out h⟩
    · exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .stmt (.whileF h)⟩
  | doWhileCondF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b
    · exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .out h⟩
    · exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .stmt h⟩
  | forCondF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b
    · exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .out h⟩
    · exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .stmt (.forF h)⟩
  | forStepF h =>
    cases hs
    exact .inl ⟨0, _, fstep rfl frefl, .stmt h⟩
  | @switchF _ env body _ _ h =>
    obtain ⟨l, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    have h1' : Flat.switchTarget ctx.dm (trStmt body) (tmp 0) m = .ok (l, m1) := by
      rw [switchTarget_trStmt]; exact h1
    cases l
    · exact .inl ⟨0, _, fstep (bind_ok_of h1' rfl) frefl, .out h⟩
    · exact .inl ⟨0, _, fstep (bind_ok_of h1' rfl) frefl, .stmt (.switchBodyF h)⟩
  | derefF h =>
    obtain ⟨p, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨hp, rfl⟩ := asPtr_ok h1
    exact .inr ⟨by simp [measure, frameW], .retLv h hp⟩
  | unopF h => op_step hs h
  | lnotF h => op_step hs h
  | castF h => op_step hs h
  | truthF h => op_step hs h
  | binop1F h =>
    obtain ⟨a, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨ha, rfl⟩ := asIntOf_ok h1
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.binop2F h ha)⟩
  | binop2F h ha => op_step hs h
  | cmp1F h =>
    obtain ⟨a, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨ha, rfl⟩ := asIntOf_ok h1
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.cmp2F h ha)⟩
  | cmp2F h ha => op_step hs h
  | ptrCmp1F h =>
    obtain ⟨p, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨hp, rfl⟩ := asPtr_ok h1
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.ptrCmp2F h hp)⟩
  | ptrCmp2F h hp => op_step hs h
  | ptrAdd1F h =>
    obtain ⟨p, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨hp, rfl⟩ := asPtr_ok h1
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.ptrAdd2F h hp)⟩
  | ptrAdd2F h hp => op_step hs h
  | ptrDiff1F h =>
    obtain ⟨p, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨hp, rfl⟩ := asPtr_ok h1
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .rv (.ptrDiff2F h hp)⟩
  | ptrDiff2F h hp => op_step hs h
  | andF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b
    · exact .inl ⟨2, _, fstep rfl (fstep (bind_ok_of h1 rfl)
        (fstep (step_instr ctx (by intros; nofun) rfl) frefl)), .retRv (h.set _) (Temps.set_same ..)⟩
    · exact .inl ⟨2, _, fstep rfl (fstep (bind_ok_of h1 rfl) (fstep rfl frefl)), .rv (.truthF h)⟩
  | orF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b
    · exact .inl ⟨2, _, fstep rfl (fstep (bind_ok_of h1 rfl) (fstep rfl frefl)), .rv (.truthF h)⟩
    · exact .inl ⟨2, _, fstep rfl (fstep (bind_ok_of h1 rfl)
        (fstep (step_instr ctx (by intros; nofun) rfl) frefl)), .retRv (h.set _) (Temps.set_same ..)⟩
  | condF h =>
    obtain ⟨b, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    cases b <;> exact .inl ⟨1, _, fstep rfl (fstep (bind_ok_of h1 rfl) frefl), .rv h⟩
  | assign2F h hp => op_step hs h
  | assignOp2F h hp =>
    obtain ⟨old, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨2, _, fstep rfl (fstep rfl (fstep (step_instr ctx (by intros; nofun)
      (by simp only [Flat.Instr.eval, hp]; eval_ok h1)) frefl)),
      .retRv (.assignOp3F (h.mono (Agree.set _ _ (by simp [Flat.Instr.dest])))
        (by rw [Temps.set_ne _ _ (by simp [Flat.Instr.dest])]; exact hp) (Temps.set_same ..))
        (Temps.set_ne _ _ (by simp [Flat.Instr.dest]))⟩
  | assignOp3F h hp hold => op_step hs h
  | ptrAssign2F h hp =>
    obtain ⟨old, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨2, _, fstep rfl (fstep rfl (fstep (step_instr ctx (by intros; nofun)
      (by simp only [Flat.Instr.eval, hp]; eval_ok h1)) frefl)),
      .retRv (.ptrAssign3F (h.mono (Agree.set _ _ (by simp [Flat.Instr.dest])))
        (by rw [Temps.set_ne _ _ (by simp [Flat.Instr.dest])]; exact hp) (Temps.set_same ..))
        (Temps.set_ne _ _ (by simp [Flat.Instr.dest]))⟩
  | ptrAssign3F h hp hold => op_step hs h
  | vstore2F h hp => op_step hs h
  | commaF h =>
    cases hs
    exact .inl ⟨0, _, fstep rfl frefl, .rv h⟩
  | call1F h =>
    cases hs
    exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .args (.call2F h (.inl ⟨rfl, rfl⟩))⟩
  | arg1F h =>
    cases hs
    exact .inl ⟨0, _, fstep rfl frefl, .args (.arg2F h rfl)⟩
  | _ => cases hs

theorem sim_stmt {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {env : Env}
    {s : safecc.C.Stmt} {tgt : Option Label} {m m' : Mem} {s' : Machine.State} (hk : MatchS ctx.funPtrs k K)
    (hs : Machine.step ctx (.stmt env s tgt k) m = .ok (s', m')) :
    Next ctx (.stmt env s tgt k, m) (s', m') (.stmt env (trStmt s) tgt tmp K, m) := by
  cases s with
  | skip => cases tgt <;> cases hs; exact .inl ⟨0, _, fstep rfl frefl, .out hk⟩
  | expr e => cases tgt <;> cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.exprF hk)⟩
  | seq s1 s2 =>
    cases tgt with
    | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.seqF (.catchF hk))⟩
    | some l =>
      cases hs
      refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
      cases hl : s1.hasLabel l <;> simp only [hasLabel_trStmt, hl, Bool.false_eq_true, ↓reduceIte]
      · exact .stmt (.catchF hk)
      · exact .stmt (.seqF (.catchF hk))
  | ite c s1 s2 =>
    cases tgt with
    | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.iteF (.catchF hk))⟩
    | some l =>
      cases hs
      refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
      cases hl : s1.hasLabel l <;> simp only [hasLabel_trStmt, hl, Bool.false_eq_true, ↓reduceIte]
      · exact .stmt (s := s2) (.catchF hk)
      · exact .stmt (s := s1) (.catchF hk)
  | «while» c body =>
    cases tgt with
    | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.whileCondF hk)⟩
    | some l => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.whileF hk)⟩
  | doWhile body c => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.doWhileF hk)⟩
  | «for» cond st body =>
    cases cond with
    | none =>
      cases tgt <;> (cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.forF hk)⟩)
    | some c =>
      cases tgt with
      | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.forCondF hk)⟩
      | some l => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.forF hk)⟩
  | «break» => cases tgt <;> cases hs; exact .inl ⟨0, _, fstep rfl frefl, .out hk⟩
  | «continue» => cases tgt <;> cases hs; exact .inl ⟨0, _, fstep rfl frefl, .out hk⟩
  | «return» e =>
    cases tgt with
    | some l => cases e <;> cases hs
    | none =>
      cases e with
      | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .out hk⟩
      | some e => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.returnF hk)⟩
  | block decls body =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .stmt (.blockF hk)⟩
  | labeled l s =>
    cases tgt with
    | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.catchF hk)⟩
    | some l' => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (s := s) (.catchF hk)⟩
  | switch ik e body =>
    cases tgt with
    | none => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .rv (.switchF hk)⟩
    | some l => cases hs; exact .inl ⟨0, _, fstep rfl frefl, .stmt (.switchBodyF hk)⟩
  | goto l => cases tgt <;> cases hs; exact .inl ⟨0, _, fstep rfl frefl, .out hk⟩
  | uninit x t =>
    cases tgt with
    | some l => cases hs
    | none =>
      obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .out hk⟩

theorem sim_out {tmp : Temps} {k : Machine.Cont} {K : Flat.Cont} {o : Outcome} {m m' : Mem}
    {s' : Machine.State} (hk : MatchS ctx.funPtrs k K) (hs : Machine.step ctx (.out o k) m = .ok (s', m')) :
    Next ctx (.out o k, m) (s', m') (.out o tmp K, m) := by
  cases hk with
  | @catchF env s k K h =>
    cases hs
    refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
    cases o with
    | goto l =>
      cases hc : s.catches l <;>
        simp only [catches_trStmt, hc, Bool.false_eq_true, ↓reduceIte]
      · exact .out h
      · exact .stmt h
    | _ => exact .out h
  | seqF h =>
    cases hs
    refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
    cases o with
    | normal => exact .stmt h
    | _ => exact .out h
  | whileF h =>
    cases hs
    refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
    cases o with
    | normal => exact .stmt h
    | cont => exact .stmt h
    | _ => exact .out h
  | doWhileF h =>
    cases hs
    refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
    cases o with
    | normal => exact .rv (.doWhileCondF h)
    | cont => exact .rv (.doWhileCondF h)
    | _ => exact .out h
  | @forF env cond st body k K h =>
    cases hs
    refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
    cases o with
    | normal => cases st with
      | none => exact .stmt h
      | some e => exact .rv (.forStepF h)
    | cont => cases st with
      | none => exact .stmt h
      | some e => exact .rv (.forStepF h)
    | _ => exact .out h
  | switchBodyF h =>
    cases hs
    refine .inl ⟨0, _, fstep rfl frefl, ?_⟩
    cases o with
    | brk => exact .out h
    | _ => exact .out h
  | blockF h =>
    obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    exact .inl ⟨0, _, fstep (bind_ok_of h1 rfl) frefl, .out h⟩
  | @retF fd ids k K h =>
    obtain ⟨v, m1, h1, h2⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    have h1' : leaveFun (mapCtx ctx) (trFun fd) ids o m = .ok (v, m1) := h1
    cases h with
    | top => exact .inl ⟨0, _, fstep (bind_ok_of h1' rfl) frefl, .final⟩
    | resume h =>
      exact .inl ⟨1, _, fstep (bind_ok_of h1' rfl) (fstep rfl frefl),
        .retRv (h.set _) (Temps.set_same ..)⟩

end Step

/-! ## The simulation -/

/-- The C machine is simulated by the flat machine running the flattened
program. -/
def sim (ctx : Ctx safecc.C.Stmt) : FwdSim (cLTS ctx) (Flat.lts (mapCtx ctx)) where
  R := Match ctx.funPtrs
  measure := measure
  final := by
    rintro a b h -
    cases h with
    | retRv hk _ =>
      rename_i k _ _ _ _
      cases k with
      | nil => exact absurd rfl hk.ne_nil
      | cons _ _ => rfl
    | final => rename_i v _; cases v <;> rfl
    | _ => rfl
  events := by intro a b h; cases h <;> rfl
  step := by
    intro a b a' h hf hs
    obtain ⟨s', m'⟩ := a'
    cases h with
    | lv hk => exact sim_lv ctx hk hs
    | rv hk => exact sim_rv ctx hk hs
    | args hk => exact sim_args ctx hk hs
    | retLv hk hp => exact sim_retLv ctx hk hp hs
    | retRv hk hv => exact sim_retRv ctx hk hv hs
    | retArgs hk hvs => exact sim_retArgs ctx hk hvs hs
    | stmt hk => exact sim_stmt ctx hk hs
    | out hk => exact sim_out ctx hk hs
    | call hk => exact sim_call ctx hk hs
    | named hk =>
      obtain ⟨r, m1, h1, h2⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      rename_i g _ _ _
      unfold funcVal at h1
      cases hq : ctx.funPtrs.lookup g with
      | none => simp only [hq] at h1; cases h1
      | some q =>
        simp only [hq] at h1
        obtain ⟨rfl, rfl⟩ := pure_ok h1
        exact .inl ⟨0, _, fstep rfl frefl, .addr hk hq⟩
    | addr hk hq =>
      cases hs
      exact .inl ⟨1, _, fstep rfl (fstep rfl frefl), .args (.call2F hk (.inr ⟨_, _, rfl, hq, rfl⟩))⟩
    | final => cases hs

/-- The initial states correspond: the call of `main`. -/
theorem match_start (ctx : Ctx safecc.C.Stmt) (p : Pointer) (m : Mem) :
    (sim ctx).R (.call mainType (.ptr p) [] [], m) (.call mainType (.ptr p) [] [], m) :=
  .call .top

/-! ## Start-up and the correctness theorem -/

theorem funcs_map (ids : List AllocId) (fs : List FunDef) :
    (ids.zip fs.reverse).map (fun x => (x.1, trFun x.2)) = ids.zip (fs.map trFun).reverse := by
  rw [← List.map_reverse, List.zip_map_right]
  rfl

/-- The flattened program starts up exactly as the C program does: the
same memory and addresses, and the context with translated functions. -/
theorem startProgram_trProg (t : safecc.Target) (prog : Program) (pf : Platform) :
    startProgram t (trProg prog) pf =
      (fun (r : Ctx safecc.C.Stmt × Mem × Pointer) => (mapCtx r.1, r.2.1, r.2.2)) <$>
        startProgram t prog pf := by
  have hn : (prog.funs.map trFun).map (·.name) = prog.funs.map (·.name) := by
    simp [trFun, Function.comp_def]
  have h1 : (trProg prog).composites = prog.composites := rfl
  have h2 : (trProg prog).globals = prog.globals := rfl
  have h3 : (trProg prog).main = prog.main := rfl
  have h4 : (trProg prog).funs = prog.funs.map trFun := rfl
  simp only [startProgram, initProgram, hn, h1, h2, h3, h4]
  cases startup t.dataModel t.xlen prog.composites prog.globals (prog.funs.map (·.name)) pf with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    simp only [mapCtx]
    split <;> simp only [funcs_map]

/-- **Pass 1 is correct.** If the C program starts up, so does the
flattened program, with the same memory; and if the C program does not
fail (no undefined behaviour, no resource exhaustion), then neither does
the flattened program, which terminates exactly when the C program does,
with the same exit status and trace, and otherwise produces the same trace
prefixes. -/
theorem flatten_correct {t : safecc.Target} {prog : Program} {pf : Platform}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer}
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (trProg prog) pf = .ok (mapCtx ctx, m, p) ∧
    (Flat.lts (mapCtx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Flat.lts (mapCtx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Flat.lts (mapCtx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Flat.lts (mapCtx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  refine ⟨by rw [startProgram_trProg, h]; rfl, ?_⟩
  exact (sim ctx).preserves (Flat.lts_eventsGrow _) (match_start ctx p m) hsafe

end safecc.Compiler.FlattenProof
