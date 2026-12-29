-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachOps
import safecc.Front.Wide.SimStmt
import safecc.Compiler.Checked

/-!
# The states of the C machine for the core program and the lowered one

The relation of the simulation on the C machine (`StR`, `CR`). A frame of a
continuation of the core program stands for a list of frames of the lowered one,
and is described by what it does (`FOk`): given a value, the two machines get to
related states again, and if the core program traps on the value
(`safecc.Compiler.frameTraps`), the lowered one gets to a state in which it does,
with the same events.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

/-! ## What a continuation waits for -/

/-- A value of an expression of the kind `κ` (`kindOf`), a value that is not used, a place, a place
of which `P` holds and its counterpart, the arguments of a function with parameters of the types `ps`, or the end of a
    statement in a function that returns a value if `rv`. -/
inductive Wait where
  | val (κ : Option IntKind)
  | drop
  /-- The value of the condition `c`, which the lowered program computes on words if `fast` (`tstE`). -/
  | tst (fast : Bool) (c : Expr)
  | lval
  | lvp (P : Pointer → Pointer → Prop)
  | args (ps : List CType)
  | out (rv : Bool)
  /-- The value of `main`, at the end of the program (§5.1.2.2.3). -/
  | main

/-- A continuation that waits for a value or a place. -/
def Wait.Ret : Wait → Prop
  | .args _ | .out _ | .main => False
  | _ => True

/-- The value has the kind of its expression, as `KR`. -/
def KO (κ : Option IntKind) : Value → Prop
  | .int k _ => κ = some k
  | .byte k _ _ => κ = some k ∧ k.isChar = true
  | .missing => True
  | _ => κ = none

theorem ko_iff {e : Expr} {v : Value} : KO (kindOf e) v ↔ KR e v := by cases v <;> exact Iff.rfl

/-- A result of the core program and its counterpart, with the continuations `k` and `k'`. -/
inductive RetR (f : AllocId → AllocId) (n : Nat) (k k' : Cont) : Wait → State → State → Prop where
  | val {κ : Option IntKind} {v w : Value} (h : KO κ v) (hv : VR f n v w) : RetR f n k k' (.val κ) (.retRv v k)
      (.retRv w k')
  | drop {v w : Value} : RetR f n k k' .drop (.retRv v k) (.retRv w k')
  | tst {c : Expr} {κ : IntKind} {x : Int} {y : Nat} (h : y = 0 ↔ x = 0) :
    RetR f n k k' (.tst true c) (.retRv (.int κ x) k) (.retRv (.int .uint y) k')
  | tstN {c : Expr} {v w : Value} (h : KO (kindOf c) v) (hv : VR f n v w) :
    RetR f n k k' (.tst false c) (.retRv v k) (.retRv w k')
  | lval {p q : Pointer} (h : PtrR f n p q) : RetR f n k k' .lval (.retLv p k) (.retLv q k')
  | lvp {P : Pointer → Pointer → Prop} {p q : Pointer} (h : PtrR f n p q) (hp : P p q) :
    RetR f n k k' (.lvp P) (.retLv p k) (.retLv q k')

/-- The next step applies an arithmetic operator to operands on which it is undefined (`safecc.Compiler.cTrap`). -/
def TrapSt (dm : DataModel) (s : State) : Prop := ∃ v f k, s = .retRv v (f :: k) ∧ frameTraps dm v f = true

/-- The machine gets to a state in which it traps, with the events `evs`. -/
def Traps (c : Ctx Stmt) (a : State × Mem) (evs : List Event) : Prop :=
  ∃ b, Go0 c a b ∧ TrapSt c.dm b.1 ∧ b.2.events = evs

theorem Go0.traps {c : Ctx Stmt} {a b : State × Mem} {evs : List Event} (h : Go0 c a b) (h' : Traps c b evs) :
    Traps c a evs := let ⟨d, h1, h2⟩ := h'; ⟨d, h.trans h1, h2⟩

/-- The size of an expression, where the steps of its evaluation are counted. -/
def sz : Expr → Nat
  | .cast _ _ e | .load _ e | .addrOf e | .decay e | .lnot e | .deref e | .member e _ _ _ => sz e + 1
  | .binop _ _ a b | .cmp _ _ a b | .ptrAdd _ a b => sz a + sz b + 1
  | .assignOp _ _ _ _ a b => sz a + sz b + 2
  | _ => 1

/-- The steps that the frames still take, with those for the expressions that they evaluate. -/
def wt : Cont → Nat
  | [] => 0
  | .binop1F _ _ _ b :: k | .cmp1F _ _ _ b :: k | .ptrAdd1F _ _ b :: k => wt k + 3 * sz b + 2
  | .assignOp1F _ _ _ _ _ r :: k => wt k + 3 * sz r + 3
  | .assignOp2F .. :: k => wt k + 2
  | _ :: k => wt k + 1

/-- It decreases where the lowered program takes no step: in a conversion between kinds of 64 bits, where a compound
assignment reads its object after a right operand that is no integer, with which neither program goes on, and in an
expression without side effects, which the lowered program evaluates when its value is there (`Hold`). -/
def msr : State × Mem → Nat
  | (.rv _ e k, _) | (.lv _ e k, _) => 3 * sz e + wt k
  | (.retRv _ k, _) | (.retLv _ k, _) => wt k
  | _ => 0

/-- The lowered program takes a step or more, or the measure of the core program decreases. -/
def Adv (c : Ctx Stmt) (a a1 b b1 : State × Mem) : Prop := Go c b b1 ∨ (b1 = b ∧ msr a1 < msr a)

/-- The core program goes on from `s` without a change of the memory `m` and without a trap, until it is in a state of
which `D` holds. -/
inductive Hold (chk : Bool) (ctx : Ctx Stmt) (D : State → Mem → Prop) (m : Mem) : State → Prop where
  | mk {s : State} (hne : ∀ v, s ≠ .retRv v []) (ht : chk = true → ¬ TrapSt ctx.dm s)
    (hs : ∀ s1 m1, step ctx s m = .ok (s1, m1) → ¬ D s1 m1 → m1 = m ∧ msr (s1, m) < msr (s, m))
    (hh : ∀ s1 m1, step ctx s m = .ok (s1, m1) → ¬ D s1 m1 → Hold chk ctx D m s1) : Hold chk ctx D m s

/-- What a condition gives: its value, or a word that is 0 if that is (`tstE`). -/
def tstW (chk : Bool) (c : Expr) : Wait := .tst (fastE .ilp32 chk c) c
/-- The expression that the lowered program evaluates for it first, -/
def tstA (chk : Bool) (c : Expr) : Expr :=
  if fastE .ilp32 chk c then wop .bor (loW .ilp32 chk c) (hiW .ilp32 chk c) else expr .ilp32 chk c
/-- and the frames that take the value. -/
def tstFr (chk : Bool) (ctx : Ctx Stmt) (env : Env) (c : Expr) : List Frame :=
  if fastE .ilp32 chk c then [] else scalarFr ctx env c

section
variable (chk : Bool) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt)

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-- The conditions on an expression of the core program. -/
structure EOk (e : Expr) : Prop where
  ok : okE .ilp32 e = true
  use : ∀ g ∈ callees (expr .ilp32 chk e), g ∈ used
  gen : ∀ g ∈ gensE .ilp32 e, g ∈ gs

/-- An expression and its translation, for a continuation that waits for its value or does not use it. -/
inductive ExpR : Wait → Expr → Expr → Prop where
  | val {e : Expr} (h : EOk chk used gs e) : ExpR (.val (kindOf e)) e (expr .ilp32 chk e)
  | drop {e : Expr} (h : EOk chk used gs e) : ExpR .drop e (expr .ilp32 chk e)
  | unused {e : Expr} (h : EOk chk used gs (unused .ilp32 e)) (h0 : okE .ilp32 e = true) :
    ExpR .drop e (expr .ilp32 chk (unused .ilp32 e))
  | tst {e : Expr} (h : okE .ilp32 e = true) (hf : fastE .ilp32 chk e = true)
    (use : ∀ g ∈ callees (wop .bor (loW .ilp32 chk e) (hiW .ilp32 chk e)), g ∈ used) (gen : ∀ g ∈ gensE .ilp32 e, g ∈ gs) :
    ExpR (.tst true e) e (wop .bor (loW .ilp32 chk e) (hiW .ilp32 chk e))
  | tstN {c e : Expr} (hk : kindOf e = kindOf c) (h : EOk chk used gs e) : ExpR (.tst false c) e (expr .ilp32 chk e)

/-- The place of a named object (§6.5.1p2). -/
def Obj (p _q : Pointer) : Prop := p.prov ≠ .empty
/-- The lvalue `l` of the lowered program designates `q` at any time. -/
def Fix (c : Ctx Stmt) (env : Env) (l : Expr) (_p q : Pointer) : Prop :=
  ∀ m k, Go0 c (.lv env l k, m) (.retLv q k, m)

/-- What a continuation may wait for while an lvalue is evaluated, in the lowered program in the environment `env`. -/
inductive LvW (chk : Bool) (c : Ctx Stmt) (env : Env) : Wait → Expr → Prop where
  | lval {e : Expr} : LvW chk c env .lval e
  | obj {e : Expr} (h : ∃ x, expr .ilp32 chk e = .var x) : LvW chk c env (.lvp Obj) e
  | fix {e : Expr} (h : fixedLv e = true) : LvW chk c env (.lvp (Fix c env (expr .ilp32 chk e))) e

/-- From the state `t` the lowered program does what the next step of the core program does, which gives a value. -/
def Mid (f : AllocId → AllocId) (m m' : Mem) (s : State) (k k' : Cont) (t : State) (W : Wait) : Prop :=
  (∀ s1 m1, step ctx s m = .ok (s1, m1) → ∃ t1 m1' f1, Go ctx' (t, m') (t1, m1') ∧ RR f1 m1 m1' ∧ Ext f m f1 m1 ∧
    RetR f1 m1.allocs.length k k' W s1 t1) ∧
  (chk = true → TrapSt ctx.dm s → Traps ctx' (t, m') m.events)

/-- What a frame does: `Ok f m φ fs W1 W` says it of the frame `φ`, which waits for `W1`, and the frames `fs`, if the
continuation below waits for `W`. -/
abbrev FrameP := (AllocId → AllocId) → Mem → Frame → List Frame → Wait → Wait → Prop

/-- The states after a step of a frame, above the continuations `k` and `k'`, which wait for `W`. -/
inductive Next (Ok : FrameP) (f : AllocId → AllocId) (m m' : Mem) (k k' : Cont) (W : Wait) : State → State → Prop where
  | ret {s t : State} (h : RetR f m.allocs.length k k' W s t) : Next Ok f m m' k k' W s t
  | mid {s t : State} (hs : ∃ v φ, s = .retRv v (φ :: k)) (h : Mid chk ctx ctx' f m m' s k k' t W) : Next Ok f m m' k
      k' W s t
  | hold {s : State} {env' : Env} {e' : Expr} (h : Hold chk ctx (fun s1 m1 => ∃ t1 m1' f1,
      Go ctx' (.rv env' e' k', m') (t1, m1') ∧ RR f1 m1 m1' ∧ Ext f m f1 m1 ∧ RetR f1 m1.allocs.length k k' W s1 t1) m s) :
    Next Ok f m m' k k' W s (.rv env' e' k')
  | rv0 {env env' : Env} {e e' : Expr} (he : EnvR f m.allocs.length env env') (h : ExpR chk used gs W e e') :
    Next Ok f m m' k k' W (.rv env e k) (.rv env' e' k')
  | rv {env env' : Env} {e e' : Expr} {φ : Frame} {fs : List Frame} {W1 : Wait} (he : EnvR f m.allocs.length env env')
    (h : ExpR chk used gs W1 e e') (hf : Ok f m φ fs W1 W) :
    Next Ok f m m' k k' W (.rv env e (φ :: k)) (.rv env' e' (fs ++ k'))
  | lv {env env' : Env} {e : Expr} {φ : Frame} {fs : List Frame} {W1 : Wait} (he : EnvR f m.allocs.length env env')
    (h : EOk chk used gs e) (hw : LvW chk ctx' env' W1 e) (hf : Ok f m φ fs W1 W) :
    Next Ok f m m' k k' W (.lv env e (φ :: k)) (.lv env' (expr .ilp32 chk e) (fs ++ k'))

/-- A frame `φ` and the frames `fs` do the same from now on, with what `Nx` says of the states after a step. -/
def FOk (Nx : (AllocId → AllocId) → Mem → Mem → Cont → Cont → Wait → State → State → Prop) : FrameP :=
  fun f0 m0 φ fs W1 W => ∀ f m m' k k' s t, Ext f0 m0 f m → RR f m m' →
    RetR f m.allocs.length (φ :: k) (fs ++ k') W1 s t →
    (∀ s1 m1, step ctx s m = .ok (s1, m1) → ∃ t1 m1' f1, Adv ctx' (s, m) (s1, m1) (t, m') (t1, m1') ∧ RR f1 m1 m1' ∧
      Ext f m f1 m1 ∧ Nx f1 m1 m1' k k' W s1 t1) ∧
    (chk = true → TrapSt ctx.dm s → Traps ctx' (t, m') m.events)

/-- A frame after which no other expression is evaluated. -/
def Ok0 : FrameP := FOk chk ctx ctx' (Next chk used gs ctx ctx' fun _ _ _ _ _ _ => False)
/-- A frame after which another expression may be evaluated. -/
def Ok1 : FrameP := FOk chk ctx ctx' (Next chk used gs ctx ctx' (Ok0 chk used gs ctx ctx'))

/-- The conditions on a statement of the core program. -/
structure SOk (rv : Bool) (s : Stmt) : Prop where
  ok : okS .ilp32 ctx.tenv rv s = true
  use : ∀ g ∈ calleesS (stmt .ilp32 chk s), g ∈ used
  gen : ∀ g ∈ gensS .ilp32 s, g ∈ gs

end

/-- A statement as `relabel` leaves it, if it is in a `switch` on a wide integer. -/
def rl : Option (List Int) → Stmt → Stmt
  | none, s => s
  | some cs, s => relabel cs s
/-- The label for `l` there. -/
def rlLab : Option (List Int) → Label → Label
  | none, l => l
  | some cs, l => reLab cs l
/-- The constants of the `case` labels of the `switch` are those of `cs`. -/
def RlOk (o : Option (List Int)) (s : Stmt) : Prop := ∀ cs, o = some cs → ∀ c ∈ s.caseLabels, c ∈ cs

section
variable (chk : Bool) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt)

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-- A statement and its translation in a function that returns a value if `rv`. -/
structure StmtR (rv : Bool) (o : Option (List Int)) (s s' : Stmt) : Prop where
  ok : SOk chk used gs ctx rv s
  lab : RlOk o s
  eq : s' = rl o (stmt .ilp32 chk s)

/-- What the continuation of a call waits for: a value of the type that the function returns. -/
def RetW (r : CType) : Wait → Prop
  | .val κ => ∀ v, KT r v → KO κ v
  | .tst false c => ∀ v, KT r v → KO (kindOf c) v
  | .drop => True
  | .main => r = I
  | _ => False

theorem RetW.same {r r' : CType} (h : sameSlot r r' = true) {W : Wait} (hw : RetW r' W) : RetW r W := by
  cases W with
  | val κ => exact fun v hv => hw v ((KT.same h).1 hv)
  | tst b c =>
    cases b with
    | false => exact fun v hv => hw v ((KT.same h).1 hv)
    | true => exact hw
  | main => exact (sameSlot_int h .int).2 hw
  | _ => exact hw

/-- What the continuation of a call of the type `fty` waits for, and the types of the parameters. -/
structure CallW (fty : CType) (ps : List CType) (W : Wait) : Prop where
  ty : tyOk fty = true
  ret : ∀ r ps' va, fty = .function r ps' va → RetW r W ∧ ps' = ps

/-- The arguments still to be evaluated. -/
structure ArgsOk (ps : List CType) (es : List Expr) : Prop where
  ok : okEs .ilp32 es = true
  fits : fitsAll .ilp32 ps es = true
  use : ∀ g ∈ calleesL (exprs .ilp32 chk es), g ∈ used
  gen : ∀ g ∈ gensEs .ilp32 es, g ∈ gs

/-- **The continuations of the two programs.** -/
inductive CR (f : AllocId → AllocId) (m : Mem) : Wait → Cont → Cont → Prop where
  | nil : CR f m .main [] []
  | fr {φ : Frame} {fs : List Frame} {W1 W : Wait} {k k' : Cont} (hw : W1.Ret) (hw' : W.Ret)
    (h : Ok1 chk used gs ctx ctx' f m φ fs W1 W)
    (hk : CR f m W k k') : CR f m W1 (φ :: k) (fs ++ k')
  -- calls
  | call1 {fty : CType} {ps : List CType} {κ : Option IntKind} {env env' : Env} {es : List Expr} {W : Wait} {k k' :
      Cont}
    (hw : CallW fty ps W) (he : EnvR f m.allocs.length env env') (ha : ArgsOk chk used gs ps es)
    (hk : CR f m W k k') : CR f m (.val κ) (.call1F fty env es :: k)
      (.call1F (ty .ilp32 fty) env' (exprs .ilp32 chk es) :: k')
  | call2 {fty : CType} {ps : List CType} {fv fw : Value} {W : Wait} {k k' : Cont}
    (hw : CallW fty ps W) (hv : VR f m.allocs.length fv fw) (hk : CR f m W k k') :
    CR f m (.args ps) (.call2F fty fv :: k) (.call2F (ty .ilp32 fty) fw :: k')
  | arg1 {env env' : Env} {e : Expr} {es : List Expr} {ps : List CType} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (ha : ArgsOk chk used gs ps (e :: es)) (hk : CR f m (.args ps) k k') :
    CR f m (.val (kindOf e)) (.arg1F env es :: k) (.arg1F env' (exprs .ilp32 chk es) :: k')
  | arg2 {v w : Value} {ps ps1 : List CType} {k k' : Cont} (hv : VR f m.allocs.length v w)
    (hf : ∀ vs, Fits ps vs → Fits ps1 (v :: vs)) (hk : CR f m (.args ps1) k k') :
    CR f m (.args ps) (.arg2F v :: k) (.arg2F w :: k')
  -- statements that wait for a value
  | exprF {rv : Bool} {k k' : Cont} (hk : CR f m (.out rv) k k') : CR f m .drop (.exprF :: k) (.exprF :: k')
  | returnF {κ : Option IntKind} {k k' : Cont} (hk : CR f m (.out true) k k') :
    CR f m (.val κ) (.returnF :: k) (.returnF :: k')
  | iteF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c : Expr} {a b a' b' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used)
    (ha : StmtR chk used gs ctx rv o a a') (hb : StmtR chk used gs ctx rv o b b') (hk : CR f m (.out rv) k k') :
    CR f m (tstW chk c) (.iteF env a b :: k) (tstFr chk ctx' env' c ++ .iteF env' a' b' :: k')
  | whileCondF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c : Expr} {b b' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env')
    (hs : StmtR chk used gs ctx rv o (.while c b) (.while (testE .ilp32 chk c) b')) (hk : CR f m (.out rv) k k') :
    CR f m (tstW chk c) (.whileCondF env c b :: k)
      (tstFr chk ctx' env' c ++ .whileCondF env' (testE .ilp32 chk c) b' :: k')
  | doWhileCondF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c : Expr} {b b' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env')
    (hs : StmtR chk used gs ctx rv o (.doWhile b c) (.doWhile b' (testE .ilp32 chk c))) (hk : CR f m (.out rv) k k') :
    CR f m (tstW chk c) (.doWhileCondF env b c :: k)
      (tstFr chk ctx' env' c ++ .doWhileCondF env' b' (testE .ilp32 chk c) :: k')
  | forCondF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c : Expr} {st : Option Expr} {b b' : Stmt} {k k' :
      Cont}
    (he : EnvR f m.allocs.length env env')
    (hs : StmtR chk used gs ctx rv o (.for (some c) st b) (.for (some (testE .ilp32 chk c))
      (st.map fun e => expr .ilp32 chk (unused .ilp32 e)) b')) (hk : CR f m (.out rv) k k') :
    CR f m (tstW chk c) (.forCondF env c st b :: k) (tstFr chk ctx' env' c ++
      .forCondF env' (testE .ilp32 chk c) (st.map fun e => expr .ilp32 chk (unused .ilp32 e)) b' :: k')
  | forStepF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c st c' st' : Option Expr} {b b' : Stmt} {k k' :
      Cont}
    (he : EnvR f m.allocs.length env env') (hs : StmtR chk used gs ctx rv o (.for c st b) (.for c' st' b'))
    (hk : CR f m (.out rv) k k') : CR f m .drop (.forStepF env c st b :: k) (.forStepF env' c' st' b' :: k')
  | switchF {rv : Bool} {env env' : Env} {kd : IntKind} {e : Expr} {b : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hkd : kindOf e = some kd) (hn : wide .ilp32 kd = false) (hch : kd.isChar =
        false)
    (hb : SOk chk used gs ctx rv b) (hk : CR f m (.out rv) k k') :
    CR f m (.val (some kd)) (.switchF env b :: k) (.switchF env' (stmt .ilp32 chk b) :: k')
  | switchW {rv : Bool} {env env' : Env} {kd : IntKind} {b : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hn : wide .ilp32 kd = true) (hl : b.caseLabels.length < 2147483647)
    (hg : Gen.sel b.caseLabels ∈ gs)
    (hb : SOk chk used gs ctx rv b) (hk : CR f m (.out rv) k k') :
    CR f m (.val (some kd)) (.switchF env b :: k)
      (arg1 env' ((Gen.sel b.caseLabels).ty .ilp32) ((ctx'.funPtrs.lookup (Gen.sel b.caseLabels).name).getD .null) ++
        .switchF env' (relabel b.caseLabels (stmt .ilp32 chk b)) :: k')
  -- the end of a statement
  | catchF {rv : Bool} {o : Option (List Int)} {env env' : Env} {s s' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hs : StmtR chk used gs ctx rv o s s') (hk : CR f m (.out rv) k k') :
    CR f m (.out rv) (.catchF env s :: k) (.catchF env' s' :: k')
  | seqF {rv : Bool} {o : Option (List Int)} {env env' : Env} {s s' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hs : StmtR chk used gs ctx rv o s s') (hk : CR f m (.out rv) k k') :
    CR f m (.out rv) (.seqF env s :: k) (.seqF env' s' :: k')
  | whileF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c c' : Expr} {b b' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hs : StmtR chk used gs ctx rv o (.while c b) (.while c' b'))
    (hk : CR f m (.out rv) k k') : CR f m (.out rv) (.whileF env c b :: k) (.whileF env' c' b' :: k')
  | doWhileF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c c' : Expr} {b b' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hs : StmtR chk used gs ctx rv o (.doWhile b c) (.doWhile b' c'))
    (hk : CR f m (.out rv) k k') : CR f m (.out rv) (.doWhileF env b c :: k) (.doWhileF env' b' c' :: k')
  | forF {rv : Bool} {o : Option (List Int)} {env env' : Env} {c st c' st' : Option Expr} {b b' : Stmt} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (hs : StmtR chk used gs ctx rv o (.for c st b) (.for c' st' b'))
    (hk : CR f m (.out rv) k k') : CR f m (.out rv) (.forF env c st b :: k) (.forF env' c' st' b' :: k')
  | switchBodyF {rv : Bool} {k k' : Cont} (hk : CR f m (.out rv) k k') :
    CR f m (.out rv) (.switchBodyF :: k) (.switchBodyF :: k')
  | blockF {rv : Bool} {ids : List AllocId} {k k' : Cont}
    (hi : ∀ id ∈ ids, ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) (hk : CR f m (.out rv) k k') :
    CR f m (.out rv) (.blockF ids :: k) (.blockF (ids.map f) :: k')
  | retF {fd : FunDef} {ids : List AllocId} {W : Wait} {k k' : Cont}
    (hok : okFn .ilp32 ctx.tenv ctx.mainName fd = true)
    (hi : ∀ id ∈ ids, ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) (hw : RetW fd.ret W) (hk : CR f m W k k') :
    CR f m (.out (fd.ret != .void)) (.retF fd ids :: k) (.retF (fn .ilp32 chk fd) (ids.map f) :: k')

/-- **The states of the two programs.** -/
inductive StR (f : AllocId → AllocId) (m m' : Mem) : State → State → Prop where
  | fin {v w : Value} (h : KO (some .int) v) (hv : VR f m.allocs.length v w) : StR f m m' (.retRv v []) (.retRv w [])
  | next {k k' : Cont} {W : Wait} {s t : State} (hw : W.Ret) (hk : CR chk used gs ctx ctx' f m W k k')
    (h : Next chk used gs ctx ctx' (Ok1 chk used gs ctx ctx') f m m' k k' W s t) : StR f m m' s t
  | args {env env' : Env} {es : List Expr} {ps : List CType} {k k' : Cont} (he : EnvR f m.allocs.length env env')
    (h : ArgsOk chk used gs ps es) (hk : CR chk used gs ctx ctx' f m (.args ps) k k') :
    StR f m m' (.args env es k) (.args env' (exprs .ilp32 chk es) k')
  | retArgs {vs ws : List Value} {ps : List CType} {k k' : Cont} (hv : VRs f m.allocs.length vs ws) (hf : Fits ps vs)
    (hk : CR chk used gs ctx ctx' f m (.args ps) k k') : StR f m m' (.retArgs vs k) (.retArgs ws k')
  | call {fty : CType} {ps : List CType} {fv fw : Value} {vs ws : List Value} {W : Wait} {k k' : Cont}
    (hw : CallW fty ps W) (hfv : VR f m.allocs.length fv fw) (hv : VRs f m.allocs.length vs ws)
    (hf : Fits ps vs) (hk : CR chk used gs ctx ctx' f m W k k') :
    StR f m m' (.call fty fv vs k) (.call (ty .ilp32 fty) fw ws k')
  | stmt {rv : Bool} {o : Option (List Int)} {env env' : Env} {s s' : Stmt} {tgt : Option Label} {k k' : Cont}
    (he : EnvR f m.allocs.length env env') (h : StmtR chk used gs ctx rv o s s')
    (ht : ∀ l, tgt = some l → s.hasLabel l = true ∧ ∀ cs, o = some cs → ∀ c, l = .caseOf c → c ∈ cs)
    (hk : CR chk used gs ctx ctx' f m (.out rv) k k') : StR f m m' (.stmt env s tgt k) (.stmt env' s' (tgt.map (rlLab
        o)) k')
  | out {rv : Bool} {o o' : Outcome} {k k' : Cont} (h : OutR f m.allocs.length o o')
    (hr : ∀ v, o = .ret (some v) → rv = true) (hk : CR chk used gs ctx ctx' f m (.out rv) k k') :
    StR f m m' (.out o k) (.out o' k')

/-- **The relation of the simulation**: the memories are related and so are the states, or both programs have ended,
with the same status and the same events. -/
def Rel (a b : State × Mem) : Prop :=
  (∃ f, RR f a.2 b.2 ∧ StR chk used gs ctx ctx' f a.2 b.2 a.1 b.1) ∨
    ∃ x, a.1 = .retRv (.int .int x) [] ∧ b.1 = .retRv (.int .int x) [] ∧ b.2.events = a.2.events

end

end safecc.Front.Wide
