-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Check
import safecc.Front.Elab.Basic

/-!
# Checks for pointers that move

For the safe profile the elaborator checks indices, counts and null pointers
(`Front.Elab.guardIndex`, `guardCount`, `nullGuard`) where it meets them. What a pointer that
moves needs (`docs/planning/07-safe-profile.md`, stage 35) depends on where it
points at that place of the program, which the check of the profile follows
(`Safe.Fact`). So its checks are put in by a pass over the core program, that asks
the check at each place what it knows (`Safe.mvMove`) and tries the checks that may
make up for the rest, the cheapest first. Nothing rests on this pass: the check looks
at the program it gives (`Safe.check`), and so does the comparison with the program without
checks (`Front.Guard.relProgram`).
-/

namespace safecc.Front.Moves

open safecc.C safecc.Safe
open safecc.Front.Elab (ptrdiffKind)

/-- What the pass has of the program. -/
structure Env where
  dm : DataModel
  tenv : TypeEnv
  funs : List FunDef
  globs : Scope
  dev : Nat → Nat → Bool
  outs : Sig
  /-- The pairs of pointers `x` and `y` for which the conditions of the statements around
  say `x < y`, if `x` is not after `y`. Only such a pointer is checked against another one
  (`conds`): `y` need not be the end of the array, so the check could end a program that
  has a meaning. -/
  less : List (Ident × Ident) := []
  /-- The pointers that hold the end of a counted array while the function runs. -/
  ends : List Ident := []
  /-- The parameters, each with its function, that may have more elements than the constant
  that the calls show (`Front.Sizes`): an index is not checked against it, since that could
  end a program that has a meaning. -/
  loose : List (Ident × Ident) := []
  /-- The function. -/
  fname : Ident := ""

/-- Whether an expression of `s` assigns the object `x`. -/
def sets (x : Ident) (s : Stmt) : Bool :=
  stmtAny (fun e => match e with
    | .assign _ (.var y) _ | .assignOp _ _ _ _ (.var y) _ | .ptrAssignAdd _ _ (.var y) _ => y == x
    | _ => false) s

/-- What is known after `s`: nothing of what it assigns. -/
def Env.after (E : Env) (s : Stmt) : Env :=
  { E with less := E.less.filter fun r => !sets r.1 s && !sets r.2 s }

/-- What is known in the expression `e`: nothing of two pointers that it moves both. -/
def Env.enter (E : Env) (e : Expr) : Env :=
  { E with less := E.less.filter fun r => !(sets r.1 (.expr e) && sets r.2 (.expr e)) }

/-- What is known where the value of `c` is not zero. -/
def Env.given (E : Env) (c : Expr) : Env :=
  let E := E.after (.expr c)
  { E with less := (pairs c).filter (fun r => !sets r.1 (.expr c) && !sets r.2 (.expr c)) ++ E.less }
where
  pairs : Expr → List (Ident × Ident)
    | .ptrCmp .lt (.load _ (.var x)) (.load _ (.var y)) | .ptrCmp .gt (.load _ (.var y)) (.load _ (.var x)) => [(x, y)]
    -- a pointer that is not after another one (`Fact.upto`) and is not that one, is before it
    | .ptrCmp .ne (.load _ (.var x)) (.load _ (.var y)) => [(x, y), (y, x)]
    | .logAnd a b => pairs a ++ pairs b
    | _ => []

/-- `1 / (c), e`: the program ends where `c` is zero (§6.5.5p5). -/
def assert (c e : Expr) : Expr := .comma (.binop .div .int (.intConst .int 1) c) e

/-- The pointer `x` checked not to be null. -/
def nonNull (t : CType) (x : Ident) : Expr :=
  assert (.ptrCmp .ne (.load t (.var x)) (.nullPtr t)) (.load t (.var x))

/-- The two pointers `a` and `b`, which are to be elements of one array (§6.5.6p9,
§6.5.8p5), without and with a check that they are not null. -/
def withNull (a b : Expr) : List (Expr × Expr) :=
  let nn (e : Expr) : Expr := match e with
    | .load t (.var x) => nonNull t x
    | e => e
  [(a, b), (nn a, b), (a, nn b), (nn a, nn b)]

/-- The part of the object `lv` of the type `T` that has the type `U` and the offset
`o`, by its members and elements. -/
def pathTo (dm : DataModel) (tenv : TypeEnv) : Nat → Expr → CType → CType → Nat → Option Expr
  | 0, _, _, _, _ => none
  | n + 1, lv, T, U, o =>
    if T = U ∧ o = 0 then some lv else
    match T with
    | .composite ck tag =>
      match tenv.find? ck tag with
      | some ci => ci.decl.members.findSome? fun m =>
          match memberOffset? tenv ck tag m.name with
          | some (mo, tm) => if mo ≤ o then pathTo dm tenv n (.member lv ck tag m.name) tm U (o - mo) else none
          | none => none
      | none => none
    | .array t k =>
      match sizeAlign dm tenv t with
      | some (s, _) =>
        if o / s < k then
          pathTo dm tenv n (.deref (.ptrAdd t (.decay lv) (.intConst (ptrdiffKind dm) (o / s : Nat)))) t U (o % s)
        else none
      | none => none
    | _ => none

/-- The type in which an index of the type `ki` is checked against a count of the type `kc`: `ptrdiff_t`, or `long long` if
one of them is longer, as on RV32 (`Elab.guardIndex`, `Elab.guardCount`). The conversion to a shorter type would change the
value before the check (§6.3.1.3p3). -/
def checkKind (dm : DataModel) (ki kc : IntKind) : IntKind :=
  let pd := ptrdiffKind dm
  if dm.sizeOf ki ≤ dm.sizeOf pd ∧ dm.sizeOf kc ≤ dm.sizeOf pd then pd else .llong

/-- `i` checked to be from 0 to `top`, of the type `k` (`checkKind`, `Elab.guardIndex`). -/
def guardTo (k : IntKind) (i top : Expr) : Expr :=
  .binop .sub k (.binop .add k (.binop .shl k i (.intConst .int 0)) top) top

/-- `max - c`, for `guardTo` in the type `pd` with the count `c` of the type `kc`. -/
def topOf (dm : DataModel) (pd : IntKind) (c : Ident) (kc : IntKind) (strict : Bool) : Expr :=
  let n : Expr := if kc = pd then .load (.int kc) (.var c) else .cast (.int kc) (.int pd) (.load (.int kc) (.var c))
  .binop .sub pd (.intConst pd (dm.maxValue pd)) (if strict then .binop .sub pd n (.intConst pd 1) else n)

/-- The integer `i` of the type `ki` in the type `pd` of a check (`checkKind`). -/
def toDiff (dm : DataModel) (pd ki : IntKind) (i : Expr) : Expr :=
  if ki = pd then i else match i with
    | .intConst _ v => if dm.inRange pd v then .intConst pd v else .cast (.int ki) (.int pd) i
    | _ => .cast (.int ki) (.int pd) i

/-- `-c` as a constant, for a constant `c`, maybe converted. -/
def negConst (dm : DataModel) (i : Expr) : Expr :=
  match i with
  | .unop .neg _ (.intConst _ c) | .unop .neg _ (.cast _ _ (.intConst _ c))
  | .cast _ _ (.unop .neg _ (.intConst _ c)) => .intConst (ptrdiffKind dm) (-c)
  | i => i

/-- `i` without the check of the elaborator. -/
def unguard : Expr → Expr
  | .binop .sub _ (.binop .add _ (.binop .shl _ i (.intConst _ 0)) c) c' =>
    match c, c' with
    | .intConst .., .intConst .. | .binop .sub .., .binop .sub .. => i
    | _, _ => .binop .sub .int i (.intConst .int 0)
  | e => e

/-- The end of the array a fact names (`true`), or its first element, and the pointers
that are behind the pointer it is about. -/
def bounds (E : Env) (Γ : Scope) (te : CType) (last : Bool) : Fact → Option Expr
  | .arr r _ _ _ =>
    match r.sub, r.off with
    | .array _ n, some o => (pathTo E.dm E.tenv 16 (.var r.root) r.ty r.sub o).map fun lv =>
        if last then .ptrAdd te (.decay lv) (.intConst (ptrdiffKind E.dm) n) else .decay lv
    | _, _ => none
  | .base x _ c _ _ =>
    match Γ.find x, Γ.find c with
    | some w, some wc =>
      if last then
        let pd := checkKind E.dm wc.kind wc.kind
        some (.ptrAdd te (nonNull w.ty x) (guardTo pd (toDiff E.dm pd wc.kind (.load (.int wc.kind) (.var c)))
          (topOf E.dm pd c wc.kind false)))
      else some (nonNull w.ty x)
    | _, _ => none
  | .upto x .. => if last then (Γ.find x).map fun w => .load w.ty (.var x) else none
  | _ => none

/-- `n - i + d` as an expression of the type `t`. -/
def linE (n : Ident) (i : Option Ident) (t : IntKind) (d : Int) : Expr :=
  let ld (x : Ident) : Expr := .load (.int t) (.var x)
  let a := match i with
    | some i => .binop .sub t (ld n) (ld i)
    | none => ld n
  if d = 0 then a else if 0 < d then .binop .add t a (.intConst t d) else .binop .sub t a (.intConst t (-d))

/-- The conditions under which there are `c + 1` elements from the pointer `x` on, for each
fact the check knows of it, or, if `c` is negative, elements before it. -/
def conds (E : Env) (Γ : Scope) (x : Ident) (te : CType) (c : Int) : List (List Expr) :=
  match Γ.find x with
  | some w =>
    let p : Expr := .load w.ty (.var x)
    let far (f : Fact) : Bool := match f with | .upto .. => true | _ => false
    -- a pointer that is known to be after this one, or before it
    let less := if c = 0 then w.facts.filter fun f => match f with
        | .upto y .. => E.less.contains (x, y)
        | _ => false
      else []
    let less := less ++ if 0 ≤ c then w.facts.filter fun f => match f with
        | .upto y .. => E.ends.contains y
        | _ => false
      else []
    let back : List (List Expr) := if c = -1 then E.less.filterMap fun r =>
        if r.2 = x then (Γ.find r.1).bind fun v =>
          if v.facts.any fun f => match f with | .upto y .. => y == x | _ => false then
            some [.ptrCmp .lt (.load v.ty (.var r.1)) p]
          else none
        else none
      else []
    back ++ (less ++ w.facts.filter (!far ·)).filterMap fun f =>
      if 0 ≤ c then
        match f with
        | .lin n _ i t d _ => some [.cmp .ge t (linE n (i.map (·.1)) t d) (.intConst t (c + 1))]
        | f => (bounds E Γ te true f).map fun b =>
            (List.range (c.toNat + 1)).map fun (j : Nat) =>
              .ptrCmp .lt (if j = 0 then p else .ptrAdd te p (.intConst (ptrdiffKind E.dm) j)) b
      else (bounds E Γ te false f).map fun b => [.ptrCmp .lt b p]
  | none => []

/-- The variants of the pointer `e` to `te` with a check before it, the one without a
check first. -/
def variants (E : Env) (Γ : Scope) (need : Bool) : Expr → List Expr
  | .cast s d e => (variants E Γ need e).map (.cast s d)
  | .addrOf (.deref e) => (variants E Γ need e).map fun e => .addrOf (.deref e)
  | .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load _ (.var x)) (.nullPtr _))) (.load t (.var y)) =>
    let e : Expr := .load t (.var y)
    if x = y then e :: (conds E Γ x (match t with | .pointer _ U => U | _ => .void) 0).map (fun cs => cs.foldr assert e)
    else [e]
  | .load t (.var x) =>
    let e : Expr := .load t (.var x)
    e :: (conds E Γ x (match t with | .pointer _ U => U | _ => .void) 0).map (fun cs => cs.foldr assert e)
  | .ptrAssignAdd te post (.var x) g =>
    match g with
    | .intConst _ c =>
      let e : Expr := .ptrAssignAdd te post (.var x) g
      let c := if 0 < c then (if need && !post then c else c - 1) else c
      e :: (conds E Γ x te c).map (fun cs => cs.foldr assert e)
    | .unop .neg _ (.intConst k c) | .unop .neg _ (.cast _ _ (.intConst k c)) =>
      let e : Expr := .ptrAssignAdd te post (.var x) (.intConst (ptrdiffKind E.dm) (-c))
      let _ := k
      e :: (conds E Γ x te (-c)).map (fun cs => cs.foldr assert e)
    | _ => [.ptrAssignAdd te post (.var x) g]
  | .ptrAdd te b g =>
    let i := negConst E.dm (unguard g)
    match b with
    | .decay lv =>
      match fixLv E.dm E.tenv Γ lv with
      | some r =>
        match r.sub, i, stillInt E.dm Γ i with
        | .array _ _, .intConst _ v, _ =>
          let pd := ptrdiffKind E.dm
          [.ptrAdd te b g, .ptrAdd te b (.intConst pd v)]
        | .array _ n, _, some ki =>
          let pd := checkKind E.dm ki ki
          let c : Int := E.dm.maxValue pd - (if need then (n : Int) - 1 else n)
          [.ptrAdd te b g, .ptrAdd te b (guardTo pd (toDiff E.dm pd ki i) (.intConst pd c))]
        | _, _, _ => [.ptrAdd te b g]
      | none => [.ptrAdd te b g]
    | b =>
      match ptrVar b with
      | some x =>
        match Γ.find x with
        | some w =>
          let p : Expr := .load w.ty (.var x)
          let pd := ptrdiffKind E.dm
          match i with
          | .intConst _ v =>
            let e : Expr := .ptrAdd te p (.intConst pd v)
            let nn : List Expr := w.facts.filterMap fun f => match f with
              | .lin n _ none t 0 _ =>
                  let k := checkKind E.dm t t
                  some (.ptrAdd te (nonNull w.ty x) (guardTo k (.intConst k v) (topOf E.dm k n t need)))
              | _ => none
            .ptrAdd te b g :: e :: (conds E Γ x te (if need then v else v - 1)).map (fun cs => cs.foldr assert e) ++ nn
          | i =>
            match stillInt E.dm Γ i with
            | some ki =>
              let cs : List (Ident × IntKind) := match w.mv, w.cnt with
                | none, some c => ((Γ.find c).map fun wc => (c, wc.kind)).toList
                | _, _ => w.facts.filterMap fun f => match f with
                    | .lin n _ none t d _ => if 0 ≤ d then some (n, t) else none
                    | _ => none
              .ptrAdd te b g :: cs.map fun c =>
                let k := checkKind E.dm ki c.2
                .ptrAdd te (nonNull w.ty x) (guardTo k (toDiff E.dm k ki i) (topOf E.dm k c.1 c.2 need))
            | none => [.ptrAdd te b g]
        | none => [.ptrAdd te b g]
      | none => [.ptrAdd te b g]
  | e => [e]

/-- The pointer `e` with the check that the check of the profile needs to know
where it points, and, if `need`, that there is an element; `e` if there is none. -/
def point (E : Env) (Γ : Scope) (need : Bool) (e : Expr) : Expr :=
  match (variants E Γ need e).find? fun v => match mvMove E.dm E.tenv Γ v with
    | some (V, Δ) => !need || (V.elem E.dm E.tenv Δ).isSome
    | none => false with
  | some v => v
  | none => e

/-- The arguments `es` of a call of `fd` for the parameters `ps`: a pointer that moves with a
check that there is an element, or, for a parameter declared with `__counted_by`, with the
one after which the check knows that there are as many as the count says (`mvArg`). The
arguments of the call are `all`. -/
def argsOf (E : Env) (Γ : Scope) (fd : FunDef) (all : List Expr) : List (Ident × CType) → List Expr → List Expr
  | p :: ps, e :: es =>
    let Δ := if all.all still then Γ.still else Γ
    (match p.2 with
      | .pointer q U =>
        if fd.counts.any fun c => c.1 == p.1 then
          match (variants E Γ false e).find? fun v =>
            (mvArg E.dm E.tenv Δ q U (argNeed E.dm fd all p) v).isSome with
          | some v => v
          | none => point E Γ false e
        else point E Γ true e
      | _ => e) :: argsOf E Γ fd all ps es
  | _, es => es

/-- The scope after `e`, as the check has it. -/
def after (E : Env) (Γ : Scope) (e : Expr) : Scope :=
  match chkRv E.dm E.tenv E.funs E.globs E.dev E.outs Γ e with
  | .ok r => r.2
  | .error _ => match mvMove E.dm E.tenv Γ e with
    | some r => r.2
    | none => Γ

mutual

/-- The rvalue `e` with checks. -/
def rv (E : Env) (Γ : Scope) : Expr → Expr
  | .load t lv => .load t (lval E Γ lv)
  | .addrOf lv => .addrOf (lval E Γ lv)
  | .decay lv => .decay (lval E Γ lv)
  | .unop o k e => .unop o k (rv E Γ e)
  | .lnot e => .lnot (rv E Γ e)
  | .cast s d e => .cast s d (rv E Γ e)
  | .binop o k a b => let a := rv E Γ a; .binop o k a (rv E (after E Γ a) b)
  | .cmp o k a b => let a := rv E Γ a; .cmp o k a (rv E (after E Γ a) b)
  | .ptrCmp o a b =>
    if (ptrOpd a).isSome && (ptrOpd b).isSome then
      -- `<` of two pointers into the elements of one parameter
      if mvCmp E.dm E.tenv Γ o a b then .ptrCmp o a b else
      match a with
      | .load t (.var x) => if mvCmp E.dm E.tenv Γ o (nonNull t x) b then .ptrCmp o (nonNull t x) b else .ptrCmp o a b
      | _ => .ptrCmp o a b
    else
      match (withNull (point E Γ false (rv E Γ a)) (point E Γ false (rv E Γ b))).find? fun r =>
          mvCmp E.dm E.tenv Γ o r.1 r.2 with
      | some r => .ptrCmp o r.1 r.2
      | none => .ptrCmp o (rv E Γ a) (rv E Γ b)
  | .ptrAdd t a b => let a := rv E Γ a; .ptrAdd t a (rv E (after E Γ a) b)
  | .ptrDiff t a b =>
    let a := point E Γ false (rv E Γ a)
    let b := point E Γ false (rv E Γ b)
    match (withNull a b).find? fun r => mvDiff E.dm E.tenv Γ t r.1 r.2 with
    | some r => .ptrDiff t r.1 r.2
    | none => .ptrDiff t a b
  | .logAnd a b => let a' := rv E Γ a; .logAnd a' (rv ((E.given a).enter b) (after E Γ a') b)
  | .logOr a b => let a' := rv E Γ a; .logOr a' (rv (E.after (.expr a)) (after E Γ a') b)
  | .cond c a b =>
    let c' := rv E Γ c
    let Δ := after E Γ c'
    .cond c' (rv (E.given c) Δ a) (rv (E.after (.expr c)) Δ b)
  | .assign t lv e =>
    match t, lv with
    | .pointer .., .var _ => .assign t lv (point E Γ false (rv E Γ e))
    | _, _ =>
      let lv := lval E Γ lv
      .assign t lv (rv E (afterLv E Γ lv) e)
  | .assignOp l o k p lv e =>
    let lv := lval E Γ lv
    .assignOp l o k p lv (rv E (afterLv E Γ lv) e)
  | .ptrAssignAdd t p lv e => point E Γ false (.ptrAssignAdd t p lv (rv E Γ e))
  | .vstore k lv e => .vstore k lv (rv E Γ e)
  | .comma a b => let a' := rv E Γ a; .comma a' (rv (E.after (.expr a)) (after E Γ a') b)
  | .call t f args =>
    let as := rvs E Γ args
    match f with
    | .funcAddr g => match E.funs.find? (·.name == g) with
      | some fd => .call t f (argsOf E Γ fd as fd.params as)
      | none => .call t f as
    | _ => .call t f as
  | e => e
termination_by structural e => e

/-- The arguments of a call with checks. -/
def rvs (E : Env) (Γ : Scope) : List Expr → List Expr
  | [] => []
  | e :: es => let e := rv E Γ e; e :: rvs E (after E Γ e) es
termination_by structural es => es

/-- The lvalue `lv` with checks. -/
def lval (E : Env) (Γ : Scope) : Expr → Expr
  -- an element of a parameter with a constant number of elements (`Safe.szOf`)
  | .deref (.ptrAdd te (.load T (.var x)) g) =>
    let g := rv E Γ g
    let e : Expr := .ptrAdd te (.load T (.var x)) g
    let sized : Option Nat := match Γ.find x with
      | some w => if w.mv.isNone && !E.loose.contains (E.fname, x) then w.cnt.bind szOf else none
      | none => none
    match sized, unguard g, chkRv E.dm E.tenv E.funs E.globs E.dev E.outs Γ (unguard g) with
    | some n, .intConst _ v, _ =>
      if 0 ≤ v ∧ v < (n : Int) then .deref (.ptrAdd te (.load T (.var x)) (.intConst (ptrdiffKind E.dm) v))
      else .deref (point E Γ true e)
    | some n, i, .ok (.int ki, _) =>
      let pd := checkKind E.dm ki ki
      .deref (.ptrAdd te (.load T (.var x)) (guardTo pd (toDiff E.dm pd ki i) (.intConst pd (E.dm.maxValue pd - ((n : Int) - 1)))))
    | _, _, _ => .deref (point E Γ true e)
  | .deref e =>
    let e := rv E Γ e
    .deref (point E Γ true e)
  | .member lv k t f => .member (lval E Γ lv) k t f
  | e => e
termination_by structural e => e

/-- The scope after the lvalue `lv`, as the check has it. -/
def afterLv (E : Env) (Γ : Scope) (lv : Expr) : Scope :=
  match chkLv E.dm E.tenv E.funs E.globs E.dev E.outs Γ lv with
  | .ok r => r.2
  | .error _ => Γ

end

/-- The scope after the statement `s`, if it completes. -/
def next (E : Env) (ret : Ty) (Γ : Scope) (s : Stmt) : Scope :=
  match chkStmt E.dm E.tenv E.funs E.globs E.dev E.outs ret [] Γ s with
  | .ok o => o.norm.getD Γ
  | .error _ => match s with
    | .expr e => after E Γ e
    | _ => Γ.mapMv fun _ => []

/-- A loop with checks: `go` gives it for the scope an iteration starts in, `run`
the scope in which an iteration of it ends. -/
def loop (go : Scope → Stmt) (run : Stmt → Scope → Except String Flow) (Γ : Scope) : Nat → Scope → Stmt
  | 0, Δ => go Δ
  | n + 1, Δ =>
    let s := go Δ
    let Δ' := Γ.loopHead (run s) 8
    if Δ' = Δ then s else loop go run Γ n Δ'

/-- The statement `s` of a function that returns `ret` with checks, where the scope is
`Γ`. -/
def stmt (E : Env) (ret : Ty) (Γ : Scope) : Stmt → Stmt
  | .expr e => .expr (rv (E.enter e) Γ e)
  | .seq a b => let a' := stmt E ret Γ a; .seq a' (stmt (E.after a) ret (next E ret Γ a') b)
  | .ite c a b =>
    let c' := rv (E.enter c) Γ c
    let Δ := after E Γ c'
    .ite c' (stmt (E.given c) ret Δ a) (stmt (E.after (.expr c)) ret Δ b)
  | .while c b =>
    let E := E.after (.while c b)
    loop (fun Δ => let c' := rv (E.enter c) Δ c; .while c' (stmt (E.given c) ret (after E Δ c') b))
      (fun s Δ => match s with
        | .while c b => iter E ret Δ (some c) none b
        | _ => .ok none) Γ 6 Γ
  | .doWhile b c =>
    let E := E.after (.doWhile b c)
    loop (fun Δ => let b := stmt E ret Δ b; .doWhile b (rv (E.enter c) (next E ret Δ b) c))
      (fun s Δ => match s with
        | .doWhile b c => iter E ret Δ none (some c) b
        | _ => .ok none) Γ 6 Γ
  | .for c st b =>
    let E := E.after (.for c st b)
    loop (fun Δ =>
        let c' := c.map (rv (c.elim E E.enter) Δ)
        let Δ1 := match c' with | some c => after E Δ c | none => Δ
        let b' := stmt (c.elim E E.given) ret Δ1 b
        .for c' (st.map (rv E (next E ret Δ1 b'))) b')
      (fun s Δ => match s with
        | .for c st b => iter E ret Δ c st b
        | _ => .ok none) Γ 6 Γ
  | .return (some e) => .return (some (rv (E.enter e) Γ e))
  | .block ds b =>
    let E := { E with less := E.less.filter fun r => !ds.any fun d => d.1 == r.1 || d.1 == r.2 }
    match declVars E.dm E.tenv false ds with
    | .ok vs => .block ds (stmt E ret (moveVars E.dm E.tenv Γ b (cellsIn E.outs.stat E.funs E.globs Γ b ds) vs ++ Γ) b)
    | .error _ => .block ds b
  | .labeled l s => .labeled l (stmt { E with less := [] } ret Γ s)
  | .switch k e b => let e := rv (E.enter e) Γ e; .switch k e (stmt { E with less := [] } ret (after E Γ e) b)
  | s => s
where
  iter (E : Env) (ret : Ty) (Δ : Scope) (c st : Option Expr) (b : Stmt) : Except String Flow := do
    let chk := chkRv E.dm E.tenv E.funs E.globs E.dev E.outs
    let Δ1 ← chkCond E.dm E.tenv E.funs E.globs E.dev E.outs Δ c
    let ob ← chkStmt E.dm E.tenv E.funs E.globs E.dev E.outs ret [] Δ1 b
    match st, ← Flow.meet ob.norm ob.cont with
    | some st, some Γs => do .ok (some (← chk Γs st).2)
    | _, f => .ok f

/-- Whether the statement has an expression of a kind that this pass may put a check
to: a pointer that is moved, subtracted, compared by `<` or the like, or added to, or
`*p` for one of the parameters `counted`, declared with `__counted_by`. -/
def needs (counted : List Ident) (s : Stmt) : Bool :=
  stmtAny (fun e => match e with
    | .ptrAssignAdd .. | .ptrDiff .. => true
    | .ptrCmp op _ _ => op != .eq && op != .ne
    | .ptrAdd _ a _ => (ptrVar a).isSome
    | .assign (.pointer _ _) (.var _) e => isPtrAdd e
    | .deref e => !counted.isEmpty && (ptrVar e).any counted.contains
    | _ => false) s

/-- The assignments `x = e` of `s` that are statements. -/
def assigns : Stmt → List (Ident × Expr)
  | .expr (.assign _ (.var x) e) => [(x, e)]
  | .seq a b | .ite _ a b => assigns a ++ assigns b
  | .while _ s | .doWhile s _ | .for _ _ s | .block _ s | .labeled _ s | .switch _ _ s => assigns s
  | _ => []

/-- The pointers `y` of a function with the body `s` whose one assignment is `y = x + n`
for a parameter `x` counted by `n`. -/
def endsOf (counts : List (Ident × Ident)) (s : Stmt) : List Ident :=
  let as := assigns s
  as.filterMap fun a =>
    let whole : Bool := match a.2 with
      | .ptrAdd _ b g => match unguard g, ptrVar b with
        | .load _ (.var n), some x | .cast _ _ (.load _ (.var n)), some x => counts.contains (x, n)
        | _, _ => false
      | _ => false
    let moved := stmtAny (fun e => match e with
      | .ptrAssignAdd _ _ (.var y) _ => y == a.1
      | _ => false) s
    if whole && !moved && (as.filter (·.1 == a.1)).length == 1 then some a.1 else none

/-- The function `fd` with the checks for its pointers that move. -/
def function (E : Env) (fd : FunDef) : FunDef :=
  let E := { E with fname := fd.name }
  match Ty.ofCType fd.ret, declVars E.dm E.tenv true fd.params with
  | some ret, .ok ps =>
    let ps := moveParams E.dm E.tenv fd.counts fd.body (E.outs.stat fd.name) ((ps.map (Var.count fd.counts)).map (Var.outify (E.outs fd.name)))
    if needs (fd.counts.map (·.1)) fd.body then
      let Γ := Scope.placeLin (ps ++ E.globs)
      let b := stmt E ret Γ fd.body
      { fd with body :=
          match endsOf fd.counts fd.body, chkStmt E.dm E.tenv E.funs E.globs E.dev E.outs ret [] Γ b with
          -- checks against the pointer that is the end, where those against the count do not
          -- tell enough
          | y :: ys, .error _ => stmt { E with ends := y :: ys } ret Γ fd.body
          | _, _ => b }
    else fd
  | _, _ => fd

/-- The program `p`, elaborated for the safe profile, with the checks for the
pointers that move. -/
def program (t : safecc.Target) (p : Program) (dev : Nat → Nat → Bool := fun _ _ => false)
    (loose : List (Ident × Ident) := []) : Program :=
  match typeEnv t.dataModel p.composites with
  | .ok tenv =>
    match globScope t.dataModel tenv p.funs p.globals with
    | .ok G =>
      let S := statsOf p.funs G
      let E : Env := { dm := t.dataModel, tenv, funs := p.funs, globs := G, dev, outs := { outs := fun _ => [], stat := statIn S }, loose }
      { p with funs := p.funs.map (function E) }
    | .error _ => p
  | .error _ => p

end safecc.Front.Moves
