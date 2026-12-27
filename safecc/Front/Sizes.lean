-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Moves
import safecc.Front.Calls
import safecc.Front.Wide.Program
import safecc.Front.Elab.Link
import safecc.Front.Guard.Rel

/-!
# How many elements a parameter points to, from the calls

A parameter of pointer type that is indexed needs a number of elements
(`docs/planning/07-safe-profile.md`, stage 39). Where every call passes a pointer to a constant number of
them, that number is a fact of the program, which the source does not say. This pass
finds such parameters and writes the number into `FunDef.counts`, as a count that is a
constant (`Safe.szName`): what `T a[static N]` declares (§6.7.6.3p7).

Nothing rests on this pass. It proposes, and the check (`Safe.check`) asks at
each call that the argument has the elements, as for a declared count.
-/

namespace safecc.Front.Sizes

open safecc.C safecc.Safe

/-! ## The expressions of a function -/

mutual
/-- The expressions in `e`, and `e`. -/
def subs (e : Expr) : List Expr :=
  e :: match e with
    | .intConst .. | .nullPtr _ | .funcAddr _ | .var _ => []
    | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
    | .cast _ _ e | .vload _ e => subs e
    | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b
    | .logAnd a b | .logOr a b | .assign _ a b | .assignOp _ _ _ _ a b | .ptrAssignAdd _ _ a b
    | .vstore _ a b | .comma a b => subs a ++ subs b
    | .cond c a b => subs c ++ subs a ++ subs b
    | .call _ f args => subs f ++ subsAll args
termination_by structural e

def subsAll (es : List Expr) : List Expr :=
  match es with
  | [] => []
  | e :: es => subs e ++ subsAll es
termination_by structural es
end

/-- The expressions in a statement. -/
def stmtSubs : Stmt → List Expr
  | .expr e | .return (some e) => subs e
  | .seq a b => stmtSubs a ++ stmtSubs b
  | .ite c a b => subs c ++ stmtSubs a ++ stmtSubs b
  | .while c a | .doWhile a c | .switch _ c a => subs c ++ stmtSubs a
  | .for c st a => (c.map subs).getD [] ++ (st.map subs).getD [] ++ stmtSubs a
  | .block _ a | .labeled _ a => stmtSubs a
  | _ => []

/-- The objects a statement declares. -/
def decls : Stmt → List (Ident × CType)
  | .seq a b | .ite _ a b => decls a ++ decls b
  | .while _ a | .doWhile a _ | .switch _ _ a | .for _ _ a | .labeled _ a => decls a
  | .block ds a => ds ++ decls a
  | _ => []

/-- A function with its expressions. -/
structure Fn where
  fd : FunDef
  es : List Expr

/-- The object that the pointer `e` was read from, maybe moved on or converted. -/
def base : Expr → Option Ident
  | .load (.pointer _ _) (.var x) => some x
  | .cast _ (.pointer _ _) e | .comma _ e | .ptrAdd _ e _ => base e
  | .addrOf (.deref e) => base e
  | .ptrAssignAdd _ _ (.var x) _ => some x
  | _ => none

/-- An object of pointer type of a function: the two names. -/
abbrev Key := Ident × Ident

/-- Where a pointer goes in the function `f`: the object or the parameter that gets it. -/
def flows (funs : List FunDef) (f : Fn) : List (Key × Expr) :=
  f.es.flatMap fun e => match e with
    | .assign (.pointer _ _) (.var y) r => [((f.fd.name, y), r)]
    | .call _ (.funcAddr g) args =>
      match funs.find? (·.name == g) with
      | some gd => (gd.params.zip args).filterMap fun r => match r.1.2 with
          | .pointer _ _ => some ((g, r.1.1), r.2)
          | _ => none
      | none => []
    | _ => []

/-- The objects of pointer type that are indexed or moved, or go to one that is, or to a
parameter that is declared with a number of elements. -/
def needed (fs : List Fn) (fl : List (Fn × Key × Expr)) : List Key :=
  let seeds := fs.flatMap fun f => f.es.filterMap fun e => match e with
    | .ptrAdd _ b _ => (base b).map (f.fd.name, ·)
    | .ptrAssignAdd _ _ (.var x) _ => some (f.fd.name, x)
    | _ => none
  let seeds := seeds ++ fs.flatMap fun f => (f.fd.counts.filter fun c => (szOf c.2).isSome).map fun c => (f.fd.name, c.1)
  let rec go : Nat → List Key → List Key
    | 0, S => S
    | n + 1, S =>
      match (fl.filterMap fun r => if S.contains r.2.1 then (base r.2.2).map (r.1.fd.name, ·) else none).eraseDups.filter
          (!S.contains ·) with
      | [] => S
      | new => go n (new ++ S)
  go 32 seeds.eraseDups

/-- The functions whose address is taken: a call through a pointer passes no count
(§6.5.2.2p9), so they are left alone. -/
def taken (p : Program) (fs : List Fn) : List Ident :=
  (fs.flatMap fun f =>
    let all := f.es.filterMap fun e => match e with | .funcAddr g => some g | _ => none
    let called := f.es.filterMap fun e => match e with | .call _ (.funcAddr g) _ => some g | _ => none
    all.eraseDups.filter fun g => all.count g != called.count g) ++
  p.globals.flatMap fun g => g.init.filterMap fun i => match i with | .addr _ x _ => some x | _ => none

/-! ## The number of elements of an argument -/

mutual
/-- The type of the object the lvalue `e` designates; `ty` has the types of the names. -/
def lvTy (tenv : TypeEnv) (ty : Ident → Option CType) : Expr → Option CType
  | .var x => ty x
  | .member _ ck tag f => (memberOffset? tenv ck tag f).map (·.2)
  | .deref e => ptTy tenv ty e
  | _ => none

/-- The type the pointer `e` points to. -/
def ptTy (tenv : TypeEnv) (ty : Ident → Option CType) : Expr → Option CType
  | .ptrAdd t _ _ | .load (.pointer _ t) _ | .cast _ (.pointer _ t) _ => some t
  | .comma _ e => ptTy tenv ty e
  | .addrOf e => lvTy tenv ty e
  | _ => none
end

/-- What is known of a number of elements: nothing yet (`none`), that no constant is known
(`some none`), or at least the constant `n`, which is all there is, from the first element of the array
on, if `exact`. -/
abbrev Num := Option (Option (Nat × Bool))

/-- What two calls say together: the smaller number. -/
def Num.meet : Num → Num → Num
  | none, b => b
  | a, none => a
  | some none, _ | _, some none => some none
  | some (some (n, a)), some (some (k, b)) => some (some (min n k, decide (n = k) && a && b))

/-- The number of elements from the pointer `e` on, where `T` has those of the parameters. -/
def num (tenv : TypeEnv) (ty : Ident → Option CType) (T : Ident → Num) : Expr → Num
  | .decay lv => match lvTy tenv ty lv with
    | some (.array _ n) => if 0 < n then some (some (n, true)) else some none
    | _ => some none
  | .addrOf (.deref e) => num tenv ty T e
  | .addrOf _ => some (some (1, true))
  | .cast (.pointer _ a) (.pointer _ b) e => if a = b then num tenv ty T e else some none
  | .comma _ e => num tenv ty T e
  | .cond _ a b => (num tenv ty T a).meet (num tenv ty T b)
  | .ptrAdd _ e (.intConst _ c) =>
    match num tenv ty T e with
    | some (some (n, x)) =>
      if c = 0 then some (some (n, x))
      else if 0 < c ∧ c.toNat < n then some (some (n - c.toNat, false)) else some none
    | r => r
  | .load (.pointer _ _) (.var x) => T x
  | _ => some none

/-- The parameters of the program `p` to which every call passes a constant number of elements,
with the smallest, and whether it is that of each call. A call in which a function passes on
its own parameter says nothing about that parameter: only the others count. -/
def find (t : safecc.Target) (p : Program) : List (Key × Nat × Bool) :=
  let tenv := match typeEnv t.dataModel p.composites with | .ok e => e | .error _ => []
  let fs := p.funs.map fun fd => ({ fd, es := stmtSubs fd.body } : Fn)
  let fl := fs.flatMap fun f => (flows p.funs f).map (f, ·)
  let out := taken p fs
  let ks := (needed fs fl).filter fun k => !out.contains k.1 && p.funs.any fun fd =>
    fd.name == k.1 && fd.params.any (·.1 == k.2) && !fd.counts.any (·.1 == k.2)
  -- a parameter that the function assigns has no number that stays
  let fixed (k : Key) : Bool := ks.contains k && !fs.any fun f => f.fd.name == k.1 && f.es.any fun e => match e with
    | .assign _ (.var y) _ | .ptrAssignAdd _ _ (.var y) _ => y == k.2
    | _ => false
  let args := fl.filter fun r => ks.contains r.2.1
  let step (T : List (Key × Num)) : List (Key × Num) := ks.map fun k =>
    (k, args.foldl (fun acc r =>
      if r.2.1 == k then
        let tys := decls r.1.fd.body ++ r.1.fd.params ++ p.globals.map fun g => (g.name, g.ty)
        acc.meet (num tenv (fun x => tys.lookup x) (fun x =>
          if fixed (r.1.fd.name, x) then (T.lookup (r.1.fd.name, x)).getD (some none)
          else match (r.1.fd.counts.lookup x).bind szOf with
            | some n => some (some (n, false))
            | none => some none) r.2.2)
      else acc) none)
  let T := (List.range 32).foldl (fun T _ => step T) (ks.map (·, none))
  T.filterMap fun r => match r.2 with
    | some (some (n, x)) => some (r.1, n, x)
    | _ => none

/-- The program with the numbers `zs` as counts of its parameters. -/
def put (p : Program) (zs : List (Key × Nat × Bool)) : Program :=
  { p with funs := p.funs.map fun fd =>
      { fd with counts := fd.counts ++ (zs.filter (·.1.1 == fd.name)).map fun z => (z.1.2, szName z.2.1) } }

/-- What an lvalue designates, for a message. -/
def named : Expr → String
  | .var x => x
  | .member e _ _ f => s!"{named e}.{f}"
  | .deref (.ptrAdd _ (.decay e) _) => s!"an element of {named e}"
  | _ => "what a pointer designates"

/-- Why no theorem says that the lowering of the program for the target `t` is right, if that is so (`Wide.okProg`): an access to a
volatile integer that the target has no registers for (§6.7.3p7), or something else that the elaborator does not give. -/
def unproved (t : safecc.Target) (p : Program) : Option String :=
  if !Wide.changes t p || Wide.okProg t.dataModel p then none else
  match p.funs.findSome? fun fd => (stmtSubs fd.body).findSome? fun e => match e with
    | .vload ty lv | .vstore ty lv _ => if Wide.wideT t.dataModel ty then some (fd.name, named lv) else none
    | _ => none with
  | some (f, x) => some s!"{f}: {x} is a volatile integer of 64 bits, which this target accesses in two parts, and no theorem is about that yet"
  | none => some "no theorem is about the lowering of its 64-bit integers for this target"

/-- The check of the profile (`Safe.check`) for the program on the target `t`: on RV32 with an empty function in front for each one that
the lowering of 64-bit integers adds (`Wide.withAdded`), as `Safe.compileSafe_wide` asks it, and only if that lowering is proved. -/
def check (t : safecc.Target) (p : Program) (dev : Nat → Nat → Bool) : Except String Unit :=
  match unproved t p with
  | some e => .error e
  | none => Safe.check t (Wide.withAdded t p true) dev

/-- A call, by the function it is in and the function it calls, that passes an object or a value of character type itself for a
count of character type, in the program with checks: that value may be a byte of a pointer (§6.2.6.1p4), and
`Guard.relProgram` does not relate its check to it. `n + 0` is an `int` (§6.3.1.1p2), a number. -/
def charCount (p : Program) : Option (Ident × Ident) :=
  p.funs.findSome? fun fd => (stmtSubs fd.body).findSome? fun e => match e with
    | .call _ (.funcAddr g) args =>
      if args.any fun a => match a with
        | .cast _ (.int k) (.binop .sub _ (.binop .add _ (.binop .shl _ (.cast _ (.int _) b) _) _) _) =>
          k.isChar && (Guard.kindOf b).any (·.isChar) && !Guard.isNum b
        | _ => false
      then some (fd.name, g) else none
    | _ => none

/-- Whether the program is in the profile for the target `t`. -/
def inside (t : safecc.Target) (p : Program) (dev : Nat → Nat → Bool) : Bool :=
  match check t p dev with
  | .ok _ => true
  | .error _ => false

/-- The program `p`, elaborated for the safe profile, with the checks for the pointers that
move (`Moves.program`); and, if it is not in the profile so, with the numbers of elements that
the calls show (`find`). And whether the program is in the profile then (`inside`). -/
def sized (t : safecc.Target) (p : Program) (dev : Nat → Nat → Bool := fun _ _ => false) : Program × Bool :=
  let q := Moves.program t p dev
  if inside t q dev then (q, true)
  else match find t p with
    | [] => (q, false)
    | zs =>
      let q := Moves.program t (put p zs) dev ((zs.filter (!·.2.2)).map (·.1))
      (q, inside t q dev)

/-! ## Objects that are set to 0 (`safecc.Front.Zero`) -/

/-- The object of which an lvalue designates a part, if no pointer leads there. -/
def rootOf : Expr → Option Ident
  | .var x => some x
  | .member e _ _ _ => rootOf e
  | .deref (.ptrAdd _ (.decay e) _) => rootOf e
  | _ => none

/-- The objects of which the function takes the address, by `&` or as an array that is converted to
a pointer: they could not have been declared `register` (§6.3.2.1p2, the footnote to §6.7.1p6). -/
def addressed (fd : FunDef) : List Ident :=
  (stmtSubs fd.body).filterMap fun e => match e with
    | .addrOf e | .decay e => rootOf e
    | _ => none

/-- The objects whose declarations without an initializer are in the statement. -/
def blank : Stmt → List (Ident × CType)
  | .uninit x t => [(x, t)]
  | .seq a b | .ite _ a b => blank a ++ blank b
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b | .labeled _ b | .switch _ _ b => blank b
  | _ => []

/-- A small part of `xs` with which, and with `base`, `ok` holds, if it does with all of them: by
halves. -/
def least {α : Type} (ok : List α → Bool) : Nat → List α → List α → List α
  | 0, _, xs => xs
  | n + 1, base, xs =>
    if ok base then [] else if xs.length ≤ 1 then xs else
      let b := xs.drop (xs.length / 2)
      let a := least ok n (base ++ b) (xs.take (xs.length / 2))
      a ++ least ok n (base ++ a) b

/-- The objects of the program without an initializer whose address is taken, with their
functions and types; not those of the functions for floating-point arithmetic, which assign them. -/
def blanks (p : Program) : List ((Ident × Ident) × CType) :=
  (p.funs.filter fun fd => !fd.name.startsWith "__safecc_").flatMap fun fd =>
    let ad := addressed fd
    ((blank fd.body).filter fun u => ad.contains u.1 && !u.1.startsWith ".").map fun u => ((fd.name, u.1), u.2)

/-- The program for the safe profile (`sized`), and the objects, each with its function, that are set to 0 for it
(`Zero.putProg`): if the program is not in the profile, and is with all objects set to 0 that can be, then with a small
part of them. With `zero := false` nothing is. -/
def program (t : safecc.Target) (p : Program) (dev : Nat → Nat → Bool := fun _ _ => false) (zero : Bool := true) :
    Program × List (Ident × Ident) :=
  let (q, ok) := sized t p dev
  if !zero || ok then (q, []) else
  match Guard.layouts t.dataModel p with
  | none => (q, [])
  | some T =>
    let set (xs : List (Ident × Ident)) := sized t (Zero.putProg t.dataModel T xs p) dev
    let cs := ((blanks p).filter fun u => (Zero.zeroVar t.dataModel T u.1.2 u.2).isSome).map (·.1)
    if cs.isEmpty || !(set cs).2 then (q, []) else
      let xs := least (fun ys => (set ys).2) cs.length [] cs
      ((set xs).1, xs)

/-- The objects without an initializer whose address is taken and that have too many scalars to be
set to 0 (`Zero.most`), with their functions. -/
def large (t : safecc.Target) (p : Program) : List (Ident × Ident) :=
  match Guard.layouts t.dataModel p with
  | none => []
  | some T => ((blanks p).filter fun u => Zero.most < Safe.leafCount T Safe.depth u.2).map (·.1)

/-! ## `static` in the declarators of parameters (§6.7.6.3p7) -/

mutual
/-- The size that `static` gives in the array declarator next to the identifier of a parameter. -/
def staticSize : Ast.Declarator → Option Ast.Expr
  | .mk _ d => staticDirect d

def staticDirect : Ast.DirectDecl → Option Ast.Expr
  | .array d q size => if Elab.bareDecl d then (if q.contains "static" then size else none) else staticDirect d
  | .paren d => staticSize d
  | .func d _ _ => staticDirect d
  | _ => none
end

mutual
/-- The name and the parameters of the function that a declarator declares. -/
def funParams : Ast.Declarator → Option (String × List Ast.Param)
  | .mk _ d => funDirect d

def funDirect : Ast.DirectDecl → Option (String × List Ast.Param)
  | .func (.ident x) ps _ => some (x, ps)
  | .func (.paren (.mk _ (.ident x))) ps _ => some (x, ps)
  | .func d _ _ | .array d _ _ => funDirect d
  | .paren d => funParams d
  | _ => none
end

/-- The parameters of the unit `tu` that are declared with `static` in the brackets, each
with its function, its position and the number of elements that every call has to give it
(§6.7.6.3p7). The size is evaluated where the declaration is, as that of an array after
the declarations before it. -/
def staticSizes (dm : DataModel) (tu : Ast.TransUnit) : Except String (List (String × Nat × Nat)) := do
  let name := ".size"
  -- the declarations before, of the functions without their bodies, and a function `main`
  let before (k : Nat) : Ast.TransUnit := (tu.take k).map fun d => match d with
    | .fn l specs d _ _ => .decl l (.decl specs [⟨d, none⟩])
    | d => d
  let main : Ast.ExtDecl := .fn 0 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) [] []
  let eval (k : Nat) (f : String) (e : Ast.Expr) : Except String Nat := do
    let (p, _) ← (Elab.elabUnits dm [("", before k ++
      [.decl 0 (.decl [.prim "char"] [⟨.mk [] (.array (.ident name) [] (some e)), none⟩]), main])]).mapError fun e =>
        s!"the size after 'static' in a parameter of '{f}': {e}"
    match (((p : Program).globals.find? (·.name == name)).map (·.ty) : Option CType) with
    | some (.array _ n) => .ok n
    | _ => .error s!"the size after 'static' in a parameter of '{f}' is not known"
  let of (k : Nat) (d : Ast.Declarator) : Except String (List (String × Nat × Nat)) :=
    match funParams d with
    | some (f, ps) => ps.zipIdx.foldlM (init := []) fun acc p => match p.1 with
        | .mk _ d => match staticSize d with
          | some e => do .ok (acc ++ [(f, p.2, ← eval k f e)])
          | none => .ok acc
    | none => .ok []
  tu.zipIdx.foldlM (init := []) fun acc r => match r.1 with
    | .fn _ _ d _ _ => do .ok (acc ++ (← of r.2 d))
    | .decl _ (.decl _ ds) => ds.foldlM (init := acc) fun acc d => do .ok (acc ++ (← of r.2 d.d))
    | _ => .ok acc

/-- The program with the numbers of elements that `static` promises (`staticSizes`), as
counts that are constants (`Safe.szName`): the check of the safe profile then asks for them at each call. -/
def withStatic (dm : DataModel) (tus : List (String × Ast.TransUnit)) (p : Program) : Except String Program := do
  let zs ← tus.zipIdx.foldlM (init := []) fun acc u => do
    .ok (acc ++ (← staticSizes dm u.1.2).map fun z => (u.2, z))
  if zs.isEmpty then .ok p else
  .ok { p with funs := p.funs.map fun fd =>
      let mine := zs.filterMap fun (u, f, i, n) =>
        -- the name of a function with internal linkage in one of several units (`Elab.linkName`)
        if fd.name == f || fd.name == s!"{f}.u{u}" then
          match fd.params[i]? with
          | some (x, .pointer _ _) => if fd.counts.any (·.1 == x) then none else some (x, n)
          | _ => none
        else none
      -- of several declarations, the greatest number
      let xs := (mine.map (·.1)).eraseDups
      { fd with counts := fd.counts ++ xs.map fun x =>
          (x, szName ((mine.filter (·.1 == x)).foldl (fun a r => max a r.2) 0)) } }

/-- The core program of the files `files` for the safe profile (`Elab.elabProgram`), with the
numbers of elements that `static` promises, and those that the calls show, and with the checks for
the pointers that move, and the objects that are set to 0 (`program`). -/
def elabFiles {m : Type → Type} [Monad m] (t : safecc.Target) (read : String → m (Option String))
    (files : List (String × String)) (dev : Nat → Nat → Bool := fun _ _ => false) (zero : Bool := true) :
    m (Except String (Program × List (Ident × Ident))) := do
  let mut tus : List (String × Ast.TransUnit) := []
  for (path, src) in files do
    match ← parseFile t read path src with
    | .error e => return .error (if files.length > 1 then s!"{path}: {e}" else e)
    | .ok tu => tus := tus ++ [(path, tu)]
  if let some e := reservedError tus then return .error e
  return do .ok (program t (Calls.program (← withStatic t.dataModel tus (← Elab.elabProgram t tus true))) dev zero)

end safecc.Front.Sizes
