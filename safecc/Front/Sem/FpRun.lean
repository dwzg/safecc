-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.FpCall
import safecc.Front.Sem.FastMem

/-!
# A run of a function for floating-point arithmetic, on any memory

The evaluator of the surface semantics needs what the call of a function for
an operation on floating types leaves behind (`callStore`). The interpreter of
the core semantics finds it, but each of its accesses takes time in proportion
to the number of all allocations before, and each operation adds some 65.

Here is an interpreter for the part of the core language that these functions
use (`run`), whose memory is a parameter: a type with the few operations it
needs (`MOps`). It gives nothing for the rest of the language, for undefined
behaviour, and for a store to an object that was there before the call.
- On a `Mem` it is sound (`run_ok`): what it gives, the interpreter of the
  core semantics gives too, and the memory is as before but for new
  allocations.
- On an `FMem`, where an access takes the same time whatever else is there, it
  gives what it gives on the `Mem` that this stands for (`run_hom`), as the
  operations do.

So the evaluator may compute the storage on a fast memory. This is not a second
semantics of the core language: nothing rests on it but by these theorems.
-/

namespace safecc.Front.Sem.FpRun

open safecc.C

/-- What a run on memories of the type `M` needs of them. The number `n0` is
that of the allocations before the run, which it may not change. -/
structure MOps (M : Type) where
  load : M → Pointer → Nat → Nat → Option (List MemByte)
  store : Nat → M → Pointer → List MemByte → Nat → Option M
  /-- An object of a size and an alignment, whose bytes are readable
  (`Interp.freshBytes`) or not: its allocation and its base. -/
  alloc : M → Nat → Nat → Bool → Option (M × Nat × Nat)
  kill : Nat → M → Nat → Option M
  base : M → Nat → Option Nat
  frames : M → Nat
  setFrames : M → Nat → M
  ptrAdd : M → Pointer → Int → Nat → Option Pointer
  ptrEq : M → Pointer → Pointer → Option Bool
  size : M → Nat
  /-- Whether the allocations from the given one on are objects whose lifetimes
  have ended, of sizes up to the second number. -/
  dead : M → Nat → Int → Bool

/-- A step of a run: a value and the memory after it, or nothing. -/
abbrev F (M α : Type) := M → Option (α × M)

section
variable {M α β : Type}

@[inline] def ret (a : α) : F M α := fun m => some (a, m)
@[inline] def fail : F M α := fun _ => none
@[inline] def lft (x : Option α) : F M α := fun m => match x with | some a => some (a, m) | none => none
@[inline] def seq (x : F M α) (f : α → F M β) : F M β := fun m =>
  match x m with
  | some (a, m') => f a m'
  | none => none
end

/-! ## The values -/

/-- The value of type `t` that the bytes `bs` represent (`Interp.loadVal`). -/
def decV (ctx : Ctx Stmt) (t : CType) (bs : List MemByte) : Option Value :=
  match t with
  | .int k => (Interp.decodeIntVal ctx.dm k bs).toOption
  | .pointer .. => ((Mem.empty 32).decodePtr bs).toOption.map .ptr
  | .composite .. => some (.agg bs)
  | _ => none

/-- The bytes of the value `v` of type `t`, of the size `s`
(`Interp.storeVal`). -/
def encV (ctx : Ctx Stmt) (t : CType) (s : Nat) (v : Value) : Option (List MemByte) :=
  match t, v with
  | .int k, .int _ x => some (Mem.encodeInt s (ctx.dm.convert k x))
  | .pointer .., .ptr q => some (Mem.encodePtr s q)
  | .composite .., .agg bs => if bs.length = s then some bs else none
  | _, _ => none

def truthV : Value → Option Bool
  | .int _ x => some (x != 0)
  | _ => none

def intOf (k : IntKind) : Value → Option Int
  | .int k' x => if k' = k then some x else none
  | _ => none

def anyInt : Value → Option Int
  | .int _ x => some x
  | _ => none

def ptrOf : Value → Option Pointer
  | .ptr p => some p
  | _ => none

def unopV (ctx : Ctx Stmt) (op : UnOp) (k : IntKind) (v : Value) : Option Value :=
  (intOf k v).bind fun x => match op with
    | .neg => (ctx.dm.neg k x).toOption.map (.int k)
    | .bnot => some (.int k (ctx.dm.bnot k x))

/-- The right operand of an operator of the kind `k`. -/
def rightOf (op : DataModel.ArithOp) (k : IntKind) (v : Value) : Option Int :=
  if op.isShift then anyInt v else intOf k v

def binopV (ctx : Ctx Stmt) (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) : Option Value :=
  (rightOf op k v).bind fun b => (ctx.dm.arith op k a b).toOption.map (.int k)

def castV (ctx : Ctx Stmt) : CType → Value → Option Value
  | .int k, .int _ x => some (.int k (ctx.dm.convert k x))
  | .pointer _ t, .ptr p =>
    match sizeAlign ctx.dm ctx.tenv t with
    | some (_, al) => if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then none else some (.ptr p)
    | none => some (.ptr p)
  | _, _ => none

/-- The member `f` of the structure at `p` (`Interp.memberPtr`): a half of a `long
double`. -/
def memberOf (ctx : Ctx Stmt) (p : Pointer) (k : CompositeKind) (tag f : String) : Option Pointer :=
  (memberOffset? ctx.tenv k tag f).map fun r => { p with addr := (p.addr + r.1) % 2 ^ (8 * ctx.dm.sizeofPointer) }

/-- Whether a value may be returned from a function of the type `t`
(`Interp.retCheck`). -/
def retOk : CType → Value → Bool
  | .int k, .int k' _ => k' == k
  | .composite .., .agg _ => true
  | _, _ => false

/-! ## The run -/

section
variable {M : Type} (O : MOps M) (ctx : Ctx Stmt) (n0 : Nat)

def loadF (t : CType) (p : Pointer) : F M Value := fun m =>
  match sizeAlign ctx.dm ctx.tenv t with
  | none => none
  | some (s, a) =>
    match O.load m p s a with
    | none => none
    | some bs => (decV ctx t bs).map fun v => (v, m)

def storeF (t : CType) (p : Pointer) (v : Value) : F M Unit := fun m =>
  match sizeAlign ctx.dm ctx.tenv t with
  | none => none
  | some (s, a) =>
    match encV ctx t s v with
    | none => none
    | some bs => (O.store n0 m p bs a).map fun m' => ((), m')

/-- The objects `ds`, added to the environment and the allocations
(`Interp.allocObjects`). -/
def allocF : List (Ident × CType) → Env × List AllocId → F M (Env × List AllocId)
  | [], r => ret r
  | (x, t) :: ds, (env, ids) => fun m =>
    match sizeAlign ctx.dm ctx.tenv t with
    | none => none
    | some (s, a) =>
      match O.alloc m s a (Interp.readable t s) with
      | none => none
      | some (m', id, base) => allocF ds ((x, ⟨.alloc id, base⟩) :: env, id :: ids) m'

def killF : List AllocId → F M Unit
  | [] => ret ()
  | id :: ids => fun m =>
    match O.kill n0 m id with
    | none => none
    | some m' => killF ids m'

/-- The arguments stored in the parameters (`Interp.bindParams`). -/
def argsF (env : Env) : List ((Ident × CType) × Value) → F M Unit
  | [] => ret ()
  | ((x, t), v) :: l =>
    match env.lookup x with
    | some p => seq (storeF O ctx n0 t p v) fun _ => argsF env l
    | none => fail

/-- A call entered: the function, its environment and the allocations of its
parameters (`Interp.enterFun`). -/
def enterF (fty : CType) (fv : Value) (args : List Value) : F M (FunDef × Env × List AllocId) := fun m =>
  match fv with
  | .ptr p =>
    match p.prov with
    | .empty => none
    | .alloc id =>
      match ctx.funcs.lookup id, O.base m id with
      | some f, some b =>
        if b == p.addr && decide (O.frames m + ctx.platform.frame f.name ≤ ctx.platform.frameRoom) &&
            callable f.type fty && (f.params.length == args.length) then
          seq (allocF O ctx f.params ([], [])) (fun r => seq (argsF O ctx n0 r.1 (f.params.zip args)) fun _ => ret (f, r.1, r.2))
            (O.setFrames m (O.frames m + ctx.platform.frame f.name))
        else none
      | _, _ => none
  | _ => none

/-- A call left (`Interp.leaveFun`). -/
def leaveF (f : FunDef) (ids : List AllocId) (out : Outcome) : F M Value := fun m =>
  match killF O n0 ids (O.setFrames m (O.frames m - ctx.platform.frame f.name)) with
  | none => none
  | some ((), m') =>
    match out with
    | .ret (some v) => if retOk f.ret v then some (v, m') else none
    | .ret none | .normal => if f.ret == .void then some (.void, m') else none
    | _ => none

mutual

/-- `Interp.evalLv`. -/
def lvF (env : Env) (fuel : Nat) (e : Expr) : F M Pointer :=
  match fuel with
  | 0 => fail
  | fuel + 1 =>
    match e with
    | .var x => lft (env.lookup x <|> ctx.globals.lookup x)
    | .deref e => seq (rvF env fuel e) fun v => lft (ptrOf v)
    | .member e k tag f => seq (lvF env fuel e) fun p => lft (memberOf ctx p k tag f)
    | _ => fail
  termination_by structural fuel

/-- `Interp.evalRv`. -/
def rvF (env : Env) (fuel : Nat) (e : Expr) : F M Value :=
  match fuel with
  | 0 => fail
  | fuel + 1 =>
    match e with
    | .nullPtr _ => ret (.ptr .null)
    | .intConst k v => lft (if inRangeFast ctx.dm k v then some (.int k v) else none)
    | .load t e => seq (lvF env fuel e) fun p => loadF O ctx t p
    | .addrOf e | .decay e => seq (lvF env fuel e) fun p => ret (.ptr p)
    | .funcAddr f => lft ((ctx.funPtrs.lookup f).map .ptr)
    | .unop op k e => seq (rvF env fuel e) fun v => lft (unopV ctx op k v)
    | .lnot e => seq (rvF env fuel e) fun v => lft ((truthV v).map fun b => Interp.intVal !b)
    | .binop op k e1 e2 =>
      seq (rvF env fuel e1) fun v1 => seq (lft (intOf k v1)) fun a =>
        seq (rvF env fuel e2) fun v2 => lft (binopV ctx op k a v2)
    | .cmp op k e1 e2 =>
      seq (rvF env fuel e1) fun v1 => seq (lft (intOf k v1)) fun a =>
        seq (rvF env fuel e2) fun v2 => lft ((intOf k v2).map fun b => .int .int (DataModel.cmp op a b))
    | .ptrAdd t e1 e2 =>
      seq (rvF env fuel e1) fun v1 => seq (lft (ptrOf v1)) fun p =>
        seq (rvF env fuel e2) fun v2 => seq (lft (anyInt v2)) fun n => seq (lft (sizeAlign ctx.dm ctx.tenv t)) fun r => fun m =>
          (O.ptrAdd m p n r.1).map fun q => (.ptr q, m)
    -- a check that a pointer is not null
    | .ptrCmp .ne e1 e2 =>
      seq (rvF env fuel e1) fun v1 => seq (lft (ptrOf v1)) fun p =>
        seq (rvF env fuel e2) fun v2 => seq (lft (ptrOf v2)) fun q => fun m =>
          (O.ptrEq m p q).map fun b => (Interp.intVal !b, m)
    | .cast _ t e => seq (rvF env fuel e) fun v => lft (castV ctx t v)
    | .logAnd e1 e2 =>
      seq (rvF env fuel e1) fun v1 => seq (lft (truthV v1)) fun b =>
        if b then seq (rvF env fuel e2) fun v2 => lft ((truthV v2).map Interp.intVal) else ret (Interp.intVal false)
    | .logOr e1 e2 =>
      seq (rvF env fuel e1) fun v1 => seq (lft (truthV v1)) fun b =>
        if b then ret (Interp.intVal true) else seq (rvF env fuel e2) fun v2 => lft ((truthV v2).map Interp.intVal)
    | .cond c e1 e2 =>
      seq (rvF env fuel c) fun v => seq (lft (truthV v)) fun b => rvF env fuel (if b then e1 else e2)
    | .assign t l r =>
      seq (lvF env fuel l) fun p => seq (rvF env fuel r) fun v => seq (storeF O ctx n0 t p v) fun _ => loadF O ctx t p
    | .assignOp lk op ck post l r =>
      seq (lvF env fuel l) fun p => seq (rvF env fuel r) fun v => seq (loadF O ctx (.int lk) p) fun old =>
        seq (lft (anyInt old)) fun o => seq (lft (rightOf op ck v)) fun b =>
          seq (lft (ctx.dm.arith op ck (ctx.dm.convert ck o) b).toOption) fun res =>
            seq (storeF O ctx n0 (.int lk) p (.int lk (ctx.dm.convert lk res))) fun _ =>
              ret (if post then old else .int lk (ctx.dm.convert lk res))
    | .comma e1 e2 => seq (rvF env fuel e1) fun _ => rvF env fuel e2
    | .call fty f args => seq (rvF env fuel f) fun fv => seq (argF env fuel args) fun vs => callF fuel fty fv vs
    | _ => fail
  termination_by structural fuel

/-- `Interp.evalArgs`. -/
def argF (env : Env) (fuel : Nat) (es : List Expr) : F M (List Value) :=
  match fuel with
  | 0 => fail
  | fuel + 1 =>
    match es with
    | [] => ret []
    | e :: es => seq (rvF env fuel e) fun v => seq (argF env fuel es) fun vs => ret (v :: vs)
  termination_by structural fuel

/-- `Interp.callFun`. -/
def callF (fuel : Nat) (fty : CType) (fv : Value) (args : List Value) : F M Value :=
  match fuel with
  | 0 => fail
  | fuel + 1 => seq (enterF O ctx n0 fty fv args) fun r =>
      seq (stF r.2.1 fuel r.1.body) fun out => leaveF O ctx n0 r.1 r.2.2 out
  termination_by structural fuel

/-- `Interp.execStmt`, without a jump to a label. -/
def stF (env : Env) (fuel : Nat) (s : Stmt) : F M Outcome :=
  match fuel with
  | 0 => fail
  | fuel + 1 =>
    match s with
    | .skip => ret .normal
    | .expr e => seq (rvF env fuel e) fun _ => ret .normal
    | .seq s1 s2 => seq (stF env fuel s1) fun o => match o with
      | .normal => stF env fuel s2
      | o => ret o
    | .ite c s1 s2 => seq (rvF env fuel c) fun v => seq (lft (truthV v)) fun b => stF env fuel (if b then s1 else s2)
    | .for (some c) (some st) body =>
      seq (rvF env fuel c) fun v => seq (lft (truthV v)) fun b =>
        if b then seq (stF env fuel body) fun o => match o with
          | .normal | .cont => seq (rvF env fuel st) fun _ => stF env fuel (.for (some c) (some st) body)
          | .brk => ret .normal
          | o => ret o
        else ret .normal
    | .break => ret .brk
    | .continue => ret .cont
    | .return none => ret (.ret none)
    | .return (some e) => seq (rvF env fuel e) fun v => ret (.ret (some v))
    | .block ds body => seq (allocF O ctx ds (env, [])) fun r => seq (stF r.1 fuel body) fun o =>
        seq (killF O n0 r.2) fun _ => ret o
    | .uninit x t => seq (lft (env.lookup x <|> ctx.globals.lookup x)) fun p => fun m =>
        match sizeAlign ctx.dm ctx.tenv t with
        | none => none
        | some (s, a) => (O.store n0 m p (Interp.staleBytes t s) a).map fun m' => (.normal, m')
    | _ => fail
  termination_by structural fuel

end

end

/-- What the call of the function for the operation `o` leaves: the memory after
it, where the call returned the value of the operation, and all that it added
are objects whose lifetimes have ended (`callStore`). An operation without a
call leaves the memory as it is. -/
def run {M : Type} (O : MOps M) (fuel : Nat) (ctx : Ctx Stmt) (o : FOp) (m : M) : Option M :=
  match o.callOf ctx.dm, o.val ctx.dm with
  | none, _ => some m
  | some _, none => none
  | some (name, t, ts, args), some v =>
    match ctx.funPtrs.lookup (Elab.Fp.pre ++ name) with
    | none => none
    | some p =>
      let n0 := O.size m
      let fr := O.frames m
      match callF O ctx n0 fuel (.function t ts false) (.ptr p) (List.zipWith fArg ts args) m with
      | none => none
      | some (w, m') =>
        if sameVal w (v.ret t) && O.frames m' == fr && O.dead m' n0 (ctx.dm.maxValue (Front.ptrKind ctx.dm)) then some m'
        else none

/-! ## The two memories -/

/-- Whether a pointer is into none of the allocations before `n0`. -/
def isNew (n0 : Nat) (p : Pointer) : Bool :=
  match p.prov with
  | .alloc id => decide (n0 ≤ id)
  | .empty => false

def deadOk (live : Bool) (kind : AllocKind) (size base len limit : Nat) (mx : Int) : Bool :=
  !live && kind == .object && decide ((size : Int) ≤ mx) && decide (base + size ≤ limit) && len == size

/-- The memory of the semantics. -/
def memOps : MOps Mem where
  load m p n a := (m.loadBytes p n a).toOption
  store n0 m p bs a := if isNew n0 p then (m.storeBytes p bs a).toOption else none
  alloc m s a ind := (m.alloc .object s a false (if ind then List.replicate s .indet else [])).map
    fun r => (r.1, r.2, r.1.allocs[r.2]!.base)
  kill n0 m id := if n0 ≤ id then some (m.kill id) else none
  base m id := m.allocs[id]?.map (·.base)
  frames m := m.frames
  setFrames m n := { m with frames := n }
  ptrAdd m p n s := (m.ptrAdd p n s).toOption
  ptrEq m p q := (m.ptrEq p q).toOption
  size m := m.allocs.length
  dead m n0 mx := (List.range (m.allocs.length - n0)).all fun i => match m.allocs[n0 + i]? with
    | some a => deadOk a.live a.kind a.size a.base a.bytes.length m.limit mx
    | none => true

/-- The fast memory of the evaluator. -/
def fastOps : MOps FMem where
  load m p n a := (m.loadBytes p n a).toOption
  store n0 m p bs a := if isNew n0 p then (m.storeBytes p bs a).toOption else none
  alloc m s a ind := m.alloc s a ind
  kill n0 m id := if n0 ≤ id then some (m.kill id) else none
  base m id := m.allocs[id]?.map (·.base)
  frames m := m.frames
  setFrames m n := m.withFrames n
  ptrAdd m p n s := (m.ptrAdd p n s).toOption
  ptrEq m p q := (m.ptrEq p q).toOption
  size m := m.allocs.size
  dead m n0 mx := (List.range (m.allocs.size - n0)).all fun i => match m.allocs[n0 + i]? with
    | some a => deadOk a.live a.kind a.size a.base a.bytes.size m.limit mx
    | none => true

end safecc.Front.Sem.FpRun
