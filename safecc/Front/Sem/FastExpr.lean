-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Written by scripts/gen-fast.py. Do not edit.
import safecc.Front.Sem.FastStore

/-!
# The expressions of the surface semantics on a fast memory

The functions of the surface semantics that see the memory, on an `FMem`:
each is the one of the same name in `safecc.Front.Sem`, word for word, with
the operations of `FMem` for those of `Mem`. `safecc.Front.Sem.FastEq` proves
that they do the same, so they are no second semantics.

The meaning of the calls, `PEnv.call`, is a function of a `Mem`; here it is
the argument `callF`. So is the storage of the operations on floating types,
`PEnv.fst`, which is here the argument `fstF`, and gives the memory after the
operation.
-/

namespace safecc.Front.Sem.Fast

open safecc.C

variable (dm : DataModel) (σ : PEnv) (fstF : FStore) (callF : String → List SV → FMem → Except Err (Option SV × FMem))

/-- `Sem.readInt`, on an `FMem`. -/
def readInt (m : FMem) (k : IntKind) (p : Pointer) : Except UB Int := do
  let bs ← m.loadBytes p (dm.sizeOf k) (dm.sizeOf k)
  Mem.decodeInt dm k bs

/-- `Sem.writeInt`, on an `FMem`. -/
def writeInt (m : FMem) (k : IntKind) (p : Pointer) (x : Int) : Except UB FMem :=
  m.storeBytes p (Mem.encodeInt (dm.sizeOf k) x) (dm.sizeOf k)

/-- `Sem.bfRaw`, on an `FMem`. -/
def bfRaw (m : FMem) (q : Pointer) (bit : Nat) : Nat → Except UB Int
  | 0 => pure 0
  | n + 1 => do
    let a ← bfRaw m q bit n
    let p ← m.ptrAdd q ((bit / 8 + n : Nat) : Int) 1
    let b ← readInt dm m .uchar p
    pure (a + b * 2 ^ (8 * n))

/-- `Sem.bfRead`, on an `FMem`. -/
def bfRead (m : FMem) (p : Pointer) (b : BitF) : Except UB Int := do
  let q := { p with addr := (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let x ← bfRaw dm m q b.bit (bfCount b.bit b.width)
  pure (bfValue dm b.kind b.width (x / 2 ^ (b.bit % 8) % 2 ^ b.width))

/-- `Sem.readFlt`, on an `FMem`. -/
def readFlt (m : FMem) (k : FloatKind) (p : Pointer) : Except UB Nat := do
  let bs ← m.loadBytes p (fltSize k) (fltSize k)
  decodeFlt k bs

/-- `Sem.readPtr`, on an `FMem`. -/
def readPtr (m : FMem) (p : Pointer) : Except UB Pointer := do
  let bs ← m.loadBytes p dm.sizeofPointer dm.sizeofPointer
  m.decodePtr bs

/-- `Sem.readSV`, on an `FMem`. -/
def readSV (m : FMem) (k : IntKind) (p : Pointer) : Except UB SV := do
  let bs ← m.loadBytes p (dm.sizeOf k) (dm.sizeOf k)
  decodeSV dm k bs

/-- `Sem.readDev`, on an `FMem`. -/
def readDev (m : FMem) (k : IntKind) (p : Pointer) : Except UB SV :=
  if p.addr % dm.sizeOf k ≠ 0 then throw .misaligned
  else
    let n := Interp.deviceBits σ.pf m.events.reverse p.addr (dm.sizeOf k)
    if k = .bool then (if n ≤ 1 then pure (.int n) else throw .uninitialized) else pure (.int (dm.convert k n))

/-- `Sem.readVol`, on an `FMem`. -/
def readVol (m : FMem) (k : IntKind) (p : Pointer) : Except UB SV :=
  if devAt dm σ p (dm.sizeOf k) then readDev dm σ m k p else readSV dm m k p

/-- `Sem.lconv`, on an `FMem`. -/
def lconv (m : FMem) : Option Cl → SV → Except UB SV
  | some (.lv (.int k) q), v => do
    if q.volatile then (do let w ← readVol dm σ m k v.toPtr; let _ ← w.num; pure w) else readSV dm m k v.toPtr
  | some (.lv (.pointer ..) _), v => .ptr <$> readPtr dm m v.toPtr
  | some (.lv (.float k) _), v => .flt k <$> readFlt m k v.toPtr
  | some (.lv (.composite k tag) _), v =>
    match sizeAlign dm σ.tags (.composite k tag) with
    | some (n, a) => .agg <$> m.loadBytes v.toPtr n a
    | none => pure v
  | _, v => pure v

/-- `Sem.padd`, on an `FMem`. -/
def padd (m : FMem) (t : CType) (p : Pointer) (n : Int) : Except UB SV :=
  .ptr <$> m.move (8 * dm.sizeofPointer) p n (szOf dm σ.tags t)

/-- `Sem.pdiff`, on an `FMem`. -/
def pdiff (m : FMem) (t : CType) (p q : Pointer) : Except UB SV := do
  if ¬(dm.inRange (pdKind dm) ((p.addr : Int) - q.addr) ∧ dm.inRange (pdKind dm) (szOf dm σ.tags t)) then
    throw .ptrDiffOverflow
  let d ← m.dist p q (szOf dm σ.tags t)
  if dm.inRange (pdKind dm) d then pure (.int d) else throw .ptrDiffOverflow

/-- `Sem.pcmp`, on an `FMem`. -/
def pcmp (m : FMem) (op : DataModel.CmpOp) (p q : Pointer) : Except UB SV :=
  match op with
  | .eq => (fun b => .int (bit b)) <$> m.ptrEq p q
  | .ne => (fun b => .int (bit !b)) <$> m.ptrEq p q
  | op => (fun (a, b) => .int (DataModel.cmp op a b)) <$> m.order p q

/-- `Sem.writeSV`, on an `FMem`. -/
def writeSV (m : FMem) (k : IntKind) (p : Pointer) (v : SV) : Except UB FMem :=
  match v with
  | .byte x t => m.storeBytes p [Mem.tagByte x t] (dm.sizeOf k)
  | v => writeInt dm m k p (dm.convert k v.toInt)

/-- `Sem.pstore`, on an `FMem`. -/
def pstore (m : FMem) (t : CType) (p : Pointer) (v : SV) : Except UB FMem :=
  match t, v with
  | .int k, v => writeSV dm m k p v
  | .pointer .., v => m.storeBytes p (Mem.encodePtr dm.sizeofPointer v.toPtr) dm.sizeofPointer
  | .float k, v => m.storeBytes p (Mem.encodeInt (fltSize k) v.toBits) (fltSize k)
  | .composite k tag, .agg bs =>
    match sizeAlign dm σ.tags (.composite k tag) with
    | some (n, a) => if bs.length = n then m.storeBytes p bs a else .error .uninitialized
    | none => .ok m
  | _, _ => .ok m

/-- `Sem.stash`, on an `FMem`. -/
def stash (k : FloatKind) (m : FMem) (p : Pointer) (b : Nat) : Except UB FMem :=
  if k = .longDouble then m.storeBytes p (Mem.encodeInt 16 b) 16 else writeInt dm m .ullong p b

/-- `Sem.unstash`, on an `FMem`. -/
def unstash (k : FloatKind) (m : FMem) (p : Pointer) : Except UB Int :=
  if k = .longDouble then Int.ofNat <$> readFlt m k p else readInt dm m .ullong p

/-- `Sem.pconv`, on an `FMem`. -/
def pconv (dm : DataModel) (E : TypeEnv) (t : CType) (m : FMem) (v : SV) : Except UB SV :=
  match v with
  | .ptr p =>
    match sizeAlign dm E t with
    | some (_, al) =>
      if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw .misaligned else pure (.ptr p)
    | none => pure (.ptr p)
  | v => pure (.ptr (m.intToPtr (dm.convert .ulong v.toInt).toNat))

/-- `Sem.pToInt`, on an `FMem`. -/
def pToInt (dm : DataModel) (k : IntKind) (m : FMem) (p : Pointer) : Except UB (SV × FMem) :=
  if k = .bool then (fun b => (.int (if b then 0 else 1), m)) <$> m.ptrEq p .null
  else
    let r := m.ptrToInt p
    if dm.inRange k r.2 then pure (.int r.2, r.1) else throw .ptrToIntRange

/-- `Sem.vrdMem`, on an `FMem`. -/
def vrdMem (c : Option Cl) (v w : SV) (m : FMem) : FMem :=
  match vty c with
  | some t => m.emit (vevents dm .vread t v.toPtr.addr (vseen t w))
  | none => m

/-- `Sem.runOp`, on an `FMem`, with a storage that gives the memory after the
operation. -/
def runOp (dm : DataModel) (st : FStore) (o : FOp) (m : FMem) : Except Err (SV × FMem) :=
  match o.val dm with
  | none => .error (.ub .floatToInt)
  | some v =>
    match st o m with
    | none => .error .room
    | some m' => .ok (v.sv, m')

/-- `Sem.vjoin`, on an `FMem`. -/
def vjoin (st : FStore) (c : Option Cl) (w : SV) (m : FMem) : Except Err FMem :=
  match vty c with
  | some (.float .longDouble) => (runOp dm st (.ldc w.toBits) m).map (·.2)
  | _ => pure m

/-- `Sem.qconv`, on an `FMem`. -/
def qconv (c : Option Cl) (r : SV × FMem × BFoot) : Except Err (SV × FMem × BFoot) := do
  let (v, m, f) := r
  let w ← lift (lconv dm σ m c v)
  let m1 ← vjoin dm fstF c w (vrdMem dm c v w m)
  pure (w, m1, { f with rd := rdOf dm σ c v ++ f.rd, wr := vrdOf dm c v ++ f.wr })

/-- `Sem.qnum`, on an `FMem`. -/
def qnum (r : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let w ← lift v.num
  pure (w, m1, f)

/-- `Sem.qnumFor`, on an `FMem`. -/
def qnumFor (k : IntKind) (r : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  if k.isChar then r else qnum r

/-- `Sem.qconvN`, on an `FMem`. -/
def qconvN (c : Option Cl) (r : SV × FMem × BFoot) : Except Err (SV × FMem × BFoot) := do
  let (v, m, f) ← qconv dm σ fstF c r
  let w ← lift v.num
  pure (w, m, f)

/-- `Sem.vget`, on an `FMem`. -/
def vget (k : IntKind) (m : FMem) (p : Pointer) : Except UB (SV × FMem) := do
  let v ← readVol dm σ m k p
  let _ ← v.num
  pure (v, m.emit (Interp.accessEvents dm.sizeofPointer .vread p.addr (dm.sizeOf k) v.toInt))

/-- `Sem.writeVol`, on an `FMem`. -/
def writeVol (m : FMem) (k : IntKind) (p : Pointer) (v : SV) : Except UB FMem :=
  if devAt dm σ p (dm.sizeOf k) then (if p.addr % dm.sizeOf k ≠ 0 then throw .misaligned else pure m)
  else writeSV dm m k p v

/-- `Sem.vput`, on an `FMem`. -/
def vput (k : IntKind) (m : FMem) (p : Pointer) (v : SV) : Except UB FMem := do
  let m' ← writeVol dm σ m k p v
  pure (m'.emit (Interp.accessEvents dm.sizeofPointer .vwrite p.addr (dm.sizeOf k) v.toInt))

/-- `Sem.vasgn`, on an `FMem`. -/
def vasgn (k : IntKind) (m : FMem) (p : Pointer) (v : SV) : Except UB (SV × FMem) := do
  let _ ← v.num
  let m' ← vput dm σ k m p (v.conv dm k)
  pure (v.conv dm k, m')

/-- `Sem.vasgnP`, on an `FMem`. -/
def vasgnP (t : CType) (m : FMem) (p : Pointer) (v : SV) : Except UB (SV × FMem) := do
  let m' ← pstore dm σ m t p v
  pure ((match t with
    | .float _ => v
    | _ => .ptr v.toPtr), m'.emit (Interp.accessEvents dm.sizeofPointer .vwrite p.addr (vsize dm t) (vseen t v)))

/-- `Sem.vupd`, on an `FMem`. -/
def vupd (k : IntKind) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : FMem) (p : Pointer)
    (y : SV) : Except UB (SV × FMem) := do
  let (old, m1) ← vget dm σ k m p
  let res ← arithE dm aop k kr old.toInt y.toInt
  let new := dm.convert k res
  let m2 ← vput dm σ k m1 p (.int new)
  pure (.int (if post then old.toInt else new), m2)

/-- `Sem.vupdP`, on an `FMem`. -/
def vupdP (q : Quals) (t : CType) (aop : DataModel.ArithOp) (post : Bool) (m : FMem) (p : Pointer) (y : SV) :
    Except UB (SV × FMem) := do
  let old ← readPtr dm m p
  let m1 := m.emit (Interp.accessEvents dm.sizeofPointer .vread p.addr dm.sizeofPointer old.addr)
  let new ← m1.move (8 * dm.sizeofPointer) old (if aop = .sub then -y.toInt else y.toInt) (szOf dm σ.tags t)
  let (_, m2) ← vasgnP dm σ (.pointer q t) m1 p (.ptr new)
  pure (.ptr (if post then old else new), m2)

/-- `Sem.vupdT`, on an `FMem`. -/
def vupdT (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : FMem) (p : Pointer) (y : SV) :
    Except UB (SV × FMem) :=
  match t with
  | .int k => vupd dm σ k aop kr post m p y
  | .pointer q t' => vupdP dm σ q t' aop post m p y
  | _ => pure (.int 0, m)

/-- `Sem.qmap`, on an `FMem`. -/
def qmap (r : FMem → Except Err (SV × FMem × BFoot)) (g : FMem → SV → Except UB SV) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let w ← lift (g m1 v)
  pure (w, m1, f)

/-- `Sem.vaStartRun`, on an `FMem`. -/
def vaStartRun (p : Pointer) : FMem → Except Err (SV × FMem × BFoot) :=
  qmap (fun m => qconv dm σ fstF (some (.lv argsTy {})) (.ptr p, m, {}))
    fun m1 v => pconv dm σ.tags (.int .ullong) m1 v

/-- `Sem.qmapM`, on an `FMem`. -/
def qmapM (r : FMem → Except Err (SV × FMem × BFoot)) (g : FMem → SV → Except UB (SV × FMem)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let (w, m2) ← lift (g m1 v)
  pure (w, m2, f)

/-- `Sem.qbin`, on an `FMem`. -/
def qbin (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) (g : FMem → SV → SV → Except UB SV) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v1, m1, f1) ← r1 m
  let (v2, m2, f2) ← r2 m1
  if f1.clash f2 then throw .unseq
  let w ← lift (g m2 v1 v2)
  pure (w, m2, f1.union f2)

/-- `Sem.qseq`, on an `FMem`. -/
def qseq (f : BFoot) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f1) ← r m
  pure (v, m1, f.seq f1)

/-- `Sem.settled`, on an `FMem`. -/
def settled (r : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  pure (v, m1, f.settle)

/-- `Sem.qstore`, on an `FMem`. -/
def qstore (t : CType) (cmp : Bool) (r1 r2 : FMem → Except Err (SV × FMem × BFoot))
    (g : FMem → Pointer → SV → Except UB (SV × FMem)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let (v, m2, fr) ← r2 m1
  let sp : Span := ⟨p.toPtr, szOf dm σ.tags t, none⟩
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) || (cmp && meets [sp] fr.wr) then throw .unseq
  let (w, m3) ← lift (g m2 p.toPtr v)
  pure (w, m3, ⟨(if cmp then [sp] else []) ++ fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr),
    sp :: (fl.pend ++ fr.pend)⟩)

/-- `Sem.qupd`, on an `FMem`. -/
def qupd (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool)
    (m : FMem) (p : Pointer) (y : SV) : Except UB (SV × FMem) :=
  match t with
  | .int k => do
    let old ← readSV dm m k p
    let _ ← old.num
    let res ← arithE dm aop k kr old.toInt y.toInt
    let new := dm.convert k res
    let m' ← writeInt dm m k p new
    pure (if post then old else .int new, m')
  | .pointer q t' => do
    let old ← readPtr dm m p
    let new ← m.move (8 * dm.sizeofPointer) old (if aop = .sub then -y.toInt else y.toInt) (szOf dm σ.tags t')
    let m' ← pstore dm σ m (.pointer q t') p (.ptr new)
    pure (.ptr (if post then old else new), m')
  | _ => pure (.int 0, m)

/-- `Sem.keepInt`, on an `FMem`. -/
def keepInt (stash : Option Pointer) (m : FMem) (x : Int) : Except Err FMem :=
  match stash with
  | some ps => lift (writeInt dm m .ullong ps (dm.convert .ullong x))
  | none => .ok m

/-- `Sem.qvupd`, on an `FMem`. -/
def qvupd (stash : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool)
    (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (y, m1, fr) ← r2 m
  let m2 ← keepInt dm stash m1 y.toInt
  let (p, m3, fl) ← r1 m2
  qstore dm σ t true (fun m => pure (p, m, fl)) (fun m => pure (y, m, fr))
    (fun m p y => vupdT dm σ t aop kr post m p y) m3

/-- `Sem.fpConv`, on an `FMem`. -/
def fpConv (dm : DataModel) (st : FStore) (t vt : CType) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  match convOp t (v.cst vt) with
  | some o =>
    let (w, m2) ← runOp dm st o m1
    pure (w, m2, f)
  | none => pure (v, m1, f)

/-- `Sem.fpBin`, on an `FMem`. -/
def fpBin (dm : DataModel) (st s1 s2 : FStore) (k : FloatKind) (op : Nat → Nat → FOp) (t1 t2 : CType)
    (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v1, m1, f1) ← fpConv dm s1 (.float k) t1 r1 m
  let (v2, m2, f2) ← fpConv dm s2 (.float k) t2 r2 m1
  if f1.clash f2 then throw .unseq
  let (w, m3) ← runOp dm st (op v1.toBits v2.toBits) m2
  pure (w, m3, f1.union f2)

/-- `Sem.fpUn`, on an `FMem`. -/
def fpUn (dm : DataModel) (st : FStore) (op : Nat → FOp) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let (w, m2) ← runOp dm st (op v.toBits) m1
  pure (w, m2, f)

/-- `Sem.qargsCons`, on an `FMem`. -/
def qargsCons (r1 : FMem → Except Err (SV × FMem × BFoot))
    (R : FMem → Except Err (List SV × FMem × BFoot)) (m : FMem) :
    Except Err (List SV × FMem × BFoot) := do
  let (v, m1, f1) ← r1 m
  let (vs, m2, f2) ← R m1
  if f1.clash f2 then throw .unseq
  pure (v :: vs, m2, f1.union f2)

/-- `Sem.slotRun`, on an `FMem`. -/
def slotRun (t : CType) (p : Pointer) (i : Nat) (m : FMem) : Except Err (SV × FMem × BFoot) := do
  let q ← lift (padd dm σ m (.int .ullong) p i)
  let q ← lift (pconv dm σ.tags t m q)
  pure (q, m, {})

/-- `Sem.qtrailCons`, on an `FMem`. -/
def qtrailCons (r1 : FMem → Except Err (FMem × BFoot)) (R : FMem → Except Err (FMem × BFoot)) (m : FMem) :
    Except Err (FMem × BFoot) := do
  let (m1, f1) ← r1 m
  let (m2, f2) ← R m1
  if f1.clash f2 then throw .unseq
  pure (m2, f1.union f2)

/-- `Sem.qcall`, on an `FMem`. -/
def qcall (R : FMem → Except Err (List SV × FMem × BFoot))
    (call : List SV → FMem → Except Err (Option SV × FMem)) (m : FMem) : Except Err (SV × FMem × BFoot) := do
  let (vs, m1, fp) ← R m
  let (v, m2) ← call vs m1
  match v with
  | some v => pure (v, m2, fp.settle)
  | none => throw (.ub .missingReturn)

/-- `Sem.qcallD`, on an `FMem`. -/
def qcallD (R : FMem → Except Err (List SV × FMem × BFoot))
    (call : List SV → FMem → Except Err (Option SV × FMem)) (m : FMem) : Except Err (SV × FMem × BFoot) := do
  let (vs, m1, fp) ← R m
  let (v, m2) ← call vs m1
  pure (v.getD (.int 0), m2, fp.settle)

/-- `Sem.callVia`, on an `FMem`. -/
def callVia (r : CType) (ps : List CType) : List SV → FMem → Except Err (Option SV × FMem)
  | fv :: vs, m =>
    match m.fnOfPtr fv.toPtr with
    | some g => if sigFits σ g r ps then callF g vs m else throw (.ub .callMismatch)
    | none => throw (.ub .notAFunction)
  | [], _ => throw (.ub .notAFunction)

/-- `Sem.derefFn`, on an `FMem`. -/
def derefFn (m : FMem) (v : SV) : Except UB SV :=
  if (m.fnOfPtr v.toPtr).isSome then pure v else throw .notAFunction

/-- `Sem.callRun`, on an `FMem`. -/
def callRun (f : Ast.Expr) (c : Option Cl) (F : FMem → Except Err (SV × FMem × BFoot))
    (R : List CType → FMem → Except Err (List SV × FMem × BFoot)) (d : Bool)
    (m : FMem) : Except Err (SV × FMem × BFoot) :=
  match fnId σ f with
  | some (g, _, ps) => if d then qcallD (R ps) (callF g) m else qcall (R ps) (callF g) m
  | none =>
    match c.map Cl.vt with
    | some (.pointer _ (.function r ps _)) =>
      if d then qcallD (qargsCons F (R ps)) (callVia σ callF r ps) m
      else qcall (qargsCons F (R ps)) (callVia σ callF r ps) m
    | _ => pure (.int 0, m, {})

/-- `Sem.ptrConvRun`, on an `FMem`. -/
def ptrConvRun (t : CType) (c : Option Cl) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  match t, c.map Cl.vt with
  | .pointer q a, some (.pointer r' b) =>
    if CType.pointer r' b = .pointer q a then r else qmap r fun m v => pconv dm σ.tags a m v
  | .float k, some vt => if fltConv (.float k) vt then fpConv dm fstF (.float k) vt (qnum r) else r
  | .int k, some (.float k') => fpConv dm fstF (.int k) (.float k') (qnum r)
  | .int k, some (.pointer ..) => qmapM r fun m1 v => pToInt dm k m1 v.toPtr
  | .int k, _ => qnumFor k r
  | _, _ => r

/-- `Sem.qtest`, on an `FMem`. -/
def qtest (dm : DataModel) (st : FStore) (c : Option Cl) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  match c.map Cl.vt with
  | some (.pointer ..) => qmap r fun m v => do
    let b ← m.ptrEq v.toPtr .null
    pure (.int (bit !b))
  | some (.float k) => fpUn dm st (.test k) r
  | _ => r

/-- `Sem.condArm`, on an `FMem`. -/
def condArm (t : CType) (c : Option Cl) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  match t, c.map Cl.vt with
  | .pointer .., some (.int _) => qmap r fun _ v => .ok (.ptr v.toPtr)
  | _, _ => ptrConvRun dm σ fstF t c r

/-- `Sem.castRun`, on an `FMem`. -/
def castRun (tn : Ast.TypeName) (off : Option Nat) (c : Option Cl) (r : FMem → Except Err (SV × FMem × BFoot))
    (m : FMem) : Except Err (SV × FMem × BFoot) :=
  match ltyName σ.stags σ.tds tn, c.map Cl.vt with
  | some (.int k), some (.pointer ..) =>
    match off with
    | some o => pure (.int (o : Int), m, {})
    | none => qmapM r (fun m1 v => pToInt dm k m1 v.toPtr) m
  | some (.float k), some vt => if fltConv (.float k) vt then fpConv dm fstF (.float k) vt (qnum r) m else r m
  | some (.int k), some (.float k') => fpConv dm fstF (.int k) (.float k') (qnum r) m
  | _, _ =>
    qmap (match ltyName σ.stags σ.tds tn with
      | some (.int k) => qnumFor k r
      | _ => qnum r) (fun m1 v =>
      match ltyName σ.stags σ.tds tn with
      | some (.int k) => pure (v.conv dm k)
      | some (.pointer _ t) => pconv dm σ.tags t m1 v
      | _ => pure v) m

/-- `Sem.bfStoreBytes`, on an `FMem`. -/
def bfStoreBytes (q : Pointer) (bit w U : Nat) (m : FMem) : Nat → Except UB FMem
  | 0 => pure m
  | n + 1 => do
    let m' ← bfStoreBytes q bit w U m n
    let p ← m'.ptrAdd q ((bit / 8 + n : Nat) : Int) 1
    let old ← if bfMask bit w n = 255 then pure 0 else readInt dm m' .uchar p
    let m'' ← writeInt dm m' .uchar p (bfByte bit w n U old.toNat)
    let _ ← readInt dm m'' .uchar p
    pure m''

/-- `Sem.qbfUpd`, on an `FMem`. -/
def qbfUpd (aop : DataModel.ArithOp) (ck kr : IntKind)
    (R1 R2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  qbin (qmap R1 fun _ w => .ok (.int (dm.convert
      (if aop.isShift then dm.promote ck else dm.commonKind ck kr) w.toInt)))
    (qmap R2 fun _ w => .ok (.int (dm.convert
      (if aop.isShift then dm.promote kr else dm.commonKind ck kr) w.toInt)))
    fun _ v1 v2 => (dm.arith aop (if aop.isShift then dm.promote ck else dm.commonKind ck kr)
      v1.toInt v2.toInt).map .int

/-- `Sem.qbfStore`, on an `FMem`. -/
def qbfStore (b : BitF) (ps : Pointer) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let (v, m2, fr) ← r2 m1
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
  if q.prov = ps.prov then throw .clobbered
  if hits [sp] fl.rd || fl.rd.any (fun s => s.1.prov == ps.prov) then throw .clobbered
  let m3 ← lift (writeInt dm m2 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  let x := dm.convert b.kind (← lift (readInt dm m3 .ullong ps))
  let U := bfBits b.width x * 2 ^ (b.bit % 8)
  let m4 ← lift (bfStoreBytes dm q b.bit b.width U.toNat m3 (bfCount b.bit b.width))
  pure (.int (bfValue dm b.kind b.width (bfBits b.width x)), m4,
    ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- `Sem.qbfStoreR`, on an `FMem`. -/
def qbfStoreR (b : BitF) (ps : Pointer) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, fr) ← r2 m
  qbfStore dm b ps r1 (fun m => pure (v, m, fr)) m1

/-- `Sem.qstashed`, on an `FMem`. -/
def qstashed (ps : Pointer) (kr : IntKind) (y : SV) (fr : BFoot) (m : FMem) :
    Except Err (SV × FMem × BFoot) := do
  let z ← lift (readInt dm m .ullong ps)
  if z = dm.convert .ullong y.toInt then pure (.int (dm.convert kr (dm.convert .ullong y.toInt)), m, fr)
  else throw .clobbered

/-- `Sem.qbfUpdR`, on an `FMem`. -/
def qbfUpdR (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R1 R2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  fun m => do
  let (y, m1, fr) ← R2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt))
  qbfStore dm b ps r1 (qbfUpd dm aop (bfKind dm b.kind b.width) kr R1 (qstashed dm ps kr y fr)) m2

/-- `Sem.qbfPost`, on an `FMem`. -/
def qbfPost (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp)
    (r1 R : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  fun m => do
  let (p, m1, fl) ← r1 m
  let (x, m2, fx) ← R m1
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  if q.prov = ps.prov || hits [sp] fl.rd || fl.rd.any (fun s => s.1.prov == ps.prov) then
    throw .clobbered
  let rk := bfKind dm b.kind b.width
  let ck := dm.commonKind rk .int
  let m3 ← lift (writeInt dm m2 .ullong ps (dm.convert .ullong x.toInt))
  let y ← lift (readInt dm m3 .ullong ps)
  let nv ← lift (dm.arith aop ck (dm.convert ck (dm.convert rk y)) (dm.convert ck 1))
  let U := bfBits b.width (dm.convert b.kind nv) * 2 ^ (b.bit % 8)
  let m4 ← lift (bfStoreBytes dm q b.bit b.width U.toNat m3 (bfCount b.bit b.width))
  pure (.int (dm.convert rk y), m4,
    ⟨fl.rd ++ fx.rd, sp :: (fl.wr ++ fx.wr), sp :: (fl.pend ++ fx.pend)⟩)

/-- `Sem.qbfGet`, on an `FMem`. -/
def qbfGet (b : BitF) (r : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  fun m => do
  let (p, m1, f) ← r m
  let x ← lift (bfRead dm m1 p.toPtr b)
  pure (.int x, m1, { f with rd := bfSpan dm b p.toPtr :: f.rd })

/-- `Sem.placed`, on an `FMem`. -/
def placed (pp q : Pointer) (m : FMem) : Except Err (SV × FMem × BFoot) := do
  let p ← lift (readPtr dm m pp)
  if p = q then pure (.ptr q, m, ⟨[⟨pp, dm.sizeofPointer, none⟩], [], []⟩) else throw .clobbered

/-- `Sem.qbfPlaced`, on an `FMem`. -/
def qbfPlaced (b : BitF) (pp : Pointer) (r1 : FMem → Except Err (SV × FMem × BFoot)) (fr : BFoot)
    (K : (FMem → Except Err (SV × FMem × BFoot)) → FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
  let m2 ← lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer q) dm.sizeofPointer)
  let _ ← placed dm pp q m2
  let (v, m3, _) ← K (placed dm pp q) m2
  pure (v, m3, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- `Sem.qbfStoreP`, on an `FMem`. -/
def qbfStoreP (b : BitF) (ps pp : Pointer) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, fr) ← r2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  qbfPlaced dm b pp r1 fr (fun r => qbfStore dm { b with off := 0 } ps r (qstashed dm ps b.kind (.int (dm.convert b.kind v.toInt)) {})) m2

/-- `Sem.qbfUpdP`, on an `FMem`. -/
def qbfUpdP (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (y, m1, fr) ← R2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt))
  qbfPlaced dm b pp r1 fr (fun r => qbfStore dm { b with off := 0 } ps r
    (qbfUpd dm aop (bfKind dm b.kind b.width) kr (qbfGet dm { b with off := 0 } r) (qstashed dm ps kr y fr))) m2

/-- `Sem.qbfPlacedL`, on an `FMem`. -/
def qbfPlacedL (b : BitF) (pp : Pointer) (keep : FMem → SV → Except UB FMem)
    (r1 R2 : FMem → Except Err (SV × FMem × BFoot))
    (K : SV → BFoot → (FMem → Except Err (SV × FMem × BFoot)) → FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  let m2 ← lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer q) dm.sizeofPointer)
  let _ ← placed dm pp q m2
  let (y, m3, fr) ← R2 m2
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
  let m4 ← lift (keep m3 y)
  let (v, m5, _) ← K y fr (placed dm pp q) m4
  pure (v, m5, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- `Sem.qbfStoreL`, on an `FMem`. -/
def qbfStoreL (b : BitF) (ps pp : Pointer) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  qbfPlacedL dm b pp (fun m v => writeInt dm m .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt))) r1 r2 fun v _ r =>
    qbfStore dm { b with off := 0 } ps r (qstashed dm ps b.kind (.int (dm.convert b.kind v.toInt)) {})

/-- `Sem.qbfUpdL`, on an `FMem`. -/
def qbfUpdL (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  qbfPlacedL dm b pp (fun m v => writeInt dm m .ullong ps (dm.convert .ullong v.toInt)) r1 R2 fun y fr r => qbfStore dm { b with off := 0 } ps r
    (qbfUpd dm aop (bfKind dm b.kind b.width) kr (qbfGet dm { b with off := 0 } r) (qstashed dm ps kr y fr))

/-- `Sem.qbfGetP`, on an `FMem`. -/
def qbfGetP (b : BitF) (pp : Pointer) (r1 : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  if meets [bfSpan dm b p.toPtr] fl.pend then throw .unseq
  let m2 ← lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer q) dm.sizeofPointer)
  let _ ← placed dm pp q m2
  let (v, m3, _) ← qbfGet dm { b with off := 0 } (placed dm pp q) m2
  pure (v, m3, { fl with rd := bfSpan dm b p.toPtr :: fl.rd })

/-- `Sem.qbfPostP`, on an `FMem`. -/
def qbfPostP (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp)
    (r1 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  qbfPlaced dm b pp r1 {} fun r => qbfPost dm { b with off := 0 } ps aop r (qbfGet dm { b with off := 0 } r)

/-- `Sem.qoff`, on an `FMem`. -/
def qoff (o : Nat) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  qmap r fun _ v => .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })

/-- `Sem.unitAddr`, on an `FMem`. -/
def unitAddr (uk : IntKind) (o : Nat) (m : FMem) (v : SV) : Except UB SV := do
  let p ← if o = 0 then pure v else padd dm σ m (.int .uchar) v.toPtr o
  pconv dm σ.tags (.int uk) m p

/-- `Sem.unitGet`, on an `FMem`. -/
def unitGet (uk : IntKind) (o : Nat) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, f) ← r m
  let q ← lift (unitAddr dm σ uk o m1 p)
  let (x, m2) ← lift (vget dm σ uk m1 q.toPtr)
  pure (.int x.toInt, m2, { f with rd := ⟨q.toPtr, dm.sizeOf uk, none⟩ :: f.rd, wr := ⟨q.toPtr, dm.sizeOf uk, none⟩ :: f.wr })

/-- `Sem.unitOld`, on an `FMem`. -/
def unitOld (uk : IntKind) (b : BitF) (raw : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  if b.width = 8 * dm.sizeOf uk then fun m => pure (.int 0, m, {}) else raw

/-- `Sem.unitPut`, on an `FMem`. -/
def unitPut (uk : IntKind) (o sh : Nat) (b : BitF) (ps : Pointer)
    (r raw : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, f) ← r m
  let q ← lift (unitAddr dm σ uk o m1 p)
  if q.toPtr.prov = ps.prov then throw .clobbered
  let (old, m2, _) ← unitOld dm uk b raw m1
  let y ← lift (readInt dm m2 .ullong ps)
  let U := (bfBits b.width (dm.convert b.kind y) * 2 ^ sh).toNat
  let v : Int := unitNew (dm.width (uwork uk)) sh b.width old.toInt.toNat U
  let m3 ← lift (vput dm σ uk m2 q.toPtr (.int v))
  pure (.int v, m3, f)

/-- `Sem.unitVal`, on an `FMem`. -/
def unitVal (b : BitF) (ps : Pointer) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let y ← lift (readInt dm m .ullong ps)
  pure (.int (bfValue dm b.kind b.width (bfBits b.width (dm.convert b.kind y))), m, {})

/-- `Sem.unitStore`, on an `FMem`. -/
def unitStore (uk : IntKind) (o sh : Nat) (b : BitF) (ps : Pointer)
    (r raw R : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (v, m1, _) ← R m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  let (_, m3, f) ← unitPut dm σ uk o sh b ps r raw m2
  let (w, m4, _) ← unitVal dm b ps m3
  pure (w, m4, f)

/-- `Sem.unitUpd`, on an `FMem`. -/
def unitUpd (uk : IntKind) (o sh : Nat) (b : BitF) (ps pu : Pointer) (post : Bool)
    (new : (FMem → Except Err (SV × FMem × BFoot)) → FMem → Except Err (SV × FMem × BFoot))
    (r : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (u, m1, f) ← unitGet dm σ uk o r m
  let m2 ← lift (writeInt dm m1 .ullong pu (dm.convert .ullong u.toInt))
  let raw := qstashed dm pu (uwork uk) u {}
  let cur := qmap raw fun _ w => .ok (.int (bfValue dm b.kind b.width (w.toInt / 2 ^ sh % 2 ^ b.width)))
  let (v, m3, _) ← unitStore dm σ uk o sh b ps r raw (new cur) m2
  let (w, m4, _) ← if post then cur m3 else pure (v, m3, {})
  pure (w, m4, f)

/-- `Sem.qvbGet`, on an `FMem`. -/
def qvbGet (b : BitF) (u : BUnit) (r1 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  fun m => do
    let (x, m1, f) ← unitGet dm σ u.kind u.off (qoff dm b.off r1) m
    let f := { f with rd := bitsOf u.sh b.width f.rd, wr := bitsOf u.sh b.width f.wr }
    if meets (f.wr.take 1) f.pend then throw .unseq
    pure (.int (bfValue dm b.kind b.width (x.toInt / 2 ^ u.sh % 2 ^ b.width)), m1, f)

/-- `Sem.qvbBy`, on an `FMem`. -/
def qvbBy (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (r1 R2 : FMem → Except Err (SV × FMem × BFoot))
    (keep : FMem → SV → Except UB FMem)
    (K : (FMem → Except Err (SV × FMem × BFoot)) → SV → BFoot → FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m =>
  match w, p with
  | .after, some pp => do
    let (y, m1, fr) ← R2 m
    let m2 ← lift (keep m1 y)
    qbfPlaced dm b pp r1 fr (fun r => K (qoff dm 0 r) y fr) m2
  | .before, some pp => qbfPlacedL dm b pp keep r1 R2 (fun y fr r => K (qoff dm 0 r) y fr) m
  | _, _ => do
    let (y, m1, fr) ← R2 m
    let m2 ← lift (keep m1 y)
    let (q, _, fl) ← r1 m2
    let sp := bfSpan dm b q.toPtr
    if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
    let (v, m3, _) ← K (qoff dm b.off r1) y fr m2
    pure (v, m3, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- `Sem.updOf`, on an `FMem`. -/
def updOf (b : BitF) (r : FMem → Except Err (SV × FMem × BFoot)) (fr : BFoot) (E : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (q, _, _) ← r m
  if meets [bfSpan dm { b with off := 0 } q.toPtr] fr.wr then throw .unseq
  E m

/-- `Sem.keepAt`, on an `FMem`. -/
def keepAt (ps : Pointer) (m : FMem) (y : SV) : Except UB FMem := writeInt dm m .ullong ps (dm.convert .ullong y.toInt)

/-- `Sem.qvbStore`, on an `FMem`. -/
def qvbStore (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps : Pointer)
    (r1 R : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  qvbBy dm w p b u r1 (qmap R fun _ v => .ok (.int (dm.convert b.kind v.toInt))) (keepAt dm ps) fun r y _ =>
    unitStore dm σ u.kind u.off u.sh b ps r (unitGet dm σ u.kind u.off r) (qstashed dm ps b.kind y {})

/-- `Sem.qvbUpd`, on an `FMem`. -/
def qvbUpd (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps pu : Pointer) (aop : DataModel.ArithOp)
    (kr : IntKind) (r1 R2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  qvbBy dm w p b u r1 R2 (keepAt dm ps) fun r y fr =>
    updOf dm b r fr (unitUpd dm σ u.kind u.off u.sh b ps pu false
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) kr cur (qstashed dm ps kr y {})) r)

/-- `Sem.qvbPost`, on an `FMem`. -/
def qvbPost (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps pu : Pointer) (aop : DataModel.ArithOp)
    (r1 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  qvbBy dm w p b u r1 (fun m => pure (.int 1, m, {})) (fun m _ => .ok m) fun r _ _ =>
    unitUpd dm σ u.kind u.off u.sh b ps pu true
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) .int cur fun m => pure (.int 1, m, {})) r

/-- `Sem.lstore`, on an `FMem`. -/
def lstore (m : FMem) (t : CType) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    Except Err FMem :=
  (qstore dm σ t false r1 r2
    (fun m2 p v => do
      let m' ← pstore dm σ m2 t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m')) m).map (·.2.1)

/-- `Sem.lstep`, on an `FMem`. -/
def lstep (r : FMem → Except Err (SV × FMem × BFoot)) : LStep → FMem → Except Err (SV × FMem × BFoot)
  | .elem t i => qbin r (fun m => .ok (.int i, m, {})) fun m v1 v2 => padd dm σ m t v1.toPtr v2.toInt
  | .mem o => qmap r fun _ v =>
    .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })

/-- `Sem.lat`, on an `FMem`. -/
def lat (p : Pointer) (path : List LStep) : FMem → Except Err (SV × FMem × BFoot) :=
  path.foldl (lstep dm σ) fun m => .ok (.ptr p, m, {})

/-- `Sem.lzeroRun`, on an `FMem`. -/
def lzeroRun (st : FStore) (t : CType) (m : FMem) : Except Err (SV × FMem × BFoot) :=
  match t with
  | .float .longDouble => do
    let (w, m1) ← runOp dm st (.ldc 0) m
    pure (w, m1, {})
  | t => .ok (lzero t, m, {})

/-- `Sem.lzeros`, on an `FMem`. -/
def lzeros (p : Pointer) : List (Nat × CType × List LStep) → FMem → Except Err FMem
  | [], m => .ok m
  | (_, t, path) :: zs, m => do
    let m ← lstore dm σ m t (lat dm σ p path) (lzeroRun dm fstF t)
    lzeros p zs m

/-- `Sem.lstoreF`, on an `FMem`. -/
def lstoreF (m : FMem) (t : CType) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    Except Err (FMem × BFoot) :=
  (qstore dm σ t false r1 r2
    (fun m2 p v => do
      let m' ← pstore dm σ m2 t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m')) m).map fun r => (r.2.1, { r.2.2 with pend := r.2.2.pend.drop 1 })

/-- `Sem.lvalV`, on an `FMem`. -/
def lvalV (V : Ast.Expr → FMem → Except Err (SV × FMem × BFoot)) (l : LLeaf) (m : FMem) :
    Except Err (SV × FMem × BFoot) :=
  match l.cv with
  | some v => .ok (.int v, m, {})
  | none => V l.e m

/-- `Sem.lleafRun`, on an `FMem`. -/
def lleafRun (c : Option Cl) (l : LLeaf) (r : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  if l.cv.isSome then r else ptrConvRun dm (σ.fpAt dm l.e) (fstF.fpAt dm l.e) l.ty c r

/-- `Sem.lleavesF`, on an `FMem`. -/
def lleavesF (Q : Ast.Expr → Option Cl) (V : Ast.Expr → FMem → Except Err (SV × FMem × BFoot))
    (p : Pointer) : List LLeaf → FMem → Except Err (FMem × BFoot)
  | [], m => .ok (m, {})
  | l :: ls, m =>
    match l.pk with
    | some _ => lleavesF Q V p ls m
    | none =>
      match l.bf with
      | none => do
        let (m, f) ← lstoreF dm σ m l.ty (lat dm σ p l.path)
          (lleafRun dm σ fstF (Q l.e) l (lvalV V l))
        let (m, g) ← lleavesF Q V p ls m
        pure (m, f.union g)
      | some (bit, w) =>
        match l.ty, scratchPtr σ with
        | .int k, some ps => do
          let (_, m, f) ← qbfStoreR dm ⟨0, bit, w, k⟩ ps (lat dm σ p l.path) (qnum (lleafRun dm σ fstF (Q l.e) l (lvalV V l))) m
          let (m, g) ← lleavesF Q V p ls m
          pure (m, { f with pend := f.pend.drop 1 }.union g)
        | _, _ => .ok (m, {})

/-- `Sem.linitF`, on an `FMem`. -/
def linitF (Q : Ast.Expr → Option Cl) (V : Ast.Expr → FMem → Except Err (SV × FMem × BFoot))
    (m : FMem) (t : CType) (p : Pointer) : Ast.Init → Except Err (FMem × BFoot)
  | .expr e => lstoreF dm σ m t (fun m => .ok (.ptr p, m, {})) (ptrConvRun dm (σ.fpAt dm e) (fstF.fpAt dm e) t (Q e) (V e))
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lokQ dm σ Q) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ fstF p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ fstF p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      let (m, f) ← lleavesF dm σ fstF Q V p ls m
      pure (m, { f with wr := ⟨p, szOf dm σ.tags t, none⟩ :: f.wr })
    | none => .ok (m, {})

/-- `Sem.byteAt`, on an `FMem`. -/
def byteAt (m : FMem) (p : Pointer) : Nat :=
  match m.loadBytes p 1 1 with
  | .ok [.byte v .empty] => v.toNat
  | _ => 0

/-- `Sem.lbitS`, on an `FMem`. -/
def lbitS (p : Pointer) (path : List LStep) (bit w U : Nat) : Nat → FMem → Except Err FMem
  | 0, m => .ok m
  | n + 1, m => do
    let m ← lbitS p path bit w U n m
    let r1 := lat dm σ p (path ++ [.elem (.int .uchar) (bit / 8 + n)])
    let (q, _, _) ← r1 m
    lstore dm σ m (.int .uchar) r1 fun m => .ok (.int (bfByte bit w n U (byteAt m q.toPtr) : Nat), m, {})

/-- `Sem.aggVal`, on an `FMem`. -/
def aggVal (m : FMem) (o : Nat) (t : CType) (v : SV) : Except UB SV :=
  match v, t with
  | .agg bs, .int k => decodeSV dm k ((bs.drop o).take (dm.sizeOf k))
  | .agg bs, .pointer .. => (m.decodePtr ((bs.drop o).take dm.sizeofPointer)).map .ptr
  | .agg bs, .float k =>
    (decodeFlt k ((bs.drop o).take (fltSize k))).map (.flt k)
  | .agg bs, t => .ok (.agg ((bs.drop o).take (szOf dm σ.tags t)))
  | _, _ => .ok (.int 0)

/-- `Sem.fput`, on an `FMem`. -/
def fput (vq : Bool) (t : CType) (m : FMem) (p : Pointer) (v : SV) : Except UB (SV × FMem) :=
  if vq then (match t with
    | .int k => vasgn dm σ k m p v
    | _ => vasgnP dm σ t m p v)
  else do
    let m' ← pstore dm σ m t p (match t with
      | .int k => v.conv dm k
      | _ => v)
    let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
    pure (w, m')

/-- `Sem.fpStep`, on an `FMem`. -/
def fpStep (vq : Bool) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) (p : SV) (fl : BFoot) (y : SV) (fr : BFoot) :
    FMem → Except Err (SV × FMem × BFoot) :=
  let k := fcomTy t tr
  qstore dm σ t false (fun m => pure (p, m, fl))
    (ptrConvRun dm (σ.fpAt dm (.binary op l r)) (fstF.fpAt dm (.binary op l r)) t (some (.rv (.float k)))
      (fpBin dm (fstF.fpAt dm (.binary op l r)) (fstF.fpAt dm l) (fstF.fpAt dm l) k (fbinOp op k)
        t (.float k)
        (fun m => qconvN dm σ fstF (some (.lv t ⟨false, vq⟩)) (p, m, {})) (fun m => pure (y, m, fr))))
    (fput dm σ vq t)

/-- `Sem.addrKept`, on an `FMem`. -/
def addrKept (pp : Pointer) (t : CType) (r1 : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let m2 ← lift (pstore dm σ m1 (.pointer {} t) pp (.ptr p.toPtr))
  let q ← lift (readPtr dm m2 pp)
  if q ≠ p.toPtr then throw .clobbered
  pure (p, m2, fl)

/-- `Sem.ldHeld`, on an `FMem`. -/
def ldHeld (ws pp p : Pointer) (v : SV) (m : FMem) : Except Err Unit := do
  let q ← lift (readPtr dm m pp)
  let z ← lift (unstash dm .longDouble m ws)
  if q ≠ p ∨ z ≠ (v.toBits : Int) then throw .clobbered

/-- `Sem.ldHalfPut`, on an `FMem`. -/
def ldHalfPut (p : Pointer) (i x : Int) (m : FMem) : Except Err FMem := do
  let a ← lift (pconv dm σ.tags (.int .ullong) m (.ptr p))
  let a ← lift (padd dm σ m (.int .ullong) a.toPtr i)
  let m' ← lift (writeInt dm m .ullong a.toPtr x)
  pure (m'.emit (Interp.accessEvents dm.sizeofPointer .vwrite a.toPtr.addr 8 x))

/-- `Sem.ldPut`, on an `FMem`. -/
def ldPut (ws pp p : Pointer) (v : SV) (m : FMem) : Except Err FMem := do
  let _ ← ldHeld dm ws pp p v m
  let m1 ← ldHalfPut dm σ p 0 ((v.toBits % 2 ^ 64 : Nat) : Int) m
  let _ ← ldHeld dm ws pp p v m1
  let m2 ← ldHalfPut dm σ p 1 ((v.toBits / 2 ^ 64 : Nat) : Int) m1
  let _ ← ldHeld dm ws pp p v m2
  pure m2

/-- `Sem.ldAsg`, on an `FMem`. -/
def ldAsg (ws pp : Pointer) (r1 rr : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  fun m => do
  let (y, m1, fr) ← rr m
  let m2 ← lift (stash dm .longDouble m1 ws y.toBits)
  let (p, m3, fl) ← addrKept dm σ pp (.float .longDouble) r1 m2
  let (_, _, f) ← qstore dm σ (.float .longDouble) false (fun m => pure (p, m, fl)) (fun m => pure (y, m, fr))
    (fun m _ v => pure (v, m)) m3
  let m4 ← ldPut dm σ ws pp p.toPtr y m3
  pure (y, m4, f)

/-- `Sem.fpAsg`, on an `FMem`. -/
def fpAsg (vq : Bool) (ps : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let k := fcomTy t tr
  let (y, m1, fr) ← fpConv dm (fstF.fpAt dm r) (.float k) tr rr m
  let m2 ← lift (stash dm k m1 ps y.toBits)
  let (p, m3, fl) ← r1 m2
  fpStep dm σ fstF vq l r op t tr p fl y fr m3

/-- `Sem.heldAt`, on an `FMem`. -/
def heldAt (pp : Pointer) (p : SV) (fl : BFoot) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let q ← lift (readPtr dm m pp)
  if q ≠ p.toPtr then throw .clobbered
  pure (p, m, fl)

/-- `Sem.qvupdL`, on an `FMem`. -/
def qvupdL (pp : Pointer) (stash : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (p, m1, fl) ← addrKept dm σ pp t r1 m
  qvupd dm σ stash t aop kr post (heldAt dm pp p fl) r2 m1

/-- `Sem.qvupdBy`, on an `FMem`. -/
def qvupdBy (twice : Bool) (pp stash : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  match twice, pp with
  | true, _ => qvupd dm σ stash t aop kr post r1 r2
  | false, some pp => qvupdL dm σ pp stash t aop kr post r1 r2
  | false, none => fun m => pure (.int 0, m, {})

/-- `Sem.fpStepP`, on an `FMem`. -/
def fpStepP (vq : Bool) (ws pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) (p : SV) (fl : BFoot) (y : SV)
    (fr : BFoot) (m : FMem) : Except Err (SV × FMem × BFoot) :=
  if ldVol t vq then do
    let k := fcomTy t tr
    let (v, m1, f) ← qstore dm σ t false (fun m => pure (p, m, fl))
      (ptrConvRun dm (σ.fpAt dm (.binary op l r)) (fstF.fpAt dm (.binary op l r)) t (some (.rv (.float k)))
        (fpBin dm (fstF.fpAt dm (.binary op l r)) (fstF.fpAt dm l) (fstF.fpAt dm l) k (fbinOp op k)
          t (.float k)
          (fun m => qconvN dm σ fstF (some (.lv t ⟨false, vq⟩)) (p, m, {})) (fun m => pure (y, m, fr))))
      (fun m _ v => pure (v, m)) m
    let m2 ← lift (stash dm .longDouble m1 ws v.toBits)
    let m3 ← ldPut dm σ ws pp p.toPtr v m2
    pure (v, m3, f)
  else fpStep dm σ fstF vq l r op t tr p fl y fr m

/-- `Sem.fpAsgP`, on an `FMem`. -/
def fpAsgP (vq : Bool) (ps pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let k := fcomTy t tr
  let (y, m1, fr) ← fpConv dm (fstF.fpAt dm r) (.float k) tr rr m
  let m2 ← lift (stash dm k m1 ps y.toBits)
  let (p, m3, fl) ← addrKept dm σ pp t r1 m2
  let z ← lift (unstash dm k m3 ps)
  if z ≠ (y.toBits : Int) then throw .clobbered
  fpStepP dm σ fstF vq ps pp l r op t tr p fl y fr m3

/-- `Sem.fpAsgL`, on an `FMem`. -/
def fpAsgL (vq : Bool) (ps pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let k := fcomTy t tr
  let (p, m1, fl) ← addrKept dm σ pp t r1 m
  let (y, m2, fr) ← fpConv dm (fstF.fpAt dm r) (.float k) tr rr m1
  let m3 ← lift (stash dm k m2 ps y.toBits)
  let q ← lift (readPtr dm m3 pp)
  if q ≠ p.toPtr then throw .clobbered
  fpStepP dm σ fstF vq ps pp l r op t tr p fl y fr m3

/-- `Sem.fpAsgBy`, on an `FMem`. -/
def fpAsgBy (vq : Bool) (w : LvWay) (ps : Pointer) (pp : Option Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  match w, pp with
  | .twice, _ => fpAsg dm σ fstF vq ps l r op t tr r1 rr
  | .after, some pp => fpAsgP dm σ fstF vq ps pp l r op t tr r1 rr
  | .before, some pp => fpAsgL dm σ fstF vq ps pp l r op t tr r1 rr
  | _, _ => fun m => pure (.int 0, m, {})

/-- `Sem.fpPostNew`, on an `FMem`. -/
def fpPostNew (vq : Bool) (ps : Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) (p : SV) :
    FMem → Except Err (SV × FMem × BFoot) :=
  ptrConvRun dm (σ.fpAt dm (.binary op l oneE)) (fstF.fpAt dm (.binary op l oneE)) (.float k) (some (.rv (.float k)))
    (fpBin dm (fstF.fpAt dm (.binary op l oneE)) (fstF.fpAt dm l) (fstF.fpAt dm l) k (fbinOp op k) (.float k) (.float k)
      (fun m => do
        let (y, m1, f) ← qconvN dm σ fstF (some (.lv (.float k) ⟨false, vq⟩)) (p, m, {})
        let m2 ← lift (stash dm k m1 ps y.toBits)
        pure (y, m2, f))
      (fpConv dm (fstF.fpAt dm oneE) (.float k) (.int .int) fun m => pure (.int 1, m, {})))

/-- `Sem.fpPostStep`, on an `FMem`. -/
def fpPostStep (vq : Bool) (ps : Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) (p : SV) (fl : BFoot) :
    FMem → Except Err (SV × FMem × BFoot) := fun m => do
  let (y, _, _) ← qconvN dm σ fstF (some (.lv (.float k) ⟨false, vq⟩)) (p, m, {})
  let (_, m1, f) ← qstore dm σ (.float k) false (fun m => pure (p, m, fl)) (fpPostNew dm σ fstF vq ps l op k p)
    (fput dm σ vq (.float k)) m
  let z ← lift (unstash dm k m1 ps)
  if z ≠ (y.toBits : Int) then throw .clobbered
  pure (.flt k y.toBits, m1, f)

/-- `Sem.fpPostBy`, on an `FMem`. -/
def fpPostBy (vq : Bool) (w : LvWay) (ps : Pointer) (pp : Option Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind)
    (r1 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) := fun m =>
  match w, pp with
  | .twice, _ => do
    let (p, m1, fl) ← r1 m
    fpPostStep dm σ fstF vq ps l op k p fl m1
  | .none, _ | _, none => pure (.int 0, m, {})
  | _, some pp => do
    let (p, m1, fl) ← addrKept dm σ pp (.float k) r1 m
    fpPostStep dm σ fstF vq ps l op k p fl m1

/-- `Sem.bfRhs`, on an `FMem`. -/
def bfRhs (b : BitF) (r : Ast.Expr) (c : Option Cl) (R : FMem → Except Err (SV × FMem × BFoot)) :
    FMem → Except Err (SV × FMem × BFoot) :=
  match fltOf c with
  | some _ => ptrConvRun dm (σ.fpAt dm r) (fstF.fpAt dm r) (.int b.kind) c R
  | none => R

/-- `Sem.keptF`, on an `FMem`. -/
def keptF (k : FloatKind) (pf : Pointer) (y : SV) (fr : BFoot) (m : FMem) : Except Err (SV × FMem × BFoot) := do
  let z ← lift (unstash dm k m pf)
  if z = (y.toBits : Int) then pure (y, m, fr) else throw .clobbered

/-- `Sem.qbfNewF`, on an `FMem`. -/
def qbfNewF (b : BitF) (pf : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (k : FloatKind)
    (R1 : FMem → Except Err (SV × FMem × BFoot)) (y : SV) (fr : BFoot) : FMem → Except Err (SV × FMem × BFoot) :=
  ptrConvRun dm (σ.fpAt dm (.binary op l r)) (fstF.fpAt dm (.binary op l r)) (.int b.kind) (some (.rv (.float k)))
    (fpBin dm (fstF.fpAt dm (.binary op l r)) (fstF.fpAt dm l) (fstF.fpAt dm l) k (fbinOp op k)
      (.int b.kind) (.float k) (qmap R1 fun _ w => .ok (.int (dm.convert b.kind w.toInt))) (keptF dm k pf y fr))

/-- `Sem.qbfUpdF`, on an `FMem`. -/
def qbfUpdF (w : LvWay) (b : BitF) (ps pf : Pointer) (pp : Option Pointer) (l r : Ast.Expr) (op : Ast.BinOp)
    (k : FloatKind) (r1 R1 R2 : FMem → Except Err (SV × FMem × BFoot)) : FMem → Except Err (SV × FMem × BFoot) :=
  match w, pp with
  | .after, some pp => fun m => do
    let (y, m1, fr) ← R2 m
    let m2 ← lift (stash dm k m1 pf y.toBits)
    qbfPlaced dm b pp r1 fr (fun q => qbfStoreR dm { b with off := 0 } ps q
      (qbfNewF dm σ fstF b pf l r op k (qbfGet dm { b with off := 0 } q) y fr)) m2
  | .before, some pp => qbfPlacedL dm b pp (fun m y => stash dm k m pf y.toBits) r1 R2 fun y fr q =>
    qbfStoreR dm { b with off := 0 } ps q (qbfNewF dm σ fstF b pf l r op k (qbfGet dm { b with off := 0 } q) y fr)
  | _, _ => fun m => do
    let (y, m1, fr) ← R2 m
    let m2 ← lift (stash dm k m1 pf y.toBits)
    qbfStoreR dm b ps r1 (qbfNewF dm σ fstF b pf l r op k R1 y fr) m2

/-- `Sem.flexAddr`, on an `FMem`. -/
def flexAddr (m : FMem) (o : Nat) (t : CType) (r : SV) : Except UB SV := do
  let p ← padd dm σ m (.int .uchar) r.toPtr o
  pconv dm σ.tags t m p

mutual
/-- `Sem.qrun`, on an `FMem`. -/
def qrun (m : FMem) : Ast.Expr → Except Err (SV × FMem × BFoot)
  | .const (.int v _) => pure (.int v, m, {})
  | .const (.char v _) => pure (.int v, m, {})
  | .const (.float sp) =>
    match fltConst sp with
    | some (.longDouble, b) => do
      let (w, m1) ← runOp dm fstF (.ldc b) m
      pure (w, m1, {})
    | some (k, b) => pure (.flt k b, m, {})
    | none => pure (.int 0, m, {})
  | .ident x =>
    if reserved x then
      match σ.ids Elab.argsName with
      | some (.obj _ _ p) => vaStartRun dm σ fstF p m
      | _ => pure (.int 0, m, {})
    else
    match σ.ids x with
    | some (.obj _ _ p) => pure (.ptr p, m, {})
    | some (.enumC v) => pure (.int v, m, {})
    | some (.fn g _ _ _) =>
      match m.fnAt g with
      | some p => pure (.ptr p, m, {})
      | none => throw (.ub .notAFunction)
    | _ => pure (.int 0, m, {})
  | .string (.str .char vs) =>
    match σ.ids (Elab.strName vs) with
    | some (.obj _ _ p) => pure (.ptr p, m, {})
    | _ => pure (.int 0, m, {})
  | .paren e => qrun m e
  | .unary op e =>
    if op = "&" then qrun m e
    else if op = "-" ∧ (fltOf (qty dm σ e)).isSome then
      fpUn dm (fstF.fpAt dm (.unary op e)) (.neg ((fltOf (qty dm σ e)).getD .double)) (fun m => qrun m e >>= qconvN dm σ fstF (qty dm σ e)) m
    else if op = "+" ∧ (fltOf (qty dm σ e)).isSome then qrun m e >>= qconvN dm σ fstF (qty dm σ e)
    else qmap (if op = "!" then qtest dm fstF (qty dm σ e) (fun m => qrun m e >>= qconvN dm σ fstF (qty dm σ e))
      else fun m => qrun m e >>= qconvN dm σ fstF (qty dm σ e)) (fun m1 v =>
      if op = "*" then if fnPtrCl (qty dm σ e) then derefFn m1 v else pure v
      else
        let x := v.toInt
        let k := dm.promote (kindOfCl (qty dm σ e))
        if op = "-" then .int <$> dm.neg k (dm.convert k x)
        else if op = "~" then pure (.int (dm.bnot k (dm.convert k x)))
        else if op = "!" then pure (.int (bit (x == 0)))
        else pure (.int (dm.convert k x))) m
  | .cast tn e => castRun dm (σ.fpAt dm e) (fstF.fpAt dm e) tn (offCast dm σ tn e) (qty dm σ e) (fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e)) m
  | .index a i =>
    match (qty dm σ a).map Cl.vt, (qty dm σ i).map Cl.vt with
    | some (.pointer _ t), _ =>
      qbin (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a))
        (fun m => qrun m i >>= qconvN dm σ fstF (qty dm σ i))
        (fun m2 va vi => padd dm σ m2 t va.toPtr vi.toInt) m
    | _, some (.pointer _ t) =>
      qbin (fun m => qrun m i >>= qconvN dm σ fstF (qty dm σ i))
        (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a))
        (fun m2 vi va => padd dm σ m2 t vi.toPtr va.toInt) m
    | _, _ => pure (.int 0, m, {})
  | .binary op a b =>
    let ta := ((qty dm σ a).map Cl.vt).getD (.int .int)
    let tb := ((qty dm σ b).map Cl.vt).getD (.int .int)
    match op with
    | .land => do
      let (va, m1, fa) ← qtest dm fstF (qty dm σ a) (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a)) m
      if va.toInt == 0 then pure (.int 0, m1, fa.settle)
      else qseq fa (qmap (qtest dm fstF (qty dm σ b) fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b))
        fun _ vb => pure (.int (bit (vb.toInt != 0)))) m1
    | .lor => do
      let (va, m1, fa) ← qtest dm fstF (qty dm σ a) (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a)) m
      if va.toInt == 0 then
        qseq fa (qmap (qtest dm fstF (qty dm σ b) fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b))
          fun _ vb => pure (.int (bit (vb.toInt != 0)))) m1
      else pure (.int 1, m1, fa.settle)
    | op =>
      if fltConv ta tb then
        fpBin dm (fstF.fpAt dm (.binary op a b)) (fstF.fpAt dm a) (fstF.fpAt dm b) (fcomTy ta tb)
          (fbinOp op (fcomTy ta tb)) ta tb (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a))
          (fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b)) m
      else
      match ta, tb, cmpOf op with
      | .int _, .pointer _ t, none =>
        qbin (fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b))
          (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a))
          (fun m2 vb va => padd dm σ m2 t vb.toPtr va.toInt) m
      | _, _, _ =>
      qbin (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a))
        (fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b)) (fun m2 va vb =>
          match ta, tb with
          | .pointer _ t, .int _ =>
            match cmpOf op with
            | some cop => pcmp m2 cop va.toPtr vb.toPtr
            | none =>
              if op = .add then padd dm σ m2 t va.toPtr vb.toInt
              else padd dm σ m2 t va.toPtr (-vb.toInt)
          | .int _, .pointer _ _ => pcmp m2 ((cmpOf op).getD .eq) va.toPtr vb.toPtr
          | .pointer _ t, .pointer _ _ =>
            match cmpOf op with
            | some cop => pcmp m2 cop va.toPtr vb.toPtr
            | none => pdiff dm σ m2 t va.toPtr vb.toPtr
          | _, _ =>
            let ka := kindOfCl (qty dm σ a)
            let kb := kindOfCl (qty dm σ b)
            let k := dm.commonKind ka kb
            let x := va.toInt
            let y := vb.toInt
            match arithOf op, cmpOf op with
            | some aop, _ =>
              if aop.isShift then
                .int <$> dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
                  (dm.convert (dm.promote kb) y)
              else .int <$> dm.arith aop k (dm.convert k x) (dm.convert k y)
            | none, some cop => pure (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
            | none, none => pure (.int 0)) m
  | .cond c a b => do
    let k := dm.commonKind (kindOfCl (qty dm σ a)) (kindOfCl (qty dm σ b))
    let (vc, m1, fc) ← qtest dm fstF (qty dm σ c) (fun m => qrun m c >>= qconvN dm σ fstF (qty dm σ c)) m
    match (qty dm σ (.cond c a b)).map Cl.vt with
    | some (.pointer q t) =>
      if vc.toInt != 0 then
        qseq fc (condArm dm σ fstF (.pointer q t) (qty dm σ a)
          fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a)) m1
      else
        qseq fc (condArm dm σ fstF (.pointer q t) (qty dm σ b)
          fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b)) m1
    | some (.composite ..) =>
      if vc.toInt != 0 then qseq fc (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a)) m1
      else qseq fc (fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b)) m1
    | some (.float k) =>
      if vc.toInt != 0 then
        qseq fc (ptrConvRun dm (σ.fpAt dm a) (fstF.fpAt dm a) (.float k) (qty dm σ a)
          fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a)) m1
      else
        qseq fc (ptrConvRun dm (σ.fpAt dm b) (fstF.fpAt dm b) (.float k) (qty dm σ b)
          fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b)) m1
    | _ =>
    if vc.toInt != 0 then
      qseq fc (qmap (fun m => qrun m a >>= qconvN dm σ fstF (qty dm σ a))
        fun _ va => pure (.int (dm.convert k va.toInt))) m1
    else
      qseq fc (qmap (fun m => qrun m b >>= qconvN dm σ fstF (qty dm σ b))
        fun _ vb => pure (.int (dm.convert k vb.toInt))) m1
  | .comma (.cast tn (.call f args)) b => do
    let (_, m1, fa) ← if voidName tn then
        callRun σ callF f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ fstF (qty dm σ f))
          (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) true m
      else castRun dm (σ.fpAt dm (.call f args)) (fstF.fpAt dm (.call f args)) tn (offCast dm σ tn (.call f args)) (qty dm σ (.call f args)) (fun m =>
          callRun σ callF f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ fstF (qty dm σ f))
            (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) false m >>=
            qconv dm σ fstF (qty dm σ (.call f args))) m >>=
        qconv dm σ fstF (qty dm σ (.cast tn (.call f args)))
    qseq fa (fun m => qrun m b >>= qconv dm σ fstF (qty dm σ b)) m1
  | .comma (.cast tn e) b => do
    let (_, m1, fa) ← if voidName tn then qrun m e >>= qconv dm σ fstF (qty dm σ e)
      else castRun dm (σ.fpAt dm e) (fstF.fpAt dm e) tn (offCast dm σ tn e) (qty dm σ e) (fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e)) m >>=
        qconv dm σ fstF (qty dm σ (.cast tn e))
    qseq fa (fun m => qrun m b >>= qconv dm σ fstF (qty dm σ b)) m1
  | .comma (.call f args) b => do
    let (_, m1, fa) ← callRun σ callF f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ fstF (qty dm σ f))
            (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) true m
    qseq fa (fun m => qrun m b >>= qconv dm σ fstF (qty dm σ b)) m1
  | .comma a b => do
    let (_, m1, fa) ← qrun m a >>= qconv dm σ fstF (qty dm σ a)
    qseq fa (fun m => qrun m b >>= qconv dm σ fstF (qty dm σ b)) m1
  | .member e arrow f =>
    match bfMemV dm σ e arrow f with
    | some (b, u) => qvbGet dm σ b u (if arrow then fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e) else fun m => qrun m e) m
    | none =>
    match bfMem dm σ e arrow f with
    | some b =>
      if !bfDir e (volBase arrow (volIn dm σ e) (qty dm σ e)) then
        match placePtr σ with
        | some pp => qbfGetP dm b pp (if arrow then fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e)
            else fun m => qrun m e) m
        | none => pure (.int 0, m, {})
      else do
      let (r, m1, fp) ← (if arrow then fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e)
        else fun m => qrun m e) m
      let x ← lift (bfRead dm m1 r.toPtr b)
      pure (.int x, m1, { fp with rd := bfSpan dm b r.toPtr :: fp.rd })
    | none =>
    qmap (if arrow then fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e) else fun m => qrun m e)
      (fun m1 r =>
        match (qty dm σ e).bind (Cl.base arrow) with
        | some (.composite k tag, _) =>
          match σ.member? k tag f with
          | some (o, _) =>
            pure (.ptr { r.toPtr with addr := (r.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })
          | none =>
            match σ.flexOf? k tag f with
            | some (o, t, _) => flexAddr dm σ m1 o t r
            | none => pure (.int 0)
        | _ =>
          match rvMem dm σ e (qty dm σ e) f with
          | some (o, t) => aggVal dm σ m1 o t r
          | none =>
            match rvBit dm σ e (qty dm σ e) f with
            | some b => bitVal dm b r
            | none => pure (.int 0)) m
  | .assign op l r =>
    match qty dm σ l with
    | some (.lv t q) =>
      match vkind (some (.lv t q)) with
      | some k =>
        if op = "=" then
          qstore dm σ (.int k) false (fun m => qrun m l)
            (ptrConvRun dm (σ.fpAt dm r) (fstF.fpAt dm r) (.int k) (qty dm σ r) fun m => qrun m r >>= qconv dm σ fstF (qty dm σ r))
            (fun m2 p v => vasgn dm σ k m2 p v) m
        else if fltConv (.int k) (((qty dm σ r).map Cl.vt).getD (.int .int)) then
          match stashPtr σ (fcomTy (.int k) (((qty dm σ r).map Cl.vt).getD (.int .int))) with
          | some ps =>
            fpAsgBy dm σ fstF true (lvWay σ l r (volIn dm σ l) (placeFor σ l r).isSome) ps (placeFor σ l r) l r
              (binOf ((compoundOf op).getD .add)) (.int k) (((qty dm σ r).map Cl.vt).getD (.int .int))
              (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
          | none => pure (.int 0, m, {})
        else
          qvupdBy dm σ (vtwice l (volIn dm σ l)) (volPlace σ r) (vstash r (volConv (volIn dm σ r) (qty dm σ r)) (scratchPtr σ)) (.int k)
            ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false (fun m => qrun m l)
            (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
      | none =>
      if op = "=" then
        if ldVol t q.volatile then
          match widePtr σ, placePtr σ with
          | some ws, some pp =>
            ldAsg dm σ ws pp (fun m => qrun m l)
              (ptrConvRun dm (σ.fpAt dm r) (fstF.fpAt dm r) t (qty dm σ r) fun m => qrun m r >>= qconv dm σ fstF (qty dm σ r)) m
          | _, _ => pure (.int 0, m, {})
        else
        qstore dm σ t false (fun m => qrun m l)
          (ptrConvRun dm (σ.fpAt dm r) (fstF.fpAt dm r) t (qty dm σ r) fun m => qrun m r >>= qconv dm σ fstF (qty dm σ r))
          (fun m2 p v => do
            if (vty (some (.lv t q))).isSome then vasgnP dm σ t m2 p v else
            let m' ← pstore dm σ m2 t p (match t with
              | .int k => v.conv dm k
              | _ => v)
            let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
            pure (w, m')) m
      else if vptr t q then
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (volPlace σ r) (vstash r (volConv (volIn dm σ r) (qty dm σ r)) (scratchPtr σ)) t
          ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false (fun m => qrun m l)
          (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
      else if fltConv t (((qty dm σ r).map Cl.vt).getD (.int .int)) then
        match stashPtr σ (fcomTy t (((qty dm σ r).map Cl.vt).getD (.int .int))) with
        | some ps =>
          fpAsgBy dm σ fstF q.volatile (lvWay σ l r (ldIn t q.volatile (volIn dm σ l)) (placeFor σ l r).isSome) ps (placeFor σ l r) l r
            (binOf ((compoundOf op).getD .add)) t (((qty dm σ r).map Cl.vt).getD (.int .int))
            (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
        | none => pure (.int 0, m, {})
      else
        qstore dm σ t true (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r))
          (fun m2 p y => qupd dm σ t ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false
            m2 p y) m
    | _ =>
      match bfLV dm σ l, scratchPtr σ with
      | some (b, u), some ps =>
        if op = "=" then
          qvbStore dm σ (bfWay (nfId σ) l r) (placeFor σ l r) b u ps (fun m => qbase m l)
            (bfRhs dm σ fstF b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
        else
          match compoundOf op, unitPtr σ with
          | some aop, some pu =>
            qvbUpd dm σ (bfWay (nfId σ) l r) (placeFor σ l r) b u ps pu aop (kindOfCl (qty dm σ r)) (fun m => qbase m l)
              (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
          | _, _ => pure (.int 0, m, {})
      | _, _ =>
      match bfL dm σ l, scratchPtr σ with
      | some b, some ps =>
        match compoundOf op, fltOf (qty dm σ r) with
        | some aop, some k =>
          match stashPtr σ k with
          | some pf =>
            qbfUpdF dm σ fstF (bfWay (nfId σ) l r) b ps pf (placeFor σ l r) l r (binOf aop) k (fun m => qbase m l)
              (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
          | none => pure (.int 0, m, {})
        | _, _ =>
        match bfWay (nfId σ) l r, placeFor σ l r with
        | .after, some pp =>
          if op = "=" then
            qbfStoreP dm b ps pp (fun m => qbase m l)
              (bfRhs dm σ fstF b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
          else
            match compoundOf op with
            | some aop =>
              qbfUpdP dm b ps pp aop (kindOfCl (qty dm σ r)) (fun m => qbase m l)
                (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
            | none => pure (.int 0, m, {})
        | .before, some pp =>
          if op = "=" then
            qbfStoreL dm b ps pp (fun m => qbase m l)
              (bfRhs dm σ fstF b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
          else
            match compoundOf op with
            | some aop =>
              qbfUpdL dm b ps pp aop (kindOfCl (qty dm σ r)) (fun m => qbase m l)
                (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
            | none => pure (.int 0, m, {})
        | _, _ =>
        if op = "=" then
          qbfStoreR dm b ps (fun m => qbase m l)
              (bfRhs dm σ fstF b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
        else
          match compoundOf op with
          | some aop =>
            qbfUpdR dm b ps aop (kindOfCl (qty dm σ r)) (fun m => qbase m l) (fun m => qrun m l)
              (fun m => qrun m r >>= qconvN dm σ fstF (qty dm σ r)) m
          | none => pure (.int 0, m, {})
      | _, _ => pure (.int 0, m, {})
  | .prefix dec l =>
    match qty dm σ l with
    | some (.lv t q) =>
      match vkind (some (.lv t q)) with
      | some k =>
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (placePtr σ) none (.int k) (if dec then .sub else .add) .int false (fun m => qrun m l)
          (fun m => pure (.int 1, m, {})) m
      | none =>
      if fltTyp t then
        match stashPtr σ (fcomTy t (.int .int)) with
        | some ps =>
          fpAsgBy dm σ fstF q.volatile (lvWay σ l oneE (ldIn t q.volatile (volIn dm σ l)) (placePtr σ).isSome) ps (placePtr σ) l oneE
            (binOf (if dec then .sub else .add)) t (.int .int) (fun m => qrun m l) (fun m => pure (.int 1, m, {})) m
        | none => pure (.int 0, m, {})
      else if vptr t q then
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (placePtr σ) none t (if dec then .sub else .add) .int false (fun m => qrun m l)
          (fun m => pure (.int 1, m, {})) m
      else
      qstore dm σ t true (fun m => qrun m l) (fun m => pure (.int 1, m, {}))
        (fun m2 p y => qupd dm σ t (if dec then .sub else .add) .int false m2 p y) m
    | _ =>
      match bfLV dm σ l, scratchPtr σ, unitPtr σ with
      | some (b, u), some ps, some pu =>
        qvbUpd dm σ (bfWay (nfId σ) l oneE) (placePtr σ) b u ps pu (if dec then .sub else .add) .int (fun m => qbase m l)
          (fun m => pure (.int 1, m, {})) m
      | _, _, _ =>
      match bfL dm σ l, scratchPtr σ with
      | some b, some ps =>
        match bfWay (nfId σ) l oneE, placePtr σ with
        | .after, some pp =>
          qbfUpdP dm b ps pp (if dec then .sub else .add) .int (fun m => qbase m l)
            (fun m => pure (.int 1, m, {})) m
        | .before, some pp =>
          qbfUpdL dm b ps pp (if dec then .sub else .add) .int (fun m => qbase m l)
            (fun m => pure (.int 1, m, {})) m
        | _, _ =>
          qbfUpdR dm b ps (if dec then .sub else .add) .int (fun m => qbase m l) (fun m => qrun m l)
            (fun m => pure (.int 1, m, {})) m
      | _, _ => pure (.int 0, m, {})
  | .postfix dec l =>
    match qty dm σ l with
    | some (.lv t q) =>
      match vkind (some (.lv t q)) with
      | some k =>
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (placePtr σ) none (.int k) (if dec then .sub else .add) .int true (fun m => qrun m l)
          (fun m => pure (.int 1, m, {})) m
      | none =>
      match t with
      | .float k =>
        match stashPtr σ k with
        | some ps =>
          fpPostBy dm σ fstF q.volatile (lvWay σ l oneE (volIn dm σ l) (placePtr σ).isSome) ps (placePtr σ) l
            (binOf (if dec then .sub else .add)) k (fun m => qrun m l) m
        | none => pure (.int 0, m, {})
      | _ =>
      if vptr t q then
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (placePtr σ) none t (if dec then .sub else .add) .int true (fun m => qrun m l)
          (fun m => pure (.int 1, m, {})) m
      else
      qstore dm σ t true (fun m => qrun m l) (fun m => pure (.int 1, m, {}))
        (fun m2 p y => qupd dm σ t (if dec then .sub else .add) .int true m2 p y) m
    | _ =>
      match bfLV dm σ l, scratchPtr σ, unitPtr σ with
      | some (b, u), some ps, some pu =>
        qvbPost dm σ (bfWay (nfId σ) l oneE) (placePtr σ) b u ps pu (if dec then .sub else .add) (fun m => qbase m l) m
      | _, _, _ =>
      match bfL dm σ l, scratchPtr σ with
      | some b, some ps =>
        match bfBase l, placePtr σ with
        | false, some pp => qbfPostP dm b ps pp (if dec then .sub else .add) (fun m => qbase m l) m
        | _, _ => qbfPost dm b ps (if dec then .sub else .add) (fun m => qbase m l) (fun m => qrun m l) m
      | _, _ => pure (.int 0, m, {})
  | .call f args => callRun σ callF f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ fstF (qty dm σ f))
            (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) false m
  | .sizeofE e =>
    pure (.int (((qty dm σ e).map fun c => szNum dm σ.tags false c.ty).getD 0), m, {})
  | .sizeofT tn =>
    pure (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags false)).getD 0), m, {})
  | .compound (.mk _ d) items b =>
    match d.name?.bind σ.ids with
    | some (.obj t _ p) => do
      let (m1, f) ← linitF dm σ fstF (tabE none (qtyTab dm σ items))
        (tabE (fun m => pure (.int 0, m, {})) (qrunTab items)) m t p (unbraceAt t (.list items b))
      pure (.ptr p, m1, f)
    | _ => pure (.int 0, m, {})
  | .alignofT tn =>
    pure (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags true)).getD 0), m, {})
  | .generic c as =>
    match (qty dm σ c).bind fun cc => genIx σ cc.vt as with
    | some i => qrunGen m as i
    | none => pure (.int 0, m, {})
  | .trailing x as =>
    if as.isEmpty then pure (.ptr .null, m, {})
    else match σ.ids x with
      | some (.obj _ _ p) => do
        let (m1, f) ← qrunTrail m p 0 as
        pure (.ptr p, m1, f)
      | _ => pure (.int 0, m, {})
  | _ => pure (.int 0, m, {})

/-- `Sem.qbase`, on an `FMem`. -/
def qbase (m : FMem) : Ast.Expr → Except Err (SV × FMem × BFoot)
  | .member e arrow _ => if arrow then qrun m e >>= qconv dm σ fstF (qty dm σ e) else qrun m e
  | _ => pure (.int 0, m, {})

/-- `Sem.qrunTab`, on an `FMem`. -/
def qrunTab : List Ast.InitItem → List (Ast.Expr × (FMem → Except Err (SV × FMem × BFoot)))
  | [] => []
  | .mk _ (.expr e) :: rest =>
    (e, fun m => qrun m e >>= qconv dm σ fstF (qty dm σ e)) :: qrunTab rest
  | .mk _ (.list items _) :: rest => qrunTab items ++ qrunTab rest

/-- `Sem.qrunGen`, on an `FMem`. -/
def qrunGen (m : FMem) : List Ast.GenericAssoc → Nat → Except Err (SV × FMem × BFoot)
  | [], _ => pure (.int 0, m, {})
  | .mk _ e :: _, 0 => qrun m e
  | _ :: rest, i + 1 => qrunGen m rest i

/-- `Sem.qrunArgs`, on an `FMem`. -/
def qrunArgs (m : FMem) (o : Bool) : List Ast.Expr → List CType → Except Err (List SV × FMem × BFoot)
  | a :: as, t :: ts =>
    qargsCons (qmap (ptrConvRun dm (σ.fpAt dm a) (fstF.fpAt dm a) t (qty dm σ a) fun m => qrun m a >>= qconv dm σ fstF (qty dm σ a))
      fun _ w => argVal dm o t (((qty dm σ a).map Cl.vt).getD .void) w)
      (fun m => qrunArgs m o as ts) m
  | _, _ => pure ([], m, {})

/-- `Sem.qrunTrail`, on an `FMem`. -/
def qrunTrail (m : FMem) (p : Pointer) (i : Nat) : List Ast.Expr → Except Err (FMem × BFoot)
  | [] => pure (m, {})
  | a :: as =>
    qtrailCons (fun m => lstoreF dm σ m (trailTy dm (qty dm σ a)) (slotRun dm σ (trailTy dm (qty dm σ a)) p (Elab.slotPos dm σ.tags (trailTy dm (qty dm σ a)) i))
        (ptrConvRun dm (σ.fpAt dm a) (fstF.fpAt dm a) (trailTy dm (qty dm σ a)) (qty dm σ a) fun m => qrun m a >>= qconv dm σ fstF (qty dm σ a)))
      (fun m => qrunTrail m p (Elab.slotEnd dm σ.tags (trailTy dm (qty dm σ a)) i) as) m
end

/-- `Sem.qval`, on an `FMem`. -/
def qval (m : FMem) (e : Ast.Expr) : Except Err (SV × FMem × BFoot) :=
  qrun dm σ fstF callF m e >>= qconv dm σ fstF (qty dm σ e)

/-- `Sem.qvalN`, on an `FMem`. -/
def qvalN (m : FMem) (e : Ast.Expr) : Except Err (SV × FMem × BFoot) := qnum (fun m => qval dm σ fstF callF m e) m

/-- `Sem.qdisc`, on an `FMem`. -/
def qdisc (m : FMem) : Ast.Expr → Except Err (SV × FMem × BFoot)
  | .call f args => callRun σ callF f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun dm σ fstF callF m f >>= qconv dm σ fstF (qty dm σ f))
        (fun ps m => qrunArgs dm σ fstF callF m (Ast.oldFn f).1 args ps) true m
  | e => qval dm σ fstF callF m e

/-- `Sem.pcval`, on an `FMem`. -/
def pcval (m : FMem) (c : Ast.Expr) : Except Err (Int × FMem) := do
  let (v, m', _) ← qvalN dm σ fstF callF m c
  match v with
  | .ptr p =>
    match m'.ptrEq p .null with
    | .ok b => pure (if b then 0 else 1, m')
    | .error u => throw (.ub u)
  | .flt k b => do
    let (x, m2) ← runOp dm fstF (.test k b) m'
    pure (x.toInt, m2)
  | v => pure (v.toInt, m')

/-- `Sem.peff`, on an `FMem`. -/
def peff (m : FMem) : Ast.Expr → Except Err FMem
  | .cast tn e =>
    if voidName tn then peff m e else (qdisc dm σ fstF callF m (.cast tn e)).map fun p => p.2.1
  | .paren e => peff m e
  | .comma a b => do
    let m1 ← peff m a
    peff m1 b
  | .cond c a b =>
    if condConv dm σ c a b then (qdisc dm σ fstF callF m (.cond c a b)).map fun p => p.2.1
    else do
      let (x, m1) ← pcval dm σ fstF callF m c
      if x != 0 then peff m1 a else peff m1 b
  | e => (qdisc dm σ fstF callF m e).map fun p => p.2.1

/-- `Sem.condv`, on an `FMem`. -/
def condv (cv : FMem → Ast.Expr → Except Err (Int × FMem)) (m : FMem) :
    Option Ast.Expr → Except Err (Int × FMem)
  | none => .ok (1, m)
  | some c => cv m c

/-- `Sem.stepv`, on an `FMem`. -/
def stepv (ef : FMem → Ast.Expr → Except Err FMem) (m : FMem) : Option Ast.Expr → Except Err FMem
  | none => .ok m
  | some e => ef m e

/-- `Sem.lundef`, on an `FMem`. -/
def lundef (E : TypeEnv) (m : FMem) (p : Pointer) (t : CType) : Except UB FMem :=
  match sizeAlign dm E t with
  | some (sz, a) => m.storeBytes p (Interp.staleBytes t sz) a
  | none => .ok m

/-- `Sem.lundefB`, on an `FMem`. -/
def lundefB (m : FMem) (p : Pointer) (t : CType) : Except Err FMem := do
  let m ← lift (lundef dm σ.tags m p t)
  lzeros dm σ fstF p (lbitRuns dm σ.tags t) m

/-- `Sem.linit`, on an `FMem`. -/
def linit (m : FMem) (t : CType) (p : Pointer) (e : Ast.Expr) : Except Err FMem :=
  lstore dm σ m t (fun m => .ok (.ptr p, m, {}))
    (settled (ptrConvRun dm (σ.fpAt dm e) (fstF.fpAt dm e) t (qty dm σ e) fun m => qval dm σ fstF callF m e))

/-- `Sem.lval`, on an `FMem`. -/
def lval (l : LLeaf) (m : FMem) : Except Err (SV × FMem × BFoot) :=
  match l.cv with
  | some v => .ok (.int v, m, {})
  | none => qval dm σ fstF callF m l.e

/-- `Sem.lleaves`, on an `FMem`. -/
def lleaves (p : Pointer) : List LLeaf → FMem → Except Err FMem
  | [], m => .ok m
  | l :: ls, m =>
    match l.pk with
    | some _ => lleaves p ls m
    | none =>
      match l.bf with
      | none => do
        let m ← lstore dm σ m l.ty (lat dm σ p l.path) (lleafRun dm σ fstF (qty dm σ l.e) l (lval dm σ fstF callF l))
        lleaves p ls m
      | some (bit, w) =>
        match l.ty, scratchPtr σ with
        | .int k, some ps => do
          let (_, m, _) ← qbfStoreR dm ⟨0, bit, w, k⟩ ps (lat dm σ p l.path) (qnum (lleafRun dm σ fstF (qty dm σ l.e) l (lval dm σ fstF callF l))) m
          lleaves p ls m
        | _, _ => .ok m

/-- `Sem.linitI`, on an `FMem`. -/
def linitI (m : FMem) (t : CType) (p : Pointer) : Ast.Init → Except Err FMem
  | .expr e => linit dm σ fstF callF m t p e
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ fstF p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ fstF p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleaves dm σ fstF callF p ls m
    | none => .ok m

/-- `Sem.lstoreI`, on an `FMem`. -/
def lstoreI (vol : Bool) (m : FMem) (t : CType) (r1 r2 : FMem → Except Err (SV × FMem × BFoot)) :
    Except Err FMem :=
  match vol, t with
  | true, .int k => (qstore dm σ (.int k) false r1 r2 (fun m p v => vasgn dm σ k m p v) m).map (·.2.1)
  | true, .pointer q u =>
    (qstore dm σ (.pointer q u) false r1 r2 (fun m p v => vasgnP dm σ (.pointer q u) m p v) m).map (·.2.1)
  | true, .float k => (qstore dm σ (.float k) false r1 r2 (fun m p v => vasgnP dm σ (.float k) m p v) m).map (·.2.1)
  | _, t => lstore dm σ m t r1 r2

/-- `Sem.lzerosI`, on an `FMem`. -/
def lzerosI (vol : Bool) (p : Pointer) : List (Nat × CType × List LStep) → FMem → Except Err FMem
  | [], m => .ok m
  | (_, t, path) :: zs, m => do
    let m ← lstoreI dm σ vol m t (lat dm σ p path) (lzeroRun dm fstF t)
    lzerosI vol p zs m

/-- `Sem.lleavesV`, on an `FMem`. -/
def lleavesV (p : Pointer) : List LLeaf → FMem → Except Err FMem
  | [], m => .ok m
  | l :: ls, m =>
    match l.pk with
    | some _ => lleavesV p ls m
    | none => do
      let m ← lstoreI dm σ true m l.ty (lat dm σ p l.path) (lleafRun dm σ fstF (qty dm σ l.e) l (lval dm σ fstF callF l))
      lleavesV p ls m

/-- `Sem.linitV`, on an `FMem`. -/
def linitV (m : FMem) (t : CType) (p : Pointer) : Ast.Init → Except Err FMem
  | .expr e =>
    lstoreI dm σ true m t (fun m => .ok (.ptr p, m, {}))
      (settled (ptrConvRun dm (σ.fpAt dm e) (fstF.fpAt dm e) t (qty dm σ e) fun m => qval dm σ fstF callF m e))
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ fstF p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzerosI dm σ fstF true p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleavesV dm σ fstF callF p ls m
    | none => .ok m

/-- `Sem.linitD`, on an `FMem`. -/
def linitD (m : FMem) (x : String) (t : CType) (p : Pointer) (i : Ast.Init) :
    Except Err FMem :=
  if Elab.isLitName x then .ok m
  else if σ.volId x then linitV dm σ fstF callF m t p i
  else linitI dm σ fstF callF m t p i

/-- `Sem.lstores`, on an `FMem`. -/
def lstores : List CType → List Pointer → List SV → FMem → Except UB FMem
  | t :: ts, p :: ps, v :: vs, m => do
    let m1 ← pstore dm σ m t p v
    lstores ts ps vs m1
  | _, _, _, m => .ok m

/-- `Sem.lleafS`, on an `FMem`. -/
def lleafS (p : Pointer) (l : LLeaf) (m : FMem) : Except Err FMem :=
  match l.pk, l.bf, l.ty with
  | none, some (bit, w), .int k => do
    let (v, m, _) ← qnum (lleafRun dm (σ.trAt dm l.ty l.e) (fstF.trAt dm σ l.ty l.e) (qty dm (σ.trAt dm l.ty l.e) l.e) l
      (lval dm (σ.trAt dm l.ty l.e) (fstF.trAt dm σ l.ty l.e) callF l)) m
    lbitS dm σ p l.path bit w ((bfBits w (dm.convert k v.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w) m
  | _, _, _ => lleaves dm (σ.trAt dm l.ty l.e) (fstF.trAt dm σ l.ty l.e) callF p [l] m

/-- `Sem.lleavesS`, on an `FMem`. -/
def lleavesS (p : Pointer) : List LLeaf → FMem → Except Err FMem
  | [], m => .ok m
  | l :: ls, m => do
    if l.pk.isNone && l.cv.isNone && trNone dm σ l.ty l.e then throw .room
    let m ← lleafS dm σ fstF callF p l m
    lleavesS p ls m

/-- `Sem.linitS`, on an `FMem`. -/
def linitS (m : FMem) (t : CType) (p : Pointer) : Ast.Init → Except Err FMem
  | .expr e => if trNone dm σ t e then throw .room else linit dm (σ.trAt dm t e) (fstF.trAt dm σ t e) callF m t p e
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ.atStart FStore.start p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ.atStart FStore.start p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleavesS dm σ fstF callF p ls m
    | none => .ok m

/-- `Sem.linitObjs`, on an `FMem`. -/
def linitObjs (ptrs : String → Pointer) : List LObj → FMem → Except Err FMem
  | [], m => .ok m
  | o :: os, m => do
    let m ← match o.init with
      | some i => linitS dm o.σ fstF callF m o.ty (ptrs o.name) i
      | none => .ok m
    linitObjs ptrs os m

end safecc.Front.Sem.Fast
