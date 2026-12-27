-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PBase

/-!
# Volatile bit-fields

What an access to an object of `volatile`-qualified type is, is implementation-defined
(§6.7.3p7). For a bit-field safecc says: one access of its *unit*, the aligned sequence of
bytes as wide as its declared type that contains it, or a narrower one if another member
lies in that (docs/planning/10-volatile.md). This file has the rule (`bfUnit`), written for
the semantics on its own, and the read, the assignment and the update by it, each with
the accesses it makes (`Event`). `safecc.Front.Sem.ElabVolBit` proves that the elaborator
does the same. The unsigned type that the implementation computes with (`uwork`) has no
bearing on a value here, as it is no narrower than the unit.
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : PEnv)

/-- The unsigned type in which the bits of a unit of the kind `uk` are computed with: no narrower than it. -/
def uwork (uk : IntKind) : IntKind := if uk = .ullong then .ullong else .uint

/-- The unit that an access to a volatile bit-field accesses (§6.7.3p7): the unsigned type of its
size, its offset `off` from the member of the core type that has the run of bit-fields, and
the first bit `sh` that the bit-field has in it. -/
structure BUnit where
  kind : IntKind
  off : Nat
  sh : Nat
  deriving DecidableEq, Repr

/-- The aligned sequence of `dm.sizeOf uk` bytes of the structure with the first bit of the
bit-field `b`, if the bit-field lies in it, and it lies in the `len` bytes of the run from the
offset `b.off`, so that no byte of it is one of another member (§3.14p3, §6.7.2.1p11). -/
def unitIn (len : Nat) (b : BitF) (uk : IntKind) : Option BUnit :=
  let s := dm.sizeOf uk
  let first := 8 * b.off + b.bit
  let u := first / (8 * s) * s
  if b.off ≤ u ∧ u + s ≤ b.off + len ∧ first + b.width ≤ 8 * (u + s) then some ⟨uk, u - b.off, first - 8 * u⟩ else none

/-- The unit of a volatile bit-field `b` in a run of `len` bytes: that of the size of the declared
type, or the widest narrower one that has no byte of another member; `none` where the
bit-field crosses the boundary of every narrower one, whose accesses are not of the fragment. -/
def bfUnit (len : Nat) (b : BitF) : Option BUnit :=
  ([IntKind.ullong, .uint, .ushort, .uchar].filter fun uk => dm.sizeOf uk ≤ dm.sizeOf b.kind).findSome?
    (unitIn dm len b)

/-- The object at offset `o` in the one that `r` designates (§6.5.2.3p3). -/
def qoff (o : Nat) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  qmap r fun _ v => .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })

/-- The unit of the kind `uk` at the byte `o` of the bytes at `v` (`Elab.unitLv`): a pointer that is not
aligned for it is undefined (§6.3.2.3p7), and the first unit needs no arithmetic. -/
def unitAddr (uk : IntKind) (o : Nat) (m : Mem) (v : SV) : Except UB SV := do
  let p ← if o = 0 then pure v else padd dm σ m (.int .uchar) v.toPtr o
  pconv dm σ.tags (.int uk) m p

/-- One volatile load of the unit of the kind `uk` at the byte `o` of the bytes that `r` gives
(§6.7.3p7): its value, an access that is observed with it. -/
def unitGet (uk : IntKind) (o : Nat) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, f) ← r m
  let q ← lift (unitAddr dm σ uk o m1 p)
  let (x, m2) ← lift (vget dm σ uk m1 q.toPtr)
  pure (.int x.toInt, m2, { f with rd := ⟨q.toPtr, dm.sizeOf uk, none⟩ :: f.rd, wr := ⟨q.toPtr, dm.sizeOf uk, none⟩ :: f.wr })

/-- The value of a unit of `W` bits that has the value `old`, once the bits `U`, at their place, are
stored in its `w` bits from the bit `sh` on: the others keep their values (§3.14p2). -/
def unitNew (W sh w old U : Nat) : Nat := (old &&& (2 ^ W - 1 - (2 ^ w - 1) * 2 ^ sh)) ||| U

/-- The unit as `raw` gives it, for the bits beside the bit-field `b`; if `b` fills the unit there are none, and
it is not read. -/
def unitOld (uk : IntKind) (b : BitF) (raw : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  if b.width = 8 * dm.sizeOf uk then fun m => pure (.int 0, m, {}) else raw

/-- One volatile store of the unit of the kind `uk` at the byte `o` of the bytes that `r` gives, with the
bits of the value in the object at `ps` in place of those of the bit-field `b`, which begin at its bit
`sh`; the others are those of the unit as `raw` gives it, unless `b` fills the unit. -/
def unitPut (uk : IntKind) (o sh : Nat) (b : BitF) (ps : Pointer)
    (r raw : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, f) ← r m
  let q ← lift (unitAddr dm σ uk o m1 p)
  if q.toPtr.prov = ps.prov then throw .clobbered
  let (old, m2, _) ← unitOld dm uk b raw m1
  let y ← lift (readInt dm m2 .ullong ps)
  let U := (bfBits b.width (dm.convert b.kind y) * 2 ^ sh).toNat
  let v : Int := unitNew (dm.width (uwork uk)) sh b.width old.toInt.toNat U
  let m3 ← lift (vput dm σ uk m2 q.toPtr (.int v))
  pure (.int v, m3, f)

/-- The value of the bit-field `b` that has the bits of the value kept in the object at `ps` (§6.5.16p3). -/
def unitVal (b : BitF) (ps : Pointer) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let y ← lift (readInt dm m .ullong ps)
  pure (.int (bfValue dm b.kind b.width (bfBits b.width (dm.convert b.kind y))), m, {})

/-- The store of the value of `R`, converted to the declared type, in the volatile bit-field `b`, by one store of
its unit (§6.5.16.1p2): the implementation keeps the value in its object at `ps`. -/
def unitStore (uk : IntKind) (o sh : Nat) (b : BitF) (ps : Pointer)
    (r raw R : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, _) ← R m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  let (_, m3, f) ← unitPut dm σ uk o sh b ps r raw m2
  let (w, m4, _) ← unitVal dm b ps m3
  pure (w, m4, f)

/-- The update of the volatile bit-field `b` by one load and one store of its unit (§6.5.16.2p3, §6.5.2.4p2): the
implementation keeps the unit in its object at `pu`, and `new` computes the value to store from that of the
bit-field in it. The value of the expression is the one stored, or with `post` the one before. -/
def unitUpd (uk : IntKind) (o sh : Nat) (b : BitF) (ps pu : Pointer) (post : Bool)
    (new : (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot))
    (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (u, m1, f) ← unitGet dm σ uk o r m
  let m2 ← lift (writeInt dm m1 .ullong pu (dm.convert .ullong u.toInt))
  let raw := qstashed dm pu (uwork uk) u {}
  let cur := qmap raw fun _ w => .ok (.int (bfValue dm b.kind b.width (w.toInt / 2 ^ sh % 2 ^ b.width)))
  let (v, m3, _) ← unitStore dm σ uk o sh b ps r raw (new cur) m2
  let (w, m4, _) ← if post then cur m3 else pure (v, m3, {})
  pure (w, m4, f)

/-- The implementation's object for the unit of a volatile bit-field that a compound assignment, `++` or `--` has
read and stores again (`Ast.valueDecls`), an `unsigned long long`, if it is in scope. No program can write its name
(§6.4.2.1), so none designates it. -/
def unitPtr : Option Pointer :=
  match σ.ids ".unit" with
  | some (.obj (.int .ullong) ⟨false, false⟩ p) => some p
  | _ => none

/-! ### The bit-field of a structure -/

/-- The bit-field `f` of the structure or union type `k tag`, as `bfOf` gives it, where it is accessed as a volatile
object (§6.7.3p7): through an lvalue of the structure with the qualifiers `q`, one of which is `volatile`, or
because it is declared so (§6.5.2.3p3). With it goes its unit, in the run of bit-fields that the core type has at
its offset. -/
def bfOfV (k : CompositeKind) (tag f : String) (q : Qual) : Option (BitF × BUnit) :=
  if (q.or (σ.cq k tag f)).volatile then
    match memberOffset? σ.tags k tag f with
    | some _ => none
    | none =>
      match ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) with
      | [b] =>
        match memberOffset? σ.tags k tag b.run with
        | some (o, .array _ len) =>
          let bf : BitF := ⟨o, b.bit, b.width, b.kind⟩
          if Elab.isRunMember b.run && decide (0 < b.width) && decide (b.width ≤ dm.width b.kind) &&
              decide (b.bit % 8 + b.width ≤ dm.width .ullong) && decide ((len : Int) ≤ dm.maxValue (pdKind dm)) then
            (bfUnit dm len bf).map fun u => (bf, u)
          else none
        | _ => none
      | _ => none
  else none

/-- The accesses `l`, the first of which, to a unit, is one to its `w` bits from the bit `sh` on. -/
def bitsOf (sh w : Nat) : List Span → List Span
  | s :: l => { s with bits := some (sh, w) } :: l
  | [] => []

/-- The value of the volatile bit-field `b` of the structure that `r1` gives (§6.3.2.1p2, §6.3.1.1p2): one load
of its unit. The access is a side effect (§5.1.2.3p2) on the bit-field, not on the others in its unit, which are
other objects (§6.5p2); it may not touch a modification that `r1` leaves pending. -/
def qvbGet (b : BitF) (u : BUnit) (r1 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
    let (x, m1, f) ← unitGet dm σ u.kind u.off (qoff dm b.off r1) m
    let f := { f with rd := bitsOf u.sh b.width f.rd, wr := bitsOf u.sh b.width f.wr }
    if meets (f.wr.take 1) f.pend then throw .unseq
    pure (.int (bfValue dm b.kind b.width (x.toInt / 2 ^ u.sh % 2 ^ b.width)), m1, f)

/-- An assignment to the volatile bit-field `b` of the structure that `r1` gives, by the way `w` (`bfWay`): its
right operand, by `R2`, is evaluated and kept by `keep` in the implementation's object; the structure is
determined once, and its address kept at `p` (`qbfPlaced`), unless it is an object that the program names;
and `K` accesses the unit, given the value and the accesses of the right operand. The operands are unsequenced (§6.5.16p3): their accesses must not clash (§6.5p2),
nor the store touch a modification that is pending, as for `qstore`. -/
def qvbBy (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (r1 R2 : Mem → Except Err (SV × Mem × BFoot))
    (keep : Mem → SV → Except UB Mem)
    (K : (Mem → Except Err (SV × Mem × BFoot)) → SV → BFoot → Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m =>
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

/-- `E`, an update of the bit-field `b` at `r`, which reads it: a value computation of the left operand
(§6.5.16.2p3), unsequenced with the right one, whose accesses `fr` may then not modify the bit-field, nor read it
if it is volatile, as in `s.v += s.v` (§6.5p2, §5.1.2.3p2; as `qstore` with `cmp`). -/
def updOf (b : BitF) (r : Mem → Except Err (SV × Mem × BFoot)) (fr : BFoot) (E : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (q, _, _) ← r m
  if meets [bfSpan dm { b with off := 0 } q.toPtr] fr.wr then throw .unseq
  E m

/-- The implementation's object at `ps` keeps the integer `y`. -/
def keepAt (ps : Pointer) (m : Mem) (y : SV) : Except UB Mem := writeInt dm m .ullong ps (dm.convert .ullong y.toInt)

/-- `E1 = E2` (§6.5.16.1p2): the value of `E2`, by `R`, converted to the declared type. -/
def qvbStore (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps : Pointer)
    (r1 R : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qvbBy dm w p b u r1 (qmap R fun _ v => .ok (.int (dm.convert b.kind v.toInt))) (keepAt dm ps) fun r y _ =>
    unitStore dm σ u.kind u.off u.sh b ps r (unitGet dm σ u.kind u.off r) (qstashed dm ps b.kind y {})

/-- `E1 op= E2` (§6.5.16.2p3), and `++E1` and `--E1` with `E2` 1 (§6.5.3.1p2); `E2` is of the kind `kr`, by `R2`.
The implementation keeps the unit in its object at `pu`. -/
def qvbUpd (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps pu : Pointer) (aop : DataModel.ArithOp)
    (kr : IntKind) (r1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qvbBy dm w p b u r1 R2 (keepAt dm ps) fun r y fr =>
    updOf dm b r fr (unitUpd dm σ u.kind u.off u.sh b ps pu false
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) kr cur (qstashed dm ps kr y {})) r)

/-- `E++` and `E--` (§6.5.2.4p2). -/
def qvbPost (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps pu : Pointer) (aop : DataModel.ArithOp)
    (r1 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qvbBy dm w p b u r1 (fun m => pure (.int 1, m, {})) (fun m _ => .ok m) fun r _ _ =>
    unitUpd dm σ u.kind u.off u.sh b ps pu true
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) .int cur fun m => pure (.int 1, m, {})) r

end safecc.Front.Sem
