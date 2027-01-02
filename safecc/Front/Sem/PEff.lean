-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.InitList
import safecc.Front.Sem.VolBit

/-!
# The surface semantics of pointers and arrays with side effects

The seventh fragment of the surface semantics, which contains the fifth
and the sixth (`safecc.Front.Sem.Ptr`, `safecc.Front.Sem.PAssign`): the
expressions of the fifth whose operands may be assignments, compound
assignments, increments and decrements of objects the lvalues of the
fragment designate, the operands of those themselves expressions of the
fragment.

The operands are evaluated from left to right, as in the fourth
fragment (`safecc.Front.Sem.Effect`), and the accesses that the standard
leaves unsequenced are undefined (§6.5p2). An object here is not named
by an identifier: it is the bytes an lvalue designates, and two lvalues
may designate overlapping bytes (a member of a union and another, an
element and the array). The evaluation records the bytes it reads and
modifies (`BFoot`), and two accesses conflict where their bytes overlap.
- The operands of the arithmetic operators, of the comparisons, of `[]`
  and of an assignment are unsequenced (§6.5p3, §6.5.2.1, §6.5.16p3):
  their evaluations must not clash (§6.5p2).
- The store of an assignment is sequenced after the value computations
  of its operands (§6.5.16p3), not after their side effects: it must not
  overlap a modification they leave pending. The value computation of
  the left operand of a compound assignment, which reads the object,
  must not overlap a modification of the right operand (§6.5.16.2p3).
- Unsequenced operands are evaluated one after the other, in an order
  the standard leaves unspecified (§6.5p3): from left to right, but for
  `n + p` and `n[p]`, with `p` the pointer, which start from the
  pointer, as the elaborator orders them.
- `&&`, `||`, `?:` and `,` have a sequence point after their first
  operand (§6.5.13p4, §6.5.14p4, §6.5.15p4, §6.5.17p2).
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : PEnv)

/-- Whether the value of the expression `e`, of a structure or union type,
is that of an object `e` designates or assigns to, or that one of its
operands does: not the value of a call. Where a member of the value of a call
is selected, `Ast.nameUnit` has the value assigned to an object that it
declares, `(x = f(args)).m` (§6.2.4p8, `Ast.keepCall`), whose member this
is. A call that is still here is one it leaves alone, whose value the
elaborator keeps in an object the fragment does not have. -/
def aggE : Ast.Expr → Bool
  | .call .. => false
  | .paren e => aggE e
  | .cond _ a b => aggE a && aggE b
  | .comma _ b => aggE b
  | .assign op l _ => op == "=" && bfBase l
  | _ => true

/-- Whether the value of `e`, of a structure or union type, is that of an
assignment to an object that the program names, or a member of one (`bfBase`),
whichever operand it is the value of (§6.5.1p5, §6.5.15p4, §6.5.17p2), or a
member of such a value. The
value of a call whose member is selected is of this form (`Ast.keepCall`). -/
def asgE : Ast.Expr → Bool
  | .paren e => asgE e
  | .cond _ a b => asgE a && asgE b
  | .comma _ b => asgE b
  | .assign op l _ => op == "=" && bfBase l
  | .member e false _ => asgE e
  | _ => false

/-- The bit-field `f` of the value of the expression `e` of the classification
`c`, a structure or union that is no lvalue (§6.5.2.3p3): the implementation
reads its bytes one by one, from the object of an assignment (`asgE`). -/
def rvBit (e : Ast.Expr) (c : Option Cl) (f : String) : Option BitF :=
  match c with
  | some (.rv (.composite k tag)) =>
    match bfOf dm σ k tag f, sizeAlign dm σ.tags (.composite k tag) with
    | some b, some (n, al) =>
      if asgE e && decide (b.off + (b.bit / 8 + bfCount b.bit b.width) ≤ n) && decide (al ≠ 0) then some b else none
    | _, _ => none
  | _ => none

/-- What `rvBit` requires. -/
theorem rvBit_some {e : Ast.Expr} {c : Option Cl} {f : String} {b : BitF}
    (h : rvBit dm σ e c f = some b) :
    ∃ k tag n al, c = some (.rv (.composite k tag)) ∧ bfOf dm σ k tag f = some b ∧
      sizeAlign dm σ.tags (.composite k tag) = some (n, al) ∧ asgE e = true ∧
      b.off + (b.bit / 8 + bfCount b.bit b.width) ≤ n ∧ al ≠ 0 := by
  unfold rvBit at h
  split at h
  · rename_i k tag
    split at h
    · rename_i b' n al h1 h2
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨k, tag, n, al, rfl, h1, h2, hc.1.1, hc.1.2, hc.2⟩
      · cases h
    · cases h
  · cases h

/-- An lvalue is not a value that is no lvalue. -/
@[simp] theorem rvBit_lv {e : Ast.Expr} {f : String} {t : CType} {q : Qual} :
    rvBit dm σ e (some (.lv t q)) f = none := rfl

@[simp] theorem rvBit_none {e : Ast.Expr} {f : String} : rvBit dm σ e none f = none := rfl

/-- The member `f` of the value of the expression `e` of the classification
`c`, a structure or union that is no lvalue (§6.5.2.3p3, `aggE`): its offset
and its type, which is a scalar, a structure or a union type of the
fragment, not an array type (§6.2.4p8), and not `volatile` (the implementation
reads such a member from an object of its own). The member lies in the structure, at
an offset aligned for its type, as the layout has it (§6.7.2.1p15). -/
def rvMem (e : Ast.Expr) (c : Option Cl) (f : String) : Option (Nat × CType) :=
  match c with
  | some (.rv (.composite k tag)) =>
    match σ.member? k tag f, sizeAlign dm σ.tags (.composite k tag) with
    | some (o, t, ⟨_, false⟩), some (n, al) =>
      match sizeAlign dm σ.tags t with
      | some (s, a) =>
        if (aggE e && (scalarTy t || compTy t) && objTy σ.tags t) = true ∧ o + s ≤ n ∧ a ≠ 0 ∧
            al ≠ 0 ∧ al % a = 0 ∧ o % a = 0 then some (o, t)
        else none
      | none => none
    | _, _ => none
  | _ => none

/-- Whether the implementation evaluates `E` once for each byte of a bit-field
`E.f` or `E->f` that it reads, `vl` being what `volIn` says of `E`; else it
evaluates it once and keeps the address (`qbfGetP`). -/
def bfDir (e : Ast.Expr) (vl : Option Bool) : Bool := pureE e && vl == some false

/-- The bit-field that `E.f` (`arrow` false) or `E->f` (`arrow` true)
designates as an operand that is assigned to (§6.5.2.3p3, p4, §6.5.16p2), `E`
of the classification `c`: `f` is one of a structure or union that is not
`const`, nor is the bit-field, and none is `volatile` (`bfLV`). For an `E` whose form shows no side effect (`pureE`), `vl` says whether
it may be evaluated once only (`volIn`). -/
def bfLhs (e : Ast.Expr) (arrow : Bool) (f : String) (c : Option Cl) (vl : Option Bool) : Option BitF :=
  if !pureE e || vl.isSome then
    match c.bind (Cl.base arrow) with
    | some (.composite k tag, q) =>
      if q.const || q.volatile || (σ.cq k tag f).const then none else bfOf dm σ k tag f
    | _ => none
  else none

/-- What `rvMem` requires. -/
theorem rvMem_some {e : Ast.Expr} {c : Option Cl} {f : String} {o : Nat} {t : CType}
    (h : rvMem dm σ e c f = some (o, t)) :
    ∃ k tag c0 n al s a, c = some (.rv (.composite k tag)) ∧ σ.member? k tag f = some (o, t, ⟨c0, false⟩) ∧
      sizeAlign dm σ.tags (.composite k tag) = some (n, al) ∧ sizeAlign dm σ.tags t = some (s, a) ∧
      aggE e = true ∧ (scalarTy t || compTy t) = true ∧ objTy σ.tags t = true ∧
      o + s ≤ n ∧ a ≠ 0 ∧ al ≠ 0 ∧ al % a = 0 ∧ o % a = 0 := by
  unfold rvMem at h
  split at h
  · rename_i k tag
    split at h
    · rename_i o' t' c0 n al hm hs
      split at h
      · rename_i s a hst
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true] at hc
          exact ⟨k, tag, c0, n, al, s, a, rfl, hm, hs, hst, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The member of a value is no lvalue (§6.5.2.3p3). -/
theorem rvMem_notlv {e : Ast.Expr} {c : Option Cl} {f : String} {t : CType} {q : Qual} :
    ((rvMem dm σ e c f).map (fun r => Cl.rv r.2) = some (.lv t q)) = False := by
  cases rvMem dm σ e c f <;> simp

/-- An lvalue is not a value that is no lvalue. -/
@[simp] theorem rvMem_lv {e : Ast.Expr} {f : String} {t : CType} {q : Qual} :
    rvMem dm σ e (some (.lv t q)) f = none := rfl

@[simp] theorem rvMem_none {e : Ast.Expr} {f : String} : rvMem dm σ e none f = none := rfl

/-- The classification of the member `f` of a value that is no lvalue
(`rvMem`), or of a bit-field of it (`rvBit`), promoted (§6.3.1.1p2). -/
def rvCl (e : Ast.Expr) (c : Option Cl) (f : String) : Option Cl :=
  match rvMem dm σ e c f with
  | some r => some (.rv r.2)
  | none => (rvBit dm σ e c f).map fun b => .rv (.int (bfKind dm b.kind b.width))

/-- The member of a value is a value (§6.5.2.3p3). -/
theorem rvCl_some {e : Ast.Expr} {c : Option Cl} {f : String} {r : Cl} (h : rvCl dm σ e c f = some r) :
    (∃ o t, rvMem dm σ e c f = some (o, t) ∧ r = .rv t) ∨
      rvMem dm σ e c f = none ∧ ∃ b, rvBit dm σ e c f = some b ∧ r = .rv (.int (bfKind dm b.kind b.width)) := by
  unfold rvCl at h
  split at h
  · rename_i x hx
    cases h; exact .inl ⟨x.1, x.2, hx, rfl⟩
  · rename_i hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨hx, b, hb, rfl⟩

/-- The value is one of a structure or union type. -/
theorem rvCl_agg {e : Ast.Expr} {c : Option Cl} {f : String} {r : Cl} (h : rvCl dm σ e c f = some r) :
    ∃ k tag, c = some (.rv (.composite k tag)) := by
  rcases rvCl_some dm σ h with ⟨_, _, h, -⟩ | ⟨-, _, h, -⟩
  · obtain ⟨k, tag, -, -, -, -, -, h, -⟩ := rvMem_some dm σ h
    exact ⟨k, tag, h⟩
  · obtain ⟨k, tag, -, -, h, -⟩ := rvBit_some dm σ h
    exact ⟨k, tag, h⟩

theorem rvCl_notlv {e : Ast.Expr} {c : Option Cl} {f : String} {t : CType} {q : Qual} :
    (rvCl dm σ e c f = some (.lv t q)) = False := by
  refine eq_false fun h => ?_
  rcases rvCl_some dm σ h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

@[simp] theorem rvCl_lv {e : Ast.Expr} {f : String} {t : CType} {q : Qual} :
    rvCl dm σ e (some (.lv t q)) f = none := rfl

@[simp] theorem rvCl_none {e : Ast.Expr} {f : String} : rvCl dm σ e none f = none := rfl

/-- The value of the bit-field `b` of the structure or union value `v`
(§6.5.2.3p3, §6.2.6.1p4). -/
def bitVal (b : BitF) : SV → Except UB SV
  | .agg bs => (bfVal dm bs b).map .int
  | _ => .ok (.int 0)

/-- The value of the member of type `t` at offset `o` of the structure or
union value `v` in the memory `m` (§6.5.2.3p3): what its bytes represent
(§6.2.6.1p4), as they would in an object (`readSV`, `readPtr`, `readFlt`). -/
def aggVal (m : Mem) (o : Nat) (t : CType) (v : SV) : Except UB SV :=
  match v, t with
  | .agg bs, .int k => decodeSV dm k ((bs.drop o).take (dm.sizeOf k))
  | .agg bs, .pointer .. => (m.decodePtr ((bs.drop o).take dm.sizeofPointer)).map .ptr
  | .agg bs, .float k =>
    (decodeFlt k ((bs.drop o).take (fltSize k))).map (.flt k)
  | .agg bs, t => .ok (.agg ((bs.drop o).take (szOf dm σ.tags t)))
  | _, _ => .ok (.int 0)

/-- `rvMem` depends on the members and the types in scope. -/
theorem rvMem_congr {σ σ' : PEnv} (hm : σ'.member? = σ.member?) (ht : σ'.tags = σ.tags) :
    rvMem dm σ' = rvMem dm σ := by
  funext e c f; simp only [rvMem, hm, ht]

/-- `rvCl` depends on the members, the types and the bit-fields in scope. -/
theorem rvCl_congr {σ σ' : PEnv} (hm : σ'.member? = σ.member?) (ht : σ'.tags = σ.tags)
    (hb : bfOf dm σ' = bfOf dm σ) : rvCl dm σ' = rvCl dm σ := by
  funext e c f; simp only [rvCl, rvBit, rvMem_congr dm hm ht, hb, ht]

theorem rvBit_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hb : bfOf dm σ' = bfOf dm σ) :
    rvBit dm σ' = rvBit dm σ := by
  funext e c f; simp only [rvBit, hb, ht]

theorem aggVal_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) : aggVal dm σ' = aggVal dm σ := by
  funext m o t v; simp only [aggVal, ht]

/-- The classification of a binary operator on operands whose common real
type is the floating type `k` (§6.3.1.8p1): `+`, `-`, `*` and `/` a value
of that type (§6.5.5, §6.5.6), a comparison an `int` (§6.5.8p6, §6.5.9p3);
no other operator takes them (§6.5.5p2, §6.5.7p2, §6.5.10p2). -/
def fbinCl (op : Ast.BinOp) (k : FloatKind) : Option Cl :=
  match arithOf op, cmpOf op with
  | some aop, _ => if (FArith.of aop).isSome then some (.rv (.float k)) else none
  | _, some _ => some (.rv (.int .int))
  | _, _ => none

/-- The operation of a binary operator (`fbinCl`) on encodings of the type
`k`. -/
def fbinOp (op : Ast.BinOp) (k : FloatKind) : Nat → Nat → FOp :=
  match cmpOf op with
  | some c => .cmp c k
  | none => .arith (((arithOf op).bind FArith.of).getD .add) k

/-- The binary operator of a compound assignment (§6.5.16.2p3). -/
def binOf : DataModel.ArithOp → Ast.BinOp
  | .mul => .mul | .div => .div | .rem => .rem | .add => .add | .sub => .sub
  | .shl => .shl | .shr => .shr | .band => .band | .bxor => .bxor | .bor => .bor

theorem arithOf_binOf (aop : DataModel.ArithOp) : arithOf (binOf aop) = some aop := by cases aop <;> rfl
theorem cmpOf_binOf (aop : DataModel.ArithOp) : cmpOf (binOf aop) = none := by cases aop <;> rfl

/-- Whether the identifier `x`, if it designates an object, does one of no
floating type. -/
def nfId (x : String) : Option Bool :=
  match σ.ids x with
  | some (.obj t _ _) => some (!fltTyp t)
  | _ => none

/-- The way for `E1`, `l`, and `E2`, `r` (`LvWay`), where `vl` says whether
`E1` has a volatile access (`volIn`, §5.1.2.3p2), and `pl` whether the
implementation's object for its address is in scope (`placePtr`). An `E1` with a
volatile access is not evaluated twice, whatever its form. -/
def lvWay (l r : Ast.Expr) (vl : Option Bool) (pl : Bool) : LvWay :=
  match formWay (nfId σ) l r, vl with
  | .twice, some false => .twice
  | .twice, some true => if pl then .after else .none
  | .twice, none => .none
  | w, _ => if pl then w else .none

/-- The implementation's object for the address of the object that `l` designates,
in an assignment with the right operand `r` (`Elab.placeNm`), if it is in scope. -/
def placeFor (l r : Ast.Expr) : Option Pointer := placeAt σ (Elab.placeNm (formWay (nfId σ) l r) r)

/-- The bit-field `b` that the operand `l` of an assignment with the right operand
`r` designates, where there is a way for it (`bfWay`), and the object for its
address, if it needs one, is in scope. -/
def bfTo (l r : Ast.Expr) (b : Option BitF) : Option BitF :=
  if bfWay (nfId σ) l r = .none || !bfBase l && (placeFor σ l r).isNone then none else b

/-- What `volIn` says, `vl`, of the lvalue `E1` of an assignment to an object of type `t`, volatile
if `vq`, for its way (`lvWay`): one that designates a volatile `long double` is not evaluated twice, as one with
a volatile access. The object is stored in two halves, and the first store may change what `E1` reads. -/
def ldIn (t : CType) (vq : Bool) (vl : Option Bool) : Option Bool := if ldVol t vq then vl.map fun _ => true else vl

@[simp] theorem ldIn_nv {t : CType} {vl : Option Bool} : ldIn t false vl = vl := by simp [ldIn]

/-- Whether `E1 op= E2`, of operands of the arithmetic types `t` and `tr`,
one of them a floating type, is of the fragment (§6.5.16.2p2): `op` is
one of `+ - * /` (§6.5.5p2, §6.5.6p2), the implementation's object for a value
of the common real type is in scope, as `sc` says (`stashPtr`), and there is a
way to find the object that `E1` designates (`lvWay`). -/
def fasgOk (l r : Ast.Expr) (vl : Option Bool) (pl sc : Bool) (aop : DataModel.ArithOp) (t tr : CType) : Bool :=
  fltConv t tr && (FArith.of aop).isSome && sc && decide (lvWay σ l r vl pl ≠ .none)

/-- The ways depend on the types of the identifiers only. -/
theorem lvWay_congr {σ σ' : PEnv} (h : nfId σ' = nfId σ) : lvWay σ' = lvWay σ := by
  funext l r vl pl; simp only [lvWay, h]

theorem fasgOk_congr {σ σ' : PEnv} (h : nfId σ' = nfId σ) : fasgOk σ' = fasgOk σ := by
  funext l r vl pl sc aop t tr; simp only [fasgOk, lvWay_congr h]

theorem placeFor_congr {σ σ' : PEnv} (h : nfId σ' = nfId σ) (hp : ∀ x, (placeAt σ' x).isSome = (placeAt σ x).isSome)
    (l r : Ast.Expr) : (placeFor σ' l r).isSome = (placeFor σ l r).isSome := by
  simp only [placeFor, h, hp]

theorem bfTo_congr {σ σ' : PEnv} (h : nfId σ' = nfId σ) (hp : ∀ x, (placeAt σ' x).isSome = (placeAt σ x).isSome) :
    bfTo σ' = bfTo σ := by
  funext l r b; simp only [bfTo, h, ← Option.not_isSome, placeFor_congr h hp]

/-- The constant 1 of `++` and `--` keeps nothing (`calmE`). -/
theorem placeFor_one (l : Ast.Expr) {z : Nat} {k : IntKind} : placeFor σ l (.const (.int z k)) = placePtr σ := by
  unfold placeFor Elab.placeNm placePtr
  split <;> rfl

/-- What `bfTo` gives. -/
theorem bfTo_some {σ : PEnv} {l r : Ast.Expr} {o : Option BitF} {b : BitF} (h : bfTo σ l r o = some b) :
    o = some b ∧ bfWay (nfId σ) l r ≠ .none ∧ (bfBase l = true ∨ (placeFor σ l r).isSome = true) := by
  unfold bfTo at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and,
      Option.isNone_iff_eq_none] at hc
    refine ⟨h, hc.1, ?_⟩
    cases hb : bfBase l with
    | true => exact .inl rfl
    | false => exact .inr (Option.isSome_iff_ne_none.2 (hc.2 hb))

/-- The first element, of type `t`, of the flexible array member at the offset `o` of
the structure that `r` points to (§6.7.2.1p18): the member behaves as an array of as
many elements as fit in the object that is accessed, so an element is found by the
bounds of that object, as one of an array of characters at its address (§6.3.2.3p7).
A pointer that is not aligned for the element is undefined (`pconv`). -/
def flexAddr (m : Mem) (o : Nat) (t : CType) (r : SV) : Except UB SV := do
  let p ← padd dm σ m (.int .uchar) r.toPtr o
  pconv dm σ.tags t m p

/-- Whether the implementation evaluates the lvalue `E1` of `E1 op= E2`, `++` or
`--` for a volatile object twice: its form shows no side effect but a volatile
access (`pureE`), and it has none of those: `vl` is `some false` (`volIn`,
§5.1.2.3p2). -/
def vtwice (l : Ast.Expr) (vl : Option Bool) : Bool := pureE l && vl == some false

/-- The implementation's object for the address of a volatile object, where it
evaluates `E1` once (`vtwice`), before `E2`, `r` (`Elab.volatilePlace`), if it is in
scope. -/
def volPlace (r : Ast.Expr) : Option Pointer := placeAt σ (Elab.placeNm .before r)

theorem volPlace_one : volPlace σ (.const (.int 1 .int)) = placePtr σ := rfl

/-- Whether the implementation has a way to find a volatile object for `E1 op= E2`,
`++` or `--`: it evaluates `E1` twice (`vtwice`) or keeps its address, `pl` saying
whether the object for it is in scope (`volPlace`). -/
def volOk (l : Ast.Expr) (vl : Option Bool) (pl : Bool) : Bool := vtwice l vl || pl && (!pureE l || vl == some true)

/-- Whether the compound assignment `E1 op= E2` to a volatile object of
integer type is of the fragment, `E2` of integer type (§6.5.16.2p2): there is a
way to find the object (`volOk`). The value of `E2` is kept in the
implementation's own object where `E2` is not of the form `quietE` or, as `vr`
says, has a volatile access; `sc` says whether that object is in scope. -/
def vasgOk (l r : Ast.Expr) (vl vr : Option Bool) (sc pl : Bool) : Bool :=
  volOk l vl pl && (if quietE r then vr == some false || vr == some true && sc else sc)

/-- Where the implementation keeps the value of `E2` of a compound
assignment `E1 op= E2` to a volatile object while it evaluates `E1`
(`qvupd`), `vr` as for `vasgOk`: in its own object, at `ps`, or nowhere. No
value and no access of the program depends on it. -/
def vstash (r : Ast.Expr) (vr : Option Bool) (ps : Option Pointer) : Option Pointer :=
  if quietE r && vr == some false then none else ps

/-- The store of `v` in the object of the arithmetic type `t` at `p`, and the value of the
assignment (§6.5.16p3): for a volatile object (`vq`) one access, and the value stored
(`vasgn`, `vasgnP`); otherwise the value of the object after it. -/
def fput (vq : Bool) (t : CType) (m : Mem) (p : Pointer) (v : SV) : Except UB (SV × Mem) :=
  if vq then (match t with
    | .int k => vasgn dm σ k m p v
    | _ => vasgnP dm σ t m p v)
  else do
    let m' ← pstore dm σ m t p (match t with
      | .int k => v.conv dm k
      | _ => v)
    let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
    pure (w, m')

/-- The last step of `E1 op= E2` of operands of the arithmetic types `t` and
`tr`, one of them a floating type (§6.5.16.2p3), on the object at `p`, a volatile one if
`vq`, which `E1` gave with the accesses `fl`, and the value `y` of `E2` in the common real
type (§6.3.1.8p1), which `E2` gave with the accesses `fr`: the old value is
read from the object, and the result, converted to the type of `E1`
(§6.5.16.1p2, §6.3.1.4p1, §6.3.1.5p1), stored in it.
- The read of the object must not clash with the accesses of `E2` (`fpBin`,
  §6.5p2), nor those of `E1` with either (`qstore`): `E1` is evaluated once, so
  its accesses, `fl`, count once, and the `p++` of `*p++ += e` is no second
  access to `p`. Nor may the store touch a modification that is pending
  (`qstore`, §6.5.16p3). -/
def fpStep (vq : Bool) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) (p : SV) (fl : BFoot) (y : SV) (fr : BFoot) :
    Mem → Except Err (SV × Mem × BFoot) :=
  let k := fcomTy t tr
  qstore dm σ t false (fun m => pure (p, m, fl))
    (ptrConvRun dm (σ.fpAt dm (.binary op l r)) t (some (.rv (.float k)))
      (fpBin dm (σ.fpAt dm (.binary op l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst k (fbinOp op k)
        t (.float k)
        (fun m => qconvN dm σ (some (.lv t ⟨false, vq⟩)) (p, m, {})) (fun m => pure (y, m, fr))))
    (fput dm σ vq t)

/-- The object of type `t` that `r1` gives, whose address the implementation
keeps in its own object at `pp` (`Ast.valueDecls`), and through which it reads
and stores the object. The check that the address is there never fails, as no
program designates that object. -/
def addrKept (pp : Pointer) (t : CType) (r1 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let m2 ← lift (pstore dm σ m1 (.pointer {} t) pp (.ptr p.toPtr))
  let q ← lift (readPtr dm m2 pp)
  if q ≠ p.toPtr then throw .clobbered
  pure (p, m2, fl)

/-- The implementation's objects for a `long double` value, at `ws` (`widePtr`), and for an address,
at `pp` (`placePtr`), hold the value `v` and the address `p`. The check never fails: no program designates
those objects. -/
def ldHeld (ws pp p : Pointer) (v : SV) (m : Mem) : Except Err Unit := do
  let q ← lift (readPtr dm m pp)
  let z ← lift (unstash dm .longDouble m ws)
  if q ≠ p ∨ z ≠ (v.toBits : Int) then throw .clobbered

/-- The store of `x`, one half of the value of the volatile `long double` at `p`, in the object of type
`unsigned long long` there that is `i` of them further (§6.3.2.3p7, §6.5.6p8): one access
(§6.7.3p7, implementation-defined). -/
def ldHalfPut (p : Pointer) (i x : Int) (m : Mem) : Except Err Mem := do
  let a ← lift (pconv dm σ.tags (.int .ullong) m (.ptr p))
  let a ← lift (padd dm σ m (.int .ullong) a.toPtr i)
  let m' ← lift (writeInt dm m .ullong a.toPtr x)
  pure (emitEv m' (Interp.accessEvents dm.sizeofPointer .vwrite a.toPtr.addr 8 x))

/-- The store of the value `v` in the volatile object of type `long double` at `p` (§6.5.16.1p2,
§6.7.3p7): the implementation keeps both in its own objects at `ws` and `pp` (`ldHeld`), and
stores the halves of the encoding of `v`, the low one first, by one access each. -/
def ldPut (ws pp p : Pointer) (v : SV) (m : Mem) : Except Err Mem := do
  let _ ← ldHeld dm ws pp p v m
  let m1 ← ldHalfPut dm σ p 0 ((v.toBits % 2 ^ 64 : Nat) : Int) m
  let _ ← ldHeld dm ws pp p v m1
  let m2 ← ldHalfPut dm σ p 1 ((v.toBits / 2 ^ 64 : Nat) : Int) m1
  let _ ← ldHeld dm ws pp p v m2
  pure m2

/-- `E1 = E2` for a volatile object of type `long double` that `r1` gives, `rr` giving the value of `E2`
converted to this type (§6.5.16.1p2): `E2` is evaluated first (the operands are unsequenced, §6.5.16p3) and its
value kept at `ws`, then `E1`, once, and the address kept at `pp` (`addrKept`); then the
value is stored (`ldPut`). The value of the expression is the value stored, which is not read back
(§6.5.16p3). The accesses are those of any assignment (`qstore`). -/
def ldAsg (ws pp : Pointer) (r1 rr : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
  let (y, m1, fr) ← rr m
  let m2 ← lift (stash dm .longDouble m1 ws y.toBits)
  let (p, m3, fl) ← addrKept dm σ pp (.float .longDouble) r1 m2
  let (_, _, f) ← qstore dm σ (.float .longDouble) false (fun m => pure (p, m, fl)) (fun m => pure (y, m, fr))
    (fun m _ v => pure (v, m)) m3
  let m4 ← ldPut dm σ ws pp p.toPtr y m3
  pure (y, m4, f)

/-- `E1 op= E2` of operands of the arithmetic types `t` and `tr`, one of
them a floating type (§6.5.16.2p3), by `r1`, which gives the object that
`E1` designates, and `rr`, which gives the value of `E2`: as
`E1 = E1 op E2`, but that `E1` is evaluated once.
- `E2` is evaluated first (the operands are unsequenced, §6.5.16p3), and
  converted to the common real type (§6.3.1.8p1). The implementation keeps
  the value in its own object at `ps` (`stashPtr`), as for a
  bit-field (`qbfUpdR`).
- Then `r1` gives the object, at `p`, once. Its old value is read there,
  and the result is stored there (`fpStep`). So the object that is read is
  the one that is stored, whatever `E2` changes, and a function that `E2`
  calls does not run between the read and the store (§6.5.16.2p3). -/
def fpAsg (vq : Bool) (ps : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let k := fcomTy t tr
  let (y, m1, fr) ← fpConv dm (σ.fpAt dm r).fst (.float k) tr rr m
  let m2 ← lift (stash dm k m1 ps y.toBits)
  let (p, m3, fl) ← r1 m2
  fpStep dm σ vq l r op t tr p fl y fr m3

/-- The object at `p`, which an lvalue gave with the accesses `fl` and whose address
the implementation keeps at `pp` (`addrKept`), found there again. -/
def heldAt (pp : Pointer) (p : SV) (fl : BFoot) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let q ← lift (readPtr dm m pp)
  if q ≠ p.toPtr then throw .clobbered
  pure (p, m, fl)

/-- Whether an lvalue of the type `t` with the qualifiers `q` designates a volatile object of
pointer type. -/
def vptr : CType → Qual → Bool
  | .pointer .., q => q.volatile
  | _, _ => false

@[simp] theorem vptr_nv {t : CType} {a : Bool} : vptr t ⟨a, false⟩ = false := by cases t <;> rfl
@[simp] theorem vptr_int {k : IntKind} {q : Qual} : vptr (.int k) q = false := rfl
@[simp] theorem vptr_flt {k : FloatKind} {q : Qual} : vptr (.float k) q = false := rfl
@[simp] theorem vptr_ptr {q' : Quals} {t : CType} {q : Qual} : vptr (.pointer q' t) q = q.volatile := rfl

theorem vptr_arith {t tr : CType} {q : Qual} (h : fltConv t tr = true) : vptr t q = false := by
  cases t <;> first | rfl | cases h

/-- As `qvupd`, where `E1` is evaluated once by the implementation too, before `E2`,
and its address kept at `pp`, while a function that `E2` calls may run
(§6.5.16p3: the operands are unsequenced). -/
def qvupdL (pp : Pointer) (stash : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← addrKept dm σ pp t r1 m
  qvupd dm σ stash t aop kr post (heldAt dm pp p fl) r2 m1

/-- `E1 op= E2`, `++` and `--` for a volatile object of the integer or pointer type `t`, by the
way in which the implementation finds the object: `twice` (`vtwice`), or through the
object at `pp` (`volPlace`). -/
def qvupdBy (twice : Bool) (pp stash : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  match twice, pp with
  | true, _ => qvupd dm σ stash t aop kr post r1 r2
  | false, some pp => qvupdL dm σ pp stash t aop kr post r1 r2
  | false, none => fun m => pure (.int 0, m, {})

/-- As `fpStep`, where the implementation keeps the address of the object, `p`, at `pp`: a volatile
`long double` is stored in two halves (`ldPut`), its new value being kept in the implementation's object
at `ws`, which held the value of `E2`. -/
def fpStepP (vq : Bool) (ws pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) (p : SV) (fl : BFoot) (y : SV)
    (fr : BFoot) (m : Mem) : Except Err (SV × Mem × BFoot) :=
  if ldVol t vq then do
    let k := fcomTy t tr
    let (v, m1, f) ← qstore dm σ t false (fun m => pure (p, m, fl))
      (ptrConvRun dm (σ.fpAt dm (.binary op l r)) t (some (.rv (.float k)))
        (fpBin dm (σ.fpAt dm (.binary op l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst k (fbinOp op k)
          t (.float k)
          (fun m => qconvN dm σ (some (.lv t ⟨false, vq⟩)) (p, m, {})) (fun m => pure (y, m, fr))))
      (fun m _ v => pure (v, m)) m
    let m2 ← lift (stash dm .longDouble m1 ws v.toBits)
    let m3 ← ldPut dm σ ws pp p.toPtr v m2
    pure (v, m3, f)
  else fpStep dm σ vq l r op t tr p fl y fr m

/-- As `fpAsg`, where `E1` is evaluated once by the implementation too, after
`E2` (`LvWay.after`), and its address kept (`addrKept`). An `E1` of that form
stores nothing but identifiers of the program, so it leaves the value of `E2` in
the object at `ps` as it is, and the check that it is there never fails. -/
def fpAsgP (vq : Bool) (ps pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let k := fcomTy t tr
  let (y, m1, fr) ← fpConv dm (σ.fpAt dm r).fst (.float k) tr rr m
  let m2 ← lift (stash dm k m1 ps y.toBits)
  let (p, m3, fl) ← addrKept dm σ pp t r1 m2
  let z ← lift (unstash dm k m3 ps)
  if z ≠ (y.toBits : Int) then throw .clobbered
  fpStepP dm σ vq ps pp l r op t tr p fl y fr m3

/-- As `fpAsgP`, where `E1` is evaluated before `E2` (`LvWay.before`): so what
`E1` calls runs before the value of `E2` is kept, and `E2` leaves the address in
the object at `pp` as it is (`Elab.placeNm`), and the check that it is there never
fails. -/
def fpAsgL (vq : Bool) (ps pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let k := fcomTy t tr
  let (p, m1, fl) ← addrKept dm σ pp t r1 m
  let (y, m2, fr) ← fpConv dm (σ.fpAt dm r).fst (.float k) tr rr m1
  let m3 ← lift (stash dm k m2 ps y.toBits)
  let q ← lift (readPtr dm m3 pp)
  if q ≠ p.toPtr then throw .clobbered
  fpStepP dm σ vq ps pp l r op t tr p fl y fr m3

/-- `E1 op= E2` with an operand of a floating type, by the way `w` in which the
implementation finds the object (`lvWay`), a volatile one if `vq`, which decides the order of the
evaluations of `E1` and `E2` where C leaves it open (§6.5.16p3). -/
def fpAsgBy (vq : Bool) (w : LvWay) (ps : Pointer) (pp : Option Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    (r1 rr : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  match w, pp with
  | .twice, _ => fpAsg dm σ vq ps l r op t tr r1 rr
  | .after, some pp => fpAsgP dm σ vq ps pp l r op t tr r1 rr
  | .before, some pp => fpAsgL dm σ vq ps pp l r op t tr r1 rr
  | _, _ => fun m => pure (.int 0, m, {})

/-- The constant 1 that `++E` adds to `E` (§6.5.3.1p2). -/
def oneE : Ast.Expr := .const (.int 1 .int)

/-- The value of `E1 op 1` for the object of the floating type `k` at `p`, which
`E1`, `l`, gave, as for `E1 op= 1` (§6.5.2.4p2, `fpStep`): the old value is read,
and the implementation keeps it in its own object at `ps` (`stashPtr`) before it
computes. -/
def fpPostNew (vq : Bool) (ps : Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) (p : SV) :
    Mem → Except Err (SV × Mem × BFoot) :=
  ptrConvRun dm (σ.fpAt dm (.binary op l oneE)) (.float k) (some (.rv (.float k)))
    (fpBin dm (σ.fpAt dm (.binary op l oneE)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst k (fbinOp op k) (.float k) (.float k)
      (fun m => do
        let (y, m1, f) ← qconvN dm σ (some (.lv (.float k) ⟨false, vq⟩)) (p, m, {})
        let m2 ← lift (stash dm k m1 ps y.toBits)
        pure (y, m2, f))
      (fpConv dm (σ.fpAt dm oneE).fst (.float k) (.int .int) fun m => pure (.int 1, m, {})))

/-- The value and the store of `E1++`, or of `E1--` with `op` `-`, on the object
of the floating type `k` at `p`, which `E1`, `l`, gave with the accesses `fl`
(§6.5.2.4p2): the value is the old one, and the object gets that of `fpPostNew`.
The implementation reads the old value, which it kept in its own object at `ps`,
after the store. The check that it is there never fails, as no program
designates that object. -/
def fpPostStep (vq : Bool) (ps : Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) (p : SV) (fl : BFoot) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (y, _, _) ← qconvN dm σ (some (.lv (.float k) ⟨false, vq⟩)) (p, m, {})
  let (_, m1, f) ← qstore dm σ (.float k) false (fun m => pure (p, m, fl)) (fpPostNew dm σ vq ps l op k p)
    (fput dm σ vq (.float k)) m
  let z ← lift (unstash dm k m1 ps)
  if z ≠ (y.toBits : Int) then throw .clobbered
  pure (.flt k y.toBits, m1, f)

/-- `E1++` or `E1--` on an object of the floating type `k` that `r1` gives
(§6.5.2.4p2, `fpPostStep`), a volatile one if `vq`, by the way `w` in which the implementation finds it
(`lvWay`). -/
def fpPostBy (vq : Bool) (w : LvWay) (ps : Pointer) (pp : Option Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind)
    (r1 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m =>
  match w, pp with
  | .twice, _ => do
    let (p, m1, fl) ← r1 m
    fpPostStep dm σ vq ps l op k p fl m1
  | .none, _ | _, none => pure (.int 0, m, {})
  | _, some pp => do
    let (p, m1, fl) ← addrKept dm σ pp (.float k) r1 m
    fpPostStep dm σ vq ps l op k p fl m1

/-- The type of an assignment `E1 = E2` or `E1 op= E2`, of the operator `aop`, to
the bit-field `b` (§6.5.16p3, §6.3.1.1p2), if there is one, whose right operand
is classified `c` and has a floating type (§6.5.16.1p1, §6.5.16.2p2): `op` is
one of `+ - * /`, and the implementation's objects are in scope (`scratchPtr`,
`stashPtr`). -/
def bfAsgF (b : Option BitF) (c : Option Cl) (aop : Option DataModel.ArithOp) : Option IntKind :=
  match b, fltOf c with
  | some b, some k =>
    if (scratchPtr σ).isSome && (match aop with
        | some aop => (FArith.of aop).isSome && (stashPtr σ k).isSome
        | none => true) then some (bfKind dm b.kind b.width) else none
  | _, _ => none

/-- The type of an assignment `E1 = E2`, or `E1 op= E2` of the operator `aop`, to
the bit-field `b` (§6.5.16p3), if there is one, whose right operand is classified
`c`: an integer (`bfAsg`) or a value of a floating type (`bfAsgF`). -/
def bfAsgA (b : Option BitF) (c : Option Cl) (aop : Option DataModel.ArithOp) : Option IntKind :=
  (bfAsg dm σ b c).or (bfAsgF dm σ b c aop)

/-- The value of the right operand `r`, of the classification `c`, of a simple
assignment to the bit-field `b`, which `R` gives: one of a floating type
converted to the declared type of the bit-field (§6.5.16.1p2, §6.3.1.4p1; for
`_Bool` §6.3.1.2). The bits of that number that the bit-field has room for are
stored, as for an integer (`bfBits`). This defines more than the standard may do:
by §6.7.2.1p10 the bit-field has a type of its width, and if that is the type to
which the value is converted, one whose integral part it cannot represent, as
2.75 for an `unsigned f : 1`, is undefined (§6.3.1.4p1). Here `f` is 0 then; gcc
gives 1 where it folds the constant. -/
def bfRhs (b : BitF) (r : Ast.Expr) (c : Option Cl) (R : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match fltOf c with
  | some _ => ptrConvRun dm (σ.fpAt dm r) (.int b.kind) c R
  | none => R

/-- The value `y` of the floating type `k` that the implementation keeps in its
object at `pf` (`stashPtr`), read there, with the accesses `fr` of its
evaluation. The check that the object holds it never fails, as no program
designates the object. -/
def keptF (k : FloatKind) (pf : Pointer) (y : SV) (fr : BFoot) (m : Mem) : Except Err (SV × Mem × BFoot) := do
  let z ← lift (unstash dm k m pf)
  if z = (y.toBits : Int) then pure (y, m, fr) else throw .clobbered

/-- The value that `E1 op= E2`, `l op= r`, stores in the bit-field `b`, where
`E2` has the floating type `k` and the value `y` (§6.5.16.2p3): that of the
bit-field, by `R1`, a value of its declared type, and `y`, converted to `k`,
their common real type (§6.3.1.8p1), and the operation, then converted to the
declared type (§6.3.1.4p1). -/
def qbfNewF (b : BitF) (pf : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (k : FloatKind)
    (R1 : Mem → Except Err (SV × Mem × BFoot)) (y : SV) (fr : BFoot) : Mem → Except Err (SV × Mem × BFoot) :=
  ptrConvRun dm (σ.fpAt dm (.binary op l r)) (.int b.kind) (some (.rv (.float k)))
    (fpBin dm (σ.fpAt dm (.binary op l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst k (fbinOp op k)
      (.int b.kind) (.float k) (qmap R1 fun _ w => .ok (.int (dm.convert b.kind w.toInt))) (keptF dm k pf y fr))

/-- `E1 op= E2`, `l op= r`, on the bit-field `b` of the structure that `r1`
gives, where `E2` has the floating type `k` (§6.5.16.2p3), by the way `w`
(`bfWay`), as `qbfUpdR`, `qbfUpdP` and `qbfUpdL` for an integer: the value of
`E2`, by `R2`, is kept in the implementation's object at `pf` (`stashPtr`), and
the new value, that of `qbfNewF` from the value of the bit-field, which `R1`
gives where the program names the structure, is stored as `qbfStoreR` stores
it. -/
def qbfUpdF (w : LvWay) (b : BitF) (ps pf : Pointer) (pp : Option Pointer) (l r : Ast.Expr) (op : Ast.BinOp)
    (k : FloatKind) (r1 R1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  match w, pp with
  | .after, some pp => fun m => do
    let (y, m1, fr) ← R2 m
    let m2 ← lift (stash dm k m1 pf y.toBits)
    qbfPlaced dm b pp r1 fr (fun q => qbfStoreR dm { b with off := 0 } ps q
      (qbfNewF dm σ b pf l r op k (qbfGet dm { b with off := 0 } q) y fr)) m2
  | .before, some pp => qbfPlacedL dm b pp (fun m y => stash dm k m pf y.toBits) r1 R2 fun y fr q =>
    qbfStoreR dm { b with off := 0 } ps q (qbfNewF dm σ b pf l r op k (qbfGet dm { b with off := 0 } q) y fr)
  | _, _ => fun m => do
    let (y, m1, fr) ← R2 m
    let m2 ← lift (stash dm k m1 pf y.toBits)
    qbfStoreR dm b ps r1 (qbfNewF dm σ b pf l r op k R1 y fr) m2

/-- The type names of the generic associations `as` (§6.5.1.1), those that have
one, are of the fragment, and name object types of it, which are complete
(§6.5.1.1p2, `objTy`). -/
def genNames (σ : PEnv) (as : List Ast.GenericAssoc) : Bool := as.all fun
  | .mk (some tn) _ =>
    match ltyNameQ σ.stags σ.tds tn with
    | some (t, _) => objTy σ.tags t
    | none => false
  | .mk none _ => true

/-- Whether no two of the types are compatible (§6.2.7p1, §6.7.3p10), and one at most is
missing. -/
def genApart : List (Option (CType × Qual)) → Bool
  | [] => true
  | t :: ts => ts.all (fun u => match t, u with
      | some (a, q), some (b, r) => !(q == r && compatible a b)
      | none, none => false
      | _, _ => true) && genApart ts

/-- The generic associations `as` (§6.5.1.1) are of the fragment (`genNames`), no two
of them specify compatible types, and one at most is the `default` one
(§6.5.1.1p2): types with other qualifiers are not compatible (§6.7.3p10). -/
def genOk (σ : PEnv) (as : List Ast.GenericAssoc) : Bool :=
  genNames σ as && genApart (as.map fun
    | .mk (some tn) _ => ltyNameQ σ.stags σ.tds tn
    | .mk none _ => none)

/-- Which of the generic associations `as` a generic selection takes (§6.5.1.1p3),
`ct` being the type of the controlling expression, converted as a value is
(§6.5.1.1p2, §6.3.2.1p2–p4): the one whose type name names a type compatible with
that type (§6.2.7p1), so without qualifiers (§6.7.3p10), or else the one with
`default`. -/
def genIx (σ : PEnv) (ct : CType) (as : List Ast.GenericAssoc) : Option Nat :=
  (as.findIdx? fun
    | .mk (some tn) _ => (ltyNameQ σ.stags σ.tds tn).any fun t => t.2 == {} && compatible t.1 ct
    | .mk none _ => false).or
  (as.findIdx? fun
    | .mk (some _) _ => false
    | .mk none _ => true)

/-- Whether `e`, of the classification `c`, is a bit-field with an integer value
(§6.7.2.1p9): the type of one as the operand of `_Generic` is not settled. -/
def genBit (e : Ast.Expr) (c : Cl) : Bool := bfExpr e && match c with
  | .rv (.int _) => true
  | _ => false

/-- Whether the fragment takes the value of the expression `e` of a generic
association, of the classification `c`, for that of the selection
(§6.5.1.1p4): not a bit-field (`genBit`), a structure or union that is no lvalue,
nor a null pointer constant `(void *)0`, or another cast to `void *`
(§6.3.2.3p3 does not say whether the selection is one). -/
def genVal (e : Ast.Expr) (c : Cl) : Bool := !genBit e c && match c with
  | .rv (.composite ..) => false
  | .rv t => !(castE e && t == .pointer {} .void)
  | .lv .. => true

mutual
/-- The classification of an expression of the fragment, or `none` for
an expression outside it: as `pty`, with operands of the fragment, and
an assignment, compound assignment, increment or decrement a value of
the type of its left operand, under the constraints of `asgTy`
(§6.5.16p2, p3, §6.5.16.1p1, §6.5.16.2p1, §6.5.2.4p1, §6.5.3.1p1); a
call of a function an identifier denotes, or an expression of a
pointer-to-function type points to, which has a prototype and returns a
scalar, with arguments that may be passed to its parameters
(`qtyArgs`, `callCl`), a value of its return type (§6.5.2.2p1, p2, p5); a cast
to a type name of the fragment (`ltyName`) of an integer or a pointer to
an object type to an integer type, or of a pointer to an object type or
an integer to a pointer to an object type, a value of that type
(§6.5.4p2, p3, p5, §6.3.1.3, §6.3.2.3p3, p5–p7, `castCl`). A null
pointer constant (`nullConst`, §6.3.2.3p3) may be assigned to a pointer
object (§6.5.16.1p1, `ptrAsg`), passed to a pointer parameter
(§6.5.2.2p7, `argOk`) and compared with a pointer by `==` and `!=`
(§6.5.9p2). The left operand of a comma operator, a void expression
(§6.5.17p2), may be a cast to `void` (`voidArg`), and, cast or not, a
call of a function that returns `void` with arguments that may be passed
to its parameters (`vcallB`, §6.5.2.2p5, §6.3.2.2p1). A pointer to `void` is a value of the
fragment, but it is not dereferenced (§6.5.3.2p4) nor moved, by `+`,
`-`, `+=`, `-=`, `++` or `--`, nor subtracted (§6.5.6p2, p3,
§6.5.16.2p1, §6.5.2.4p1, §6.5.3.1p1): those take a pointer to a complete
object type. A pointer to `void` and a pointer to an object type are
converted to each other by assignment and by passing an argument
(§6.5.16.1p1, `ptrAsg`), and compared by `==` and `!=` (§6.5.9p2). Two
pointers to compatible types (`compatible`, §6.2.7) are compared by `==` and `!=`, to
functions too (§6.5.9p2; §6.5.8p2: the relational operators take
pointers to object types, here of the same type), and a pointer to a function with a null pointer
constant, 0 or `(void *)0` (`voidNull`, §6.3.2.3p3), which is no other
pointer to `void`. The second and third operands of a conditional operator with a first
operand of scalar type (§6.5.15p2, `condTy`) are two integers, a value
of their common type (§6.5.15p5), two pointers, a value of the pointer
type `condPtr` gives (§6.5.15p3, p6; two pointers to functions point to
the same type, or one operand is a null pointer constant), a pointer and a null pointer
constant, a value of the type of the pointer (§6.5.15p3, p6), or two
structures or two unions of the same type, a value of that type (§6.5.15p3,
p5). The
operand of `!` and the operands of `&&` and `||` are of scalar types,
integer or pointer (`testTy`), and the result an `int` (§6.5.3.3p1, p5,
§6.5.13p2, p3, §6.5.14p2, p3). `sizeof` of an expression of the
fragment that is not a bit-field, of the type of the expression, and
`sizeof` and `_Alignof` of a type name of the fragment, of a complete
type, are values of type `size_t` (§6.5.3.4p1, p2, p5, `szCl`). A
character string literal designates the array of its characters
(§6.4.5p6) that the translation unit declares for it (`Ast.strDecls`,
named `Elab.strName`), an lvalue of the type `char [N]`, not
`const`-qualified (§6.4.5p6), though the array is: modifying it is
undefined (§6.4.5p7), and the store fails. An identifier that denotes a
function, a function designator, is converted to a value, the pointer
to the function (§6.3.2.1p4), of a pointer type of the fragment
(`objTy`); `&` of a function designator is that pointer (§6.5.3.2p3);
`sizeof` does not take a function designator (§6.5.3.4p1). A member of a
structure or union that is no lvalue, as the result of an assignment, `?:` or
a comma, is a value (§6.5.2.3p3, `rvMem`), and so is a bit-field of one that
is assigned (`rvBit`). `*` of a
pointer to a function is a function designator too (§6.5.3.2p4),
converted to the pointer to the function (§6.3.2.1p4, `derefE`): `(*f)(x)`
and `(**f)(x)` are the call `f(x)`. The fragment does not have `&*E` of
such a designator. A compound literal is an lvalue of the type of its
object, which is in scope under the name `Ast.nameUnit` gives it
(§6.5.2.5p4, p5), if its initializer list may initialize an object of that
type (`linitIOkQ`, §6.5.2.5p2, §6.7.9), with the classifications `qtyTab`
of the expressions of the list. The arguments of a call after those for the
parameters of the function (`Ast.Expr.trailing`, §6.5.2.2p7) are one
argument, for the parameter that the implementation gives a function that
takes them (`argsTy`): there are none, or each may be passed so
(`qtyTrail`) and the object that keeps them, which `Ast.nameUnit` declares,
has room for all (`Elab.slotsFit`), and they take no more elements than `ptrdiff_t` counts. A generic
selection (§6.5.1.1) has the type of the expression of the association that it
takes, `qtyGen` being the classifications of all of them, each of which is of the
fragment (`genOk`, `genIx`, `genVal`); it is an lvalue if that expression is
(§6.5.1.1p4), and its controlling expression is no bit-field. The name that
`va_start` of `<stdarg.h>` gives its first operand the value of
(§7.16.1.4p3) is a value of the type `va_list`, in a function that has such a
parameter (`Elab.argsName`). -/
def qty : Ast.Expr → Option Cl
  | .const (.int v k) => if dm.inRange k v then some (.rv (.int k)) else none
  | .const (.char v k) => if dm.inRange k v then some (.rv (.int k)) else none
  -- a floating constant (§6.4.4.2)
  | .const (.float sp) =>
    match fltConst sp with
    | some (k, _) => some (.rv (.float k))
    | none => none
  | .ident x =>
    if reserved x then
      -- `va_start` (§7.16.1.4): where the arguments are that are for no
      -- parameter of the function
      match σ.ids Elab.argsName with
      | some (.obj t _ _) => if t = argsTy then some (.rv (.pointer {} (.int .ullong))) else none
      | _ => none
    else match σ.ids x with
      | some (.obj t c _) => if objTy σ.tags t && volTy t c then some (.lv t c) else none
      | some (.enumC v) => if dm.inRange .int v then some (.rv (.int .int)) else none
      -- a function designator, converted to a pointer to the function
      -- (§6.3.2.1p4)
      | some (.fn _ r ps v) =>
        if objTy σ.tags (.pointer {} (.function r ps v)) then
          some (.rv (.pointer {} (.function r ps v)))
        else none
      | _ => none
  | .string (.str .char vs) =>
    match σ.ids (Elab.strName vs) with
    | some (.obj t _ _) => if objTy σ.tags t then some (.lv t {}) else none
    | _ => none
  | .paren e => qty e
  | .unary op e =>
    match qty e with
    | some c =>
      if op = "&" then
        match c with
        -- (the address of an array of unknown size is not of the fragment)
        | .lv t q => if flexTy σ.tags t then none else some (.rv (.pointer q.quals t))
        -- `&` of a function designator: a pointer to the function
        -- (§6.5.3.2p1, p3)
        | .rv t => if (fnDes σ e).isSome then some (.rv t) else none
      else if op = "*" then
        match c.vt with
        | .pointer q t =>
          if opTy σ.tags t && volTy t (.of q) && ldFree t (Qual.of q).volatile (bfDir e (volConv (volIn e) (qty e))) then
            some (.lv t (.of q))
          -- a function designator (§6.5.3.2p4), converted to a pointer to
          -- the function (§6.3.2.1p4)
          else if fnTy σ.tags t then some (.rv (.pointer {} t))
          else none
        | _ => none
      else match c.vt with
        | .int k =>
          if op = "+" ∨ op = "-" ∨ op = "~" then some (.rv (.int (dm.promote k)))
          else if op = "!" then some (.rv (.int .int))
          else none
        | .float k =>
          if op = "+" ∨ op = "-" then some (.rv (.float k))
          else if op = "!" then some (.rv (.int .int))
          else none
        | .pointer .. => if op = "!" then some (.rv (.int .int)) else none
        | _ => none
    | none => none
  | .cast tn e => castCl σ tn (qty e)
  | .index a i =>
    match qty a, qty i with
    | some ca, some ci =>
      match ca.vt, ci.vt with
      | .pointer q t, .int _ | .int _, .pointer q t =>
        if objTy σ.tags t && volTy t (.of q) && ldFree t (Qual.of q).volatile (pureE a && bfDir i (volOr (volConv (volIn a) (qty a)) (volConv (volIn i) (qty i)))) then
          some (.lv t (.of q))
        else none
      | _, _ => none
    | _, _ => none
  | .binary op a b =>
    match qty a, qty b with
    | some ca, some cb =>
      if (op = .land ∨ op = .lor) ∧ testTy ca.vt ∧ testTy cb.vt then some (.rv (.int .int)) else
      match ca.vt, cb.vt with
      | .int ka, .int kb =>
        match op with
        | .shl | .shr => some (.rv (.int (dm.promote ka)))
        | .mul | .div | .rem | .add | .sub | .band | .bxor | .bor =>
          some (.rv (.int (dm.commonKind ka kb)))
        | .lt | .gt | .le | .ge | .eq | .ne | .land | .lor => some (.rv (.int .int))
      -- a floating type: the usual arithmetic conversions (§6.3.1.8p1), and
      -- `+ - * /` and the comparisons only (§6.5.5p2, §6.5.6p2, §6.5.8p2)
      | .float ka, .float kb => fbinCl op (fcommon ka kb)
      | .float ka, .int _ => fbinCl op ka
      | .int _, .float kb => fbinCl op kb
      | .pointer q t, .int _ =>
        if op = .add ∨ op = .sub then
          if objTy σ.tags t then some (.rv (.pointer q t)) else none
        else if (op = .eq ∨ op = .ne) ∧ nullConst dm σ b then some (.rv (.int .int))
        else none
      | .int _, .pointer q t =>
        if op = .add then
          if objTy σ.tags t then some (.rv (.pointer q t)) else none
        else if (op = .eq ∨ op = .ne) ∧ nullConst dm σ a then some (.rv (.int .int))
        else none
      | .pointer _ ta, .pointer _ tb =>
        if ta ≠ tb then
          if (op = .eq ∨ op = .ne) ∧ ((ta = .void ∨ tb = .void) ∧ funTy ta = false ∧
              funTy tb = false ∨ voidNull dm σ a = some true ∨ voidNull dm σ b = some true ∨
              compatible ta tb = true) then
            some (.rv (.int .int))
          else none
        else if op = .sub then
          if objTy σ.tags ta then some (.rv (.int (pdKind dm))) else none
        else if (cmpOf op).isSome && (!funTy ta || op == .eq || op == .ne) then some (.rv (.int .int))
        else none
      | _, _ => none
    | _, _ => none
  | .cond c a b =>
    match qty c, qty a, qty b with
    | some cc, some ca, some cb =>
      match condTy cc.vt, ca.vt, cb.vt with
      | .int _, .int ka, .int kb => some (.rv (.int (dm.commonKind ka kb)))
      | .int _, .pointer qa ta, .pointer qb tb =>
        if !funTy ta && !funTy tb || ta == tb then
          (condPtr qa ta qb tb (voidNull dm σ a) (voidNull dm σ b)).map Cl.rv
        -- a pointer to a function and a null pointer constant `(void *)0`,
        -- of an unqualified type: the type of the pointer (§6.5.15p6)
        else if voidNull dm σ a = some true then some (.rv (.pointer qb tb))
        else if voidNull dm σ b = some true then some (.rv (.pointer qa ta))
        else none
      | .int _, .pointer qa ta, .int _ =>
        if nullConst dm σ b then some (.rv (.pointer qa ta)) else none
      | .int _, .int _, .pointer qb tb =>
        if nullConst dm σ a then some (.rv (.pointer qb tb)) else none
      -- two structures or two unions of the same type (§6.5.15p3, p5)
      | .int _, .composite ka ta, .composite kb tb =>
        if ka = kb ∧ ta = tb then
          some (.rv (.composite ka ta))
        else none
      -- a floating type: the usual arithmetic conversions (§6.5.15p3, p5)
      | .int _, .float ka, .float kb => some (.rv (.float (fcommon ka kb)))
      | .int _, .float ka, .int _ => some (.rv (.float ka))
      | .int _, .int _, .float kb => some (.rv (.float kb))
      | _, _, _ => none
    | _, _, _ => none
  | .comma (.cast tn (.call f args)) b =>
    -- the left operand is `voidArg a`, a void expression (`qty_comma`)
    match (if voidName tn then
        (callCl σ f (callTy (qty f) fun _ => qtyProm args) fun ps => qtyArgs (Ast.oldFn f).1 args ps).isSome ||
          vcallB σ f (callTy (qty f) fun _ => qtyProm args) fun ps => qtyArgs (Ast.oldFn f).1 args ps
      else (castCl σ tn (callCl σ f (callTy (qty f) fun _ => qtyProm args) fun ps => qtyArgs (Ast.oldFn f).1 args ps)).isSome), qty b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none
  | .comma (.cast tn e) b =>
    match (if voidName tn then (qty e).isSome
      else (castCl σ tn (qty e)).isSome), qty b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none
  | .comma (.call f args) b =>
    match (callCl σ f (callTy (qty f) fun _ => qtyProm args) fun ps => qtyArgs (Ast.oldFn f).1 args ps).isSome ||
        (vcallB σ f (callTy (qty f) fun _ => qtyProm args) fun ps => qtyArgs (Ast.oldFn f).1 args ps), qty b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none
  | .comma a b =>
    match (qty a).isSome, qty b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none
  | .member e arrow f =>
    match qty e with
    | some c =>
      match c.base arrow with
      | some (.composite k tag, q) =>
        match σ.member? k tag f with
        | some (_, t, c) =>
          if objTy σ.tags t && volTy t (q.or c) && ldFree t (q.or c).volatile (bfDir e (volBase arrow (volIn e) (qty e))) then
            some (.lv t (q.or c))
          else none
        | none =>
          -- a volatile bit-field, read by one access to its unit (`qvbGet`)
          match bfOfV dm σ k tag f q with
          | some (b, _) => some (.rv (.int (bfKind dm b.kind b.width)))
          | none =>
          -- a bit-field, read (§6.3.2.1p2) and promoted (§6.3.1.1p2)
          match bfOf dm σ k tag f with
          | some b =>
            -- the implementation evaluates `E` once for each byte it reads, or
            -- keeps the address (`qbfGetP`)
            if (bfDir e (volBase arrow (volIn e) (qty e)) || (!pureE e || (volBase arrow (volIn e) (qty e)).isSome) && (placePtr σ).isSome) && !q.volatile then some (.rv (.int (bfKind dm b.kind b.width))) else none
          | none =>
            -- a flexible array member: an array of unknown size (§6.7.2.1p18)
            match σ.flexOf? k tag f with
            | some (o, t, c) =>
              if objTy σ.tags t && volTy (.array t 0) (q.or c) && dm.inRange (pdKind dm) (o : Int) then
                some (.lv (.array t 0) (q.or c))
              else none
            | none => none
      -- a member of a structure or union that is no lvalue: a value
      -- (§6.5.2.3p3)
      | _ => if arrow then none else rvCl dm σ e (some c) f
    | none => none
  | .assign op l r =>
    if op = "=" then
      -- a bit-field that is not `const` (§6.5.16p2), assigned an arithmetic
      -- value (§6.5.16.1p1), where the implementation's object is in scope
      match (bfAsgA dm σ (bfTo σ l r (bfL l)) (qty r) none).or
          (bfAsgA dm σ (bfTo σ l r ((bfLV l).map (·.1))) (qty r) none) with
      | some k => some (.rv (.int k))
      | none =>
      match qty l, qty r with
      | some (.lv (.int k) ⟨false, _⟩), some cr =>
        match cr.vt with
        | .int _ | .float _ => some (.rv (.int k))
        | .pointer .. => if k = .bool then some (.rv (.int k)) else none
        | _ => none
      | some (.lv (.pointer q t) ⟨false, _⟩), some cr =>
        if ptrAsg (.pointer q t) cr.vt (nullConst dm σ r) (voidNull dm σ r == some true) then some (.rv (.pointer q t)) else none
      -- the bytes of the object, which is no access to it or to its members if
      -- they are volatile (§6.7.3p7, implementation-defined)
      | some (.lv (.composite k tag) ⟨false, _⟩), some cr =>
        if cr.vt = .composite k tag ∧ constFree σ (σ.tags.length + 1) (.composite k tag) = true
        then some (.rv (.composite k tag)) else none
      | some (.lv (.float k) ⟨false, vq⟩), some cr =>
        match cr.vt with
        -- (a volatile `long double` where the implementation's objects are in scope, `ldAsg`)
        | .int _ | .float _ =>
          if ldVol (.float k) vq && !((widePtr σ).isSome && (placePtr σ).isSome) then none else some (.rv (.float k))
        | _ => none
      | _, _ => none
    else
      -- a compound assignment to a bit-field that is not `const`, of an
      -- arithmetic value (§6.5.16.2p1, p2, p3)
      -- (to a volatile one, of an integer)
      match compoundOf op, (bfAsgA dm σ (bfTo σ l r (bfL l)) (qty r) (compoundOf op)).or
          (if (unitPtr σ).isSome then bfAsg dm σ (bfTo σ l r ((bfLV l).map (·.1))) (qty r) else none) with
      | some _, some k => some (.rv (.int k))
      | _, _ =>
      match compoundOf op, qty l, qty r with
      | some aop, some (.lv (.int k) ⟨false, vq⟩), some cr =>
        match cr.vt with
        | .int _ =>
          if !vq || vasgOk l r (volIn l) (volConv (volIn r) (some cr)) (scratchPtr σ).isSome (volPlace σ r).isSome then
            some (.rv (.int k))
          else none
        | .float k' =>
          if fasgOk σ l r (volIn l) (placeFor σ l r).isSome (stashPtr σ (fcomTy (.int k) (.float k'))).isSome aop
              (.int k) (.float k') then
            some (.rv (.int k))
          else none
        | _ => none
      | some aop, some (.lv (.float k) ⟨false, vq⟩), some cr =>
        if fasgOk σ l r (ldIn (.float k) vq (volIn l)) (placeFor σ l r).isSome (stashPtr σ (fcomTy (.float k) cr.vt)).isSome aop
            (.float k) cr.vt then
          some (.rv (.float k))
        else none
      | some aop, some (.lv (.pointer q t) ⟨false, vq⟩), some cr =>
        if aop = .add ∨ aop = .sub then
          if objTy σ.tags t then
            match cr.vt with
            | .int _ =>
              if !vq || vasgOk l r (volIn l) (volConv (volIn r) (some cr)) (scratchPtr σ).isSome (volPlace σ r).isSome then
                some (.rv (.pointer q t)) else none
            | _ => none
          else none
        else none
      | _, _, _ => none
  | .prefix _ l =>
    match qty l with
    | some (.lv (.int k) ⟨false, vq⟩) =>
      if !vq || volOk l (volIn l) (placePtr σ).isSome then some (.rv (.int k)) else none
    -- `E += 1` and `E -= 1` (§6.5.3.1p2)
    | some (.lv (.float k) ⟨false, vq⟩) =>
      if (stashPtr σ k).isSome && decide (lvWay σ l oneE (ldIn (.float k) vq (volIn l)) (placePtr σ).isSome ≠ .none) then
        some (.rv (.float k)) else none
    | some (.lv (.pointer q t) ⟨false, vq⟩) =>
      if objTy σ.tags t && (!vq || volOk l (volIn l) (placePtr σ).isSome) then some (.rv (.pointer q t)) else none
    | _ =>
      -- `++E` and `--E` on a bit-field that is not `const`: `E += 1` and
      -- `E -= 1` (§6.5.3.1p2)
      match (bfAsg dm σ (bfTo σ l oneE (bfL l)) (some (.rv (.int .int)))).or
          (if (unitPtr σ).isSome then bfAsg dm σ (bfTo σ l oneE ((bfLV l).map (·.1))) (some (.rv (.int .int))) else none) with
      | some k => some (.rv (.int k))
      | none => none
  | .postfix _ l =>
    match qty l with
    | some (.lv (.int k) ⟨false, vq⟩) =>
      -- on a volatile object, not of type `_Bool`: the implementation
      -- computes the old value from the new one
      if !vq || volOk l (volIn l) (placePtr σ).isSome && k != .bool then some (.rv (.int k)) else none
    -- (not on a volatile `long double`: the implementation has one object only for such values)
    | some (.lv (.float k) ⟨false, vq⟩) =>
      if !ldVol (.float k) vq && (stashPtr σ k).isSome && decide (lvWay σ l oneE (volIn l) (placePtr σ).isSome ≠ .none) then
        some (.rv (.float k)) else none
    | some (.lv (.pointer q t) ⟨false, vq⟩) =>
      if objTy σ.tags t && (!vq || volOk l (volIn l) (placePtr σ).isSome) then some (.rv (.pointer q t)) else none
    | _ =>
      -- `E++` and `E--` on a bit-field that is not `const` (§6.5.2.4p1)
      match (bfAsg dm σ (bfTo σ l oneE (bfL l)) (some (.rv (.int .int)))).or
          (if (unitPtr σ).isSome then bfAsg dm σ (bfTo σ l oneE ((bfLV l).map (·.1))) (some (.rv (.int .int))) else none) with
      | some k => some (.rv (.int k))
      | none => none
  | .call f args => callCl σ f (callTy (qty f) fun _ => qtyProm args) fun ps => qtyArgs (Ast.oldFn f).1 args ps
  | .sizeofE e =>
    -- the type of the operand, not converted (§6.5.3.4p2), which is not
    -- a bit-field (§6.5.3.4p1)
    match qty e with
    -- (nor an array of unknown size, §6.5.3.4p1)
    | some (.lv t _) => if flexTy σ.tags t then none else szCl dm σ.tags false t
    -- (the value of a bit-field has an integer type, §6.3.1.1p2)
    | some (.rv t) => if bfExpr e && intCl (some (.rv t)) || (fnDes σ e).isSome || derefE e then none else szCl dm σ.tags false t
    | none => none
  | .sizeofT tn =>
    match ltyName σ.stags σ.tds tn with
    | some t => szCl dm σ.tags false t
    | none => none
  -- a compound literal (§6.5.2.5p1, p3, p4): an lvalue that designates its
  -- object, which `Ast.nameUnit` declares under the name it gives the type
  -- name's declarator; the list may initialize an object of that type
  -- (`linitIOkQ`, §6.7.9)
  | .compound (.mk _ d) items b =>
    match d.name?.bind σ.ids with
    | some (.obj t c _) =>
      if objTy σ.tags t &&
          !c.volatile && linitIOkQ dm σ (tabE none (qtyTab items)) t (unbraceAt t (.list items b)) then
        some (.lv t c)
      else none
    | _ => none
  | .alignofT tn =>
    match ltyName σ.stags σ.tds tn with
    | some t => szCl dm σ.tags true t
    | none => none
  -- the arguments of a call after the named ones (§6.5.2.2p7): the pointer
  -- to the object that keeps them
  | .trailing x as =>
    if as.isEmpty then some (.rv argsTy)
    else match σ.ids x with
      | some (.obj T _ _) =>
        if Elab.slotsFit dm σ.tags (qtyProm as) T &&
            decide ((Elab.slotsEnd dm σ.tags (qtyProm as) 0 : Int) ≤ dm.maxValue (pdKind dm)) && qtyTrail as then
          some (.rv argsTy)
        else none
      | _ => none
  -- a generic selection (§6.5.1.1p2–p4)
  | .generic c as =>
    match qty c with
    | some cc =>
      if !genBit c cc && genOk σ as && (qtyGen as).all (·.2.isSome) then
        match (genIx σ cc.vt as).bind fun i => (qtyGen as)[i]? with
        | some (e, some ce) => if genVal e ce then some ce else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- The bit-field that the left operand of an assignment, or the operand of
`++` or `--`, designates (`bfLhs`), if it is one: of an object that the
program names or a member of one (`bfBase`), or, where the implementation's
object for its address is in scope (`placePtr`), of any. -/
def bfL : Ast.Expr → Option BitF
  | .member e arrow f =>
    if bfBase (.member e arrow f) || (placePtr σ).isSome then bfLhs dm σ e arrow f (qty e) (volBase arrow (volIn e) (qty e)) else none
  | _ => none

/-- `bfL` for a volatile bit-field, with its unit (`bfOfV`): one that is not `const` (§6.5.16p2). -/
def bfLV : Ast.Expr → Option (BitF × BUnit)
  | .member e arrow f =>
    if (bfBase (.member e arrow f) || (placePtr σ).isSome) && (!pureE e || (volBase arrow (volIn e) (qty e)).isSome) then
      match (qty e).bind (Cl.base arrow) with
      | some (.composite k tag, q) => if q.const || (σ.cq k tag f).const then none else bfOfV dm σ k tag f q
      | _ => none
    else none
  | _ => none

/-- Whether the evaluation of an expression of the fragment of the form
`quietE`, before its lvalue conversion, has an access to a volatile object
(§5.1.2.3p2, §6.7.3p7): whether an operand that is converted to its value
(§6.3.2.1p2) is a volatile lvalue (`volConv`). Such an access is the only side
effect an expression of the form can have. It is `some true` too for the
conversion of a floating value that is no constant to an integer type
(§6.3.1.4), whatever the operand accesses: the implementation computes it by a
call, so that it evaluates no such expression twice either. `none` where another
operand has a floating or a structure or union type, and for an expression of
another form. -/
def volIn : Ast.Expr → Option Bool
  | .const (.int ..) | .const (.char ..) | .ident _ => some false
  | .paren e => volIn e
  | .member e arrow f =>
    -- a volatile bit-field is a value here, and its read an access of its own
    match (qty e).bind (Cl.base arrow) with
    | some (.composite k tag, q) => if (bfOfV dm σ k tag f q).isSome then none else volBase arrow (volIn e) (qty e)
    | _ => volBase arrow (volIn e) (qty e)
  | .unary op e =>
    -- the operand of `&` is not read (§6.5.3.2p3)
    if op = "&" then volIn e
    else if op = "*" then volConv (volIn e) (qty e)
    else if (op = "+" ∨ op = "-" ∨ op = "~") ∧ intCl (qty e) then volConv (volIn e) (qty e) else none
  | .cast tn e =>
    match ltyName σ.stags σ.tds tn with
    | some (.int _) =>
      if intCl (qty e) then volConv (volIn e) (qty e)
      else if (fltOf (qty e)).isSome && (fcVal dm e).isNone then some true else none
    -- a pointer converted to another pointer type (§6.3.2.3p7), and an integer to a pointer (§6.3.2.3p5), as
    -- the address of a register; a pointer converted to an integer exposes the object it points to
    | some (.pointer ..) => if ptrCl (qty e) || intCl (qty e) then volConv (volIn e) (qty e) else none
    | _ => none
  | .index a i => volOr (volConv (volIn a) (qty a)) (volConv (volIn i) (qty i))
  | .binary op a b =>
    if op = .add ∨ op = .sub ∨ (intCl (qty a) ∧ intCl (qty b)) then
      volOr (volConv (volIn a) (qty a)) (volConv (volIn b) (qty b))
    else none
  | _ => none

/-- The classifications of the expressions of an initializer list
(§6.7.9), those of the lists in it too: what `linitIOkQ` needs of
them. -/
def qtyTab : List Ast.InitItem → List (Ast.Expr × Option Cl)
  | [] => []
  | .mk _ (.expr e) :: rest => (e, qty e) :: qtyTab rest
  | .mk _ (.list items _) :: rest => qtyTab items ++ qtyTab rest

/-- The expressions of the generic associations of a list and their
classifications (§6.5.1.1). -/
def qtyGen : List Ast.GenericAssoc → List (Ast.Expr × Option Cl)
  | [] => []
  | .mk _ e :: rest => (e, qty e) :: qtyGen rest

/-- Whether the arguments `args` of a call of the fragment may be passed
to the parameters of the types `ps`: as many, each of which may be
assigned to an object of the type of its parameter (§6.5.2.2p2, p7,
§6.5.16.1p1): an integer to an integer, a pointer to a pointer of its
type. The arguments for no parameter, as one argument (`Ast.Expr.trailing`),
are for the parameter of the type `argsTy`, and no other argument is. With `o`
the function is called without a prototype (`Ast.oldFn`), and the promoted types have
to agree (`Elab.oldFits`), or be the signed and the unsigned type of one rank (`Elab.oldSign`), where
the value decides (`argVal`): another call is undefined (§6.5.2.2p6). -/
def qtyArgs (o : Bool) : List Ast.Expr → List CType → Bool
  | [], [] => true
  | a :: as, t :: ts =>
    argOk (qty a) (nullConst dm σ a) (voidNull dm σ a == some true) t &&
      (isTrailing a == (t == argsTy)) &&
      (!o || Elab.oldFits t (((qty a).map Cl.vt).getD .void) || Elab.oldSign t (((qty a).map Cl.vt).getD .void)) &&
      qtyArgs o as ts
  | _, _ => false

/-- The types of the arguments `as` of a call after the default argument promotions
(`trailTy`, §6.5.2.2p6): those that a call through a pointer to a function without a
prototype gives the parameters (`callTy`). The arguments that are for no parameter of a
prototype, as one argument (`Ast.Expr.trailing`), are not among those of such a call. -/
def qtyProm : List Ast.Expr → List CType
  | [] => []
  | a :: as => (if isTrailing a then .void else trailTy dm (qty a)) :: qtyProm as

/-- Whether each of the arguments `as` may be passed for no parameter of a
function that takes a variable number of arguments (`trailOk`, §6.5.2.2p6,
p7). -/
def qtyTrail : List Ast.Expr → Bool
  | [] => true
  | a :: as => trailOk dm σ (qty a) && qtyTrail as
end

/-- The classification of the name that `va_start` uses: that of a value of
the type `va_list` (§7.16p3). -/
theorem qty_reserved {x : String} (hr : reserved x = true) {c : Cl} (h : qty dm σ (.ident x) = some c) :
    c = .rv (.pointer {} (.int .ullong)) ∧ ∃ q p, σ.ids Elab.argsName = some (.obj argsTy q p) := by
  simp only [qty, hr, ↓reduceIte] at h
  split at h
  · rename_i t q p hi
    split at h
    · rename_i ht
      subst ht
      cases h
      exact ⟨rfl, q, p, hi⟩
    · cases h
  · cases h

/-- An identifier that is an lvalue is not the name that `va_start` uses. -/
theorem qty_ident_lv {x : String} {t : CType} {q : Qual} (h : qty dm σ (.ident x) = some (.lv t q)) :
    reserved x = false := by
  cases hr : reserved x with
  | false => rfl
  | true => cases (qty_reserved dm σ hr h).1

/-- A string literal of the fragment is a character string literal
(§6.4.5p3, p6). -/
theorem qty_string {tk : Token} {c : Cl} (h : qty dm σ (.string tk) = some c) :
    ∃ vs, tk = .str .char vs := by
  cases tk with
  | str k vs => cases k <;> first | exact ⟨vs, rfl⟩ | simp [qty] at h
  | _ => simp [qty] at h

/-- The bit-field that `E.f` (`arrow` false) or `E->f` (`arrow` true)
designates (§6.5.2.3p3, p4), if `f` names one of the fragment (`bfOf`). -/
def bfMem (e : Ast.Expr) (arrow : Bool) (f : String) : Option BitF :=
  match (qty dm σ e).bind (Cl.base arrow) with
  | some (.composite k tag, _) => bfOf dm σ k tag f
  | _ => none

/-- `bfMem` for a volatile bit-field, with its unit (`bfOfV`). -/
def bfMemV (e : Ast.Expr) (arrow : Bool) (f : String) : Option (BitF × BUnit) :=
  match (qty dm σ e).bind (Cl.base arrow) with
  | some (.composite k tag, q) => bfOfV dm σ k tag f q
  | _ => none

mutual
/-- What an expression of the fragment evaluates to in memory `m` (the
pointer to the object an lvalue designates, or a value), the memory
after its side effects, and its accesses; or how its evaluation fails.
The value computations are those of `ev` and the side effects those of
`asg`, each on the memory the evaluations before it have left. A call
evaluates its arguments (`qrunArgs`), then, after a sequence point,
calls the function as `σ.call` says (§6.5.2.2p10): the execution of its
body is indeterminately sequenced with the other evaluations of the
caller (§6.5.2.2p10), so its accesses are not among those the checks
of §6.5p2 compare. A call through an expression of a pointer-to-function
type evaluates its value (§6.3.2.1p2, p4) unsequenced with the
arguments (§6.5.2.2p10), then calls the function it points to where that
function has the type of the call, and is undefined where it has not
(§6.5.2.2p9, `callVia`). A cast converts the value of its operand to the type
it names (§6.5.4p5): an integer as §6.3.1.3 says, with the result the
implementation defines where §6.3.1.3p3 leaves it to it (`convert`), a
pointer to an integer as `pToInt` says, and to a pointer as `pconv`
says. A conditional operator evaluates its first operand, then, after a
sequence point, only the second operand if the first is not 0 and only
the third if it is (§6.5.15p4), converted to the type of the result
(§6.5.15p5, p6; `condArm` for a pointer; a structure or union as it is).
The first operand of `?:`, the
operand of `!` and the operands of `&&` and `||` are compared with 0 as
`qtest` says: a pointer with a null pointer (§6.5.3.3p5, §6.5.13p3,
§6.5.14p3, §6.5.15p4). An operand converted as if by
assignment from a pointer to another pointer type is converted as
`ptrConvRun` says (§6.5.16.1p2). `sizeof` and `_Alignof` give the size
and the alignment of the type (`szNum`), and the operand of `sizeof` is
not evaluated (§6.5.3.4p2, p3). A string literal designates the array of
its characters (§6.4.5p6, `Ast.strDecls`): its value is the pointer to
it. A function designator is converted to the pointer to the function
(§6.3.2.1p4): to the allocation of the function in the memory (`fnAt`,
§6.2.4p2). A compound literal initializes its object with the values
`qrunTab` of the expressions of its list (`linitF`, §6.7.9p23: in the
order of the list), and designates it (§6.5.2.5p4). The arguments of a call
after those for the parameters of the function are stored in the object that
keeps them (`qrunTrail`, §7.16p3), and the value is the pointer to it, or a
null pointer where there are none; `va_start` gives a function that pointer
(§7.16.1.4p3), from its own parameter for it (§6.9.1p10). A generic selection
evaluates the expression of the association that it takes, and neither another
one nor its controlling expression (§6.5.1.1p3, `genIx`, `qrunGen`). -/
def qrun (m : Mem) : Ast.Expr → Except Err (SV × Mem × BFoot)
  | .const (.int v _) => pure (.int v, m, {})
  | .const (.char v _) => pure (.int v, m, {})
  | .const (.float sp) =>
    match fltConst sp with
    | some (.longDouble, b) => do
      -- the implementation may use storage for a constant of this type
      let (w, m1) ← runOp dm σ.fst (.ldc b) m
      pure (w, m1, {})
    | some (k, b) => pure (.flt k b, m, {})
    | none => pure (.int 0, m, {})
  | .ident x =>
    if reserved x then
      match σ.ids Elab.argsName with
      | some (.obj _ _ p) => vaStartRun dm σ p m
      | _ => pure (.int 0, m, {})
    else
    match σ.ids x with
    | some (.obj _ _ p) => pure (.ptr p, m, {})
    | some (.enumC v) => pure (.int v, m, {})
    -- a function designator: the pointer to the function (§6.3.2.1p4)
    | some (.fn g _ _ _) =>
      match fnAt m g with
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
      -- the sign changes (§6.5.3.3p3)
      fpUn dm (σ.fpAt dm (.unary op e)).fst (.neg ((fltOf (qty dm σ e)).getD .double)) (fun m => qrun m e >>= qconvN dm σ (qty dm σ e)) m
    else if op = "+" ∧ (fltOf (qty dm σ e)).isSome then qrun m e >>= qconvN dm σ (qty dm σ e)
    else qmap (if op = "!" then qtest dm σ.fst (qty dm σ e) (fun m => qrun m e >>= qconvN dm σ (qty dm σ e))
      else fun m => qrun m e >>= qconvN dm σ (qty dm σ e)) (fun m1 v =>
      if op = "*" then if fnPtrCl (qty dm σ e) then derefFn m1 v else pure v
      else
        let x := v.toInt
        let k := dm.promote (kindOfCl (qty dm σ e))
        if op = "-" then .int <$> dm.neg k (dm.convert k x)
        else if op = "~" then pure (.int (dm.bnot k (dm.convert k x)))
        else if op = "!" then pure (.int (bit (x == 0)))
        else pure (.int (dm.convert k x))) m
  | .cast tn e => castRun dm (σ.fpAt dm e) tn (offCast dm σ tn e) (qty dm σ e) (fun m => qrun m e >>= qconv dm σ (qty dm σ e)) m
  | .index a i =>
    match (qty dm σ a).map Cl.vt, (qty dm σ i).map Cl.vt with
    | some (.pointer _ t), _ =>
      qbin (fun m => qrun m a >>= qconvN dm σ (qty dm σ a))
        (fun m => qrun m i >>= qconvN dm σ (qty dm σ i))
        (fun m2 va vi => padd dm σ m2 t va.toPtr vi.toInt) m
    | _, some (.pointer _ t) =>
      qbin (fun m => qrun m i >>= qconvN dm σ (qty dm σ i))
        (fun m => qrun m a >>= qconvN dm σ (qty dm σ a))
        (fun m2 vi va => padd dm σ m2 t vi.toPtr va.toInt) m
    | _, _ => pure (.int 0, m, {})
  | .binary op a b =>
    let ta := ((qty dm σ a).map Cl.vt).getD (.int .int)
    let tb := ((qty dm σ b).map Cl.vt).getD (.int .int)
    match op with
    | .land => do
      let (va, m1, fa) ← qtest dm σ.fst (qty dm σ a) (fun m => qrun m a >>= qconvN dm σ (qty dm σ a)) m
      if va.toInt == 0 then pure (.int 0, m1, fa.settle)
      else qseq fa (qmap (qtest dm σ.fst (qty dm σ b) fun m => qrun m b >>= qconvN dm σ (qty dm σ b))
        fun _ vb => pure (.int (bit (vb.toInt != 0)))) m1
    | .lor => do
      let (va, m1, fa) ← qtest dm σ.fst (qty dm σ a) (fun m => qrun m a >>= qconvN dm σ (qty dm σ a)) m
      if va.toInt == 0 then
        qseq fa (qmap (qtest dm σ.fst (qty dm σ b) fun m => qrun m b >>= qconvN dm σ (qty dm σ b))
          fun _ vb => pure (.int (bit (vb.toInt != 0)))) m1
      else pure (.int 1, m1, fa.settle)
    | op =>
      if fltConv ta tb then
        -- the usual arithmetic conversions to a floating type (§6.3.1.8p1)
        fpBin dm (σ.fpAt dm (.binary op a b)).fst (σ.fpAt dm a).fst (σ.fpAt dm b).fst (fcomTy ta tb)
          (fbinOp op (fcomTy ta tb)) ta tb (fun m => qrun m a >>= qconvN dm σ (qty dm σ a))
          (fun m => qrun m b >>= qconvN dm σ (qty dm σ b)) m
      else
      match ta, tb, cmpOf op with
      | .int _, .pointer _ t, none =>
        qbin (fun m => qrun m b >>= qconvN dm σ (qty dm σ b))
          (fun m => qrun m a >>= qconvN dm σ (qty dm σ a))
          (fun m2 vb va => padd dm σ m2 t vb.toPtr va.toInt) m
      | _, _, _ =>
      qbin (fun m => qrun m a >>= qconvN dm σ (qty dm σ a))
        (fun m => qrun m b >>= qconvN dm σ (qty dm σ b)) (fun m2 va vb =>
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
    let (vc, m1, fc) ← qtest dm σ.fst (qty dm σ c) (fun m => qrun m c >>= qconvN dm σ (qty dm σ c)) m
    match (qty dm σ (.cond c a b)).map Cl.vt with
    | some (.pointer q t) =>
      if vc.toInt != 0 then
        qseq fc (condArm dm σ (.pointer q t) (qty dm σ a)
          fun m => qrun m a >>= qconvN dm σ (qty dm σ a)) m1
      else
        qseq fc (condArm dm σ (.pointer q t) (qty dm σ b)
          fun m => qrun m b >>= qconvN dm σ (qty dm σ b)) m1
    | some (.composite ..) =>
      -- the value of the structure or union, as it is (§6.5.15p5)
      if vc.toInt != 0 then qseq fc (fun m => qrun m a >>= qconvN dm σ (qty dm σ a)) m1
      else qseq fc (fun m => qrun m b >>= qconvN dm σ (qty dm σ b)) m1
    | some (.float k) =>
      if vc.toInt != 0 then
        qseq fc (ptrConvRun dm (σ.fpAt dm a) (.float k) (qty dm σ a)
          fun m => qrun m a >>= qconvN dm σ (qty dm σ a)) m1
      else
        qseq fc (ptrConvRun dm (σ.fpAt dm b) (.float k) (qty dm σ b)
          fun m => qrun m b >>= qconvN dm σ (qty dm σ b)) m1
    | _ =>
    if vc.toInt != 0 then
      qseq fc (qmap (fun m => qrun m a >>= qconvN dm σ (qty dm σ a))
        fun _ va => pure (.int (dm.convert k va.toInt))) m1
    else
      qseq fc (qmap (fun m => qrun m b >>= qconvN dm σ (qty dm σ b))
        fun _ vb => pure (.int (dm.convert k vb.toInt))) m1
  | .comma (.cast tn (.call f args)) b => do
    -- the left operand is `qdisc m (voidArg a)` (`qrun_comma`)
    let (_, m1, fa) ← if voidName tn then
        callRun σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
          (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) true m
      else castRun dm (σ.fpAt dm (.call f args)) tn (offCast dm σ tn (.call f args)) (qty dm σ (.call f args)) (fun m =>
          callRun σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
            (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) false m >>=
            qconv dm σ (qty dm σ (.call f args))) m >>=
        qconv dm σ (qty dm σ (.cast tn (.call f args)))
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .comma (.cast tn e) b => do
    let (_, m1, fa) ← if voidName tn then qrun m e >>= qconv dm σ (qty dm σ e)
      else castRun dm (σ.fpAt dm e) tn (offCast dm σ tn e) (qty dm σ e) (fun m => qrun m e >>= qconv dm σ (qty dm σ e)) m >>=
        qconv dm σ (qty dm σ (.cast tn e))
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .comma (.call f args) b => do
    let (_, m1, fa) ← callRun σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
            (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) true m
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .comma a b => do
    let (_, m1, fa) ← qrun m a >>= qconv dm σ (qty dm σ a)
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .member e arrow f =>
    match bfMemV dm σ e arrow f with
    | some (b, u) => qvbGet dm σ b u (if arrow then fun m => qrun m e >>= qconv dm σ (qty dm σ e) else fun m => qrun m e) m
    | none =>
    match bfMem dm σ e arrow f with
    | some b =>
      -- a bit-field: its value (§6.3.2.1p2), from the bytes that hold it
      if !bfDir e (volBase arrow (volIn dm σ e) (qty dm σ e)) then
        match placePtr σ with
        | some pp => qbfGetP dm b pp (if arrow then fun m => qrun m e >>= qconv dm σ (qty dm σ e)
            else fun m => qrun m e) m
        | none => pure (.int 0, m, {})
      else do
      let (r, m1, fp) ← (if arrow then fun m => qrun m e >>= qconv dm σ (qty dm σ e)
        else fun m => qrun m e) m
      let x ← lift (bfRead dm m1 r.toPtr b)
      pure (.int x, m1, { fp with rd := bfSpan dm b r.toPtr :: fp.rd })
    | none =>
    qmap (if arrow then fun m => qrun m e >>= qconv dm σ (qty dm σ e) else fun m => qrun m e)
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
        -- a volatile object, accessed once (`vasgn`), or read and then
        -- written once (`qvupd`)
        if op = "=" then
          qstore dm σ (.int k) false (fun m => qrun m l)
            (ptrConvRun dm (σ.fpAt dm r) (.int k) (qty dm σ r) fun m => qrun m r >>= qconv dm σ (qty dm σ r))
            (fun m2 p v => vasgn dm σ k m2 p v) m
        else if fltConv (.int k) (((qty dm σ r).map Cl.vt).getD (.int .int)) then
          match stashPtr σ (fcomTy (.int k) (((qty dm σ r).map Cl.vt).getD (.int .int))) with
          | some ps =>
            fpAsgBy dm σ true (lvWay σ l r (volIn dm σ l) (placeFor σ l r).isSome) ps (placeFor σ l r) l r
              (binOf ((compoundOf op).getD .add)) (.int k) (((qty dm σ r).map Cl.vt).getD (.int .int))
              (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
          | none => pure (.int 0, m, {})
        else
          qvupdBy dm σ (vtwice l (volIn dm σ l)) (volPlace σ r) (vstash r (volConv (volIn dm σ r) (qty dm σ r)) (scratchPtr σ)) (.int k)
            ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false (fun m => qrun m l)
            (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
      | none =>
      if op = "=" then
        if ldVol t q.volatile then
          -- a volatile `long double`, stored in two halves
          match widePtr σ, placePtr σ with
          | some ws, some pp =>
            ldAsg dm σ ws pp (fun m => qrun m l)
              (ptrConvRun dm (σ.fpAt dm r) t (qty dm σ r) fun m => qrun m r >>= qconv dm σ (qty dm σ r)) m
          | _, _ => pure (.int 0, m, {})
        else
        qstore dm σ t false (fun m => qrun m l)
          (ptrConvRun dm (σ.fpAt dm r) t (qty dm σ r) fun m => qrun m r >>= qconv dm σ (qty dm σ r))
          (fun m2 p v => do
            -- a volatile pointer or floating object, accessed once: what is stored is not read back
            if (vty (some (.lv t q))).isSome then vasgnP dm σ t m2 p v else
            let m' ← pstore dm σ m2 t p (match t with
              | .int k => v.conv dm k
              | _ => v)
            let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
            pure (w, m')) m
      else if vptr t q then
        -- a volatile pointer, read and then written once
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (volPlace σ r) (vstash r (volConv (volIn dm σ r) (qty dm σ r)) (scratchPtr σ)) t
          ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false (fun m => qrun m l)
          (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
      else if fltConv t (((qty dm σ r).map Cl.vt).getD (.int .int)) then
        match stashPtr σ (fcomTy t (((qty dm σ r).map Cl.vt).getD (.int .int))) with
        | some ps =>
          fpAsgBy dm σ q.volatile (lvWay σ l r (ldIn t q.volatile (volIn dm σ l)) (placeFor σ l r).isSome) ps (placeFor σ l r) l r
            (binOf ((compoundOf op).getD .add)) t (((qty dm σ r).map Cl.vt).getD (.int .int))
            (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
        | none => pure (.int 0, m, {})
      else
        qstore dm σ t true (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ (qty dm σ r))
          (fun m2 p y => qupd dm σ t ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false
            m2 p y) m
    | _ =>
      match bfLV dm σ l, scratchPtr σ with
      | some (b, u), some ps =>
        -- to a volatile bit-field, by its unit
        if op = "=" then
          qvbStore dm σ (bfWay (nfId σ) l r) (placeFor σ l r) b u ps (fun m => qbase m l)
            (bfRhs dm σ b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
        else
          match compoundOf op, unitPtr σ with
          | some aop, some pu =>
            qvbUpd dm σ (bfWay (nfId σ) l r) (placeFor σ l r) b u ps pu aop (kindOfCl (qty dm σ r)) (fun m => qbase m l)
              (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
          | _, _ => pure (.int 0, m, {})
      | _, _ =>
      -- a simple or compound assignment to a bit-field: the right operand
      -- first (§6.5.16p3)
      match bfL dm σ l, scratchPtr σ with
      | some b, some ps =>
        match compoundOf op, fltOf (qty dm σ r) with
        | some aop, some k =>
          match stashPtr σ k with
          | some pf =>
            qbfUpdF dm σ (bfWay (nfId σ) l r) b ps pf (placeFor σ l r) l r (binOf aop) k (fun m => qbase m l)
              (fun m => qrun m l) (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
          | none => pure (.int 0, m, {})
        | _, _ =>
        match bfWay (nfId σ) l r, placeFor σ l r with
        | .after, some pp =>
          if op = "=" then
            qbfStoreP dm b ps pp (fun m => qbase m l)
              (bfRhs dm σ b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
          else
            match compoundOf op with
            | some aop =>
              qbfUpdP dm b ps pp aop (kindOfCl (qty dm σ r)) (fun m => qbase m l)
                (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
            | none => pure (.int 0, m, {})
        | .before, some pp =>
          if op = "=" then
            qbfStoreL dm b ps pp (fun m => qbase m l)
              (bfRhs dm σ b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
          else
            match compoundOf op with
            | some aop =>
              qbfUpdL dm b ps pp aop (kindOfCl (qty dm σ r)) (fun m => qbase m l)
                (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
            | none => pure (.int 0, m, {})
        | _, _ =>
        if op = "=" then
          qbfStoreR dm b ps (fun m => qbase m l)
              (bfRhs dm σ b r (qty dm σ r) fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
        else
          match compoundOf op with
          | some aop =>
            qbfUpdR dm b ps aop (kindOfCl (qty dm σ r)) (fun m => qbase m l) (fun m => qrun m l)
              (fun m => qrun m r >>= qconvN dm σ (qty dm σ r)) m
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
        -- `E += 1` or `E -= 1` (§6.5.3.1p2)
        match stashPtr σ (fcomTy t (.int .int)) with
        | some ps =>
          fpAsgBy dm σ q.volatile (lvWay σ l oneE (ldIn t q.volatile (volIn dm σ l)) (placePtr σ).isSome) ps (placePtr σ) l oneE
            (binOf (if dec then .sub else .add)) t (.int .int) (fun m => qrun m l) (fun m => pure (.int 1, m, {})) m
        | none => pure (.int 0, m, {})
      else if vptr t q then
        qvupdBy dm σ (vtwice l (volIn dm σ l)) (placePtr σ) none t (if dec then .sub else .add) .int false (fun m => qrun m l)
          (fun m => pure (.int 1, m, {})) m
      else
      qstore dm σ t true (fun m => qrun m l) (fun m => pure (.int 1, m, {}))
        (fun m2 p y => qupd dm σ t (if dec then .sub else .add) .int false m2 p y) m
    | _ =>
      -- `++E` or `--E` on a bit-field: `E += 1` or `E -= 1` (§6.5.3.1p2)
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
        -- the old value, and `E += 1` or `E -= 1` (§6.5.2.4p2)
        match stashPtr σ k with
        | some ps =>
          fpPostBy dm σ q.volatile (lvWay σ l oneE (volIn dm σ l) (placePtr σ).isSome) ps (placePtr σ) l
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
      -- `E++` or `E--` on a bit-field (§6.5.2.4p2)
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
  | .call f args => callRun σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
            (fun ps m => qrunArgs m (Ast.oldFn f).1 args ps) false m
  -- the operand of `sizeof` is not evaluated (§6.5.3.4p2)
  | .sizeofE e =>
    pure (.int (((qty dm σ e).map fun c => szNum dm σ.tags false c.ty).getD 0), m, {})
  | .sizeofT tn =>
    pure (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags false)).getD 0), m, {})
  -- a compound literal: its object, which the innermost enclosing block
  -- allocated (`Ast.nameUnit`, §6.5.2.5p5), is initialized by the list each
  -- time the literal is evaluated (`linitF`, §6.2.4p6); the literal
  -- designates it, initialized (§6.5.2.5p4)
  | .compound (.mk _ d) items b =>
    match d.name?.bind σ.ids with
    | some (.obj t _ p) => do
      let (m1, f) ← linitF dm σ (tabE none (qtyTab dm σ items))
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

/-- The structure or union that the bit-field `l`, a member `E.f` or `E->f`,
is a member of (§6.5.2.3p3, p4): the pointer to the object that `E`
designates, or the value of `E`, which points to it, with the accesses of its
evaluation, the read of a pointer object among them. -/
def qbase (m : Mem) : Ast.Expr → Except Err (SV × Mem × BFoot)
  | .member e arrow _ => if arrow then qrun m e >>= qconv dm σ (qty dm σ e) else qrun m e
  | _ => pure (.int 0, m, {})

/-- The values of the expressions of an initializer list, those of the
lists in it too (`qval`): what `linitF` needs of them. -/
def qrunTab : List Ast.InitItem → List (Ast.Expr × (Mem → Except Err (SV × Mem × BFoot)))
  | [] => []
  | .mk _ (.expr e) :: rest =>
    (e, fun m => qrun m e >>= qconv dm σ (qty dm σ e)) :: qrunTab rest
  | .mk _ (.list items _) :: rest => qrunTab items ++ qrunTab rest

/-- What the expression of the generic association number `i` of a list
evaluates to (§6.5.1.1p3). -/
def qrunGen (m : Mem) : List Ast.GenericAssoc → Nat → Except Err (SV × Mem × BFoot)
  | [], _ => pure (.int 0, m, {})
  | .mk _ e :: _, 0 => qrun m e
  | _ :: rest, i + 1 => qrunGen m rest i

/-- The values of the arguments `args` of a call, for parameters of the
types `ps`: evaluated from left to right, unsequenced (§6.5p2,
§6.5.2.2p10), each converted as by assignment to the type of its
parameter (§6.5.2.2p7, §6.5.16.1p2), or with `o` passed without a prototype (`argVal`, §6.5.2.2p6);
the memory after them, and their accesses. -/
def qrunArgs (m : Mem) (o : Bool) : List Ast.Expr → List CType → Except Err (List SV × Mem × BFoot)
  | a :: as, t :: ts =>
    qargsCons (qmap (ptrConvRun dm (σ.fpAt dm a) t (qty dm σ a) fun m => qrun m a >>= qconv dm σ (qty dm σ a))
      fun _ w => argVal dm o t (((qty dm σ a).map Cl.vt).getD .void) w)
      (fun m => qrunArgs m o as ts) m
  | _, _ => pure ([], m, {})

/-- The arguments `as` of a call that are for no parameter of the function
(§6.5.2.2p7), stored in the array at `p`, of which the first `i` elements of eight bytes are taken: the memory
after them, and their accesses. Each is in the element that `Elab.slotPos` says, and takes as many as it needs (`Elab.slotEnd`). They are evaluated from left to right,
unsequenced (`qtrailCons`, §6.5.2.2p10); the value of each is converted to
its promoted type (`argPromote`, §6.5.2.2p6) and stored as an object of that
type (`slotRun`, §6.5.16.1p2). The store is the implementation's: it is no
side effect that is pending (`lstoreF`). -/
def qrunTrail (m : Mem) (p : Pointer) (i : Nat) : List Ast.Expr → Except Err (Mem × BFoot)
  | [] => pure (m, {})
  | a :: as =>
    qtrailCons (fun m => lstoreF dm σ m (trailTy dm (qty dm σ a)) (slotRun dm σ (trailTy dm (qty dm σ a)) p (Elab.slotPos dm σ.tags (trailTy dm (qty dm σ a)) i))
        (ptrConvRun dm (σ.fpAt dm a) (trailTy dm (qty dm σ a)) (qty dm σ a) fun m => qrun m a >>= qconv dm σ (qty dm σ a)))
      (fun m => qrunTrail m p (Elab.slotEnd dm σ.tags (trailTy dm (qty dm σ a)) i) as) m
end

/-- The value of an expression of the fragment, the memory after its
side effects and its accesses: what it evaluates to, converted as an
lvalue. -/
def qval (m : Mem) (e : Ast.Expr) : Except Err (SV × Mem × BFoot) :=
  qrun dm σ m e >>= qconv dm σ (qty dm σ e)

/-- `qval`, where the value is used as a number, or is a pointer
(`SV.num`). -/
def qvalN (m : Mem) (e : Ast.Expr) : Except Err (SV × Mem × BFoot) := qnum (fun m => qval dm σ m e) m

theorem qvalN_def (e : Ast.Expr) : (fun m => qrun dm σ m e >>= qconvN dm σ (qty dm σ e)) = fun m => qvalN dm σ m e := by
  funext m
  unfold qvalN qval qnum
  cases h : qrun dm σ m e with
  | error x => simp only [h]; rfl
  | ok r => simp only [h]; rfl

theorem bind_qconvN (r : Mem → Except Err (SV × Mem × BFoot)) (c : Option Cl) (m : Mem) :
    (r m >>= qconvN dm σ c) = qnum (fun m => r m >>= qconv dm σ c) m := by
  unfold qnum
  cases h : r m with
  | error x => simp only [h]; rfl
  | ok x => simp only [h]; rfl

theorem qrun_qconvN (m : Mem) (e : Ast.Expr) (c : Option Cl) :
    (qrun dm σ m e >>= qconvN dm σ c) = qnum (fun m => qrun dm σ m e >>= qconv dm σ c) m :=
  bind_qconvN dm σ (fun m => qrun dm σ m e) c m

theorem qvalN_run (m : Mem) (e : Ast.Expr) :
    (qrun dm σ m e >>= qconvN dm σ (qty dm σ e)) = qvalN dm σ m e := congrFun (qvalN_def dm σ e) m

/-- Whether an expression is a call of a function that returns `void`,
with a prototype and arguments that may be
passed to its parameters (`vcallB`, `qtyArgs`, §6.5.2.2p1, p2): an
expression of type `void` (§6.5.2.2p5), which may only be evaluated as
a void expression (§6.3.2.2p1). -/
def vcallOk : Ast.Expr → Bool
  | .call f args => vcallB σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) fun ps => qtyArgs dm σ (Ast.oldFn f).1 args ps
  | _ => false

/-- Whether an expression of the fragment may be evaluated as a void
expression (§6.3.2.2p1): an expression of the fragment, or a call of a
function that returns `void` (`vcallOk`). -/
def discOk (e : Ast.Expr) : Bool := (qty dm σ e).isSome || vcallOk dm σ e

/-- An expression evaluated as a void expression, for its side effects
(§6.8.3p2, §6.5.17p2): a call discards its value, if any (`qcallD`, §6.5.2.2p5, §6.9.1p12); another
expression is evaluated as `qval` says. -/
def qdisc (m : Mem) : Ast.Expr → Except Err (SV × Mem × BFoot)
  | .call f args => callRun σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun dm σ m f >>= qconv dm σ (qty dm σ f))
        (fun ps m => qrunArgs dm σ m (Ast.oldFn f).1 args ps) true m
  | e => qval dm σ m e

/-- Only a call is a call of a function that returns `void`. -/
theorem vcallOk_not {e : Ast.Expr} (h : ∀ f args, e ≠ .call f args) :
    vcallOk dm σ e = false := by
  cases e with
  | call f args => exact absurd rfl (h f args)
  | _ => rfl

/-- An expression that is not a call is evaluated as a void expression as its value is (`qdisc`). -/
theorem qdisc_qval {e : Ast.Expr} (hn : ∀ f args, e ≠ .call f args) (m : Mem) :
    qdisc dm σ m e = qval dm σ m e := by
  cases e with
  | call f args => exact absurd rfl (hn f args)
  | _ => rfl

theorem voidArg_not {a : Ast.Expr} (h : ∀ tn e, a ≠ .cast tn e) : voidArg a = a := by
  cases a with
  | cast tn e => exact absurd rfl (h tn e)
  | _ => rfl

theorem qty_cast (tn : Ast.TypeName) (x : Ast.Expr) :
    qty dm σ (.cast tn x) = castCl σ tn (qty dm σ x) := by
  rw [qty]

theorem qty_callId (f : Ast.Expr) (args : List Ast.Expr) :
    qty dm σ (.call f args) = callCl σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) fun ps => qtyArgs dm σ (Ast.oldFn f).1 args ps := by
  rw [qty]

theorem qrun_cast (m : Mem) (tn : Ast.TypeName) (x : Ast.Expr) :
    qrun dm σ m (.cast tn x) =
      castRun dm (σ.fpAt dm x) tn (offCast dm σ tn x) (qty dm σ x) (fun m => qrun dm σ m x >>= qconv dm σ (qty dm σ x)) m := by
  rw [qrun]

theorem qrun_callId (m : Mem) (f : Ast.Expr) (args : List Ast.Expr) :
    qrun dm σ m (.call f args) =
      callRun σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun dm σ m f >>= qconv dm σ (qty dm σ f))
        (fun ps m => qrunArgs dm σ m (Ast.oldFn f).1 args ps) false m := by
  rw [qrun]

theorem vcallOk_callId (f : Ast.Expr) (args : List Ast.Expr) :
    vcallOk dm σ (.call f args) = vcallB σ f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) fun ps => qtyArgs dm σ (Ast.oldFn f).1 args ps := rfl

/-- A cast as the left operand of a comma operator: to `void`, its
operand is the void expression (§6.5.4p2, §6.3.2.2p1); to another type,
the cast is. -/
theorem discOk_voidArg_cast (tn : Ast.TypeName) (e : Ast.Expr) :
    discOk dm σ (voidArg (.cast tn e)) =
      if voidName tn then discOk dm σ e else (castCl σ tn (qty dm σ e)).isSome := by
  by_cases h : voidName tn = true
  · simp only [voidArg, h, ↓reduceIte]
  · simp only [voidArg, h, Bool.false_eq_true, ↓reduceIte, discOk, qty_cast,
      Bool.or_eq_left_iff_imp]
    intro hv; cases hv

/-- The comma operator classifies its left operand as `voidArg` says,
as a void expression (`discOk`, §6.5.17p2). -/
theorem qty_comma (a b : Ast.Expr) : qty dm σ (.comma a b) =
    match discOk dm σ (voidArg a), qty dm σ b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none := by
  by_cases hx : ∃ tn f args, a = .cast tn (.call f args)
  · obtain ⟨tn, f, args, rfl⟩ := hx
    rw [qty.eq_12]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, discOk, vcallOk, qty_callId]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, discOk, vcallOk, qty_cast,
        qty_callId, Bool.or_false]
  by_cases hc : ∃ tn e, a = .cast tn e
  · obtain ⟨tn, e, rfl⟩ := hc
    have hn : ∀ f args, e ≠ .call f args := fun f args h => hx ⟨tn, f, args, by rw [h]⟩
    rw [qty.eq_13 _ _ _ _ _ hn]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, discOk, vcallOk_not dm σ hn, Bool.or_false]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, discOk, vcallOk, qty_cast,
        Bool.or_false]
  by_cases hk : ∃ f args, a = .call f args
  · obtain ⟨f, args, rfl⟩ := hk
    rw [qty.eq_14]
    simp only [voidArg, discOk, vcallOk, qty_callId]
  have hn : ∀ f args, a ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
  have hc' : ∀ tn e, a ≠ .cast tn e := fun tn e h => hc ⟨tn, e, h⟩
  rw [qty.eq_15 _ _ _ _ (fun tn f args h => hx ⟨tn, f, args, h⟩) (fun tn e h => hc ⟨tn, e, h⟩)
    (fun f args h => hk ⟨f, args, h⟩)]
  simp only [voidArg_not hc', discOk, vcallOk_not dm σ hn, Bool.or_false]

/-- The comma operator evaluates its left operand as `voidArg` says, as
a void expression (`qdisc`, §6.5.17p2). -/
theorem qrun_comma (m : Mem) (a b : Ast.Expr) : qrun dm σ m (.comma a b) = (do
    let (_, m1, fa) ← qdisc dm σ m (voidArg a)
    qseq fa (fun m => qrun dm σ m b >>= qconv dm σ (qty dm σ b)) m1) := by
  by_cases hx : ∃ tn f args, a = .cast tn (.call f args)
  · obtain ⟨tn, f, args, rfl⟩ := hx
    rw [qrun.eq_14]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, qdisc]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, qdisc, qval, qrun_cast, qrun_callId]
  by_cases hc : ∃ tn e, a = .cast tn e
  · obtain ⟨tn, e, rfl⟩ := hc
    have hn : ∀ f args, e ≠ .call f args := fun f args h => hx ⟨tn, f, args, by rw [h]⟩
    rw [qrun.eq_15 _ _ _ _ _ _ hn]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, qdisc_qval dm σ hn, qval]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, qdisc, qval, qrun_cast]
  by_cases hk : ∃ f args, a = .call f args
  · obtain ⟨f, args, rfl⟩ := hk
    rw [qrun.eq_16]
    simp only [voidArg, qdisc]
  have hn : ∀ f args, a ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
  have hc' : ∀ tn e, a ≠ .cast tn e := fun tn e h => hc ⟨tn, e, h⟩
  rw [qrun.eq_17 _ _ _ _ _ (fun tn f args h => hx ⟨tn, f, args, h⟩) (fun tn e h => hc ⟨tn, e, h⟩)
    (fun f args h => hk ⟨f, args, h⟩)]
  simp only [voidArg_not hc', qdisc_qval dm σ hn, qval]

end safecc.Front.Sem
