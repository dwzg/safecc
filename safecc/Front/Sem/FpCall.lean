-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Cst
import safecc.C.InputMono
import safecc.Front.Headers

/-!
# The calls that compute the operations on floating types

The function that the elaborator calls for an operation (`FOp.callOf`,
`Elab.fpCall`), and the storage that a program uses for it (`callStore`):
the objects that the call leaves behind in the memory. That storage is a
definition, from the program. It is there where the call returns the value
of the operation; that the functions of a linked program do, unless there
is no room, is `call_fpRun` (`safecc.Front.Sem.ElabFloat`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front

/-- The size, in the names of the functions, and their letter for a type
(`Elab.fpInfo`). -/
def fSize : FloatKind → String
  | .float => "32"
  | .double => "64"
  | .longDouble => "128"

def fLetter : FloatKind → String
  | .float => "f"
  | .double => "d"
  | .longDouble => "q"

/-- The type of the values of a floating type in the calls (`Elab.Fp.coreTy`). -/
def fTy : FloatKind → CType
  | .float => .int .uint
  | .double => .int .ullong
  | .longDouble => .composite .struct Elab.Fp.ldTag

/-- The kind of the integers that hold the encodings of `float` and
`double` (`fTy`). -/
def fKind : FloatKind → IntKind
  | .float => .uint
  | _ => .ullong

/-- The core value of a value of a floating type with the encoding `b`: an
integer of the type that holds the encoding (`Elab.Fp.coreTy`), or its
bytes. -/
def fltVal : FloatKind → Nat → Value
  | .float, b => .int .uint b
  | .double, b => .int .ullong b
  | .longDouble, b => .agg (Mem.encodeInt 16 b)

/-- Whether a conversion to the integer type `i` goes through `long long`
(`Elab.arithConv`). -/
def viaSigned (dm : DataModel) (i : IntKind) : Bool := dm.isSigned i || dm.width i < 64

/-- The arguments for the conversion of the encoding `a` to the integer type
`i`: it, and the limits of the encodings whose integral part the type has,
without a sign and with one (§6.3.1.4p1). -/
def limArgs (dm : DataModel) (k : FloatKind) (i : IntKind) (a : Nat) : List Int :=
  [(a : Int), (Elab.Fp.limPos (fmtOf k) (dm.isSigned i) (dm.width i) : Int),
    (Elab.Fp.limNeg (fmtOf k) (dm.isSigned i) (dm.width i) : Int)]

/-- The arguments for the conversion of a `long double` with the encoding `a`: it, and the
limits in words of 64 bits, the high half of the first, whose low half is zero, and both of
the second. -/
def limArgsQ (dm : DataModel) (i : IntKind) (a : Nat) : List Int :=
  let ps := Elab.Fp.limPos (fmtOf .longDouble) (dm.isSigned i) (dm.width i)
  let ng := Elab.Fp.limNeg (fmtOf .longDouble) (dm.isSigned i) (dm.width i)
  [(a : Int), ((ps / 2 ^ 64 : Nat) : Int), ((ng / 2 ^ 64 : Nat) : Int), ((ng % 2 ^ 64 : Nat) : Int)]

/-- The call that the elaborator makes for an operation: the function, its
type, and the arguments, integers or encodings; `none` for negation in
`float` and `double`, which is an operator on the encoding, and for a
conversion of a type to itself, which is none. A conversion to an integer type takes the
limits of the type too (`limArgs`, `limArgsQ`). -/
def FOp.callOf (dm : DataModel) : FOp → Option (String × CType × List CType × List Int)
  | .arith op k a b => some (op.name ++ fSize k, fTy k, [fTy k, fTy k], [a, b])
  | .cmp op k a b => some (cmpName op ++ fSize k, .int .int, [fTy k, fTy k], [a, b])
  | .neg .longDouble a => some ("neg128", fTy .longDouble, [fTy .longDouble], [a])
  | .neg _ _ => none
  | .test k a | .toInt k .bool a => some ("nz" ++ fSize k, .int .int, [fTy k], [a])
  | .conv k k' a => if k = k' then none else some (fLetter k ++ "2" ++ fLetter k', fTy k', [fTy k], [a])
  | .ofInt i k x =>
    if dm.isSigned i then some ("i2" ++ fLetter k, fTy k, [.int .llong], [x])
    else some ("u2" ++ fLetter k, fTy k, [.int .ullong], [x])
  | .toInt .longDouble i a =>
    if viaSigned dm i then
      some ("q2ic", .int .llong, [fTy .longDouble, .int .ullong, .int .ullong, .int .ullong], limArgsQ dm i a)
    else some ("q2uc", .int .ullong, [fTy .longDouble, .int .ullong, .int .ullong, .int .ullong], limArgsQ dm i a)
  | .toInt k i a =>
    if viaSigned dm i then some (fLetter k ++ "2ic", .int .llong, [fTy k, fTy k, fTy k], limArgs dm k i a)
    else some (fLetter k ++ "2uc", .int .ullong, [fTy k, fTy k, fTy k], limArgs dm k i a)
  | .ldc b => some ("mk128", fTy .longDouble, [.int .ullong, .int .ullong], [(b % 2 ^ 64 : Nat), (b / 2 ^ 64 : Nat)])

/-- The integer `v` as an argument of the type `t`: for a type that is not
an integer type it is the encoding of a `long double`. -/
def fArg : CType → Int → Value
  | .int k, v => .int k v
  | _, v => fltVal .longDouble v.toNat

/-- The value that the call of type `t` returns for an operation with the
value `v`: an integer in the type that the function returns, before its
conversion to the type of the operation, or the encoding. -/
def FVal.ret (t : CType) : FVal → Value
  | .int x => fArg t x
  | .flt k b => fltVal k b

variable {ctx : Ctx Stmt}

/-- Whether two values of the core semantics are the same integer or the
same bytes: the values of the functions for floating-point arithmetic. -/
def sameVal : Value → Value → Bool
  | .int k v, .int k' v' => k == k' && v == v'
  | .agg bs, .agg bs' => bs == bs'
  | _, _ => false

theorem sameVal_eq {v w : Value} (h : sameVal v w = true) : v = w := by
  unfold sameVal at h
  split at h <;> simp_all

/-- A call of the function `name` in the memory `m` returns `w`, with
enough fuel, and leaves the allocations `as` behind, dead: objects of a
size that `ptrdiff_t` represents, below the end of the addresses. -/
def LeavesDead (ctx : Ctx Stmt) (name : String) (t : CType) (ts : List CType) (args : List Int) (w : Value)
    (m : Mem) (as : List Allocation) : Prop :=
  ∃ p N, ctx.funPtrs.lookup (Elab.Fp.pre ++ name) = some p ∧
    (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p) (List.zipWith fArg ts args) m =
      .ok (w, { m with allocs := m.allocs ++ as })) ∧
    ∀ a ∈ as, a.live = false ∧ a.kind = .object ∧ (a.size : Int) ≤ ctx.dm.maxValue (Front.ptrKind ctx.dm) ∧
      a.base + a.size ≤ m.limit ∧ a.bytes.length = a.size

open Classical in
/-- **The storage that a program uses** for the operations: for an
operation that is a call, the allocations that the call leaves behind, or
no room, if it does not return the value of the operation
(`call_fpRun`). -/
noncomputable def callStore (ctx : Ctx Stmt) : FpStore := fun o m =>
  match o.callOf ctx.dm, o.val ctx.dm with
  | none, _ => some []
  | some _, none => none
  | some (name, t, ts, args), some v =>
    if h : ∃ as, LeavesDead ctx name t ts args (v.ret t) m as then some h.choose else none

/-- The storage `st'` is that of `st` where there is one. -/
def StLe (st st' : FpStore) : Prop := ∀ o m as, st o m = some as → st' o m = some as

/-- The storage `st` is that of the program `ctx` (`callStore`), where there
is one: the semantics of a program without a storage (`none` for each
operation) has no operations but those computed at translation. -/
def StoreOk (ctx : Ctx Stmt) (st : FpStore) : Prop := StLe st (callStore ctx)

theorem storeOk_none : StoreOk ctx fun _ _ => none := fun _ _ _ h => by cases h

theorem storeOk_call : StoreOk ctx (callStore ctx) := fun _ _ _ h => h

theorem LeavesDead.unique {name : String} {t : CType} {ts : List CType} {args : List Int} {w w' : Value} {m : Mem}
    {as as' : List Allocation} (h : LeavesDead ctx name t ts args w m as) (h' : LeavesDead ctx name t ts args w' m as') :
    as = as' := by
  obtain ⟨p, N, h1, h2, -⟩ := h
  obtain ⟨p', N', h1', h2', -⟩ := h'
  rw [h1] at h1'
  cases h1'
  have e := (h2 (max N N') (Nat.le_max_left ..)).symm.trans (h2' (max N N') (Nat.le_max_right ..))
  simp only [Except.ok.injEq, Prod.mk.injEq, Mem.mk.injEq, and_true] at e
  exact List.append_cancel_left e.2

/-- What a call leaves does not depend on what the devices answer: it has
no observable event (`callFun_input`). -/
theorem LeavesDead.withInput {name : String} {t : CType} {ts : List CType} {args : List Int} {w : Value} {m : Mem}
    {as : List Allocation} (I : List Event → Nat → Nat → Int) (h : LeavesDead ctx name t ts args w m as) :
    LeavesDead (ctx.withInput I) name t ts args w m as := by
  obtain ⟨p, N, h1, h2, h3⟩ := h
  exact ⟨p, N, h1, fun f hf => callFun_input I (h2 f hf) rfl, h3⟩

/-- The storage of a program is its storage whatever the devices answer
(§6.7.3p7). -/
theorem storeOk_input (I : List Event → Nat → Nat → Int) : StoreOk (ctx.withInput I) (callStore ctx) := by
  intro o m as h
  unfold callStore at h ⊢
  rw [show (ctx.withInput I).dm = ctx.dm from rfl]
  split
  · rename_i hc; rw [hc] at h; exact h
  · rename_i hc hv; rw [hc, hv] at h; cases h
  · rename_i name t ts args v hc hv
    rw [hc, hv] at h
    dsimp only at h
    split at h
    · rename_i he
      cases h
      have h1 := he.choose_spec.withInput I
      have he' : ∃ as, LeavesDead (ctx.withInput I) name t ts args (v.ret t) m as := ⟨_, h1⟩
      rw [dif_pos he', he'.choose_spec.unique h1]
    · cases h

theorem leave_dead {m : Mem} {as : List Allocation} (h : ∀ a ∈ as, a.live = false ∧ a.kind = .object) :
    leave m as = { m with allocs := m.allocs ++ as } := by
  have : as.map (fun a => ({ a with live := false, kind := .object } : Allocation)) = as := by
    conv => rhs; rw [← List.map_id as]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨h1, h2⟩ := h a ha
    cases a
    simp only at h1 h2
    subst h1 h2
    rfl
  unfold leave
  rw [this]

theorem leave_nil (m : Mem) : leave m [] = m := by simp [leave]

/-- What `callStore` says where it gives a storage: the call returns the
value of the operation, and leaves the memory that the semantics has after
it (`fpRun`). -/
theorem callStore_run {o : FOp} {m m' : Mem} {v : FVal} (h : fpRun ctx.dm (callStore ctx) o m = .ok (v, m')) :
    o.val ctx.dm = some v ∧
      match o.callOf ctx.dm with
      | none => m' = m
      | some (name, t, ts, args) => ∃ as, LeavesDead ctx name t ts args (v.ret t) m as ∧
          m' = { m with allocs := m.allocs ++ as } := by
  have hv := fpRun_val h
  refine ⟨hv, ?_⟩
  simp only [fpRun, hv, callStore] at h
  cases hc : o.callOf ctx.dm with
  | none =>
    simp only [hc] at h
    cases h
    exact leave_nil m
  | some c =>
    obtain ⟨name, t, ts, args⟩ := c
    simp only [hc] at h
    split at h
    · cases h
    · rename_i as hs
      cases h
      split at hs
      · rename_i he
        cases hs
        exact ⟨_, he.choose_spec, leave_dead fun a ha => by
          obtain ⟨-, -, -, -, h3⟩ := he.choose_spec
          exact ⟨(h3 a ha).1, (h3 a ha).2.1⟩⟩
      · cases hs

end safecc.Front.Sem
