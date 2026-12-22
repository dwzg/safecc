-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Float
import safecc.Front.Fp.Correct128

/-!
# The functions for floating-point arithmetic compute the operations

The meaning of an operation on floating types (`FOp.val`) against the
functions that the elaborator calls for it (`Elab.Fp.helpers`), from the
theorems about them (`Fp.fp_correct`, `Fp.fp_correct128`): the call for
an operation returns its value, and leaves the memory that the semantics
has after it (`fpRun`), for the storage that the program uses
(`callStore`). That storage is a definition, from the program: the
allocations that the call leaves behind.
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
  | .longDouble => Fp.ldTy

def FArith.name : FArith → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

def cmpName : DataModel.CmpOp → String
  | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge" | .eq => "eq" | .ne => "ne"

/-- Whether a conversion to the integer type `i` goes through `long long`
(`Elab.arithConv`). -/
def viaSigned (dm : DataModel) (i : IntKind) : Bool := dm.isSigned i || dm.width i < 64

/-- The call that the elaborator makes for an operation: the function, its
type, and the arguments, integers or encodings; `none` for negation in
`float` and `double`, which is an operator on the encoding, and for a
conversion of a type to itself, which is none. -/
def FOp.callOf (dm : DataModel) : FOp → Option (String × CType × List CType × List Int)
  | .arith op k a b => some (op.name ++ fSize k, fTy k, [fTy k, fTy k], [a, b])
  | .cmp op k a b => some (cmpName op ++ fSize k, .int .int, [fTy k, fTy k], [a, b])
  | .neg .longDouble a => some ("neg128", Fp.ldTy, [Fp.ldTy], [a])
  | .neg _ _ => none
  | .test k a | .toInt k .bool a => some ("nz" ++ fSize k, .int .int, [fTy k], [a])
  | .conv k k' a => if k = k' then none else some (fLetter k ++ "2" ++ fLetter k', fTy k', [fTy k], [a])
  | .ofInt i k x =>
    if dm.isSigned i then some ("i2" ++ fLetter k, fTy k, [.int .llong], [x])
    else some ("u2" ++ fLetter k, fTy k, [.int .ullong], [x])
  | .toInt k i a =>
    if viaSigned dm i then some (fLetter k ++ "2i", .int .llong, [fTy k], [a])
    else some (fLetter k ++ "2u", .int .ullong, [fTy k], [a])

/-- The value `r` that a call returns represents the value `v` of the
operation: an integer of any type is itself, before its conversion to the
type of the operation, and a value of floating type its encoding. -/
def FRep : Elab.Fp.Val → FVal → Prop
  | .int _ x, .int y => x = y
  | .int .uint x, .flt .float b => x = b
  | .int .ullong x, .flt .double b => x = b
  | .quad b, .flt .longDouble b' => b = b'
  | _, _ => False

/-- The operands of an operation are encodings of their type and integers
of theirs (§6.2.6.1p4). -/
def FOp.wf (dm : DataModel) : FOp → Prop
  | .arith _ k a b | .cmp _ k a b => a < 2 ^ (fmtOf k).width ∧ b < 2 ^ (fmtOf k).width
  | .neg k a | .test k a | .conv k _ a | .toInt k _ a => a < 2 ^ (fmtOf k).width
  | .ofInt i _ x => dm.inRange i x

theorem swap_lt (f : Ieee.Format) (hf : Fp.Shape f) (a b : Nat) :
    Ieee.lt f b a = (Ieee.cmp f a b == some .gt) := by
  rw [Fp.ord_gt hf]; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl

theorem swap_le (f : Ieee.Format) (hf : Fp.Shape f) (a b : Nat) :
    Ieee.le f b a = (Ieee.cmp f a b == some .gt || Ieee.cmp f a b == some .eq) := by
  rw [Fp.ord_ge hf]; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl

theorem fmtOf_shape : ∀ k, Fp.Shape (fmtOf k)
  | .float => Fp.fits32.shape
  | .double => Fp.fits64.shape
  | .longDouble => Fp.shape128

/-- The integer types whose values go through `long long`, and the others
(§6.3.1.3p1). -/
theorem inRange_via {dm : DataModel} (hd : dm = .lp64 ∨ dm = .ilp32) {i : IntKind} {x : Int}
    (h : dm.inRange i x) :
    (viaSigned dm i = true → -(2 ^ 63 : Int) ≤ x ∧ x < 2 ^ 63) ∧
    (viaSigned dm i = false → 0 ≤ x ∧ x < 2 ^ 64) ∧
    (dm.isSigned i = false → 0 ≤ x ∧ x < 2 ^ 64) ∧ (dm.isSigned i = true → viaSigned dm i = true) := by
  have key : (viaSigned dm i = true → -(2 ^ 63 : Int) ≤ dm.minValue i ∧ dm.maxValue i < 2 ^ 63) ∧
      (viaSigned dm i = false → 0 ≤ dm.minValue i ∧ dm.maxValue i < 2 ^ 64) ∧
      (dm.isSigned i = false → 0 ≤ dm.minValue i ∧ dm.maxValue i < 2 ^ 64) ∧
      (dm.isSigned i = true → viaSigned dm i = true) := by
    rcases hd with rfl | rfl <;> cases i <;> decide
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact ⟨fun h => ⟨Int.le_trans (k1 h).1 h1, Int.lt_of_le_of_lt h2 (k1 h).2⟩,
    fun h => ⟨Int.le_trans (k2 h).1 h1, Int.lt_of_le_of_lt h2 (k2 h).2⟩,
    fun h => ⟨Int.le_trans (k3 h).1 h1, Int.lt_of_le_of_lt h2 (k3 h).2⟩, k4⟩

/-- Where an operation has a value, the model of the function that is
called gives it (`Elab.Fp.eval`). -/
theorem callOf_eval {dm : DataModel} (hd : dm = .lp64 ∨ dm = .ilp32) {o : FOp} {v : FVal}
    (hv : o.val dm = some v) {name : String} {t : CType} {ts : List CType} {args : List Int}
    (hc : o.callOf dm = some (name, t, ts, args)) :
    ∃ r, Elab.Fp.eval name args = some r ∧ FRep r v := by
  cases o with
  | arith op k a b =>
    cases op <;> cases k <;> cases hc <;> cases hv <;> exact ⟨_, rfl, rfl⟩
  | cmp op k a b =>
    cases hv
    have h1 := swap_lt (fmtOf k) (fmtOf_shape k) a b
    have h2 := swap_le (fmtOf k) (fmtOf_shape k) a b
    cases op <;> cases k <;> cases hc <;>
      first
        | exact ⟨_, rfl, rfl⟩
        | exact ⟨_, rfl, congrArg (fun c : Bool => if c then (1 : Int) else 0) h1⟩
        | exact ⟨_, rfl, congrArg (fun c : Bool => if c then (1 : Int) else 0) h2⟩
  | neg k a => cases k <;> cases hc <;> cases hv <;> exact ⟨_, rfl, rfl⟩
  | test k a => cases k <;> cases hc <;> cases hv <;> exact ⟨_, rfl, rfl⟩
  | conv k k' a => cases k <;> cases k' <;> cases hc <;> cases hv <;> exact ⟨_, rfl, rfl⟩
  | ofInt i k x =>
    cases hv
    simp only [FOp.callOf] at hc
    split at hc <;> cases k <;> cases hc <;> exact ⟨_, rfl, rfl⟩
  | toInt k i a =>
    by_cases hb : i = .bool
    · subst hb; cases k <;> cases hc <;> cases hv <;> exact ⟨_, rfl, rfl⟩
    have hv' : (match Ieee.toInt (fmtOf k) a with
        | some x => if dm.inRange i x then some (.int x) else none
        | none => none) = some v := by
      cases i <;> first | exact absurd rfl hb | exact hv
    have hc' : (if viaSigned dm i then some (fLetter k ++ "2i", CType.int .llong, [fTy k], [(a : Int)])
        else some (fLetter k ++ "2u", .int .ullong, [fTy k], [(a : Int)])) = some (name, t, ts, args) := by
      cases i <;> first | exact absurd rfl hb | exact hc
    clear hv hc
    split at hv'
    rotate_left
    · cases hv'
    rename_i x hx
    split at hv'
    rotate_left
    · cases hv'
    rename_i hr
    cases hv'
    obtain ⟨r1, r2, -, -⟩ := inRange_via hd hr
    split at hc'
    · rename_i hs
      have := r1 hs
      cases k <;> cases hc' <;> refine ⟨.int .llong x, ?_, rfl⟩ <;>
        simp only [Elab.Fp.eval, Elab.Fp.evalInt, fLetter, fmtOf, Int.toNat_natCast] at hx ⊢ <;>
        simp [hx, this] <;> omega
    · rename_i hs
      have := r2 (by simpa using hs)
      cases k <;> cases hc' <;> refine ⟨.int .ullong x, ?_, rfl⟩ <;>
        simp only [Elab.Fp.eval, Elab.Fp.evalInt, fLetter, fmtOf, Int.toNat_natCast] at hx ⊢ <;>
        simp [hx, this] <;> omega

/-! ## The calls -/

variable {ctx : Ctx Stmt}

/-- A call of the function `name` in the memory `m` returns, with enough
fuel, and leaves the allocations `as` behind, dead. -/
def LeavesDead (ctx : Ctx Stmt) (name : String) (t : CType) (ts : List CType) (args : List Int) (m : Mem)
    (as : List Allocation) : Prop :=
  ∃ p r N, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some p ∧
    (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p) (List.zipWith Fp.argVal ts args) m =
      .ok (r, { m with allocs := m.allocs ++ as })) ∧
    ∀ a ∈ as, a.live = false ∧ a.kind = .object

open Classical in
/-- **The storage that a program uses** for the operations: for an
operation that is a call, the allocations that the call leaves behind, or
no room, if it does not return. -/
noncomputable def callStore (ctx : Ctx Stmt) : FpStore := fun o m =>
  match o.callOf ctx.dm with
  | none => some []
  | some (name, t, ts, args) =>
    if h : ∃ as, LeavesDead ctx name t ts args m as then some h.choose else none

theorem LeavesDead.unique {name : String} {t : CType} {ts : List CType} {args : List Int} {m : Mem}
    {as as' : List Allocation} (h : LeavesDead ctx name t ts args m as) (h' : LeavesDead ctx name t ts args m as') :
    as = as' := by
  obtain ⟨p, r, N, h1, h2, -⟩ := h
  obtain ⟨p', r', N', h1', h2', -⟩ := h'
  rw [h1] at h1'
  cases h1'
  have e := (h2 (max N N') (Nat.le_max_left ..)).symm.trans (h2' (max N N') (Nat.le_max_right ..))
  simp only [Except.ok.injEq, Prod.mk.injEq, Mem.mk.injEq, and_true] at e
  exact List.append_cancel_left e.2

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

theorem sigs_eval : ∀ x ∈ Fp.sigs, ∀ args,
    Elab.Fp.eval x.1 args = (Elab.Fp.evalInt x.1 args).map fun (k, v) => .int k v := by
  intro x hx args
  simp only [Fp.sigs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The function that is called has a signature of `Fp.sigs` or
`Fp.sigsQ`, and the arguments are in their types. -/
theorem callOf_sig {dm : DataModel} (hd : dm = .lp64 ∨ dm = .ilp32) {o : FOp} (hw : o.wf dm)
    {name : String} {t : CType} {ts : List CType} {args : List Int}
    (hc : o.callOf dm = some (name, t, ts, args)) :
    args.length = ts.length ∧ (∀ x ∈ ts.zip args, Fp.argOk dm x.1 x.2) ∧
      ((∃ k ks, (name, k, ks) ∈ Fp.sigs ∧ t = .int k ∧ ts = ks.map .int) ∨ (name, t, ts) ∈ Fp.sigsQ) := by
  have hdm : Fp.DmOk dm := by
    rcases hd with rfl | rfl
    · exact Fp.dmOk_lp64
    · exact Fp.dmOk_ilp32
  have hf : ∀ (k : FloatKind) (a : Nat), a < 2 ^ (fmtOf k).width → Fp.argOk dm (fTy k) a := by
    intro k a ha
    cases k with
    | float => exact (Fp.inRange_uint hdm a).2 ⟨by omega, by
        have : a < 2 ^ 32 := ha
        omega⟩
    | double => exact (Fp.inRange_ullong hdm a).2 ⟨by omega, by
        have : a < 2 ^ 64 := ha
        omega⟩
    | longDouble =>
      have : a < 2 ^ 128 := ha
      exact ⟨by omega, by omega⟩
  -- the signatures of the calls
  have sg : ∀ (n : String) (t : CType) (ts : List CType),
      ((Fp.sigs.any fun x => x.1 == n && CType.int x.2.1 == t && x.2.2.map CType.int == ts) ||
        Fp.sigsQ.contains (n, t, ts)) = true →
      (∃ k ks, (n, k, ks) ∈ Fp.sigs ∧ t = .int k ∧ ts = ks.map .int) ∨ (n, t, ts) ∈ Fp.sigsQ := by
    intro n t ts h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨⟨n', k, ks⟩, hx, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact .inl ⟨k, ks, hx, rfl, rfl⟩
    · exact .inr (by simpa using h)
  have one : ∀ {t : CType} {x : Int}, Fp.argOk dm t x → ∀ y ∈ [t].zip [x], Fp.argOk dm y.1 y.2 := by
    intro t x h y hy
    rw [List.mem_singleton.1 hy]; exact h
  have two : ∀ {t t' : CType} {x x' : Int}, Fp.argOk dm t x → Fp.argOk dm t' x' →
      ∀ y ∈ [t, t'].zip [x, x'], Fp.argOk dm y.1 y.2 := by
    intro t t' x x' h h' y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h
    · exact one h' y hy
  cases o with
  | arith op k a b =>
    cases hc
    exact ⟨rfl, two (hf k a hw.1) (hf k b hw.2), sg _ _ _ (by cases op <;> cases k <;> decide +kernel)⟩
  | cmp op k a b =>
    cases hc
    exact ⟨rfl, two (hf k a hw.1) (hf k b hw.2), sg _ _ _ (by cases op <;> cases k <;> decide +kernel)⟩
  | neg k a =>
    cases k <;> cases hc
    exact ⟨rfl, one (hf .longDouble a hw), sg _ _ _ (by decide +kernel)⟩
  | test k a =>
    cases hc
    exact ⟨rfl, one (hf k a hw), sg _ _ _ (by cases k <;> decide +kernel)⟩
  | conv k k' a =>
    simp only [FOp.callOf] at hc
    split at hc
    · cases hc
    · rename_i hne
      cases hc
      exact ⟨rfl, one (hf k a hw), sg _ _ _ (by
        cases k <;> cases k' <;> first | exact absurd rfl hne | decide +kernel)⟩
  | ofInt i k x =>
    obtain ⟨r1, -, r3, r4⟩ := inRange_via hd hw
    simp only [FOp.callOf] at hc
    split at hc <;> cases hc
    · rename_i hs
      have := r1 (r4 hs)
      exact ⟨rfl, one ((Fp.inRange_llong hdm x).2 (by unfold Fp.inI64; omega)), sg _ _ _ (by
        cases k <;> decide +kernel)⟩
    · rename_i hs
      have := r3 (by simpa using hs)
      exact ⟨rfl, one ((Fp.inRange_ullong hdm x).2 (by omega)), sg _ _ _ (by
        cases k <;> decide +kernel)⟩
  | toInt k i a =>
    by_cases hb : i = .bool
    · subst hb; cases hc
      exact ⟨rfl, one (hf k a hw), sg _ _ _ (by cases k <;> decide +kernel)⟩
    have hc' : (if viaSigned dm i then some (fLetter k ++ "2i", CType.int .llong, [fTy k], [(a : Int)])
        else some (fLetter k ++ "2u", .int .ullong, [fTy k], [(a : Int)])) = some (name, t, ts, args) := by
      cases i <;> first | exact absurd rfl hb | exact hc
    have hw' : a < 2 ^ (fmtOf k).width := hw
    split at hc' <;> cases hc' <;>
      exact ⟨rfl, one (hf k a hw'), sg _ _ _ (by cases k <;> decide +kernel)⟩

/-- **A call for an operation does what the semantics says**, for the
storage of the program. Let the program contain the functions `needed
used` and, if there is one, the structure of a `long double` (`LdOk`).
Let an operation on values of its types (`FOp.wf`) with the value `v` be
a call of a function among those used. Then the call, with enough fuel,
returns the representation of `v` and leaves the memory that the
semantics has after the operation; or there is no room, and the
semantics says so too. -/
theorem call_fpRun (hd : ctx.dm = .lp64 ∨ ctx.dm = .ilp32) (hL : Fp.LdOk ctx) {used : List String}
    (hl : ∀ fd ∈ Fp.needed used, Fp.Linked ctx fd.name fd) {o : FOp} {v : FVal} (hw : o.wf ctx.dm)
    (hv : o.val ctx.dm = some v) {name : String} {t : CType} {ts : List CType} {args : List Int}
    (hc : o.callOf ctx.dm = some (name, t, ts, args)) (hu : name ∈ used) :
    ∃ p, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some p ∧ ∀ m, Fp.Base ctx m → ∃ N,
      ((∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
          (List.zipWith Fp.argVal ts args) m = .error .outOfMemory) ∧
        fpRun ctx.dm (callStore ctx) o m = .error .noRoom) ∨
      ∃ r m', (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
          (List.zipWith Fp.argVal ts args) m = .ok (Fp.resVal r, m')) ∧ FRep r v ∧
        fpRun ctx.dm (callStore ctx) o m = .ok (v, m') ∧ Fp.After m m' := by
  have hdm : Fp.DmOk ctx.dm := by
    rcases hd with e | e <;> rw [e]
    · exact Fp.dmOk_lp64
    · exact Fp.dmOk_ilp32
  obtain ⟨r, hr, hrep⟩ := callOf_eval hd hv hc
  obtain ⟨h1, h2, h3⟩ := callOf_sig hd hw hc
  -- the call, by the theorems about the functions
  have key : ∃ p, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some p ∧ ∀ m, Fp.Base ctx m → ∃ N,
      (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith Fp.argVal ts args) m = .error .outOfMemory) ∨
      ∃ m', (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith Fp.argVal ts args) m = .ok (Fp.resVal r, m')) ∧ Fp.After m m' := by
    rcases h3 with ⟨k, ks, h3, rfl, rfl⟩ | h3
    · rw [sigs_eval _ h3] at hr
      obtain ⟨⟨k', x⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨ks', h4, -⟩ := Fp.evalInt_sig hx
      have hk : k' = k := by
        have : ∀ y ∈ Fp.sigs, ∀ z ∈ Fp.sigs, y.1 = z.1 → y.2.1 = z.2.1 := by decide +kernel
        exact this _ h4 _ h3 rfl
      subst hk
      have e : List.zipWith Fp.argVal (ks.map .int) args = List.zipWith Value.int ks args := by
        rw [List.zipWith_map_left]; rfl
      rw [e]
      exact Fp.fp_correct hdm hl hu h3 (by simpa using h1) (fun y hy => by
        refine h2 (.int y.1, y.2) ?_
        rw [List.zip_map_left]
        exact List.mem_map.2 ⟨y, hy, rfl⟩) hx
    · exact Fp.fp_correct128 hdm hL hl hu h3 h1 h2 hr
  obtain ⟨p, hp, hcall⟩ := key
  refine ⟨p, hp, fun m hb => ?_⟩
  obtain ⟨N, h | ⟨m', h, haf⟩⟩ := hcall m hb
  · refine ⟨N, .inl ⟨h, ?_⟩⟩
    have hn : ¬ ∃ as, LeavesDead ctx name t ts args m as := by
      rintro ⟨as, p', r', N', h1, h2, -⟩
      rw [hp] at h1
      cases h1
      have e := (h (max N N') (Nat.le_max_left ..)).symm.trans (h2 (max N N') (Nat.le_max_right ..))
      cases e
    simp only [fpRun, hv, callStore, hc, dite_eq_right hn]
  · refine ⟨N, .inr ⟨r, m', h, hrep, ?_, haf⟩⟩
    obtain ⟨dead, rfl, hdead⟩ := haf
    have hL : LeavesDead ctx name t ts args m dead :=
      ⟨p, _, N, hp, h, fun a ha => ⟨(hdead a ha).1, (hdead a ha).2.1⟩⟩
    have he : ∃ as, LeavesDead ctx name t ts args m as := ⟨dead, hL⟩
    have e : he.choose = dead := he.choose_spec.unique hL
    simp only [fpRun, hv, callStore, hc, dite_eq_left he, e]
    rw [leave_dead fun a ha => ⟨(hdead a ha).1, (hdead a ha).2.1⟩]

end safecc.Front.Sem
