-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPEffBase
import safecc.Front.Fp.Correct128
import safecc.Front.Fp.Checked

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
  | .ldc b => b < 2 ^ 128

theorem swap_lt (f : Ieee.Format) (hf : Fp.Shape f) (a b : Nat) :
    Ieee.lt f b a = (Ieee.cmp f a b == some .gt) := by
  rw [Fp.ord_gt hf]; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl

theorem swap_le (f : Ieee.Format) (hf : Fp.Shape f) (a b : Nat) :
    Ieee.le f b a = (Ieee.cmp f a b == some .gt || Ieee.cmp f a b == some .eq) := by
  rw [Fp.ord_ge hf]; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl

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

/-- The conversions whose function takes the limits of the integer type
(`FOp.callOf`, `limArgs`). -/
def FOp.limited : FOp → Prop
  | .toInt k i _ => k ≠ .longDouble ∧ i ≠ .bool
  | _ => False

/-- Where an operation has a value, the model of the function that is
called gives it (`Elab.Fp.eval`). -/
theorem callOf_eval {dm : DataModel} (hd : dm = .lp64 ∨ dm = .ilp32) {o : FOp} (hnl : ¬ o.limited) (hw : o.wf dm) {v : FVal}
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
    obtain rfl : k = .longDouble := Classical.byContradiction fun h => hnl ⟨h, hb⟩
    have hc' : (if viaSigned dm i then some ("q2i", CType.int .llong, [fTy .longDouble], [(a : Int)])
        else some ("q2u", .int .ullong, [fTy .longDouble], [(a : Int)])) = some (name, t, ts, args) := by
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
      cases hc'
      refine ⟨.int .llong x, ?_, rfl⟩
      · simp only [Elab.Fp.eval, Elab.Fp.evalInt, fLetter, fmtOf, Int.toNat_natCast] at hx ⊢
        simp [hx, this] <;> omega
    · rename_i hs
      have := r2 (by simpa using hs)
      cases hc'
      refine ⟨.int .ullong x, ?_, rfl⟩
      · simp only [Elab.Fp.eval, Elab.Fp.evalInt, fLetter, fmtOf, Int.toNat_natCast] at hx ⊢
        simp [hx, this] <;> omega
  | ldc b =>
    cases hc
    cases hv
    have hw : b < 2 ^ 128 := hw
    refine ⟨_, rfl, ?_⟩
    show ((b % 2 ^ 64 : Nat) : Int).toNat % 2 ^ 64 + 2 ^ 64 * (((b / 2 ^ 64 : Nat) : Int).toNat % 2 ^ 64) = b
    rw [Int.toNat_natCast, Int.toNat_natCast]
    omega

/-! ## The calls -/

variable {ctx : Ctx Stmt}

theorem sigs_eval : ∀ x ∈ Fp.sigs, ∀ args,
    Elab.Fp.eval x.1 args = (Elab.Fp.evalInt x.1 args).map fun (k, v) => .int k v := by
  intro x hx args
  simp only [Fp.sigs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The function that is called has a signature of `Fp.sigs` or
`Fp.sigsQ`, and the arguments are in their types. -/
theorem callOf_sig {dm : DataModel} (hd : dm = .lp64 ∨ dm = .ilp32) {o : FOp} (hnl : ¬ o.limited) (hw : o.wf dm)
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
    obtain rfl : k = .longDouble := Classical.byContradiction fun h => hnl ⟨h, hb⟩
    have hc' : (if viaSigned dm i then some ("q2i", CType.int .llong, [fTy .longDouble], [(a : Int)])
        else some ("q2u", .int .ullong, [fTy .longDouble], [(a : Int)])) = some (name, t, ts, args) := by
      cases i <;> first | exact absurd rfl hb | exact hc
    have hw' : a < 2 ^ (fmtOf .longDouble).width := hw
    split at hc' <;> cases hc' <;>
      exact ⟨rfl, one (hf .longDouble a hw'), sg _ _ _ (by decide +kernel)⟩
  | ldc b =>
    have hw : b < 2 ^ 128 := hw
    cases hc
    exact ⟨rfl, two ((Fp.inRange_ullong hdm _).2 (by omega)) ((Fp.inRange_ullong hdm _).2 (by omega)),
      sg _ _ _ (by decide +kernel)⟩

theorem fTy_ld : fTy .longDouble = Fp.ldTy := rfl

theorem fArg_eq : ∀ {t : CType} {x : Int}, fArg t x = Fp.argVal t x
  | .int _, _ | .void, _ | .float _, _ | .pointer .., _ | .array .., _ | .function .., _ | .composite .., _ => rfl

theorem fArg_zip (ts : List CType) (args : List Int) : List.zipWith fArg ts args = List.zipWith Fp.argVal ts args := by
  rw [show fArg = Fp.argVal from funext fun t => funext fun x => fArg_eq]

/-- The value that the call returns (`FRep`), as the semantics has it. -/
theorem ret_eq {dm : DataModel} {o : FOp} (hnl : ¬ o.limited) {v : FVal} {r : Elab.Fp.Val} {name : String} {t : CType} {ts : List CType}
    {args : List Int} (hc : o.callOf dm = some (name, t, ts, args)) (hv : o.val dm = some v)
    (hr : Elab.Fp.eval name args = some r) (h : FRep r v) : Fp.resVal r = v.ret t := by
  cases o with
  | arith op k a b => cases op <;> cases k <;> cases hc <;> cases hv <;> cases hr <;> rfl
  | cmp op k a b =>
    cases op <;> cases k <;> cases hc <;> cases hv <;> cases hr <;> exact congrArg (Value.int .int) h
  | neg k a => cases k <;> cases hc <;> cases hv <;> cases hr <;> rfl
  | test k a => cases k <;> cases hc <;> cases hv <;> cases hr <;> exact congrArg (Value.int .int) h
  | conv k k' a => cases k <;> cases k' <;> cases hc <;> cases hv <;> cases hr <;> rfl
  | ofInt i k x =>
    simp only [FOp.callOf] at hc
    split at hc <;> cases k <;> cases hc <;> cases hv <;> cases hr <;> rfl
  | toInt k i a =>
    by_cases hb : i = .bool
    · subst hb
      cases k <;> cases hc <;> cases hv <;> cases hr <;> exact congrArg (Value.int .int) h
    obtain rfl : k = .longDouble := Classical.byContradiction fun h => hnl ⟨h, hb⟩
    have hc' : (if viaSigned dm i then some ("q2i", CType.int .llong, [fTy .longDouble], [(a : Int)])
        else some ("q2u", .int .ullong, [fTy .longDouble], [(a : Int)])) = some (name, t, ts, args) := by
      cases i <;> first | exact absurd rfl hb | exact hc
    have hv' : ∃ y, v = .int y := by
      have hv' : (match Ieee.toInt (fmtOf .longDouble) a with
          | some x => if dm.inRange i x then some (.int x) else none
          | none => none) = some v := by
        cases i <;> first | exact absurd rfl hb | exact hv
      split at hv'
      · split at hv' <;> cases hv'; exact ⟨_, rfl⟩
      · cases hv'
    obtain ⟨y, rfl⟩ := hv'
    split at hc' <;> cases hc'
    · simp only [Elab.Fp.eval] at hr
      obtain ⟨z, -, h1⟩ := Option.bind_eq_some_iff.1 hr
      split at h1 <;> cases h1; exact congrArg (Value.int .llong) h
    · simp only [Elab.Fp.eval] at hr
      obtain ⟨z, -, h1⟩ := Option.bind_eq_some_iff.1 hr
      split at h1 <;> cases h1; exact congrArg (Value.int .ullong) h
  | ldc b =>
    cases hc
    cases hv
    cases hr
    exact congrArg (fun n => Fp.ldVal n) h

/-- What the semantics says of an operation whose call is known. -/
theorem fpRun_of_call (hd : ctx.dm = .lp64 ∨ ctx.dm = .ilp32) {o : FOp} {v : FVal} (hv : o.val ctx.dm = some v)
    {name : String} {t : CType} {ts : List CType} {args : List Int} (hc : o.callOf ctx.dm = some (name, t, ts, args))
    {p : Pointer} (hp : ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some p) {r : Elab.Fp.Val}
    (hret : Fp.resVal r = v.ret t) (hrep : FRep r v) {m : Mem} {N : Nat}
    (h : (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith Fp.argVal ts args) m = .error .outOfMemory) ∨
      ∃ m', (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith Fp.argVal ts args) m = .ok (Fp.resVal r, m')) ∧ Fp.After m m') :
    ((∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith Fp.argVal ts args) m = .error .outOfMemory) ∧
      fpRun ctx.dm (callStore ctx) o m = .error .noRoom) ∨
    ∃ r m', (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith Fp.argVal ts args) m = .ok (Fp.resVal r, m')) ∧ FRep r v ∧
      fpRun ctx.dm (callStore ctx) o m = .ok (v, m') ∧ Fp.After m m' := by
  rcases h with h | ⟨m', h, haf⟩
  · refine .inl ⟨h, ?_⟩
    have hn : ¬ ∃ as, LeavesDead ctx name t ts args (v.ret t) m as := by
      rintro ⟨as, p', N', h1, h2, -⟩
      rw [show ctx.funPtrs.lookup (Elab.Fp.pre ++ name) = some p from hp] at h1
      cases h1
      have e := h2 (max N N') (Nat.le_max_right ..)
      rw [fArg_zip, h (max N N') (Nat.le_max_left ..)] at e
      cases e
    simp only [fpRun, hv, callStore, hc, dite_eq_right hn]
  · refine .inr ⟨r, m', h, hrep, ?_, haf⟩
    obtain ⟨dead, rfl, hdead⟩ := haf
    have hb16 : (16 : Int) ≤ ctx.dm.maxValue (Front.ptrKind ctx.dm) := by
      rcases hd with e | e <;> rw [e] <;> decide
    have hL : LeavesDead ctx name t ts args (v.ret t) m dead :=
      ⟨p, N, hp, fun f hf => by rw [fArg_zip, ← hret]; exact h f hf, fun a ha => by
        obtain ⟨g1, g2, ⟨g3, g4⟩, g5⟩ := hdead a ha
        exact ⟨g1, g2, by omega, g4, g5⟩⟩
    have he : ∃ as, LeavesDead ctx name t ts args (v.ret t) m as := ⟨dead, hL⟩
    have e : he.choose = dead := he.choose_spec.unique hL
    simp only [fpRun, hv, callStore, hc, dite_eq_left he, e]
    rw [leave_dead fun a ha => ⟨(hdead a ha).1, (hdead a ha).2.1⟩]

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
  by_cases hnl : o.limited
  · -- a conversion with the limits of the type
    cases o with
    | toInt k i a =>
      obtain ⟨hk, hb⟩ := hnl
      have hv' : (match Ieee.toInt (fmtOf k) a with
          | some x => if ctx.dm.inRange i x then some (.int x) else none
          | none => none) = some v := by
        cases i <;> first | exact absurd rfl hb | exact hv
      split at hv'
      rotate_left
      · cases hv'
      rename_i x hx
      split at hv'
      rotate_left
      · cases hv'
      rename_i hr
      cases hv'
      have hfk : k = .float ∨ k = .double := by cases k <;> simp_all
      have hkw : 1 ≤ ctx.dm.width i ∧ ctx.dm.width i ≤ 64 := by
        rcases hd with e | e <;> rw [e] <;> cases i <;> decide
      have hn : name = Fp.ckName ctx.dm k i ∧ t = .int (Fp.viaKind ctx.dm i) ∧
          ts = [.int (Fp.encKind k), .int (Fp.encKind k), .int (Fp.encKind k)] ∧ args = limArgs ctx.dm k i a := by
        have hc' : (if viaSigned ctx.dm i then
              some (fLetter k ++ "2ic", CType.int .llong, [fTy k, fTy k, fTy k], limArgs ctx.dm k i a)
            else some (fLetter k ++ "2uc", .int .ullong, [fTy k, fTy k, fTy k], limArgs ctx.dm k i a)) =
              some (name, t, ts, args) := by
          rcases hfk with rfl | rfl <;> cases i <;> first | exact absurd rfl hb | exact hc
        unfold Fp.ckName Fp.viaKind
        unfold viaSigned at hc'
        split at hc' <;> rename_i hvi <;> cases hc' <;> rcases hfk with rfl | rfl <;> simp only [hvi] <;>
          first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl, trivial⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hn
      obtain ⟨p, hp, hcall⟩ := Fp.fp_checked hdm hl hfk hkw hu (a := a) (by rcases hfk with rfl | rfl <;> exact hw)
      refine ⟨p, hp, fun m hb => ?_⟩
      have hz : List.zipWith Fp.argVal [CType.int (Fp.encKind k), .int (Fp.encKind k), .int (Fp.encKind k)]
          (limArgs ctx.dm k i a) = [.int (Fp.encKind k) a,
            .int (Fp.encKind k) (Elab.Fp.limPos (Elab.Fp.format k) (ctx.dm.isSigned i) (ctx.dm.width i)),
            .int (Fp.encKind k) (Elab.Fp.limNeg (Elab.Fp.format k) (ctx.dm.isSigned i) (ctx.dm.width i))] := by
        rcases hfk with rfl | rfl <;> rfl
      have hx' : Ieee.toInt (Elab.Fp.format k) a = some x := by rcases hfk with rfl | rfl <;> exact hx
      obtain ⟨N, h | ⟨x', m', h1, -, h2, h3⟩ | ⟨h, -⟩⟩ := hcall m hb
      · exact ⟨N, fpRun_of_call hd hv hc hp (r := .int (Fp.viaKind ctx.dm i) x) rfl rfl (.inl (by rw [hz]; exact h))⟩
      · rw [hx'] at h1
        cases h1
        exact ⟨N, fpRun_of_call hd hv hc hp (r := .int (Fp.viaKind ctx.dm i) x) rfl rfl
          (.inr ⟨m', by rw [hz]; exact h2, h3⟩)⟩
      · exact absurd ⟨x, hx', hr⟩ h
    | _ => exact hnl.elim
  obtain ⟨r, hr, hrep⟩ := callOf_eval hd hnl hw hv hc
  obtain ⟨h1, h2, h3⟩ := callOf_sig hd hnl hw hc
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
  obtain ⟨N, h⟩ := hcall m hb
  exact ⟨N, fpRun_of_call hd hv hc hp (ret_eq hnl hc hv hr hrep) hrep h⟩

end safecc.Front.Sem
