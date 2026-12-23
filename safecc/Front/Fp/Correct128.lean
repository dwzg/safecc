-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Correct
import safecc.Front.Fp.Wrap128

/-!
# The functions for `long double` are correct

As `safecc.Front.Fp.Correct`, for the functions of `Elab.Fp.eval` that
take or return a `long double` (binary128): in a program that contains
the functions it needs and the structure `struct .ld` (`Elab.Fp.ldDef`),
each returns what the model of IEC 60559 says, on all arguments
(`fp_correct128`). A value of type `long double` is the structure of the
16 bytes of its encoding, the lowest first (`ldVal`; RISC-V ELF psABI):
the low half of the encoding in the first member, and the high half in
the second.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

variable {ctx : Ctx Stmt}

/-- The functions for `long double` that elaborated code calls: the types
of the result and of the parameters. -/
def sigsQ : List (String × CType × List CType) := [
  ("mk128", ldTy, [.int .ullong, .int .ullong]),
  ("lo128", .int .ullong, [ldTy]),
  ("hi128", .int .ullong, [ldTy]),
  ("neg128", ldTy, [ldTy]),
  ("add128", ldTy, [ldTy, ldTy]),
  ("sub128", ldTy, [ldTy, ldTy]),
  ("mul128", ldTy, [ldTy, ldTy]),
  ("div128", ldTy, [ldTy, ldTy]),
  ("radd128", ldTy, [ldTy, ldTy]),
  ("rsub128", ldTy, [ldTy, ldTy]),
  ("rmul128", ldTy, [ldTy, ldTy]),
  ("rdiv128", ldTy, [ldTy, ldTy]),
  ("eq128", .int .int, [ldTy, ldTy]),
  ("ne128", .int .int, [ldTy, ldTy]),
  ("lt128", .int .int, [ldTy, ldTy]),
  ("le128", .int .int, [ldTy, ldTy]),
  ("gt128", .int .int, [ldTy, ldTy]),
  ("ge128", .int .int, [ldTy, ldTy]),
  ("nz128", .int .int, [ldTy]),
  ("f2q", ldTy, [.int .uint]),
  ("d2q", ldTy, [.int .ullong]),
  ("q2f", .int .uint, [ldTy]),
  ("q2d", .int .ullong, [ldTy]),
  ("q2i", .int .llong, [ldTy]),
  ("q2u", .int .ullong, [ldTy]),
  ("i2q", ldTy, [.int .llong]),
  ("u2q", ldTy, [.int .ullong])]

/-! ## The calls between them -/

section calls

variable {N : List FunDef} (C : Has ctx N) (hL : LdOk ctx)
include C

theorem Has.shlq_calls (h : Core.shlq ∈ N) : CallsE ctx "__safecc_fp_shlq" shlqS :=
  (shlq_ok (F := .of [] []) (Fns.of_sep (by simp))).calls (Fns.of_ok (by simp) (by simp)) C.dm (C.linked _ h)

theorem Has.shrq_calls (h : Core.shrq ∈ N) : CallsE ctx "__safecc_fp_shrq" shrqS :=
  (shrq_ok (F := .of [] []) (Fns.of_sep (by simp))).calls (Fns.of_ok (by simp) (by simp)) C.dm (C.linked _ h)

theorem Has.mulw_calls (h : Core.mulw ∈ N) : CallsE ctx "__safecc_fp_mulw" mulwS :=
  (mulw_ok (F := .of [] []) (Fns.of_sep (by simp))).calls (Fns.of_ok (by simp) (by simp)) C.dm (C.linked _ h)

theorem Has.lenq_calls (h : Core.lenq ∈ N) : CallsP ctx "__safecc_fp_lenq" lenqS := by
  have h1 := C.len_calls (C.closed _ h _ (by mem) (by decide))
  exact (lenq_ok (F := .of [("__safecc_fp_len", lenS)] []) (Fns.of_sep (by simp)) rfl).calls
    (Fns.of_ok (by simpa using h1) (by simp)) C.dm (C.linked _ h)

include hL

theorem Has.mk128_calls (h : Core.mk128 ∈ N) : CallsP ctx "__safecc_fp_mk128" mkS :=
  mk_calls C.dm hL (C.linked _ h)
theorem Has.lo128_calls (h : Core.lo128 ∈ N) : CallsP ctx "__safecc_fp_lo128" loS :=
  lo_calls C.dm hL (C.linked _ h)
theorem Has.hi128_calls (h : Core.hi128 ∈ N) : CallsP ctx "__safecc_fp_hi128" hiS :=
  hi_calls C.dm hL (C.linked _ h)

theorem Has.unpackq_calls (h : Core.unpackq ∈ N) : CallsE ctx "__safecc_fp_unpackq" unpackqS := by
  have h1 := C.lo128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.hi128_calls hL (C.closed _ h _ (by mem) (by decide))
  exact (unpackq_ok (F := .of [("__safecc_fp_lo128", loS), ("__safecc_fp_hi128", hiS)] [])
    (Fns.of_sep (by simp)) rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2⟩) (by simp)) C.dm (C.linked _ h) (.inr hL)

theorem Has.roundq_calls (h : Core.roundq ∈ N) : CallsP ctx "__safecc_fp_roundq" roundqS := by
  have h1 := C.mk128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.lenq_calls (C.closed _ h _ (by mem) (by decide))
  have h3 := C.shlq_calls (C.closed _ h _ (by mem) (by decide))
  have h4 := C.shrq_calls (C.closed _ h _ (by mem) (by decide))
  exact (roundq_ok (F := .of [("__safecc_fp_mk128", mkS), ("__safecc_fp_lenq", lenqS)]
    [("__safecc_fp_shlq", shlqS), ("__safecc_fp_shrq", shrqS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2⟩) (by simpa using ⟨h3, h4⟩)) C.dm (C.linked _ h) (.inr hL)

theorem Has.neg128_calls (h : Core.neg128 ∈ N) : CallsP ctx "__safecc_fp_neg128" negqS := by
  have h1 := C.mk128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.lo128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.hi128_calls hL (C.closed _ h _ (by mem) (by decide))
  exact (neg128_ok (F := .of [("__safecc_fp_mk128", mkS), ("__safecc_fp_lo128", loS),
    ("__safecc_fp_hi128", hiS)] []) (Fns.of_sep (by simp)) rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2, h3⟩) (by simp)) C.dm (C.linked _ h) (.inr hL)

theorem Has.add128_calls (h : Core.add128 ∈ N) : CallsP ctx "__safecc_fp_add128" addqS := by
  have h1 := C.mk128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.roundq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.unpackq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h4 := C.shlq_calls (C.closed _ h _ (by mem) (by decide))
  have h5 := C.shrq_calls (C.closed _ h _ (by mem) (by decide))
  exact (add128_ok (F := .of [("__safecc_fp_mk128", mkS), ("__safecc_fp_roundq", roundqS)]
    [("__safecc_fp_unpackq", unpackqS), ("__safecc_fp_shlq", shlqS), ("__safecc_fp_shrq", shrqS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2⟩) (by simpa using ⟨h3, h4, h5⟩)) C.dm (C.linked _ h) (.inr hL)

theorem Has.mul128_calls (h : Core.mul128 ∈ N) : CallsP ctx "__safecc_fp_mul128" mulqS := by
  have h1 := C.mk128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.roundq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.unpackq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h4 := C.mulw_calls (C.closed _ h _ (by mem) (by decide))
  have h5 := C.lenq_calls (C.closed _ h _ (by mem) (by decide))
  exact (mul128_ok (F := .of [("__safecc_fp_mk128", mkS), ("__safecc_fp_roundq", roundqS),
    ("__safecc_fp_lenq", lenqS)] [("__safecc_fp_unpackq", unpackqS), ("__safecc_fp_mulw", mulwS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2, h5⟩) (by simpa using ⟨h3, h4⟩)) C.dm (C.linked _ h) (.inr hL)

theorem Has.div128_calls (h : Core.div128 ∈ N) : CallsP ctx "__safecc_fp_div128" divqS := by
  have h1 := C.mk128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.roundq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.unpackq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h4 := C.shlq_calls (C.closed _ h _ (by mem) (by decide))
  have h5 := C.lenq_calls (C.closed _ h _ (by mem) (by decide))
  exact (div128_ok (F := .of [("__safecc_fp_mk128", mkS), ("__safecc_fp_roundq", roundqS),
    ("__safecc_fp_lenq", lenqS)] [("__safecc_fp_unpackq", unpackqS), ("__safecc_fp_shlq", shlqS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2, h5⟩) (by simpa using ⟨h3, h4⟩)) C.dm (C.linked _ h) (.inr hL)

theorem Has.cmp128_calls (h : Core.cmp128 ∈ N) : CallsP ctx "__safecc_fp_cmp128" cmpqS := by
  have h2 := C.lo128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.hi128_calls hL (C.closed _ h _ (by mem) (by decide))
  exact (cmp128_ok (F := .of [("__safecc_fp_lo128", loS), ("__safecc_fp_hi128", hiS)] [])
    (Fns.of_sep (by simp)) rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h2, h3⟩) (by simp)) C.dm (C.linked _ h) (.inr hL)

theorem Has.nz128_calls (h : Core.nz128 ∈ N) : CallsP ctx "__safecc_fp_nz128"
    (unQ (fun x => .i32 (if Ieee.nonzero Ieee.binary128 x then 1 else 0)) (.int .int)) := by
  have h2 := C.lo128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.hi128_calls hL (C.closed _ h _ (by mem) (by decide))
  exact (nz128_ok (F := .of [("__safecc_fp_lo128", loS), ("__safecc_fp_hi128", hiS)] [])
    (Fns.of_sep (by simp)) rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h2, h3⟩) (by simp)) C.dm (C.linked _ h) (.inr hL)

theorem Has.sub128_calls (h : Core.sub128 ∈ N) : CallsP ctx "__safecc_fp_sub128"
    (binQ (fun x y => ldV (Ieee.sub Ieee.binary128 x y)) ldTy) := by
  have h2 := C.add128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.neg128_calls hL (C.closed _ h _ (by mem) (by decide))
  exact (sub128_ok (F := .of [("__safecc_fp_add128", addqS), ("__safecc_fp_neg128", negqS)] [])
    (Fns.of_sep (by simp)) rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h2, h3⟩) (by simp)) C.dm (C.linked _ h) (.inr hL)

theorem Has.widen_calls (h : Core.widen ∈ N) : CallsP ctx "__safecc_fp_widen" widenS := by
  have h1 := C.mk128_calls hL (C.closed _ h _ (by mem) (by decide))
  have h2 := C.roundq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h3 := C.unpack_calls (C.closed _ h _ (by mem) (by decide))
  exact (widen_ok (F := .of [("__safecc_fp_mk128", mkS), ("__safecc_fp_roundq", roundqS)]
    [("__safecc_fp_unpack", unpackS)]) (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2⟩) (by simpa using h3)) C.dm (C.linked _ h)

theorem Has.narrow_calls (h : Core.narrow ∈ N) : CallsP ctx "__safecc_fp_narrow" narrowS := by
  have h1 := C.len_calls (C.closed _ h _ (by mem) (by decide))
  have h2 := C.round_calls (C.closed _ h _ (by mem) (by decide))
  have h3 := C.unpackq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h4 := C.shrq_calls (C.closed _ h _ (by mem) (by decide))
  exact (narrow_ok (F := .of [("__safecc_fp_len", lenS), ("__safecc_fp_round", roundS)]
    [("__safecc_fp_unpackq", unpackqS), ("__safecc_fp_shrq", shrqS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h2⟩) (by simpa using ⟨h3, h4⟩)) C.dm (C.linked _ h) (.inr hL)

theorem Has.q2u_calls (h : Core.q2u ∈ N) : CallsP ctx "__safecc_fp_q2u" q2uS := by
  have h3 := C.unpackq_calls hL (C.closed _ h _ (by mem) (by decide))
  have h4 := C.shrq_calls (C.closed _ h _ (by mem) (by decide))
  exact (q2u_ok (F := .of [] [("__safecc_fp_unpackq", unpackqS), ("__safecc_fp_shrq", shrqS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl).calls
    (Fns.of_ok (by simp) (by simpa using ⟨h3, h4⟩)) C.dm (C.linked _ h) (.inr hL)

end calls

/-! ## Values -/

/-- The value of type `long double` with the encoding `x`: the structure
with the 16 bytes of `x`, the lowest first. -/
def ldVal (x : Nat) : Value := .agg (Mem.encodeInt 16 x)

/-- The integer `v` as an argument of the type `t`: for `long double` it
is the encoding. -/
def argVal : CType → Int → Value
  | .int k, v => .int k v
  | _, v => ldVal v.toNat

/-- Whether `v` is an argument of the type `t`. -/
def argOk (dm : DataModel) : CType → Int → Prop
  | .int k, v => dm.inRange k v
  | _, v => 0 ≤ v ∧ v < 2 ^ 128

/-- The value of the model as a value of the core language. -/
def resVal : Elab.Fp.Val → Value
  | .int k v => .int k v
  | .quad b => ldVal b

theorem leBytes_add (a b v : Nat) : Mem.leBytes (a + b) v = Mem.leBytes a v ++ Mem.leBytes b (v / 256 ^ a) := by
  induction a generalizing v with
  | zero => simp [Mem.leBytes]
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [Mem.leBytes, ih, List.cons_append]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

theorem leBytes_mod (a v : Nat) : Mem.leBytes a (v % 256 ^ a) = Mem.leBytes a v := by
  induction a generalizing v with
  | zero => rfl
  | succ a ih =>
    simp only [Mem.leBytes]
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

/-- The two halves of an encoding, one after the other, are its bytes. -/
theorem conc_ldV (ρ : List Pointer) (x : Nat) : conc ρ (ldV x) = ldVal x := by
  have h (n x : Nat) : Mem.encodeInt n x = (Mem.leBytes n x).map (MemByte.byte · .empty) := by
    unfold Mem.encodeInt
    have e : ((x : Int) % (2 : Int) ^ (8 * n)).toNat = x % 256 ^ n := by
      have : (2 : Int) ^ (8 * n) = ((256 ^ n : Nat) : Int) := by
        rw [Int.pow_mul, Int.natCast_pow]; rfl
      rw [this, ← Int.natCast_emod, Int.toNat_natCast]
    rw [e, leBytes_mod]
  show Value.agg (Mem.encodeInt 8 (x % 2 ^ 64 : Nat) ++ Mem.encodeInt 8 (x / 2 ^ 64 : Nat)) = ldVal x
  unfold ldVal
  rw [h, h, h, ← List.map_append, show (2 : Nat) ^ 64 = 256 ^ 8 from rfl, leBytes_mod, ← leBytes_add]

/-- The integer `v` as an argument of the type `t`. -/
def toQ : CType → Int → V
  | .int k, v => toV k v
  | _, v => ldV v.toNat

/-- The arguments of the type `t` are values. -/
theorem toQ_conc (hd : DmOk ctx.dm) {t : CType}
    (ht : t = .int .uint ∨ t = .int .ullong ∨ t = .int .llong ∨ t = ldTy) {v : Int} (h : argOk ctx.dm t v) :
    conc [] (toQ t v) = argVal t v ∧ (toQ t v).good 0 := by
  rcases ht with rfl | rfl | rfl | rfl
  · have := (inRange_uint hd v).1 h
    exact ⟨by simp [toQ, argVal, toV, conc, Int.toNat_of_nonneg this.1], by
      simp only [toQ, toV, V.good]; omega⟩
  · have := (inRange_ullong hd v).1 h
    exact ⟨by simp [toQ, argVal, toV, conc, Int.toNat_of_nonneg this.1], by
      simp only [toQ, toV, V.good]; omega⟩
  · exact ⟨rfl, (inRange_llong hd v).1 h⟩
  · refine ⟨conc_ldV [] _, ?_⟩
    have h : 0 ≤ v ∧ v < 2 ^ 128 := h
    exact ⟨word_lo _, word_hi (by omega)⟩

theorem argsQ_conc (hd : DmOk ctx.dm) : ∀ (ts : List CType) (args : List Int), args.length = ts.length →
    (∀ t ∈ ts, t = .int .uint ∨ t = .int .ullong ∨ t = .int .llong ∨ t = ldTy) →
    (∀ x ∈ ts.zip args, argOk ctx.dm x.1 x.2) →
    (List.zipWith toQ ts args).map (conc []) = List.zipWith argVal ts args ∧
    ∀ v ∈ List.zipWith toQ ts args, v.good 0
  | [], [], _, _, _ => ⟨rfl, by simp⟩
  | t :: ts, a :: args, hl, hk, hr => by
    obtain ⟨h1, h2⟩ := argsQ_conc hd ts args (by simpa using hl)
      (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) (fun x hx => hr x (by simp [hx]))
    obtain ⟨k1, k2⟩ := toQ_conc hd (hk t List.mem_cons_self) (hr (t, a) (by simp))
    refine ⟨by simp [k1, h1], ?_⟩
    intro v hv
    simp only [List.zipWith_cons_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact k2
    · exact h2 v hv
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

theorem sigsQ_kinds : ∀ x ∈ sigsQ, ∀ t ∈ x.2.2,
    t = .int .uint ∨ t = .int .ullong ∨ t = .int .llong ∨ t = ldTy := by decide

/-! ## Each function, as the model says -/

/-- The specification `s` of a function says what `Elab.Fp.eval` does. -/
def Models (dm : DataModel) (s : PFn) (name : String) (t : CType) (ts : List CType) : Prop :=
  s.ty = .function t ts false ∧ ∀ args : List Int, args.length = ts.length →
    (∀ x ∈ ts.zip args, argOk dm x.1 x.2) → ∀ r, Elab.Fp.eval name args = some r →
    s.pre (List.zipWith toQ ts args) ∧ conc [] (s.val (List.zipWith toQ ts args)) = resVal r

theorem ld_words {v : Int} (h : 0 ≤ v ∧ v < 2 ^ 128) :
    v.toNat % 2 ^ 64 < 2 ^ 64 ∧ v.toNat / 2 ^ 64 < 2 ^ 64 :=
  ⟨word_lo _, word_hi (by omega)⟩

theorem binQ_models {dm : DataModel} {r : Nat → Nat → V} {t : CType} {name : String}
    (h : ∀ (a b : Int) v, Elab.Fp.eval name [a, b] = some v → conc [] (r a.toNat b.toNat) = resVal v) :
    Models dm (binQ r t) name t [ldTy, ldTy] := by
  refine ⟨rfl, fun args hl hr v hv => ?_⟩
  match args, hl with
  | [a, b], _ =>
    have ha : 0 ≤ a ∧ a < 2 ^ 128 := hr (ldTy, a) (by simp)
    have hb : 0 ≤ b ∧ b < 2 ^ 128 := hr (ldTy, b) (by simp)
    refine ⟨⟨ld_words ha, ld_words hb⟩, ?_⟩
    have e : (binQ r t).val (List.zipWith toQ [ldTy, ldTy] [a, b]) = r a.toNat b.toNat := by
      show r (ldN _ _) (ldN _ _) = _
      rw [ldN_words, ldN_words]
    rw [e]; exact h a b v hv

theorem unQ_models {dm : DataModel} {r : Nat → V} {t : CType} {name : String}
    (h : ∀ (a : Int) v, Elab.Fp.eval name [a] = some v → conc [] (r a.toNat) = resVal v) :
    Models dm (unQ r t) name t [ldTy] := by
  refine ⟨rfl, fun args hl hr v hv => ?_⟩
  match args, hl with
  | [a], _ =>
    have ha : 0 ≤ a ∧ a < 2 ^ 128 := hr (ldTy, a) (by simp)
    refine ⟨ld_words ha, ?_⟩
    have e : (unQ r t).val (List.zipWith toQ [ldTy] [a]) = r a.toNat := by
      show r (ldN _ _) = _
      rw [ldN_words]
    rw [e]; exact h a v hv

theorem ofS_models {dm : DataModel} (hd : DmOk dm) {k : IntKind} {r : Int → Nat} {name : String}
    (hk : k = .uint ∨ k = .ullong ∨ k = .llong)
    (h : ∀ (a : Int) v, Elab.Fp.eval name [a] = some v → ldVal (r a) = resVal v) :
    Models dm (ofS k r) name ldTy [.int k] := by
  refine ⟨rfl, fun args hl hr v hv => ?_⟩
  match args, hl with
  | [a], _ =>
    have ha : dm.inRange k a := hr (.int k, a) (by simp)
    have key : (toV k a).good 0 ∧ (toV k a).val = a := by
      rcases hk with rfl | rfl | rfl
      · have := (inRange_uint hd a).1 ha
        exact ⟨by simp only [toV, V.good]; omega, by simp only [toV, V.val]; omega⟩
      · have := (inRange_ullong hd a).1 ha
        exact ⟨by simp only [toV, V.good]; omega, by simp only [toV, V.val]; omega⟩
      · exact ⟨(inRange_llong hd a).1 ha, rfl⟩
    refine ⟨⟨a, rfl, key.1⟩, ?_⟩
    show conc [] (ldV (r (toV k a).val)) = _
    rw [conc_ldV, key.2]; exact h a v hv

/-! ## The theorem -/

theorem sigsQ_calls (hd : DmOk ctx.dm) (hL : LdOk ctx) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {name : String} {t : CType} {ts : List CType}
    (hs : (name, t, ts) ∈ sigsQ) (hu : name ∈ used) :
    ∃ s, CallsP ctx ("__safecc_fp_" ++ name) s ∧ Models ctx.dm s name t ts := by
  have C : Has ctx (needed used) := ⟨hd, hl, fun f hf h hh hc => needs_closed _ _ funs_ordered f hf h hh hc⟩
  have M : ∀ (fd : FunDef), fd ∈ Core.funs → fd.name = "__safecc_fp_" ++ name → fd ∈ needed used :=
    fun fd hfd he => needs_mem _ _ _ hfd (by rw [he]; exact List.mem_map_of_mem hu)
  -- a function that calls one other
  have H : ∀ (fd : FunDef) {g : Ident} {s w : PFn}, fd ∈ needed used → fd.name = "__safecc_fp_" ++ name →
      fd.ret ≠ .void → CallsP ctx g s → (∀ {F : Fns}, F.Sep → F.p g = some s → POk F fd w) →
      CallsP ctx ("__safecc_fp_" ++ name) w := by
    intro fd g s w hm he hv h hw
    obtain ⟨F, h1, h2⟩ := one h hw
    rw [← he]
    exact h2.calls h1 hd (hl _ hm) (.inr hL) hv
  simp only [sigsQ, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- mk128
    refine ⟨_, C.mk128_calls hL (M Core.mk128 (by mem) rfl), rfl, fun args hlen hr v hv => ?_⟩
    match args, hlen with
    | [a, b], _ =>
      have ha := (inRange_ullong hd a).1 (hr (.int .ullong, a) (by simp))
      have hb := (inRange_ullong hd b).1 (hr (.int .ullong, b) (by simp))
      have a1 : a.toNat < 2 ^ 64 := by omega
      have b1 : b.toNat < 2 ^ 64 := by omega
      refine ⟨⟨a1, b1⟩, ?_⟩
      cases hv
      show conc [] (.agg a.toNat b.toNat) = ldVal _
      rw [← conc_ldV [], Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1, Nat.add_comm, Nat.mul_comm]
      exact congrArg _ (ldV_agg a1).symm
  · -- lo128
    refine ⟨_, C.lo128_calls hL (M Core.lo128 (by mem) rfl), rfl, fun args hlen hr v hv => ?_⟩
    match args, hlen with
    | [a], _ =>
      refine ⟨ld_words (hr (ldTy, a) (by simp)), ?_⟩
      cases hv; rfl
  · -- hi128
    refine ⟨_, C.hi128_calls hL (M Core.hi128 (by mem) rfl), rfl, fun args hlen hr v hv => ?_⟩
    match args, hlen with
    | [a], _ =>
      refine ⟨ld_words (hr (ldTy, a) (by simp)), ?_⟩
      cases hv; rfl
  · exact ⟨_, C.neg128_calls hL (M Core.neg128 (by mem) rfl), unQ_models fun a v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, C.add128_calls hL (M Core.add128 (by mem) rfl), binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, C.sub128_calls hL (M Core.sub128 (by mem) rfl), binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, C.mul128_calls hL (M Core.mul128 (by mem) rfl), binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, C.div128_calls hL (M Core.div128 (by mem) rfl), binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, H Core.radd128 (M Core.radd128 (by mem) rfl) rfl (by decide) (C.add128_calls hL (C.closed _ (M Core.radd128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => radd128_ok hF h, binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, H Core.rsub128 (M Core.rsub128 (by mem) rfl) rfl (by decide) (C.sub128_calls hL (C.closed _ (M Core.rsub128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => rsub128_ok hF h, binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, H Core.rmul128 (M Core.rmul128 (by mem) rfl) rfl (by decide) (C.mul128_calls hL (C.closed _ (M Core.rmul128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => rmul128_ok hF h, binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, H Core.rdiv128 (M Core.rdiv128 (by mem) rfl) rfl (by decide) (C.div128_calls hL (C.closed _ (M Core.rdiv128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => rdiv128_ok hF h, binQ_models fun a b v hv => by cases hv; exact conc_ldV _ _⟩
  · exact ⟨_, H Core.eq128 (M Core.eq128 (by mem) rfl) rfl (by decide) (C.cmp128_calls hL (C.closed _ (M Core.eq128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => eq128_ok hF h, binQ_models fun a b v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.ne128 (M Core.ne128 (by mem) rfl) rfl (by decide) (C.cmp128_calls hL (C.closed _ (M Core.ne128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => ne128_ok hF h, binQ_models fun a b v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.lt128 (M Core.lt128 (by mem) rfl) rfl (by decide) (C.cmp128_calls hL (C.closed _ (M Core.lt128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => lt128_ok hF h, binQ_models fun a b v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.le128 (M Core.le128 (by mem) rfl) rfl (by decide) (C.cmp128_calls hL (C.closed _ (M Core.le128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => le128_ok hF h, binQ_models fun a b v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.gt128 (M Core.gt128 (by mem) rfl) rfl (by decide) (C.cmp128_calls hL (C.closed _ (M Core.gt128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => gt128_ok hF h, binQ_models fun a b v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.ge128 (M Core.ge128 (by mem) rfl) rfl (by decide) (C.cmp128_calls hL (C.closed _ (M Core.ge128 (by mem) rfl) _ (by mem) (by decide))) fun hF h => ge128_ok hF h, binQ_models fun a b v hv => by cases hv; rfl⟩
  · exact ⟨_, C.nz128_calls hL (M Core.nz128 (by mem) rfl), unQ_models fun a v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.f2q (M Core.f2q (by mem) rfl) rfl (by decide) (C.widen_calls hL (C.closed _ (M Core.f2q (by mem) rfl) _ (by mem) (by decide))) fun hF h => f2q_ok hF h, ofS_models hd (by simp) fun a v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.d2q (M Core.d2q (by mem) rfl) rfl (by decide) (C.widen_calls hL (C.closed _ (M Core.d2q (by mem) rfl) _ (by mem) (by decide))) fun hF h => d2q_ok hF h, ofS_models hd (by simp) fun a v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.q2f (M Core.q2f (by mem) rfl) rfl (by decide) (C.narrow_calls hL (C.closed _ (M Core.q2f (by mem) rfl) _ (by mem) (by decide))) fun hF h => q2f_ok hF h, unQ_models fun a v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.q2d (M Core.q2d (by mem) rfl) rfl (by decide) (C.narrow_calls hL (C.closed _ (M Core.q2d (by mem) rfl) _ (by mem) (by decide))) fun hF h => q2d_ok hF h, unQ_models fun a v hv => by cases hv; rfl⟩
  · -- q2i
    refine ⟨_, H Core.q2i (M Core.q2i (by mem) rfl) rfl (by decide) (C.q2u_calls hL (C.closed _
      (M Core.q2i (by mem) rfl) _ (by mem) (by decide))) fun hF h => q2i_ok hF h, unQ_models fun a v hv => ?_⟩
    simp only [Elab.Fp.eval] at hv
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨hb, hv⟩ := Option.ite_none_right_eq_some.1 hv
    cases hv
    show Value.int .llong _ = Value.int .llong _
    rw [tointQ_eq hw, bmod_mod hb]
  · -- q2u
    refine ⟨_, C.q2u_calls hL (M Core.q2u (by mem) rfl), unQ_models fun a v hv => ?_⟩
    simp only [Elab.Fp.eval] at hv
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨hb, hv⟩ := Option.ite_none_right_eq_some.1 hv
    cases hv
    show Value.int .ullong _ = Value.int .ullong _
    rw [tointQ_eq hw, Int.emod_eq_of_lt hb.1 hb.2]
  · exact ⟨_, H Core.i2q (M Core.i2q (by mem) rfl) rfl (by decide) (C.roundq_calls hL (C.closed _ (M Core.i2q (by mem) rfl) _ (by mem) (by decide))) fun hF h => i2q_ok hF h, ofS_models hd (by simp) fun a v hv => by cases hv; rfl⟩
  · exact ⟨_, H Core.u2q (M Core.u2q (by mem) rfl) rfl (by decide) (C.roundq_calls hL (C.closed _ (M Core.u2q (by mem) rfl) _ (by mem) (by decide))) fun hF h => u2q_ok hF h, ofS_models hd (by simp) fun a v hv => by cases hv; rfl⟩

/-- **The functions for `long double` are correct.** Let the program
contain the functions `needed used`, with the function `name` among those
used, and the structure of a `long double` with its size and alignment of
16 bytes (`LdOk`), and let the model give the value `r` for the arguments
`args` (`Elab.Fp.eval`): integers in the range of their types, or
encodings (`argOk`). Then a call of the function, with enough fuel,
returns `r`, for a `long double` the 16 bytes of its encoding, and leaves
the memory as it was (`After`), or there was no room for an object or a
frame. -/
theorem fp_correct128 (hd : DmOk ctx.dm) (hL : LdOk ctx) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {name : String} (hu : name ∈ used)
    {t : CType} {ts : List CType} (hs : (name, t, ts) ∈ sigsQ) {args : List Int} {r : Elab.Fp.Val}
    (hlen : args.length = ts.length) (hr : ∀ x ∈ ts.zip args, argOk ctx.dm x.1 x.2)
    (hv : Elab.Fp.eval name args = some r) :
    ∃ p, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some p ∧ ∀ m, Base ctx m → ∃ N,
      (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith argVal ts args) m = .error .outOfMemory) ∨
      ∃ m', (∀ f, N ≤ f → callFun ctx f (.function t ts false) (.ptr p)
        (List.zipWith argVal ts args) m = .ok (resVal r, m')) ∧ After m m' := by
  obtain ⟨s, ⟨p, hp, hc⟩, hty, hM⟩ := sigsQ_calls hd hL hl hs hu
  refine ⟨p, hp, fun m hb => ?_⟩
  obtain ⟨h1, h2⟩ := argsQ_conc hd ts args hlen (sigsQ_kinds _ hs) hr
  obtain ⟨h3, h4⟩ := hM args hlen hr r hv
  have := hc m m.frames [] [] m (.start hb) (List.zipWith toQ ts args) h3 h2
  rw [h1, h4, hty] at this
  obtain ⟨N, h | ⟨r, m', h, rfl, -, h'⟩⟩ := this
  · exact ⟨N, .inl h⟩
  · exact ⟨N, .inr ⟨m', h, h'.done rfl⟩⟩

end safecc.Front.Fp
