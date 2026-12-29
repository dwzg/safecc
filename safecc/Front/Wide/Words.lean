-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Pure
import safecc.Front.Wide.WordNum

/-!
# Wide integers computed on words

An expression with `fastE` is translated to one expression for each word
of its value (`loW`, `hiW`). They have these values from every memory that
is related to that of the core program (`words_ok`), so it does not matter
how often, or when, the lowered program evaluates them.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}

variable {L : Prop}
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

section
variable (chk : Bool) (L : Prop) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt)

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PQ" => PostQ (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PP" => PostP (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-- **The simulation** for evaluations of the core program with the fuel
`n`: where one succeeds, the lowered program does the same, from a related
memory, or stops at a limit. -/
structure Sim (n : Nat) : Prop where
  lv : ∀ {env env' : Env} {e : Expr} {f : AllocId → AllocId} {m m' m1 : Mem} {p : Pointer},
    okE .ilp32 e = true → (∀ g ∈ callees (expr .ilp32 chk e), g ∈ used) → (∀ g ∈ gensE .ilp32 e, g ∈ gs) →
    EnvR f m.allocs.length env env' → RR f m m' → evalLv ctx env n e m = .ok (p, m1) →
    Run L (fun k => evalLv ctx' env' k (expr .ilp32 chk e)) m'
      (PP f m m1 p)
  rv : ∀ {env env' : Env} {e : Expr} {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value},
    okE .ilp32 e = true → (∀ g ∈ callees (expr .ilp32 chk e), g ∈ used) → (∀ g ∈ gensE .ilp32 e, g ∈ gs) →
    EnvR f m.allocs.length env env' → RR f m m' → evalRv ctx env n e m = .ok (v, m1) →
    Ev L ctx' env' (expr .ilp32 chk e) m' (PV f m m1 v)
  args : ∀ {env env' : Env} {es : List Expr} {f : AllocId → AllocId} {m m' m1 : Mem} {vs : List Value},
    okEs .ilp32 es = true → (∀ g ∈ calleesL (exprs .ilp32 chk es), g ∈ used) → (∀ g ∈ gensEs .ilp32 es, g ∈ gs) →
    EnvR f m.allocs.length env env' → RR f m m' → evalArgs ctx env n es m = .ok (vs, m1) →
    Run L (fun k => evalArgs ctx' env' k (exprs .ilp32 chk es)) m' fun ws =>
      PQ f m m1 fun f1 => VRs f1 m1.allocs.length vs ws
  call : ∀ {fty : CType} {fv fw : Value} {vs ws : List Value} {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value},
    tyOk fty = true → VR f m.allocs.length fv fw → VRs f m.allocs.length vs ws → (∀ r ps va, fty = .function r ps va → Fits ps vs) → RR f m m' →
    callFun ctx n fty fv vs m = .ok (v, m1) →
    Run L (fun k => callFun ctx' k (ty .ilp32 fty) fw ws) m' (PV f m m1 v)
  exec : ∀ {rv : Bool} {env env' : Env} {s : Stmt} {tgt : Option Label} {f : AllocId → AllocId} {m m' m1 : Mem}
    {o : Outcome}, okS .ilp32 ctx.tenv rv s = true → (∀ g ∈ calleesS (stmt .ilp32 chk s), g ∈ used) →
    (∀ g ∈ gensS .ilp32 s, g ∈ gs) → (∀ l, tgt = some l → s.hasLabel l = true) → EnvR f m.allocs.length env env' → RR f m m' →
    execStmt ctx env n s tgt m = .ok (o, m1) →
    Run L (fun k => execStmt ctx' env' k (stmt .ilp32 chk s) tgt) m' fun o' =>
      PQ f m m1 fun f1 => OutR f1 m1.allocs.length o o'

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PP" => PostP (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-- The expression `e` of the lowered program has the value `w` from every memory related to `m`, and leaves it
related, if the program has the functions that `e` calls. -/
def Con (L : Prop) (used : List Ident) (ctx ctx' : Ctx Stmt) (env : Env) (m : Mem) (e : Expr) (w : Value) : Prop :=
  (∀ g ∈ callees e, g ∈ used) → ∀ f env' m', EnvR f m.allocs.length env env' → R (ctx := ctx) (ctx' := ctx') {} f m m' →
    Ev L ctx' env' e m' fun v m1' => v = w ∧ PostM (ctx := ctx) (ctx' := ctx') {} f m m m1'

variable {env : Env} {m : Mem}

local notation "CON" => Con L used ctx ctx' env m

theorem Con.const (hc : CtxR chk used gs ctx ctx') {k : IntKind} {x : Int} (hx : DataModel.ilp32.inRange k x) :
    CON (.intConst k x) (.int k x) := fun _ _ _ _ _ hr => Ev.const hc hx ⟨rfl, .refl hr⟩

/-- Two evaluations, one after the other. -/
theorem Con.then {a b : Expr} {v w : Value} (ha : CON a v) (hb : CON b w)
    (hu : ∀ g ∈ callees a ++ callees b, g ∈ used) {f : AllocId → AllocId} {env' : Env} {m' : Mem}
    (he : EnvR f m.allocs.length env env') (hr : RR f m m') {β : Type} {x : Value → Act Int} {y : Int → Value → Act β} {i : Int}
    (hx : ∀ m', x v m' = .ok (i, m')) {P : β → Mem → Prop} (hy : ∀ m1', PM f m m m1' → Does L (y i w) m1' P) :
    Run L (fun n => evalRv ctx' env' n a >>= fun v1 => act (x v1) >>= fun i => evalRv ctx' env' n b >>= fun v2 =>
      act (y i v2)) m' P := by
  refine Run.bind (ha (fun g h => hu g (List.mem_append_left _ h)) f env' m' he hr) ?_
  rintro _ m1' ⟨rfl, f1, h1, h2⟩
  refine Run.bind (Run.act (P := fun j m' => j = i ∧ m' = m1') (.ok (hx m1') ⟨rfl, rfl⟩)) ?_
  rintro _ m1' ⟨rfl, rfl⟩
  refine Run.andThen (hb (fun g h => hu g (List.mem_append_right _ h)) f1 env' m1' (he.at h2) h1) ?_
  rintro _ m2' ⟨rfl, h3⟩
  exact hy m2' (.trans h2 h3)

theorem Con.bin (hc : CtxR chk used gs ctx ctx') {op : DataModel.ArithOp} {k k' : IntKind} {a b : Expr} {x y z : Int}
    (ha : CON a (.int k x)) (hb : CON b (.int k' y)) (hk : op.isShift = false → k' = k)
    (h : DataModel.ilp32.arith op k x y = .ok z) : CON (.binop op k a b) (.int k z) := fun hu f env' m' he hr =>
  Run.succ (d := fun n => evalRv ctx' env' n a >>= fun v1 => act (asIntOf k v1) >>= fun i => evalRv ctx' env' n b >>=
    fun v2 => act (binopVal ctx' op k i v2)) (fun n => by rw [evalRv]) <|
    ha.then hb hu he hr (fun m' => asIntOf_self k x m') fun m1' h1 => by
      refine .ok (a := .int k z) (m' := m1') ?_ ⟨rfl, h1⟩
      unfold binopVal
      have e : (if op.isShift then asPromInt (.int k' y) else asIntOf k (.int k' y) : Act Int) m1' = .ok (y, m1') := by
        cases hs : op.isShift with
        | true => rfl
        | false => rw [hk hs]; exact asIntOf_self k y m1'
      simp only [bind, StateT.bind, Except.bind, e, hc.tc.dm, h]; rfl

theorem Con.cmp {op : DataModel.CmpOp} {k : IntKind} {a b : Expr} {x y : Int}
    (ha : CON a (.int k x)) (hb : CON b (.int k y)) : CON (.cmp op k a b) (.int .int (DataModel.cmp op x y)) :=
  fun hu f env' m' he hr =>
  Run.succ (d := fun n => evalRv ctx' env' n a >>= fun v1 => act (asIntOf k v1) >>= fun i => evalRv ctx' env' n b >>=
    fun v2 => act (cmpVal op k i v2)) (fun n => by rw [evalRv]) <|
    ha.then hb hu he hr (fun m' => asIntOf_self k x m') fun m1' h1 => by
      refine .ok (a := .int .int (DataModel.cmp op x y)) (m' := m1') ?_ ⟨rfl, h1⟩
      unfold cmpVal
      simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl

theorem Con.cast (hc : CtxR chk used gs ctx ctx') {s : CType} {k kd : IntKind} {a : Expr} {x : Int}
    (ha : CON a (.int k x)) : CON (.cast s (.int kd) a) (.int kd (DataModel.ilp32.convert kd x)) :=
  fun hu f env' m' he hr => Ev.cast (ha hu f env' m' he hr) fun v m1' ⟨h1, h2⟩ => by
    subst h1; exact .ok (by rw [castVal_int, hc.tc.dm]) ⟨rfl, h2⟩

theorem Con.cond {c a b : Expr} {k : IntKind} {x : Int} {w : Value} (h : CON c (.int k x))
    (ha : x ≠ 0 → CON a w) (hb : x = 0 → CON b w) : CON (.cond c a b) w := fun hu f env' m' he hr => by
  simp only [callees, List.mem_append] at hu
  refine Run.succ (d := fun n => evalRv ctx' env' n c >>= fun v => act (truth v) >>= fun t =>
    evalRv ctx' env' n (if t then a else b)) (fun n => by rw [evalRv]) ?_
  refine Run.bind (h (fun g h => hu g (.inl (.inl h))) f env' m' he hr) ?_
  rintro _ m1' ⟨rfl, f1, h1, h2⟩
  refine Run.bind (Run.act (P := fun t m' => t = (x != 0) ∧ m' = m1') (.ok (a := (x != 0)) rfl ⟨rfl, rfl⟩)) ?_
  rintro _ m1' ⟨rfl, rfl⟩
  by_cases hx : x = 0
  · subst hx
    exact (hb rfl (fun g h => hu g (.inr h)) f1 env' m1' (he.at h2) h1).mono fun _ _ ⟨h3, h4⟩ => ⟨h3, .trans h2 h4⟩
  · have e : (x != 0) = true := by simpa using hx
    rw [e]
    exact (ha hx (fun g h => hu g (.inl (.inr h))) f1 env' m1' (he.at h2) h1).mono fun _ _ ⟨h3, h4⟩ => ⟨h3, .trans h2 h4⟩

/-! ## Words -/

/-- The expression `e` has the word `n` as its value. -/
def Wrd (L : Prop) (used : List Ident) (ctx ctx' : Ctx Stmt) (env : Env) (m : Mem) (e : Expr) (n : Nat) : Prop :=
  n < 4294967296 ∧ Con L used ctx ctx' env m e (.int .uint n)

local notation "WRD" => Wrd L used ctx ctx' env m

/-- What an operator gives on words (§6.2.5p9). -/
def uop (op : DataModel.ArithOp) (p q : Nat) : Nat :=
  match op with
  | .add => (p + q) % 4294967296
  | .sub => (p + 4294967296 - q) % 4294967296
  | .band => p &&& q
  | .bor => p ||| q
  | .bxor => p ^^^ q
  | .shl => p * 2 ^ q % 4294967296
  | .shr => p / 2 ^ q
  | _ => 0

theorem toBits_uint {p : Nat} (hp : p < 4294967296) : (DataModel.ilp32.toBits .uint p).toNat = p := by
  show (BitVec.ofInt 32 p).toNat = p
  rw [BitVec.toNat_ofInt]; omega

theorem uop_spec {op : DataModel.ArithOp} {p q : Nat} (hp : p < 4294967296) (hq : q < 4294967296)
    (hs : op.isShift = true → q < 32) (ho : op ≠ .mul ∧ op ≠ .div ∧ op ≠ .rem) :
    uop op p q < 4294967296 ∧ DataModel.ilp32.arith op .uint p q = .ok (uop op p q : Nat) := by
  have hbit : ∀ b : BitVec (DataModel.ilp32.width .uint), DataModel.ilp32.ofBits .uint b = b.toNat := fun _ => rfl
  cases op <;> simp only [DataModel.arith, uop, DataModel.ArithOp.isShift, forall_const, ne_eq, reduceCtorEq,
    not_false_eq_true, not_true_eq_false, and_false, false_and] at hs ho ⊢
  · refine ⟨by omega, ?_⟩
    show (.ok (DataModel.ilp32.convert .uint _) : Except UB Int) = _
    rw [convU]; congr 1 <;> omega
  · refine ⟨by omega, ?_⟩
    show (.ok (DataModel.ilp32.convert .uint _) : Except UB Int) = _
    rw [convU]; congr 1 <;> omega
  · refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [width_uint, ite_eq_right (by omega)]
    refine congrArg _ ?_
    simp only [convU, Int.toNat_natCast]
    simp
  · refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self ..) hp, ?_⟩
    rw [width_uint, ite_eq_right (by omega)]
    simp
  · exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left hp, by rw [hbit, BitVec.toNat_and, toBits_uint hp, toBits_uint hq]⟩
  · exact ⟨Nat.or_lt_two_pow (n := 32) hp hq, by rw [hbit, BitVec.toNat_or, toBits_uint hp, toBits_uint hq]⟩
  · exact ⟨Nat.xor_lt_two_pow (n := 32) hp hq, by rw [hbit, BitVec.toNat_xor, toBits_uint hp, toBits_uint hq]⟩

theorem Wrd.c (hc : CtxR chk used gs ctx ctx') {n : Nat} (hn : n < 4294967296) : WRD (wordC n) n :=
  ⟨hn, .const hc ((inRange_uint _).2 (by omega))⟩

theorem Wrd.op (hc : CtxR chk used gs ctx ctx') {op : DataModel.ArithOp} {a b : Expr} {p q : Nat} (ha : WRD a p)
    (hb : WRD b q) (hs : op.isShift = true → q < 32 := by nofun)
    (ho : op ≠ .mul ∧ op ≠ .div ∧ op ≠ .rem := by decide) : WRD (wop op a b) (uop op p q) :=
  have h := uop_spec ha.1 hb.1 hs ho
  ⟨h.1, .bin hc ha.2 hb.2 (fun _ => rfl) h.2⟩

theorem Wrd.eq {e : Expr} {p q : Nat} (h : WRD e p) (hpq : p = q) : WRD e q := hpq ▸ h

theorem Wrd.less (hc : CtxR chk used gs ctx ctx') {a b : Expr} {p q : Nat} (ha : WRD a p) (hb : WRD b q) :
    WRD (lessW a b) (if p < q then 1 else 0) := by
  refine ⟨by split <;> decide, ?_⟩
  have h := Con.cast (s := I) (kd := .uint) hc (.cmp (op := .lt) ha.2 hb.2)
  have e : DataModel.ilp32.convert .uint (DataModel.cmp .lt (p : Int) q) = ((if p < q then 1 else 0 : Nat) : Int) := by
    rw [convU, DataModel.cmp, DataModel.cmpBool]
    by_cases h : p < q <;> simp [h]
  rw [e] at h; exact h

/-- The conversion of a word to `int` (§6.3.1.3p3). -/
theorem Wrd.toInt (hc : CtxR chk used gs ctx ctx') {a : Expr} {p : Nat} (ha : WRD a p) :
    CON (.cast U I a) (.int .int (Int.bmod p 4294967296)) := by
  have h := Con.cast (s := U) (kd := .int) hc ha.2
  rwa [convI] at h

theorem Wrd.ofInt (hc : CtxR chk used gs ctx ctx') {a : Expr} {x : Int} (ha : CON a (.int .int x)) :
    WRD (.cast I U a) (x % 4294967296).toNat := by
  have h := Con.cast (s := I) (kd := .uint) hc ha
  rw [convU] at h
  exact ⟨by omega, by rwa [show (((x % 4294967296).toNat : Nat) : Int) = x % 4294967296 by omega]⟩

/-- A shift to the right, of an `int` if `sg` (§6.5.7p5). -/
theorem Wrd.shr (hc : CtxR chk used gs ctx ctx') {sg : Bool} {h c : Expr} {p n : Nat} (ha : WRD h p) (hb : WRD c n)
    (hn : n < 32) : WRD (if sg then .cast I U (.binop .shr .int (.cast U I h) c) else wop .shr h c) (shrN sg p n) := by
  cases sg with
  | false =>
    refine (Wrd.op hc (op := .shr) ha hb (fun _ => hn)).eq ?_
    have h1 : p / 2 ^ n ≤ p := Nat.div_le_self ..
    have h2 := ha.1
    have e : ((p : Int) / 2 ^ n) = ((p / 2 ^ n : Nat) : Int) := by simp
    simp only [uop, shrN, hiV, Bool.false_eq_true, ite_false, e]
    generalize p / 2 ^ n = t at h1 ⊢
    omega
  | true =>
    simp only [shrN, hiV, ite_true]
    refine Wrd.ofInt hc (.bin hc (ha.toInt hc) hb.2 nofun ?_)
    simp only [DataModel.arith]
    rw [show DataModel.ilp32.width .int = 32 from rfl, ite_eq_right (by omega), Int.toNat_natCast]

theorem Wrd.shrW (hc : CtxR chk used gs ctx ctx') {sg : Bool} {h : Expr} {p n : Nat} (ha : WRD h p) (hn : n < 32) :
    WRD (shrW sg h n) (shrN sg p n) := ha.shr hc (.c hc (by omega)) hn

/-- The two words of `x`. -/
structure Two (L : Prop) (used : List Ident) (ctx ctx' : Ctx Stmt) (env : Env) (m : Mem) (l h : Expr) (x : Nat) : Prop where
  lo : Wrd L used ctx ctx' env m l (x % 4294967296)
  hi : Wrd L used ctx ctx' env m h (x / 4294967296)

local notation "TWO" => Two L used ctx ctx' env m

theorem Wrd.low32 {c a b : Expr} {n p : Nat} (hc : CtxR chk used gs ctx ctx') (h : WRD c n) (hp : p < 4294967296)
    (ha : n < 32 → WRD a p) (hb : 32 ≤ n → WRD b p) : WRD (low32 c a b) p := by
  refine ⟨hp, .cond (Con.cmp (op := .lt) h.2 (Wrd.c hc (n := 32) (by decide)).2) (fun h0 => (ha ?_).2) fun h0 => (hb ?_).2⟩
  all_goals
    simp only [DataModel.cmp, DataModel.cmpBool] at h0
    simp at h0
    omega

theorem Two.eq {l h : Expr} {x y : Nat} (h1 : TWO l h x) (e : x = y) : TWO l h y := e ▸ h1

/-- What a shift to the right gives, from the words. -/
theorem shr_rep {sg : Bool} {x n : Nat} (hx : x < 18446744073709551616) :
    (if sg then rep (sgn x / 2 ^ n) else x / 2 ^ n) =
      rep (((x % 4294967296 : Nat) + 4294967296 * hiV sg (x / 4294967296)) / 2 ^ n) := by
  have h := rep_words (sg := sg) (l := x % 4294967296) (h := x / 4294967296) (by omega) (by omega)
  rw [show x % 4294967296 + 4294967296 * (x / 4294967296) = x by omega] at h
  rw [← h]
  cases sg with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have e : ((x : Int) / 2 ^ n) = ((x / 2 ^ n : Nat) : Int) := by simp
    rw [e, rep_nat (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx)]

/-- **An operator on words** (§6.5.6, §6.5.7, §6.5.10 to §6.5.12), the count of a shift being a constant. -/
theorem two_op (hc : CtxR chk used gs ctx ctx') {op : DataModel.ArithOp} {k : IntKind} (hk : wide .ilp32 k = true)
    {la ha lb hb : Expr} {x y z : Int} {n : Nat} (h1 : TWO la ha (rep x)) (hx : DataModel.ilp32.inRange k x)
    (hy : op.isShift = false → DataModel.ilp32.inRange k y ∧ TWO lb hb (rep y)) (hn : op.isShift = true → n = y.toNat)
    (ho : op ≠ .mul ∧ op ≠ .div ∧ op ≠ .rem) (h : DataModel.ilp32.arith op k x y = .ok z) :
    TWO (loOp op (DataModel.ilp32.isSigned k) la ha lb n) (hiOp op (DataModel.ilp32.isSigned k) la ha lb hb n) (rep z) := by
  have hr := arith_rep (wide_iff.1 hk) hx (fun h => (hy h).1) h
  have lx := rep_lt x
  have ly := rep_lt y
  obtain ⟨a1, a2⟩ := h1
  cases op <;> simp only [DataModel.ArithOp.isShift, forall_const, ne_eq, reduceCtorEq, not_false_eq_true,
    not_true_eq_false, and_false, false_and, Bool.false_eq_true, false_implies] at hr hy hn ho <;> simp only [loOp, hiOp]
  case add =>
    obtain ⟨-, b1, b2⟩ := hy
    have s1 : WRD (wop .add la lb) ((rep x % 4294967296 + rep y % 4294967296) % 4294967296) := Wrd.op (op := .add) hc a1 b1
    refine ⟨s1.eq (by rw [hr]; omega),
      (Wrd.op (op := .add) hc (.op (op := .add) hc a2 b2) (.less hc s1 a1)).eq ?_⟩
    simp only [uop, hr]
    by_cases g : (rep x % 4294967296 + rep y % 4294967296) % 4294967296 < rep x % 4294967296
    · rw [ite_eq_left g]; omega
    · rw [ite_eq_right g]; omega
  case sub =>
    obtain ⟨-, b1, b2⟩ := hy
    refine ⟨(Wrd.op (op := .sub) hc a1 b1).eq ?_,
      (Wrd.op (op := .sub) hc (.op (op := .sub) hc a2 b2) (.less hc a1 b1)).eq ?_⟩ <;>
      simp only [uop, hr] <;> first | (split <;> omega) | omega
  case band =>
    obtain ⟨-, b1, b2⟩ := hy
    refine ⟨(Wrd.op (op := .band) hc a1 b1).eq ?_, (Wrd.op (op := .band) hc a2 b2).eq ?_⟩ <;> simp only [uop, hr]
    · exact (Nat.and_mod_two_pow (n := 32)).symm
    · exact (Nat.and_div_two_pow (n := 32)).symm
  case bor =>
    obtain ⟨-, b1, b2⟩ := hy
    refine ⟨(Wrd.op (op := .bor) hc a1 b1).eq ?_, (Wrd.op (op := .bor) hc a2 b2).eq ?_⟩ <;> simp only [uop, hr]
    · exact (Nat.or_mod_two_pow (n := 32)).symm
    · exact (Nat.or_div_two_pow (n := 32)).symm
  case bxor =>
    obtain ⟨-, b1, b2⟩ := hy
    refine ⟨(Wrd.op (op := .bxor) hc a1 b1).eq ?_, (Wrd.op (op := .bxor) hc a2 b2).eq ?_⟩ <;> simp only [uop, hr]
    · exact (Nat.xor_mod_two_pow (n := 32)).symm
    · exact (Nat.xor_div_two_pow (n := 32)).symm
  case shl =>
    obtain ⟨n0, n1, hr⟩ := hr
    have hn' : n < 64 := by omega
    rw [← hn] at hr
    have ex : rep x = rep x % 4294967296 + 4294967296 * (rep x / 4294967296) := by omega
    by_cases c0 : n = 0
    · subst c0
      have hr : rep z = rep x := by rw [hr]; simp; exact lx
      rw [hr]; simp only [ite_true]; exact ⟨a1, a2⟩
    by_cases c1 : n < 32
    · simp only [c0, c1, ite_true, ite_false]
      refine ⟨(Wrd.op (op := .shl) hc a1 (.c hc (by omega)) (fun _ => c1)).eq ?_,
        (Wrd.op (op := .bor) hc (.op (op := .shl) hc a2 (.c hc (by omega)) (fun _ => c1))
          (.op (op := .shr) hc a1 (.c hc (by omega)) (fun _ => by omega))).eq ?_⟩ <;> rw [hr, ex]
      · rw [shl_lo]; simp only [uop]; congr 2; omega
      · rw [shl_hi (Nat.mod_lt _ (by decide)) c1]
        simp only [uop]
        rw [show (rep x % 4294967296 + 4294967296 * (rep x / 4294967296)) = rep x by omega]
    · simp only [c0, c1, ite_false]
      refine ⟨(Wrd.c hc (by decide)).eq ?_, (Wrd.op (op := .shl) hc a1 (.c hc (by omega)) (fun _ => by omega)).eq ?_⟩ <;>
        rw [hr, ex, shl_big (by omega)]
      · omega
      · simp only [uop]
        rw [show (rep x % 4294967296 + 4294967296 * (rep x / 4294967296)) = rep x by omega]
        omega
  case shr =>
    obtain ⟨n0, n1, hr⟩ := hr
    have hn' : n < 64 := by omega
    rw [← hn, shr_rep lx] at hr
    generalize DataModel.ilp32.isSigned k = sg at hr ⊢
    by_cases c0 : n = 0
    · subst c0
      have hr : rep z = rep x := by rw [hr, ← shr_rep lx]; simp; intro _; unfold sgn rep; split <;> omega
      rw [hr]; simp only [ite_true]; exact ⟨a1, a2⟩
    by_cases c1 : n < 32
    · simp only [c0, c1, ite_true, ite_false]
      obtain ⟨e1, e2⟩ := shrN_small (sg := sg) (l := rep x % 4294967296) (h := rep x / 4294967296) (by omega) c1
      refine ⟨(Wrd.op (op := .bor) hc (.op (op := .shr) hc a1 (.c hc (by omega)) (fun _ => c1))
          (.op (op := .shl) hc a2 (.c hc (by omega)) (fun _ => by omega))).eq ?_, (a2.shrW hc c1).eq ?_⟩ <;> rw [hr]
      · rw [e1]; rfl
      · rw [e2]
    · simp only [c0, c1, ite_false]
      obtain ⟨e1, e2⟩ := shrN_big (sg := sg) (l := rep x % 4294967296) (h := rep x / 4294967296) (c := n) (by omega)
        (by omega) (by omega)
      refine ⟨(a2.shrW hc (by omega)).eq (by rw [hr, e1]), ?_⟩
      rw [hr, e2]
      cases sg with
      | true => simp only [ite_true]; exact a2.shrW hc (by decide)
      | false => simp only [Bool.false_eq_true, ite_false]; exact .c hc (by decide)

/-- A shift whose count is the value of `c` (§6.5.7p3). -/
theorem two_sh (hc : CtxR chk used gs ctx ctx') {op : DataModel.ArithOp} (hs : op.isShift = true) {k : IntKind}
    (hk : wide .ilp32 k = true) {la ha c : Expr} {x y z : Int} (h1 : TWO la ha (rep x)) (hx : DataModel.ilp32.inRange k x)
    (h2 : WRD c y.toNat) (h : DataModel.ilp32.arith op k x y = .ok z) :
    TWO (loSh op (DataModel.ilp32.isSigned k) la ha c) (hiSh op (DataModel.ilp32.isSigned k) la ha c) (rep z) := by
  have hr := arith_rep (wide_iff.1 hk) hx (fun h => by rw [hs] at h; cases h) h
  have lx := rep_lt x
  obtain ⟨a1, a2⟩ := h1
  generalize hyn : y.toNat = n at h2 hr
  have sub32 : 32 ≤ n → n < 64 → WRD (wop .sub c (wordC 32)) (n - 32) := fun g1 g2 =>
    (Wrd.op (op := .sub) hc h2 (.c hc (by decide))).eq (by simp only [uop]; omega)
  have sub31 : n < 32 → WRD (wop .sub (wordC 31) c) (31 - n) := fun g1 =>
    (Wrd.op (op := .sub) hc (.c hc (by decide)) h2).eq (by simp only [uop]; omega)
  have p31 : n < 32 → 2 * 2 ^ (31 - n) = 2 ^ (32 - n) := fun g => by
    rw [← Nat.pow_succ']; congr 1; omega
  have ex : rep x = rep x % 4294967296 + 4294967296 * (rep x / 4294967296) := by omega
  cases op <;> first | cases hs; done | skip
  case shl =>
    obtain ⟨n0, n1, hr⟩ := hr
    simp only [loSh, hiSh]
    refine ⟨.low32 hc h2 (Nat.mod_lt _ (by decide)) (fun g => (Wrd.op (op := .shl) hc a1 h2 (fun _ => g)).eq ?_)
        fun g => (Wrd.c hc (by decide)).eq ?_,
      .low32 hc h2 (by omega) (fun g => (Wrd.op (op := .bor) hc (.op (op := .shl) hc a2 h2 (fun _ => g))
        (.op (op := .shr) hc (.op (op := .shr) hc a1 (.c hc (n := 1) (by decide)) (fun _ => by decide)) (sub31 g)
          (fun _ => by omega))).eq ?_) fun g => (Wrd.op (op := .shl) hc a1 (sub32 g (by omega)) (fun _ => by omega)).eq ?_⟩ <;>
      rw [hr, ex]
    · rw [shl_lo]; simp only [uop]; congr 2; omega
    · rw [shl_big g]; omega
    · rw [shl_hi (Nat.mod_lt _ (by decide)) g]
      simp only [uop]
      rw [show (rep x % 4294967296 + 4294967296 * (rep x / 4294967296)) = rep x by omega, Nat.div_div_eq_div_mul,
        Nat.pow_one, p31 g]
    · rw [shl_big g]; simp only [uop]
      rw [show (rep x % 4294967296 + 4294967296 * (rep x / 4294967296)) = rep x by omega]
      omega
  case shr =>
    obtain ⟨n0, n1, hr⟩ := hr
    rw [shr_rep lx] at hr
    generalize DataModel.ilp32.isSigned k = sg at hr ⊢
    simp only [loSh, hiSh]
    refine ⟨.low32 hc h2 (Nat.mod_lt _ (by decide)) (fun g => (Wrd.op (op := .bor) hc (.op (op := .shr) hc a1 h2 (fun _ => g))
        (.op (op := .shl) hc (.op (op := .shl) hc a2 (.c hc (n := 1) (by decide)) (fun _ => by decide)) (sub31 g)
          (fun _ => by omega))).eq ?_) fun g => (a2.shr hc (sub32 g (by omega)) (by omega)).eq ?_,
      .low32 hc h2 (by have := rep_lt z; omega) (fun g => (a2.shr hc h2 g).eq ?_) fun g => ?_⟩
    · rw [hr, (shrN_small (sg := sg) (by omega) g).1]
      simp only [uop, Nat.pow_one]
      rw [← p31 g, Nat.mod_mul_mod, Nat.mul_assoc]
    · rw [hr, (shrN_big (sg := sg) (by omega) (by omega) g).1]
    · rw [hr, (shrN_small (sg := sg) (by omega) g).2]
    · rw [hr, (shrN_big (sg := sg) (by omega) (by omega) g).2]
      cases sg with
      | true => simp only [ite_true]; exact a2.shrW hc (by decide)
      | false => simp only [Bool.false_eq_true, ite_false]; exact .c hc (by decide)

/-! ## Loads and conversions -/

/-- A word of an object that has a value (§6.5.2.3p3, §6.3.2.1p2). -/
theorem Wrd.load (hc : CtxR chk used gs ctx ctx') {k : IntKind} (hk : wide .ilp32 k = true) {l' : Expr} {p : Pointer} {x : Int}
    (hl : (∀ g ∈ callees l', g ∈ used) → ∀ f env' m', EnvR f m.allocs.length env env' → RR f m m' →
      Run L (fun n => evalLv ctx' env' n l') m' (PP f m m p))
    (hload : loadVal ctx (.int k) p m = .ok (.int k x, m)) {w : String} (hw : w = "lo" ∨ w = "hi") :
    WRD (.load U (word l' w)) (if w = "lo" then rep x % 4294967296 else rep x / 4294967296) := by
  have lx := rep_lt x
  refine ⟨by split <;> omega, fun hu f env' m' he hr => ?_⟩
  have hsU : sizeAlign ctx'.dm ctx'.tenv U = some (4, 4) := hc.tc.cell_size (.u none)
  have hsz : ctx'.dm.sizeofPointer = 4 := by rw [hc.tc.dm]; rfl
  refine Run.succ (d := fun n => evalLv ctx' env' n (word l' w) >>= fun p => act (loadVal ctx' U p))
    (fun n => by rw [evalRv]) ?_
  refine Run.andThen (P := fun q1 m1' => ∃ q bs, q1 = { q with addr := q.addr + if w = "lo" then 0 else 4 } ∧
    m1'.loadBytes q 8 8 = .ok bs ∧ LL (rep x % 4294967296) (rep x / 4294967296) bs ∧ PM f m m m1') ?_ ?_
  · refine Run.succ (d := fun n => evalLv ctx' env' n l' >>= fun p => act (memberPtr ctx' p .struct tag w))
      (fun n => by rw [word, evalLv]) ?_
    refine Run.andThen (hl hu f env' m' he hr) ?_
    rintro q m1' ⟨f1, hq, hr1, hx⟩
    obtain ⟨bs, hbs, hval⟩ : ∃ bs, m1'.loadBytes q 8 8 = .ok bs ∧ LL (rep x % 4294967296) (rep x / 4294967296) bs := by
      obtain ⟨-, -, -, h1⟩ := loadVal_rel (L := False) hc (t := .int k) rfl hr1 hq hload
      rcases h1 with ⟨hf, -⟩ | ⟨v, _, h1, e1, h2⟩
      · exact hf.elim
      obtain rfl := e1.symm
      obtain ⟨cs, rfl, h3⟩ := (h2.wide hk).1
      rw [ty_int, ite_eq_left hk] at h1
      cases hb : m1'.loadBytes q 8 8 with
      | error e =>
        unfold loadVal at h1
        simp only [sizeAlignOf, hc.tc.size, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
          MonadStateOf.get, StateT.get, liftUB, hb] at h1
        cases h1
      | ok bs =>
        rw [loadVal_bytes hc.tc.size hb, decodeVal_S] at h1
        cases h1; exact ⟨_, rfl, h3⟩
    have hlt := load_end hr1 hbs
    refine .ok (a := { q with addr := q.addr + if w = "lo" then 0 else 4 }) (m' := m1') ?_ ⟨q, bs, rfl, hbs, hval, f1, hr1, hx⟩
    rcases hw with rfl | rfl
    · simp only [memberPtr, hc.tc.lo, hsz, ite_true]
      rw [Nat.mod_eq_of_lt (by show q.addr + 0 < 4294967296; omega)]; rfl
    · simp only [memberPtr, hc.tc.hi, hsz, String.reduceEq, ite_false]
      rw [Nat.mod_eq_of_lt (by show q.addr + 4 < 4294967296; omega)]; rfl
  · rintro _ m1' ⟨q, bs, rfl, hbs, ⟨a, b, rfl, h1, h2⟩, hpm⟩
    rcases hw with rfl | rfl
    · have e : ((a ++ b).drop 0).take 4 = a := by rw [List.drop_zero, ← h1.1, List.take_left]
      have h3 := loadVal_bytes (ctx := ctx') hsU (load_half hbs (.inl rfl))
      rw [e, decodeVal_uint hc.tc.dm h1] at h3
      exact .ok h3 ⟨rfl, hpm⟩
    · have e : ((a ++ b).drop 4).take 4 = b := by rw [← h1.1, List.drop_left, h1.1, ← h2.1, List.take_length]
      have h3 := loadVal_bytes (ctx := ctx') hsU (load_half hbs (.inr rfl))
      rw [e, decodeVal_uint hc.tc.dm h2] at h3
      exact .ok h3 ⟨rfl, hpm⟩

/-- The translation `e'` of an expression of a kind `k` that fits a register: its value is that of the core program,
which one of character type may carry with a byte. -/
def Reg (L : Prop) (used : List Ident) (ctx ctx' : Ctx Stmt) (env : Env) (m : Mem) (e' : Expr) (k : IntKind) (x : Int) : Prop :=
  DataModel.ilp32.inRange k x ∧ ((∀ g ∈ callees e', g ∈ used) → ∀ f env' m', EnvR f m.allocs.length env env' → R (ctx := ctx) (ctx' := ctx') {} f m m' →
    Ev L ctx' env' e' m' fun w m1' => (w.num? = some x ∧ (k.isChar = false → w = .int k x)) ∧
      PostM (ctx := ctx) (ctx' := ctx') {} f m m m1')

local notation "REG" => Reg L used ctx ctx' env m

/-- Converted to a kind that no character type is. -/
theorem Reg.conv (hc : CtxR chk used gs ctx ctx') {e' : Expr} {k kd : IntKind} {x : Int} (h : Reg L used ctx ctx' env m e' k x)
    (hk : wide .ilp32 k = false) (hkd : kd = .int ∨ kd = .uint)
    (hin : kd = .int → DataModel.ilp32.isSigned k = true) :
    CON (if k == kd then e' else .cast (.int k) (.int kd) e') (.int kd (DataModel.ilp32.convert kd x)) := by
  intro hu f env' m' he hr
  have hch : kd.isChar = false := by rcases hkd with rfl | rfl <;> rfl
  have h1 := inRange_sub hk h.1
  by_cases hi : k = kd
  · subst hi
    simp only [beq_self_eq_true, ite_true] at hu ⊢
    refine (h.2 hu f env' m' he hr).mono fun w m1' ⟨h2, h3⟩ => ⟨(h2.2 hch).trans ?_, h3⟩
    congr 1
    rcases hkd with rfl | rfl
    · rw [convI, bmod_id (h1.1 rfl)]
    · have := h1.2 rfl; rw [convU, Int.emod_eq_of_lt this.1 this.2]
  · have : (k == kd) = false := by simpa using hi
    simp only [this, Bool.false_eq_true, ite_false] at hu ⊢
    refine Ev.cast (h.2 hu f env' m' he hr) ?_
    rintro w m1' ⟨⟨h2, -⟩, h3⟩
    exact .ok (Compiler.Kit.castVal_num (by rcases hkd with rfl | rfl <;> rfl) h2 m1') ⟨by rw [hc.tc.dm], h3⟩

/-! ## The words of an expression -/

theorem constCount_ok {w : Nat} {b : Expr} {n : Nat} (h : constCount w b = some n) :
    ∃ k x, b = .intConst k x ∧ 0 ≤ x ∧ x < w ∧ n = x.toNat := by
  cases b with
  | intConst k x =>
    simp only [constCount] at h
    split at h
    · rename_i h1; cases h; exact ⟨k, x, rfl, h1.1, h1.2, rfl⟩
    · cases h
  | _ => cases h

/-- What the evaluation of a side-effect-free expression with less fuel gives, it gives with more. -/
theorem rv_up {n j : Nat} (hj : j ≤ n) {e : Expr} {v : Value} {m1 : Mem} (h : evalRv ctx env j e m = .ok (v, m1)) :
    evalRv ctx env n e m = .ok (v, m1) := by
  rw [evalRv_mono env e hj m (by rw [h]; nofun), h]
theorem lv_up {n j : Nat} (hj : j ≤ n) {e : Expr} {p : Pointer} {m1 : Mem} (h : evalLv ctx env j e m = .ok (p, m1)) :
    evalLv ctx env n e m = .ok (p, m1) := by
  rw [evalLv_mono env e hj m (by rw [h]; nofun), h]

theorem CtxR.src (hc : CtxR chk used gs ctx ctx') (n : Nat) : Src ctx n :=
  Wide.src (fun id fd h => (hc.funcs id fd h).imp_right (·.1)) n

/-- The translation of an expression of a kind that fits a register. -/
theorem reg_ok (hc : CtxR chk used gs ctx ctx') {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {e : Expr} {k : IntKind}
    (hk : wide .ilp32 k = false) (hke : kindOf e = some k) (hok : okE .ilp32 e = true) (hg : ∀ g ∈ gensE .ilp32 e, g ∈ gs)
    {v : Value} {x : Int} (hx : v.num? = some x) (hv : InR v) (h : evalRv ctx env n e m = .ok (v, m)) :
    REG (expr .ilp32 chk e) k x := by
  have hkr := (hc.src n).rv hok h
  cases v with
  | int k' y =>
    cases hx
    obtain rfl : k' = k := by have := hkr.kind; rw [hke] at this; cases this; rfl
    refine ⟨hv _ _ (.inl rfl), fun hu f env' m' he hr => (ih.rv hok hu hg he hr h).mono fun w m1' h1 => ?_⟩
    obtain ⟨h1, h2⟩ := PostV.ir h1
    exact ⟨⟨h1.num (by simp [hk]), fun hch => (h1.slim hk hch).1⟩, h2⟩
  | byte k' y t =>
    cases t with
    | indet => cases hx
    | prov i =>
      cases hx
      obtain ⟨h3, h4⟩ : kindOf e = some k' ∧ k'.isChar = true := hkr
      obtain rfl : k' = k := by rw [hke] at h3; cases h3; rfl
      refine ⟨hv _ _ (.inr ⟨_, rfl⟩), fun hu f env' m' he hr => (ih.rv hok hu hg he hr h).mono fun w m1' h1 => ?_⟩
      obtain ⟨f1, h1, h2⟩ := h1
      exact ⟨⟨h1.num_eq rfl nofun, fun hch => by rw [h4] at hch; cases hch⟩, f1, h2⟩
  | _ => cases hx

/-- The words of a value that fits a register (§6.3.1.3). -/
theorem two_narrow (hc : CtxR chk used gs ctx ctx') {e' : Expr} {k : IntKind} (hk : wide .ilp32 k = false) {x : Int}
    (h : REG e' k x) : TWO (if k == .uint then e' else .cast (.int k) U e')
      (if DataModel.ilp32.isSigned k then wop .sub (wordC 0) (.cast I U (.cmp .lt .int (if k == .int then e' else
        .cast (.int k) I e') (.intConst .int 0))) else wordC 0) (rep x) := by
  have h1 := inRange_sub hk h.1
  constructor
  · have h2 := h.conv hc hk (.inr rfl) nofun
    rw [convU] at h2
    have e : x % 4294967296 = ((rep x % 4294967296 : Nat) : Int) := (rep_lo x).symm
    exact ⟨by omega, by rw [← e]; exact h2⟩
  · cases hs : DataModel.ilp32.isSigned k with
    | true =>
      have h3 := h1.1 hs
      have h2 := h.conv hc hk (.inl rfl) fun _ => hs
      rw [convI, bmod_id h3] at h2
      simp only [ite_true]
      have h4 := Con.cmp (op := .lt) h2 (Con.const hc (k := .int) (x := 0) (by decide))
      refine (Wrd.op (op := .sub) hc (.c hc (by decide)) (.ofInt hc h4)).eq ?_
      unfold inI32 at h3
      simp only [uop, DataModel.cmp, DataModel.cmpBool, decide_eq_true_eq]
      unfold rep; split <;> omega
    | false =>
      have h3 := h1.2 hs
      simp only [Bool.false_eq_true, ite_false]
      exact (Wrd.c hc (by decide)).eq (by unfold rep; omega)

/-- An operator whose left operand has the two words `la` and `ha`. -/
theorem two_bin (hc : CtxR chk used gs ctx ctx') {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {op : DataModel.ArithOp}
    {k k' : IntKind} (hk : wide .ilp32 k = true) {la ha b : Expr} {x y z : Int} (hx : DataModel.ilp32.inRange k x)
    (ta : TWO la ha (rep x)) (hw : (match op with
      | .add | .sub | .band | .bor | .bxor => wordsE .ilp32 b
      | .shl | .shr => (constCount 64 b).isSome || (kindOf b).any fun k => !wide .ilp32 k
      | _ => false) = true) (hok : okE .ilp32 b = true) (hg : ∀ g ∈ gensE .ilp32 b, g ∈ gs)
    (rb : InR (.int k' y)) (hs : op.isShift = false → k' = k) {j : Nat} (hj : j ≤ n)
    (h5 : evalRv ctx env j b m = .ok (.int k' y, m)) (h7 : DataModel.ilp32.arith op k x y = .ok z)
    (ib : wordsE .ilp32 b = true → ∃ k1 x1, kindOf b = some k1 ∧ Value.int k' y = .int k1 x1 ∧ wide .ilp32 k1 = true ∧
      DataModel.ilp32.inRange k1 x1 ∧ TWO (loW .ilp32 chk b) (hiW .ilp32 chk b) (rep x1)) :
    TWO (loB .ilp32 op k la ha (loW .ilp32 chk b) b (expr .ilp32 chk b))
      (hiB .ilp32 op k la ha (loW .ilp32 chk b) (hiW .ilp32 chk b) b (expr .ilp32 chk b)) (rep z) := by
  have hub := rv_up hj h5
  simp only [loB, hiB]
  cases hsh : op.isShift with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    have hop : (op ≠ .mul ∧ op ≠ .div ∧ op ≠ .rem) ∧ wordsE .ilp32 b = true := by
      cases op <;> first | (cases hsh; done) | (simp at hw; done) | exact ⟨by decide, hw⟩
    obtain ⟨_, _, -, e1, -, hy, tb⟩ := ib hop.2
    cases e1
    obtain rfl := hs hsh
    exact two_op hc hk ta hx (fun _ => ⟨hy, tb⟩) (fun h => by rw [hsh] at h; cases h) hop.1 h7
  | true =>
    have hop : op ≠ .mul ∧ op ≠ .div ∧ op ≠ .rem := by cases op <;> first | (cases hsh; done) | decide
    have hy := arith_rep (wide_iff.1 hk) hx (fun h => by rw [hsh] at h; cases h) h7
    have hy : 0 ≤ y ∧ y < 64 := by cases op <;> first | (cases hsh; done) | exact ⟨hy.1, hy.2.1⟩
    cases hcc : constCount 64 b with
    | some c =>
      simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false, Option.getD_some]
      obtain ⟨kc, xc, rfl, -, -, rfl⟩ := constCount_ok hcc
      obtain rfl : y = xc := by
        cases j with
        | zero => rw [evalRv] at h5; cases h5
        | succ j => rw [evalRv] at h5; have := (constVal_ok (act_ok h5)).2.1; cases this; rfl
      exact two_op hc hk ta hx (fun h => by rw [hsh] at h; cases h) (fun _ => rfl) hop h7
    | none =>
      simp only [Option.isNone_none, Bool.and_true, ite_true]
      have hkb : kindOf b = some k' := (hc.src j).rv hok h5
      have hwb : wide .ilp32 k' = false := by
        cases op <;> first | (cases hsh; done) | simpa [hcc, hkb] using hw
      have hreg := reg_ok hc ih hwb hkb hok hg rfl rb hub
      refine two_sh hc hsh hk ta hx ?_ h7
      have h8 := hreg.conv hc hwb (.inr rfl) nofun
      rw [convU, Int.emod_eq_of_lt hy.1 (by omega)] at h8
      refine ⟨by omega, ?_⟩
      rw [show ((y.toNat : Nat) : Int) = y by omega]
      have he : countE .ilp32 false b (expr .ilp32 chk b) = if k' == .uint then expr .ilp32 chk b else
          .cast (.int k') U (expr .ilp32 chk b) := by
        unfold countE wideE; rw [hkb]; simp only [hwb, Bool.false_eq_true, ite_false]
        cases k' <;> rfl
      rw [he]; exact h8

/-- **The two words of a wide integer** (§6.2.6.2p2), for an expression without side effects. -/
theorem words_ok (hc : CtxR chk used gs ctx ctx') (hwf : m.WF) {n : Nat} (ih : Sim chk L used gs ctx ctx' n) (e : Expr) :
    wordsE .ilp32 e = true → pureE .ilp32 chk e = true → okE .ilp32 e = true →
      (∀ g ∈ gensE .ilp32 e, g ∈ gs) → ∀ {v : Value} {j : Nat}, j ≤ n + 1 → evalRv ctx env j e m = .ok (v, m) →
      ∃ k x, kindOf e = some k ∧ v = .int k x ∧ wide .ilp32 k = true ∧ DataModel.ilp32.inRange k x ∧
        TWO (loW .ilp32 chk e) (hiW .ilp32 chk e) (rep x) := by
  have pm := fun j => pure_mem (chk := chk) hc.dm hc.src (env := env) hwf j
  match e with
  | .intConst k x =>
    intro hw _ _ _ v j hj h
    cases j with
    | zero => rw [evalRv] at h; cases h
    | succ j =>
      rw [evalRv] at h
      obtain ⟨-, rfl, hx⟩ := constVal_ok (act_ok h)
      rw [hc.dm] at hx
      have := rep_lt x
      simp only [loW, hiW]
      exact ⟨k, x, rfl, rfl, hw, hx, .c hc (by show rep x % _ < _; omega), .c hc (by show rep x / _ < _; omega)⟩
  | .load t l =>
    intro hw hp hok hg v j hj h
    cases t <;> first | (simp [wordsE] at hw; done) | skip
    rename_i k
    cases j with
    | zero => rw [evalRv] at h; cases h
    | succ j =>
      rw [evalRv] at h
      simp only [okE, pureE, gensE, wordsE, Bool.and_eq_true] at hok hp hg hw
      obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
      obtain rfl := (pm j).1 l p m2 hp hok.2 h1
      have h2 := act_ok h2
      have hkt := (loadVal_src hc.dm hok.1 hwf h2).2.1
      have hr := loadVal_range hc.dm hok.1 hwf h2
      have hlv := fun hu f env' m' he hr => ih.lv (f := f) (env' := env') (m' := m') hok.2 hu hg he hr (lv_up (by omega : j ≤ n) h1)
      obtain ⟨x, rfl⟩ : ∃ x, v = .int k x := by
        cases v with
        | int k' x => cases hkt; exact ⟨x, rfl⟩
        | byte k' x t => obtain ⟨h3, h4⟩ := hkt; cases h3; rw [isChar_wide h4] at hw; cases hw
        | missing => exact absurd rfl (loadVal_src hc.dm hok.1 hwf h2).2.2.1
        | _ => exact absurd rfl (hkt k)
      simp only [loW, hiW]
      exact ⟨k, x, rfl, rfl, hw, hr _ _ (.inl rfl), .load hc hw hlv h2 (.inl rfl), .load hc hw hlv h2 (.inr rfl)⟩
  | .binop op k a b =>
    have ia := words_ok hc hwf ih a
    have ib := words_ok hc hwf ih b
    intro hw hp hok hg v j hj h
    cases j with
    | zero => rw [evalRv] at h; cases h
    | succ j =>
      rw [evalRv] at h
      simp only [okE, pureE, gensE, wordsE, Bool.and_eq_true, List.mem_append] at hok hp hg hw
      obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
      obtain ⟨rfl, -⟩ := (pm j).2 a v1 m2 hp.1.2 hok.1.2 h1
      obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
      obtain ⟨rfl, rfl⟩ := asIntOf_ok (act_ok h3)
      obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
      obtain ⟨rfl, rb⟩ := (pm j).2 b v2 m4 hp.2 hok.2 h5
      obtain ⟨-, k', y, z, rfl, hs, h7, rfl⟩ := binopVal_ok (act_ok h6)
      rw [hc.dm] at h7
      obtain ⟨_, _, -, e1, hk, hx, ta⟩ := ia hw.1.2 hp.1.2 hok.1.2 (fun g h => hg g (.inl h))
        (by omega) h1
      cases e1
      have hz := DataModel.arith_inRange' _ op k x y z (width_pos k) hx (fun h => hs h ▸ rb _ _ (.inl rfl)) h7
      refine ⟨k, z, rfl, rfl, hk, hz, ?_⟩
      exact two_bin hc ih hk hx ta hw.2 hok.2 (fun g h => hg g (.inr h)) rb hs (by omega) h5 h7 fun h =>
        ib h hp.2 hok.2 (fun g h => hg g (.inr h)) (by omega) h5
  | .cast s d e =>
    have ie := words_ok hc hwf ih e
    intro hw hp hok hg v j hj h
    cases s <;> cases d <;> first | (simp [wordsE] at hw; done) | skip
    rename_i ks kd
    cases j with
    | zero => rw [evalRv] at h; cases h
    | succ j =>
      rw [evalRv] at h
      simp only [okE, pureE, gensE, wordsE, srcOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hok hp hg hw
      obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
      obtain ⟨rfl, ra⟩ := (pm j).2 e v1 m2 hp hok.2 h1
      have h2 := act_ok h2
      have hkr := (hc.src j).rv hok.2 h1
      have hnc : kd.isChar = false := by
        cases h : kd.isChar with
        | false => rfl
        | true => have := hw.1; rw [isChar_wide h] at this; cases this
      -- the number that is converted
      obtain ⟨x, hx, rfl⟩ : ∃ x, v1.num? = some x ∧ v = .int kd (DataModel.ilp32.convert kd x) := by
        cases v1 with
        | int k' x => rw [castVal_int, hc.dm] at h2; cases h2; exact ⟨x, rfl, rfl⟩
        | byte k' x t =>
          rw [Compiler.Kit.castVal_int_byte, hnc, hc.dm] at h2
          cases t <;> cases h2; exact ⟨x, rfl, rfl⟩
        | ptr p => have : kindOf e = none := hkr; rw [hok.1.1] at this; cases this
        | missing => cases kd <;> cases h2
        | _ => cases kd <;> cases h2
      refine ⟨kd, _, rfl, rfl, hw.1, conv_range kd x, ?_⟩
      rw [rep_convert (wide_iff.1 hw.1)]
      have hue := rv_up (by omega : j ≤ n) h1
      simp only [loW, hiW]
      cases hks : wide .ilp32 ks with
      | true =>
        simp only [ite_true]
        have hwe : wordsE .ilp32 e = true := by rcases hw.2 with h | h; · rw [hks] at h; cases h
                                                · exact h
        obtain ⟨_, _, -, rfl, -, -, te⟩ := ie hwe hp hok.2 hg (by omega) h1
        cases hx; exact te
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact two_narrow hc hks (reg_ok hc ih hks hok.1.1 hok.2 hg hx ra hue)
  | .nullPtr _ | .var _ | .deref _ | .member .. | .addrOf _ | .decay _ | .funcAddr _ | .unop .. | .lnot _ | .cmp ..
  | .ptrCmp .. | .ptrAdd .. | .ptrDiff .. | .logAnd .. | .logOr .. | .cond .. | .assign .. | .assignOp .. | .ptrAssignAdd ..
  | .vload .. | .vstore .. | .comma .. | .call .. => intro hw; simp [wordsE] at hw

/-! ## What is made of the words -/

/-- An expression with `fastE`. -/
theorem fast_ok (hc : CtxR chk used gs ctx ctx') (hwf : m.WF) {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {e : Expr}
    (hf : fastE .ilp32 chk e = true) (hok : okE .ilp32 e = true) (hg : ∀ g ∈ gensE .ilp32 e, g ∈ gs) {v : Value} {m1 : Mem}
    {j : Nat} (hj : j ≤ n + 1) (h : evalRv ctx env j e m = .ok (v, m1)) :
    m1 = m ∧ ∃ k x, kindOf e = some k ∧ v = .int k x ∧ wide .ilp32 k = true ∧ DataModel.ilp32.inRange k x ∧
      TWO (loW .ilp32 chk e) (hiW .ilp32 chk e) (rep x) := by
  simp only [fastE, Bool.and_eq_true] at hf
  obtain ⟨rfl, -⟩ := (pure_mem (chk := chk) hc.dm hc.src (env := env) hwf j).2 e v m1 hf.1.1 hok h
  exact ⟨rfl, words_ok hc hwf ih e hf.1.2 hf.1.1 hok hg hj h⟩

theorem cmp_hi {op : DataModel.CmpOp} {x y : Int} (h : ¬ x / 4294967296 = y / 4294967296) :
    DataModel.cmp op (x / 4294967296) (y / 4294967296) = DataModel.cmp op x y := by
  have e : DataModel.cmpBool op (x / 4294967296) (y / 4294967296) = DataModel.cmpBool op x y := by
    cases op <;> simp only [DataModel.cmpBool, decide_eq_decide] <;> omega
  unfold DataModel.cmp; rw [e]

theorem cmp_lo {op : DataModel.CmpOp} {x y : Int} (h : x / 4294967296 = y / 4294967296) :
    DataModel.cmp op (x % 4294967296) (y % 4294967296) = DataModel.cmp op x y := by
  have e : DataModel.cmpBool op (x % 4294967296) (y % 4294967296) = DataModel.cmpBool op x y := by
    cases op <;> simp only [DataModel.cmpBool, decide_eq_decide] <;> omega
  unfold DataModel.cmp; rw [e]

/-- The value of the high word, at the kind of the integer. -/
theorem hi_value {k : IntKind} (hk : wide .ilp32 k = true) {x : Int} (hx : DataModel.ilp32.inRange k x) :
    hiV (DataModel.ilp32.isSigned k) (rep x / 4294967296) = x / 4294967296 := by
  rcases wide_iff.1 hk with rfl | rfl
  · rw [inRange_llong] at hx
    simp only [hiV, DataModel.isSigned, ite_true]
    have e : ((rep x / 4294967296 : Nat) : Int) = x / 4294967296 % 4294967296 := by unfold rep; omega
    have e2 := Int.emod_bmod (x / 4294967296) 4294967296
    rw [e]
    refine e2.trans (bmod_id ?_)
    unfold inI32; omega
  · rw [inRange_ullong] at hx
    simp only [hiV, DataModel.isSigned, Bool.false_eq_true, ite_false]
    unfold rep; omega

/-- **A comparison on words** (§6.5.8, §6.5.9). -/
theorem con_cmpWords (hc : CtxR chk used gs ctx ctx') {op : DataModel.CmpOp} {k : IntKind} (hk : wide .ilp32 k = true)
    {la ha lb hb : Expr} {x y : Int} (hx : DataModel.ilp32.inRange k x) (hy : DataModel.ilp32.inRange k y)
    (h1 : TWO la ha (rep x)) (h2 : TWO lb hb (rep y)) :
    CON (cmpWords op (DataModel.ilp32.isSigned k) la ha lb hb) (.int .int (DataModel.cmp op x y)) := by
  have hi : rep x / 4294967296 = rep y / 4294967296 ↔ x / 4294967296 = y / 4294967296 := by
    rw [← hi_value hk hx, ← hi_value hk hy]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have g1 := hiV_mod (DataModel.ilp32.isSigned k) (rep x / 4294967296)
    have g2 := hiV_mod (DataModel.ilp32.isSigned k) (rep y / 4294967296)
    rw [h, g2] at g1
    have l1 := h1.hi.1
    have l2 := h2.hi.1
    omega
  have ite0 : DataModel.cmp .eq ((rep x / 4294967296 : Nat) : Int) ((rep y / 4294967296 : Nat) : Int) ≠ 0 ↔
      rep x / 4294967296 = rep y / 4294967296 := by
    simp only [DataModel.cmp, DataModel.cmpBool, decide_eq_true_eq]
    split <;> omega
  unfold cmpWords
  refine .cond (.cmp h1.hi.2 h2.hi.2) (fun h => ?_) fun h => ?_
  · rw [← cmp_lo (hi.1 (ite0.1 h)), ← rep_lo, ← rep_lo]; exact .cmp h1.lo.2 h2.lo.2
  · have h : ¬ rep x / 4294967296 = rep y / 4294967296 := fun g => ite0.2 g h
    rw [← cmp_hi (mt hi.2 h), ← hi_value hk hx, ← hi_value hk hy]
    cases DataModel.ilp32.isSigned k with
    | true => simp only [hiV, ite_true]; exact .cmp (h1.hi.toInt hc) (h2.hi.toInt hc)
    | false => simp only [hiV, Bool.false_eq_true, ite_false]; exact .cmp h1.hi.2 h2.hi.2

/-- Both words together are 0 if the integer is. -/
theorem wrd_tst (hc : CtxR chk used gs ctx ctx') {k : IntKind} (hk : wide .ilp32 k = true) {l h : Expr} {x : Int}
    (hx : DataModel.ilp32.inRange k x) (h1 : TWO l h (rep x)) :
    ∃ n, WRD (wop .bor l h) n ∧ (n = 0 ↔ x = 0) := by
  refine ⟨_, .op hc h1.lo h1.hi, ?_⟩
  simp only [uop]
  rw [Nat.or_eq_zero_iff, ← rep_zero hk hx]
  omega

/-- **A conversion to a kind that fits a register** (§6.3.1.2, §6.3.1.3), on words. -/
theorem con_narrowW (hc : CtxR chk used gs ctx ctx') {k kd : IntKind} (hk : wide .ilp32 k = true) (hkd : wide .ilp32 kd = false)
    {l h : Expr} {x : Int} (hx : DataModel.ilp32.inRange k x) (h1 : TWO l h (rep x)) :
    CON (narrowW kd l h) (.int kd (DataModel.ilp32.convert kd x)) := by
  unfold narrowW
  by_cases hb : kd = .bool
  · subst hb
    simp only [beq_self_eq_true, ite_true]
    obtain ⟨n, h2, h3⟩ := wrd_tst hc hk hx h1
    have h4 := Con.cast (s := I) (kd := .bool) hc (.cmp (op := .ne) h2.2 (Wrd.c hc (n := 0) (by decide)).2)
    refine (congrArg (CON _) ?_).mp h4
    congr 1
    simp only [DataModel.convert, DataModel.cmp, DataModel.cmpBool, ite_true]
    by_cases h0 : x = 0
    · have := h3.2 h0; subst this; simp [h0]
    · have := mt h3.1 h0
      simp [h0, this]
  · have hb' : (kd == .bool) = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ite_false]
    have e := convert_low hkd hb x
    by_cases hu : kd = .uint
    · subst hu
      simp only [beq_self_eq_true, ite_true]
      rw [convU, ← rep_lo]; exact h1.lo.2
    · have hu' : (kd == .uint) = false := by simpa using hu
      simp only [hu', Bool.false_eq_true, ite_false]
      have h2 := Con.cast (s := U) (kd := kd) hc h1.lo.2
      rwa [rep_lo, e] at h2

/-- **A wide integer made of its words.** -/
theorem con_pair (hc : CtxR chk used gs ctx ctx') [hL : Spare L {} used gs ctx ctx'] {k : IntKind} (hk : wide .ilp32 k = true)
    {l h : Expr} {x : Int} (hx : DataModel.ilp32.inRange k x) (h1 : TWO l h (rep x))
    (hu : ∀ g ∈ callees (pairE l h), g ∈ used) {f : AllocId → AllocId} {env' : Env} {m' : Mem}
    (he : EnvR f m.allocs.length env env') (hr : RR f m m') : Ev L ctx' env' (pairE l h) m' (PV f m m (.int k x)) := by
  have lx := rep_lt x
  have hul : ∀ g ∈ callees l, g ∈ used := fun g h => hu g (by simp [pairE, callF, callees, calleesL, h])
  have huh : ∀ g ∈ callees h, g ∈ used := fun g h => hu g (by simp [pairE, callF, callees, calleesL, h])
  refine (ev_callF2 hc (hu _ (by simp [pairE, callF, callees])) rfl (h1.lo.2 hul f env' m' he hr) (Q := IR k x)
    (fun f1 m1' hr1 hx1 => h1.hi.2 huh f1 env' m1' (he.at hx1) hr1) ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
  rintro _ _ rfl rfl
  refine ⟨.u (rep x % 4294967296), .u (rep x / 4294967296), pr (rep x), ⟨_, rfl, rfl, ⟨by omega, by omega⟩, rfl⟩,
    ⟨_, _, rfl, by omega⟩, ⟨_, _, rfl, by omega⟩, fun w hw => .ofWide hk hx hw⟩

/-- A conversion that is not done on words. -/
theorem expr_cast {s d : CType} {e : Expr} (hf : ¬ ∃ ks kd, s = .int ks ∧ d = .int kd ∧
    (wide .ilp32 ks && !wide .ilp32 kd && fastE .ilp32 chk e) = true) :
    expr .ilp32 chk (.cast s d e) = castE .ilp32 s d (expr .ilp32 chk e) := by
  by_cases h : ∃ ks kd, s = .int ks ∧ d = .int kd
  · obtain ⟨ks, kd, rfl, rfl⟩ := h
    rw [expr]; exact ite_eq_right fun h => hf ⟨ks, kd, rfl, rfl, h⟩
  · rw [expr]; exact fun ks kd h1 h2 => h ⟨ks, kd, h1, h2⟩

theorem testE_def {c : Expr} : tstE .ilp32 chk c (loW .ilp32 chk c) (hiW .ilp32 chk c) (expr .ilp32 chk c) =
    testE .ilp32 chk c := rfl

/-- **A condition** (§6.8.4.1p2, §6.8.5p4). -/
theorem run_test (hc : CtxR chk used gs ctx ctx') [hL : Spare L {} used gs ctx ctx'] {n : Nat}
    (ih : Sim chk L used gs ctx ctx' n) {c : Expr} (hok : okE .ilp32 c = true)
    (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used) (hg : ∀ g ∈ gensE .ilp32 c, g ∈ gs) {f : AllocId → AllocId}
    {env' : Env} {m' : Mem} (he : EnvR f m.allocs.length env env') (hr : RR f m m') {v : Value} {b : Bool} {m2 m3 : Mem}
    (h : evalRv ctx env n c m = .ok (v, m2)) (ht : truth v m2 = .ok (b, m3)) :
    m3 = m2 ∧ Run L (fun k => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w => act (truth w)) m'
      fun b' m1' => b' = b ∧ PM f m m2 m1' := by
  unfold testE tstE at hu ⊢
  by_cases hf : fastE .ilp32 chk c = true
  · rw [ite_eq_left hf] at hu ⊢
    obtain ⟨rfl, k, x, -, rfl, hk, hx, h1⟩ := fast_ok hc hr.mr.wf ih hf hok hg (Nat.le_succ n) h
    obtain ⟨y, h2, h3⟩ := wrd_tst hc hk hx h1
    cases ht
    refine ⟨rfl, Run.andThen (h2.2 hu f env' m' he hr) ?_⟩
    rintro _ m1' ⟨rfl, h4⟩
    refine .ok (a := ((y : Int) != 0)) (m' := m1') rfl ⟨?_, h4⟩
    by_cases h0 : x = 0
    · rw [h3.2 h0, h0]; rfl
    · have := mt h3.1 h0
      rw [bne_iff_ne.2 h0]; exact bne_iff_ne.2 (by omega)
  · rw [ite_eq_right hf] at hu ⊢
    exact run_scalar hc ((hc.src n).rv hok h) ht hu (ih.rv hok (callees_scalarE hu) hg he hr h)

end

end safecc.Front.Wide
