-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.GenCall

/-!
# The kinds of values

The translation of an expression depends on the kind that `kindOf` gives
it. If an expression of a program in the fragment has a value, the value
has that kind (`src`); arguments fit the parameters, a call gives a value
of the return type, and a function that returns `void` returns no value.
These are facts on the core program only.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

open safecc.Compiler.Kit (bind_ok pure_ok)

/-- The value of a call of the type `fty`. -/
def KTf (fty : CType) (v : Value) : Prop := ∃ r ps va, fty = .function r ps va ∧ KT r v

theorem KR.fit {t : CType} {e : Expr} {v : Value} (hkr : KR e v) (hf : fits .ilp32 t e = true) : Fit t v := by
  rintro k k' x rfl rfl
  unfold fits at hf
  rw [hkr.kind] at hf
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hf
  exact ⟨hf.1, fun h => hf.2.resolve_left (by rw [h]; decide)⟩

section
variable {ctx : Ctx Stmt}

theorem loadVal_kind {t : CType} (ht : tyOk t = true) {p : Pointer} {m m1 : Mem} {v : Value}
    (h : loadVal ctx t p m = .ok (v, m1)) : KT t v ∧ v ≠ .missing := by
  unfold loadVal at h
  obtain ⟨r, m2, h1, h2⟩ := bind_ok h
  obtain ⟨m3, m4, h3, h4⟩ := bind_ok h2
  cases h3
  obtain ⟨bs, m5, h5, h6⟩ := bind_ok h4
  cases t with
  | int k =>
    cases hd : decodeIntVal ctx.dm k bs with
    | error e => simp only [hd] at h6; cases h6
    | ok w =>
      simp only [hd] at h6; cases h6
      rcases Compiler.Kit.decodeIntVal_ok hd with ⟨x, rfl, -⟩ | ⟨x, tg, rfl, hch, -⟩
      · exact ⟨rfl, nofun⟩
      · exact ⟨⟨rfl, hch⟩, nofun⟩
  | pointer q t =>
    obtain ⟨x, m6, h7, h8⟩ := bind_ok h6
    cases h8
    exact ⟨nofun, nofun⟩
  | composite k tg => cases h6; exact ⟨nofun, nofun⟩
  | float k => simp [tyOk] at ht
  | void => cases h6
  | array t n => cases h6
  | function r ps v => cases h6

theorem assignVal_kind {t : CType} (ht : tyOk t = true) {p : Pointer} {m m1 : Mem} {v r : Value}
    (h : assignVal ctx t p v m = .ok (r, m1)) : KT t r ∧ r ≠ .missing := by
  unfold assignVal at h
  obtain ⟨u, m2, h1, h2⟩ := bind_ok h
  exact loadVal_kind ht h2

theorem castVal_kind {d : CType} {v r : Value} {m m1 : Mem} (h : castVal ctx d v m = .ok (r, m1)) (s : CType)
    (e : Expr) : KR (.cast s d e) r := by
  cases d with
  | int k =>
    cases v with
    | int ks x => rw [castVal_int] at h; cases h; rfl
    | ptr p =>
      by_cases hk : k = .bool
      · subst hk
        have e : castVal ctx (.int .bool) (.ptr p) =
          (truth (.ptr p) >>= fun b => pure (.int .bool (if b then 1 else 0)) : Act Value) := rfl
        rw [e] at h
        obtain ⟨b, m3, h1, h2⟩ := bind_ok h
        cases h2; rfl
      · rw [(castVal_ptr_int hk h).1]; rfl
    | byte k' x tg =>
      rw [Compiler.Kit.castVal_int_byte] at h
      split at h
      · rename_i hch; cases h; exact ⟨rfl, hch⟩
      · cases tg <;> cases h; rfl
    | _ => cases k <;> cases h
  | void => have : r = .void := by cases v <;> (cases h; rfl)
            rw [this]; rfl
  | pointer q t =>
    cases v with
    | int ks x => cases h; rfl
    | byte ks x tg => cases tg <;> cases h; rfl
    | ptr p =>
      have e : castVal ctx (.pointer q t) (.ptr p) =
        (match sizeAlign ctx.dm ctx.tenv t with
        | some (_, al) =>
          if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw (.ub .misaligned) else return .ptr p
        | none => return .ptr p : Act Value) := rfl
      rw [e] at h
      cases hz : sizeAlign ctx.dm ctx.tenv t with
      | none => rw [hz] at h; cases h; rfl
      | some z =>
        rw [hz] at h
        simp only at h
        split at h
        · cases h
        · cases h; rfl
    | _ => cases h
  | _ => cases v <;> cases h

theorem unopVal_kind {op : UnOp} {k : IntKind} {v r : Value} {m m1 : Mem}
    (h : unopVal ctx op k v m = .ok (r, m1)) : ∃ x, r = .int k x := by
  unfold unopVal at h
  obtain ⟨x, m3, h3, h4⟩ := bind_ok h
  cases op with
  | neg => obtain ⟨y, m4, -, h5⟩ := bind_ok h4; cases h5; exact ⟨_, rfl⟩
  | bnot => cases h4; exact ⟨_, rfl⟩

theorem truthVal_kind {v r : Value} {m m1 : Mem} (h : truthVal v m = .ok (r, m1)) : ∃ x, r = .int .int x := by
  unfold truthVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  cases h2
  unfold intVal; exact ⟨_, rfl⟩

theorem ptrAddVal_kind {t : CType} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrAddVal ctx t p v m = .ok (r, m1)) : ∃ q, r = .ptr q := by
  unfold ptrAddVal at h
  obtain ⟨n, m2, -, h⟩ := bind_ok h
  obtain ⟨y, m3, -, h⟩ := bind_ok h
  obtain ⟨z, m4, -, h⟩ := bind_ok h
  obtain ⟨q, m5, -, h⟩ := bind_ok h
  cases h; exact ⟨q, rfl⟩

theorem ptrDiffVal_kind {t : CType} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrDiffVal ctx t p v m = .ok (r, m1)) : ∃ x, r = .int .long x := by
  unfold ptrDiffVal at h
  obtain ⟨n, m2, -, h⟩ := bind_ok h
  obtain ⟨y, m3, -, h⟩ := bind_ok h
  simp only at h
  split at h
  · cases h
  · obtain ⟨z, m4, -, h⟩ := bind_ok h
    obtain ⟨q, m5, -, h⟩ := bind_ok h
    split at h <;> cases h
    exact ⟨_, rfl⟩

theorem ptrAssignAddVal_kind {t : CType} {post : Bool} {p old : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrAssignAddVal ctx t post p old v m = .ok (r, m1)) : ∃ q, r = .ptr q := by
  unfold ptrAssignAddVal at h
  obtain ⟨n, m2, -, h⟩ := bind_ok h
  obtain ⟨y, m3, -, h⟩ := bind_ok h
  obtain ⟨z, m4, -, h⟩ := bind_ok h
  obtain ⟨q, m5, -, h⟩ := bind_ok h
  obtain ⟨u, m6, -, h⟩ := bind_ok h
  cases h; exact ⟨_, rfl⟩

theorem volatileLoad_kind {k : IntKind} {p : Pointer} {r : Value} {m m1 : Mem}
    (h : volatileLoad ctx k p m = .ok (r, m1)) : KT (.int k) r := by
  unfold volatileLoad at h
  obtain ⟨y, m2, -, h⟩ := bind_ok h
  simp only at h
  split at h
  · split at h
    · cases h
    · obtain ⟨z, m3, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨x, m4, -, h⟩ := bind_ok h
        obtain ⟨u, m5, -, h⟩ := bind_ok h
        cases h; rfl
      · obtain ⟨x, m4, -, h⟩ := bind_ok h
        obtain ⟨u, m5, -, h⟩ := bind_ok h
        cases h; rfl
  · obtain ⟨z, m3, hl, h⟩ := bind_ok h
    obtain ⟨x, m4, -, h⟩ := bind_ok h
    obtain ⟨u, m5, -, h⟩ := bind_ok h
    cases h; exact (loadVal_kind rfl hl).1

theorem volatileStore_kind {k : IntKind} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : volatileStore ctx k p v m = .ok (r, m1)) : KT (.int k) r := by
  unfold volatileStore at h
  obtain ⟨y, m2, -, h⟩ := bind_ok h
  obtain ⟨z, m3, hz, h⟩ := bind_ok h
  have hc : ∀ x, KT (.int k) (convTag k x v) := fun x => by
    cases v with
    | byte k' y t =>
      unfold asIntFor at hz
      split at hz
      · rename_i hk; exact ⟨rfl, hk⟩
      · cases hz
    | _ => rfl
  simp only at h
  split at h
  · split at h
    · cases h
    · obtain ⟨u, m5, -, h⟩ := bind_ok h
      cases h; exact hc _
  · obtain ⟨u, m4, -, h⟩ := bind_ok h
    obtain ⟨u', m5, -, h⟩ := bind_ok h
    cases h; exact hc _

theorem volatileRead_kind {t : CType} {p : Pointer} {r : Value} {m m1 : Mem}
    (h : volatileRead ctx t p m = .ok (r, m1)) : KT t r := by
  cases t with
  | int k => exact volatileLoad_kind h
  | pointer q t =>
    unfold volatileRead volatilePtrLoad at h
    obtain ⟨y, m2, -, h⟩ := bind_ok h
    obtain ⟨z, m3, -, h⟩ := bind_ok h
    obtain ⟨u, m4, -, h⟩ := bind_ok h
    obtain ⟨w, m5, -, h⟩ := bind_ok h
    cases h; exact fun _ e => by cases e
  | _ => cases h

theorem volatileWrite_kind {t : CType} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : volatileWrite ctx t p v m = .ok (r, m1)) : KT t r := by
  cases t with
  | int k => exact volatileStore_kind h
  | pointer q t =>
    unfold volatileWrite volatilePtrStore at h
    obtain ⟨y, m2, -, h⟩ := bind_ok h
    obtain ⟨z, m3, -, h⟩ := bind_ok h
    obtain ⟨u, m4, -, h⟩ := bind_ok h
    obtain ⟨w, m5, -, h⟩ := bind_ok h
    cases h; exact fun _ e => by cases e
  | _ => cases h

theorem assignOpVal_kind {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {old : Value}
    {v r : Value} {m m1 : Mem} (ho : KT (.int lk) old) (h : assignOpVal ctx lk op ck post p old v m = .ok (r, m1)) :
    KT (.int lk) r := by
  unfold assignOpVal at h
  obtain ⟨o, m0, -, h⟩ := bind_ok h
  obtain ⟨y, m2, -, h⟩ := bind_ok h
  obtain ⟨z, m3, -, h⟩ := bind_ok h
  obtain ⟨u, m4, -, h⟩ := bind_ok h
  cases h
  cases post
  · rfl
  · exact ho

/-- The function that is called has a type compatible with that of the call (§6.5.2.2p9). -/
theorem enterFun_type {fty : CType} {fv : Value} {vs : List Value} {m m1 : Mem} {r : FunDef × Env × List AllocId}
    (h : enterFun ctx fty fv vs m = .ok (r, m1)) : callable r.1.type fty = true ∧ ∃ id, ctx.funcs.lookup id = some r.1 := by
  unfold enterFun at h
  obtain ⟨p, m3, h3, h1⟩ := bind_ok h
  obtain ⟨fd, m2, h4, h2⟩ := bind_ok h1
  obtain ⟨x, m4, h5, h6⟩ := bind_ok h2
  cases h6
  refine ⟨?_, ?_⟩
  · unfold bindParams at h5
    by_cases he : callable fd.type fty = true
    · exact he
    · rw [ite_eq_left (.inl (by simpa using he))] at h5; cases h5
  · unfold lookupFun at h4
    cases hp : p.prov with
    | empty => simp only [hp] at h4; cases h4
    | alloc id =>
      simp only [hp] at h4
      obtain ⟨m5, m6, e1, h4⟩ := bind_ok h4
      cases e1
      cases hfu : ctx.funcs.lookup id with
      | none => simp only [hfu] at h4; cases h4
      | some fd' =>
        refine ⟨id, ?_⟩
        rw [hfu]
        cases ha : m3.allocs[id]? with
        | none => simp only [hfu, ha] at h4; cases h4
        | some a =>
          simp only [hfu, ha] at h4
          split at h4
          · obtain ⟨u, m7, e2, h4⟩ := bind_ok h4
            cases h4; rfl
          · cases h4

theorem leaveFun_kind {fd : FunDef} (hok : okFn .ilp32 ctx.tenv ctx.mainName fd = true) {ids : List AllocId} {o : Outcome}
    (hrv : ∀ v, o = .ret (some v) → fd.ret ≠ .void) {m m1 : Mem} {v : Value}
    (h : leaveFun ctx fd ids o m = .ok (v, m1)) : KT fd.ret v := by
  simp only [okFn, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hro, hrt⟩, -⟩, -⟩, hmain⟩ := hok
  unfold leaveFun at h
  obtain ⟨u, m2, -, h⟩ := bind_ok h
  obtain ⟨u', m3, -, h⟩ := bind_ok h
  have hnone : (if fd.ret == .void then pure .void else if fd.name == ctx.mainName then pure (.int .int 0)
      else pure .missing : Act Value) m3 = .ok (v, m1) → KT fd.ret v := by
    intro h
    split at h
    · rename_i hv; cases h
      have hv : fd.ret = .void := by simpa using hv
      rw [hv]; exact nofun
    · split at h
      · rename_i hmn; cases h
        rcases Bool.or_eq_true _ _ ▸ hmain with h | h
        · have hmn : fd.name = ctx.mainName := by simpa using hmn
          rw [hmn] at h; simp at h
        · exact (by simpa using h : fd.ret = I)
      · cases h; trivial
  cases o with
  | normal => exact hnone h
  | ret o =>
    cases o with
    | none => exact hnone h
    | some w =>
      obtain ⟨x, m4, h1, h2⟩ := bind_ok h
      obtain ⟨hwv, -⟩ := pure_ok h2
      subst hwv
      have hv := hrv w rfl
      revert h1 hro hv
      cases fd.ret with
      | int k =>
        intro hro h1 hv
        cases w with
        | int k' x =>
          by_cases hk : k' = k
          · subst hk; rfl
          · unfold retCheck at h1; simp only [hk, ite_false] at h1; cases h1
        | byte k' x tg =>
          by_cases hk : k' = k ∧ k.isChar = true
          · obtain ⟨rfl, hch⟩ := hk; exact ⟨rfl, hch⟩
          · unfold retCheck at h1; simp only [hk, ite_false] at h1; cases h1
        | _ => cases h1
      | pointer q t => intro hro h1 hv; cases w <;> first | (cases h1; done) | exact nofun
      | composite k tg => intro hro h1 hv; cases w <;> first | (cases h1; done) | exact nofun
      | void => intro _ _ hv; exact absurd rfl hv
      | _ => intro hro; simp [retOk] at hro
  | brk => cases h
  | cont => cases h
  | goto l => cases h

/-- What holds of all evaluations with the fuel `n`. -/
structure Src (ctx : Ctx Stmt) (n : Nat) : Prop where
  rv : ∀ {env : Env} {e : Expr} {m m1 : Mem} {v : Value}, okE .ilp32 e = true →
    evalRv ctx env n e m = .ok (v, m1) → KR e v
  args : ∀ {env : Env} {es : List Expr} {m m1 : Mem} {vs : List Value}, okEs .ilp32 es = true →
    evalArgs ctx env n es m = .ok (vs, m1) → ∀ ps, fitsAll .ilp32 ps es = true → Fits ps vs
  call : ∀ {fty : CType} {fv : Value} {vs : List Value} {m m1 : Mem} {v : Value}, tyOk fty = true →
    callFun ctx n fty fv vs m = .ok (v, m1) → KTf fty v
  exec : ∀ {rv : Bool} {env : Env} {s : Stmt} {tgt : Option Label} {m m1 : Mem} {o : Outcome},
    okS .ilp32 ctx.tenv rv s = true → execStmt ctx env n s tgt m = .ok (o, m1) → ∀ v, o = .ret (some v) → rv = true

theorem src_step (hf : ∀ id fd, ctx.funcs.lookup id = some fd → Dummy fd ∨ okFn .ilp32 ctx.tenv ctx.mainName fd = true)
    {n : Nat} (ih : Src ctx n) : Src ctx (n + 1) where
  rv := fun {env e m m1 v} hok h => by
    cases e with
    | intConst k x =>
      rw [evalRv] at h
      obtain ⟨-, rfl, -⟩ := constVal_ok (act_ok h); rfl
    | nullPtr t => rw [evalRv] at h; cases h; rfl
    | funcAddr g => rw [evalRv] at h; obtain ⟨-, p, rfl⟩ := funcVal_ok (act_ok h); rfl
    | load t e =>
      rw [evalRv] at h
      simp only [okE, Bool.and_eq_true] at hok
      obtain ⟨q, m2, -, h2⟩ := bindM_ok h
      exact kr_of (by cases t <;> rfl) (loadVal_kind hok.1 (act_ok h2)).1
    | addrOf e | decay e =>
      rw [evalRv] at h; obtain ⟨q, m2, -, h2⟩ := bindM_ok h; cases h2; rfl
    | unop op k e =>
      rw [evalRv] at h; obtain ⟨q, m2, -, h2⟩ := bindM_ok h
      obtain ⟨x, rfl⟩ := unopVal_kind (act_ok h2); rfl
    | lnot e =>
      rw [evalRv] at h; obtain ⟨q, m2, -, h2⟩ := bindM_ok h
      have h2 := act_ok h2
      unfold lnotVal at h2
      obtain ⟨b, m3, h3, h4⟩ := bind_ok h2
      cases h4; rfl
    | binop op k a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨v2, m4, -, h⟩ := bindM_ok h
      obtain ⟨-, _, _, _, -, -, -, rfl⟩ := binopVal_ok (act_ok h); rfl
    | cmp op k a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨v2, m4, -, h⟩ := bindM_ok h
      obtain ⟨-, _, -, rfl⟩ := cmpVal_ok (act_ok h); rfl
    | ptrCmp op a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨v2, m4, -, h⟩ := bindM_ok h
      obtain ⟨-, _, rfl⟩ := ptrCmpVal_ok (act_ok h); rfl
    | ptrAdd t a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨v2, m4, -, h⟩ := bindM_ok h
      obtain ⟨_, rfl⟩ := ptrAddVal_kind (act_ok h); rfl
    | ptrDiff t a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨v2, m4, -, h⟩ := bindM_ok h
      obtain ⟨_, rfl⟩ := ptrDiffVal_kind (act_ok h); rfl
    | cast s d e =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      exact castVal_kind (act_ok h) s e
    | logAnd a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨c, m3, -, h⟩ := bindM_ok h
      cases c with
      | true =>
        obtain ⟨v2, m4, -, h⟩ := bindM_ok h
        obtain ⟨x, rfl⟩ := truthVal_kind (act_ok h); rfl
      | false => cases h; rfl
    | logOr a b =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨c, m3, -, h⟩ := bindM_ok h
      cases c with
      | false =>
        obtain ⟨v2, m4, -, h⟩ := bindM_ok h
        obtain ⟨x, rfl⟩ := truthVal_kind (act_ok h); rfl
      | true => cases h; rfl
    | cond c a b =>
      rw [evalRv] at h
      simp only [okE, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨t, m3, -, h⟩ := bindM_ok h
      cases t with
      | true => exact (ih.rv hok.1.2 h).eq (by rw [kindOf])
      | false => exact (ih.rv hok.2 h).eq (by rw [kindOf]; exact hok.1.1.1)
    | assign t l r =>
      rw [evalRv] at h
      simp only [okE, Bool.and_eq_true] at hok
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨c, m3, -, h⟩ := bindM_ok h
      exact kr_of (by cases t <;> rfl) (assignVal_kind hok.1.1.1 (act_ok h)).1
    | assignOp lk op ck post l r =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨c, m3, -, h⟩ := bindM_ok h
      obtain ⟨o, m4, ho, h⟩ := bindM_ok h
      exact kr_of (t := .int lk) rfl (assignOpVal_kind (loadVal_kind rfl (act_ok ho)).1 (act_ok h))
    | ptrAssignAdd t post l r =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨c, m3, -, h⟩ := bindM_ok h
      obtain ⟨o, m4, -, h⟩ := bindM_ok h
      obtain ⟨x, rfl⟩ := ptrAssignAddVal_kind (act_ok h); rfl
    | vload k e =>
      rw [evalRv] at h
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      exact kr_of (by cases k <;> rfl) (volatileRead_kind (act_ok h))
    | vstore k l r =>
      rw [evalRv] at h
      simp only [okE, Bool.and_eq_true] at hok
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨c, m3, h1, h⟩ := bindM_ok h
      exact kr_of (by cases k <;> rfl) (volatileWrite_kind (act_ok h))
    | comma a b =>
      rw [evalRv] at h
      simp only [okE, Bool.and_eq_true] at hok
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      exact (ih.rv hok.2 h).eq (by rw [kindOf])
    | call t g args =>
      rw [evalRv] at h
      simp only [okE, Bool.and_eq_true] at hok
      obtain ⟨v1, m2, -, h⟩ := bindM_ok h
      obtain ⟨vs, m3, -, h⟩ := bindM_ok h
      obtain ⟨r, ps, va, rfl, hk⟩ := ih.call hok.1.1.1 h
      cases v with
      | int k x => obtain rfl : r = .int k := hk; rfl
      | byte k x tg => obtain ⟨rfl, hch⟩ := hk; exact ⟨rfl, hch⟩
      | missing => trivial
      | _ =>
        have hk : ∀ k, r ≠ .int k := hk
        cases r <;> first | exact absurd rfl (hk _) | rfl
    | var x | deref e | member e k tg fd => rw [evalRv] at h; cases h
  args := fun {env es m m1 vs} hok h ps hps => by
    cases es with
    | nil => rw [evalArgs] at h; cases h; cases ps <;> trivial
    | cons e es =>
      rw [evalArgs] at h
      simp only [okEs, Bool.and_eq_true] at hok
      obtain ⟨v, m2, h1, h⟩ := bindM_ok h
      obtain ⟨vs', m3, h2, h⟩ := bindM_ok h
      cases h
      cases ps with
      | nil => trivial
      | cons t ts =>
        simp only [fitsAll, Bool.and_eq_true] at hps
        exact ⟨(ih.rv hok.1 h1).fit hps.1, ih.args hok.2 h2 ts hps.2⟩
  call := fun {fty fv vs m m1 v} hty h => by
    rw [callFun] at h
    obtain ⟨r, m2, h1, h3⟩ := bindM_ok h
    obtain ⟨o, m3, h2, h4⟩ := bindM_ok h3
    clear h h3
    obtain ⟨hfe, id, hid⟩ := enterFun_type (act_ok h1)
    rcases hf id _ hid with hd | hok
    · exfalso
      rw [hd.tyOk hfe] at hty
      cases hty
    · have hs : okS .ilp32 ctx.tenv (r.1.ret != .void) r.1.body = true := by
        simp only [okFn, Bool.and_eq_true] at hok; exact hok.1.2
      have hk := leaveFun_kind hok (fun v hv => by simpa using ih.exec hs h2 v hv) (act_ok h4)
      cases fty with
      | function r' ps va => exact ⟨_, _, _, rfl, (KT.same (callable_ret hfe)).1 hk⟩
      | _ => simp [Fun.type, callable] at hfe
  exec := fun {rv env s tgt m m1 o} hok h v hv => by
    subst hv
    -- a `goto` handler runs the statement again
    have hwrap : ∀ {d : M Outcome}, (d >>= fun o =>
        match o with
        | .goto l => if s.catches l then execStmt ctx env n s (some (.named l)) else pure o
        | o => pure o) m = .ok (.ret (some v), m1) → (∀ {m2}, d m = .ok (.ret (some v), m2) → rv = true) →
        rv = true := fun {d} h hd => by
      obtain ⟨o, m2, h1, h2⟩ := bindM_ok h
      cases o with
      | goto l =>
        simp only at h2
        split at h2
        · exact ih.exec hok h2 v rfl
        · cases h2
      | _ => cases h2 <;> exact hd h1
    -- what a loop does after its body, and what a sequence does after its first part
    have hafter : ∀ {b : Stmt} {t : Option Label} {k : M Outcome} {m m2 : Mem}, okS .ilp32 ctx.tenv rv b = true →
        (execStmt ctx env n b t >>= fun o =>
          match o with
          | .normal | .cont => k
          | .brk => pure .normal
          | o => pure o) m = .ok (.ret (some v), m2) →
        (∀ {m3}, k m3 = .ok (.ret (some v), m2) → rv = true) → rv = true := fun {b t k m m2} hb h hk => by
      obtain ⟨o, m3, h1, h2⟩ := bindM_ok h
      cases o with
      | normal => exact hk h2
      | cont => exact hk h2
      | brk => cases h2
      | _ => cases h2 <;> exact ih.exec hb h1 v rfl
    have hseq : ∀ {a b : Stmt} {t : Option Label} {m m2 : Mem}, okS .ilp32 ctx.tenv rv a = true → okS .ilp32 ctx.tenv rv b = true →
        (execStmt ctx env n a t >>= fun o =>
          match o with
          | .normal => execStmt ctx env n b none
          | o => pure o) m = .ok (.ret (some v), m2) → rv = true := fun {a b t m m2} ha hb h => by
      obtain ⟨o, m3, h1, h2⟩ := bindM_ok h
      cases o with
      | normal => exact ih.exec hb h2 v rfl
      | _ => cases h2 <;> exact ih.exec ha h1 v rfl
    rw [execStmt.eq_def] at h
    refine hwrap h fun {m2} h => ?_
    have hstep : ∀ {st : Option Expr} {c : Option Expr} {b : Stmt} {m2 m3 : Mem},
        okS .ilp32 ctx.tenv rv (.for c st b) = true → (match st with
          | some st' => do
            let _ ← evalRv ctx env n st'
            execStmt ctx env n (.for c st b) none
          | none => execStmt ctx env n (.for c st b) none : M Outcome) m3 = .ok (.ret (some v), m2) → rv = true :=
      fun {st c b m2 m3} hs h => by
        cases st with
        | none => exact ih.exec hs h v rfl
        | some st => obtain ⟨x, m4, -, h⟩ := bindM_ok h; exact ih.exec hs h v rfl
    cases s with
    | skip => cases tgt <;> cases h
    | expr e =>
      cases tgt with
      | none => obtain ⟨x, m3, -, h⟩ := bindM_ok h; cases h
      | some l => cases h
    | seq a b =>
      simp only [okS, Bool.and_eq_true] at hok
      cases tgt with
      | none => exact hseq hok.1 hok.2 h
      | some l =>
        simp only at h
        split at h
        · exact hseq hok.1 hok.2 h
        · exact ih.exec hok.2 h v rfl
    | ite c a b =>
      simp only [okS, Bool.and_eq_true] at hok
      cases tgt with
      | none =>
        obtain ⟨x, m3, -, h⟩ := bindM_ok h
        obtain ⟨t, m4, -, h⟩ := bindM_ok h
        cases t with
        | true => exact ih.exec hok.1.2 h v rfl
        | false => exact ih.exec hok.2 h v rfl
      | some l =>
        simp only at h
        by_cases hl : a.hasLabel l = true
        · rw [ite_eq_left hl] at h; exact ih.exec hok.1.2 h v rfl
        · rw [ite_eq_right hl] at h; exact ih.exec hok.2 h v rfl
    | «while» c b =>
      have hb : okS .ilp32 ctx.tenv rv b = true := by simp only [okS, Bool.and_eq_true] at hok; exact hok.2
      cases tgt with
      | none =>
        obtain ⟨x, m3, -, h⟩ := bindM_ok h
        obtain ⟨t, m4, -, h⟩ := bindM_ok h
        cases t with
        | true => exact hafter hb h fun h => ih.exec hok h v rfl
        | false => cases h
      | some l => exact hafter hb h fun h => ih.exec hok h v rfl
    | doWhile b c =>
      have hb : okS .ilp32 ctx.tenv rv b = true := by simp only [okS, Bool.and_eq_true] at hok; exact hok.2
      refine hafter hb h fun h => ?_
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨t, m4, -, h⟩ := bindM_ok h
      cases t with
      | true => exact ih.exec hok h v rfl
      | false => cases h
    | «for» c st b =>
      have hb : okS .ilp32 ctx.tenv rv b = true := by simp only [okS, Bool.and_eq_true] at hok; exact hok.2
      cases c with
      | none => exact hafter hb h fun h => hstep hok h
      | some c =>
        cases tgt with
        | none =>
          obtain ⟨x, m3, -, h⟩ := bindM_ok h
          obtain ⟨t, m4, -, h⟩ := bindM_ok h
          cases t with
          | true => exact hafter hb h fun h => hstep hok h
          | false => cases h
        | some l => exact hafter hb h fun h => hstep hok h
    | «break» => cases tgt <;> cases h
    | «continue» => cases tgt <;> cases h
    | «return» e =>
      cases tgt with
      | none =>
        cases e with
        | none => cases h
        | some e => simp only [okS, Bool.and_eq_true] at hok; exact hok.1
      | some l => cases e <;> cases h
    | block ds b =>
      simp only [okS, Bool.and_eq_true] at hok
      obtain ⟨x, m3, -, h⟩ := bindM_ok h
      obtain ⟨o, m4, h1, h⟩ := bindM_ok h
      obtain ⟨u, m5, -, h⟩ := bindM_ok h
      cases h
      exact ih.exec hok.2 h1 v rfl
    | labeled l s =>
      simp only [okS] at hok
      cases tgt with
      | none => exact ih.exec hok h v rfl
      | some l' => exact ih.exec hok h v rfl
    | switch k e b =>
      simp only [okS, Bool.and_eq_true] at hok
      have hsw : ∀ {l : Label} {m m2 : Mem}, (execStmt ctx env n b (some l) >>= fun o =>
          match o with
          | .brk => pure .normal
          | o => pure o) m = .ok (.ret (some v), m2) → rv = true := fun h => by
        obtain ⟨o, m3, h1, h2⟩ := bindM_ok h
        cases o with
        | brk => cases h2
        | _ => cases h2 <;> exact ih.exec hok.2 h1 v rfl
      cases tgt with
      | none =>
        obtain ⟨x, m3, -, h⟩ := bindM_ok h
        obtain ⟨t, m4, -, h⟩ := bindM_ok h
        cases t with
        | none => cases h
        | some l => exact hsw h
      | some l => exact hsw h
    | goto l => cases tgt <;> cases h
    | uninit x t =>
      cases tgt with
      | none => obtain ⟨x, m3, -, h⟩ := bindM_ok h; cases h
      | some l => cases h

/-- **Values have the kinds that the translation takes them to have.** -/
theorem src (hf : ∀ id fd, ctx.funcs.lookup id = some fd → Dummy fd ∨ okFn .ilp32 ctx.tenv ctx.mainName fd = true) :
    ∀ n, Src ctx n
  | 0 => { rv := fun _ h => (by rw [evalRv] at h; cases h)
           args := fun _ h => (by rw [evalArgs] at h; cases h)
           call := fun _ h => (by rw [callFun] at h; cases h)
           exec := fun _ h => (by rw [execStmt] at h; cases h) }
  | n + 1 => src_step hf (src hf n)

end

end safecc.Front.Wide
