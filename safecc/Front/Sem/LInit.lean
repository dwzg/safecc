-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabStatic

/-!
# The initializations of the objects with static storage duration succeed

`lunit` checks that each constant initializer is evaluated without an
undefined behaviour (`linitC`, §6.6p11, §6.7.9p4): `lcrun` evaluates its
constant expressions without a memory. Here that evaluation is shown to
be what `qrun` does in a memory in which the objects of the unit are
where `lcrun` takes them to be (`LMemOk`), and the initializations of the
surface semantics then succeed (`linitObjs_ok`).
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel} {ptrs : String → Pointer} {tab : String → Option (Nat × Nat)}
  {fns : List String}

/-- The memory `m` has the objects of `tab` at their pointers `ptrs`
(§6.2.4p2, p3): each an object of its own of at least its size, alive
and writable (§6.7.3p6: the `const` ones are placed in read-only storage
after they are initialized), aligned for its type (§6.2.8p1), whose
bytes are addresses; and the functions `fns`, each with an allocation of
its own (§6.2.4p2). The memory is well formed. -/
def LMemOk (dm : DataModel) (ptrs : String → Pointer) (tab : String → Option (Nat × Nat))
    (fns : List String) (m : Mem) : Prop :=
  m.WF ∧ (∀ g ∈ fns, ∃ (i : Nat) (a : Allocation), m.allocs[i]? = some a ∧ a.kind = .function g) ∧ ∀ y sz al, tab y = some (sz, al) → ∃ id a, (ptrs y).prov = .alloc id ∧
    m.allocs[id]? = some a ∧ a.base = (ptrs y).addr ∧ sz ≤ a.size ∧ a.live = true ∧
    a.kind = .object ∧ a.readOnly = false ∧ (ptrs y).addr % max al 1 = 0 ∧
    (ptrs y).addr + sz < 2 ^ (8 * dm.sizeofPointer)

theorem fnAtFrom_of {g : String} : ∀ {as : List Allocation} (n : Nat) {i : Nat} {a : Allocation},
    as[i]? = some a → a.kind = .function g → ∃ p, fnAtFrom g as n = some p
  | [], _, i, _, h, _ => by simp at h
  | b :: as, n, i, a, h, hk => by
    simp only [fnAtFrom]
    split
    · exact ⟨_, rfl⟩
    · rename_i hb
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h; exact absurd hk hb
      | succ i => exact fnAtFrom_of (n + 1) (by simpa using h) hk

/-- The value `v` of the semantics is the value `c` of `lcrun`. -/
def LCRel (ptrs : String → Pointer) (tab : String → Option (Nat × Nat)) : LCV → SV → Prop
  | .int x, v => v = .int x
  | .obj y off, v => ∃ sz al, tab y = some (sz, al) ∧ off ≤ sz ∧
      v = .ptr ⟨(ptrs y).prov, (ptrs y).addr + off⟩
  | .addr a z, v => ∃ q, v = .ptr q ∧ q.addr = a ∧ (z = true → q.prov = .empty)
  | .fn _, v => ∃ q, v = .ptr q
  | .flt k b, v => v = .flt k b

section
variable {σ : PEnv}

theorem lcconv_ok {c : Option Cl} {v w : LCV} (h : lcconv c v = some w) :
    w = v ∧ ∀ m sv, qconv dm σ c (sv, m, {}) = .ok (sv, m, {}) := by
  unfold lcconv at h
  rcases c with _ | ⟨t, q⟩ | t
  · cases h
    exact ⟨rfl, fun m sv => by simp [qconv, vjoin, lconv, rdOf, vrdOf, vrdMem, lift, Except.mapError, bind, Except.bind, pure, Except.pure]⟩
  · cases t <;> simp at h
    cases h
    exact ⟨rfl, fun m sv => by simp [qconv, vjoin, lconv, rdOf, vrdOf, vrdMem, lift, Except.mapError, bind, Except.bind, pure, Except.pure]⟩
  · cases h
    exact ⟨rfl, fun m sv => by simp [qconv, vjoin, lconv, rdOf, vrdOf, vrdMem, lift, Except.mapError, bind, Except.bind, pure, Except.pure]⟩

theorem LMemOk.at {m : Mem} (hm : LMemOk dm ptrs tab fns m) {y : String} {sz al : Nat}
    (h : tab y = some (sz, al)) : ∃ id a, (ptrs y).prov = .alloc id ∧
    m.allocs[id]? = some a ∧ a.base = (ptrs y).addr ∧ sz ≤ a.size ∧ a.live = true ∧
    a.kind = .object ∧ a.readOnly = false ∧ (ptrs y).addr % max al 1 = 0 ∧
    (ptrs y).addr + sz < 2 ^ (8 * dm.sizeofPointer) := hm.2.2 y sz al h

theorem padd_of {m : Mem} {t : CType} {p : Pointer} {n : Int} {v : SV}
    (h : (SV.ptr <$> m.ptrAdd p n (szOf dm σ.tags t) : Except UB SV) = .ok v) : padd dm σ m t p n = .ok v := by
  unfold padd
  cases hq : m.ptrAdd p n (szOf dm σ.tags t) with
  | error e => rw [hq] at h; cases h
  | ok q => rw [hq] at h; rw [Mem.move_of hq]; exact h

theorem lcadd_ok {m : Mem} (hm : LMemOk dm ptrs tab fns m) {t : CType} {v w : LCV} {n : Int}
    {sv : SV} (h : lcadd dm σ.tags tab t v n = some w) (hv : LCRel ptrs tab v sv) :
    ∃ sv', padd dm σ m t sv.toPtr n = .ok sv' ∧ LCRel ptrs tab w sv' := by
  unfold lcadd at h
  rcases v with x | ⟨y, off⟩ | a | g | _
  · cases h
  · obtain ⟨sz, al, hy, hoff, rfl⟩ := hv
    simp only [hy] at h
    split at h
    · rename_i hb
      cases h
      obtain ⟨id, a, hp, ha, hb', hsz, hl, hk, -⟩ := hm.at hy
      refine ⟨_, ?_, sz, al, hy, by omega, rfl⟩
      refine padd_of ?_
      simp only [Mem.ptrAdd, Mem.objectOf, SV.toPtr, hp, ha, hl, hk, bind, Except.bind,
        Functor.map, Except.map, pure, Except.pure]
      have e1 : ¬ ((ptrs y).addr + off < a.base ∨ a.base + a.size < (ptrs y).addr + off) := by omega
      have e2 : ¬ (((ptrs y).addr + off : Nat) + n * (szOf dm σ.tags t : Int) < (a.base : Int) ∨
          (a.base : Int) + a.size < ((ptrs y).addr + off : Nat) + n * (szOf dm σ.tags t : Int)) := by
        omega
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, e1, e2]
      simp only [Except.ok.injEq, SV.ptr.injEq, Pointer.mk.injEq, true_and]
      omega
    · cases h
  · cases h
  · cases h
  · cases h

theorem lcpconv_ok {m : Mem} (hm : LMemOk dm ptrs tab fns m) {E : TypeEnv} {t : CType} {v w : LCV}
    {sv : SV} (h : lcpconv dm E tab t v = some w) (hv : LCRel ptrs tab v sv) :
    ∃ sv', pconv dm E t m sv = .ok sv' ∧ LCRel ptrs tab w sv' := by
  rcases v with x | ⟨y, off⟩ | a | g | _
  · simp only [lcpconv, Option.some.injEq] at h
    subst h
    cases hv
    refine ⟨_, rfl, _, rfl, intToPtr_addr _ _, fun h0 => ?_⟩
    simp only [beq_iff_eq] at h0
    simp only [Mem.intToPtr, SV.toInt, h0, ↓reduceIte]; rfl
  · obtain ⟨sz, al0, hy, hoff, rfl⟩ := hv
    rcases hs : sizeAlign dm E t with _ | ⟨n, al⟩
    · simp only [lcpconv, hs, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp [pconv, hs, pure, Except.pure], sz, al0, hy, hoff, rfl⟩
    · by_cases hc : al = 0 ∨ (0 < al0 ∧ al0 % al = 0 ∧ off % al = 0)
      · simp only [lcpconv, hs, hy, hc, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨_, ?_, sz, al0, hy, hoff, rfl⟩
        obtain ⟨-, -, -, -, -, -, -, -, -, hal, -⟩ := hm.at hy
        have : ¬ (al ≠ 0 ∧ ((ptrs y).addr + off) % al ≠ 0) := by
          rintro ⟨h0, h1⟩
          rcases hc with hc | ⟨h2, h3, h4⟩
          · exact h0 hc
          · rw [Nat.max_eq_left h2] at hal
            exact h1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_add
              (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero hal))
              (Nat.dvd_of_mod_eq_zero h4)))
        simp only [pconv, hs]
        split
        · rename_i h'
          exact absurd ⟨h'.2.1, h'.2.2⟩ this
        · rfl
      · simp [lcpconv, hs, hy, hc] at h
  · obtain ⟨q, rfl, rfl, hz⟩ := hv
    rcases hs : sizeAlign dm E t with _ | ⟨n, al⟩
    · simp only [lcpconv, hs, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp [pconv, hs, pure, Except.pure], q, rfl, rfl, hz⟩
    · by_cases hc : al = 0 ∨ q.addr % al = 0
      · simp only [lcpconv, hs, hc, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨_, ?_, q, rfl, rfl, hz⟩
        simp only [pconv, hs]
        split
        · rename_i h'
          omega
        · rfl
      · simp [lcpconv, hs, hc] at h
  · rcases hs : sizeAlign dm E t with _ | ⟨n, al⟩
    · simp only [lcpconv, hs, Option.isNone_none, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨p, rfl⟩ := hv
      exact ⟨_, by simp [pconv, hs, pure, Except.pure], p, rfl⟩
    · simp [lcpconv, hs] at h
  · cases h

theorem lcmem_ok (hm : ∀ y sz al, tab y = some (sz, al) →
      (ptrs y).addr + sz < 2 ^ (8 * dm.sizeofPointer)) {v w : LCV} {o : Nat} {sv : SV}
    (h : lcmem dm tab v o = some w) (hv : LCRel ptrs tab v sv) :
    LCRel ptrs tab w
      (.ptr { sv.toPtr with addr := (sv.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) }) := by
  rcases v with x | ⟨y, off⟩ | a | g | _
  · cases h
  · obtain ⟨sz, al, hy, hoff, rfl⟩ := hv
    by_cases hc : off + o ≤ sz
    · simp only [lcmem, hy, hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      have := hm y sz al hy
      refine ⟨sz, al, hy, hc, ?_⟩
      simp only [SV.toPtr, SV.ptr.injEq, Pointer.mk.injEq, true_and]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp [lcmem, hy, hc] at h
  · obtain ⟨q, rfl, rfl, hz⟩ := hv
    simp only [lcmem, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, rfl, hz⟩
  · cases h
  · cases h

theorem qmapM_of {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB (SV × Mem)}
    {m m1 m2 : Mem} {v w : SV} {f : BFoot} (h1 : r m = .ok (v, m1, f)) (h2 : g m1 v = .ok (w, m2)) :
    qmapM r g m = .ok (w, m2, f) := by
  simp [qmapM, h1, h2, lift, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem union_empty : BFoot.union {} {} = {} := rfl
theorem seq_empty : BFoot.seq {} {} = {} := rfl

theorem lqbin_of {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → SV → Except UB SV}
    {m : Mem} {v1 v2 w : SV} (h1 : r1 m = .ok (v1, m, {})) (h2 : r2 m = .ok (v2, m, {}))
    (hg : g m v1 v2 = .ok w) : qbin r1 r2 g m = .ok (w, m, {}) := by
  simp [qbin, h1, h2, hg, BFoot.clash, meets, lift, Except.mapError, bind, Except.bind, pure,
    Except.pure, union_empty]

theorem qseq_of {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {v : SV}
    (h1 : r m = .ok (v, m, {})) : qseq {} r m = .ok (v, m, {}) := by
  simp [qseq, h1, bind, Except.bind, pure, Except.pure, seq_empty]

theorem fltOf_none {c : Option Cl} (h : (fltOf c).isSome = false) : ∀ k, c.map Cl.vt ≠ some (.float k) := by
  intro k e
  simp [fltOf, e] at h

theorem qtest_np {c : Option Cl} {st : FpStore} (hc : ∀ q t, c.map Cl.vt ≠ some (.pointer q t))
    (hf : ∀ k, c.map Cl.vt ≠ some (.float k)) (r : Mem → Except Err (SV × Mem × BFoot)) : qtest dm st c r = r := by
  unfold qtest
  split
  · rename_i h; exact absurd h (hc _ _)
  · rename_i h; exact absurd h (hf _)
  · rfl

theorem val_of {e : Ast.Expr} {m : Mem} {sv : SV} {v w : LCV}
    (hr : qrun dm σ m e = .ok (sv, m, {})) (hc : lcconv (qty dm σ e) v = some w) :
    (qrun dm σ m e >>= qconv dm σ (qty dm σ e)) = .ok (sv, m, {}) ∧ w = v := by
  obtain ⟨rfl, hq⟩ := lcconv_ok (σ := σ) (dm := dm) hc
  rw [hr]
  exact ⟨hq m sv, rfl⟩

theorem LCRel.num {ptrs : String → Pointer} {tab : String → Option (Nat × Nat)} {v : LCV} {sv : SV}
    (h : LCRel ptrs tab v sv) : sv.num = .ok sv := by
  cases v with
  | int x => cases h; rfl
  | obj y off => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  | addr a z => obtain ⟨_, rfl, _⟩ := h; rfl
  | fn f => obtain ⟨_, rfl⟩ := h; rfl
  | flt k b => cases h; rfl

theorem lcptr_ok {m : Mem} (hm : LMemOk dm ptrs tab fns m) {t : CType} {c : Option Cl}
    {r : Mem → Except Err (SV × Mem × BFoot)} {v w : LCV} {sv : SV}
    (h : lcptr dm σ.tags tab t c (some v) = some w) (hr : r m = .ok (sv, m, {}))
    (hv : LCRel ptrs tab v sv) :
    ∃ sv', ptrConvRun dm σ t c r m = .ok (sv', m, {}) ∧ LCRel ptrs tab w sv' := by
  rcases hc : c.map Cl.vt with _ | vt
  · have h1 : v = w := by
      unfold lcptr at h
      rw [hc] at h
      cases t <;> exact Option.some.inj h
    subst h1
    refine ⟨sv, ?_, hv⟩
    unfold ptrConvRun
    rw [hc]
    cases t <;> first | exact hr | exact qnumFor_of hr hv.num
  by_cases hf : fltConv t vt = true
  · -- of a floating type: no conversion, as the types are the same
    have h1 : t = vt ∧ v = w := by
      unfold lcptr at h
      rw [hc] at h
      cases t <;> cases vt <;> first | (cases hf; done) |
        (simp only [hf, Bool.true_and] at h
         split at h
         · cases h
         · rename_i hn
           exact ⟨by simpa using hn, Option.some.inj h⟩)
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨sv, ?_, hv⟩
    rw [ptrConvRun_flt _ hc hf]
    refine qbind_ok.2 ⟨_, qnum_of hr hv.num, ?_⟩
    have hn : convOp t (sv.cst t) = none := by
      cases t <;> first | (cases hf; done) | rfl | simp [SV.cst, convOp]
    simp only [hn]
    rfl
  replace hf : fltConv t vt = false := by simpa using hf
  by_cases hp : ∃ q a, t = .pointer q a
  · obtain ⟨q, a, rfl⟩ := hp
    unfold lcptr at h
    unfold ptrConvRun
    rw [hc] at h ⊢
    rcases vt with _ | _ | _ | ⟨r', b⟩ | _ | _ | _
    all_goals try (simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                   subst h; exact ⟨sv, hr, hv⟩)
    simp only at h ⊢
    by_cases he : CType.pointer r' b = CType.pointer q a
    · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      exact ⟨sv, hr, hv⟩
    · simp only [he, ↓reduceIte, Option.bind_some] at h ⊢
      obtain ⟨sv', h1, h2⟩ := lcpconv_ok hm h hv
      exact ⟨sv', qmap_of hr h1, h2⟩
  · have hp' : ∀ q a, t ≠ .pointer q a := fun q a e => hp ⟨q, a, e⟩
    have hnp : ∀ k q a, t = .int k → vt ≠ .pointer q a := by
      rintro k q a rfl rfl
      unfold lcptr at h
      rw [hc] at h
      cases h
    have h1 : v = w := by
      unfold lcptr at h
      rw [hc] at h
      cases t <;> cases vt <;> first | (exact absurd rfl (hp' _ _); done) | (exact absurd rfl (hnp _ _ _ rfl); done) |
        (simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h; exact Option.some.inj h)
    subst h1
    refine ⟨sv, ?_, hv⟩
    by_cases hi : ∃ k, t = .int k
    · obtain ⟨k, rfl⟩ := hi
      unfold ptrConvRun
      rw [hc]
      cases vt <;> first | (cases hf; done) | (exact absurd rfl (hnp _ _ _ rfl); done) | exact qnumFor_of hr hv.num
    · rw [ptrConvRun_nptr _ hc hf hp' (fun k e => hi ⟨k, e⟩)]
      exact hr

theorem lcarm_ok {m : Mem} (hm : LMemOk dm ptrs tab fns m) {t : CType} {c : Option Cl}
    (hp : ∃ q u, t = .pointer q u)
    {r : Mem → Except Err (SV × Mem × BFoot)} {v w : LCV} {sv : SV}
    (h : lcarm dm σ.tags tab t c (some v) = some w) (hr : r m = .ok (sv, m, {}))
    (hv : LCRel ptrs tab v sv) :
    ∃ sv', condArm dm σ t c r m = .ok (sv', m, {}) ∧ LCRel ptrs tab w sv' := by
  obtain ⟨q, u, rfl⟩ := hp
  unfold lcarm at h
  unfold condArm
  rcases hc : c.map Cl.vt with _ | ⟨_ | k | _ | _ | _ | _ | _⟩ <;> rw [hc] at h <;>
    simp only at h ⊢ <;> try exact lcptr_ok hm h hr hv
  rcases v with x | _ | _ | _ | _ <;> simp [lcint] at h
  subst h
  cases hv
  exact ⟨_, qmap_of hr rfl, _, rfl, rfl, fun _ => rfl⟩

theorem lcval_of {m : Mem} {e : Ast.Expr}
    (ih : ∀ {w : LCV}, lcrun dm ptrs tab σ e = some w →
      ∃ sv, qrun dm σ m e = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv) {v : LCV}
    (h : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) = some v) :
    ∃ sv, (qrun dm σ m e >>= qconv dm σ (qty dm σ e)) = .ok (sv, m, {}) ∧ LCRel ptrs tab v sv := by
  obtain ⟨w, hw, hc⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sv, h1, h2⟩ := ih hw
  obtain ⟨h3, rfl⟩ := val_of h1 hc
  exact ⟨sv, h3, h2⟩

/-- `lcval_of`, where the value is used as a number. -/
theorem lcvalN_of {m : Mem} {e : Ast.Expr}
    (ih : ∀ {w : LCV}, lcrun dm ptrs tab σ e = some w →
      ∃ sv, qrun dm σ m e = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv) {v : LCV}
    (h : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) = some v) :
    ∃ sv, (qrun dm σ m e >>= qconvN dm σ (qty dm σ e)) = .ok (sv, m, {}) ∧ LCRel ptrs tab v sv := by
  obtain ⟨sv, h1, h2⟩ := lcval_of ih h
  exact ⟨sv, by rw [qrun_qconvN]; exact qnum_of h1 h2.num, h2⟩

theorem lcint_rel {v : LCV} {x : Int} {sv : SV} (h : lcint v = some x) (hv : LCRel ptrs tab v sv) :
    sv = .int x := by
  rcases v with y | _ | _ | _ | _ <;> simp [lcint] at h
  subst h; exact hv

theorem lcarm_none {E : TypeEnv} {t : CType} {c : Option Cl} :
    lcarm dm E tab t c none = none := by
  unfold lcarm lcptr
  split
  · rfl
  · split
    · split <;> rfl
    · rfl
    · split <;> rfl
    · rfl

theorem lcbin_ok {m : Mem} (hm : LMemOk dm ptrs tab fns m) (op : Ast.BinOp) (ta tb : CType)
    (ka kb : IntKind) {va vb : Option LCV} {ra rb : Mem → Except Err (SV × Mem × BFoot)}
    {w : LCV} :
    (match ta, tb, cmpOf op with
      | .int _, .pointer _ t, none =>
        match vb, va.bind lcint with
        | some p, some n => lcadd dm σ.tags tab t p n
        | _, _ => none
      | _, _, _ =>
        match va, vb with
        | some x1, some x2 =>
          match ta, tb with
          | .pointer _ t, .int _ =>
            match cmpOf op, lcint x2 with
            | none, some y => if op = Ast.BinOp.add then lcadd dm σ.tags tab t x1 y else lcadd dm σ.tags tab t x1 (-y)
            | _, _ => none
          | .int _, .pointer .. => none
          | .pointer .., .pointer .. => none
          | _, _ =>
            match lcint x1, lcint x2 with
            | some x, some y =>
              let k := dm.commonKind ka kb
              match arithOf op, cmpOf op with
              | some aop, _ =>
                if aop.isShift then
                  (dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
                    (dm.convert (dm.promote kb) y)).toOption.map .int
                else (dm.arith aop k (dm.convert k x) (dm.convert k y)).toOption.map .int
              | none, some cop => some (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
              | none, none => some (.int 0)
            | _, _ => none
        | _, _ => none) = some w →
    (∀ {v}, va = some v → ∃ sv, ra m = .ok (sv, m, {}) ∧ LCRel ptrs tab v sv) →
    (∀ {v}, vb = some v → ∃ sv, rb m = .ok (sv, m, {}) ∧ LCRel ptrs tab v sv) →
    ∃ sv, (match ta, tb, cmpOf op with
      | .int _, .pointer _ t, none =>
        qbin rb ra (fun m2 vb va => padd dm σ m2 t vb.toPtr va.toInt) m
      | _, _, _ =>
      qbin ra rb (fun m2 va vb =>
          match ta, tb with
          | .pointer _ t, .int _ =>
            match cmpOf op with
            | some cop => pcmp m2 cop va.toPtr vb.toPtr
            | none =>
              if op = Ast.BinOp.add then padd dm σ m2 t va.toPtr vb.toInt
              else padd dm σ m2 t va.toPtr (-vb.toInt)
          | .int _, .pointer _ _ => pcmp m2 ((cmpOf op).getD .eq) va.toPtr vb.toPtr
          | .pointer _ t, .pointer _ _ =>
            match cmpOf op with
            | some cop => pcmp m2 cop va.toPtr vb.toPtr
            | none => pdiff dm σ m2 t va.toPtr vb.toPtr
          | _, _ =>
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
            | none, none => pure (.int 0)) m) = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv := by
  intro h hA hB
  rcases va with _ | x1
  · rcases ta with _ | _ | _ | ⟨_, _⟩ | _ | _ | _ <;>
    rcases tb with _ | _ | _ | ⟨_, _⟩ | _ | _ | _ <;>
    rcases hc : cmpOf op with _ | cop <;> simp [hc] at h
  rcases vb with _ | x2
  · rcases ta with _ | _ | _ | ⟨_, _⟩ | _ | _ | _ <;>
    rcases tb with _ | _ | _ | ⟨_, _⟩ | _ | _ | _ <;>
    rcases hc : cmpOf op with _ | cop <;> simp [hc] at h
  obtain ⟨sv1, h1, h2⟩ := hA rfl
  obtain ⟨sv2, h3, h4⟩ := hB rfl
  have key : ∀ {g : Mem → SV → SV → Except UB SV},
      (∃ sv, g m sv1 sv2 = .ok sv ∧ LCRel ptrs tab w sv) →
      ∃ sv, qbin ra rb g m = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv :=
    fun ⟨sv, hg, hr⟩ => ⟨sv, lqbin_of h1 h3 hg, hr⟩
  rcases ta with _ | _ | _ | ⟨_, _⟩ | _ | _ | _ <;>
    rcases tb with _ | _ | _ | ⟨_, _⟩ | _ | _ | _ <;>
    rcases hc : cmpOf op with _ | cop <;> simp only [hc, Option.bind_some] at h ⊢
  all_goals first
    | (cases h; done)
    | (rcases hn : lcint x1 with _ | n <;> simp only [hn] at h
       · cases h
       cases lcint_rel hn h2
       obtain ⟨sv', h5, h6⟩ := lcadd_ok hm h h4
       exact ⟨sv', lqbin_of h3 h1 h5, h6⟩)
    | (apply key
       rcases hy' : lcint x2 with _ | y <;> simp only [hy'] at h
       · cases h
       cases lcint_rel hy' h4
       simp only [SV.toInt]
       by_cases ha : op = Ast.BinOp.add
       · simp only [ha, ↓reduceIte] at h ⊢
         exact lcadd_ok hm h h2
       · simp only [ha, ↓reduceIte] at h ⊢
         exact lcadd_ok hm h h2)
    | (apply key
       rcases hx' : lcint x1 with _ | x <;> simp only [hx'] at h
       · cases h
       rcases hy' : lcint x2 with _ | y <;> simp only [hy'] at h
       · cases h
       cases lcint_rel hx' h2
       cases lcint_rel hy' h4
       simp only [SV.toInt] at h ⊢
       rcases ha : arithOf op with _ | aop <;> simp only [ha] at h ⊢
       · rcases cmpOf op with _ | cop <;> simp only [Option.some.injEq] at h <;> subst h <;>
           exact ⟨_, rfl, rfl⟩
       · by_cases hs : aop.isShift = true <;> simp only [hs, ↓reduceIte] at h ⊢
         all_goals
           obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
           refine ⟨_, ?_, rfl⟩
           revert hz
           cases dm.arith _ _ _ _ <;> simp [Except.toOption, Functor.map, Except.map])

theorem lcrun_ok (hs : PSane dm) {m : Mem} (hm : LMemOk dm ptrs tab fns m) (hf : FnsIn fns σ) :
    ∀ (e : Ast.Expr) {w : LCV}, lcrun dm ptrs tab σ e = some w →
      ∃ sv, qrun dm σ m e = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv
  | .const tk, w, h => by
    cases tk <;> simp only [lcrun, Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at h
    case float =>
      obtain ⟨c, hc, rfl⟩ := h
      obtain ⟨-, -, -, h4, -⟩ := fcVal_run (σ := σ) hs _ hc
      exact ⟨c.sv, h4 m, by cases c <;> rfl⟩
    all_goals (subst h; exact ⟨_, by simp only [qrun]; rfl, rfl⟩)
  | .ident x, w, h => by
    rcases hr : reserved x with _ | _
    rotate_left
    · simp [lcrun, hr] at h
    simp only [lcrun, hr, Bool.false_eq_true, ↓reduceIte] at h
    rcases hx : σ.ids x with _ | ⟨t, c, p⟩ | v | _ | _ <;> simp only [hx, reduceCtorEq] at h
    · by_cases hc : p = ptrs x ∧ (tab x).isSome = true
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        obtain ⟨rfl, hs⟩ := hc
        obtain ⟨⟨sz, al⟩, hy⟩ := Option.isSome_iff_exists.1 hs
        exact ⟨_, by simp only [qrun, hr, Bool.false_eq_true, ↓reduceIte, hx]; rfl, sz, al, hy, Nat.zero_le _, rfl⟩
      · simp [hc] at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [qrun, hr, Bool.false_eq_true, ↓reduceIte, hx]; rfl, rfl⟩
    · -- a function designator (§6.3.2.1p4)
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨i, a, ha, hk⟩ := hm.2.1 _ (hf x _ _ _ _ hx)
      obtain ⟨p, hp⟩ := fnAtFrom_of 0 ha hk
      exact ⟨.ptr p, by simp only [qrun, hr, Bool.false_eq_true, ↓reduceIte, hx, fnAt, hp]; rfl, p, rfl⟩
  | .string tk, w, h => by
    obtain ⟨vs, rfl⟩ : ∃ vs, tk = .str .char vs := by
      cases tk with
      | str k vs => cases k <;> first | exact ⟨vs, rfl⟩ | simp [lcrun] at h
      | _ => simp [lcrun] at h
    simp only [lcrun] at h
    rcases hx : σ.ids (Elab.strName vs) with _ | ⟨t, c, p⟩ | v | _ | _ <;>
      simp only [hx, reduceCtorEq] at h
    by_cases hc : p = ptrs (Elab.strName vs) ∧ (tab (Elab.strName vs)).isSome = true
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hs⟩ := hc
      obtain ⟨⟨sz, al⟩, hy⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨_, by simp only [qrun, hx]; rfl, sz, al, hy, Nat.zero_le _, rfl⟩
    · simp [hc] at h
  | .paren e, w, h => by
    simp only [lcrun] at h
    obtain ⟨sv, h1, h2⟩ := lcrun_ok hs hm hf e h
    exact ⟨sv, by simp only [qrun]; exact h1, h2⟩
  | .sizeofE e, w, h => by
    simp only [lcrun, Option.some.injEq] at h
    subst h; exact ⟨_, by simp only [qrun]; rfl, rfl⟩
  | .sizeofT tn, w, h => by
    simp only [lcrun, Option.some.injEq] at h
    subst h; exact ⟨_, by simp only [qrun]; rfl, rfl⟩
  | .alignofT tn, w, h => by
    simp only [lcrun, Option.some.injEq] at h
    subst h; exact ⟨_, by simp only [qrun]; rfl, rfl⟩
  | .unary op e, w, h => by
    by_cases ha : op = "&"
    · subst ha
      simp only [lcrun, ↓reduceIte] at h
      obtain ⟨sv, h1, h2⟩ := lcrun_ok hs hm hf e h
      exact ⟨sv, by simp only [qrun, ↓reduceIte]; exact h1, h2⟩
    simp only [lcrun, ha, ↓reduceIte] at h
    cases hfl : (fltOf (qty dm σ e)).isSome
    rotate_left
    · simp [hfl] at h
    have hnf := fltOf_none hfl
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
    rcases hv : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) with _ | v <;> rw [hv] at h
    · cases h
    simp only at h
    obtain ⟨sv, h1, h2⟩ := lcvalN_of (lcrun_ok hs hm hf e) hv
    simp only [qrun, ha, hfl, Bool.false_eq_true, and_false, ↓reduceIte]
    by_cases hn : op = "!"
    · subst hn
      simp only [↓reduceIte] at h ⊢
      rcases hc : (qty dm σ e).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩ <;>
        simp only [hc, reduceCtorEq] at h
      all_goals
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        cases lcint_rel hx h2
        rw [qtest_np (fun q t => by rw [hc]; simp) hnf]
        exact ⟨_, qmap_of h1 rfl, rfl⟩
    simp only [hn, ↓reduceIte] at h ⊢
    by_cases hs : op = "*"
    · subst hs
      by_cases hf : fnPtrCl (qty dm σ e) = true
      · simp [hf] at h
      simp only [↓reduceIte, hf, Bool.false_eq_true, Option.some.injEq] at h ⊢
      subst h
      exact ⟨sv, qmap_of h1 rfl, h2⟩
    simp only [hs, ↓reduceIte] at h ⊢
    rcases hx : lcint v with _ | x <;> rw [hx] at h
    · cases h
    cases lcint_rel hx h2
    simp only at h
    by_cases hm' : op = "-"
    · simp only [hm', ↓reduceIte] at h ⊢
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨_, qmap_of h1 ?_, rfl⟩
      simp only [SV.toInt]
      cases hn : dm.neg _ _ <;> simp_all [Except.toOption, Functor.map, Except.map]
    simp only [hm', ↓reduceIte] at h ⊢
    by_cases ht : op = "~"
    · simp only [ht, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      exact ⟨_, qmap_of h1 rfl, rfl⟩
    simp only [ht, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    exact ⟨_, qmap_of h1 rfl, rfl⟩
  | .cast tn e, w, h => by
    simp only [lcrun] at h
    split at h
    · -- a constant, converted to or from a floating type
      rename_i hfc
      rcases hl : ltyName σ.stags σ.tds tn with _ | t <;> simp only [hl] at h hfc
      · cases h
      rcases hc : fcVal dm e with _ | c <;> simp only [hc] at h
      · cases h
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, -, -, h4, -⟩ := fcVal_run (σ := σ) hs e hc
      have hft : fltConv t c.ty = true := by simpa [h1, Cl.vt] using hfc
      -- a constant converted to `long double` is left to the execution
      split at hc'
      · cases hc'
      rename_i hnt
      refine ⟨c'.sv, ?_, by cases c' <;> rfl⟩
      rw [qrun_cast, castRun_flt hl (by rw [h1]; rfl) hft]
      exact (fpConv_const hs (noStore_fpAt (.ofRun σ) hc) (fun _ => hnt) hft (qnum_of (qval_rv h1 (h4 m)) c.sv_num) hc').1
    rename_i hfc
    have hrun : qrun dm σ m (.cast tn e) = castRun dm σ tn (offCast dm σ tn e) (qty dm σ e)
        (fun m => qrun dm σ m e >>= qconv dm σ (qty dm σ e)) m := by
      rw [qrun_cast]
      rcases hl : ltyName σ.stags σ.tds tn with _ | t
      · have hl' : ltyName (σ.fpAt dm e).stags (σ.fpAt dm e).tds tn = none := hl
        unfold castRun
        rw [hl', hl]
      rcases ho : (qty dm σ e).map Cl.vt with _ | vt
      · have hl' : ltyName (σ.fpAt dm e).stags (σ.fpAt dm e).tds tn = some t := hl
        unfold castRun
        rw [hl', hl, ho]
        cases t <;> rfl
      · exact castRun_nf hl ho (by simpa [hl, ho] using hfc)
    rw [hrun]
    simp only [castRun]
    generalize ltyName σ.stags σ.tds tn = lt at h hfc ⊢
    generalize hoc : (qty dm σ e).map Cl.vt = oc at h hfc ⊢
    rcases lt with _ | ⟨_ | k | _ | ⟨q0, t0⟩ | _ | _ | _⟩
    case some.int =>
      rcases oc with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩
      case some.pointer =>
        generalize offCast dm σ tn e = oo at h ⊢
        rcases oo with _ | o
        rotate_left
        · -- `offsetof` (§7.19p3)
          cases h
          exact ⟨_, rfl, rfl⟩
        simp only at h ⊢
        rcases hv : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) with _ | v <;> rw [hv] at h
        · cases h
        obtain ⟨sv, h1, h2⟩ := lcval_of (lcrun_ok hs hm hf e) hv
        rcases v with x | ⟨y, off⟩ | ⟨a, _ | _⟩ | g | _
        · cases h
        · cases h
        · cases h
        · simp only at h
          split at h
          · rename_i hc
            cases h
            obtain ⟨q, rfl, rfl, hz⟩ := h2
            have hp : pToInt dm k m q = .ok (.int (q.addr : Int), m) := by
              simp [pToInt, hc.1, Mem.ptrToInt, hz rfl, hc.2, pure, Except.pure]
            refine ⟨_, ?_, rfl⟩
            exact qmapM_of h1 hp
          · cases h
        · cases h
        · cases h
      case some.float => exact absurd rfl hfc
      all_goals
        simp only at h ⊢
        rcases hv : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) with _ | v <;> rw [hv] at h
        · cases h
        obtain ⟨sv, h1, h2⟩ := lcval_of (lcrun_ok hs hm hf e) hv
        simp only at h
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        cases lcint_rel hx h2
        exact ⟨_, qmap_of (qnumFor_of h1 rfl) rfl, rfl⟩
    case some.pointer =>
      simp only at h ⊢
      rcases hv : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) with _ | v <;> rw [hv] at h
      · cases h
      obtain ⟨sv, h1, h2⟩ := lcval_of (lcrun_ok hs hm hf e) hv
      simp only at h
      obtain ⟨sv', h3, h4⟩ := lcpconv_ok hm h h2
      exact ⟨sv', qmap_of (qnum_of h1 h2.num) h3, h4⟩
    case some.float k =>
      -- to a floating type: only of no arithmetic type
      simp only at h
      rcases hv : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) with _ | v <;> rw [hv] at h
      · cases h
      obtain ⟨sv, h1, h2⟩ := lcval_of (lcrun_ok hs hm hf e) hv
      simp only [Option.some.injEq] at h
      subst h
      rcases oc with _ | vt
      · exact ⟨sv, qmap_of (qnum_of h1 h2.num) rfl, h2⟩
      · have hf0 : fltConv (.float k) vt = false := by simpa using hfc
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sv, h1, h2⟩
    all_goals
      simp only at h ⊢
      rcases hv : (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e)) with _ | v <;> rw [hv] at h
      · cases h
      obtain ⟨sv, h1, h2⟩ := lcval_of (lcrun_ok hs hm hf e) hv
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨sv, qmap_of (qnum_of h1 h2.num) rfl, h2⟩
  | .index a i, w, h => by
    simp only [lcrun] at h
    simp only [qrun]
    generalize (qty dm σ a).map Cl.vt = oa at h ⊢
    generalize (qty dm σ i).map Cl.vt = oi at h ⊢
    have go : ∀ (x y : Ast.Expr) (t : CType),
        (∀ {w : LCV}, lcrun dm ptrs tab σ x = some w →
          ∃ sv, qrun dm σ m x = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv) →
        (∀ {w : LCV}, lcrun dm ptrs tab σ y = some w →
          ∃ sv, qrun dm σ m y = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv) →
        (match (lcrun dm ptrs tab σ x).bind (lcconv (qty dm σ x)),
          ((lcrun dm ptrs tab σ y).bind (lcconv (qty dm σ y))).bind lcint with
          | some v, some n => lcadd dm σ.tags tab t v n
          | _, _ => none) = some w →
        ∃ sv, qbin (fun m => qrun dm σ m x >>= qconvN dm σ (qty dm σ x))
          (fun m => qrun dm σ m y >>= qconvN dm σ (qty dm σ y))
          (fun m2 va vi => padd dm σ m2 t va.toPtr vi.toInt) m = .ok (sv, m, {}) ∧
          LCRel ptrs tab w sv := by
      intro x y t ihx ihy h
      rcases hv : (lcrun dm ptrs tab σ x).bind (lcconv (qty dm σ x)) with _ | v <;>
        rw [hv] at h
      · cases h
      rcases hn : ((lcrun dm ptrs tab σ y).bind (lcconv (qty dm σ y))).bind lcint with _ | n <;>
        rw [hn] at h
      · cases h
      simp only at h
      obtain ⟨u, hu, hn'⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨sv, h1, h2⟩ := lcvalN_of ihx hv
      obtain ⟨sn, h3, h4⟩ := lcvalN_of ihy hu
      cases lcint_rel hn' h4
      obtain ⟨sv', h5, h6⟩ := lcadd_ok hm h h2
      exact ⟨sv', lqbin_of h1 h3 h5, h6⟩
    rcases oa with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩
    case some.pointer => exact go a i t (lcrun_ok hs hm hf a) (lcrun_ok hs hm hf i) h
    all_goals
      rcases oi with _ | ⟨_ | _ | _ | ⟨q', t'⟩ | _ | _ | _⟩
      all_goals simp only [reduceCtorEq] at h ⊢
      all_goals try exact go i a t' (lcrun_ok hs hm hf i) (lcrun_ok hs hm hf a) h
  | .binary op a b, w, h => by
    have iha : ∀ {w : LCV}, lcrun dm ptrs tab σ a = some w →
        ∃ sv, qrun dm σ m a = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv := fun h => lcrun_ok hs hm hf a h
    have ihb : ∀ {w : LCV}, lcrun dm ptrs tab σ b = some w →
        ∃ sv, qrun dm σ m b = .ok (sv, m, {}) ∧ LCRel ptrs tab w sv := fun h => lcrun_ok hs hm hf b h
    have hg : (fltOf (qty dm σ a)).isSome = false ∧ (fltOf (qty dm σ b)).isSome = false := by
      simp only [lcrun] at h
      split at h
      · cases h
      · rename_i hg; simpa using hg
    have hnfa := fltOf_none hg.1
    have hnfb := fltOf_none hg.2
    have hft : fltConv (((qty dm σ a).map Cl.vt).getD (.int .int)) (((qty dm σ b).map Cl.vt).getD (.int .int)) =
        false := by
      rcases hca : (qty dm σ a).map Cl.vt with _ | ta <;> rcases hcb : (qty dm σ b).map Cl.vt with _ | tb
      · rfl
      · cases tb <;> first | rfl | exact absurd hcb (hnfb _)
      · cases ta <;> first | rfl | exact absurd hca (hnfa _)
      · cases ta <;> cases tb <;> first | rfl | exact absurd hcb (hnfb _) | exact absurd hca (hnfa _)
    cases op
    case land =>
      simp only [lcrun, hg, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      simp only [qrun]
      rcases hca : (qty dm σ a).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩ <;>
        simp only [hca] at h
      case some.pointer => cases h
      all_goals
        rcases hx : ((lcrun dm ptrs tab σ a).bind (lcconv (qty dm σ a))).bind lcint with _ | x <;>
          simp only [hx] at h
        · cases h
        obtain ⟨u, hu, hx'⟩ := Option.bind_eq_some_iff.1 hx
        obtain ⟨sa, h1, h2⟩ := lcvalN_of iha hu
        cases lcint_rel hx' h2
        have ht : qtest dm σ.fst (qty dm σ a) (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a)) m =
            .ok (.int x, m, {}) := by
          rw [qtest_np (fun q t => by rw [hca]; simp) hnfa]; exact h1
        rw [ht]
        simp only [bind, Except.bind, SV.toInt]
        by_cases hz : x = 0
        · subst hz
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, rfl⟩
        simp only [hz, beq_iff_eq, ↓reduceIte] at h ⊢
        rcases hcb : (qty dm σ b).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩ <;>
          simp only [hcb] at h
        case some.pointer => cases h
        all_goals
          rcases hy : ((lcrun dm ptrs tab σ b).bind (lcconv (qty dm σ b))).bind lcint with _ | y <;>
            simp only [hy] at h
          · cases h
          obtain ⟨u', hu', hy'⟩ := Option.bind_eq_some_iff.1 hy
          obtain ⟨sb, h3, h4⟩ := lcvalN_of ihb hu'
          cases lcint_rel hy' h4
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨.int (bit (y != 0)), qseq_of (qmap_of (v := .int y) (r := qtest dm σ.fst (qty dm σ b) _) ?_ rfl), rfl⟩
          rw [qtest_np (fun q t => by rw [hcb]; simp) hnfb]; exact h3
    case lor =>
      simp only [lcrun, hg, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      simp only [qrun]
      rcases hca : (qty dm σ a).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩ <;>
        simp only [hca] at h
      case some.pointer => cases h
      all_goals
        rcases hx : ((lcrun dm ptrs tab σ a).bind (lcconv (qty dm σ a))).bind lcint with _ | x <;>
          simp only [hx] at h
        · cases h
        obtain ⟨u, hu, hx'⟩ := Option.bind_eq_some_iff.1 hx
        obtain ⟨sa, h1, h2⟩ := lcvalN_of iha hu
        cases lcint_rel hx' h2
        have ht : qtest dm σ.fst (qty dm σ a) (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a)) m =
            .ok (.int x, m, {}) := by
          rw [qtest_np (fun q t => by rw [hca]; simp) hnfa]; exact h1
        rw [ht]
        simp only [bind, Except.bind, SV.toInt]
        by_cases hz : x ≠ 0
        · simp only [hz, beq_iff_eq, ↓reduceIte, Option.some.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, rfl⟩
        rw [Classical.not_not] at hz
        subst hz
        simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
        rcases hcb : (qty dm σ b).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩ <;>
          simp only [hcb] at h
        case some.pointer => cases h
        all_goals
          rcases hy : ((lcrun dm ptrs tab σ b).bind (lcconv (qty dm σ b))).bind lcint with _ | y <;>
            simp only [hy] at h
          · cases h
          obtain ⟨u', hu', hy'⟩ := Option.bind_eq_some_iff.1 hy
          obtain ⟨sb, h3, h4⟩ := lcvalN_of ihb hu'
          cases lcint_rel hy' h4
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨.int (bit (y != 0)), qseq_of (qmap_of (v := .int y) (r := qtest dm σ.fst (qty dm σ b) _) ?_ rfl), rfl⟩
          rw [qtest_np (fun q t => by rw [hcb]; simp) hnfb]; exact h3
    all_goals
      simp only [lcrun, hg, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      simp only [qrun, hft, Bool.false_eq_true, ↓reduceIte]
      exact lcbin_ok hm _ _ _ _ _ h (fun hv => lcvalN_of iha hv) (fun hv => lcvalN_of ihb hv)
  | .cond c a b, w, h => by
    simp only [lcrun] at h
    cases hfl : (fltOf (qty dm σ c)).isSome
    rotate_left
    · simp [hfl] at h
    have hnf := fltOf_none hfl
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
    rcases hc : (qty dm σ c).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q, t⟩ | _ | _ | _⟩
    case some.pointer => simp [hc] at h
    all_goals
      simp only [hc] at h
      rcases hx : ((lcrun dm ptrs tab σ c).bind (lcconv (qty dm σ c))).bind lcint with _ | x <;>
        rw [hx] at h
      · cases h
      simp only at h
      obtain ⟨u, hu, hx'⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨sc, h1, h2⟩ := lcvalN_of (lcrun_ok hs hm hf c) hu
      cases lcint_rel hx' h2
      have ht : qtest dm σ.fst (qty dm σ c) (fun m => qrun dm σ m c >>= qconvN dm σ (qty dm σ c)) m =
          .ok (.int x, m, {}) := by
        rw [qtest_np (fun q t => by rw [hc]; simp) hnf]; exact h1
      simp only [qrun]
      rw [ht]
      simp only [bind, Except.bind]
      rcases hp : (qty dm σ (.cond c a b)).map Cl.vt with _ | ⟨_ | _ | _ | ⟨q', t'⟩ | _ | _ | _⟩ <;>
        simp only [hp] at h ⊢
      case some.pointer =>
        by_cases hz : x != 0 <;> simp only [hz, ↓reduceIte, SV.toInt] at h ⊢
        · rcases hv : (lcrun dm ptrs tab σ a).bind (lcconv (qty dm σ a)) with _ | v <;> rw [hv] at h
          · rw [lcarm_none] at h; cases h
          obtain ⟨sv, h3, h4⟩ := lcvalN_of (lcrun_ok hs hm hf a) hv
          obtain ⟨sv', h5, h6⟩ := lcarm_ok (r := fun m => qrun dm σ m _ >>= qconvN dm σ (qty dm σ _)) hm ⟨_, _, rfl⟩ h h3 h4
          exact ⟨sv', qseq_of h5, h6⟩
        · rcases hv : (lcrun dm ptrs tab σ b).bind (lcconv (qty dm σ b)) with _ | v <;> rw [hv] at h
          · rw [lcarm_none] at h; cases h
          obtain ⟨sv, h3, h4⟩ := lcvalN_of (lcrun_ok hs hm hf b) hv
          obtain ⟨sv', h5, h6⟩ := lcarm_ok (r := fun m => qrun dm σ m _ >>= qconvN dm σ (qty dm σ _)) hm ⟨_, _, rfl⟩ h h3 h4
          exact ⟨sv', qseq_of h5, h6⟩
      case some.composite => cases h
      case some.float => cases h
      all_goals
        by_cases hz : x != 0 <;> simp only [hz, ↓reduceIte, SV.toInt] at h ⊢
        · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨v, hv, hy'⟩ := Option.bind_eq_some_iff.1 hy
          obtain ⟨sv, h3, h4⟩ := lcvalN_of (lcrun_ok hs hm hf a) hv
          cases lcint_rel hy' h4
          exact ⟨_, qseq_of (qmap_of h3 rfl), rfl⟩
        · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨v, hv, hy'⟩ := Option.bind_eq_some_iff.1 hy
          obtain ⟨sv, h3, h4⟩ := lcvalN_of (lcrun_ok hs hm hf b) hv
          cases lcint_rel hy' h4
          exact ⟨_, qseq_of (qmap_of h3 rfl), rfl⟩
  | .member e arrow f, w, h => by
    simp only [lcrun] at h
    simp only [qrun]
    rcases hb : bfMem dm σ e arrow f with _ | b <;> simp only [hb, reduceCtorEq] at h ⊢
    have hw : ∀ y sz al, tab y = some (sz, al) → (ptrs y).addr + sz < 2 ^ (8 * dm.sizeofPointer) :=
      fun y sz al hy => by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := hm.at hy
        exact h
    have hr : ∀ {r : LCV}, (if arrow then (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e))
        else lcrun dm ptrs tab σ e) = some r → ∃ sv,
        (if arrow then fun m => qrun dm σ m e >>= qconv dm σ (qty dm σ e)
          else fun m => qrun dm σ m e) m = .ok (sv, m, {}) ∧ LCRel ptrs tab r sv := by
      intro r hr
      cases arrow
      · exact lcrun_ok hs hm hf e hr
      · exact lcval_of (lcrun_ok hs hm hf e) hr
    revert hr
    generalize (if arrow then (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e))
        else lcrun dm ptrs tab σ e) = or at h ⊢
    generalize (if arrow then fun m => qrun dm σ m e >>= qconv dm σ (qty dm σ e)
          else fun m => qrun dm σ m e) = R
    intro hr
    rcases or with _ | r
    · simp at h
    obtain ⟨sv, h1, h2⟩ := hr rfl
    rcases hbase : (qty dm σ e).bind (Cl.base arrow) with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, cq⟩ <;>
      simp only [hbase, reduceCtorEq] at h
    rcases hmem : σ.member? k tag f with _ | ⟨o, mt⟩ <;> simp only [hmem, reduceCtorEq] at h
    simp only [show bfMemV dm σ e arrow f = none by rw [bfMemV, hbase]; exact member_bfOfV hmem _]
    refine ⟨_, qmap_of h1 ?_, lcmem_ok hw h h2⟩
    simp only [hmem]
    rfl
  | .generic .., w, h | .call .., w, h | .postfix .., w, h | .trailing .., w, h | .compound .., w, h
  | .prefix .., w, h | .assign .., w, h | .comma .., w, h => by simp [lcrun] at h

/-! ### The stores of an initialization -/

theorem LMemOk.store {m m' : Mem} (hm : LMemOk dm ptrs tab fns m) {p : Pointer} {bs : List MemByte}
    {al : Nat} (h : m.storeBytes p bs al = .ok m') : LMemOk dm ptrs tab fns m' := by
  refine ⟨store_wf hm.1 h, fun g hg => ?_, fun y sz al' hy => ?_⟩
  · obtain ⟨i, a, ha, hk⟩ := hm.2.1 g hg
    obtain ⟨id', off, a', hc, ha', -, rfl⟩ := storeBytes_ok h
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    by_cases e : id' = i
    · subst e
      rw [ha] at ha'
      cases ha'
      exact ⟨id', _, List.getElem?_set_self hlt, hk⟩
    · exact ⟨i, a, by simp only [List.getElem?_set_ne e, ha], hk⟩
  obtain ⟨id, a, hp, ha, hb, hsz, hl, hk, hro, hal, hlim⟩ := hm.at hy
  obtain ⟨id', off, a', hc, ha', -, rfl⟩ := storeBytes_ok h
  have hlt := (List.getElem?_eq_some_iff.1 ha).1
  by_cases e : id' = id
  · subst e
    rw [ha] at ha'
    cases ha'
    refine ⟨id', _, hp, List.getElem?_set_self hlt, ?_⟩
    exact ⟨hb, hsz, hl, hk, hro, hal, hlim⟩
  · refine ⟨id, a, hp, ?_, hb, hsz, hl, hk, hro, hal, hlim⟩
    simp only [List.getElem?_set_ne e, ha]

theorem decodeInt_encode (k : IntKind) (s : Nat) (x : Int) (hs : 0 < s) :
    ∃ n, Mem.decodeInt dm k (Mem.encodeInt s (dm.convert k x)) = .ok n := by
  unfold Mem.decodeInt Mem.encodeInt
  rw [Mem.byteValues_map]
  simp only [bind, Except.bind]
  split
  · rename_i hk
    subst hk
    rw [Mem.leValue_leBytes]
    have hb : dm.convert .bool x = 0 ∨ dm.convert .bool x = 1 := by
      unfold DataModel.convert; simp only [↓reduceIte]; split <;> simp
    have hpow : (2 : Int) ≤ 2 ^ (8 * s) := by
      have h1 : 0 < (2 : Int) ^ (8 * s - 1) := Int.pow_pos (by decide)
      have h2 : (2 : Int) ^ (8 * s) = 2 ^ (8 * s - 1) * 2 := by
        rw [← Int.pow_succ]; congr 1; omega
      omega
    have hle : ((dm.convert .bool x % 2 ^ (8 * s)).toNat % 256 ^ s) ≤ 1 := by
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      rcases hb with hb | hb <;> rw [hb]
      · simp
      · rw [Int.emod_eq_of_lt (by decide) (by omega)]; decide
    simp only [hle, ↓reduceIte]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem decodePtr_encode (m : Mem) (s : Nat) (q : Pointer) :
    ∃ p, m.decodePtr (Mem.encodePtr s q) = .ok p := by
  unfold Mem.decodePtr Mem.encodePtr
  rw [Mem.byteValues_map]
  simp only [bind, Except.bind]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem encodePtr_length (n : Nat) (q : Pointer) : (Mem.encodePtr n q).length = n := by
  simp [Mem.encodePtr, Mem.leBytes_length]

/-- What the bytes of an encoding represent. -/
theorem decodeFlt_encode (k : FloatKind) (v : Nat) : ∃ n, decodeFlt k (Mem.encodeInt (fltSize k) v) = .ok n := by
  refine ⟨v % 256 ^ fltSize k, ?_⟩
  have hv : Mem.byteValues (Mem.encodeInt (fltSize k) v) =
      .ok (Mem.leBytes (fltSize k) (((v : Int) % (2 : Int) ^ (8 * fltSize k)).toNat)) := by
    unfold Mem.encodeInt; exact Mem.byteValues_map _ _
  have h256 : (256 : Nat) ^ fltSize k = 2 ^ (8 * fltSize k) := by
    rw [Nat.pow_mul]
  have hn : ((v : Int) % (2 : Int) ^ (8 * fltSize k)).toNat = v % 256 ^ fltSize k := by
    rw [h256, show (2 : Int) ^ (8 * fltSize k) = ((2 ^ (8 * fltSize k) : Nat) : Int) by push_cast; rfl,
      ← Int.natCast_emod, Int.toNat_natCast]
  unfold decodeFlt
  simp only [hv, bind, Except.bind, hn, Mem.leValue_leBytes, Nat.mod_mod]
  split
  · rename_i h
    obtain ⟨rfl, h⟩ := h
    refine absurd ?_ h
    show Mem.encodeInt 16 v = Mem.encodeInt 16 ((v % 256 ^ 16 : Nat) : Int)
    unfold Mem.encodeInt
    rw [show (((v % 256 ^ 16 : Nat) : Int) % 2 ^ (8 * 16)) = (v : Int) % 2 ^ (8 * 16) by omega]
  · rfl

/-- A store of a scalar of type `t`, at the offset `off` of an object of
`tab`, as by simple assignment (`lstore`), of the value of an evaluation
that changes nothing: it succeeds, and the objects stay where they are. -/
theorem lstore_prog {m : Mem} (hm : LMemOk dm ptrs tab fns m) {t : CType} (hsc : scalarTy t = true)
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {q : Pointer} {v : SV} {y : String}
    {sz al off : Nat} (h1 : r1 m = .ok (.ptr q, m, {})) (h2 : r2 m = .ok (v, m, {})) (hnv : v.num = .ok v)
    (hy : tab y = some (sz, al)) (hq : q.prov = (ptrs y).prov) (hqa : q.addr = (ptrs y).addr + off)
    (hoff : off + lsalign dm t ≤ sz) (hal : 0 < al) (hal' : al % lsalign dm t = 0)
    (hoff' : off % lsalign dm t = 0) :
    ∃ m', lstore dm σ m t r1 r2 = .ok m' ∧ LMemOk dm ptrs tab fns m' := by
  obtain ⟨id, a, hp, ha, hb, hsz, hl, hk, hro, hba, -⟩ := hm.at hy
  have hs : 0 < lsalign dm t := by
    rcases Nat.eq_zero_or_pos (lsalign dm t) with e | e
    · rw [e, Nat.mod_zero] at hal'; omega
    · exact e
  have hqal : q.addr % lsalign dm t = 0 := by
    rw [hqa, Nat.add_mod, hoff']
    have : (ptrs y).addr % lsalign dm t = 0 := by
      rw [Nat.max_eq_left hal] at hba
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal')
        (Nat.dvd_of_mod_eq_zero hba))
    rw [this]; simp
  have hck : ∀ bs : List MemByte, bs.length = lsalign dm t →
      m.check q bs.length (lsalign dm t) = .ok (id, q.addr - a.base) := by
    intro bs hbs
    rw [hbs]
    have e1 : ¬ (q.addr < a.base ∨ a.base + a.size < q.addr + lsalign dm t) := by omega
    have e2 : ¬ (lsalign dm t ≠ 0 ∧ q.addr % lsalign dm t ≠ 0) := by omega
    simp only [Mem.check, hq, hp, ha, hl, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne_self_eq_false, e1, e2]
  cases t with
  | int k =>
    have hst := storeBytes_of (hck (Mem.encodeInt (dm.sizeOf k) (dm.convert k (dm.convert k v.toInt)))
      (encodeInt_length _ _)) ha hro
    refine ⟨_, ?_, hm.store hst⟩
    obtain ⟨n, hn⟩ := decodeInt_encode (dm := dm) k (dm.sizeOf k) (dm.convert k v.toInt) hs
    have hld := Mem.load_store_same hm.1 hst
    rw [encodeInt_length] at hld
    obtain ⟨fp, hq'⟩ := qstore_of (dm := dm) (σ := σ) (t := .int k) (cmp := false)
      (g := fun m2 p v => do
        let m' ← pstore dm σ m2 (.int k) p (v.conv dm k)
        let w ← lconv dm σ m' (some (.lv (.int k) {})) (.ptr p)
        pure (w, m')) (w := .int n) h1 h2
      (by
        rw [SV.conv_num hnv]
        simp only [SV.toPtr_ptr, pstore, writeSV, writeInt, SV.toInt_int, lsalign] at hst ⊢
        simp only [hst, lconv, readSV, decodeSV, Mem.byteTag_encodeInt, ite_self, SV.toPtr_ptr, bind, Except.bind]
        simp only [lsalign] at hld
        simp only [hld, hn, Mem.byteTag_encodeInt, ite_self, Functor.map, Except.map]
        rfl)
      (by simp [qchk, BFoot.clash, meets])
    exact congrArg (Except.map (·.2.1)) hq'
  | pointer q' u =>
    have hst := storeBytes_of (hck (Mem.encodePtr dm.sizeofPointer v.toPtr)
      (encodePtr_length _ _)) ha hro
    refine ⟨_, ?_, hm.store hst⟩
    have hld := Mem.load_store_same hm.1 hst
    rw [encodePtr_length] at hld
    simp only [lsalign] at hst hld
    obtain ⟨n, hn⟩ := decodePtr_encode
      { m with allocs := m.allocs.set id { a with
        bytes := Mem.writeAt a.bytes (q.addr - a.base) (Mem.encodePtr dm.sizeofPointer v.toPtr) } }
      dm.sizeofPointer v.toPtr
    obtain ⟨fp, hq'⟩ := qstore_of (dm := dm) (σ := σ) (t := .pointer q' u) (cmp := false)
      (g := fun m2 p v => do
        let m' ← pstore dm σ m2 (.pointer q' u) p v
        let w ← lconv dm σ m' (some (.lv (.pointer q' u) {})) (.ptr p)
        pure (w, m')) (w := .ptr n) h1 h2
      (by
        simp only [SV.toPtr_ptr, pstore] at ⊢
        simp only [hst, lconv, readPtr, SV.toPtr_ptr, bind, Except.bind]
        simp only [hld, hn, Functor.map, Except.map]
        rfl)
      (by simp [qchk, BFoot.clash, meets])
    exact congrArg (Except.map (·.2.1)) hq'
  | float k =>
    have hst := storeBytes_of (hck (Mem.encodeInt (fltSize k) v.toBits) (encodeInt_length _ _)) ha hro
    refine ⟨_, ?_, hm.store hst⟩
    have hld := Mem.load_store_same hm.1 hst
    rw [encodeInt_length] at hld
    simp only [lsalign] at hst hld
    obtain ⟨n, hn⟩ := decodeFlt_encode k v.toBits
    obtain ⟨fp, hq'⟩ := qstore_of (dm := dm) (σ := σ) (t := .float k) (cmp := false)
      (g := fun m2 p v => do
        let m' ← pstore dm σ m2 (.float k) p v
        let w ← lconv dm σ m' (some (.lv (.float k) {})) (.ptr p)
        pure (w, m')) (w := .flt k n) h1 h2
      (by
        simp only [SV.toPtr_ptr, pstore] at ⊢
        simp only [hst, lconv, readFlt, SV.toPtr_ptr, bind, Except.bind]
        simp only [hld, hn, Functor.map, Except.map]
        rfl)
      (by simp [qchk, BFoot.clash, meets])
    exact congrArg (Except.map (·.2.1)) hq'
  | _ => simp [scalarTy] at hsc

/-- The subobject that the steps `path` lead to from an object of `tab`
(`lat`), at an offset in it: finding it succeeds and changes nothing
(§6.5.2.1p2, §6.5.2.3p3, §6.5.6p8). -/
theorem lat_prog {m : Mem} (hm : LMemOk dm ptrs tab fns m) {y : String} {sz al : Nat}
    (hy : tab y = some (sz, al)) :
    ∀ (path : List LStep) (r : Mem → Except Err (SV × Mem × BFoot)) (o0 : Nat) (sv : SV),
      r m = .ok (sv, m, {}) → LCRel ptrs tab (.obj y o0) sv → o0 + lpoff dm σ.tags path ≤ sz →
      ∃ sv', path.foldl (lstep dm σ) r m = .ok (sv', m, {}) ∧
        LCRel ptrs tab (.obj y (o0 + lpoff dm σ.tags path)) sv'
  | [], r, o0, sv, hr, hv, _ => ⟨sv, hr, by simpa [lpoff] using hv⟩
  | .elem t i :: ps, r, o0, sv, hr, hv, hle => by
    have hadd : lcadd dm σ.tags tab t (.obj y o0) i = some (.obj y (o0 + i * szOf dm σ.tags t)) := by
      simp only [lpoff] at hle
      have hn : o0 + i * szOf dm σ.tags t ≤ sz := by omega
      have e1 : 0 ≤ (o0 : Int) + (i : Int) * szOf dm σ.tags t ∧
          (o0 : Int) + (i : Int) * szOf dm σ.tags t ≤ sz :=
        ⟨by exact_mod_cast Nat.zero_le (o0 + i * szOf dm σ.tags t), by exact_mod_cast hn⟩
      have e2 : ((o0 : Int) + (i : Int) * szOf dm σ.tags t).toNat = o0 + i * szOf dm σ.tags t := by
        omega
      simp only [lcadd, hy, e1, and_self, ↓reduceIte, e2]
    obtain ⟨sv1, h1, h2⟩ := lcadd_ok hm hadd hv
    have := lat_prog hm hy ps (lstep dm σ r (.elem t i)) (o0 + i * szOf dm σ.tags t) sv1
      (by simp only [lstep]; exact lqbin_of (v2 := .int i) hr rfl (by simpa only [SV.toInt_int] using h1))
      h2 (by simp only [lpoff] at hle; omega)
    simpa only [List.foldl_cons, lpoff, Nat.add_assoc] using this
  | .mem o :: ps, r, o0, sv, hr, hv, hle => by
    have hmem : lcmem dm tab (.obj y o0) o = some (.obj y (o0 + o)) := by
      simp only [lpoff] at hle
      have : o0 + o ≤ sz := by omega
      simp [lcmem, hy, this]
    have hw : ∀ y sz al, tab y = some (sz, al) → (ptrs y).addr + sz < 2 ^ (8 * dm.sizeofPointer) :=
      fun y sz al hy => by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := hm.at hy
        exact h
    have h2 := lcmem_ok hw hmem hv
    have := lat_prog hm hy ps (lstep dm σ r (.mem o)) (o0 + o) _
      (by simp only [lstep]; exact qmap_of hr rfl) h2 (by simp only [lpoff] at hle; omega)
    simpa only [List.foldl_cons, lpoff, Nat.add_assoc] using this

/-- A store of a scalar of the object `y` of `tab`, which the steps
`path` lead to and which `lplaced` places, of the value of an evaluation
that changes nothing. -/
theorem lstoreAt_prog {m : Mem} (hm : LMemOk dm ptrs tab fns m) {y : String} {sz al : Nat}
    (hy : tab y = some (sz, al)) {t : CType} {path : List LStep}
    (hpl : lplaced dm σ.tags sz al t path = true) {r2 : Mem → Except Err (SV × Mem × BFoot)}
    {v : SV} (h2 : r2 m = .ok (v, m, {})) (hnv : v.num = .ok v) :
    ∃ m', lstore dm σ m t (lat dm σ (ptrs y) path) r2 = .ok m' ∧ LMemOk dm ptrs tab fns m' := by
  simp only [lplaced, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
  obtain ⟨⟨⟨⟨hsc, hle⟩, hal⟩, hal'⟩, hoff⟩ := hpl
  obtain ⟨sv, hl, hv⟩ := lat_prog (σ := σ) hm hy path (fun m => .ok (.ptr (ptrs y), m, {})) 0
    (.ptr (ptrs y)) rfl ⟨sz, al, hy, Nat.zero_le _, by simp⟩ (by omega)
  obtain ⟨-, -, -, -, rfl⟩ := hv
  exact lstore_prog hm hsc hl h2 hnv hy rfl (by simp) (by omega) hal hal' hoff

theorem lzeros_prog (hst : ∀ o m, σ.fst o m = some []) {y : String} {sz al : Nat} (hy : tab y = some (sz, al)) :
    ∀ (zs : List (Nat × CType × List LStep)) {m : Mem}, LMemOk dm ptrs tab fns m →
      zs.all (fun z => lplaced dm σ.tags sz al z.2.1 z.2.2) = true →
      ∃ m', lzeros dm σ (ptrs y) zs m = .ok m' ∧ LMemOk dm ptrs tab fns m'
  | [], m, hm, _ => ⟨m, rfl, hm⟩
  | (_, t, path) :: zs, m, hm, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨m1, h1, hm1⟩ := lstoreAt_prog hm hy h.1 (r2 := lzeroRun dm σ.fst t) (v := lzero t)
      (by
        by_cases hl : t = .float .longDouble
        · subst hl
          exact qbind_ok.2 ⟨(.flt .longDouble 0, m), runOp_ok.2 ⟨.flt .longDouble 0, by
            simp only [fpRun, FOp.val, hst, leave_nil], rfl⟩, rfl⟩
        · rw [lzeroRun_nld dm hl])
      (by cases t <;> rfl)
    obtain ⟨m2, h2, hm2⟩ := lzeros_prog hst hy zs hm1 h.2
    exact ⟨m2, by simp only [lzeros, h1, bind, Except.bind, h2], hm2⟩

/-- **The value of a constant initializer** (`lcinit`, §6.6p7, p8) is what
the semantics gives a scalar that the expression initializes, without a
change of the memory. -/
theorem lcinit_ok (hs : PSane dm) {m : Mem} (hm : LMemOk dm ptrs tab fns m) (hf : FnsIn fns σ) {t : CType}
    {e : Ast.Expr} {w : LCV} (h : lcinit dm ptrs tab σ t e = some w) :
    ∃ sv, ptrConvRun dm ((σ.trAt dm t e).fpAt dm e) t (qty dm σ e) (fun m => qval dm (σ.trAt dm t e) m e) m =
        .ok (sv, m, {}) ∧ LCRel ptrs tab w sv := by
  have hrest : lcptr dm σ.tags tab t (qty dm σ e) (lcval dm ptrs tab σ e) = some w →
      ∃ sv, ptrConvRun dm (σ.fpAt dm e) t (qty dm σ e) (fun m => qval dm σ m e) m = .ok (sv, m, {}) ∧
        LCRel ptrs tab w sv := by
    intro h
    rcases hv : lcval dm ptrs tab σ e with _ | v
    · exfalso
      rw [hv] at h
      unfold lcptr at h
      split at h
      · split at h <;> cases h
      · cases h
      · split at h <;> cases h
      · cases h
    rw [hv] at h
    obtain ⟨sv, h1, h2⟩ := lcval_of (lcrun_ok hs hm hf e) hv
    exact lcptr_ok (σ := σ.fpAt dm e) hm h h1 h2
  unfold lcinit at h
  split at h
  · rename_i c' c hc' hc
    cases h
    obtain ⟨c0, h0, h1⟩ := Option.bind_eq_some_iff.1 hc'
    rw [hc] at h0
    cases h0
    refine ⟨_, trCst_run hs σ hc h1 m, ?_⟩
    split
    · cases c' <;> rfl
    · cases c <;> rfl
  · rename_i hn
    split at h
    · cases h
    have hcn : trCst dm σ.ecs t e = none := by
      rcases h1 : trCst dm σ.ecs t e with _ | c'
      · rfl
      · obtain ⟨c0, h0, -⟩ := Option.bind_eq_some_iff.1 h1
        exact (hn _ _ h1 h0).elim
    rw [show σ.trAt dm t e = σ by simp [PEnv.trAt, hcn]]
    exact hrest h

/-- `linitN` accepts no initializer that has no value (`trNone`). -/
theorem lcinit_trNone {t : CType} {e : Ast.Expr} {w : LCV} (h : lcinit dm ptrs tab σ t e = some w) :
    trNone dm σ t e = false := by
  unfold trNone
  by_cases ht : t = .float .longDouble
  · subst ht
    unfold lcinit at h
    split at h
    · rename_i hc' _; simp [hc']
    · simp at h
  · simp [ht]

/-- The value of a leaf of a list, converted for its scalar, of a list
that `linitN` accepts. -/
theorem lleaf_val (hs : PSane dm) {m : Mem} (hm : LMemOk dm ptrs tab fns m) (hf : FnsIn fns σ) {l : LLeaf}
    (h : l.cv.isSome || (lcinit dm ptrs tab σ l.ty l.e).isSome) :
    ∃ v, lleafRun dm (σ.trAt dm l.ty l.e) (qty dm (σ.trAt dm l.ty l.e) l.e) l (lval dm (σ.trAt dm l.ty l.e) l) m =
      .ok (v, m, {}) ∧ v.num = .ok v := by
  rcases hc : l.cv with _ | x
  · simp only [hc, Option.isSome_none, Bool.false_or] at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨sv', h3, h4⟩ := lcinit_ok hs hm hf hw
    refine ⟨sv', ?_, h4.num⟩
    have hv : lval dm (σ.trAt dm l.ty l.e) l = fun m => qval dm (σ.trAt dm l.ty l.e) m l.e := by
      funext m; simp [lval, hc]
    simp only [lleafRun, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hv, qty_trAt]
    exact h3
  · exact ⟨.int x, by simp [lleafRun, lval, hc], rfl⟩

/-- The pointers and the sizes of the objects that the identifiers in
scope denote (`LObj.nm`): the memory has them where it has the objects. -/
theorem LMemOk.nm {m : Mem} (h : LMemOk dm ptrs tab fns m) (nm : String → Option String) :
    LMemOk dm (fun x => ((nm x).map ptrs).getD default) (fun x => (nm x).bind tab) fns m := by
  refine ⟨h.1, h.2.1, fun x sz al hx => ?_⟩
  obtain ⟨y, hy, ht⟩ := Option.bind_eq_some_iff.1 hx
  simp only [hy, Option.map_some, Option.getD_some]
  exact h.2.2 y sz al ht

/-- The bytes of a bit-field that lie in the object are stored. -/
theorem lbitS_prog {y : String} {sz al : Nat} (hy : tab y = some (sz, al)) {path : List LStep} {bit w U : Nat} :
    ∀ (n : Nat) {m : Mem}, LMemOk dm ptrs tab fns m →
      ((List.range n).all fun i => lplaced dm σ.tags sz al (.int .uchar) (path ++ [.elem (.int .uchar) (bit / 8 + i)])) = true →
      ∃ m', lbitS dm σ (ptrs y) path bit w U n m = .ok m' ∧ LMemOk dm ptrs tab fns m'
  | 0, m, hm, _ => ⟨m, rfl, hm⟩
  | n + 1, m, hm, h => by
    simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨m1, h1, hm1⟩ := lbitS_prog (U := U) (w := w) hy n hm h.1
    obtain ⟨m0, h0, -⟩ := lstoreAt_prog (σ := σ) (r2 := fun m => .ok (.int 0, m, {})) (v := .int 0) hm1 hy h.2 rfl rfl
    obtain ⟨pv, m2, f1, -, -, -, e1, -, -⟩ := Static.lstore_ok h0
    obtain ⟨m3, h3, hm3⟩ := lstoreAt_prog (σ := σ) (v := .int (bfByte bit w n U (byteAt m1 pv.toPtr) : Nat))
      (r2 := fun m => .ok (.int (bfByte bit w n U (byteAt m pv.toPtr) : Nat), m, {})) hm1 hy h.2 rfl rfl
    refine ⟨m3, ?_, hm3⟩
    simp only [lbitS, h1, bind, Except.bind, e1]
    exact h3

/-- The leaves of a list, each in the object (`lleafIn`) and of an expression that
has a value, are stored. -/
theorem lleavesS_prog (hs : PSane dm) (hf : FnsIn fns σ) (nm : String → Option String) {y : String} {sz al : Nat} (hy : tab y = some (sz, al)) :
    ∀ (ls : List LLeaf) {m : Mem}, LMemOk dm ptrs tab fns m →
      ls.all (fun l => l.pk.isSome || (lleafIn dm σ.tags sz al l &&
        (l.cv.isSome || (lcinit dm (fun x => ((nm x).map ptrs).getD default)
          (fun x => (nm x).bind tab) σ l.ty l.e).isSome))) = true →
      ∃ m', lleavesS dm σ (ptrs y) ls m = .ok m' ∧ LMemOk dm ptrs tab fns m'
  | [], m, hm, _ => ⟨m, rfl, hm⟩
  | l :: ls, m, hm, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hl, h⟩ := h
    rcases hpk : l.pk with _ | k
    · simp only [hpk, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hl
      obtain ⟨hpl, hval⟩ := hl
      have hno : (l.cv.isNone && trNone dm σ l.ty l.e) = false := by
        rcases hc : l.cv with _ | x
        · simp only [hc, Option.isSome_none, Bool.false_or] at hval
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hval
          simp [lcinit_trNone hw]
        · rfl
      obtain ⟨v, hv, hnv⟩ := lleaf_val hs (hm.nm nm) hf hval
      obtain ⟨m1, h1, hm1⟩ : ∃ m1, lleafS dm σ (ptrs y) l m = .ok m1 ∧ LMemOk dm ptrs tab fns m1 := by
        unfold lleafIn at hpl
        unfold lleafS
        rcases hb : l.bf with _ | ⟨bit, w⟩ <;> simp only [hpk, hb] at hpl ⊢
        · obtain ⟨m1, h1, hm1⟩ := lstoreAt_prog (σ := σ.trAt dm l.ty l.e) hm hy (by rw [trAt_tags]; exact hpl) hv hnv
          exact ⟨m1, by simp only [lleaves, hpk, hb, h1, bind, Except.bind], hm1⟩
        · cases hty : l.ty with
          | int k =>
            simp only [hty] at hpl
            obtain ⟨m1, h1, hm1⟩ := lbitS_prog (σ := σ) (w := w)
              (U := ((bfBits w (dm.convert k v.toInt)) * 2 ^ (bit % 8)).toNat) hy _ hm hpl
            refine ⟨m1, ?_, hm1⟩
            simp only [hty] at hv ⊢
            simp only [qnum_of hv hnv, bind, Except.bind, h1]
          | _ => simp [hty] at hpl
      obtain ⟨m2, h2, hm2⟩ := lleavesS_prog hs hf nm hy ls hm1 h
      exact ⟨m2, by simp only [lleavesS, hpk, Option.isNone_none, Bool.true_and, hno, Bool.false_eq_true,
        ↓reduceIte, h1, bind, Except.bind, h2], hm2⟩
    · obtain ⟨m2, h2, hm2⟩ := lleavesS_prog hs hf nm hy ls hm h
      exact ⟨m2, by simp only [lleavesS, lleafS, hpk, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        lleaves, bind, Except.bind, h2], hm2⟩

/-- The initialization of an object of `tab` with an initializer that
`linitN` accepts succeeds (§6.7.9p8–p11, p17–p21, `linitS`). -/
theorem linitS_prog (hs : PSane dm) {m : Mem} (hm : LMemOk dm ptrs tab fns m) (o : LObj) (hf : FnsIn fns o.σ)
    (i : Ast.Init)
    (h : linitN dm ptrs tab o i = true) :
    ∃ m', linitS dm o.σ m o.ty (ptrs o.name) i = .ok m' ∧ LMemOk dm ptrs tab fns m' := by
  cases i with
  | expr e =>
    simp only [linitN, linitC] at h
    rcases hy : tab o.name with _ | ⟨sz, al⟩ <;> simp only [hy, Bool.false_eq_true,
      Bool.and_eq_true] at h
    obtain ⟨hpl, hval⟩ := h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hval
    obtain ⟨sv', h3, h4⟩ := lcinit_ok hs (hm.nm o.nm) hf hw
    simp only [linitS, lcinit_trNone hw, Bool.false_eq_true, ↓reduceIte, linit, qty_trAt]
    exact lstoreAt_prog (σ := o.σ.trAt dm o.ty e) (path := []) hm hy (by rw [trAt_tags]; exact hpl) (r2 := settled _)
      (by simp only [settled, h3]; rfl) h4.num
  | list items b =>
    simp only [linitN, linitC] at h
    simp only [linitS]
    rcases hy : tab o.name with _ | ⟨sz, al⟩
    · simp [hy] at h
    rcases hl : lobj dm o.σ.ecs o.σ.tags o.σ.bits (lok dm o.σ) lfuel o.ty 0 [] (.list items b)
      with _ | ls
    · exact ⟨m, rfl, hm⟩
    simp only [hy, hl, Bool.and_eq_true] at h
    dsimp only
    generalize lover dm o.σ.tags ls = ls at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m1, e1, hm1⟩ := lzeros_prog (σ := o.σ.atStart) (fun _ _ => rfl) hy _ hm h1
    obtain ⟨m2, e2, hm2⟩ := lzeros_prog (σ := o.σ.atStart) (fun _ _ => rfl) hy
      ((lscalars dm o.σ.tags (lpick ls) lfuel o.ty 0 []).filter
        fun z => !lcovers dm o.σ.tags ls z.1 z.2.1) hm1 (by
      simp only [List.all_eq_true, List.mem_filter] at h2 ⊢
      intro z hz
      exact h2 z hz.1)
    obtain ⟨m3, e3, hm3⟩ := lleavesS_prog hs hf o.nm hy ls hm2 h3
    exact ⟨m3, by simp only [e1, e2, e3, bind, Except.bind], hm3⟩

/-- The initializations of the objects `os` with static storage
duration, each with an initializer that `linitN` accepts, succeed
(§5.1.2p1, §6.7.9p4, `linitObjs`). -/
theorem linitObjs_prog (hs : PSane dm) : ∀ (os : List LObj) {m : Mem}, LMemOk dm ptrs tab fns m →
    (∀ o ∈ os, FnsIn fns o.σ) →
    (∀ o ∈ os, o.init.all (linitN dm ptrs tab o) = true) →
    ∃ m', linitObjs dm ptrs os m = .ok m' ∧ LMemOk dm ptrs tab fns m'
  | [], m, hm, _, _ => ⟨m, rfl, hm⟩
  | o :: os, m, hm, hf, h => by
    have hfs : ∀ o ∈ os, FnsIn fns o.σ := fun o' h' => hf o' (List.mem_cons_of_mem _ h')
    have ho := h o (List.mem_cons_self ..)
    have hos : ∀ o ∈ os, o.init.all (linitN dm ptrs tab o) = true :=
      fun o' h' => h o' (List.mem_cons_of_mem _ h')
    rcases hi : o.init with _ | i
    · obtain ⟨m2, e2, hm2⟩ := linitObjs_prog hs os hm hfs hos
      exact ⟨m2, by simp only [linitObjs, hi, bind, Except.bind, e2], hm2⟩
    · rw [hi] at ho
      obtain ⟨m1, e1, hm1⟩ := linitS_prog hs hm o (hf o (List.mem_cons_self ..)) i (by simpa using ho)
      obtain ⟨m2, e2, hm2⟩ := linitObjs_prog hs os hm1 hfs hos
      exact ⟨m2, by simp only [linitObjs, hi, e1, bind, Except.bind, e2], hm2⟩

/-! ### The memory the program starts with -/

theorem limit_le_top (pf : Platform) (top : Nat) : pf.limit top ≤ top := by
  unfold Platform.limit
  generalize pf.devices = ds
  induction ds generalizing top with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem allocFuns_inv : ∀ (fns : List String) {m m' : Mem}, allocFuns fns m = some m' → m.WF →
    m'.WF ∧ m'.limit = m.limit
  | [], m, m', h, hw => by cases h; exact ⟨hw, rfl⟩
  | f :: fns, m, m', h, hw => by
    simp only [allocFuns] at h
    split at h
    · rename_i m1 id ha
      obtain ⟨h1, h2⟩ := allocFuns_inv fns h (Mem.alloc_wf hw ha)
      obtain ⟨-, -, -, -, e⟩ := alloc_fits ha
      exact ⟨h1, h2.trans e⟩
    · cases h

theorem allocObjs_inv : ∀ (objs : List LObj) {m m' : Mem}, allocObjs dm objs m = some m' → m.WF →
    m'.WF ∧ m'.limit = m.limit
  | [], m, m', h, hw => by cases h; exact ⟨hw, rfl⟩
  | o :: objs, m, m', h, hw => by
    simp only [allocObjs] at h
    split at h
    · split at h
      · rename_i m1 id ha
        obtain ⟨h1, h2⟩ := allocObjs_inv objs h (Mem.alloc_wf hw ha)
        obtain ⟨-, -, -, -, e⟩ := alloc_fits ha
        exact ⟨h1, h2.trans e⟩
      · cases h
    · cases h

/-- An allocation keeps the allocations before it, and adds one of its
kind. -/
theorem alloc_has {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (h : m.alloc k sz al ro init = some (m', id)) :
    (∀ (i : Nat) (a : Allocation), m.allocs[i]? = some a → m'.allocs[i]? = some a) ∧
      ∃ (i : Nat) (a : Allocation), m'.allocs[i]? = some a ∧ a.kind = k := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun i a ha => ?_, _, _, List.getElem?_concat_length, rfl⟩
    show (m.allocs ++ [_])[i]? = some a
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]
    exact ha
  · cases h

/-- After the functions `fns` are allocated each has an allocation. -/
theorem allocFuns_has : ∀ (fns : List String) {m m' : Mem}, allocFuns fns m = some m' →
    (∀ (i : Nat) (a : Allocation), m.allocs[i]? = some a → m'.allocs[i]? = some a) ∧
      ∀ g ∈ fns, ∃ (i : Nat) (a : Allocation), m'.allocs[i]? = some a ∧ a.kind = .function g
  | [], m, m', h => by cases h; exact ⟨fun _ _ h => h, fun _ h => by cases h⟩
  | f :: fns, m, m', h => by
    simp only [allocFuns] at h
    split at h
    · rename_i m1 id ha
      obtain ⟨h1, i, a, h2, h3⟩ := alloc_has ha
      obtain ⟨h4, h5⟩ := allocFuns_has fns h
      refine ⟨fun i a h => h4 i a (h1 i a h), fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨i, a, h4 i a h2, h3⟩
      · exact h5 g hg
    · cases h

/-- The memory the program starts with (`InitMem`), whose objects are at
their pointers (`ZeroObjs`), has them where `lcrun` takes them to be, on
a target whose addresses have no more bits than its pointers. -/
theorem LMemOk.init {xlen : Nat} {pf : Platform} {objs os : List LObj} {fns : List String}
    {m0 : Mem} (hi : InitMem dm xlen pf objs fns m0) (hz : ZeroObjs dm objs ptrs m0)
    (hos : ∀ o ∈ os, o ∈ objs) (hx : xlen ≤ 8 * dm.sizeofPointer) :
    LMemOk dm ptrs (ltab dm os) fns m0 := by
  obtain ⟨m1, h1, h2⟩ := Option.bind_eq_some_iff.1 hi
  obtain ⟨w1, l1⟩ := allocObjs_inv objs h1 (by intro a ha; simp [emptyMem] at ha)
  obtain ⟨w2, l2⟩ := allocFuns_inv fns h2 w1
  have hlim : m0.limit ≤ 2 ^ (8 * dm.sizeofPointer) := by
    rw [l2, l1]
    exact Nat.le_trans (limit_le_top _ _) (Nat.pow_le_pow_right (by omega) hx)
  refine ⟨w2, (allocFuns_has fns h2).2, fun y sz al hy => ?_⟩
  simp only [ltab] at hy
  obtain ⟨o, hf, hsa⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨⟨sz0, al0⟩, hsa0, he⟩ := Option.map_eq_some_iff.1 hsa
  cases he
  clear hsa
  have ho := List.mem_of_find?_eq_some hf
  have hn : o.name = y := by simpa using List.find?_some hf
  subst hn
  obtain ⟨id, a, sz', al', hp, ha, hb, hsa', hsz, -, hk, hl, hro, hal, hlt⟩ := hz.1 o (hos o ho)
  rw [hsa0] at hsa'
  cases hsa'
  dsimp only
  exact ⟨id, a, hp, ha, hb, by omega, hl, hk, hro, hal, by omega⟩

/-- The initializations of the objects with static storage duration of
a translation unit that `lunit` accepts succeed in the memory the
program starts with (§5.1.2p1, §6.7.9p4, `linitObjs`). -/
theorem linitObjs_init (hs : PSane dm) {frame : String → Nat} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os objs : List LObj} {xlen : Nat} {pf : Platform}
    {fns : List String} {m0 : Mem} (hu : lunit dm frame ptrs { ids := fun _ => none } tu = some (fs, os))
    (hfn : ∀ g ∈ fs.map (·.1), g ∈ fns)
    (hi : InitMem dm xlen pf objs fns m0) (hz : ZeroObjs dm objs ptrs m0)
    (hos : ∀ o ∈ os, o ∈ objs) (hx : xlen ≤ 8 * dm.sizeofPointer) :
    ∃ m1, linitObjs dm ptrs os m0 = .ok m1 := by
  have hfs := lunit_fnsIn hu
  have hc : lunitOk dm ptrs (fs, os) = true := by
    unfold lunit at hu
    obtain ⟨r', -, h2⟩ := Option.bind_eq_some_iff.1 hu
    split at h2
    · cases h2; assumption
    · cases h2
  simp only [lunitOk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨m1, h, -⟩ := linitObjs_prog hs os (LMemOk.init hi hz hos hx)
    (fun o ho x g r ps v hx => hfn g (hfs o ho x g r ps v hx)) hc.2
  exact ⟨m1, h⟩

end

end safecc.Front.Sem
