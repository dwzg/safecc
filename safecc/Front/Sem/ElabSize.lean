-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabConst
import safecc.Front.Sem.ElabGenTy
import safecc.Front.Sem.ElabPtr
import safecc.Front.Sem.ElabCast

/-!
# The sizes of objects and types that the elaborator folds

An integer constant expression may take `sizeof` of an object in scope
and `sizeof` and `_Alignof` of a type a tag or a typedef name in scope
names (§6.6p6, §6.5.3.4p2, p3; `iceT`, `szScope`). The operand of `sizeof`
is not evaluated: only its type matters. `elab_shape` says that the
elaborator gives an operand of the fragment (`szShape`) the type the
surface semantics gives it (`pty`), and changes nothing of its state but
the references it notes, which `sizeof` drops. It needs only what the
elaborator's state says of the identifiers and the types in scope
(`SzScope`), so it holds at file scope as in a function.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv}

/-- The elaborator's state agrees with the scope `σ` on what the types of
expressions depend on: the enumeration constants and the tags
(`IceAgrees`), the typedef names (§6.7.8p3), the types and their members
(`MemAgrees`), and the types of the objects in scope (§6.2.1p4). -/
structure SzScope (dm : DataModel) (σ : PEnv) (s : Elab.St) : Prop where
  ice : IceAgrees dm σ s
  tdef : TdOk σ.tds s.ids
  mem : MemAgrees σ s
  guard : s.guard = false
  obj : ∀ x t c p, σ.ids x = some (.obj t c p) → ∃ core q st,
    s.ids.findSome? (·.lookup x) = some (.var core q st) ∧ q.ty = t ∧ q.const = c.const ∧
      q.volatile = c.volatile

theorem PAgrees.sz {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env} (h : PAgrees dm σ s ctx env) :
    SzScope dm σ s :=
  ⟨h.ice, h.tdef, h.mem, h.guard, fun x t c p hx => by
    obtain ⟨core, q, st, h1, h2, h3, h4, -⟩ := h.obj x t c p hx
    exact ⟨core, q, st, h1, h2, h3, h4⟩⟩

/-- The state `s'` is `s` but for the references the elaborator noted. -/
def Refs (s s' : Elab.St) : Prop := s' = { s with refs := s'.refs }

theorem Refs.refl (s : Elab.St) : Refs s s := rfl

theorem Refs.trans {s1 s2 s3 : Elab.St} (h : Refs s1 s2) (h' : Refs s2 s3) : Refs s1 s3 := by
  unfold Refs at *; rw [h', h]

theorem SzScope.refs {s s' : Elab.St} (h : SzScope dm σ s) (hr : Refs s s') : SzScope dm σ s' := by
  rw [hr]
  exact ⟨⟨h.ice.dm, h.ice.enum, h.ice.stag⟩, h.tdef,
    ⟨h.mem.comps, h.mem.tenv, h.mem.bits, h.mem.bitsOk, h.mem.flex, h.mem.quals⟩, h.guard, h.obj⟩

/-- An integer constant expression without side effects is no pointer
(§6.6p6). -/
theorem pty_ice : ∀ (e : Ast.Expr) {k : IntKind} {x : Int} {c : Cl},
    iceVal dm σ e = some (k, x) → pty dm σ e = some c → ∃ k', c = .rv (.int k')
  | .const (.int v k'), k, x, c, h, hp | .const (.char v k'), k, x, c, h, hp => by
    simp only [pty] at hp
    split at hp <;> cases hp
    exact ⟨_, rfl⟩
  | .ident y, k, x, c, h, hp => by
    simp only [iceVal, iceValS] at h
    simp only [pty] at hp
    split at h
    · cases h
    rename_i hr
    simp only [hr] at hp
    split at h
    · rename_i v hv
      unfold enumOf at hv
      split at hv <;> cases hv
      rename_i hi
      rw [hi] at hp
      dsimp only at hp
      by_cases hin : dm.inRange .int v
      · rw [if_pos hin] at hp; cases hp; exact ⟨_, rfl⟩
      · rw [if_neg hin] at hp; cases hp
    · cases h
  | .paren e, k, x, c, h, hp => by
    simp only [iceVal, iceValS] at h
    simp only [pty] at hp
    exact pty_ice e h hp
  | .unary op e, k, x, c, h, hp => by
    simp only [iceVal, iceValS] at h
    simp only [pty] at hp
    split at h
    · split at hp
      · rename_i ce hpe
        by_cases h1 : op = "&"
        · subst h1; simp at h
        by_cases h2 : op = "*"
        · subst h2; simp at h
        simp only [h1, h2, ↓reduceIte] at hp
        repeat' split at hp
        all_goals first | (cases hp; exact ⟨_, rfl⟩) | cases hp
      · cases hp
    · cases h
  | .binary op a b, k, x, c, h, hp => by
    simp only [iceVal, iceValS] at h
    simp only [pty] at hp
    split at h
    · rename_i ha hb
      split at hp
      · rename_i ca cb hpa hpb
        obtain ⟨ka, rfl⟩ := pty_ice a ha hpa
        obtain ⟨kb, rfl⟩ := pty_ice b hb hpb
        simp only [Cl.vt] at hp
        cases op <;> cases hp <;> exact ⟨_, rfl⟩
      · cases hp
    · cases h
  | .cond d a b, k, x, c, h, hp => by
    simp only [pty] at hp
    repeat' split at hp
    all_goals first | (cases hp; exact ⟨_, rfl⟩) | cases hp
  | .cast .., _, _, _, _, hp | .sizeofE _, _, _, _, _, hp | .sizeofT _, _, _, _, _, hp
  | .alignofT _, _, _, _, _, hp | .string _, _, _, _, _, hp | .generic .., _, _, _, _, hp
  | .call .., _, _, _, _, hp | .postfix .., _, _, _, _, hp | .trailing .., _, _, _, _, hp | .compound .., _, _, _, _, hp
  | .prefix .., _, _, _, _, hp | .assign .., _, _, _, _, hp => by simp [pty] at hp
  | .index .., _, _, _, h, _ | .member .., _, _, _, h, _ | .comma .., _, _, _, h, _ => by
    simp [iceVal, iceValS] at h
  | .const (.kw _), _, _, _, h, _ | .const (.ident _), _, _, _, h, _
  | .const (.float _), _, _, _, h, _ | .const (.str ..), _, _, _, h, _
  | .const (.punct _), _, _, _, h, _ => by simp [iceVal, iceValS] at h

/-- What the elaborator gives for an operand of `sizeof`: an expression of
its type, no bit-field and no function. -/
structure Shaped (v : EV) (t : CType) (c : Qual) : Prop where
  t : v.t = t
  lv : v.lv = true
  fn : v.fn = false
  bits : v.bits = none
  const : v.const = c.const
  vol : v.volatile = c.volatile

theorem Shaped.rval {v v' : EV} {t : CType} {c : Qual} {s s' : Elab.St} {E : TypeEnv}
    (h : Shaped v t c) (hw : (Cl.lv t c).WF E) (he : Elab.rval v s = .ok (v', s')) :
    s' = s ∧ v'.t = (Cl.lv t c).vt := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hq := hw.1
  unfold Elab.rval at he
  simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at he
  cases t with
  | array e n =>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | int k =>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | pointer q u =>
    cases hv : c.volatile <;>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at he <;>
      obtain ⟨rfl, rfl⟩ := he <;> exact ⟨rfl, rfl⟩
  | composite k tag =>
    simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, isComplete, get,
      getThe, MonadStateOf.get, StateT.get] at he
    split at he
    · obtain ⟨_, _, h7, -⟩ := st_bind_ok.1 he
      exact absurd h7 err_ok
    · cases he
      exact ⟨rfl, rfl⟩
  | float k =>
    have hw2 := hw.2
    cases hv : c.volatile <;> cases k <;> first | (simp [volTy, hv] at hw2; done) |
      (simp only [hv, Elab.Fp.repr, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he; cases he; exact ⟨rfl, rfl⟩)
  | _ => simp [objTy] at hq

theorem ptrPlus_t {p i v : EV} {neg : Bool} {s s' : Elab.St}
    (h : ptrPlus p i neg s = .ok (v, s')) : s' = s ∧ v.t = p.t := by
  unfold ptrPlus at h
  obtain ⟨el, s1, h1, h⟩ := st_bind_ok.1 h
  obtain ⟨k, s2, h2, h⟩ := st_bind_ok.1 h
  obtain ⟨s3, s4, h3, h⟩ := st_bind_ok.1 h
  have e1 : s1 = s := by
    unfold elemOf at h1
    cases hp : p.t <;> simp only [hp] at h1 <;> try exact absurd h1 err_ok
    obtain ⟨b, s5, h4, h1⟩ := st_bind_ok.1 h1
    cases h4
    split at h1
    · obtain ⟨_, _, h7, -⟩ := st_bind_ok.1 h1
      exact absurd h7 err_ok
    · cases h1; rfl
  have e2 : s2 = s1 := by
    unfold kindOf at h2
    cases hi : i.t <;> simp only [hi] at h2 <;> try exact absurd h2 err_ok
    cases h2; rfl
  cases h3
  cases h
  exact ⟨e2.trans e1, rfl⟩

/-- What the elaborator gives for the operands of `sizeof` of the fragment:
an lvalue (`Shaped`), or an enumeration constant, an `int` (§6.4.4.3p2). -/
def ShapedCl (v : EV) : Cl → Prop
  | .lv t c => Shaped v t c
  | .rv t => t = .int .int ∧ v.t = .int .int ∧ v.lv = false ∧ v.fn = false

theorem ShapedCl.rval {v v' : EV} {c : Cl} {s s' : Elab.St} {E : TypeEnv}
    (h : ShapedCl v c) (hq : c.WF E) (he : Elab.rval v s = .ok (v', s')) :
    s' = s ∧ v'.t = c.vt := by
  cases c with
  | lv t c => exact Shaped.rval h hq he
  | rv t =>
    obtain ⟨rfl, h1, h2, h3⟩ := h
    rw [rval_plain h3 h2] at he
    cases he
    exact ⟨rfl, h1⟩

/-- **The type the elaborator gives an operand of `sizeof`** of the fragment
(`szShape`, §6.5.3.4p2) is the one the surface semantics gives it (`pty`),
and the elaborator's state is as before but for the references it notes. -/
theorem elab_shape (hsn : Sane dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St},
      SzScope dm σ s → szShape dm σ e = true → pty dm σ e = some c →
      elabExpr n e s = .ok (v, s') → Refs s s' ∧ ShapedCl v c
  | e, 0, s, c, v, s', ha, hs, ht, he => by
    rw [elabExpr] at he; exact absurd he err_ok
  | .ident x, n + 1, s, c, v, s', ha, hs, ht, he => by
    simp only [pty] at ht
    split at ht
    · cases ht
    rename_i hres
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    split at ht
    · rename_i t q p hx
      split at ht
      · cases ht
        obtain ⟨core, qt, st, h1, rfl, h3, h4⟩ := ha.obj x _ _ p hx
        rw [h1] at he
        cases st
        · cases he
          exact ⟨rfl, rfl, rfl, rfl, rfl, h3, h4⟩
        · cases he
          exact ⟨rfl, rfl, rfl, rfl, rfl, h3, h4⟩
      · cases ht
    · rename_i w hx
      split at ht
      · cases ht
        rw [ha.ice.enum x w hx] at he
        cases he
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases ht
    · cases ht
  | .paren e, n + 1, s, c, v, s', ha, hs, ht, he => by
    simp only [szShape] at hs
    simp only [pty] at ht
    rw [elabExpr] at he
    exact elab_shape hsn e n ha hs ht he
  | .unary op e, n + 1, s, c, v, s', ha, hs, ht, he => by
    obtain ⟨rfl, hs⟩ : op = "*" ∧ szShape dm σ e = true := by
      unfold szShape at hs
      split at hs <;> simp_all
    simp only [pty] at ht
    rcases hp : pty dm σ e with _ | ce <;> rw [hp] at ht
    · cases ht
    simp only [String.reduceEq, ↓reduceIte] at ht
    rw [elabExpr] at he
    el_simp at he
    replace he := bind_ok.1 he
    obtain ⟨⟨v0, s1⟩, h1, he⟩ := he
    replace he := bind_ok.1 he
    obtain ⟨⟨v1, s2⟩, h2, he⟩ := he
    obtain ⟨hR, h3⟩ := elab_shape hsn e n ha hs hp h1
    obtain ⟨rfl, h4⟩ := h3.rval (pty_wf e hp) h2
    split at ht
    · rename_i q t hv
      split at ht
      · rename_i hot
        cases ht
        simp only [Bool.and_eq_true] at hot
        dsimp only at he
        rw [derefEV_eq (h4.trans hv) hot.1 _ (ha.refs hR).guard] at he
        cases he
        exact ⟨hR, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases ht
    · cases ht
  | .index a i, n + 1, s, c, v, s', ha, hs, ht, he => by
    simp only [szShape, Bool.and_eq_true] at hs
    obtain ⟨hs, hi⟩ := hs
    obtain ⟨⟨k, x⟩, hi⟩ := Option.isSome_iff_exists.1 hi
    simp only [pty] at ht
    rcases hp : pty dm σ a with _ | ca <;> rw [hp] at ht
    · cases ht
    rcases hpi : pty dm σ i with _ | ci <;> rw [hpi] at ht
    · cases ht
    rw [elabExpr] at he
    el_simp at he
    replace he := bind_ok.1 he
    obtain ⟨⟨a0, s1⟩, h1, he⟩ := he
    replace he := bind_ok.1 he
    obtain ⟨⟨a1, s2⟩, h2, he⟩ := he
    obtain ⟨hR, h3⟩ := elab_shape hsn a n ha hs hp h1
    obtain ⟨rfl, h4⟩ := h3.rval (pty_wf a hp) h2
    replace he := bind_ok.1 he
    obtain ⟨⟨i0, s3⟩, h5, he⟩ := he
    replace he := bind_ok.1 he
    obtain ⟨⟨i1, s4⟩, h6, he⟩ := he
    obtain ⟨rfl, tI, lI, fI, -⟩ := elab_ice hsn i n (ha.refs hR).ice hi h5
    rw [rval_plain fI lI] at h6
    cases h6
    replace he := bind_ok.1 he
    obtain ⟨⟨i2, s5⟩, h7, he⟩ := he
    have hg := (ha.refs hR).guard
    have hi2 : i2 = i0 ∧ s5 = s3 := by
      revert h7
      dsimp only
      generalize a0.t = T
      generalize a1.e = E
      intro h7
      split at h7
      · simp [StateT.get, bind, StateT.bind, hg, pure, StateT.pure, Except.pure, Except.bind] at h7
        exact ⟨h7.1.symm, h7.2.symm⟩
      · rename_i p
        simp only [StateT.get, bind, StateT.bind, pure, Except.pure, Except.bind] at h7
        cases hL : List.lookup p s3.counts with
        | none =>
          simp only [hL, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h7
          exact ⟨h7.1.symm, h7.2.symm⟩
        | some ck =>
          simp only [hL, hg, Bool.false_eq_true, ite_false, StateT.pure, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h7
          exact ⟨h7.1.symm, h7.2.symm⟩
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h7
        exact ⟨h7.1.symm, h7.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hi2
    replace he := bind_ok.1 he
    obtain ⟨⟨w, s6⟩, h8, he⟩ := he
    dsimp only at he
    have hvt := (pty_wf a hp).vt
    dsimp only at h8
    unfold addEV at h8
    rw [h4, tI] at h8
    dsimp only at ht
    generalize ca.vt = A at ht h4 hvt h8
    split at ht
    · split at ht
      · rename_i hot
        cases ht
        obtain ⟨rfl, hw⟩ := ptrPlus_t h8
        simp only [Bool.and_eq_true] at hot
        rw [derefEV_eq (hw.trans h4) hot.1 _ hg] at he
        cases he
        exact ⟨hR, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases ht
    · rename_i hci
      obtain ⟨k', rfl⟩ := pty_ice i hi hpi
      cases hci
    · cases ht
  | .member e arrow f, n + 1, s, c, v, s', ha, hs, ht, he => by
    simp only [szShape] at hs
    simp only [pty] at ht
    split at ht
    · rename_i ce hpe
      split at ht
      · rename_i k tag q hb
        split at ht
        · rename_i o t c' hm
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨hot, rfl⟩ := ht
          rw [elabExpr] at he
          el_simp at he
          have key : ∀ {v0 : EV} {s0 : Elab.St}, Shaped v0 (.composite k tag) q →
              Refs s s0 → selectMember v0 f s0 = .ok (v, s') →
              Refs s s' ∧ Shaped v t (q.or c') := by
            intro v0 s0 h0 h1 h2
            have hm0 : MemAgrees σ s0 := (ha.refs h1).mem
            obtain ⟨ce1, -, hx⟩ := selectMember_mem hm0 h0.t hm h2
            cases hx
            exact ⟨h1, rfl, rfl, rfl, rfl, by simp [h0.const], by simp [h0.vol]⟩
          cases arrow with
          | false =>
            cases ce with
            | rv _ => simp [Cl.base] at hb
            | lv t0 q0 =>
              simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              replace he := bind_ok.1 he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := he
              obtain ⟨hR, h2⟩ := elab_shape hsn e n ha hs hpe h1
              have h2' : Shaped v0 (.composite k tag) q0 := h2
              dsimp only at he
              simp only [h2'.lv, h2'.t] at he
              exact key h2' hR (selectMarked_mem (ha.refs hR).mem h2'.t hm he)
          | true =>
            simp only [Cl.base, ↓reduceIte] at hb
            split at hb
            · rename_i q1 t1 hv
              cases hb
              replace he := bind_ok.1 he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := he
              replace h1 := bind_ok.1 h1
              obtain ⟨⟨v1, s1⟩, h3, h1⟩ := h1
              replace h1 := bind_ok.1 h1
              obtain ⟨⟨v2, s2⟩, h4, h1⟩ := h1
              obtain ⟨hR, h2⟩ := elab_shape hsn e n ha hs hpe h3
              obtain ⟨rfl, h5⟩ := h2.rval (pty_wf e hpe) h4
              have hwf := hv ▸ (pty_wf e hpe).vt
              have hoc : objTy σ.tags (.composite k tag) = true := by
                simpa using objTy_ptr_comp hwf
              dsimp only at h1
              rw [derefEV_eq (h5.trans hv) hoc _ (ha.refs hR).guard] at h1
              cases h1
              dsimp only at he
              exact key ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hR (selectMarked_mem (ha.refs hR).mem rfl hm he)
            · cases hb
        · cases ht
      · cases ht
    · cases ht
  | .const _, _ + 1, _, _, _, _, _, hs, _, _ | .string _, _ + 1, _, _, _, _, _, hs, _, _
  | .generic .., _ + 1, _, _, _, _, _, hs, _, _ | .call .., _ + 1, _, _, _, _, _, hs, _, _
  | .postfix .., _ + 1, _, _, _, _, _, hs, _, _ | .trailing .., _ + 1, _, _, _, _, _, hs, _, _ | .compound .., _ + 1, _, _, _, _, _, hs, _, _
  | .prefix .., _ + 1, _, _, _, _, _, hs, _, _ | .sizeofE _, _ + 1, _, _, _, _, _, hs, _, _
  | .sizeofT _, _ + 1, _, _, _, _, _, hs, _, _ | .alignofT _, _ + 1, _, _, _, _, _, hs, _, _
  | .cast .., _ + 1, _, _, _, _, _, hs, _, _ | .binary .., _ + 1, _, _, _, _, _, hs, _, _
  | .cond .., _ + 1, _, _, _, _, _, hs, _, _ | .assign .., _ + 1, _, _, _, _, _, hs, _, _
  | .comma .., _ + 1, _, _, _, _, _, hs, _, _ => by simp [szShape] at hs

/-! ### `offsetof` (§7.19p3) -/

/-- What the elaborator gives for an lvalue in `((T *)0)`: one of the type
`t` at the offset `o` from the null pointer, whose address it folds, in
which no object is. -/
structure OffLv (dm : DataModel) (E : TypeEnv) (v : EV) (t : CType) (o : Nat) : Prop where
  t : v.t = t
  lv : v.lv = true
  fn : v.fn = false
  bits : v.bits = none
  temp : v.temp = false
  addr : ∀ static, constAddr dm E static v.e = some (none, (o : Int))
  closed : closedConst v.e = true

/-- The address of a member of an lvalue at a constant address with no
object, folded: the offsets add up while they are in the address space. -/
theorem MChain.constAddr {E : TypeEnv} {e0 e : Expr} {o : Nat} (h : MChain E e0 e o) :
    ∀ {static : Ident → Bool} {b : Nat}, b + o < 2 ^ (8 * dm.sizeofPointer) →
      Elab.constAddr dm E static e0 = some (none, (b : Int)) →
      Elab.constAddr dm E static e = some (none, ((b + o : Nat) : Int)) := by
  have key : ∀ {b o : Nat}, b + o < 2 ^ (8 * dm.sizeofPointer) →
      ((b : Int) + (o : Int)) % 2 ^ (8 * dm.sizeofPointer) = ((b + o : Nat) : Int) := by
    intro b o hb
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb)]
    omega
  induction h with
  | one hm =>
    intro static b hb h0
    simp only [Elab.constAddr, h0, hm, key hb]
  | @step e0 e k tag f o o' t hm _ ih =>
    intro static b hb h0
    rw [← Nat.add_assoc]
    refine ih (by omega) ?_
    simp only [Elab.constAddr, h0, hm, key (show b + o < _ by omega)]

theorem MChain.closed {E : TypeEnv} {e0 e : Expr} {o : Nat} (h : MChain E e0 e o) :
    closedConst e0 = true → closedConst e = true := by
  induction h with
  | one _ => exact fun h => h
  | step _ _ ih => exact fun h => ih h

/-- The elaborator gives the null pointer to `T` for `((T *)0)` (`offBase`,
§6.3.2.3p3), and leaves its state as it is. -/
theorem elab_offBase (hsn : Sane dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {k : CompositeKind} {tag : String} {v : EV}
      {s' : Elab.St}, SzScope dm σ s → offBase σ e = some (k, tag) →
      elabExpr n e s = .ok (v, s') →
      s' = s ∧ (∃ q, v.t = .pointer q (.composite k tag)) ∧ v.lv = false ∧ v.fn = false ∧
        (∀ E static, Elab.constVal dm E static v.e = some (.addr none 0)) ∧ closedConst v.e = true
  | e, 0, s, k, tag, v, s', ha, hb, he => by
    rw [elabExpr] at he; exact absurd he err_ok
  | .paren e, n + 1, s, k, tag, v, s', ha, hb, he => by
    simp only [offBase] at hb
    rw [elabExpr] at he
    exact elab_offBase hsn e n ha hb he
  | .cast tn e, n + 1, s, k, tag, v, s', ha, hb, he => by
    unfold offBase at hb
    split at hb
    · rename_i h; cases h
    · rename_i tn' x k' h
      cases h
      split at hb
      · rename_i q k1 tag1 hlt
        split at hb
        · rename_i hx
          subst hx
          cases hb
          rw [elabExpr] at he
          el_simp at he
          rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
          obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName ha.ice.stag ha.tdef hlt h0
          cases n with
          | zero =>
            rw [elabExpr] at he
            split at he
            · cases he
            · rename_i h; exact absurd h err_ok
          | succ n =>
          rw [elabExpr] at he
          el_simp at he
          rw [rval_plain rfl rfl] at he
          have hd : s0.dm = dm := ha.ice.dm
          have h0r := inRange_zero hsn k'
          have hn : isNullConst { e := .intConst k' ((0 : Nat) : Int), t := .int k' } s0 =
              .ok (true, s0) := by
            simp [isNullConst, intConstOf, Elab.cval, isInt, iceExpr, Elab.constVal, hd, h0r, bind,
              StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
              Except.bind]
          simp only [hqt, StateT.bind] at he
          rw [hn] at he
          simp only [bind, Except.bind, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨rfl, ⟨_, rfl⟩, rfl, rfl, fun _ _ => by simp [Elab.constVal], rfl⟩
        · cases hb
      · cases hb
    · cases hb
  | .const _, _ + 1, _, _, _, _, _, _, hs, _ | .string _, _ + 1, _, _, _, _, _, _, hs, _
  | .generic .., _ + 1, _, _, _, _, _, _, hs, _ | .call .., _ + 1, _, _, _, _, _, _, hs, _
  | .postfix .., _ + 1, _, _, _, _, _, _, hs, _ | .trailing .., _ + 1, _, _, _, _, _, _, hs, _ | .compound .., _ + 1, _, _, _, _, _, _, hs, _
  | .prefix .., _ + 1, _, _, _, _, _, _, hs, _ | .sizeofE _, _ + 1, _, _, _, _, _, _, hs, _
  | .sizeofT _, _ + 1, _, _, _, _, _, _, hs, _ | .alignofT _, _ + 1, _, _, _, _, _, _, hs, _
  | .ident _, _ + 1, _, _, _, _, _, _, hs, _ | .binary .., _ + 1, _, _, _, _, _, _, hs, _
  | .cond .., _ + 1, _, _, _, _, _, _, hs, _ | .assign .., _ + 1, _, _, _, _, _, _, hs, _
  | .index .., _ + 1, _, _, _, _, _, _, hs, _ | .member .., _ + 1, _, _, _, _, _, _, hs, _
  | .unary .., _ + 1, _, _, _, _, _, _, hs, _
  | .comma .., _ + 1, _, _, _, _, _, _, hs, _ => by simp [offBase] at hs

theorem ptrPlus_e {p i v : EV} {q : Quals} {t : CType} {s s' : Elab.St} (hp : p.t = .pointer q t)
    (h : ptrPlus p i false s = .ok (v, s')) :
    s' = s ∧ v.t = .pointer q t ∧ v.e = .ptrAdd t p.e i.e := by
  obtain ⟨rfl, h1⟩ := ptrPlus_t h
  refine ⟨rfl, h1.trans hp, ?_⟩
  unfold ptrPlus at h
  obtain ⟨el, s1, h1, h⟩ := st_bind_ok.1 h
  obtain ⟨k, s2, h2, h⟩ := st_bind_ok.1 h
  obtain ⟨s3, s4, h3, h⟩ := st_bind_ok.1 h
  have e1 : el = t := by
    unfold elemOf at h1
    simp only [hp] at h1
    obtain ⟨b, s5, h4, h1⟩ := st_bind_ok.1 h1
    split at h1
    · obtain ⟨_, _, h7, -⟩ := st_bind_ok.1 h1
      exact absurd h7 err_ok
    · cases h1; rfl
  cases h
  rw [e1]
  rfl

/-- `*p` for a pointer to an object of a complete type, without the checks
of the safe profile. -/
theorem derefEV_sz {E : TypeEnv} {p : EV} {q : Quals} {t : CType} {z : Nat × Nat}
    (hp : p.t = .pointer q t) (hz : sizeAlign dm E t = some z) (s : Elab.St) (hg : s.guard = false) :
    derefEV p s = .ok (
      { e := .deref p.e, t := t, lv := true, const := q.const, volatile := q.volatile }, s) := by
  have hnf : isFunc t = false := by cases t <;> first | rfl | simp [sizeAlign] at hz
  have hnv : (t == .void) = false := by cases t <;> first | rfl | simp [sizeAlign] at hz
  unfold derefEV
  simp only [hp, hnf, hnv, Bool.false_eq_true, ite_false, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, hg, Bool.false_and]

theorem offAddr_inRange : ∀ (e : Ast.Expr) {o : Nat}, offAddr dm σ e = some o →
    dm.inRange (szKind dm) (o : Int)
  | .paren e, o, h => offAddr_inRange e (by simpa only [offAddr] using h)
  | .unary op e, o, h => by
    unfold offAddr at h
    split at h
    · rename_i h1; cases h1
    · split at h
      · split at h
        · rename_i hr; cases h; exact hr.2
        · cases h
      · cases h
    · cases h
  | .const _, _, h | .string _, _, h | .generic .., _, h | .call .., _, h
  | .postfix .., _, h | .trailing .., _, h | .compound .., _, h | .prefix .., _, h | .sizeofE _, _, h
  | .sizeofT _, _, h | .alignofT _, _, h | .ident _, _, h | .binary .., _, h
  | .cond .., _, h | .assign .., _, h | .cast .., _, h | .index .., _, h | .member .., _, h
  | .comma .., _, h => by simp [offAddr] at h

/-- **The lvalue that the operand of `&` in the expansion of `offsetof` is**
(§7.19p3): the elaborator folds its address to the offset that the surface
semantics gives it (`offLv`), while it is in the address space, and leaves
its state as it is. -/
theorem elab_offLv (hsn : Sane dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {t : CType} {o : Nat} {v : EV} {s' : Elab.St},
      SzScope dm σ s → offLv dm σ e = some (t, o) → o < 2 ^ (8 * dm.sizeofPointer) →
      elabExpr n e s = .ok (v, s') → s' = s ∧ OffLv dm σ.tags v t o
  | e, 0, s, t, o, v, s', ha, hb, ho, he => by
    rw [elabExpr] at he; exact absurd he err_ok
  | .paren e, n + 1, s, t, o, v, s', ha, hb, ho, he => by
    simp only [offLv] at hb
    rw [elabExpr] at he
    exact elab_offLv hsn e n ha hb ho he
  | .member e arrow f, n + 1, s, t, o, v, s', ha, hb, ho, he => by
    rw [elabExpr] at he
    el_simp at he
    have key : ∀ {v0 : EV} {k : CompositeKind} {tag : String} {b : Nat} {t1 : CType} {o1 : Nat},
        OffLv dm σ.tags v0 (.composite k tag) b → offMem dm σ k tag f = some (t1, o1) → t = t1 →
        o = b + o1 → (selectMember v0 f >>= fun m => markSrc e v0.e m) s = .ok (v, s') →
        s' = s ∧ OffLv dm σ.tags v t o := by
      intro v0 k tag b t1 o1 h0 hm ht1 ho1 h2
      subst ht1 ho1
      unfold offMem at hm
      split at hm
      · rename_i hmem
        cases hm
        obtain ⟨ce1, hch, hx⟩ := selectMember_mem ha.mem h0.t hmem (selectMarked_mem ha.mem h0.t hmem h2)
        cases hx
        exact ⟨rfl, rfl, rfl, rfl, rfl, h0.temp, fun static => hch.constAddr ho (h0.addr static),
          hch.closed h0.closed⟩
      · split at hm
        rotate_left
        · cases hm
        rename_i hfm
        split at hm
        rotate_left
        · cases hm
        rename_i hr
        cases hm
        have hx := selectMember_flex ha.mem h0.t hfm (selectMarked_flex ha.mem h0.t hfm h2)
        cases hx
        have hd : s.dm = dm := ha.ice.dm
        refine ⟨rfl, rfl, rfl, rfl, rfl, h0.temp, fun static => ?_, ?_⟩
        · have hr' : dm.inRange (ptrdiffKind dm) (o1 : Int) := hr
          simp [Elab.constAddr, Elab.constVal, h0.addr static, hd, hr', sizeAlign, DataModel.sizeOf]
        · simp [closedConst, h0.closed]
    cases arrow with
    | true =>
      simp only [offLv] at hb
      split at hb
      · rename_i k tag hbase
        replace he := bind_ok.1 he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := he
        replace h1 := bind_ok.1 h1
        obtain ⟨⟨v1, s1⟩, h3, h1⟩ := h1
        replace h1 := bind_ok.1 h1
        obtain ⟨⟨v2, s2⟩, h4, h1⟩ := h1
        obtain ⟨rfl, ⟨q, h5⟩, h6, h7, h8, h9⟩ := elab_offBase hsn e n ha hbase h3
        rw [rval_plain h7 h6] at h4
        cases h4
        have hoc : objTy σ.tags (.composite k tag) = true := by
          simp only [objTy]
          cases hf : σ.tags.find? k tag with
          | some _ => rfl
          | none =>
            exfalso
            have hfx : σ.flex.lookup (k, tag) = none := by
              cases hl : σ.flex.lookup (k, tag) with
              | none => rfl
              | some r =>
                obtain ⟨ci, hci, -⟩ := ha.mem.flex.2 k tag r.1 r.2 hl
                rw [hf] at hci
                cases hci
            unfold offMem PEnv.member? at hb
            unfold Elab.fuel PEnv.memberOf? at hb
            simp [PEnv.srcFields, hf, PEnv.flexOf?, hfx] at hb
        dsimp only at h1
        rw [derefEV_eq h5 hoc _ ha.guard] at h1
        cases h1
        dsimp only at he
        refine key (b := 0) ⟨rfl, rfl, rfl, rfl, rfl, fun static => ?_, ?_⟩ hb rfl (by simp) he
        · simp [Elab.constAddr, h8]
        · simpa [closedConst] using h9
      · cases hb
    | false =>
      simp only [offLv] at hb
      split at hb
      · rename_i k tag b hbase
        obtain ⟨r, hm, hr⟩ := Option.map_eq_some_iff.1 hb
        cases hr
        replace he := bind_ok.1 he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := he
        obtain ⟨rfl, h2⟩ := elab_offLv hsn e n ha hbase (by omega) h1
        dsimp only at he
        simp only [h2.lv, h2.t] at he
        exact key h2 hm rfl rfl he
      · cases hb
  | .index a i, n + 1, s, t, o, v, s', ha, hb, ho, he => by
    simp only [offLv] at hb
    split at hb
    · rename_i t0 len b k x hbase hi
      split at hb
      · rename_i sz al hsz
        split at hb
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [elabExpr] at he
          el_simp at he
          replace he := bind_ok.1 he
          obtain ⟨⟨a0, s1⟩, h1, he⟩ := he
          obtain ⟨rfl, h2⟩ := elab_offLv hsn a n ha hbase (by omega) h1
          replace he := bind_ok.1 he
          obtain ⟨⟨a1, s2⟩, h3, he⟩ := he
          replace he := bind_ok.1 he
          obtain ⟨⟨i0, s3⟩, h5, he⟩ := he
          have h3' : s2 = s1 ∧ a1.e = .decay a0.e ∧
              a1.t = .pointer { const := a0.const, volatile := a0.volatile } t0 := by
            unfold Elab.rval at h3
            simp only [h2.fn, h2.lv, h2.bits, h2.t, Bool.false_eq_true, ↓reduceIte, Bool.not_true, 
              pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            exact ⟨rfl, rfl, rfl⟩
          obtain ⟨rfl, h4, h4'⟩ := h3'
          obtain ⟨rfl, tI, lI, fI, cI, -, iI⟩ := elab_ice hsn i n ha.ice hi h5
          replace he := bind_ok.1 he
          obtain ⟨⟨i1, s4⟩, h6, he⟩ := he
          rw [rval_plain fI lI] at h6
          cases h6
          have hg := ha.guard
          simp only [h2.t, h4] at he
          replace he := bind_ok.1 he
          obtain ⟨⟨i2, s5⟩, h7, he⟩ := he
          have hi2 : i2 = i0 ∧ s5 = s3 := by
            simp only [StateT.get, bind, StateT.bind, hg, pure, StateT.pure, Except.pure, Except.bind,
              Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h7
            exact ⟨h7.1.symm, h7.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hi2
          replace he := bind_ok.1 he
          obtain ⟨⟨w, s6⟩, h8, he⟩ := he
          dsimp only at he h8
          rw [addEV_pi h4' tI] at h8
          obtain ⟨rfl, hw, hwe⟩ := ptrPlus_e h4' h8
          rw [derefEV_sz hw hsz _ hg] at he
          cases he
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun static => ?_, ?_⟩
          · simp only [Elab.constAddr, hwe, h4, Elab.constVal, h2.addr, cI, hsz, Option.map_some]
            have : ((x.toNat : Nat) : Int) = x := Int.toNat_of_nonneg hx.1
            simp [this]
          · simp only [closedConst, hwe, h4, h2.closed, iceExpr_closed _ iI, Bool.and_self]
        · cases hb
      · cases hb
    · cases hb
  | .const _, _ + 1, _, _, _, _, _, _, hs, _, _ | .string _, _ + 1, _, _, _, _, _, _, hs, _, _
  | .generic .., _ + 1, _, _, _, _, _, _, hs, _, _ | .call .., _ + 1, _, _, _, _, _, _, hs, _, _
  | .postfix .., _ + 1, _, _, _, _, _, _, hs, _, _ | .trailing .., _ + 1, _, _, _, _, _, _, hs, _, _ | .compound .., _ + 1, _, _, _, _, _, _, hs, _, _
  | .prefix .., _ + 1, _, _, _, _, _, _, hs, _, _ | .sizeofE _, _ + 1, _, _, _, _, _, _, hs, _, _
  | .sizeofT _, _ + 1, _, _, _, _, _, _, hs, _, _ | .alignofT _, _ + 1, _, _, _, _, _, _, hs, _, _
  | .ident _, _ + 1, _, _, _, _, _, _, hs, _, _ | .binary .., _ + 1, _, _, _, _, _, _, hs, _, _
  | .cond .., _ + 1, _, _, _, _, _, _, hs, _, _ | .assign .., _ + 1, _, _, _, _, _, _, hs, _, _
  | .cast .., _ + 1, _, _, _, _, _, _, hs, _, _ | .unary .., _ + 1, _, _, _, _, _, _, hs, _, _
  | .comma .., _ + 1, _, _, _, _, _, _, hs, _, _ => by simp [offLv] at hs

/-- The address that `offsetof` casts to `size_t` (`offAddr`, §7.19p3): the
elaborator folds it to the offset, in which no object is. -/
theorem elab_offAddr (hsn : Sane dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {o : Nat} {v : EV} {s' : Elab.St},
      SzScope dm σ s → offAddr dm σ e = some o → elabExpr n e s = .ok (v, s') →
      s' = s ∧ (∃ q t, v.t = .pointer q t) ∧ v.lv = false ∧ v.fn = false ∧
        (∀ static, Elab.constVal dm σ.tags static v.e = some (.addr none (o : Int))) ∧
        closedConst v.e = true ∧ dm.inRange (szKind dm) (o : Int)
  | e, 0, s, o, v, s', ha, hb, he => by
    rw [elabExpr] at he; exact absurd he err_ok
  | .paren e, n + 1, s, o, v, s', ha, hb, he => by
    simp only [offAddr] at hb
    rw [elabExpr] at he
    exact elab_offAddr hsn e n ha hb he
  | .unary op e, n + 1, s, o, v, s', ha, hb, he => by
    unfold offAddr at hb
    split at hb
    · rename_i h; cases h
    · rename_i h
      cases h
      split at hb
      · rename_i t o1 hoff
        split at hb
        · rename_i ho
          cases hb
          rw [elabExpr] at he
          el_simp at he
          replace he := bind_ok.1 he
          obtain ⟨⟨v0, s0⟩, h1, he⟩ := he
          obtain ⟨rfl, h2⟩ := elab_offLv hsn e n ha hoff ho.1 h1
          simp only [h2.fn, h2.bits, h2.lv, h2.temp, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none, Bool.not_true, Bool.or_self, StateT.get, StateT.bind, pure, bind,
            Except.pure, Except.bind] at he
          split at he
          · obtain ⟨_, _, h7, -⟩ := st_bind_ok.1 he
            exact absurd h7 err_ok
          · simp only [StateT.pure, StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure, ha.guard,
              Bool.false_eq_true, ↓reduceIte] at he
            cases he
            exact ⟨rfl, ⟨_, _, rfl⟩, rfl, rfl, fun static => by
              simp [Elab.constVal, h2.addr], by simpa [closedConst] using h2.closed, ho.2⟩
        · cases hb
      · cases hb
    · cases hb
  | .const _, _ + 1, _, _, _, _, _, hs, _ | .string _, _ + 1, _, _, _, _, _, hs, _
  | .generic .., _ + 1, _, _, _, _, _, hs, _ | .call .., _ + 1, _, _, _, _, _, hs, _
  | .postfix .., _ + 1, _, _, _, _, _, hs, _ | .trailing .., _ + 1, _, _, _, _, _, hs, _ | .compound .., _ + 1, _, _, _, _, _, hs, _
  | .prefix .., _ + 1, _, _, _, _, _, hs, _ | .sizeofE _, _ + 1, _, _, _, _, _, hs, _
  | .sizeofT _, _ + 1, _, _, _, _, _, hs, _ | .alignofT _, _ + 1, _, _, _, _, _, hs, _
  | .ident _, _ + 1, _, _, _, _, _, hs, _ | .binary .., _ + 1, _, _, _, _, _, hs, _
  | .cond .., _ + 1, _, _, _, _, _, hs, _ | .assign .., _ + 1, _, _, _, _, _, hs, _
  | .cast .., _ + 1, _, _, _, _, _, hs, _ | .index .., _ + 1, _, _, _, _, _, hs, _
  | .member .., _ + 1, _, _, _, _, _, hs, _
  | .comma .., _ + 1, _, _, _, _, _, hs, _ => by simp [offAddr] at hs

/-- **The elaborator folds `sizeof` and `_Alignof` of what is in scope, and
`offsetof`, to the values the surface semantics gives them** (`szScope`,
§6.5.3.4p2, p3, §7.19p3, §6.6p6), and leaves its state as it is. -/
theorem SzScope.agrees (hs : Sane dm) {s : Elab.St} (h : SzScope dm σ s) :
    SzAgrees dm (szScope dm σ) s := by
  have hte : s.tenv = σ.tags := h.mem.tenv
  refine ⟨fun e z hz => ?_, fun e z hz n v s' he => ?_⟩
  · unfold szScope at hz
    split at hz
    · split at hz
      · split at hz
        · exact szVal_inRange hz
        · cases hz
      · cases hz
    · obtain ⟨t, -, hz⟩ := Option.bind_eq_some_iff.1 hz
      exact szVal_inRange hz
    · obtain ⟨t, -, hz⟩ := Option.bind_eq_some_iff.1 hz
      exact szVal_inRange hz
    · unfold offCast at hz
      split at hz
      · exact offAddr_inRange _ hz
      · cases hz
    · cases hz
  · cases n with
    | zero => rw [elabExpr] at he; exact absurd he err_ok
    | succ n =>
    unfold szScope at hz
    split at hz
    · rename_i e
      split at hz
      · rename_i hsh
        split at hz
        · rename_i t q hp
          rw [elabExpr] at he
          el_simp at he
          replace he := bind_ok.1 he
          obtain ⟨⟨v0, s1⟩, h1, he⟩ := he
          obtain ⟨hR, hS⟩ := elab_shape hs e n h hsh hp h1
          have hS' : Shaped v0 t q := hS
          have e1 : ({ s1 with objs := s.objs, refs := s.refs, blocks := s.blocks } : Elab.St) = s := by
            rw [hR]
          dsimp only at he
          simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.bind, bind,
            Except.bind, pure, Except.pure, StateT.pure, hS'.fn, hS'.bits, hS'.t, e1,
            Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at he
          rw [elab_sizeOf (by rw [h.ice.dm, hte]; exact hz)] at he
          cases he
          exact ⟨rfl, by rw [h.ice.dm, szKind_eq]⟩
        · cases hz
      · cases hz
    · rename_i tn
      obtain ⟨t, ht, hz⟩ := Option.bind_eq_some_iff.1 hz
      rw [elabExpr] at he
      el_simp at he
      replace he := bind_ok.1 he
      obtain ⟨⟨qt, s1⟩, h1, he⟩ := he
      obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName h.ice.stag h.tdef ht h1
      dsimp only at he
      rw [hqt, elab_sizeOf (by rw [h.ice.dm, hte]; exact hz)] at he
      cases he
      exact ⟨rfl, by rw [h.ice.dm, szKind_eq]⟩
    · rename_i tn
      obtain ⟨t, ht, hz⟩ := Option.bind_eq_some_iff.1 hz
      rw [elabExpr] at he
      el_simp at he
      replace he := bind_ok.1 he
      obtain ⟨⟨qt, s1⟩, h1, he⟩ := he
      obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName h.ice.stag h.tdef ht h1
      dsimp only at he
      rw [hqt, elab_alignOf (by rw [h.ice.dm, hte]; exact hz)] at he
      cases he
      exact ⟨rfl, by rw [h.ice.dm, szKind_eq]⟩
    · rename_i tn e
      unfold offCast at hz
      split at hz
      · rename_i ht
        rw [elabExpr] at he
        el_simp at he
        replace he := bind_ok.1 he
        obtain ⟨⟨qt, s1⟩, h1, he⟩ := he
        obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName h.ice.stag h.tdef ht h1
        replace he := bind_ok.1 he
        obtain ⟨⟨v0, s2⟩, h2, he⟩ := he
        obtain ⟨rfl, ⟨q, t, h3⟩, h4, h5, h6, h7, h8⟩ := elab_offAddr hs e n h hz h2
        dsimp only at he
        rw [rval_plain h5 h4] at he
        have hd : s2.dm = dm := h.ice.dm
        simp only [hqt, h3, Elab.cval, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure, StateT.pure, Except.pure, Except.bind, hd, hte, h6, h7, ↓reduceIte, Except.ok.injEq,
          Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨rfl, by rw [dm.convert_of_inRange _ _ (hs.width _) h8]⟩
      · cases hz
    · cases hz

/-- The type that the elaborator has for the controlling expression of a generic
selection in an integer constant expression is that of `genCtlTy`; what the
elaborator notes for the expression is dropped (§6.5.1.1p3). -/
theorem genCtlTy_ok (hs : Sane dm) {s s1 : Elab.St} (h : SzScope dm σ s) {gen : Ast.Expr → Option (IntKind × Int)}
    (hg : GenAgrees dm gen s) {c : Ast.Expr} {ct : CType} {n : Nat}
    {v : EV} (hc : genCtlTy dm σ gen c = some ct) (he : elabExpr n c s = .ok (v, s1)) :
    genCtl v = ct ∧ ({ s1 with objs := s.objs, refs := s.refs, blocks := s.blocks } : Elab.St) = s := by
  unfold genCtlTy at hc
  split at hc
  · rename_i k x hi
    cases hc
    obtain ⟨rfl, ht, hl, hf, -⟩ := elab_iceS hs c n h.ice h.tdef (h.agrees hs) hg hi he
    exact ⟨by unfold genCtl; rw [ht, hl, hf]; rfl, rfl⟩
  · split at hc
    · rename_i hsh
      split at hc
      · rename_i t q hp
        cases hc
        obtain ⟨hR, hS⟩ := elab_shape hs c n h hsh hp he
        have hS' : Shaped v t q := hS
        refine ⟨?_, by rw [hR]⟩
        unfold genCtl
        rw [hS'.fn, hS'.lv, hS'.t, hS'.const, hS'.vol]
        cases t <;> rfl
      · cases hc
    · cases hc

/-- **The elaborator folds a generic selection in an integer constant expression to
the value the surface semantics gives it** (`genScope`, §6.5.1.1p3, p4, §6.6p6), and
leaves its state as it is. -/
theorem SzScope.genScope (hs : Sane dm) {s : Elab.St} (h : SzScope dm σ s) : ∀ d, GenAgrees dm (genScope dm σ d) s
  | 0 => ⟨fun _ _ _ h => by simp [Sem.genScope] at h, fun _ _ _ h => by simp [Sem.genScope] at h⟩
  | d + 1 => by
    have ih := h.genScope hs d
    have hz := h.agrees hs
    refine ⟨fun e k x hg => ?_, fun e k x hg n v s' he => ?_⟩
    · unfold Sem.genScope at hg
      split at hg
      rotate_left
      · cases hg
      rename_i hd
      cases hd
      split at hg
      rotate_left
      · cases hg
      dsimp only at hg
      split at hg
      rotate_left
      · cases hg
      obtain ⟨i, -, hg⟩ := Option.bind_eq_some_iff.1 hg
      obtain ⟨⟨tn, e⟩, -, hg⟩ := Option.bind_eq_some_iff.1 hg
      exact iceValS_inRange hs hz.inRange ih.inRange e hg
    · unfold Sem.genScope at hg
      split at hg
      rotate_left
      · cases hg
      rename_i d' c as hd
      cases hd
      split at hg
      rotate_left
      · cases hg
      rename_i ct hct
      dsimp only at hg
      split at hg
      rotate_left
      · cases hg
      rename_i hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      obtain ⟨⟨hot, hok⟩, hall⟩ := hok
      obtain ⟨i, hi, hg⟩ := Option.bind_eq_some_iff.1 hg
      obtain ⟨⟨tn, e⟩, hai, hg⟩ := Option.bind_eq_some_iff.1 hg
      cases n with
      | zero => rw [elabExpr] at he; exact absurd he err_ok
      | succ n =>
      rw [elabExpr] at he
      obtain ⟨⟨cv, sc⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨hgc, hsc⟩ := genCtlTy_ok hs h ih hct h1
      dsimp only at he
      obtain ⟨⟨ts, s3⟩, h3, he⟩ := bind_ok.1 he
      replace h3 : genTypes (elabTypeName n) as [] s = .ok (ts, s3) := by rw [← hsc]; exact h3
      obtain ⟨rfl, rfl⟩ := genTypes_ok h.ice.stag h.tdef (genOk_names hok) h3
      dsimp only at he
      rw [hgc, List.nil_append, genSel_eq (genOk_names hok), hi] at he
      have H : ∀ tn e, Ast.GenericAssoc.mk tn e ∈ as → ∀ v s1, elabExpr n e s3 = .ok (v, s1) → s1 = s3 := by
        intro tn e hm v s1 h2
        obtain ⟨⟨k2, x2⟩, hv⟩ := Option.isSome_iff_exists.1 (hall _ hm)
        exact (elab_iceS hs e n h.ice h.tdef hz ih hv h2).1
      obtain ⟨rfl, h2⟩ := genValue_same H hai he
      exact elab_iceS hs e n h.ice h.tdef hz ih hg h2

/-- **`elabICE` folds an integer constant expression of the fragment to its
value** (§6.6p6, p11), `sizeof` of the objects and types in scope among them
(`iceT`), in any scope, and leaves the elaborator's state unchanged. -/
theorem elabICE_iceT (hs : Sane dm) {e : Ast.Expr} {n : Nat} {what : String} {s s' : Elab.St}
    {k k' : IntKind} {x x' : Int} (h : SzScope dm σ s) (hi : iceT dm σ e = some (k, x))
    (he : elabICE n e what s = .ok ((k', x'), s')) : s' = s ∧ k' = k ∧ x' = x :=
  elabICE_iceS hs h.ice h.tdef (h.agrees hs) (h.genScope hs _) hi he

/-- The sizes of the array declarators of a declaration of the fragment
(`lsizeT`) are those the elaborator gives them. -/
theorem sizeOk_lsizeT (hs : Sane dm) {s : Elab.St} (h : SzScope dm σ s) :
    SizeOk (lsizeT dm σ) s := by
  intro e v n what p s' hv he
  unfold lsizeT at hv
  rcases hl : litSize e with _ | y <;> rw [hl] at hv
  · rw [Option.none_or] at hv
    obtain ⟨⟨k, x⟩, hi, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨k', x'⟩ := p
    obtain ⟨h1, -, h2⟩ := elabICE_iceT hs h hi he
    exact ⟨h1, h2⟩
  · simp only [Option.some_or, Option.some.injEq] at hv
    subst hv
    exact elabICE_litSize hl he

/-- The elaborator folds `sizeof` and `_Alignof` of the types in scope
(`szTypes`) to their values. -/
theorem szTypes_agrees {s : Elab.St} (hd : s.dm = dm)
    (hst : ∀ tg k c, σ.stags tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk σ.tds s.ids) (hte : s.tenv = σ.tags) : SzAgrees dm (szTypes dm σ) s := by
  refine ⟨fun e z hz => ?_, fun e z hz n v s' he => ?_⟩
  · unfold szTypes at hz
    split at hz
    · obtain ⟨t, -, hz⟩ := Option.bind_eq_some_iff.1 hz
      exact szVal_inRange hz
    · obtain ⟨t, -, hz⟩ := Option.bind_eq_some_iff.1 hz
      exact szVal_inRange hz
    · cases hz
  · cases n with
    | zero => rw [elabExpr] at he; exact absurd he err_ok
    | succ n =>
    unfold szTypes at hz
    split at hz
    · rename_i tn
      obtain ⟨t, ht, hz⟩ := Option.bind_eq_some_iff.1 hz
      rw [elabExpr] at he
      el_simp at he
      replace he := bind_ok.1 he
      obtain ⟨⟨qt, s1⟩, h1, he⟩ := he
      obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName hst htd ht h1
      dsimp only at he
      rw [hqt, elab_sizeOf (by rw [hd, hte]; exact hz)] at he
      cases he
      exact ⟨rfl, by rw [hd, szKind_eq]⟩
    · rename_i tn
      obtain ⟨t, ht, hz⟩ := Option.bind_eq_some_iff.1 hz
      rw [elabExpr] at he
      el_simp at he
      replace he := bind_ok.1 he
      obtain ⟨⟨qt, s1⟩, h1, he⟩ := he
      obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName hst htd ht h1
      dsimp only at he
      rw [hqt, elab_alignOf (by rw [hd, hte]; exact hz)] at he
      cases he
      exact ⟨rfl, by rw [hd, szKind_eq]⟩
    · cases hz

/-- The sizes of the array declarators of the members of the fragment
(`lsizeM`) are those the elaborator gives them. -/
theorem sizeOk_lsizeM (hs : Sane dm) {s : Elab.St} (hi : IceAgrees dm (PEnv.ofEcs σ.ecs) s)
    (hst : ∀ tg k c, σ.stags tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk σ.tds s.ids) (hte : s.tenv = σ.tags) : SizeOk (lsizeM dm σ) s := by
  intro e v n what p s' hv he
  unfold lsizeM at hv
  rcases hl : litSize e with _ | y <;> rw [hl] at hv
  · rw [Option.none_or] at hv
    obtain ⟨⟨k, x⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨k', x'⟩ := p
    obtain ⟨h1, -, h2⟩ := elabICE_iceS hs hi htd (szTypes_agrees hi.dm hst htd hte) (.none _) hx he
    exact ⟨h1, h2⟩
  · simp only [Option.some_or, Option.some.injEq] at hv
    subst hv
    exact elabICE_litSize hl he

end safecc.Front.Sem
