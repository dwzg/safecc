-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabTagBase
import safecc.Front.Sem.ElabSize

/-!
# Enumeration constants declared by the elaborator

A declaration `enum { ... };` declares enumeration constants (§6.7.2.2,
§6.4.4.3), which the surface semantics binds with `lenumerators`. The
elaborator binds each enumerator to its value in the innermost scope
(`Elab.elabEnumerators`): `elabEnumerators_inv` says that whatever holds
of the surface semantics' identifiers and the elaborator's state, and
is kept when an identifier is bound to an enumeration constant in both,
holds after the enumerators. It is a refinement: it says nothing where
the elaborator fails.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel}

theorem bindId_ok {x : String} {b : Binding} {s s' : Elab.St} {u : Unit}
    (h : bindId x b s = .ok (u, s')) : s' = { s with ids := bindIds s.ids x b } := by
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  cases s.ids <;> rfl

/-- `checkFree x` succeeds only if `x` is not declared in the innermost
scope (§6.7p3). -/
theorem checkFree_here {x : String} {s s' : Elab.St} {u : Unit}
    (h : checkFree x (fun _ => false) s = .ok (u, s')) : s.ids.head?.bind (·.lookup x) = none := by
  unfold checkFree lookupIdHere at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure] at h
  rcases hb : s.ids.head?.bind fun y => List.lookup x y with _ | b
  · rfl
  · rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h err_ok

/-- **The enumerators as the elaborator declares them** (§6.7.2.2p3): a
property of the identifiers of the surface semantics and the state of
the elaborator that gives what the integer constant expressions use of the
identifiers and types in scope (`SzScope`), and that is kept when
an identifier not declared in the innermost scope of the elaborator
(§6.7p3) is bound to an enumeration constant in both, holds after the
enumerators. -/
theorem elabEnumerators_inv (hs : Sane dm) (P : PEnv → Elab.St → Prop)
    (hI : ∀ σ s, P σ s → SzScope dm σ s)
    (hB : ∀ σ s x v, P σ s → s.ids.head?.bind (·.lookup x) = none →
      P (σ.bind x (.enumC v)) { s with ids := bindIds s.ids x (.enumConst v) }) :
    ∀ (n : Nat) (items : List Ast.Enumerator) (next : Int) (σ σ1 : PEnv) (s s' : Elab.St),
    P σ s → lenumerators dm σ items next = some σ1 →
    elabEnumerators n items next s = .ok ((), s') → P σ1 s'
  | 0, _, _, _, _, _, _, _, _, he => by
    rw [elabEnumerators.eq_def] at he; exact absurd he err_ok
  | n + 1, [], _, σ, σ1, s, s', hp, hl, he => by
    simp only [lenumerators, Option.some.injEq] at hl
    subst hl
    simp only [elabEnumerators, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at he
    rw [← he.2]; exact hp
  | n + 1, .mk x v :: rest, next, σ, σ1, s, s', hp, hl, he => by
    rw [elabEnumerators.eq_def] at he
    dsimp only at he
    obtain ⟨val, s1, h1, hk⟩ := st_bind_ok.1 he
    clear he
    obtain ⟨w, hw, hr, hl⟩ : ∃ w, (match v with
        | some e => (iceT dm σ e).map (·.2)
        | none => some next) = some w ∧ dm.inRange .int w ∧
        lenumerators dm (σ.bind x (.enumC w)) rest (w + 1) = some σ1 := by
      simp only [lenumerators] at hl
      split at hl
      · split at hl
        · exact ⟨_, by assumption, by assumption, hl⟩
        · cases hl
      · cases hl
    have key : val = w ∧ s1 = s := by
      cases v with
      | none =>
        simp only [Option.some.injEq] at hw
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        exact ⟨h1.1.symm.trans hw, h1.2.symm⟩
      | some e =>
        obtain ⟨⟨k, w'⟩, hi, rfl⟩ := Option.map_eq_some_iff.1 hw
        obtain ⟨c, s2, h2, h3⟩ := st_bind_ok.1 h1
        obtain ⟨k', x'⟩ := c
        obtain ⟨rfl, -, rfl⟩ := elabICE_iceT hs (hI σ s hp) hi h2
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
        exact ⟨h3.1.symm, h3.2.symm⟩
    obtain ⟨rfl, rfl⟩ := key
    obtain ⟨g, s2, h2, hk2⟩ := st_bind_ok.1 hk
    clear hk
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h2
    obtain ⟨e1, e2⟩ := h2
    subst e1 e2
    have hd : s1.dm.inRange .int val := by rw [(hI σ s1 hp).ice.dm]; exact hr
    simp only [hd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk2
    obtain ⟨u3, s3, h3, hk3⟩ := st_bind_ok.1 hk2
    clear hk2
    obtain ⟨u4, s4, h4, hk4⟩ := st_bind_ok.1 hk3
    clear hk3
    have hfr := checkFree_here h3
    rw [checkFree_ok h3] at h4
    rw [bindId_ok h4] at hk4
    exact elabEnumerators_inv hs P hI hB n rest (val + 1) _ σ1 _ s' (hB σ s1 x val hp hfr) hl hk4

/-- The tag information the elaborator gives the tag of an enumeration
(§6.7.2.3p6): its type is `int` (§6.7.2.2p4), whatever the core tag. -/
def enumInfo (x : String) : TagInfo := { isEnum := true, kind := .struct, core := x }

/-- The elaborator's state after the tag `o`, if any, of an enumeration
declares it in the innermost scope (§6.7.2.3p6, §6.2.1p4). -/
def enumSt (s : Elab.St) : Option String → Elab.St
  | none => s
  | some x => { s with tags := match s.tags with
      | f :: fs => ((x, enumInfo x) :: f) :: fs
      | [] => [[(x, enumInfo x)]] }

/-- The declaration specifiers of an enumeration with an enumerator list,
with the tag `o` or without: the tag, not declared before in the
innermost scope (§6.7.2.3p1), now declares the enumeration there
(§6.7.2.3p6); then the enumerators, and the type `int` (§6.7.2.2p4: the
elaborator's choice of the compatible integer type). -/
theorem elabSpecs_enum {n : Nat} {o : Option String} {items : List Ast.Enumerator} {c : Bool}
    {s s' : Elab.St}
    {info : SpecInfo} (h : elabSpecs (n + 1) [.enum o items c] s = .ok (info, s')) :
    (∀ x, o = some x → s.tags.head?.bind (·.lookup x) = none) ∧
      elabEnumerators n items 0 (enumSt s o) = .ok ((), s') ∧ info = { ty := { ty := tInt } } := by
  rw [elabSpecs] at h
  cases o with
  | none =>
    simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at h
    rcases he : elabEnumerators n items 0 s with e | ⟨⟨⟩, s1⟩
    · simp [he, StateT.bind, Except.bind, bind] at h
    · simp only [StateT.bind, he, pure, StateT.pure, Except.pure] at h
      simp [StateT.pure, pure, Except.pure, bind, Except.bind, PrimCount.total, tInt] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ e => (Option.some_ne_none _ e.symm).elim, he, rfl⟩
  | some x =>
    simp only [bind, List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at h
    obtain ⟨r1, s1, h1, h⟩ := stbind_ok h
    obtain ⟨r2, s2, h2, h1⟩ := stbind_ok h1
    obtain ⟨a, s3, h3, h2⟩ := stbind_ok h2
    simp only [lookupTagHere, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rcases hx : s.tags.head?.bind (fun f => List.lookup x f) with _ | ti <;>
      simp only [hx, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at h2
    · obtain ⟨⟨⟩, s4, h4, h2⟩ := stbind_ok h2
      obtain ⟨⟨⟩, s5, h5, h2⟩ := stbind_ok h2
      have e4 : s4 = enumSt s (some x) := by
        simp only [bindTag, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
          Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
        obtain ⟨-, rfl⟩ := h4
        simp only [enumSt, enumInfo]
        cases s.tags <;> rfl
      subst e4
      simp only [StateT.bind, h5, pure, StateT.pure, Except.pure] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [pure, StateT.pure, Except.pure] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp [StateT.pure, pure, Except.pure, bind, StateT.bind, Except.bind, PrimCount.total, tInt] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ e => by cases e; exact hx, h5, rfl⟩
    · exact absurd h2 errBind_ok

/-- A declaration `enum { ... };` or `enum x { ... };` (§6.7.2.2), in any
scope: the tag, if any, then the enumerators, and no statement. -/
theorem elabDecl_enum {o : Option String} {items : List Ast.Enumerator} {c : Bool} {s s' : Elab.St}
    {out : List Stmt} (h : elabDecl (.decl [.enum o items c] []) s = .ok (out, s')) :
    out = [] ∧ (∀ x, o = some x → s.tags.head?.bind (·.lookup x) = none) ∧
      elabEnumerators 99999 items 0 (enumSt s o) = .ok ((), s') := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  rw [show fuel = 99999 + 1 from rfl] at h1
  obtain ⟨hx, h2, rfl⟩ := elabSpecs_enum h1
  unfold elabDeclarators at h
  simp [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, hx, h2⟩

end safecc.Front.Sem
