-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt
import safecc.Front.Sem.ElabPEffBase
import safecc.Front.Elab.Stmt
import safecc.Front.Sem.ElabConst

/-!
# The elaborator on declarations

What the elaborator gives for a declaration of the fragment of
`safecc.Front.Sem.LStmt` (`ldecl`): its declaration specifiers name the
type the semantics gives them (§6.7.2p2, §6.7.3), its declarator the
type of the identifier (§6.7.6.1p1), and the declaration a fresh core
object, which the declaration makes indeterminate (§6.2.4p6), or to
which it assigns its initializer (§6.7.9p11).

Whether block items are of the fragment does not depend on where their
objects are (`litemsOk_bind`), and the core interpreter allocates the
objects of a block and ends their lifetimes as the semantics does
(`allocFold_some`, `KillsAs`, §6.2.4p2, p6).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {sz : Ast.Expr → Option Int}

/-- An array declarator of the fragment: with a size, which `sz` gives,
greater than zero, or without a size for the identifier itself
(§6.7.6.2p1, p4). -/
theorem ldirect_array {t t' : CType} {d : Ast.DirectDecl} {qs : List String}
    {so : Option Ast.Expr} {x : String} (h : ldirect sz t (.array d qs so) = some (x, t')) :
    (∃ e v, qs = [] ∧ so = some e ∧ sz e = some v ∧ 0 < v ∧
      ldirect sz (.array t v.toNat) d = some (x, t')) ∨
    (qs = [] ∧ so = none ∧ d = .ident x ∧ t' = .array t 0) := by
  unfold ldirect at h
  split at h
  · rename_i heq; cases heq
  · rename_i heq
    simp only [Ast.DirectDecl.array.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · rename_i heq
    simp only [Ast.DirectDecl.array.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    split at h
    · split at h
      · exact .inl ⟨_, _, rfl, rfl, by assumption, by assumption, h⟩
      · cases h
    · cases h
  · cases h

/-- The elaborator gives the type of `ldirect` to a direct declarator of
the fragment (§6.7.6.2p3). -/
theorem elabDirect_ldirect {s : Elab.St} (hsz : SizeOk sz s) :
    ∀ (dd : Ast.DirectDecl) (n : Nat) (q : QType) {s' : Elab.St}
    {di : DeclInfo} {x : String} {t : CType}, ldirect sz q.ty dd = some (x, t) →
    elabDirect n q dd s = .ok (di, s') → s' = s ∧ di = { name := some x, ty := { q with ty := t } }
  | .ident y, n, q, s', di, x, t, hd, h => by
    simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    cases n with
    | zero => rw [elabDirect] at h; exact absurd h err_ok
    | succ n =>
      rw [elabDirect] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.symm, h.1.symm⟩
  | .array d qs so, n, q, s', di, x, t, hd, h => by
    rcases ldirect_array hd with ⟨e, v, rfl, rfl, hsv, hv, hd⟩ | ⟨rfl, rfl, rfl, rfl⟩
    rotate_left
    · cases n with
      | zero => rw [elabDirect] at h; exact absurd h err_ok
      | succ n =>
      rw [elabDirect] at h
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
        StateT.bind, Except.bind] at h
      rw [show isComplete q.ty s = .ok ((sizeAlign s.dm s.tenv q.ty).isSome, s) from rfl] at h
      dsimp only at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
        bind, Except.bind] at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, StateT.pure, pure, Except.pure, bind, Except.bind] at h
      cases n with
      | zero => rw [elabDirect] at h; exact absurd h err_ok
      | succ n =>
        rw [elabDirect] at h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.symm, h.1.symm⟩
    cases n with
    | zero => rw [elabDirect] at h; exact absurd h err_ok
    | succ n =>
      rw [elabDirect] at h
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
        StateT.bind, Except.bind] at h
      rw [show isComplete q.ty s = .ok ((sizeAlign s.dm s.tenv q.ty).isSome, s) from rfl] at h
      dsimp only at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
        bind, Except.bind] at h
      split at h
      · exact absurd h err_bind_ok
      obtain ⟨⟨len, s2⟩, h1, h⟩ := bind_ok.1 h
      simp only [StateT.bind] at h1
      obtain ⟨⟨⟨k1, r2⟩, s3⟩, h3, h4⟩ := bind_ok.1 h1
      obtain ⟨rfl, hr⟩ := hsz e v _ _ _ _ hsv h3
      simp only at hr
      subst hr
      have hv' : ¬ (r2 ≤ 0) := by omega
      simp only [hv', ↓reduceIte, StateT.pure, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      obtain ⟨rfl, rfl⟩ := elabDirect_ldirect hsz d n _ hd h
      exact ⟨rfl, rfl⟩
  | .none, _, _, _, _, _, _, hd, _ | .paren _, _, _, _, _, _, _, hd, _
  | .func .., _, _, _, _, _, _, hd, _ => by
    simp [ldirect] at hd
/-- The elaborator gives the type of `ldirect` to a declarator of the
fragment (§6.7.6.1p1, §6.7.6.2p3). -/
theorem elabDeclarator_ldirect {n : Nat} {base : QType} {ptrs : List (List String)}
    {dd : Ast.DirectDecl} {x : String} {t : CType} {s s' : Elab.St} {di : DeclInfo}
    (hsz : SizeOk sz s) (hq : ptrs.all pquOk = true)
    (hd : ldirect sz (ptrs.foldl ptrQ base).ty dd = some (x, t))
    (h : elabDeclarator n base (.mk ptrs dd) s = .ok (di, s')) :
    s' = s ∧ di = { name := some x, ty := { ptrs.foldl ptrQ base with ty := t } } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ] at h
  · exact elabDirect_ldirect hsz dd n _ hd h
  · intro q hq' b s
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl

/-- The elaborator gives an array declarator around a declarator in
parentheses (`lptrArr`, §6.7.6.2p3) the type the declarator in the
parentheses gets from the type of the array. -/
theorem elabDirect_ptrArr {s : Elab.St} (hsz : SizeOk sz s) :
    ∀ (dd : Ast.DirectDecl) (n : Nat) (q : QType) {s' : Elab.St} {di : DeclInfo} {t : CType}
    {ps : List (List String)} {d' : Ast.DirectDecl}, lptrArr sz q.ty dd = some (t, ps, d') →
    elabDirect n q dd s = .ok (di, s') → ∃ m, elabDeclarator m { q with ty := t } (.mk ps d') s = .ok (di, s')
  | .paren (.mk ps0 d0), n, q, s', di, t, ps, d', hd, h => by
    cases ps0 with
    | nil => simp [lptrArr] at hd
    | cons a as =>
      simp only [lptrArr, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl, rfl⟩ := hd
      cases n with
      | zero => rw [elabDirect] at h; exact absurd h err_ok
      | succ n => rw [elabDirect] at h; exact ⟨n, h⟩
  | .array d qs so, n, q, s', di, t, ps, d', hd, h => by
    obtain ⟨e, v, rfl, rfl, hsv, hv, hd⟩ : ∃ e v, so = some e ∧ qs = [] ∧ sz e = some v ∧ 0 < v ∧
        lptrArr sz (.array q.ty v.toNat) d = some (t, ps, d') := by
      cases qs with
      | cons _ _ => simp [lptrArr] at hd
      | nil =>
        cases so with
        | none => simp [lptrArr] at hd
        | some e =>
          simp only [lptrArr] at hd
          split at hd
          · split at hd
            · exact ⟨e, _, rfl, rfl, by assumption, by assumption, hd⟩
            · cases hd
          · cases hd
    cases n with
    | zero => rw [elabDirect] at h; exact absurd h err_ok
    | succ n =>
      rw [elabDirect] at h
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
        StateT.bind, Except.bind] at h
      rw [show isComplete q.ty s = .ok ((sizeAlign s.dm s.tenv q.ty).isSome, s) from rfl] at h
      dsimp only at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
        bind, Except.bind] at h
      split at h
      · exact absurd h err_bind_ok
      obtain ⟨⟨len, s2⟩, h1, h⟩ := bind_ok.1 h
      simp only [StateT.bind] at h1
      obtain ⟨⟨⟨k1, r2⟩, s3⟩, h3, h4⟩ := bind_ok.1 h1
      obtain ⟨rfl, hr⟩ := hsz e v _ _ _ _ hsv h3
      simp only at hr
      subst hr
      have hv' : ¬ (r2 ≤ 0) := by omega
      simp only [hv', ↓reduceIte, StateT.pure, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact elabDirect_ptrArr hsz d n { q with ty := .array q.ty r2.toNat } hd h
  | .none, _, _, _, _, _, _, _, hd, _ | .ident _, _, _, _, _, _, _, _, hd, _
  | .func .., _, _, _, _, _, _, _, hd, _ => by simp [lptrArr] at hd

/-- The elaborator, in the state `s`, gives the declarator `d` after
specifiers of the type `base` the identifier `x` and the type `t`,
with the qualifiers `c`, and leaves the state as it is (§6.7.6). -/
def DeclrAs (s : Elab.St) (base : QType) (d : Ast.Declarator) (x : String) (t : CType)
    (c : Qual) : Prop :=
  ∀ n di s', elabDeclarator n base d s = .ok (di, s') →
    s' = s ∧ di = { name := some x, ty := { ty := t, const := c.const, volatile := c.volatile } }

/-- Integer and pointer types and arrays of them, those of the objects
the declarations of the fragment declare. -/
def plainTy : CType → Bool
  | .int _ | .pointer .. => true
  | .array t n => n != 0 && plainTy t
  | _ => false

/-- The type a declarator of the fragment gives, from a type of
`plainTy`: one of `plainTy`, or an array of unknown size of one. -/
theorem ldirect_plain' : ∀ {t t' : CType} (dd : Ast.DirectDecl) {x : String},
    plainTy t = true → ldirect sz t dd = some (x, t') →
      plainTy t' = true ∨ ∃ e, t' = .array e 0 ∧ plainTy e = true
  | _, _, .ident _, _, ht, h => by
    simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact .inl ht
  | _, _, .array d _ _, _, ht, h => by
    rcases ldirect_array h with ⟨_, v, rfl, rfl, -, hv, h⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ldirect_plain' d (by simp [plainTy, ht]; omega) h
    · exact .inr ⟨_, rfl, ht⟩
  | _, _, .none, _, _, h | _, _, .paren _, _, _, h | _, _, .func .., _, _, h => by
    simp [ldirect] at h

theorem ldirect_plain {t t' : CType} (dd : Ast.DirectDecl) {x : String}
    (ht : plainTy t = true) (h : ldirect sz t dd = some (x, t')) (hne : ∀ e, t' ≠ .array e 0) :
    plainTy t' = true := by
  rcases ldirect_plain' dd ht h with h | ⟨e, rfl, -⟩
  · exact h
  · exact absurd rfl (hne e)

theorem plainTy_func {t : CType} (h : plainTy t = true ∨ ∃ e, t = .array e 0 ∧ plainTy e = true) :
    isFunc t = false := by
  rcases h with h | ⟨e, rfl, -⟩
  · revert h; cases t <;> simp [plainTy, isFunc]
  · rfl

/-- A declarator of the fragment gives its identifier the type of the
specifiers and pointers, or an array type. -/
theorem ldirect_cases : ∀ {t t' : CType} (dd : Ast.DirectDecl) {x : String},
    ldirect sz t dd = some (x, t') → (dd = .ident x ∧ t' = t) ∨ ∃ e n, t' = .array e n
  | _, _, .ident _, _, h => by
    simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨by rw [h.1], h.2.symm⟩
  | _, _, .array d _ _, _, h => by
    rcases ldirect_array h with ⟨_, v, rfl, rfl, -, -, h⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases ldirect_cases d h with ⟨-, rfl⟩ | h
      · exact .inr ⟨_, _, rfl⟩
      · exact .inr h
    · exact .inr ⟨_, _, rfl⟩
  | _, _, .none, _, h | _, _, .paren _, _, h | _, _, .func .., _, h => by simp [ldirect] at h

theorem plainTy_ptrDecl : ∀ (ptrs : List (List String)) (t : CType) (c : Qual),
    plainTy t = true → plainTy (ptrDecl (t, c) ptrs).1 = true
  | [], _, _, h => h
  | _ :: qs, _, _, _ => plainTy_ptrDecl qs _ _ rfl

theorem plain_sizeAlign {dm : DataModel} {E : TypeEnv} :
    ∀ {t : CType}, plainTy t = true → ∃ sz a, sizeAlign dm E t = some (sz, a)
  | .int _, _ => ⟨_, _, rfl⟩
  | .pointer .., _ => ⟨_, _, rfl⟩
  | .array t n, h => by
    simp only [plainTy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨sz, a, e⟩ := plain_sizeAlign (dm := dm) (E := E) h.2
    exact ⟨n * sz, a, by simp [sizeAlign, h.1, e]⟩

theorem hasBitFields_plain {s : Elab.St} : ∀ (n : Nat) {t : CType}, plainTy t = true →
    hasBitFields s n t = false
  | 0, _, _ => by simp [hasBitFields]
  | n + 1, .int _, _ | n + 1, .pointer .., _ => by simp [hasBitFields]
  | n + 1, .array t _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [hasBitFields]; exact hasBitFields_plain n h.2

theorem bitZero_plain {t : CType} (ht : plainTy t = true) (lv : Expr) (s : Elab.St) :
    bitZero fuel t lv s = .ok ([], s) := by
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  simp [hasBitFields_plain _ ht, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem isComplete_plain {t : CType} (ht : plainTy t = true) (s : Elab.St) :
    isComplete t s = .ok (true, s) := by
  obtain ⟨sz, a, e⟩ := plain_sizeAlign (dm := s.dm) (E := s.tenv) ht
  simp [isComplete, e, get, getThe, MonadStateOf.get, StateT.get,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem ptrDecl_scalar : ∀ (ptrs : List (List String)) (t : CType) (c : Qual),
    scalarTy t = true → scalarTy (ptrDecl (t, c) ptrs).1 = true
  | [], _, _, h => h
  | _ :: qs, _, _, _ => ptrDecl_scalar qs _ _ rfl

theorem checkAlignas_zero (t : CType) (w : String) (s : Elab.St) :
    checkAlignas 0 t w s = .ok ((), s) := by
  simp [checkAlignas, pure, StateT.pure, Except.pure]

theorem checkFree_ok {x : String} {again : Binding → Bool} {s s' : Elab.St} {u : Unit}
    (h : checkFree x again s = .ok (u, s')) : s' = s := by
  unfold checkFree lookupIdHere at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure] at h
  rcases hb : s.ids.head?.bind fun y => List.lookup x y with _ | b <;> rw [hb] at h
  · cases h; rfl
  · dsimp only at h
    split at h
    · cases h; rfl
    · exact absurd h err_ok

theorem localName_ok {x : String} {s s' : Elab.St} {c : Ident} (h : localName x s = .ok (c, s')) :
    s' = { s with used := c :: s.used } ∧ (s.used.contains c || s.isGlobalName c) = false := by
  unfold localName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, set, MonadStateOf.set] at h
  split at h
  · exact absurd h err_bind_ok
  · rename_i hn
    simp only [StateT.bind, StateT.set, StateT.pure
      ] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simpa using hn⟩

theorem bitZero_scalar {t : CType} (ht : scalarTy t = true) (lv : Expr) (s : Elab.St) :
    bitZero fuel t lv s = .ok ([], s) := by
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  cases t <;> simp_all [scalarTy, hasBitFields, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem isComplete_scalar {t : CType} (ht : scalarTy t = true) (s : Elab.St) :
    isComplete t s = .ok (true, s) := by
  cases t <;> simp_all [scalarTy, isComplete, sizeAlign_flt, sizeAlign, get, getThe, MonadStateOf.get, StateT.get,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The scopes after `x` is declared as `b` in the innermost one. -/
def bindIds (ids : List (List (String × Binding))) (x : String) (b : Binding) :
    List (List (String × Binding)) :=
  match ids with
  | f :: fs => ((x, b) :: f) :: fs
  | [] => [[(x, b)]]

/-- The objects of the enclosing blocks after the innermost one gets the
object `c` of type `t`. -/
def addBlock (blocks : List (List (Ident × CType))) (c : Ident) (t : CType) :
    List (List (Ident × CType)) :=
  match blocks with
  | b :: bs => (b ++ [(c, t)]) :: bs
  | [] => []

theorem unbrace_expr {i : Ast.Init} {e : Ast.Expr} (h : unbrace i = .expr e) :
    i = .expr e ∨ ∃ b, i = .list [.mk [] (.expr e)] b := by
  unfold unbrace at h
  split at h
  · subst h; exact .inr ⟨_, rfl⟩
  · exact .inl h

/-- The store that initializes the object of type `t` that `lv` designates with `val`
(`autoStores`): an access, if it is volatile (`vol`), of integer or pointer type, or the integer
of the encoding of a floating one (§6.7.3p7, `lstoreI`). -/
def setStore (t : CType) (vol : Bool) (lv val : Expr) : Expr :=
  match t, vol with
  | .int k, true => .vstore (.int k) lv val
  | .pointer q u, true => .vstore (.pointer q u) lv val
  | .float .float, true => .vstore (.int .uint) lv val
  | .float .double, true => .vstore (.int .ullong) lv val
  | t, _ => .assign t lv val

@[simp] theorem setStore_nv {t : CType} {lv val : Expr} : setStore t false lv val = .assign t lv val := by
  unfold setStore; split <;> simp_all

/-- The elaborator's store of an initializer, but of a bit-field and of a volatile `long double`. -/
theorem assignEV_init {t : CType} {vol : Bool} {lv r : Expr} (hv : vol = true → volSet t = true) (s : Elab.St) :
    assignEV { e := lv, t := t, lv := true, volatile := vol, bits := none } r .none placeName s =
      .ok ({ e := setStore t vol lv r, t := t }, s) := by
  cases vol with
  | false => rw [assignEV_plain rfl rfl, setStore_nv]
  | true =>
    replace hv := hv rfl
    cases t with
    | float k => cases k <;> first | rfl | cases hv
    | _ => rfl

theorem autoInit_scalar {t : CType} {c' : Qual} {core : Ident} {e : Ast.Expr} {i : Ast.Init}
    {s s' : Elab.St} {r : List Stmt × CType} (ht : scalarTy t = true)
    (hvi : c'.volatile = true → volSet t = true) (hi : unbrace i = .expr e)
    (h : autoInit { ty := t, const := c'.const, volatile := c'.volatile } (.var core) i s = .ok (r, s')) :
    ∃ n v0 s1 v s2 val, elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t { v with src := some e } "initialization" s2 = .ok (val, s') ∧
      r = ([.expr (setStore t c'.volatile (.var core) val)], t) := by
  unfold autoInit at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨leaves, used⟩, s3⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨N, h1⟩ : ∃ N, initObject (N + 1) t 0 (.var core) (.expr e) s =
      .ok ((leaves, used), s3) := by
    rcases unbrace_expr hi with rfl | ⟨b, rfl⟩
    · exact ⟨99999, h1⟩
    · refine ⟨99998, ?_⟩
      rw [show fuel = 99998 + 1 + 1 from rfl, initObject] at h1
      rotate_left
      all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
      exact h1
  rw [initObject] at h1
  rotate_left
  all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
  simp only [bind, StateT.bind, Except.bind] at h1
  obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
  refine ⟨N, v0, s1, v, s2, val, h2, h3, ?_⟩
  clear h1
  unfold autoStores at h
  revert h
  cases t <;> simp only [scalarTy, Bool.false_eq_true] at ht <;> intro h <;>
    simp [resolveUnions, completeArray, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, assignEV_init hvi, List.forIn_cons, List.forIn_nil] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; exact ⟨h4, rfl⟩
/-! ## Initializer lists of arrays (§6.7.9p17–p21)

The elaborator's leaves of a list of expressions for an array of scalars,
and the stores `autoStores` makes of them: the elements the list leaves
out are zeroed first (§6.7.9p10, p21), then the elements it gives are
stored in order. -/

theorem initObject_scalar {e : Ast.Expr} : ∀ (n : Nat) {t : CType} {off : Nat} {lv : Expr}
    {i : Ast.Init} {s s' : Elab.St} {r : List Leaf × Nat}, scalarTy t = true →
    unbrace i = .expr e → initObject n t off lv i s = .ok (r, s') →
    ∃ n' v0 s1 v s2 val, elabExpr n' e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t { v with src := some e } "initialization" s2 = .ok (val, s') ∧
      r = ([{ off := off, ty := t, lv := lv, val := val, src := some e }], 0)
  | 0, _, _, _, _, _, _, _, _, _, h => by rw [initObject] at h; exact absurd h err_ok
  | n + 1, t, off, lv, i, s, s', r, ht, hi, h => by
    rcases unbrace_expr hi with rfl | ⟨b, rfl⟩
    · rw [initObject] at h
      rotate_left
      all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h
      obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
      obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨n, v0, s1, v, s2, val, h2, h3, h4, rfl⟩
    · rw [initObject] at h
      rotate_left
      all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
      exact initObject_scalar n ht rfl h

theorem sizeOf_scalar {t : CType} (ht : scalarTy t = true) (s : Elab.St) :
    sizeOf t s = .ok ((sizeAlign s.dm s.tenv t).elim 0 (·.1), s) := by
  cases t <;> simp_all [scalarTy, Elab.sizeOf, sizeAlign_flt, sizeAlign, get, getThe, MonadStateOf.get, StateT.get,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem forIn_eq {α β : Type} (l : List α) (init : β) {f : α → β → E (ForInStep β)}
    {s : Elab.St} (g : α → β → β)
    (hf : ∀ a ∈ l, ∀ b, f a b s = .ok (.yield (g a b), s)) :
    forIn l init f s = .ok (l.foldl (fun b a => g a b) init, s) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind]
    rw [hf a (List.mem_cons_self ..) init]
    exact ih _ fun a ha b => hf a (List.mem_cons_of_mem _ ha) b

/-- A loop of the elaborator whose body leaves the state alone and does
not fail, on the elements of the list: its result is the fold. -/
theorem forIn_ok {α β : Type} {l : List α} {init : β} {f : α → β → E (ForInStep β)}
    {s s' : Elab.St} {r : β} (h : forIn l init f s = .ok (r, s')) (g : α → β → β)
    (hf : ∀ a ∈ l, ∀ b, f a b s = .ok (.yield (g a b), s)) :
    r = l.foldl (fun b a => g a b) init ∧ s' = s := by
  induction l generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | cons a l ih =>
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    rw [hf a (List.mem_cons_self ..) init] at h
    exact ih h fun a ha b => hf a (List.mem_cons_of_mem _ ha) b

theorem resolveUnions_none {leaves : List Leaf} {s s' : Elab.St} {r : List Leaf × Picks}
    (hp : ∀ l ∈ leaves, l.pick = none) (h : resolveUnions leaves s = .ok (r, s')) :
    r = (leaves, []) ∧ s' = s := by
  unfold resolveUnions at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨out, picks⟩, s1⟩, h1, h3⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨h2, rfl⟩ := forIn_ok h1 (fun l b => (b.1.push l, b.2)) (fun a ha b => by
    simp [hp a ha, pure, StateT.pure, Except.pure])
  have hfold : ∀ (l : List Leaf) (a : Array Leaf) (ps : Picks),
      List.foldl (fun b x => (b.1.push x, b.2)) (a, ps) l = (a ++ l.toArray, ps) := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => intro a ps; simp [ih]
  rw [hfold] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  simp

theorem bind_of {α β : Type} {m : E α} {k : α → E β} {s s' : Elab.St} {a : α}
    (hm : m s = .ok (a, s')) : (m >>= k) s = k a s' := by
  simp only [bind, StateT.bind, Except.bind, hm]

theorem foldl_filter_map {α β : Type} (p : α → Bool) (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => if p a = true then b ++ [f a] else b) acc = acc ++ (l.filter p).map f
  | [], acc => by simp
  | a :: l, acc => by
    cases h : p a <;> simp [h, foldl_filter_map p f l]

theorem foldl_cons_rev {α β : Type} (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => f a :: b) acc = (l.map f).reverse ++ acc
  | [], acc => by simp
  | a :: l, acc => by simp [foldl_cons_rev f l]

theorem foldl_append_map {α β : Type} (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => b ++ [f a]) acc = acc ++ l.map f
  | [], acc => by simp
  | a :: l, acc => by simp [foldl_append_map f l]

/-- The zero of a scalar type, as `zeroOf` gives it (§6.7.9p10). -/
def zeroE (t : CType) : Expr :=
  match t with
  | .int k => .intConst k 0
  | .float .float => .intConst .uint 0
  | .float .double => .intConst .ullong 0
  | .float .longDouble => ldConst 0
  | _ => .nullPtr t

theorem iteS_ok {α : Type} {c : Prop} [Decidable c] {A B : E α} {s : Elab.St} {x : α × Elab.St}
    (h : (if c then A else B) s = .ok x) : A s = .ok x ∨ B s = .ok x := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact .inl h
  · simp only [hc, ↓reduceIte] at h; exact .inr h

theorem autoStores_ty {t : QType} {lv : Expr} {leaves : List Leaf} {used : Nat} {s s' : Elab.St}
    {out : List Expr} {ty : CType} (h : autoStores t lv leaves used s = .ok ((out, ty), s')) :
    ty = completeArray t.ty used := by
  unfold autoStores at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  dsimp only at h
  rcases iteS_ok h with h | h
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.2.symm
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.2.symm

/-- A `flatMap` whose function gives one element each time is a `map`. -/
theorem flatMap_single {α β : Type} {f : α → List β} {g : α → β} :
    ∀ (l : List α), (∀ x ∈ l, f x = [g x]) → l.flatMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_single l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-! ## Structure and union types -/

/-- An object of a type of `lnoBits` has no bit-fields. -/
theorem hasBitFields_lnoBits {s : Elab.St} :
    ∀ {n : Nat} {t : CType}, lnoBits s.tenv n t = true → hasBitFields s n t = false
  | 0, _, _ => by simp [hasBitFields]
  | n + 1, .array t _, h => by
    simp only [hasBitFields]; simp only [lnoBits] at h; exact hasBitFields_lnoBits h
  | n + 1, .composite k tag, h => by
    simp only [hasBitFields]
    simp only [lnoBits] at h
    split
    · rename_i ci hci
      rw [hci] at h
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [List.any_eq_false]
      intro m hm
      simp [(h m hm).1, hasBitFields_lnoBits (h m hm).2]
    · rfl
  | n + 1, .int _, _ | n + 1, .pointer .., _ | n + 1, .void, _ | n + 1, .float _, _
  | n + 1, .function .., _ => by simp [hasBitFields]

theorem bitZero_lnoBits {E : TypeEnv} {t : CType} (h : lnoBits E fuel t = true) {s : Elab.St}
    (hE : s.tenv = E) (lv : Expr) : bitZero fuel t lv s = .ok ([], s) := by
  subst hE
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  simp [hasBitFields_lnoBits h, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem isComplete_eq (t : CType) (s : Elab.St) :
    isComplete t s = .ok ((sizeAlign s.dm s.tenv t).isSome, s) := rfl

theorem objTy_isFunc {E : TypeEnv} {t : CType} (h : objTy E t = true) : isFunc t = false := by
  cases t <;> simp_all [objTy, isFunc]

/-- What the elaborator does with the declarators of the declaration `d` of the
fragment in a block, whose declaration specifiers name a type (`lbaseP`), from the
state `s`: `out`, and then `s'`. -/
def DeclRun (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (d : Ast.Decl) (s : Elab.St) (out : List Stmt) (s' : Elab.St) : Prop :=
  ∃ specs ds info, d = .decl specs ds ∧
    (∀ ps t0 c0, lbaseP st td specs ps = some (t0, c0) →
      info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } }) ∧
    elabDeclarators false info ds s = .ok (out, s')

/-- A declaration in a block with declarators: its declaration specifiers, then the
declarators. -/
theorem elabDecl_run {specs : List Ast.Spec} {ds : List Ast.InitDeclarator} {s s' : Elab.St}
    {out : List Stmt} (hl : 2 ≤ s.ids.length) (hds : ds ≠ [])
    (h : elabDecl (.decl specs ds) s = .ok (out, s')) :
    ∃ info s1, elabSpecs fuel specs s = .ok (info, s1) ∧
      (if info.alignas && !info.threadLocal && (info.storage.isNone || info.storage == some "auto") then
        elabAligned info ds else elabDeclarators false info ds) s1 = .ok (out, s') := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure] at h
  have hf : decide (s.ids.length ≤ 1) = false := by simp; omega
  cases ds with
  | nil => exact absurd rfl hds
  | cons d ds =>
    simp only [hf, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.true_and] at h
    simp only [StateT.bind] at h
    obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
    exact ⟨info, s1, h1, h⟩

/-- A declaration without an initializer, in a block, whose specifiers
give the type `t0`, of an object type of the fragment: as
`elabDecl_prim`, for structure and union types too (§6.2.4p6, §6.7p7). -/
theorem elabDecl_base {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Qual}
    (hl : 2 ≤ s.ids.length)
    (hd : DeclrAs s { ty := t0, const := c0.const, volatile := c0.volatile } d x t c)
    (hot : objTy s.tenv t = true)
    (hbz : ∀ core r s2, core ∉ s.used → s.isGlobalName core = false →
      bitZero fuel t (.var core)
        { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (r, s2) →
      s2 =
        { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) })
    (h : elabDeclarators false { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } [⟨d, none⟩] s =
      .ok (out, s')) :
    ∃ core zs, out = [seqs (.uninit core t :: zs.map Stmt.expr)] ∧ core ∉ s.used ∧
      s.isGlobalName core = false ∧
      (∃ s2, bitZero fuel t (.var core)
        { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (zs, s2)) ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false)
        blocks := addBlock s.blocks core t } := by
  unfold elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, bne_self_eq_false,
    reduceCtorEq, Bool.not_false, Bool.and_false,
    beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st, s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := hd _ _ _ h5
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  simp only [objTy_isFunc hot, Bool.false_eq_true, ↓reduceIte] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  obtain ⟨⟨core, s7⟩, h7, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hfr⟩ := localName_ok h7
  obtain ⟨⟨u2, s8⟩, h8, h4⟩ := bind_ok.1 h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, hids] at h8
  obtain ⟨-, rfl⟩ := h8
  obtain ⟨⟨zs, s9⟩, hz, h4⟩ := bind_ok.1 h4
  simp only [Bool.or_eq_false_iff] at hfr
  replace hz : bitZero fuel t (.var core)
        { s5 with used := core :: s5.used, ids := bindIds s5.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (zs, s9) := by
    simpa [bindIds, hids] using hz
  obtain rfl := hbz _ _ _ (by simpa using hfr.1) hfr.2 hz
  simp only [bind, Except.bind] at h4
  rw [isComplete_eq] at h4
  cases hsa : (sizeAlign s5.dm s5.tenv t).isSome
  · simp only [hsa, Bool.not_false, ↓reduceIte] at h4
    exact absurd h4 err_bind_ok
  simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure,
    pure, Except.pure] at h4
  obtain ⟨rfl, rfl⟩ := h4
  clear h3 h5 h6 h7
  simp only [List.nil_append] at h
  rcases hb : s5.blocks with _ | ⟨b, bs⟩ <;> simp only [hb] at h <;>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨core, zs, rfl, by simpa using hfr.1, hfr.2, ⟨_, by simpa only [hb] using hz⟩, by simp [bindIds, addBlock, hids]⟩

/-- A storage-class specifier other than `_Thread_local` (§6.7.1), then
declaration specifiers of the fragment (`lbaseP`): the type of those,
with that storage-class specifier, and nothing else (§6.7.1p2, §6.7.2p2,
§6.7.3, §6.7.8p3). -/
theorem elabSpecs_stor {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {t0 : CType} {c0 : Qual} {n : Nat} {s s' : Elab.St}
    {info : SpecInfo} {k : String} (hk : (k == "_Thread_local") = false)
    (hb : lbaseP st td specs ptrs = some (t0, c0))
    (hst : ∀ tg k c, st tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk td s.ids)
    (h : elabSpecs n (.storage k :: specs) s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := some k } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [List.forIn_cons] at h
  simp only [bind, StateT.bind, Except.bind] at h
  simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_and, Bool.or_false,
    pure, StateT.pure, Except.pure] at h
  rcases lbaseP_cases hb with hb | ⟨-, hp, -, rfl⟩
  · rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩ |
      ⟨y, c, c', -, -, hy, hty, rfl⟩ | ⟨tag, -, hen, rfl⟩
    rotate_left 3
    · split at h
      · cases h
      rename_i R rs hf
      obtain ⟨r, s1⟩ := rs
      refine (fun H => ?_) (enumSpecs_loop (q := { ty := tInt }) (.of (fun b => rfl) (fun b => rfl)) ?_ specs c0 hen _ r s1
        rfl hf)
      · obtain ⟨rfl, rfl⟩ := H
        simp [pure, StateT.pure, Except.pure, PrimCount.total, tInt] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · intro b r s' hb hs
        simp only [hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, lookupTag, get, getThe,
          MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure,
          Except.pure] at hs
        rcases e : s.tags.findSome? (fun x => List.lookup tag x) with _ | ti <;> rw [e] at hs
        · exact absurd hs errBind_ok
        · by_cases hi : ti.isEnum
          · simp only [hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.pure, pure,
              Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
            exact ⟨hs.1.symm, hs.2.symm⟩
          · simp only [hi, Bool.not_false, ↓reduceIte] at hs
            exact absurd hs errBind_ok
    · rw [forIn_yield _ _ specStep] at h
      · rw [specStep_fold specs _ _ _ _ hp] at h
        obtain ⟨ht, hz, -⟩ := primTy_type hk
        simp [ht, hz, pure, StateT.pure, Except.pure] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · intro x hx b s
        obtain ⟨k, rfl⟩ | rfl | rfl := primSpecs_mem hp hx <;> rfl
    · have ht := hst _ _ _ htg
      rw [suSpecs_loop (q := { ty := .composite k core }) (.of (fun b => rfl) (fun b => rfl)) (fun b hb' => ?_) specs c0
        hsu _ rfl] at h
      · simp [pure, StateT.pure, Except.pure, PrimCount.total] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · subst hk
        simp [hb', lookupTag, ht, get, getThe, MonadStateOf.get, StateT.get, bind,
          StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    · obtain ⟨ht, -⟩ := htd y _ _ hty
      rw [tdSpecs_loop (q := { ty := t0, const := c'.const, volatile := c'.volatile }) (.of (fun b => rfl) (fun b => rfl)) (fun b hb' => ?_) specs c hy
        _ rfl] at h
      · simp [pure, StateT.pure, Except.pure, PrimCount.total] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · simp [hb', lookupId, ht, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
          Except.bind, pure, StateT.pure, Except.pure]
  · rw [forIn_yield _ _ specStep] at h
    · rw [specStep_fold specs _ _ _ _ hp] at h
      have ht : (({} : PrimCount).add "void").type = .ok .void := rfl
      have hz : (({} : PrimCount).add "void").total ≠ 0 := by decide
      simp [ht, hz, pure, StateT.pure, Except.pure] at h
      exact ⟨h.2.symm, h.1.symm⟩
    · intro x hx b s
      obtain ⟨k, rfl⟩ | rfl | rfl := primSpecs_mem hp hx <;> rfl

/-- A typedef declaration (§6.7.8) of one declarator without an
initializer, whose other specifiers give the type `t0` and leave the state `s0` (`hb`): the
elaborator binds its identifier, in the innermost scope, to the type
the declarator gives (§6.7.8p3), and does nothing else. -/
theorem elabDecl_tdefAt {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} {s s0 s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Qual}
    (hb : ∀ info s1, elabSpecs fuel (.storage "typedef" :: specs) s = .ok (info, s1) →
      s1 = s0 ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := some "typedef" })
    (hd : ∀ n di s2, elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s0 = .ok (di, s2) →
      s2 = s0 ∧ di.name = some x ∧ di.ty = { ty := t, const := c.const, volatile := c.volatile })
    (h : elabDecl (.decl (.storage "typedef" :: specs) [⟨d, none⟩]) s = .ok (out, s')) :
    out = [] ∧
      s' = { s0 with ids := bindIds s0.ids x (.typedef ⟨t, c.const, c.volatile⟩) } := by
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := hb _ _ h1
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    Bool.false_and, Bool.and_false, Bool.not_false, beq_iff_eq, List.forIn_cons, List.forIn_nil,
    reduceCtorEq, Option.isSome_none] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st, s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hn, hty⟩ := hd _ _ _ h5
  rw [h5] at h4
  simp only [hn, hty] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨-, rfl⟩ := h4
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  cases s5.ids <;> rfl

/-- `elabDecl_tdefAt`, where the declaration specifiers leave the state
as it is. -/
theorem elabDecl_tdef {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Qual}
    (hb : ∀ n info s1, elabSpecs n (.storage "typedef" :: specs) s = .ok (info, s1) →
      s1 = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := some "typedef" })
    (hd : ∀ n di s2, elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s = .ok (di, s2) →
      s2 = s ∧ di.name = some x ∧ di.ty = { ty := t, const := c.const, volatile := c.volatile })
    (h : elabDecl (.decl (.storage "typedef" :: specs) [⟨d, none⟩]) s = .ok (out, s')) :
    out = [] ∧
      s' = { s with ids := bindIds s.ids x (.typedef ⟨t, c.const, c.volatile⟩) } :=
  elabDecl_tdefAt (fun info s1 h1 => hb fuel info s1 h1) hd h

/-- The initialization of a structure or union object with an expression
of its type: its value, converted as for assignment, is stored in the
object (§6.7.9p13). -/
theorem autoInit_comp {k : CompositeKind} {tag : String} {c' : Qual} {core : Ident} {e : Ast.Expr}
    {s s' : Elab.St} {r : List Stmt × CType}
    (h : autoInit { ty := .composite k tag, const := c'.const, volatile := c'.volatile } (.var core) (.expr e) s = .ok (r, s')) :
    ∃ n v0 s1 v s2 val, elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo (.composite k tag) { v with src := some e } "initialization" s2 = .ok (val, s') ∧
      r = ([.expr (setStore (.composite k tag) c'.volatile (.var core) val)], .composite k tag) := by
  unfold autoInit at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨leaves, used⟩, s3⟩, h1, h⟩ := bind_ok.1 h
  rw [show fuel = 99999 + 1 from rfl, initObject] at h1
  simp only [bind, StateT.bind, Except.bind] at h1
  obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
  refine ⟨99999, v0, s1, v, s2, val, h2, h3, ?_⟩
  obtain ⟨⟨⟨out, ty⟩, s5⟩, h5, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [autoStores, bind, StateT.bind] at h5
  obtain ⟨⟨⟨leaves', picks⟩, s6⟩, h6, h5⟩ := bind_ok.1 h5
  obtain ⟨h0, rfl⟩ := resolveUnions_none (fun l hl => by simp at hl; subst hl; rfl) h6
  cases h0
  cases hv : c'.volatile <;>
    simp [hv, completeArray, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, assignEV, List.forIn_cons, List.forIn_nil] at h5 <;>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5 <;> exact ⟨h4, rfl⟩

/-- The initializer `i` of an object of type `t` is the expression `e`:
for a scalar, perhaps in braces (§6.7.9p11); for a structure or union,
an expression of its type (§6.7.9p13). -/
def ExprInit (t : CType) (i : Ast.Init) (e : Ast.Expr) : Prop :=
  (scalarTy t = true ∧ unbrace i = .expr e) ∨ ((∃ k tag, t = .composite k tag) ∧ i = .expr e)

theorem ExprInit.not_func {t : CType} {i : Ast.Init} {e : Ast.Expr} (h : ExprInit t i e) :
    isFunc t = false := by
  rcases h with ⟨ht, -⟩ | ⟨⟨k, tag, rfl⟩, -⟩
  · cases t <;> simp_all [scalarTy, Elab.isFunc]
  · rfl

/-- The initialization of a scalar, structure or union object with an
expression: its value, converted as for assignment, stored in the object
(§6.7.9p11, p13). -/
theorem autoInit_expr {t : CType} {c' : Qual} {core : Ident} {e : Ast.Expr} {i : Ast.Init}
    {s s' : Elab.St} {r : List Stmt × CType} (hvi : c'.volatile = true → volSet t = true) (hi : ExprInit t i e)
    (h : autoInit { ty := t, const := c'.const, volatile := c'.volatile } (.var core) i s = .ok (r, s')) :
    ∃ n v0 s1 v s2 val, elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t { v with src := some e } "initialization" s2 = .ok (val, s') ∧
      r = ([.expr (setStore t c'.volatile (.var core) val)], t) := by
  rcases hi with ⟨ht, hi⟩ | ⟨⟨k, tag, rfl⟩, rfl⟩
  · exact autoInit_scalar ht hvi hi h
  · exact autoInit_comp h

/-- What reaching the declaration of `x` elaborates to (`Elab.declInit`):
its initialization, `a`; for the object of a compound literal nothing,
`b` (`Ast.litDecl`). -/
def litSel {α : Type} (x : String) (a b : α) : α := if isLitName x then b else a

/-- The elaborator's declaration initializes the object as `autoInit`
does, or, for that of a compound literal, only takes the type from it. -/
theorem declInit_ok {x : String} {t : QType} {c : Ident} {i : Ast.Init} {s s' : Elab.St}
    {r : List Stmt × CType} (h : declInit x t c i s = .ok (r, s')) :
    ∃ stmts s3, autoInit t (.var c) i s = .ok ((stmts, r.2), s3) ∧
      seqs r.1 = litSel x (seqs stmts) .skip ∧ s' = litSel x s3 s := by
  unfold declInit at h
  unfold litSel
  by_cases hx : isLitName x = true
  · simp only [hx, ↓reduceIte] at h ⊢
    have h : (do
        let s ← get
        let (_, ty) ← autoInit t (.var c) i
        set s
        return ([], ty) : E (List Stmt × CType)) s = .ok (r, s') := by
      revert h
      simp only [bind, StateT.bind, Except.bind, isComplete_eq]
      cases !isIncompleteArray t.ty && !(sizeAlign s.dm s.tenv t.ty).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact id
      · simp only [↓reduceIte]
        intro h
        exact absurd h err_bind_ok
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure] at h
    split at h
    · cases h
    rename_i v hv
    simp only [set, StateT.set, StateT.pure, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v.1.1, v.2, hv, rfl, rfl⟩
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨r.1, s', h, rfl, rfl⟩

/-- A declaration with an initializer, in a block, whose specifiers give
the type `t0`: as `elabDecl_auto`, for structure and union types too, and
for an array of unknown size, whose type the initializer completes
(`T`, §6.7.9p22, p23). -/
theorem elabDecl_baseAuto {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Qual}
    (hl : 2 ≤ s.ids.length)
    (hd : DeclrAs s { ty := t0, const := c0.const, volatile := c0.volatile } d x t c)
    (hfn : isFunc t = false) {i : Ast.Init}
    (h : elabDeclarators false { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } [⟨d, some i⟩] s =
      .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧ ∃ stmts T s3,
      autoInit { ty := t, const := c.const, volatile := c.volatile } (.var core) i { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } =
        .ok ((stmts, T), s3) ∧
      out = [litSel x (seqs stmts) .skip] ∧ ∃ s4, s4 = litSel x s3 { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ∧
      s' = { s4 with
        ids := bindIds s4.ids x (.var core ⟨T, c.const, c.volatile⟩ false)
        blocks := addBlock s4.blocks core T } := by
  unfold elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, bne_self_eq_false,
    reduceCtorEq, Bool.not_false, Bool.and_false,
    beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st, s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := hd _ _ _ h5
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  simp only [hfn, Bool.false_eq_true, ↓reduceIte] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  obtain ⟨⟨core, s7⟩, h7, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hfr⟩ := localName_ok h7
  obtain ⟨⟨u2, s8⟩, h8, h4⟩ := bind_ok.1 h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, hids] at h8
  obtain ⟨-, rfl⟩ := h8
  simp only [bind, Except.bind] at h4
  obtain ⟨⟨⟨stmts, T⟩, s9⟩, h9, h4⟩ := bind_ok.1 h4
  obtain ⟨stmts0, s90, h9, hst9, hs9⟩ := declInit_ok h9
  dsimp only at h9 hst9
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h4
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append] at h
  rcases hi9 : s9.ids with _ | ⟨f9, fs9⟩ <;> simp only [hi9] at h4 <;>
    simp only [isComplete_eq] at h4
  all_goals
    cases hsa : (sizeAlign s9.dm s9.tenv T).isSome
    · simp only [hsa, Bool.not_false, ↓reduceIte] at h4
      exact absurd h4 err_bind_ok
    simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
    simp only [StateT.modifyGet, StateT.pure, pure, Except.pure] at h4
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨core, by simpa using hfr.1, hfr.2, stmts0, T, s90, ?_, ?_⟩
    · simpa [bindIds, hids] using h9
    rcases hb9 : s9.blocks with _ | ⟨b9, bs9⟩ <;> simp only [hb9] at h <;>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨by rw [hst9]; rfl, s9, by simpa [bindIds, hids] using hs9, by simp [bindIds, addBlock, hi9, hb9]⟩

/-- A declaration with an expression as initializer, in a block, whose
specifiers give the type `t0`: as `elabDecl_primI`, for structure and
union types too (§6.2.1p7, §6.7.9p11, p13). -/
theorem elabDecl_baseI {d : Ast.Declarator} {x : String} {t : CType} {c : Qual}
    {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Qual}
    (hd : DeclrAs s { ty := t0, const := c0.const, volatile := c0.volatile } d x t c) (hl : 2 ≤ s.ids.length)
    {e : Ast.Expr} {i : Ast.Init} (hvi : c.volatile = true → volSet t = true) (hi : ExprInit t i e)
    (h : elabDeclarators false { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } [⟨d, some i⟩] s =
      .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧
      ∃ n v0 s1 v s2 val s3,
      elabExpr n e { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (v0, s1) ∧
      rval v0 s1 = .ok (v, s2) ∧
      convertTo t { v with src := some e } "initialization" s2 = .ok (val, s3) ∧
      out = [litSel x (.expr (setStore t c.volatile (.var core) val)) .skip] ∧ ∃ s4, s4 = litSel x s3 { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ∧
      s' = { s4 with
        ids := bindIds s4.ids x (.var core ⟨t, c.const, c.volatile⟩ false)
        blocks := addBlock s4.blocks core t } := by
  unfold elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, bne_self_eq_false,
    reduceCtorEq, Bool.not_false, Bool.and_false,
    beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st, s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := hd _ _ _ h5
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  simp only [hi.not_func, Bool.false_eq_true, ↓reduceIte] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  obtain ⟨⟨core, s7⟩, h7, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hfr⟩ := localName_ok h7
  obtain ⟨⟨u2, s8⟩, h8, h4⟩ := bind_ok.1 h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, hids] at h8
  obtain ⟨-, rfl⟩ := h8
  simp only [bind, Except.bind] at h4
  obtain ⟨⟨⟨stmts, ty'⟩, s9⟩, h9, h4⟩ := bind_ok.1 h4
  obtain ⟨stmts0, s90, h9, hst9, hs9⟩ := declInit_ok h9
  dsimp only at h9 hst9
  obtain ⟨N, v0, s10, v, s11, val, h10, h11, h12, he9⟩ := autoInit_expr hvi hi h9
  simp only [Prod.mk.injEq] at he9
  obtain ⟨rfl, hty⟩ := he9
  subst ty'
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h4
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append] at h
  rcases hi9 : s9.ids with _ | ⟨f9, fs9⟩ <;> simp only [hi9] at h4 <;>
    simp only [isComplete_eq] at h4
  all_goals
    cases hsa : (sizeAlign s9.dm s9.tenv t).isSome
    · simp only [hsa, Bool.not_false, ↓reduceIte] at h4
      exact absurd h4 err_bind_ok
    simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
    simp only [StateT.modifyGet, StateT.pure, pure, Except.pure] at h4
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨core, by simpa using hfr.1, hfr.2, N, v0, s10, v, s11, val, s90, ?_, h11, h12, ?_⟩
    · simpa [bindIds, hids] using h10
    rcases hb9 : s9.blocks with _ | ⟨b9, bs9⟩ <;> simp only [hb9] at h <;>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨by rw [hst9]; rfl, s9, by simpa [bindIds, hids] using hs9, by simp [bindIds, addBlock, hi9, hb9]⟩

theorem qualSpecs_mem' : ∀ (ss : List Ast.Spec) (c : Qual), qualSpecs ss = some c → ∀ y ∈ ss, ∃ q, y = .qual q
  | [], _, _, y, hy => by cases hy
  | z :: ss, c, h, y, hy => by
    obtain ⟨q, _, c2, rfl, -, h', -⟩ := qualSpecs_cons h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨q, rfl⟩
    · exact qualSpecs_mem' ss c2 h' y hy

theorem suSpecs_mem' : ∀ (ss : List Ast.Spec) (r : Bool × String × Qual), suSpecs ss = some r →
    ∀ y ∈ ss, (∃ q, y = .qual q) ∨ ∃ u tag, y = .suRef u tag
  | [], _, _, y, hy => by cases hy
  | z :: ss, r, h, y, hy => by
    rcases suSpecs_cons h with ⟨u, tag, c, rfl, hc, -⟩ | ⟨q, _, r', rfl, -, h', -⟩ <;>
      rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr ⟨u, tag, rfl⟩
    · exact .inl (qualSpecs_mem' ss c hc y hy)
    · exact .inl ⟨q, rfl⟩
    · exact suSpecs_mem' ss r' h' y hy

theorem tdSpecs_mem' : ∀ (ss : List Ast.Spec) (r : String × Qual), tdSpecs ss = some r →
    ∀ y ∈ ss, (∃ q, y = .qual q) ∨ ∃ x, y = .typedefName x
  | [], _, h, _, _ => by simp [tdSpecs] at h
  | z :: ss, r, h, y, hy => by
    rcases tdSpecs_cons h with ⟨x, c, rfl, hc, -⟩ | ⟨q, _, r', rfl, -, hr, -⟩ <;>
      rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr ⟨x, rfl⟩
    · exact .inl (qualSpecs_mem' ss c hc y hy)
    · exact .inl ⟨q, rfl⟩
    · exact tdSpecs_mem' ss r' hr y hy

theorem enumSpecs_mem' : ∀ (ss : List Ast.Spec) (r : String × Qual), enumSpecs ss = some r →
    ∀ y ∈ ss, (∃ q, y = .qual q) ∨ ∃ tag, y = .enumRef tag
  | [], _, h, _, _ => by simp [enumSpecs] at h
  | z :: ss, r, h, y, hy => by
    rcases enumSpecs_cons h with ⟨x, c, rfl, hc, -⟩ | ⟨q, _, r', rfl, -, hr, -⟩ <;>
      rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr ⟨x, rfl⟩
    · exact .inl (qualSpecs_mem' ss c hc y hy)
    · exact .inl ⟨q, rfl⟩
    · exact enumSpecs_mem' ss r' hr y hy

/-- The specifiers of a declaration of the fragment are type specifiers
and qualifiers. -/
theorem lbase_mem {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {r : CType × Qual} {x : Ast.Spec} (h : lbaseP st td specs ptrs = some r)
    (hx : x ∈ specs) :
    (∃ k, x = .prim k) ∨ (∃ q, x = .qual q) ∨ (∃ u tag, x = .suRef u tag) ∨
      (∃ y, x = .typedefName y) ∨ ∃ tag, x = .enumRef tag := by
  rcases r with ⟨t0, c0⟩
  rcases lbaseP_cases h with h | ⟨-, hp, -, -⟩
  rotate_left
  · rcases primSpecs_mem hp hx with h | rfl | rfl
    · exact .inl h
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inl ⟨_, rfl⟩)
  rcases lbase_cases h with ⟨ks, k, hp, -, -⟩ | ⟨u, tag, k, core, hs, -, -, -⟩ |
    ⟨y, c, c', -, -, hy, -, -⟩ | ⟨tag, -, he, -⟩
  · rcases primSpecs_mem hp hx with h | rfl | rfl
    · exact .inl h
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inl ⟨_, rfl⟩)
  · rcases suSpecs_mem' specs _ hs x hx with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · rcases tdSpecs_mem' specs _ hy x hx with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h)))
  · rcases enumSpecs_mem' specs _ he x hx with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))

/-! ## The fragment does not depend on where objects are -/

variable {dm : DataModel} {σ : PEnv}

@[simp] theorem PEnv.erase_tags (σ : PEnv) : σ.erase.tags = σ.tags := rfl

@[simp] theorem PEnv.erase_bits (σ : PEnv) : σ.erase.bits = σ.bits := rfl

/-- Whether the implementation's own object is in scope does not depend
on where it is. -/
@[simp] theorem scratchPtr_erase_isSome (σ : PEnv) :
    (scratchPtr σ.erase).isSome = (scratchPtr σ).isSome := by
  unfold scratchPtr
  simp only [PEnv.erase]
  rcases σ.ids scratchId with _ | (_ | ⟨t, c, p⟩ | _ | _ | _) <;> simp [PDen.erase]
  split <;> split <;> simp_all

@[simp] theorem PEnv.bind_tags (σ : PEnv) (x : String) (d : PDen) : (σ.bind x d).tags = σ.tags :=
  rfl
@[simp] theorem PEnv.erase_stags (σ : PEnv) : σ.erase.stags = σ.stags := rfl
@[simp] theorem PEnv.bind_stags (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).stags = σ.stags := rfl
@[simp] theorem PEnv.erase_cq (σ : PEnv) : σ.erase.cq = σ.cq := rfl
@[simp] theorem PEnv.erase_ret (σ : PEnv) : σ.erase.ret = σ.ret := rfl
@[simp] theorem PEnv.erase_ids (σ : PEnv) (x : String) :
    σ.erase.ids x = (σ.ids x).map PDen.erase := rfl

theorem constFree_erase {n : Nat} {t : CType} : constFree σ.erase n t = constFree σ n t := by
  induction n generalizing t <;> simp [constFree, *]


@[simp] theorem trailOk_erase : trailOk dm σ.erase = trailOk dm σ := trailOk_congr rfl

theorem castCl_erase : castCl σ.erase = castCl σ := by
  unfold castCl; rw [PEnv.erase_tds]; rfl

theorem PDen.erase_erase (d : PDen) : d.erase.erase = d.erase := by cases d <;> rfl

theorem nullConst_erase (e : Ast.Expr) : nullConst dm σ.erase e = nullConst dm σ e :=
  nullConst_congr dm σ (σ' := σ.erase) (fun x => by
    cases h : σ.ids x with
    | none => simp [h]
    | some d => cases d <;> simp [h, PDen.erase, enumOf]) rfl e

theorem fnId_erase (f : Ast.Expr) : fnId σ.erase f = fnId σ f := by
  unfold fnId
  split
  · rename_i x _
    simp only [PEnv.erase_ids]
    rcases σ.ids x with _ | d
    · rfl
    · cases d <;> rfl
  · rfl

theorem callCl_erase (f : Ast.Expr) (c : Option Cl) (q : List CType → Bool) :
    callCl σ.erase f c q = callCl σ f c q := by
  simp only [callCl, fnId_erase, PEnv.erase_tags]
  rfl

theorem vcallB_erase (f : Ast.Expr) (c : Option Cl) (q : List CType → Bool) :
    vcallB σ.erase f c q = vcallB σ f c q := by
  simp only [vcallB, vret, fnId_erase, PEnv.erase_tags]
  rfl

theorem voidNull_erase (e : Ast.Expr) : voidNull dm σ.erase e = voidNull dm σ e :=
  voidNull_congr dm σ (σ' := σ.erase) (fun x => by
    cases h : σ.ids x with
    | none => simp [h]
    | some d => cases d <;> simp [h, PDen.erase, enumOf]) rfl e

theorem bfOf_erase : bfOf dm σ.erase = bfOf dm σ := rfl

theorem member_erase : σ.erase.member? = σ.member? := member_congr rfl rfl rfl rfl

theorem flexOf_erase : σ.erase.flexOf? = σ.flexOf? := rfl

theorem rvMem_erase : rvMem dm σ.erase = rvMem dm σ := rvMem_congr dm member_erase rfl

theorem rvCl_erase : rvCl dm σ.erase = rvCl dm σ := rvCl_congr dm member_erase rfl (bfOf_congr rfl rfl rfl)

theorem scratchPtr_erase : (scratchPtr σ.erase).isSome = (scratchPtr σ).isSome := by
  unfold scratchPtr
  cases h : σ.ids scratchId with
  | none => simp [PEnv.erase, h]
  | some d =>
    cases d with
    | obj t c p => simp only [PEnv.erase, h, Option.map_some, PDen.erase]; split <;> split <;> simp_all
    | _ => simp [PEnv.erase, h, PDen.erase]

theorem placeAt_erase (x : String) : (placeAt σ.erase x).isSome = (placeAt σ x).isSome := by
  unfold placeAt
  cases h : σ.ids x with
  | none => simp [PEnv.erase, h]
  | some d =>
    cases d with
    | obj t c p => simp only [PEnv.erase, h, Option.map_some, PDen.erase]; split <;> split <;> simp_all
    | _ => simp [PEnv.erase, h, PDen.erase]

theorem placePtr_erase : (placePtr σ.erase).isSome = (placePtr σ).isSome := placeAt_erase _

theorem widePtr_erase : (widePtr σ.erase).isSome = (widePtr σ).isSome := by
  unfold widePtr
  cases h : σ.ids wideName with
  | none => simp [PEnv.erase, h]
  | some d =>
    cases d with
    | obj t c p => simp only [PEnv.erase, h, Option.map_some, PDen.erase]; split <;> split <;> simp_all
    | _ => simp [PEnv.erase, h, PDen.erase]

theorem stashPtr_erase (k : FloatKind) : (stashPtr σ.erase k).isSome = (stashPtr σ k).isSome := by
  unfold stashPtr
  split
  · exact widePtr_erase
  · exact scratchPtr_erase

theorem unitPtr_erase : (unitPtr σ.erase).isSome = (unitPtr σ).isSome := by
  unfold unitPtr
  cases h : σ.ids ".unit" with
  | none => simp [PEnv.erase, h]
  | some d =>
    cases d with
    | obj t c p => simp only [PEnv.erase, h, Option.map_some, PDen.erase]; split <;> split <;> simp_all
    | _ => simp [PEnv.erase, h, PDen.erase]

theorem bfOfV_erase : bfOfV dm σ.erase = bfOfV dm σ := bfOfV_congr rfl rfl rfl

theorem bfLhs_erase : bfLhs dm σ.erase = bfLhs dm σ := bfLhs_congr rfl rfl rfl

theorem bfAsg_erase (b : Option BitF) (c : Option Cl) : bfAsg dm σ.erase b c = bfAsg dm σ b c := by
  unfold bfAsg
  rw [scratchPtr_erase]

theorem bfAsgF_erase (b : Option BitF) (c : Option Cl) (aop : Option DataModel.ArithOp) :
    bfAsgF dm σ.erase b c aop = bfAsgF dm σ b c aop := by
  unfold bfAsgF
  simp only [scratchPtr_erase, stashPtr_erase]

theorem bfAsgA_erase (b : Option BitF) (c : Option Cl) (aop : Option DataModel.ArithOp) :
    bfAsgA dm σ.erase b c aop = bfAsgA dm σ b c aop := by
  unfold bfAsgA
  rw [bfAsg_erase, bfAsgF_erase]

theorem fnDes_erase : ∀ (e : Ast.Expr), fnDes σ.erase e = fnDes σ e
  | .ident x => by
    simp only [fnDes, PEnv.erase_ids]
    rcases σ.ids x with _ | d
    · rfl
    · cases d <;> rfl
  | .paren e => by simp only [fnDes, fnDes_erase e]
  | .member .. | .const _ | .string _ | .unary .. | .binary .. | .cond .. | .assign ..
  | .comma .. | .call .. | .index .. | .postfix .. | .prefix .. | .cast .. | .sizeofE _
  | .sizeofT _ | .alignofT _ | .generic .. | .trailing .. | .compound .. => rfl

theorem qty_lit_erase {specs : List Ast.Spec} {d : Ast.Declarator} {items : List Ast.InitItem} {b : Bool}
    (ih : (∃ t c p, d.name?.bind σ.ids = some (.obj t c p)) →
      qtyTab dm σ.erase items = qtyTab dm σ items) :
    qty dm σ.erase (.compound (.mk specs d) items b) = qty dm σ (.compound (.mk specs d) items b) := by
  refine qty_lit_congr (σ := σ) (σ' := σ.erase) (fun y => ?_) rfl rfl rfl nullConst_erase voidNull_erase ih
  simp only [PEnv.erase_ids]
  rcases σ.ids y with _ | d
  · rfl
  · simp [PDen.erase_erase]

theorem nfId_erase : nfId σ.erase = nfId σ := by
  funext x
  unfold nfId
  simp only [PEnv.erase_ids]
  rcases σ.ids x with _ | d
  · rfl
  · cases d <;> rfl

theorem lvWay_erase : lvWay σ.erase = lvWay σ := lvWay_congr nfId_erase
theorem bfTo_erase : bfTo σ.erase = bfTo σ := bfTo_congr nfId_erase placeAt_erase
theorem placeFor_erase (l r : Ast.Expr) : (placeFor σ.erase l r).isSome = (placeFor σ l r).isSome :=
  placeFor_congr nfId_erase placeAt_erase l r
theorem fasgOk_erase : fasgOk σ.erase = fasgOk σ := fasgOk_congr nfId_erase

theorem volPlace_erase (r : Ast.Expr) : (volPlace σ.erase r).isSome = (volPlace σ r).isSome :=
  placeAt_erase _

theorem genOk_erase : genOk σ.erase = genOk σ := by
  funext as; simp only [genOk, genNames, PEnv.erase_tds]; rfl
theorem genIx_erase : genIx σ.erase = genIx σ := by
  funext ct as; simp only [genIx, PEnv.erase_tds]; rfl

set_option maxHeartbeats 1000000 in
/-- The types of expressions do not depend on where objects are
(§6.5.1p2). -/
theorem qty_erase (e : Ast.Expr) : qty dm σ.erase e = qty dm σ e := by
  induction e using qty.induct (dm := dm) (σ := σ)
    (motive_2 := fun as => qtyGen dm σ.erase as = qtyGen dm σ as)
    (motive_3 := fun as => qtyTrail dm σ.erase as = qtyTrail dm σ as)
    (motive_4 := fun items => qtyTab dm σ.erase items = qtyTab dm σ items)
    (motive_5 := fun e => bfLV dm σ.erase e = bfLV dm σ e)
    (motive_6 := fun e => volIn dm σ.erase e = volIn dm σ e)
    (motive_7 := fun e => bfL dm σ.erase e = bfL dm σ e)
    (motive_8 := fun o as ts => qtyArgs dm σ.erase o as ts = qtyArgs dm σ o as ts)
    (motive_9 := fun as => qtyProm dm σ.erase as = qtyProm dm σ as) <;>
    first
    | (rw [bfL, bfL]; simp_all [bfLhs_erase, placePtr_erase]; done)
    | (rw [bfL.eq_def, bfL.eq_def]; split <;> simp_all; done)
    | (rw [bfLV, bfLV]; simp_all [bfOfV_erase, placePtr_erase]; done)
    | (rw [bfLV.eq_def, bfLV.eq_def]; split <;> simp_all; done)
    | (rw [qtyTrail, qtyTrail]; done)
    | (rw [qtyProm, qtyProm]; done)
    | (rw [qtyProm, qtyProm]; simp_all; done)
    | (rw [qtyTrail, qtyTrail]; simp_all; done)
    | (rw [volIn, volIn]; simp_all [bfOfV_erase]; done)
    | (rename_i ih; simp only [volIn, ih]; rename_i h0 h1 h2; simp only [h0, h1, h2, ↓reduceIte]; done)
    | (rename_i h ih1 ih2; simp only [volIn, ih1, ih2]; simp [h]; done)
    | (rw [volIn.eq_def, volIn.eq_def]; split <;> simp_all; done)
    -- a generic selection
    | (simp only [qty, genOk_erase, genIx_erase, *]; done)
    -- a compound literal
    | (apply qty_lit_erase; first | exact fun _ => by assumption | exact fun ⟨t, c, p, h⟩ => by simp_all)
    | (rw [qtyGen, qtyGen]; simp_all; done)
    | (rw [qtyTab, qtyTab]; simp_all; done)
    | (rw [qty, qty]; simp_all [castCl_erase, PDen.erase, constFree_erase, nullConst_erase,
        callCl_erase, vcallB_erase, voidNull_erase, bfOf_erase, bfOfV_erase, unitPtr_erase, bfAsg_erase, bfAsgA_erase, bfLhs_erase, placePtr_erase, placeFor_erase, volPlace_erase, stashPtr_erase, widePtr_erase, member_erase, flexOf_erase,
        rvMem_erase, rvCl_erase, fnDes_erase, lvWay_erase, fasgOk_erase, bfTo_erase]; done)
    -- an assignment to a bit-field, one of two kinds (`bfL`, `bfLV`)
    | (simp only [qty, bfAsgA_erase, bfAsg_erase, bfTo_erase, unitPtr_erase, ↓reduceIte, *]; done)
    | (rename_i hop _ _ hX hC i3 i2 i1
       simp only [qty, bfAsgA_erase, bfAsg_erase, bfTo_erase, unitPtr_erase, hop, i1, i2, i3, hX, ↓reduceIte]
       simp only [hC]; done)
    -- the comma operator, whose left operand is a void expression
    | (rw [qty_comma, qty_comma]; (try simp only [discOk_voidArg_cast]); simp_all [discOk,
        vcallOk_not, voidArg_not, castCl_erase]; done)
    -- not by `rfl`, which would have to unfold `qty` in both environments: an
    -- independent checker (scripts/check-independent.sh) runs over its limits
    | (rw [qty, qty]; done)
    | (rw [volIn, volIn]; done)
    | (rw [qtyGen, qtyGen]; done)
    | (rw [qtyTab, qtyTab]; done)
    | (rw [qtyArgs, qtyArgs]; done)
    | (simp only [qtyArgs]; simp_all [nullConst_erase, voidNull_erase]; done)
    | (rw [qtyArgs.eq_def, qtyArgs.eq_def]; split <;> simp_all; done)
    -- the arguments of a call, but for the shapes above
    | (rename_i as ts _ _; cases as <;> cases ts <;> simp_all [qtyArgs]; done)
    | (rw [qty.eq_def, qty.eq_def]; try (split <;> simp_all [fnDes_erase])
       -- the catch-all case, against a comma whose left operand is a cast of a call
       all_goals try (rename_i h; exact (h _ _ _ _ rfl rfl rfl rfl).elim)
       -- and against a compound literal
       all_goals try (rename_i h; exact absurd (((h _ _ _).1 rfl rfl rfl).symm.trans
         ((h _ _ _).2 rfl rfl rfl)) (by decide)))
  -- an identifier that denotes a function
  all_goals (split <;> (try rfl) <;> rename_i heq <;> simp only [Option.map_eq_some_iff] at heq <;>
    obtain ⟨d, hd, he⟩ := heq <;> cases d <;> simp_all [PDen.erase])

theorem qtyProm_erase : ∀ as : List Ast.Expr, qtyProm dm σ.erase as = qtyProm dm σ as
  | [] => by rw [qtyProm, qtyProm]
  | a :: as => by rw [qtyProm, qtyProm, qty_erase, qtyProm_erase as]

theorem qtyArgs_erase (o : Bool) : ∀ (as : List Ast.Expr) (ts : List CType),
    qtyArgs dm σ.erase o as ts = qtyArgs dm σ o as ts
  | [], [] => rfl
  | a :: as, t :: ts => by simp only [qtyArgs, qty_erase, nullConst_erase, voidNull_erase, qtyArgs_erase o as ts]
  | [], _ :: _ | _ :: _, [] => rfl

theorem vcallOk_erase (e : Ast.Expr) : vcallOk dm σ.erase e = vcallOk dm σ e := by
  cases e with
  | call f args => simp only [vcallOk, vcallB_erase, qty_erase, qtyArgs_erase, qtyProm_erase]
  | _ => rfl

theorem pcondOk_erase : pcondOk dm σ.erase = pcondOk dm σ := by
  funext e; simp [pcondOk, qty_erase]

theorem voidE_erase (e : Ast.Expr) : voidE dm σ.erase e = voidE dm σ e := by
  induction e using voidE.induct <;> simp_all [voidE, vcallOk_erase]

theorem peffOk_erase : peffOk dm σ.erase = peffOk dm σ := by
  funext e
  induction e using peffOk.induct <;>
    simp_all [peffOk, discOk, voidE_erase, pcondOk_erase, qty_erase, vcallOk_erase]


theorem PEnv.erase_bind (σ : PEnv) (x : String) (t : CType) (c : Qual) :
    (σ.bind x (.obj t c default)).erase = σ.erase.bind x (.obj t c default) := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem PEnv.erase_bind_erase (σ : PEnv) (x : String) (t : CType) (c : Qual) :
    (σ.erase.bind x (.obj t c default)).erase = (σ.bind x (.obj t c default)).erase := by
  simp only [PEnv.erase, PEnv.bind, Option.map_map, Function.comp_def]
  congr 1
  funext y
  split
  · rfl
  · simp [Option.map_map, Function.comp_def, PDen.erase_erase]

theorem PEnv.erase_bind_obj (σ : PEnv) (x : String) (t : CType) (c : Qual) (p : Pointer) :
    (σ.bind x (.obj t c p)).erase = (σ.bind x (.obj t c default)).erase := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem PEnv.erase_bindD (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).erase = σ.erase.bind x d.erase := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem PEnv.erase_erase (σ : PEnv) : σ.erase.erase = σ.erase := by
  simp only [PEnv.erase, Option.map_map, Function.comp_def, PDen.erase_erase]

theorem enumOf_erase (o : Option PDen) : enumOf (o.map PDen.erase) = enumOf o := by
  rcases o with _ | d
  · rfl
  · cases d <;> rfl

theorem PEnv.erase_sim (σ : PEnv) : σ.erase.Sim σ :=
  ⟨fun y => by simp only [PEnv.erase]; rcases σ.ids y with _ | (_ | _ | _ | _) <;> rfl, rfl⟩

theorem PEnv.Sim.of_erase {σ τ : PEnv} (h : τ.erase = σ.erase) : τ.Sim σ :=
  (PEnv.erase_sim τ).symm.trans (h ▸ PEnv.erase_sim σ)

@[simp] theorem lsizeT_erase (σ : PEnv) : lsizeT dm σ.erase = lsizeT dm σ := lsizeT_sim σ.erase_sim

/-- The enumeration constants an enumeration declares do not depend on
where the objects in scope are. -/
theorem lenumerators_erase : ∀ (σ τ : PEnv) (items : List Ast.Enumerator) (n : Int),
    τ.erase = σ.erase →
    (lenumerators dm τ items n).map PEnv.erase = (lenumerators dm σ items n).map PEnv.erase
  | σ, τ, [], n, h => by simp [lenumerators, h]
  | σ, τ, .mk x v :: rest, n, h => by
    simp only [lenumerators, iceT_sim (PEnv.Sim.of_erase h)]
    split
    · split
      · exact lenumerators_erase _ _ rest _ (by rw [PEnv.erase_bindD, PEnv.erase_bindD, h])
      · rfl
    · rfl

/-- A typedef declaration does not depend on where the objects in scope
are. -/
theorem ltdef_erase (σ τ : PEnv) (d : Ast.Decl) (h : τ.erase = σ.erase) :
    ltdef dm τ d = ltdef dm σ d := by
  exact ltdef_sim (PEnv.Sim.of_erase h) d

theorem ltdefDecl_erase (σ τ : PEnv) (d : Ast.Decl) (h : τ.erase = σ.erase) :
    (ltdefDecl dm τ d).map PEnv.erase = (ltdefDecl dm σ d).map PEnv.erase := by
  unfold ltdefDecl; rw [ltdef_erase σ τ d h]
  rcases ltdef dm σ d with _ | ⟨x, t, c⟩
  · rfl
  · simp [PEnv.erase_bindD, h]

theorem lenumDecl_erase (σ τ : PEnv) (d : Ast.Decl) (h : τ.erase = σ.erase) :
    (lenumDecl dm τ d).map PEnv.erase = (lenumDecl dm σ d).map PEnv.erase := by
  unfold lenumDecl
  split
  · rename_i o _ _
    have e : ∀ ρ : PEnv, (ρ.enumTag o).erase = ρ.erase.enumTag o := fun ρ => by cases o <;> rfl
    exact lenumerators_erase (σ.enumTag o) (τ.enumTag o) _ 0 (by rw [e, e, h])
  · rfl

theorem PEnv.withTy_erase (σ τ : PEnv) : (σ.withTy τ).erase = σ.erase.withTy τ := rfl

theorem PEnv.erase_enter (σ : PEnv) : σ.erase.enter = σ.enter.erase := rfl

theorem tagsS_erase (σ : PEnv) (st : Ast.Stmt) : tagsS dm σ.erase st = (tagsS dm σ st).erase := by
  rw [tagsS_eq dm σ.erase st, (tagsS_sim σ.erase_sim st).withTy_eq, tagsS_eq dm σ st]
  rfl

theorem ldeclOk_erase {x : String} {t : CType} : ldeclOk dm σ.erase x t = ldeclOk dm σ x t := rfl

theorem ltagItem_eq {σ σ1 : PEnv} {d : Ast.Decl} {o : Option (String × CType × Qual × Option Ast.Init)}
    (h : ltagItem dm σ d = some (σ1, o)) : σ1 = σ.withTy σ1 := by
  have h2 := ltagItem_withTy dm σ σ d (.refl σ)
  rw [PEnv.withTy_self, h] at h2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.1

theorem ltagItem_erase (σ : PEnv) (d : Ast.Decl) :
    ltagItem dm σ.erase d = (ltagItem dm σ d).map fun r => (r.1.erase, r.2) := by
  rw [show σ.erase = σ.erase.withTy σ from rfl, ltagItem_withTy _ _ _ _ σ.erase_sim.ids]
  rcases h : ltagItem dm σ d with _ | ⟨σ1, o⟩
  · rfl
  · simp only [Option.map_some]
    rw [ltagItem_eq h]
    rfl

theorem linitOk_erase {t : CType} {e : Ast.Expr} : linitOk dm σ.erase t e = linitOk dm σ t e := by
  simp [linitOk, qty_erase, nullConst_erase, voidNull_erase]

theorem linitIOk_erase {t : CType} {i : Ast.Init} : linitIOk dm σ.erase t i = linitIOk dm σ t i := by
  cases i with
  | expr e => simp only [linitIOk, linitOk_erase, qty_erase]
  | list items b =>
    have e : lok dm σ.erase = lok dm σ := by funext t e; simp only [lok, linitOk_erase]
    simp only [linitIOk, PEnv.erase_tags, PEnv.erase_ecs, PEnv.erase_bits, scratchPtr_erase_isSome,
      qty_erase]
    rw [e]
    rfl

theorem linitSOk_erase {t : CType} {i : Ast.Init} : linitSOk dm σ.erase t i = linitSOk dm σ t i := by
  cases i with
  | expr e => simp only [linitSOk, linitOk_erase, qty_erase]
  | list items b =>
    have e : lok dm σ.erase = lok dm σ := by funext t e; simp only [lok, linitOk_erase]
    simp only [linitSOk, PEnv.erase_tags, PEnv.erase_ecs, PEnv.erase_bits, scratchPtr_erase_isSome,
      qty_erase]
    rw [e]
    rfl

theorem volId_erase (x : String) : σ.erase.volId x = σ.volId x := by
  unfold PEnv.volId
  simp only [PEnv.erase_ids]
  rcases σ.ids x with _ | (_ | _ | _ | _) <;> rfl

theorem linitVOk_erase {t : CType} {i : Ast.Init} : linitVOk dm σ.erase t i = linitVOk dm σ t i := by
  cases i with
  | expr e => rfl
  | list items b =>
    have e : lok dm σ.erase = lok dm σ := by funext t e; simp only [lok, linitOk_erase]
    simp only [linitVOk, PEnv.erase_tags, PEnv.erase_ecs, PEnv.erase_bits]
    rw [e]

theorem linitDOk_erase {x : String} {t : CType} {i : Ast.Init} :
    linitDOk dm σ.erase x t i = linitDOk dm σ x t i := by
  simp only [linitDOk, linitIOk_erase, linitVOk_erase, volId_erase]

/-- A declaration of an object with static storage duration does not
depend on where the objects in scope are, but for its own. -/
theorem lstatItem_erase (σ : PEnv) (d : Ast.Decl) :
    (lstatItem dm σ.erase d).map PEnv.erase = (lstatItem dm σ d).map PEnv.erase := by
  unfold lstatItem
  rw [lstatAl_sim σ.erase_sim d]
  rw [show σ.erase = σ.erase.withTy σ from rfl,
    lstatDecl_withTy _ _ _ _ σ.erase_sim.ids]
  rcases h : lstatDecl dm σ d with _ | ⟨σ1, x, t, c, i⟩
  · rfl
  · obtain ⟨d', h1, -⟩ := lstatDecl_some h
    have e := lstatTy_eq h1
    have e1 : σ.erase.withTy σ1 = σ1.erase := by rw [e]; rfl
    simp only [Option.map_some]
    rw [e1, PEnv.erase_tags, PEnv.erase_bits, PEnv.erase_ecsIn, ldeclOk_erase]
    show Option.map _ (match σ1.stats (Elab.statName x σ1.ntag) with | some p => _ | none => none) = _
    cases σ1.stats (Elab.statName x σ1.ntag) with
    | none => rfl
    | some p =>
      dsimp only
      have hli : (fun a => linitSOk dm (σ1.erase.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) a) =
          fun a => linitSOk dm (σ1.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) a := by
        funext a
        rw [← linitSOk_erase (σ := σ1.erase.nextStat.bind x (.obj t c p)),
          ← linitSOk_erase (σ := σ1.nextStat.bind x (.obj t c p)),
          show σ1.erase.nextStat = σ1.nextStat.erase from rfl, PEnv.erase_bindD, PEnv.erase_bindD,
          PEnv.erase_erase]
      rw [show i.all (linitSOk dm (σ1.erase.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) =
        i.all (linitSOk dm (σ1.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) from
          congrArg (Option.all · i) hli]
      split
      · simp only [Option.map_some]
        rw [show σ1.erase.nextStat = σ1.nextStat.erase from rfl, PEnv.erase_bindD, PEnv.erase_bindD,
          PEnv.erase_erase]
      · rfl

/-- Nor does a declaration of an object with `extern`. -/
theorem lextItem_erase (σ : PEnv) (d : Ast.Decl) :
    (lextItem dm σ.erase d).map PEnv.erase = (lextItem dm σ d).map PEnv.erase := by
  unfold lextItem
  rw [lextDecl_sim σ.erase_sim d]
  rcases lextDecl dm σ d with _ | ⟨x, t, c⟩
  · rfl
  · dsimp only
    rw [show σ.erase.file x = (σ.file x).map fun r => (r.1, r.2.1, default) from rfl]
    rcases σ.file x with _ | ⟨t', c', p⟩
    · rfl
    · have hl : ldeclOk dm σ.erase x t = ldeclOk dm σ x t := ldeclOk_erase ..
      by_cases hk : (t' == t && c' == c && ldeclOk dm σ x t && !Elab.dotted x) = true
      · have hk' : (t' == t && c' == c && ldeclOk dm σ.erase x t && !Elab.dotted x) = true := by rw [hl]; exact hk
        simp only [Option.map_some, ite_eq_left hk, ite_eq_left hk']
        rw [PEnv.erase_bind_erase, PEnv.erase_bind_obj σ x t c p]
      · have hk' : ¬(t' == t && c' == c && ldeclOk dm σ.erase x t && !Elab.dotted x) = true := by rw [hl]; exact hk
        simp only [Option.map_some, ite_eq_right hk, ite_eq_right hk', Option.map_none]

theorem lswOk_erase (c : Ast.Expr) (b : Ast.Stmt) : lswOk dm σ.erase c b = lswOk dm σ c b := by
  have hl : ∀ k, swLabels dm k σ.erase b = swLabels dm k σ b := fun k => swLabels_sim dm k σ.erase_sim b
  simp only [lswOk, swKind, qty_erase, hl]

mutual
/-- Whether a statement is of the fragment does not depend on where
objects are. -/
theorem lstmtOk_erase : ∀ (σ : PEnv) (st : Ast.Stmt), lstmtOk dm σ.erase st = lstmtOk dm σ st
  | σ, .expr none | σ, .break | σ, .continue | σ, .goto _ | σ, .return none => by simp [lstmtOk]
  | σ, .expr (some e) => by simp [lstmtOk, peffOk_erase]
  | σ, .return (some e) => by simp [lstmtOk, retOk, qty_erase, nullConst_erase, voidNull_erase]
  | σ, .ifThen c t => by simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ t]
  | σ, .ifElse c t e => by
    simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ t, tagsS_erase, lstmtOk_erase (tagsS dm σ t) e]
  | σ, .while c b => by simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ b]
  | σ, .doWhile b c => by simp [lstmtOk, pcondOk, qty_erase, tagsS_erase, lstmtOk_erase σ b]
  | σ, .for i c st b => by
    simp [lstmtOk, pcondOk_erase, peffOk_erase, lstmtOk_erase σ b]
  | σ, .compound items => by
    simp only [lstmtOk]; rw [PEnv.erase_enter, litemsOk_erase σ.enter items]
  | σ, .labeled _ b => by simp [lstmtOk, lstmtOk_erase σ b]
  | σ, .default b => by simp [lstmtOk, lstmtOk_erase σ b]
  | σ, .case e b => by simp [lstmtOk, lstmtOk_erase σ b]
  | σ, .switch c b => by simp [lstmtOk, swKind, qty_erase, lstmtOk_erase σ b, lswOk_erase]
  | σ, .forDecl d c st b => by
    simp only [lstmtOk, PEnv.erase_stags, lsizeT_erase, PEnv.erase_tds]
    rw [PEnv.erase_enter]
    split
    · rename_i x t k h
      rw [ldeclOk_erase, PEnv.erase_tags, ← pcondOk_erase (σ := σ.enter.erase.bind x (.obj t k default)),
        ← peffOk_erase (σ := σ.enter.erase.bind x (.obj t k default)),
        ← lstmtOk_erase (σ.enter.erase.bind x (.obj t k default)) b, PEnv.erase_bind_erase,
        pcondOk_erase, peffOk_erase, lstmtOk_erase (σ.enter.bind x (.obj t k default)) b]
    · rename_i x t k e h
      have e1 : ∀ t' : CType, (σ.enter.erase.bind x (.obj t' k default)).erase =
          (σ.enter.bind x (.obj t' k default)).erase := fun t' => PEnv.erase_bind_erase σ.enter x t' k
      rw [PEnv.erase_tags, PEnv.erase_bits, PEnv.erase_ecsIn, ldeclOk_erase,
        ← pcondOk_erase (σ := σ.enter.erase.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) k default)),
        ← peffOk_erase (σ := σ.enter.erase.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) k default)),
        ← linitDOk_erase (σ := σ.enter.erase.bind x (.obj t k default)),
        ← lstmtOk_erase (σ.enter.erase.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) k default)) b, e1, e1,
        pcondOk_erase, peffOk_erase, linitDOk_erase,
        lstmtOk_erase (σ.enter.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) k default)) b]
    · rfl

theorem litemsOk_erase : ∀ (σ : PEnv) (items : List Ast.BlockItem),
    litemsOk dm σ.erase items = litemsOk dm σ items
  | σ, [] => rfl
  | σ, .stmt _ s :: rest => by
    simp [litemsOk, lstmtOk_erase σ s, tagsS_erase, litemsOk_erase (tagsS dm σ s) rest]
  | σ, .decl _ d :: rest => by
    simp only [litemsOk, PEnv.erase_stags, lsizeT_erase, PEnv.erase_tds]
    split
    · rename_i x t c h
      rw [ldeclOk_erase, PEnv.erase_tags, ← litemsOk_erase (σ.erase.bind x (.obj t c default)) rest,
        PEnv.erase_bind_erase, litemsOk_erase (σ.bind x (.obj t c default)) rest]
    · rename_i x t c e h
      rw [PEnv.erase_tags, PEnv.erase_bits, PEnv.erase_ecsIn, ldeclOk_erase,
        ← litemsOk_erase (σ.erase.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) c default)) rest,
        PEnv.erase_bind_erase,
        litemsOk_erase (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) c default)) rest,
        ← linitDOk_erase (σ := σ.erase.bind x (.obj t c default)), PEnv.erase_bind_erase,
        linitDOk_erase]
    · rename_i hn
      rw [ltagItem_erase]
      rcases ltagItem dm σ d with _ | ⟨σ1, _ | ⟨x, t, c, _ | e⟩⟩
      · have e := lenumDecl_erase (dm := dm) σ σ.erase d (PEnv.erase_erase σ)
        have e' := ltdefDecl_erase (dm := dm) σ σ.erase d (PEnv.erase_erase σ)
        simp only [Option.map_none]
        rcases h1 : lenumDecl dm σ.erase d with _ | σ1' <;>
          rcases h2 : lenumDecl dm σ d with _ | σ1 <;> simp only [h1, h2, Option.map_none,
            Option.map_some, reduceCtorEq, Option.some.injEq] at e ⊢
        · rcases h3 : ltdefDecl dm σ.erase d with _ | σ2' <;>
            rcases h4 : ltdefDecl dm σ d with _ | σ2 <;> simp only [h3, h4, Option.map_none,
              Option.map_some, reduceCtorEq, Option.some.injEq] at e' ⊢
          · have e2 := lstatItem_erase (dm := dm) σ d
            rcases h5 : lstatItem dm σ.erase d with _ | σ3' <;>
              rcases h6 : lstatItem dm σ d with _ | σ3 <;> simp only [h5, h6, Option.map_none,
                Option.map_some, reduceCtorEq, Option.some.injEq] at e2 ⊢
            · have e3 := lextItem_erase (dm := dm) σ d
              rcases h7 : lextItem dm σ.erase d with _ | σ4' <;>
                rcases h8 : lextItem dm σ d with _ | σ4 <;> simp only [h7, h8, Option.map_none,
                  Option.map_some, reduceCtorEq, Option.some.injEq] at e3 ⊢
              · rw [lassertOk_sim σ.erase_sim, litemsOk_erase σ rest]
              · rw [← litemsOk_erase σ4' rest, e3, litemsOk_erase σ4 rest]
            rw [← litemsOk_erase σ3' rest, e2, litemsOk_erase σ3 rest]
          · rw [← litemsOk_erase σ2' rest, e', litemsOk_erase σ2 rest]
        · rw [← litemsOk_erase σ1' rest, e, litemsOk_erase σ1 rest]
      · exact litemsOk_erase σ1 rest
      · simp only [Option.map_some]
        rw [ldeclOk_erase, PEnv.erase_tags, ← litemsOk_erase (σ1.erase.bind x (.obj t c default)) rest,
          PEnv.erase_bind_erase, litemsOk_erase (σ1.bind x (.obj t c default)) rest]
      · simp only [Option.map_some]
        rw [PEnv.erase_tags, PEnv.erase_bits, PEnv.erase_ecsIn, ldeclOk_erase,
          ← litemsOk_erase (σ1.erase.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some e)) c default)) rest,
          PEnv.erase_bind_erase,
          litemsOk_erase (σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some e)) c default)) rest,
          ← linitDOk_erase (σ := σ1.erase.bind x (.obj t c default)), PEnv.erase_bind_erase,
          linitDOk_erase]
end

/-- A declaration of block items of the fragment that declares an
object. -/
theorem litemsOk_decl {l : Nat} {d : Ast.Decl} {rest : List Ast.BlockItem}
    (h : litemsOk dm σ (.decl l d :: rest) = true) (hd0 : (ldecl (lsizeT dm σ) σ.stags σ.tds d).isSome = true) :
    ∃ x t c i, ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, i) ∧ ldeclOk dm σ x (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) = true ∧
      litemsOk dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default)) rest = true := by
  simp only [litemsOk] at h
  split at h
  · rename_i x t c hd
    simp only [Bool.and_eq_true] at h
    exact ⟨x, t, c, none, hd, h.1.1, h.2⟩
  · rename_i x t c e hd
    simp only [Bool.and_eq_true] at h
    exact ⟨x, t, c, _, hd, h.1.1, h.2⟩
  · rename_i hn
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hd0
    obtain ⟨x, t, c, i⟩ := r
    cases i <;> simp_all

/-- A `for` statement with a declaration is of the fragment as the block
it is equivalent to is, where the declaration declares an object
(§6.8.5p3, §6.8.5.3p1). -/
theorem lstmtOk_forDecl {d : Ast.Decl} {c st : Option Ast.Expr} {b : Ast.Stmt}
    (h : lstmtOk dm σ (.forDecl d c st b) = true) :
    (ldecl (lsizeT dm σ) σ.stags σ.tds d).isSome = true ∧ litemsOk dm σ.enter (forBlock d c st b) = true := by
  simp only [lstmtOk] at h
  simp only [forBlock, litemsOk]
  split at h
  · rename_i hd
    refine ⟨by simp [hd], ?_⟩
    rw [show σ.enter.stags = σ.stags from rfl, lsizeT_enter, PEnv.enter_tds, hd]
    simpa [litemsOk, lstmtOk, show σ.enter.bits = σ.bits from rfl] using h
  · rename_i hd
    refine ⟨by simp [hd], ?_⟩
    rw [show σ.enter.stags = σ.stags from rfl, lsizeT_enter, PEnv.enter_tds, hd]
    simpa [litemsOk, lstmtOk, show σ.enter.bits = σ.bits from rfl] using h
  · cases h

/-- The block items after a declaration are of the fragment wherever
its object is. -/
theorem litemsOk_bind {x : String} {t : CType} {c : Qual} (p : Pointer)
    {items : List Ast.BlockItem} :
    litemsOk dm (σ.bind x (.obj t c p)) items = litemsOk dm (σ.bind x (.obj t c default)) items := by
  rw [← litemsOk_erase, PEnv.erase_bind_obj, litemsOk_erase]

/-- An object with an expression as initializer of the fragment has a
scalar type or a structure or union type. -/
theorem linitOk_cases {t : CType} {e : Ast.Expr} (h : linitOk dm σ t e = true) :
    scalarTy t = true ∨ ∃ k tag, t = .composite k tag := by
  unfold linitOk at h
  split at h
  · rename_i cl hq
    split at h
    all_goals first
      | exact .inl rfl
      | exact .inr ⟨_, _, rfl⟩
      | exact .inl h
      | cases h
  · cases h

/-- The initializer of a declaration is of the fragment wherever its
object is. -/
theorem linitOk_bind {x : String} {t t' : CType} {c : Qual} (p : Pointer) {e : Ast.Expr} :
    linitOk dm (σ.bind x (.obj t c p)) t' e = linitOk dm (σ.bind x (.obj t c default)) t' e := by
  rw [← linitOk_erase, PEnv.erase_bind_obj, linitOk_erase]

theorem linitIOk_bind {x : String} {t t' : CType} {c : Qual} (p : Pointer) {i : Ast.Init} :
    linitIOk dm (σ.bind x (.obj t c p)) t' i = linitIOk dm (σ.bind x (.obj t c default)) t' i := by
  rw [← linitIOk_erase, PEnv.erase_bind_obj, linitIOk_erase]

theorem linitVOk_bind {x : String} {t t' : CType} {c : Qual} (p : Pointer) {i : Ast.Init} :
    linitVOk dm (σ.bind x (.obj t c p)) t' i = linitVOk dm (σ.bind x (.obj t c default)) t' i := by
  rw [← linitVOk_erase, PEnv.erase_bind_obj, linitVOk_erase]


/-! ## Blocks with objects -/

open safecc.C.Interp

variable {ctx : Ctx Stmt} {env : C.Env}

/-- The core environment after the objects `D` of a block are allocated
at `ps`, as the core interpreter makes it. -/
def benv (D : List (Ident × CType)) (ps : List Pointer) (env : C.Env) : C.Env :=
  (D.zip ps).foldl (fun e dp => (dp.1.1, dp.2) :: e) env

/-- The allocations of the core interpreter `ids` are the objects at
`ps`: their lifetimes end as those of `ps`. -/
def KillsAs (ids : List AllocId) (ps : List Pointer) : Prop :=
  ∀ m, ids.foldl Mem.kill m = lkillM ps m

/-- A step of `allocObjects`. -/
def allocStep (ctx : Ctx Stmt) : C.Env × List AllocId → Ident × CType → Act (C.Env × List AllocId) :=
  fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    let (id, base) ← allocObject s a (freshBytes t s)
    return ((x, ⟨.alloc id, base⟩) :: env, id :: ids)

theorem allocObjects_eq (D : List (Ident × CType)) :
    allocObjects ctx env D = D.foldlM (allocStep ctx) (env, []) := rfl

theorem sizeAlignOf_eq (hcd : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) {t : CType} {sz a : Nat}
    (h : sizeAlign dm σ.tags t = some (sz, a)) (m : Mem) :
    sizeAlignOf ctx t m = .ok ((sz, a), m) := by
  simp [sizeAlignOf, hcd, sizeAlign_ext hct t h, pure, StateT.pure, Except.pure]

/-- Allocating the objects of a block, as the core interpreter does, is
allocating them as the semantics does (§6.2.4p6). -/
theorem allocFold_some (hcd : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) :
    ∀ (D : List (Ident × CType)) (env0 : C.Env) (ids0 : List AllocId) (m m1 : Mem)
      (ps : List Pointer), lalloc dm σ.tags m (D.map (·.2)) = some (m1, ps) →
    ∃ ids, D.foldlM (allocStep ctx) (env0, ids0) m = .ok ((benv D ps env0, ids ++ ids0), m1) ∧
      KillsAs ids ps ∧ ps.length = D.length
  | [], env0, ids0, m, m1, ps, h => by
    simp only [List.map_nil, lalloc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, fun _ => rfl, rfl⟩
  | (x, t) :: D, env0, ids0, m, m1, ps, h => by
    simp only [List.map_cons, lalloc] at h
    rcases hs : sizeAlign dm σ.tags t with _ | ⟨sz, a⟩ <;> rw [hs] at h
    · cases h
    dsimp only at h
    rcases ha : m.alloc .object sz a false (freshBytes t sz) with _ | ⟨m', id⟩ <;> rw [ha] at h
    · cases h
    dsimp only at h
    rcases hr : lalloc dm σ.tags m' (D.map (·.2)) with _ | ⟨m2, ps'⟩ <;> rw [hr] at h
    · cases h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ids, h1, h2, h3⟩ := allocFold_some hcd hct D ((x, ⟨.alloc id, m'.allocs[id]!.base⟩) :: env0)
      (id :: ids0) m' m2 ps' hr
    refine ⟨ids ++ [id], ?_, fun m0 => ?_, by simp [h3]⟩
    · rw [List.foldlM_cons]
      simp only [allocStep, bind, StateT.bind, Except.bind, sizeAlignOf_eq hcd hct hs]
      simp only [allocObject, ha, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, Except.pure]
      rw [h1]
      simp [benv]
    · rw [List.foldl_append, h2]
      rfl

/-- The core environment `env` has the objects `D` of a block at `ps`. -/
def Pend (env : C.Env) : List (Ident × CType) → List Pointer → Prop
  | [], [] => True
  | d :: D, p :: ps => env.lookup d.1 = some p ∧ Pend env D ps
  | _, _ => False

theorem benv_old {c : Ident} : ∀ (D : List (Ident × CType)) (ps : List Pointer) (env : C.Env),
    c ∉ D.map (·.1) → (benv D ps env).lookup c = env.lookup c
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: D, p :: ps, env, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (benv D ps ((d.1, p) :: env)).lookup c = _
    rw [benv_old D ps _ h.2]
    simp [List.lookup, beq_eq_false_iff_ne.2 h.1]

theorem benv_new : ∀ (D : List (Ident × CType)) (ps : List Pointer) (env : C.Env),
    (D.map (·.1)).Nodup → ps.length = D.length → Pend (benv D ps env) D ps
  | [], [], _, _, _ => trivial
  | d :: D, p :: ps, env, hn, hl => by
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨?_, benv_new D ps _ hn.2 (by simpa using hl)⟩
    show (benv D ps ((d.1, p) :: env)).lookup d.1 = _
    rw [benv_old D ps _ hn.1]
    simp [List.lookup]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

/-- Ending a lifetime keeps the functions where they are: it changes only
whether an allocation is live. -/
theorem FunsAt.kill {m : Mem} (hm : FunsAt ctx m) (id : AllocId) : FunsAt ctx (m.kill id) := by
  refine hm.keep (fun i a ha => ?_) (fun i a' ha' hl => ?_)
  · simp only [Mem.kill, List.getElem?_modify, ha]
    exact ⟨_, rfl, by split <;> rfl, by split <;> rfl⟩
  · have := (List.getElem?_eq_some_iff.1 ha').1
    simp only [Mem.kill, List.length_modify] at this
    omega

theorem Small.kill {m : Mem} (hm : Small dm ctx m) (id : AllocId) : Small dm ctx (m.kill id) := by
  refine ⟨?_, hm.2.1.kill id, ?_, hm.2.2.2.of rfl fun a ha => ?_⟩
  rotate_left 2
  · simp only [Mem.kill] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp only [List.getElem_modify]
    have hi' : i < m.allocs.length := by simpa using hi
    exact ⟨_, List.getElem_mem hi', by split <;> rfl, by split <;> rfl⟩
  rotate_left
  · intro a ha
    simp only [Mem.kill] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp only [List.getElem_modify]
    have hi' : i < m.allocs.length := by simpa using hi
    have := hm.2.2.1 _ (List.getElem_mem hi')
    split <;> simpa using this
  intro a ha
  simp only [Mem.kill] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  simp only [List.getElem_modify]
  have hi' : i < m.allocs.length := by simpa using hi
  have := hm.1 _ (List.getElem_mem hi')
  split <;> simpa using this

theorem Small.killAll {m : Mem} (hm : Small dm ctx m) : ∀ ps : List Pointer, Small dm ctx (lkillM ps m)
  | [] => hm
  | p :: ps => by
    show Small dm ctx (match p.prov with
      | .alloc id => (lkillM ps m).kill id
      | .empty => lkillM ps m)
    cases p.prov with
    | alloc id => exact (Small.killAll hm ps).kill id
    | empty => exact Small.killAll hm ps

/-- An allocation keeps the functions where they are: it appends. -/
theorem FunsAt.alloc {m m' : Mem} {sz a : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (hm : FunsAt ctx m) (h : m.alloc .object sz a ro init = some (m', id)) :
    FunsAt ctx m' := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine hm.keep (fun i b hb => ⟨b, ?_, rfl, rfl⟩) (fun i a' ha' hl => ?_)
    · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1).trans hb
    · rw [List.getElem?_append_right hl, List.getElem?_singleton] at ha'
      split at ha'
      · cases ha'; rfl
      · cases ha'
  · cases h

theorem Small.alloc {m m' : Mem} {sz a : Nat} {init : List MemByte} {id : AllocId} (hm : Small dm ctx m)
    (hs : 0 < sz) (hb : (sz : Int) ≤ dm.maxValue (pdKind dm))
    (h : m.alloc .object sz a false init = some (m', id)) : Small dm ctx m' := by
  refine ⟨?_, hm.2.1.alloc h, Mem.alloc_wf hm.2.2.1 h, hm.2.2.2.alloc h⟩
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro b hb'
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · exact hm.1 b hb'
    · simp only
      rw [Nat.max_eq_left hs]
      exact hb
  · cases h

theorem Small.ofLalloc {E : TypeEnv} :
    ∀ (ts : List CType) {m m1 : Mem} {ps : List Pointer}, Small dm ctx m →
    (∀ t ∈ ts, ∀ sz a, sizeAlign dm E t = some (sz, a) → 0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm)) →
    lalloc dm E m ts = some (m1, ps) → Small dm ctx m1
  | [], _, _, _, hm, _, h => by
    simp only [lalloc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact hm
  | t :: ts, m, m1, ps, hm, hb, h => by
    simp only [lalloc] at h
    rcases hs : sizeAlign dm E t with _ | ⟨sz, a⟩ <;> rw [hs] at h
    · cases h
    dsimp only at h
    rcases ha : m.alloc .object sz a false (freshBytes t sz) with _ | ⟨m', id⟩ <;> rw [ha] at h
    · cases h
    dsimp only at h
    rcases hr : lalloc dm E m' ts with _ | ⟨m2, ps'⟩ <;> rw [hr] at h
    · cases h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨h1, h2⟩ := hb t (List.mem_cons_self ..) sz a hs
    exact Small.ofLalloc ts (hm.alloc h1 h2 ha) (fun t' ht' => hb t' (List.mem_cons_of_mem _ ht')) hr

/-- A block with objects runs as the core interpreter allocates them,
runs its body and ends their lifetimes (§6.2.4p6). -/
theorem exec_block (f : Nat) (D : List (Ident × CType)) (body : Stmt) (t : Option Label) (m : Mem) :
    execStmt ctx env (f + 1) (.block D body) t m =
      match allocObjects ctx env D m with
      | .error e => .error e.toStop
      | .ok ((env', ids), m1) =>
        match execStmt ctx env' f body t m1 with
        | .error e => .error e
        | .ok (o, m2) => .ok (o, ids.foldl Mem.kill m2) := by
  rw [execStmt]
  simp only [bind, StateT.bind, act]
  rcases h1 : allocObjects ctx env D m with e | ⟨⟨env', ids⟩, m1⟩
  · simp only [Except.bind]
  · rcases h2 : execStmt ctx env' f body t m1 with e | ⟨o, m2⟩
    · simp only [h2, Except.bind]
    · simp only [h2, Except.bind, killAll, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.pure, StateT.pure]
      cases o <;> rfl

/-- A declaration without an initializer makes its object indeterminate
(§6.2.4p6). -/
theorem exec_uninit (hcd : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) {f : Nat} {c : Ident} {t : CType}
    {p : Pointer} {m : Mem} {sz a : Nat} (hp : (env.lookup c <|> ctx.globals.lookup c) = some p)
    (hs : sizeAlign dm σ.tags t = some (sz, a)) :
    execStmt ctx env (f + 1) (.uninit c t) none m =
      match lundef dm σ.tags m p t with
      | .ok m' => .ok (.normal, m')
      | .error u => .error (.ub u) := by
  rw [execStmt]
  simp only [bind, StateT.bind, act, uninitVar, lookupVar, hp, uninitAt, sizeAlignOf, hcd,
    sizeAlign_ext hct t hs, hs, lundef, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, set,
    MonadStateOf.set, StateT.set]
  rcases h : m.storeBytes p (staleBytes t sz) a with u | m' <;>
    simp [h, Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.pure, pure,
      Except.pure, bind, Except.bind] <;> rfl

end safecc.Front.Sem
