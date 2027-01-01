-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPtr

/-!
# The elaborator on calls

What the elaborator gives for a call of a function that an identifier
designates (§6.5.2.2): with a prototype, and with arguments that the psABI
passes in registers (no more than eight), those after the named ones of a
function that takes a variable number of them as one (`callForm_eq`), it
elaborates the arguments in order, each converted to the type of its
parameter as if by assignment (§6.5.2.2p7; `ArgsOf`, `elabArgs_ok`), and
gives the core call of the address of the function (`elabExpr_call`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

/-- The arguments `args` of a call as the elaborator gives them for the
parameters `ps`, the first numbered `i`: each argument, elaborated with
less fuel than `N`, its value, then that converted to the type of its
parameter (§6.5.2.2p7). -/
def ArgsOf (N : Nat) (o : Bool) :
    List Ast.Expr → List CType → Nat → Elab.St → List (CType × Expr) → Elab.St → Prop
  | [], [], _, s, es, s' => es = [] ∧ s' = s
  | a :: as, p :: ps, i, s, es, s' => ∃ n < N, ∃ v0 s1 v s2 e s3 es',
    elabExpr n a s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
    convertArg o p v a s!"argument {i}" s2 = .ok (e, s3) ∧ es = e :: es' ∧
      ArgsOf N o as ps (i + 1) s3 es' s'
  | _, _, _, _, _, _ => False

theorem elabArgs_ok {N : Nat} {o : Bool} : ∀ (args : List Ast.Expr) (ps : List CType) (n i : Nat)
    (s s' : Elab.St) (es : List (CType × Expr)), n ≤ N → elabArgs n o args ps i s = .ok (es, s') →
    ArgsOf N o args ps i s es s'
  | _, _, 0, i, s, s', es, _, h => by rw [elabArgs] at h; exact absurd h err_ok
  | [], [], n + 1, i, s, s', es, _, h => by
    rw [elabArgs] at h <;> try (intro h; cases h)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | a :: as, p :: ps, n + 1, i, s, s', es, hn, h => by
    rw [elabArgs] at h
    simp only [bind, StateT.bind, Except.bind] at h
    obtain ⟨⟨v0, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨v, s2⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨e, s3⟩, h3, h⟩ := bind_ok.1 h
    obtain ⟨⟨es', s4⟩, h4, h⟩ := bind_ok.1 h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n, by omega, v0, s1, v, s2, e, s3, es', h1, h2, h3, rfl,
      elabArgs_ok as ps n (i + 1) s3 _ es' (by omega) h4⟩
  | [], _ :: _, n + 1, _, _, _, _, _, h => by
    unfold elabArgs at h; exact absurd h err_ok
  | _ :: _, [], n + 1, _, _, _, _, _, h => by
    unfold elabArgs at h; exact absurd h err_ok

/-- One core argument for each argument. -/
theorem ArgsOf.length {N : Nat} {o : Bool} : ∀ {args : List Ast.Expr} {ps : List CType} {i : Nat}
    {s s' : Elab.St} {es : List (CType × Expr)}, ArgsOf N o args ps i s es s' → es.length = ps.length
  | [], [], _, _, _, _, h => by rw [h.1]; rfl
  | _ :: _, _ :: _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩ := h
    simp [h.length]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp [ArgsOf] at h

/-- A call that passes one argument for each parameter, and the arguments
after the named ones as one, where the function has a parameter for them
and only there, is elaborated as it is (`Elab.callForm`). -/
theorem callForm_eq : ∀ {as : List Ast.Expr} {ps : List CType},
    as.length = ps.length → ps.length ≤ 8 →
    (∀ a t, as.getLast? = some a → ps.getLast? = some t → (isTrailing a = true ↔ t = argsTy)) →
    callForm as ps false = (as, ps, false) := by
  intro as ps hl h8 h
  rcases ha : as.getLast? with _ | a
  · obtain rfl := List.getLast?_eq_none_iff.1 ha
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    simp [callForm, flatArgs]
  · rcases hp : ps.getLast? with _ | t
    · obtain rfl := List.getLast?_eq_none_iff.1 hp
      obtain rfl : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      cases ha
    have := h a t ha hp
    by_cases ht : t = argsTy
    · have h1 : endsTrailing as = true := by
        have := this.2 ht
        unfold endsTrailing
        rw [ha]
        cases a <;> first | rfl | cases this
      simp [callForm, hp, ht, h1, hl, h8]
    · have h1 : flatArgs as = as := by
        have : isTrailing a = false := by
          cases e : isTrailing a with
          | false => rfl
          | true => exact absurd (this.1 e) ht
        unfold flatArgs
        rw [ha]
        cases a <;> first | rfl | cases this
      simp [callForm, hp, ht, h1]

/-- A call of a function with a prototype, or of one without a prototype and without parameters (§6.5.2.2p6), whose
arguments the psABI passes in registers, those after the named ones as one
(`callForm`): the elaborator elaborates its arguments in order (`ArgsOf`) and gives the core call of the function
(§6.5.2.2p1, p7). -/
theorem elabExpr_call {n : Nat} {f : String} {args : List Ast.Expr} {core : Ident} {r : CType}
    {ps : List CType} {w : Bool} {s s' : Elab.St} {v : EV}
    (hx : s.ids.findSome? (·.lookup f) = some (.func core (.function r ps w))) (hw : w = true → ps = [])
    (hr : reserved f = false) (hg : s.guard = false) (hlen : args.length = ps.length)
    (h8 : ps.length ≤ 8) (hcf : callForm args ps false = (args, ps, false))
    {g : Ast.Expr} (hf : (Ast.oldFn g).2 = .ident f) (he : elabExpr (n + 2) (.call g args) s = .ok (v, s')) :
    ∃ named, ArgsOf (n + 2) (Ast.oldFn g).1 args ps 1 { s with refs := core :: s.refs } named s' ∧
      v = { e := .call (coreFunType r (if (Ast.oldFn g).1 then named.map (·.1) else ps) false) (.funcAddr core)
              (named.map (·.2)), t := r } := by
  have hid : elabExpr (n + 1) (.ident f) s =
      .ok ({ e := .funcAddr core, t := .function r ps w, fn := true },
        { s with refs := core :: s.refs }) := by
    rw [elabExpr]
    split <;> rename_i h <;> try (cases h; done)
    · cases h; simp [reserved] at hr
    cases h
    simp only [lookupId, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, StateT.pure, Except.pure, hx, noteRef, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]
  have hrv : rval { e := .funcAddr core, t := .function r ps w, fn := true }
      { s with refs := core :: s.refs } =
      .ok ({ e := .funcAddr core, t := .pointer {} (.function r ps w) },
        { s with refs := core :: s.refs }) := by
    simp only [rval, ↓reduceIte, pure, StateT.pure, Except.pure]
  have ht : List.take ps.length args = args := List.take_of_length_le (by omega)
  have hl : ¬ args.length < ps.length := by omega
  have hl' : ¬ args.length > ps.length := by omega
  have hb : hasBlock ps false = false := by simp [hasBlock]; omega
  rw [elabExpr] at he
  el_simp at he
  rw [hf, hid] at he
  dsimp only at he
  rw [hrv] at he
  dsimp only at he
  cases w with
  | true =>
    obtain rfl := hw rfl
    obtain rfl : args = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    have hcf : callForm [] [] true = ([], [], true) := rfl
    have hb : hasBlock [] false = false := rfl
    generalize hs1 : { s with refs := core :: s.refs } = s1 at he ⊢
    have hg1 : s1.guard = false := by rw [← hs1]; exact hg
    have ha : elabArgs (n + 1) (Ast.oldFn g).1 [] [] 1 s1 = .ok ([], s1) := by
      rw [elabArgs]
      · rfl
      · intro h; cases h
    have ht' : elabTrailing (n + 1) [] s1 = .ok ([], s1) := by
      rw [elabTrailing]
      · rfl
      · intro h; cases h
    simp only [hcf, List.take_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at he
    simp only [StateT.bind, StateT.get, StateT.pure, pure, Except.pure, hg1, ha, ht', hb, List.isEmpty_nil,
      List.drop_nil, List.map_nil, ite_self, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨[], elabArgs_ok (N := n + 2) [] [] (n + 1) 1 s1 s1 [] (by omega) ha, by simp⟩
  | false =>
  simp only [hcf, hl, ↓reduceIte, ht] at he
  generalize hs1 : { s with refs := core :: s.refs } = s1 at he ⊢
  have hg1 : s1.guard = false := by rw [← hs1]; exact hg
  simp only [StateT.bind, StateT.get, StateT.pure, pure, Except.pure, hg1, hl', decide_false,
    Bool.false_and, Bool.and_false, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, bind,
    Except.bind] at he
  obtain ⟨⟨named, s2⟩, h1, he⟩ := bind_ok.1 he
  have hA := elabArgs_ok (N := n + 2) args ps (n + 1) 1 s1 s2 named (by omega) h1
  have hln : (if (Ast.oldFn g).1 then named.map (·.1) else ps).length = ps.length := by
    split
    · simp [hA.length]
    · rfl
  have hb' : hasBlock (if (Ast.oldFn g).1 then named.map (·.1) else ps) false = false := by
    simp only [hasBlock, hln] at hb ⊢; exact hb
  have hl2 : ¬ args.length > (if (Ast.oldFn g).1 then named.map (·.1) else ps).length := by rw [hln]; exact hl'
  simp only [hb', hl2, decide_false, Bool.and_false, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨named, hA, rfl⟩

/-- A call without arguments through a value of the type of a pointer to a function without a prototype (§6.5.2.2p6): the
core call has the type of a function without parameters. -/
theorem elabExpr_callP0 {n : Nat} {f : Ast.Expr} {pq : Quals} {r : CType} {s s1 s2 s' : Elab.St} {v0 fv v : EV}
    (h0 : elabExpr (n + 1) f s = .ok (v0, s1)) (hr : rval v0 s1 = .ok (fv, s2))
    (ht : fv.t = .pointer pq (.function r [] true))
    (hg : s2.guard = false) (hf : Ast.oldFn f = (false, f))
    (he : elabExpr (n + 2) (.call f []) s = .ok (v, s')) :
    s' = s2 ∧ v = { e := .call (coreFunType r [] false) fv.e [], t := r } := by
  have hcf : callForm [] [] true = ([], [], true) := rfl
  have hb : hasBlock [] false = false := rfl
  have ha : elabArgs (n + 1) false [] [] 1 s2 = .ok ([], s2) := by
    rw [elabArgs]
    · rfl
    · intro h; cases h
  have ht' : elabTrailing (n + 1) [] s2 = .ok ([], s2) := by
    rw [elabTrailing]
    · rfl
    · intro h; cases h
  rw [elabExpr] at he
  el_simp at he
  rw [hf] at he
  dsimp only at he
  rw [h0] at he
  dsimp only at he
  rw [hr] at he
  dsimp only at he
  rw [ht] at he
  dsimp only at he
  simp only [hcf, List.take_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at he
  cases hfe : fv.e <;> simp only [hfe] at he <;>
  · simp only [StateT.bind, StateT.get, StateT.pure, pure, Except.pure, hg, ha, ht', hb, List.isEmpty_nil, List.drop_nil,
      List.map_nil, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩

/-- A call with arguments through a value of the type of a pointer to a function without a prototype (§6.5.2.2p6): the
elaborator promotes all arguments (`elabTrailing`), and the core call has the type they give. -/
theorem elabExpr_callN {n : Nat} {f : Ast.Expr} {args : List Ast.Expr} {pq : Quals} {r : CType}
    {s s1 s2 s' : Elab.St} {v0 fv v : EV}
    (h0 : elabExpr (n + 1) f s = .ok (v0, s1)) (hr : rval v0 s1 = .ok (fv, s2))
    (ht : fv.t = .pointer pq (.function r [] true))
    (hg : s2.guard = false) (hcf : callForm args [] true = (args, [], true)) (hf : Ast.oldFn f = (false, f))
    (he : elabExpr (n + 2) (.call f args) s = .ok (v, s')) :
    ∃ extra s3, elabTrailing (n + 1) args s2 = .ok (extra, s3) ∧ ((extra.map (·.1)).length ≤ 8 → s' = s3 ∧
      v = { e := .call (coreFunType r (extra.map (·.1)) false) fv.e (extra.map (·.2)), t := r }) := by
  have ha : elabArgs (n + 1) false [] [] 1 s2 = .ok ([], s2) := by
    rw [elabArgs]
    · rfl
    · intro h; cases h
  rw [elabExpr] at he
  el_simp at he
  rw [hf] at he
  dsimp only at he
  rw [h0] at he
  dsimp only at he
  rw [hr] at he
  dsimp only at he
  rw [ht] at he
  dsimp only at he
  simp only [hcf, List.take_zero, List.length_nil, Nat.not_lt_zero, ↓reduceIte] at he
  cases hfe : fv.e <;> simp only [hfe] at he <;>
  · simp only [StateT.bind, StateT.get, StateT.pure, pure, Except.pure, hg, ha, List.isEmpty_nil, List.drop_zero,
      List.map_nil, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind] at he
    obtain ⟨⟨extra, s3⟩, h1, he⟩ := bind_ok.1 he
    refine ⟨extra, s3, h1, fun h8 => ?_⟩
    have hb : hasBlock (extra.map (·.1)) false = false := by simp [hasBlock]; simpa using h8
    simp only [hb, Bool.not_false, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
    exact ⟨he.2.symm, he.1.symm⟩

/-- A call through a value of a pointer-to-function type, of a function
with a prototype, whose arguments the psABI passes in registers, those after
the named ones as one (`callForm`): the elaborator elaborates the callee `f`, converts it to its
value (§6.3.2.1p2), elaborates the arguments in order (`ArgsOf`) and
gives the core call of that value (§6.5.2.2p1, p7). -/
theorem elabExpr_callP {n : Nat} {f : Ast.Expr} {args : List Ast.Expr} {pq : Quals} {r : CType}
    {ps : List CType} {s s1 s2 s' : Elab.St} {v0 fv v : EV}
    (h0 : elabExpr (n + 1) f s = .ok (v0, s1)) (hr : rval v0 s1 = .ok (fv, s2))
    (ht : fv.t = .pointer pq (.function r ps false))
    (hg : s2.guard = false) (hlen : args.length = ps.length) (h8 : ps.length ≤ 8)
    (hcf : callForm args ps false = (args, ps, false)) (hf : Ast.oldFn f = (false, f))
    (he : elabExpr (n + 2) (.call f args) s = .ok (v, s')) :
    ∃ named, ArgsOf (n + 2) false args ps 1 s2 named s' ∧
      v = { e := .call (coreFunType r ps false) fv.e (named.map (·.2)), t := r } := by
  have htk : List.take ps.length args = args := List.take_of_length_le (by omega)
  have hl : ¬ args.length < ps.length := by omega
  have hl' : ¬ args.length > ps.length := by omega
  have hb : hasBlock ps false = false := by simp [hasBlock]; omega
  rw [elabExpr] at he
  el_simp at he
  rw [hf] at he
  dsimp only at he
  rw [h0] at he
  dsimp only at he
  rw [hr] at he
  dsimp only at he
  rw [ht] at he
  dsimp only at he
  simp only [hcf, hl, ↓reduceIte, htk] at he
  cases hfe : fv.e <;> simp only [hfe] at he <;>
  · simp only [StateT.bind, StateT.get, StateT.pure, pure, Except.pure, hg, hl', decide_false,
      Bool.false_and, Bool.and_false, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hb, bind,
      Except.bind] at he
    obtain ⟨⟨named, s3⟩, h1, he⟩ := bind_ok.1 he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨named, elabArgs_ok args ps (n + 1) 1 s2 s3 named (by omega) h1, rfl⟩

end safecc.Front.Sem
