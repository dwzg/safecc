-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# More fuel gives the same result

The interpreter (`safecc.C.Interp`) counts its recursion with fuel. A
result it gives that is not running out of fuel does not change with
more fuel (`execStmt_mono` and the others): proved for all the
evaluation functions together, by induction on the fuel (`monoAll`).
Each function at fuel `n + 2` does what it does at `n + 1`, with its
recursive calls at `n + 1` instead of `n`; where those agree, so does
the whole (`stab_bind`).
-/

namespace safecc.C.Interp

/-- `c'` gives what `c` gives, wherever `c` does not run out of fuel. -/
def Stab {α : Type} (c c' : M α) : Prop :=
  ∀ m, c m ≠ .error .outOfFuel → c' m = c m

theorem stab_refl {α : Type} (c : M α) : Stab c c := fun _ _ => rfl

theorem stab_bind {α β : Type} {c c' : M α} {d d' : α → M β} (h : Stab c c')
    (hd : ∀ a, Stab (d a) (d' a)) : Stab (c >>= d) (c' >>= d') := by
  intro m hm
  show (do let (a, m') ← c' m; d' a m') = (do let (a, m') ← c m; d a m')
  have hm' : (do let (a, m') ← c m; d a m') ≠ .error .outOfFuel := hm
  cases hc : c m with
  | error e =>
    rw [hc] at hm'
    have : c m ≠ .error .outOfFuel := by rw [hc]; intro h; exact hm' (by cases h; rfl)
    rw [h m this, hc]; rfl
  | ok am =>
    obtain ⟨a, m1⟩ := am
    rw [hc] at hm'
    have : c m ≠ .error .outOfFuel := by rw [hc]; intro h; cases h
    rw [h m this, hc]
    exact hd a m1 hm'

variable (ctx : Ctx Stmt)

structure MonoAll (fuel : Nat) : Prop where
  lv : ∀ env e, Stab (evalLv ctx env fuel e) (evalLv ctx env (fuel + 1) e)
  rv : ∀ env e, Stab (evalRv ctx env fuel e) (evalRv ctx env (fuel + 1) e)
  args : ∀ env es, Stab (evalArgs ctx env fuel es) (evalArgs ctx env (fuel + 1) es)
  call : ∀ fty fv vs, Stab (callFun ctx fuel fty fv vs) (callFun ctx (fuel + 1) fty fv vs)
  stmt : ∀ env s tgt, Stab (execStmt ctx env fuel s tgt) (execStmt ctx env (fuel + 1) s tgt)

variable {ctx}

theorem stab_out {α : Type} {c' : M α} : Stab (throw .outOfFuel) c' := by
  intro m hm; exact absurd rfl hm

theorem monoAll_zero : MonoAll ctx 0 where
  lv _ _ := by rw [evalLv]; exact stab_out
  rv _ _ := by rw [evalRv]; exact stab_out
  args _ _ := by rw [evalArgs]; exact stab_out
  call _ _ _ := by rw [callFun]; exact stab_out
  stmt _ _ _ := by rw [execStmt]; exact stab_out

set_option hygiene false in
macro "mono" : tactic => `(tactic| repeat' (first
  | exact stab_refl _
  | exact ih.lv _ _ | exact ih.rv _ _ | exact ih.args _ _ | exact ih.call _ _ _
  | exact ih.stmt _ _ _
  | refine stab_bind ?_ (fun _ => ?_)
  | split))

theorem monoAll_lv {fuel : Nat} (ih : MonoAll ctx fuel) (env : Env) (e : Expr) :
    Stab (evalLv ctx env (fuel + 1) e) (evalLv ctx env (fuel + 2) e) := by
  rw [evalLv.eq_def, evalLv.eq_def]
  dsimp only
  mono

theorem monoAll_rv {fuel : Nat} (ih : MonoAll ctx fuel) (env : Env) (e : Expr) :
    Stab (evalRv ctx env (fuel + 1) e) (evalRv ctx env (fuel + 2) e) := by
  rw [evalRv.eq_def, evalRv.eq_def]
  dsimp only
  mono

theorem monoAll_args {fuel : Nat} (ih : MonoAll ctx fuel) (env : Env) (es : List Expr) :
    Stab (evalArgs ctx env (fuel + 1) es) (evalArgs ctx env (fuel + 2) es) := by
  rw [evalArgs.eq_def, evalArgs.eq_def]
  dsimp only
  mono

theorem monoAll_call {fuel : Nat} (ih : MonoAll ctx fuel) (fty : CType) (fv : Value) (vs : List Value) :
    Stab (callFun ctx (fuel + 1) fty fv vs) (callFun ctx (fuel + 2) fty fv vs) := by
  rw [callFun.eq_def, callFun.eq_def]
  dsimp only
  mono

theorem monoAll_stmt {fuel : Nat} (ih : MonoAll ctx fuel) (env : Env) (st : Stmt) (tgt : Option Label) :
    Stab (execStmt ctx env (fuel + 1) st tgt) (execStmt ctx env (fuel + 2) st tgt) := by
  rw [execStmt.eq_def, execStmt.eq_def]
  dsimp only
  mono

theorem monoAll : ∀ fuel, MonoAll ctx fuel
  | 0 => monoAll_zero
  | fuel + 1 =>
    have ih := monoAll fuel
    ⟨monoAll_lv ih, monoAll_rv ih, monoAll_args ih, monoAll_call ih, monoAll_stmt ih⟩

theorem Stab.trans {α : Type} {a b c : M α} (h1 : Stab a b) (h2 : Stab b c) : Stab a c := by
  intro m hm
  have e := h1 m hm
  rw [h2 m (by rw [e]; exact hm), e]

theorem stab_le {α : Type} (F : Nat → M α) (h : ∀ n, Stab (F n) (F (n + 1))) {f g : Nat}
    (hfg : f ≤ g) : Stab (F f) (F g) := by
  induction g with
  | zero => obtain rfl : f = 0 := by omega
            exact stab_refl _
  | succ g ih =>
    rcases Nat.lt_or_eq_of_le hfg with h' | rfl
    · exact (ih (by omega)).trans (h g)
    · exact stab_refl _

/-- More fuel does not change what an evaluation gives once it does not
run out of fuel. -/
theorem evalLv_mono (env : Env) (e : Expr) {f g : Nat} (h : f ≤ g) :
    Stab (evalLv ctx env f e) (evalLv ctx env g e) :=
  stab_le (fun n => evalLv ctx env n e) (fun n => (monoAll n).lv env e) h

theorem evalRv_mono (env : Env) (e : Expr) {f g : Nat} (h : f ≤ g) :
    Stab (evalRv ctx env f e) (evalRv ctx env g e) :=
  stab_le (fun n => evalRv ctx env n e) (fun n => (monoAll n).rv env e) h

theorem evalArgs_mono (env : Env) (es : List Expr) {f g : Nat} (h : f ≤ g) :
    Stab (evalArgs ctx env f es) (evalArgs ctx env g es) :=
  stab_le (fun n => evalArgs ctx env n es) (fun n => (monoAll n).args env es) h

theorem callFun_mono (fty : CType) (fv : Value) (vs : List Value) {f g : Nat} (h : f ≤ g) :
    Stab (callFun ctx f fty fv vs) (callFun ctx g fty fv vs) :=
  stab_le (fun n => callFun ctx n fty fv vs) (fun n => (monoAll n).call fty fv vs) h

theorem execStmt_mono (env : Env) (s : Stmt) (tgt : Option Label) {f g : Nat} (h : f ≤ g) :
    Stab (execStmt ctx env f s tgt) (execStmt ctx env g s tgt) :=
  stab_le (fun n => execStmt ctx env n s tgt) (fun n => (monoAll n).stmt env s tgt) h

end safecc.C.Interp
