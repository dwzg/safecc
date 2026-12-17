-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabLStmt
import safecc.Front.Sem.LStmtRet
import safecc.Front.Sem.Fun

/-!
# The elaborator proved on functions

The calls of a program mean what the core program computes. Each
function `g` of the program `P` is a core function at the pointer
`ptr g`; if a call of each core function computes what a call of its
function returns with the calls in the body meaning `call'`
(`LCall`), then every meaning of the calls at any depth (`Justified`)
is computed by the core calls (`justified_callOk`), by induction on the
depth: the meanings at depth `d + 1` return only what the bodies return
with the calls in them meaning what a meaning at depth `d` says.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable {dm : DataModel} {ctx : Ctx Stmt}

/-- The types of the parameters of `f`. -/
def LFun.tys (f : LFun) : List CType := f.params.map (·.2)

/-- The core function at `ptr g` computes each call of the function `g`
of `P` as `call g` says (`CallOk`). -/
def CallsOk (dm : DataModel) (ctx : Ctx Stmt) (P : LProg) (ptr : String → Pointer)
    (call : String → List SV → Mem → Except Err (SV × Mem)) : Prop :=
  ∀ g f, P.funs g = some f →
    CallOk dm ctx (Elab.coreFunType f.ret f.tys false) (ptr g) f.ret f.tys (call g)

/-- The core function at `ptr g` computes each call of the function `g`
of `P` that returns, with the calls in its body meaning what `call'`
says (`LCall`). -/
def BodiesOk (dm : DataModel) (ctx : Ctx Stmt) (P : LProg) (ptr : String → Pointer)
    (call' : String → List SV → Mem → Except Err (SV × Mem)) : Prop :=
  ∀ g f, P.funs g = some f → ∀ m, Small dm ctx m → ∀ vs, FitsAll dm f.tys vs →
    ∀ v m', LCall dm P call' f vs m v m' →
      Fits dm f.ret v ∧ Small dm ctx m' ∧
        ∃ N, ∀ n, N ≤ n → callFun ctx n (Elab.coreFunType f.ret f.tys false) (.ptr (ptr g))
          (List.zipWith toVal f.tys vs) m = .ok (toVal f.ret v, m')

/-- The meanings of the calls of a program at every depth are computed
by the core calls, if the core function of each function computes what
its body returns whenever the calls in the body are computed by the
core calls (§6.5.2.2p5, p11). -/
theorem justified_callOk {P : LProg} {ptr : String → Pointer}
    (H : ∀ call', CallsOk dm ctx P ptr call' → BodiesOk dm ctx P ptr call') :
    ∀ d call, Justified dm P d call → CallsOk dm ctx P ptr call
  | 0, call, hJ => fun g _ _ _ _ _ _ v m' hc => absurd hc (hJ g _ _ (v, m'))
  | d + 1, call, hJ => by
    obtain ⟨call', hJ', hcall⟩ := hJ
    have hB := H call' (justified_callOk H d call' hJ')
    intro g f hf m hm vs hvs v m' hc
    obtain ⟨f', hf', hl⟩ := hcall g vs m v m' hc
    rw [hf] at hf'
    cases hf'
    exact hB g f hf m hm vs hvs v m' hl

end safecc.Front.Sem
