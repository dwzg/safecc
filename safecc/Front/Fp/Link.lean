-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Helpers

/-!
# Which functions for floating-point arithmetic a program needs

A program that uses some of the functions of `Core.funs` contains these
and those they call, directly or not (§6.9p5: a function that is used has
a definition). `needed` finds them in one pass from the last function to
the first, since each only calls earlier ones (`ordered`); the program is
closed under calls (`needed_closed`).
-/

namespace safecc.Front.Fp

open safecc.C

mutual
/-- The functions an expression refers to by name. -/
def callees : Expr → List Ident
  | .funcAddr f => [f]
  | .deref e | .member e .. | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e | .cast _ _ e
  | .vload _ e => callees e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b | .logAnd a b
  | .logOr a b | .assign _ a b | .assignOp _ _ _ _ a b | .ptrAssignAdd _ _ a b | .vstore _ a b
  | .comma a b => callees a ++ callees b
  | .cond a b c => callees a ++ callees b ++ callees c
  | .call _ f args => callees f ++ calleesL args
  | .intConst .. | .nullPtr _ | .var _ => []
def calleesL : List Expr → List Ident
  | [] => []
  | e :: es => callees e ++ calleesL es
end

/-- The functions a statement refers to by name. -/
def calleesS : Stmt → List Ident
  | .expr e | .return (some e) => callees e
  | .seq a b => calleesS a ++ calleesS b
  | .ite c a b => callees c ++ calleesS a ++ calleesS b
  | .while c b | .doWhile b c => callees c ++ calleesS b
  | .for c s b => (c.elim [] callees) ++ (s.elim [] callees) ++ calleesS b
  | .block _ b | .labeled _ b => calleesS b
  | .switch _ e b => callees e ++ calleesS b
  | .skip | .break | .continue | .return none | .goto _ | .uninit .. => []

/-- Of the functions `all`, those with a name in `used` and those they
call, in the order of `all`; and the names found on the way. -/
def needs (used : List Ident) : List FunDef → List Ident × List FunDef
  | [] => (used, [])
  | f :: fs =>
    let r := needs used fs
    if r.1.contains f.name then (r.1 ++ calleesS f.body, f :: r.2) else r

/-- The functions that a program needs which uses those with the short
names `used`. -/
def needed (used : List String) : List FunDef :=
  (needs (used.map ("__safecc_fp_" ++ ·)) Core.funs).2

/-- No function calls itself or a later one. -/
def ordered : List FunDef → Bool
  | [] => true
  | f :: fs => (calleesS f.body).all (fun g => (f :: fs).all fun h => h.name != g) && ordered fs

theorem needs_cons (used : List Ident) (f : FunDef) (fs : List FunDef) : needs used (f :: fs) =
    if (needs used fs).1.contains f.name then ((needs used fs).1 ++ calleesS f.body, f :: (needs used fs).2)
    else needs used fs := rfl

theorem needs_used (used : List Ident) : ∀ fs x, x ∈ used → x ∈ (needs used fs).1
  | [], _, h => h
  | f :: fs, x, h => by
    rw [needs_cons]
    split
    · exact List.mem_append_left _ (needs_used used fs x h)
    · exact needs_used used fs x h

theorem needs_mem (used : List Ident) : ∀ fs f, f ∈ fs → f.name ∈ used → f ∈ (needs used fs).2
  | g :: fs, f, h, hu => by
    rw [needs_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [ite_eq_left (by simpa using needs_used used fs f.name hu)]; exact List.mem_cons_self
    · have := needs_mem used fs f h hu
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

theorem needs_sub (used : List Ident) : ∀ fs f, f ∈ (needs used fs).2 → f ∈ fs
  | [], _, h => by cases h
  | g :: fs, f, h => by
    rw [needs_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (needs_sub used fs f h)
    · exact List.mem_cons_of_mem _ (needs_sub used fs f h)

theorem needs_callees (used : List Ident) : ∀ fs f, f ∈ (needs used fs).2 → ∀ g ∈ calleesS f.body,
    g ∈ (needs used fs).1
  | [], _, h, _, _ => by cases h
  | g :: fs, f, h, x, hx => by
    rw [needs_cons] at h ⊢
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ (needs_callees used fs f h x hx)
    · rename_i hc
      rw [ite_eq_right hc]
      exact needs_callees used fs f h x hx

/-- With a function that is needed, those it calls are. -/
theorem needs_closed (used : List Ident) : ∀ fs, ordered fs = true → ∀ f ∈ (needs used fs).2,
    ∀ h ∈ fs, h.name ∈ calleesS f.body → h ∈ (needs used fs).2
  | [], _, _, hf, _, _, _ => by cases hf
  | x :: fs, ho, f, hf, h, hh, hc => by
    simp only [ordered, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ho
    have hmem : f ∈ (needs used fs).2 := by
      rw [needs_cons] at hf
      split at hf
      · rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd rfl (ho.1 _ hc h hh)
        · exact hf
      · exact hf
    have hn := needs_callees used fs f hmem _ hc
    rw [needs_cons]
    rcases List.mem_cons.1 hh with rfl | hh
    · rw [ite_eq_left (by simpa using hn)]; exact List.mem_cons_self
    · have := needs_closed used fs ho.2 f hmem h hh hc
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

set_option maxRecDepth 100000 in
theorem funs_ordered : ordered Core.funs = true := by decide +kernel

theorem funs_nodup : (Core.funs.map (·.name)).Nodup := by decide +kernel

end safecc.Front.Fp
