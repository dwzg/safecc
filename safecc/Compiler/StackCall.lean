-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackStep

/-!
# Pass 8: calls

A call of the raw machine finds the function, allocates its parameters and
stores the arguments (`Raw.bindParams`, §6.5.2.2p4, §6.9.1p10). The
stack-pointer machine finds the translated function and runs its prologue:
`alloc` of the parameters' bytes, then one store per argument
(`Stack.prologue`). This module matches the stores of the raw machine with
the steps of the prologue.
-/

namespace safecc.Compiler.StackProof

open safecc.C (callable Ident CType Ctx Slot Placement AllocId Fun)
open Sel (Op Instr Graph)
open Stack (Lay)

/-! ## The stores of the arguments -/

/-- The stores of `Raw.bindParams`, one argument after the other
(§6.9.1p10). -/
def storesR {B : Type} (ctx : Ctx B) (env : Raw.Env) :
    List ((Ident × CType) × Raw.Val) → Raw.Act Unit
  | [] => pure ()
  | ((x, t), v) :: l =>
    match env.lookup x with
    | some a => Raw.storeVal ctx t a v >>= fun _ => storesR ctx env l
    | none => Raw.stuck "raw: parameter"

theorem forIn_stores {B : Type} (ctx : Ctx B) (env : Raw.Env)
    {f : (Ident × CType) × Raw.Val → PUnit → Raw.Act (ForInStep PUnit)}
    (hf : ∀ x t v u, f ((x, t), v) u = (match env.lookup x with
      | some a => Raw.storeVal ctx t a v >>= fun _ => pure (ForInStep.yield PUnit.unit)
      | none => (Raw.stuck "raw: parameter" : Raw.Act PUnit) >>= fun _ =>
        pure (ForInStep.yield PUnit.unit))) :
    ∀ l, forIn l PUnit.unit f = storesR ctx env l
  | [] => rfl
  | ((x, t), v) :: l => by
    rw [List.forIn_cons, hf]
    funext M
    simp only [storesR]
    cases env.lookup x with
    | none => rfl
    | some a =>
      dsimp only
      simp only [rbind_def]
      cases Raw.storeVal ctx t a v M with
      | error e => rfl
      | ok p =>
        show forIn l PUnit.unit f p.2 = _
        rw [forIn_stores ctx env hf l]

/-- `Raw.bindParams`: the allocations, then the stores. -/
theorem bindParams_ok {B : Type} {ctx : Ctx B} {ps : List (Ident × CType)} {vs : List Raw.Val}
    {M M' : Raw.Mem} {r : Raw.Env × List AllocId} (h : Raw.bindParams ctx ps vs M = .ok (r, M')) :
    ∃ M1, Raw.allocObjects ctx [] ps M = .ok (r, M1) ∧
      storesR ctx r.1 (ps.zip vs) M1 = .ok ((), M') := by
  unfold Raw.bindParams at h
  obtain ⟨q, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨env, ids⟩ := q
  dsimp only at h2
  obtain ⟨u, M2, h3, h4⟩ := rbind_ok h2
  obtain ⟨e1, e2⟩ := rpure_ok h4
  subst e1 e2
  refine ⟨M1, h1, ?_⟩
  rw [forIn_stores ctx env] at h3
  · exact h3
  · intro x t v u
    rfl

/-! ## The prologue -/

/-- A store of the stack-pointer machine. -/
theorem step_store (ctx' : Ctx Stk.Graph) (F : Stk.FunDef) {pc s : Nat} {t : CType} {off : Int}
    {b : Nat} (sl R : Raw.Regs) (STK : List Stk.Activation) (M : Raw.Mem)
    (hc : F.body.code[pc]? = some (.op (.store t Stk.sp off b) s))
    (hw : (Raw.view R sl Stk.sp).isWord = true) :
    Stk.step ctx' (.run ⟨F, pc, sl⟩ R STK) M =
      (Raw.storeVal ctx' t (Sel.ofInt (Raw.xlen ctx')
        ((Raw.view R sl Stk.sp).bits (Raw.xlen ctx') + off)) (Raw.view R sl b) M).map
        (fun p => (.run ⟨F, s, sl⟩ R STK, p.2)) := by
  unfold Stk.step
  dsimp only
  rw [hc]
  dsimp only
  simp only [Raw.Op.eval, hw, ↓reduceIte, rbind_def]
  cases Raw.storeVal ctx' t _ _ M <;> rfl

/-- One step of the stack-pointer machine. -/
theorem run_one {ctx' : Ctx Stk.Graph} {S S' : Stk.State} {M M' : Raw.Mem}
    (hf : (Stk.lts ctx').final (S, M) = none) (h : Stk.step ctx' S M = .ok (S', M')) (n : Nat) :
    (Stk.lts ctx').run (n + 1) (S, M) = (Stk.lts ctx').run n (S', M') :=
  LTS.run_succ hf h n

variable {sz : CType → Nat} {ctx : Ctx Graph} {S0 : List Slot}

/-- The store of argument `i` to the parameter `x` of type `t`, whose
offset is in `Lenv`, below the stack pointer at depth `P`. -/
def storeOp (P : Nat) (Lenv : List (Ident × Nat)) (p : (Ident × CType) × Nat) : Op :=
  .store p.1.2 Stk.sp ((P - (Lenv.lookup p.1.1).getD 0 : Nat) : Int) (Abi.argReg p.2)

theorem argStores_eq (ps : List (Ident × CType)) (L : Lay) :
    Stack.argStores ps L = (ps.zipIdx 0).map (storeOp L.depth L.env) := rfl

/-- The stores of the prologue store the arguments where the raw machine
does. -/
theorem chain_sim (F : Stk.FunDef) (sl R R'' : Raw.Regs) (STK : List Stk.Activation)
    (entry E P : Nat) (Lenv : List (Ident × Nat)) (Pl : Placement) (lo hi : Nat)
    (hsp : R'' Stk.sp = .int (E - P)) (hPE : P ≤ E) (hE : E < 2 ^ Raw.xlen ctx)
    (hoff : ∀ e ∈ Lenv, e.2 ≤ P) (hR : ∀ i < 8, R'' (Abi.argReg i) = R (Abi.argReg i)) :
    ∀ (ps : List (Ident × CType)) (k pc : Nat) (M M' : Raw.Mem), ps ≠ [] → k + ps.length ≤ 8 →
      (∀ j, F.body.code[pc + j]? =
        (Stack.chain ((ps.zipIdx k).map (storeOp P Lenv)) entry (pc + 1))[j]?) →
      Wider M S0 lo hi →
      storesR ctx (emap E Lenv)
        (ps.zip ((List.range' k ps.length).map fun i => R (Abi.argReg i))) M = .ok ((), M') →
      (Stk.lts (tctx sz ctx)).run ps.length (.run ⟨F, pc, sl⟩ R'' STK, withSP M S0 Pl lo hi) =
        .ok (.run ⟨F, entry, sl⟩ R'' STK, withSP M' S0 Pl lo hi) ∧
        M'.slots = M.slots ∧ M'.place = M.place ∧ M'.autoHi = M.autoHi
  | [], _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | (x, t) :: ps, k, pc, M, M', _, hk, hc, hw, h => by
    simp only [List.length_cons] at hk
    rw [List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons] at h
    simp only [storesR, emap_lookup] at h
    cases hx : Lenv.lookup x with
    | none => rw [hx] at h; cases h
    | some off =>
      rw [hx] at h
      obtain ⟨u, M1, h1, h2⟩ := rbind_ok h
      have hoff' : off ≤ P := hoff _ (lookup_mem hx)
      have hv2 : Raw.view R'' sl Stk.sp = .int (E - P) := hsp
      have hvk : Raw.view R'' sl (Abi.argReg k) = R (Abi.argReg k) := by
        have : Abi.argReg k < 32 := by simp only [Abi.argReg]; omega
        simp only [Raw.view, this, ↓reduceIte]
        exact hR k (by omega)
      have ha : Sel.ofInt (Raw.xlen ctx) ((Raw.Val.bits (Raw.xlen ctx) (.int (E - P)) : Nat) +
          ((P - off : Nat) : Int)) = E - off := by
        simp only [Raw.Val.bits]
        rw [Nat.mod_eq_of_lt (by omega)]
        rw [show ((E - P : Nat) : Int) + ((P - off : Nat) : Int) = ((E - off : Nat) : Int) by
          omega]
        exact SelSim.ofInt_ofNat (by omega)
      have hst : Raw.storeVal ctx t (E - off) (R (Abi.argReg k)) (withSP M S0 Pl lo hi) =
          .ok ((), withSP M1 S0 Pl lo hi) := (fwd_storeVal ctx t _ _).run h1 hw Pl
      have kk := (fwd_storeVal ctx t _ _).keeps h1
      have k1 : M1.slots = M.slots := by rw [kk]
      have k2 : M1.place = M.place := by rw [kk]
      have k3 : M1.autoHi = M.autoHi := by rw [kk]
      have hX : Raw.xlen (tctx sz ctx) = Raw.xlen ctx := rfl
      cases ps with
      | nil =>
        have hc0 := hc 0
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          Stack.chain, Nat.add_zero, storeOp, hx, Option.getD_some] at hc0
        have hs := step_store (tctx sz ctx) F sl R'' STK (withSP M S0 Pl lo hi) hc0
          (by rw [hv2]; rfl)
        rw [hv2, hvk, hX, ha, show Raw.storeVal (tctx sz ctx) t (E - off) (R (Abi.argReg k))
          (withSP M S0 Pl lo hi) = _ from hst] at hs
        obtain ⟨-, e2⟩ := rpure_ok (a := ()) h2
        subst e2
        exact ⟨run_one rfl hs 0, k1, k2, k3⟩
      | cons p ps =>
        have hc0 := hc 0
        simp only [List.zipIdx_cons, List.map_cons, Stack.chain, Nat.add_zero, storeOp, hx,
          Option.getD_some, List.getElem?_cons_zero] at hc0
        have hs := step_store (tctx sz ctx) F sl R'' STK (withSP M S0 Pl lo hi) hc0
          (by rw [hv2]; rfl)
        rw [hv2, hvk, hX, ha, show Raw.storeVal (tctx sz ctx) t (E - off) (R (Abi.argReg k))
          (withSP M S0 Pl lo hi) = _ from hst] at hs
        have hc' : ∀ j, F.body.code[pc + 1 + j]? =
            (Stack.chain (((p :: ps).zipIdx (k + 1)).map (storeOp P Lenv)) entry
              (pc + 1 + 1))[j]? := by
          intro j
          have := hc (j + 1)
          rw [show pc + (j + 1) = pc + 1 + j by omega] at this
          rw [this]
          simp only [List.zipIdx_cons, List.map_cons, Stack.chain, List.getElem?_cons_succ]
        obtain ⟨i1, i2, i3, i4⟩ := chain_sim F sl R R'' STK entry E P Lenv Pl lo hi hsp hPE hE
          hoff hR (p :: ps) (k + 1) (pc + 1) M1 M' (List.cons_ne_nil _ _)
          (by simp only [List.length_cons] at hk ⊢; omega) hc' (wider_keeps kk hw) h2
        refine ⟨?_, by rw [i2, k1], by rw [i3, k2], by rw [i4, k3]⟩
        rw [List.length_cons, run_one rfl hs]
        exact i1

/-! ## The call step -/

variable {top : Nat}
  (hsz : ∀ t s a, safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, a) → sz t = s)
  (hq : Placement.sp top S0 < 2 ^ Raw.xlen ctx)
  (hf : ∀ e ∈ ctx.funcs, e.1 < S0.length)
  (hok : ∀ e ∈ ctx.funcs, Stack.funOk sz e.2 = true)

include hsz hq hf hok in
theorem step_call {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
    {fty : CType} {fv : Raw.Val} {R R' : Raw.Regs} {M M' : Raw.Mem} {s' : Raw.State}
    (hfr : FR sz (Placement.sp top S0) bs stk STK)
    (hr : RG R R' (topOf (Placement.sp top S0) bs))
    (hg : Good top S0 M bs) (hp : ∃ code, M.place = Placement.stack top code)
    (h : Raw.step ctx (.call fty fv R stk) M = .ok (s', M')) :
    ∃ n S', (Stk.lts (tctx sz ctx)).run (n + 1) (.call fty fv R' STK, TM top S0 M) =
      .ok (S', TM top S0 M') ∧ Next (sz := sz) top S0 s' M' S' := by
  have hEq : topOf (Placement.sp top S0) bs ≤ Placement.sp top S0 := (chain_le hg.chain).1
  dsimp only [Raw.step] at h
  cases hw : fv.isWord
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hw, ↓reduceIte] at h
  obtain ⟨f, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨eM, ⟨e, he, hef, -⟩, ht⟩ := lookupFun_sim (sz := sz) M.place
    (Placement.sp top M.slots) (Placement.sp top S0) hg hf h1
  have hslots : M1.slots = M.slots := by rw [eM]; rfl
  have hpl1 : M1.place = M.place := by rw [eM]; rfl
  have hg : Good top S0 M1 bs := by rw [eM]; exact good_frames hg _
  have hp : ∃ code, M1.place = Placement.stack top code := by rw [eM]; exact hp
  have hokf : Stack.funOk sz f = true := hef ▸ hok e he
  by_cases hn : Abi.nArgRegs < f.params.length
  · simp only [hn, ↓reduceIte] at h2
    obtain ⟨_, _, h3, _⟩ := rbind_ok h2
    cases h3
  simp only [hn, ↓reduceIte] at h2
  have hty : (!callable f.type fty) = false := by
    cases e' : (!callable f.type fty)
    · rfl
    · simp only [e', ↓reduceIte] at h2
      cases h2
  simp only [hty, Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨b, M2, h3, h4⟩ := rbind_ok h2
  obtain ⟨e1, e2⟩ := rpure_ok h4
  subst e1 e2
  obtain ⟨M3, h5, h6⟩ := bindParams_ok h3
  generalize hE : topOf (Placement.sp top S0) bs = E at hr hEq
  have hg0 : Good top S0 M1 (bs ++ [⟨[], E - 0, E⟩]) := by
    have := good_push hg
    rw [hE] at this
    exact this
  obtain ⟨i1, -, i3, i4, i5, i6⟩ := allocObjects_good ctx sz hsz E E bs f.params [] 0 hp hg0
    (Nat.zero_le _) h5
  have hsp3 : Placement.sp top M3.slots = E - (Stack.entryLay sz f.params).depth := by
    rw [good_sp i5, topOf_append]
    rfl
  have hstep1 : Stk.step (tctx sz ctx) (.call fty fv R' STK) (TM top S0 M) =
      .ok (.run ⟨Stack.trFun sz f, f.body.code.size, Raw.Regs.init⟩ R' STK, TM top S0 M1) := by
    have ht' : Raw.lookupFun (tctx sz ctx) (Raw.Val.bits (Raw.xlen (tctx sz ctx)) fv)
        (TM top S0 M) = .ok (Stack.trFun sz f, TM top S0 M1) := by
      have e1 : TM top S0 M1 = withSP M1 S0 M.place (Placement.sp top M.slots)
          (Placement.sp top S0) := by rw [← hslots, ← hpl1]
      rw [e1]
      exact ht
    unfold Stk.step
    dsimp only
    simp only [hw, ↓reduceIte]
    rw [rbind_of ht']
    simp only [show (Stack.trFun sz f).type = f.type from rfl, hty, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  have hl := check_entry sz hokf
  have hpro := trBody_pro sz f.params f.body
  have ha : AR sz E
      { fd := f, params := b.2, pc := f.body.entry, env := b.1, scopes := [], slots := Raw.Regs.init }
      ⟨Stack.trFun sz f, f.body.entry, Raw.Regs.init⟩ (Stack.entryLay sz f.params) :=
    ⟨rfl, hokf, rfl, hl, rfl, i1, rfl, i3, entry_wf sz f.params⟩
  cases hps : f.params with
  | nil =>
    rw [hps] at h6
    obtain ⟨-, e3⟩ := rpure_ok (a := ()) h6
    subst e3
    have hc : (Stack.trBody sz f.params f.body).code[f.body.code.size]? =
        some (.jump 0 f.body.entry) := by
      have := hpro 0
      rw [Nat.add_zero] at this
      rw [this, hps]
      rfl
    have hs := free_eq (ctx' := tctx sz ctx) hr.2 (n := 0) (by show _ < 2 ^ Raw.xlen ctx; omega) (TM top S0 M1)
    have hstep2 : Stk.step (tctx sz ctx) (.run ⟨Stack.trFun sz f, f.body.code.size, Raw.Regs.init⟩
        R' STK) (TM top S0 M1) =
        .ok (.run ⟨Stack.trFun sz f, f.body.entry, Raw.Regs.init⟩ (R'.set Stk.sp (.int (E + 0)))
          STK, { TM top S0 M1 with autoLo := E + 0 }) := by
      unfold Stk.step
      dsimp only
      simp only [Stack.trFun]
      rw [hc]
      dsimp only
      rw [rbind_of hs]
      rfl
    have hrg : RG R (R'.set Stk.sp (.int (E + 0))) (E - (Stack.entryLay sz f.params).depth) := by
      rw [hps]
      exact rg_sp hr _
    refine ⟨1, _, ?_, _, .run hfr hE ha hrg, i5, by rw [i6]; exact hp⟩
    rw [run_one rfl hstep1, run_one rfl hstep2, tm_only i6 (by rw [hsp3, hps]; rfl)]
    rfl
  | cons p ps =>
    have hP0 : 0 < (Stack.entryLay sz f.params).depth := by
      obtain ⟨x, t⟩ := p
      simp only [Stack.entryLay, hps, Stack.place]
      have := (place_le sz ps [(x, 0 + Stack.room (sz t))] (0 + Stack.room (sz t))
        (fun e he => by simp only [List.mem_singleton] at he; subst he; exact Nat.le_refl _)).1
      have := room_pos (sz t)
      omega
    have hPd : (Stack.entryLay sz f.params).depth = (Stack.place sz f.params [] 0).2 := rfl
    have h4096 := i4 (by rw [← hPd]; exact hP0)
    have hXE : E < 2 ^ Raw.xlen ctx := Nat.lt_of_le_of_lt hEq hq
    have hc0 : (Stack.trBody sz f.params f.body).code[f.body.code.size]? =
        some (.alloc (Stack.entryLay sz f.params).depth (f.body.code.size + 1)) := by
      have := hpro 0
      rw [Nat.add_zero] at this
      rw [this, hps]
      rfl
    have hstep2 : Stk.step (tctx sz ctx) (.run ⟨Stack.trFun sz f, f.body.code.size, Raw.Regs.init⟩
        R' STK) (TM top S0 M1) =
        .ok (.run ⟨Stack.trFun sz f, f.body.code.size + 1, Raw.Regs.init⟩
          (R'.set Stk.sp (.int (E - (Stack.entryLay sz f.params).depth))) STK,
          TM top S0 M3) := by
      unfold Stk.step
      dsimp only
      simp only [Stack.trFun]
      rw [hc0]
      dsimp only
      rw [rbind_of (alloc_eq hr.2 (TM top S0 M1) (by show _ + max 4096 M1.floor ≤ _; omega)),
        tm_only i6 hsp3]
      rfl
    have hcode : ∀ j, (Stack.trFun sz f).body.code[f.body.code.size + 1 + j]? =
        (Stack.chain ((f.params.zipIdx 0).map (storeOp (Stack.entryLay sz f.params).depth
          (Stack.entryLay sz f.params).env)) f.body.entry (f.body.code.size + 1 + 1))[j]? := by
      intro j
      have := hpro (j + 1)
      rw [show f.body.code.size + (j + 1) = f.body.code.size + 1 + j by omega] at this
      show (Stack.trBody sz f.params f.body).code[f.body.code.size + 1 + j]? = _
      rw [this, hps]
      simp only [Stack.prologue, argStores_eq, List.zipIdx_cons, List.map_cons,
        List.getElem?_cons_succ]
    have hR : ∀ i < 8, (R'.set Stk.sp (.int (E - (Stack.entryLay sz f.params).depth)))
        (Abi.argReg i) = R (Abi.argReg i) := by
      intro i _
      have hne : Abi.argReg i ≠ Stk.sp := by simp only [Abi.argReg, Stk.sp]; omega
      simp only [Raw.Regs.set, hne, ↓reduceIte]
      exact hr.1 _ hne
    rw [i1, List.range_eq_range'] at h6
    obtain ⟨j1, j2, j3, j4⟩ := chain_sim (sz := sz) (S0 := S0) (Stack.trFun sz f) Raw.Regs.init R
      _ STK f.body.entry E (Stack.entryLay sz f.params).depth (Stack.entryLay sz f.params).env
      M3.place _ _ (by simp [Raw.Regs.set]) i3 hXE
      (entry_wf sz f.params).1 hR f.params 0 (f.body.code.size + 1) M3 M'
      (by rw [hps]; exact List.cons_ne_nil _ _)
      (by simp only [Abi.nArgRegs] at hn; omega) hcode (good_wider i5) h6
    refine ⟨f.params.length + 1, _, ?_, _, .run hfr hE ha (rg_sp hr _), i5.of_slots j2 j4,
      by rw [j3, i6]; exact hp⟩
    have e : TM top S0 M' = withSP M' S0 M3.place (Placement.sp top M3.slots)
        (Placement.sp top S0) := by rw [TM, j2, j3]
    rw [run_one rfl hstep1, run_one rfl hstep2, e]
    exact j1

end safecc.Compiler.StackProof
