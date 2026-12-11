-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegStmt

/-!
# Pass 3 is correct

The steps of calls and returns complete the simulation of a flat program by
its registerised form (`RegSim.RSt`); with the start of the program it
gives the correctness theorem of the pass.
-/

namespace safecc.Compiler.RegCorrect

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome Prog Platform)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps Frame Cont State)
open Registerise
open RegMem RegAct RegProof RegSim RegStep RegFrame RegBlock RegStmt
open Kit (bind_ok bind_ok_of pure_ok)

variable {R : AllocId → Bool} {ctx : Ctx Stmt}

/-! ## Calls and returns -/

/-- A call: both programs enter the function, the target its translation
(§6.5.2.2p4, §6.9.1p10). The callee's activation owns the allocations from
`U` on. -/
theorem sim_call {m : Mem} {U : Nat} {fty : CType} {fv : Value} {vs : List Value} {k k' : Cont}
    {s' : State} {m' : Mem} (ho : Ok R m) (hc : CtxG R ctx m) (hst : MatchStack R ctx m U k k')
    (hU : U ≤ m.allocs.length) (hvs : ∀ v ∈ vs, VG R m v)
    (hs : Flat.step ctx (.call fty fv vs k) m = .ok (s', m')) :
    Next ctx (.call fty fv vs k) (.call fty fv vs k', erase R m) s' m' := by
  obtain ⟨r, m1, hr, hs1⟩ := bind_ok hs
  obtain ⟨rfl, rfl⟩ := pure_ok hs1
  have hQ := (commQ_enterFun (R := R) (ctx := ctx) fty fv vs) m ho hvs
  obtain ⟨ho1, hk1, hl1, hbg⟩ := hQ.2 r m1 hr
  have e1 : enterFun ctx fty fv vs (erase R m) = .ok (r, erase R m1) := hQ.1.trans (by rw [hr]; rfl)
  have e2 := Kit.enterFun_map tb ctx e1
  have hl : LevelOK R ctx m1 r.1 (U ≤ ·) [] r.2.1 r.1.body.bound [] Temps.init Temps.init :=
    { temps := fun _ _ _ => rfl
      good := fun _ _ => trivial
      pend := nofun
      align := .top hbg.1
      below := nofun
      base := Nat.le_refl _ }
  refine .step (.one (b' := (.stmt r.2.1 (trStmt [] r.1.body.bound r.1.body) none Temps.init
    (.retF (trFun r.1) r.2.2 :: k'), erase R m1)) ?_ rfl)
    ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1,
      .stmt ⟨Nat.le_refl _, fun _ _ _ h => nomatch h⟩
        ⟨.retF (MatchStack.transfer (Trans.of_len hl1) (Kept.of_keep hk1 _) hst), hl,
          Nat.le_trans hU hl1⟩⟩
  show (enterFun (tctx ctx) fty fv vs >>= fun r => pure _) (erase R m) = _
  exact bind_ok_of e2 rfl

/-- A return to the caller, which writes the value to its temporary. -/
theorem sim_ret {m : Mem} {U : Nat} {v : Value} {k k' : Cont} {s' : State} {m' : Mem}
    (ho : Ok R m) (hc : CtxG R ctx m) (hst : MatchStack R ctx m U k k')
    (hU : U ≤ m.allocs.length) (hv : VG R m v)
    (hs : Flat.step ctx (.ret v k) m = .ok (s', m')) :
    Next ctx (.ret v k) (.ret v k', erase R m) s' m' := by
  cases hst with
  | nil => exact (stuck_ne hs).elim
  | @resumeF _ fd L σ env n H d tmp tmp' k0 k0' hk hl hd hh hLU =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact .step (.one rfl rfl) ⟨R, ho, rfl, hc,
      .out ⟨hk, (hl.mono_own fun _ _ h => h.1).set (Keep.refl m) (Nat.le_refl _) hd hh hv,
        Nat.le_trans hLU hU⟩ (.inr rfl) trivial⟩

/-! ## The simulation -/

theorem final_eq {m : Mem} {s t : State} (h : RSt R ctx m s t) :
    (Flat.lts (tctx ctx)).final (t, erase R m) = (Flat.lts ctx).final (s, m) := by
  cases h with
  | ret hst _ _ => cases hst <;> rfl
  | _ => rfl

theorem step_next (hdm : DMPos ctx.dm) {a b a' : State × Mem} (hab : RS ctx a b)
    (hs : Flat.step ctx a.1 a.2 = .ok a') : Next ctx a.1 b a'.1 a'.2 := by
  obtain ⟨R, ho, hb, hc, hr⟩ := hab
  obtain ⟨s, m⟩ := a
  obtain ⟨t, bm⟩ := b
  obtain ⟨s', m'⟩ := a'
  simp only at hb hr hs ⊢
  subst hb
  cases hr with
  | stmt hsok hcur => exact sim_stmt hdm ho hc hsok hcur hs
  | code hok hcur => exact sim_code ho hc hok hcur hs
  | out hcur hH hog => exact sim_out ho hc hcur hH hog hs
  | pre1 hx hok hcur => exact sim_pre1 ho hc hx hok hcur rfl rfl hs
  | pre2 hx hok hcur => exact sim_pre2 ho hc hx hok hcur hs
  | pre3 hx hok hcur => exact sim_pre3 ho hc hx hok hcur hs
  | pre4 hx hok hr hi hcur => exact sim_pre4 ho hc hx hok hr hi hcur hs
  | mid ht hokc hoke hcur => exact sim_mid ho hc ht hokc hoke hcur hs
  | tail ht hokc hcur => exact sim_tail hdm ho hc ht hokc hcur hs
  | call hst hU _ hvs => exact sim_call ho hc hst hU hvs hs
  | ret hst hU hv => exact sim_ret ho hc hst hU hv hs

/-- **The simulation of pass 3.** -/
def sim (hdm : DMPos ctx.dm) : FwdSim (Flat.lts ctx) (Flat.lts (tctx ctx)) where
  R := RS ctx
  measure a := RegSim.measure a.1
  final {a b} h _ := by
    obtain ⟨R, -, hb, -, hr⟩ := h
    obtain ⟨t, bm⟩ := b
    simp only at hb hr
    subst hb
    exact final_eq hr
  events {a b} h := by
    obtain ⟨R, -, hb, -, -⟩ := h
    obtain ⟨t, bm⟩ := b
    simp only at hb
    subst hb
    rfl
  step {a b a'} h _ hs := by
    rcases step_next hdm h hs with ⟨b', ⟨n, hn⟩, hr⟩ | ⟨hlt, hr⟩
    · exact .inl ⟨n, b', hn, hr⟩
    · exact .inr ⟨hlt, hr⟩

end safecc.Compiler.RegCorrect
