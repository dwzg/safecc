-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackStart
import safecc.Compiler.RawGrows

/-!
# Pass 8: the simulation proof

The stack-pointer machine (`safecc.Compiler.Stk`) running the translated
program (`Stack.trProg`) computes what the raw machine computes running the
original under the stack oracle (`Placement.stack`). The proof is a forward
simulation (`FwdSim`) with the relation of `StackStep`: every step of the
raw machine is matched by one step of the stack-pointer machine, except a
call, which is matched by the call and the steps of the callee's prologue.
-/

namespace safecc.Compiler.StackProof

open safecc.C (Ident CType Ctx Slot Placement AllocId Fun Mem Pointer Platform startProgram
  mainType)
open Sel (Op Instr Graph)
open Stack (Lay)

/-! ## The trace of the stack-pointer machine only grows -/

section Grows

open Raw

theorem rg_free (ctx : Ctx Stk.Graph) (n : Nat) (R : Regs) : Raw.RG (Stk.free ctx n R) := by
  unfold Stk.free; rgrows
theorem rg_alloc (n : Nat) (R : Regs) : Raw.RG (Stk.alloc n R) := by
  unfold Stk.alloc
  split
  · refine ⟨fun M a M' h => ?_⟩
    split at h
    · cases h
    · cases h; exact List.suffix_refl _
  · rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_free _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_alloc _ _)

theorem rg_frameAddr (ctx : Ctx Stk.Graph) (r : Regs) (off : Int) :
    Raw.RG (Stk.frameAddr ctx r off) := by
  unfold Stk.frameAddr; rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_frameAddr _ _ _)

theorem rg_readPlace (ctx : Ctx Stk.Graph) (r : Regs) (p : Stk.Place) (n : Nat) :
    Raw.RG (Stk.readPlace ctx r p n) := by
  unfold Stk.readPlace; split <;> rgrows

theorem rg_writePlace (ctx : Ctx Stk.Graph) (regs slots : Regs) (p : Stk.Place)
    (bs : List UInt8) : Raw.RG (Stk.writePlace ctx regs slots p bs) := by
  unfold Stk.writePlace; split <;> rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_readPlace _ _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_writePlace _ _ _ _ _)

theorem rg_stkStep (ctx : Ctx Stk.Graph) (s : Stk.State) : Raw.RG (Stk.step ctx s) := by
  match s with
  | .run a regs stk =>
    simp only [Stk.step]
    split
    · rgrows
    · rename_i i _
      cases i with
      | op o s => cases o <;> simp only <;> rgrows
      | _ => simp only; rgrows
  | .call .. => simp only [Stk.step]; rgrows
  | .ret _ [] => simp only [Stk.step]; rgrows
  | .ret _ (a :: k) => simp only [Stk.step]; rgrows

theorem stk_eventsGrow (ctx : Ctx Stk.Graph) : (Stk.lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((rg_stkStep ctx s.1).prop _ _ _ h)

end Grows

/-! ## The simulation -/

section Sim

variable {sz : CType → Nat} {ctx : Ctx Graph} {top : Nat} {S0 : List Slot}
  (hsz : ∀ t s a, safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, a) → sz t = s)
  (hq : Placement.sp top S0 < 2 ^ Raw.xlen ctx)
  (hf : ∀ e ∈ ctx.funcs, e.1 < S0.length)
  (hok : ∀ e ∈ ctx.funcs, Stack.funOk sz e.2 = true)

/-- Returning to the caller. -/
theorem step_retS {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
    {R R' : Raw.Regs} {M M' : Raw.Mem} {s' : Raw.State}
    (hfr : FR sz (Placement.sp top S0) bs stk STK)
    (hr : RG R R' (topOf (Placement.sp top S0) bs))
    (hg : Good top S0 M bs) (hp : ∃ code, M.place = Placement.stack top code)
    (h : Raw.step ctx (.ret R stk) M = .ok (s', M')) :
    ∃ S', Stk.step (tctx sz ctx) (.ret R' STK) (TM top S0 M) =
      .ok (S', TM top S0 M') ∧ Next (sz := sz) top S0 s' M' S' := by
  cases hfr with
  | nil => cases h
  | cons hfr hE ha =>
    obtain ⟨e1, e2⟩ := rpure_ok h
    subst e1 e2
    refine ⟨_, rfl, _, .run hfr hE ha ?_, hg, hp⟩
    rw [top_frame] at hr
    exact hr

/-- Related states end alike. -/
theorem final_eq {s : Raw.State} {S : Stk.State} {bs : List Blk} {q : Nat}
    (h : SS sz q s S bs) (M MT : Raw.Mem) :
    (Stk.lts (tctx sz ctx)).final (S, MT) = (Raw.lts ctx).final (s, M) := by
  cases h with
  | run => rfl
  | call => rfl
  | ret hfr hr =>
    cases hfr with
    | nil =>
      have h0 := hr.1 (Abi.argReg 0) (by simp [Abi.argReg, Stk.sp])
      simp only [Raw.lts, Stk.lts]
      rw [h0]
      rfl
    | cons => rfl
  | halt hr =>
    have h0 := hr.1 (Abi.argReg 0) (by simp [Abi.argReg, Stk.sp])
    simp only [Raw.lts, Stk.lts]
    rw [h0]
    rfl

/-- The matching relation of whole states. -/
def SR (sz : CType → Nat) (top : Nat) (S0 : List Slot) (a : Raw.State × Raw.Mem)
    (b : Stk.State × Raw.Mem) : Prop :=
  ∃ bs, SS sz (Placement.sp top S0) a.1 b.1 bs ∧ Good top S0 a.2 bs ∧
    (∃ code, a.2.place = Placement.stack top code) ∧ b.2 = TM top S0 a.2

/-- The forward simulation of the raw machine under the stack oracle by the
stack-pointer machine running the translated program. -/
def stackSim : FwdSim (Raw.lts ctx) (Stk.lts (tctx sz ctx)) where
  R := SR sz top S0
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨bs, h1, -, -, -⟩ := h
    exact final_eq h1 a.2 b.2
  events := fun {a b} h => by
    obtain ⟨bs, -, -, -, h4⟩ := h
    show b.2.events.reverse = a.2.events.reverse
    rw [h4]
  step := fun {a b a'} h hfin hs => .inl (by
    obtain ⟨s, M⟩ := a
    obtain ⟨S, MT⟩ := b
    obtain ⟨s', M'⟩ := a'
    obtain ⟨bs, h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    subst h4
    have hs' : Raw.step ctx s M = .ok (s', M') := hs
    have hfb : (Stk.lts (tctx sz ctx)).final (S, TM top S0 M) = none := by
      rw [final_eq h1 M]; exact hfin
    cases h1 with
    | run hfr hE ha hr =>
      obtain ⟨S', e, bs', n1, n2, n3⟩ := step_run hsz hq hfr hE ha hr h2 h3 hs'
      exact ⟨0, (S', _), by rw [run_one hfb e]; rfl, bs', n1, n2, n3, rfl⟩
    | call hfr hr =>
      obtain ⟨n, S', e, bs', n1, n2, n3⟩ := step_call hsz hq hf hok hfr hr h2 h3 hs'
      exact ⟨n, (S', _), e, bs', n1, n2, n3, rfl⟩
    | ret hfr hr =>
      obtain ⟨S', e, bs', n1, n2, n3⟩ := step_retS hfr hr h2 h3 hs'
      exact ⟨0, (S', _), by rw [run_one hfb e]; rfl, bs', n1, n2, n3, rfl⟩
    | halt hr => cases hs')

end Sim

/-! ## The theorem -/

/-- The trace of the first step of a safe run. -/
theorem safe_step {L : LTS} {s : L.S} (hs : L.Safe s) (hf : L.final s = none) :
    ∃ s', L.step s = .ok s' := by
  cases e : L.step s with
  | ok s' => exact ⟨s', rfl⟩
  | error f =>
    exact absurd (by simp [LTS.run, hf, e] : L.run 1 s = .error f) (hs 1 f)

/-- **Pass 8 is correct.** If the selected program, run on the raw machine
under the stack oracle from start-up's memory and the address of `main`,
does not fail, then the translated program starts up alike and, run on the
stack-pointer machine with the stack pointer below start-up's allocations,
does not fail either; it terminates exactly when the raw machine does,
with the same exit status and trace, and otherwise produces the same trace
prefixes. -/
theorem stack_correct {t : safecc.Target} {prog : Sel.Program} {prog' : Stk.Program}
    {pf : Platform}
    {top : Nat} {ctx : Ctx Sel.Graph} {m : Mem} {p : Pointer}
    (htr : Stack.trProg t prog = .ok prog')
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (Raw.lts ctx).Safe (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)) :
    startProgram t prog' (Stk.stackPlatform pf top) =
      .ok (tctx (Stack.sizeOf t prog.composites) ctx, m, p) ∧
    (Stk.lts (tctx (Stack.sizeOf t prog.composites) ctx)).Safe
      (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) ∧
    (∀ v tr, (Raw.lts ctx).Terminates (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) v tr ↔
      (Stk.lts (tctx (Stack.sizeOf t prog.composites) ctx)).Terminates
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots)) v tr) ∧
    ((Raw.lts ctx).Diverges (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) ↔
      (Stk.lts (tctx (Stack.sizeOf t prog.composites) ctx)).Diverges
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots))) ∧
    (∀ tr, (Raw.lts ctx).Observes (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) tr ↔
      (Stk.lts (tctx (Stack.sizeOf t prog.composites) ctx)).Observes
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots)) tr) := by
  unfold Stack.trProg at htr
  dsimp only at htr
  generalize hsz : Stack.sizeOf t prog.composites = sz at htr ⊢
  cases hfind : prog.funs.find? fun f => !Stack.funOk sz f with
  | some f => simp only [hfind, reduceCtorEq] at htr
  | none =>
  simp only [hfind, Except.ok.injEq] at htr
  subst htr
  have hok0 : ∀ f ∈ prog.funs, Stack.funOk sz f = true := by
    intro f hf
    have := List.find?_eq_none.1 hfind f hf
    simpa using this
  obtain ⟨hai, hlive, hmem, hdm, htenv⟩ := start_stack h
  have hstart : startProgram t { prog with funs := prog.funs.map (Stack.trFun sz) }
      (Stk.stackPlatform pf top) = .ok (tctx sz ctx, m, p) := by
    rw [startProgram_tr, h]
    rfl
  -- the hypotheses of the simulation
  have hsz' : ∀ ty s a, safecc.C.sizeAlign ctx.dm ctx.tenv ty = some (s, a) → sz ty = s := by
    intro ty s a e
    rw [← hsz]
    unfold Stack.sizeOf
    rw [← htenv, ← hdm, e]
    rfl
  have hf : ∀ e ∈ ctx.funcs, e.1 < m.slots.length := by
    intro e he
    obtain ⟨s, hs, -⟩ := hlive e he
    exact (List.getElem?_eq_some_iff.1 hs).1
  have hok : ∀ e ∈ ctx.funcs, Stack.funOk sz e.2 = true := fun e he => hok0 _ (hmem e he)
  have hstart16 : Placement.sp top m.slots % 16 = 0 :=
    low_mod _ _ (Nat.mul_mod_left _ _) fun s hs _ => hai.align s hs
  have honly : ∀ id s, m.slots.length ≤ id → (Raw.ofMem m).slots[id]? = some s →
      s.live = true → ∃ b ∈ ([] : List Blk), id ∈ b.ids := by
    intro id s h1 h2 _
    have : (Raw.ofMem m).slots[id]? = none := List.getElem?_eq_none h1
    rw [this] at h2
    cases h2
  have hg : Good top m.slots (Raw.ofMem m) [] :=
    ⟨fun _ _ => rfl, trivial, fun _ h => (nomatch h), fun _ h => (nomatch h), honly,
      fun _ h => (nomatch h), hstart16, fun _ h => (nomatch h), rfl⟩
  have hp : ∃ code, (Raw.ofMem m).place = Placement.stack top code := hai.place
  -- the stack pointer is below 2^XLEN: the first step finds `main`
  have hq : Placement.sp top m.slots < 2 ^ Raw.xlen ctx := by
    obtain ⟨⟨s1, M1⟩, e1⟩ := safe_step hsafe rfl
    have e1' : Raw.step ctx (.call mainType (.int p.addr) Raw.Regs.init []) (Raw.ofMem m) =
        .ok (s1, M1) := e1
    dsimp only [Raw.step] at e1'
    obtain ⟨f, M2, e2, -⟩ := rbind_ok e1'
    obtain ⟨-, ⟨e, he, -, hb⟩, -⟩ := lookupFun_sim (sz := sz) (Raw.ofMem m).place 0 0 hg hf e2
    obtain ⟨s, hs, hl⟩ := hlive e he
    rw [hs] at hb
    simp only [Option.map_some, Option.some.injEq, Raw.Val.bits] at hb
    have h1 : Placement.sp top m.slots ≤ s.base :=
      low_le _ _ (List.mem_of_getElem? hs) hl
    have h2 := Nat.mod_lt p.addr (Nat.two_pow_pos (Raw.xlen ctx))
    omega
  have hrel : SR sz top m.slots (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)
      (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) := by
    refine ⟨[], .call .nil ⟨fun l hl => ?_, ?_⟩, hg, hp, ?_⟩
    · simp [Raw.Regs.set, hl]
    · simp [Raw.Regs.set, topOf]
    · show Stk.initMem m _ = { Raw.ofMem m with
        slots := m.slots, place := m.place, autoLo := Placement.sp top m.slots,
        autoHi := Placement.sp top m.slots }
      rfl
  exact ⟨hstart, (stackSim hsz' hq hf hok).preserves (stk_eventsGrow _) hrel hsafe⟩

end safecc.Compiler.StackProof
