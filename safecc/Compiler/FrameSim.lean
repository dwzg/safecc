-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameCopy

/-!
# Pass 9, frames: the simulation

A call takes the callee's frame in its prologue (`tp` moves up by the
frame's size), and a return to a caller resumes it with `tp` at the end of
its frame. Every step of the source is matched by one step or more of the
target (`frameSim`).
-/

namespace safecc.Compiler.FrameProof

open safecc.C (callable Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable {ctx : Ctx Stk.Graph} {r BE FB top : Nat}

/-! ## Calls and returns -/

/-- The function at an address in the target is the translated one
(§6.5.2.2p1), and its call takes the same bytes. -/
theorem lookupFun_fctx {a : Nat} {M M1 : Raw.Mem} {f : Stk.FunDef} (F : Nat → UInt8)
    (h : Raw.lookupFun ctx a M = .ok (f, M1)) :
    M1 = Raw.framed ctx f M ∧ (∃ e ∈ ctx.funcs, e.2 = f) ∧ Raw.FrameFits ctx f M ∧
      Raw.lookupFun (fctx ctx r) a (mixB FB M F) = .ok (trFun ctx r f, mixB FB M1 F) := by
  obtain ⟨id, hl, hc, rfl⟩ := Raw.lookupFun_ok h
  refine ⟨rfl, ⟨_, List.mem_of_find?_eq_some hl, rfl⟩, hc, ?_⟩
  refine Raw.lookupFun_of (id := id) ?_ hc
  simp only [fctx, List.find?_map, Function.comp_def]
  exact congrArg (Option.map _) hl

theorem trFun_type (f : Stk.FunDef) : (trFun ctx r f).type = f.type := rfl

theorem strict_cons_any {c : Ctx Stk.Graph} {S S' : Stk.State} {MT MT' : Raw.Mem} {n : Nat}
    {t' : Stk.State × Raw.Mem} (hf : (Stk.lts c).final (S, MT) = none)
    (h : Stk.step c S MT = .ok (S', MT')) (hn : Stk.noAgg S'.regs = true)
    (hr : (Stk.strictLts c).run n (S', MT') = .ok t') :
    (Stk.strictLts c).run (n + 1) (S, MT) = .ok t' := by
  have hs : (Stk.strictLts c).step (S, MT) = .ok (S', MT') := by
    simp only [Stk.strictLts, h, hn, ↓reduceIte]
  exact (LTS.run_succ (L := Stk.strictLts c) (s := (S, MT)) hf hs n).trans hr

/-- The step from a call (§6.5.2.2p9), then the callee's prologue. -/
theorem sim_call (H : Hyp ctx r BE FB top) {fty : CType} {fv fv' : Raw.Val} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {s' : Stk.State}
    (hR : RG ctx top R RT) (hT : RT Stk.tp = .int (FB + M.frames)) (hfv : LX fv fv')
    (hsk : SK ctx r BE FB (mixB FB M F) (FB + M.frames) stk STK) (hfit : Fits FB M)
    (h : Stk.step ctx (.call fty fv R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.call fty fv' RT STK) (mixB FB M F) := by
  dsimp only [Stk.step] at h
  cases hw : fv.isWord
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hw, ↓reduceIte] at h
  obtain ⟨fd, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, ⟨e, he, rfl⟩, hfits, ht⟩ := lookupFun_fctx (r := r) (FB := FB) F h1
  have hty : (!callable e.2.type fty) = false := by
    cases e' : (!callable e.2.type fty)
    · rfl
    · simp only [e', ↓reduceIte] at h2; cases h2
  simp only [hty, Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  have hg := H.good e he
  have hfr := hg.frame
  have hfv' := hfv hw
  rw [hfv']
  have e1 : Stk.step (fctx ctx r) (.call fty fv RT STK) (mixB FB M F) =
      .ok (.run ⟨trFun ctx r e.2, (trFun ctx r e.2).body.entry, Raw.Regs.init⟩ RT STK,
        mixB FB (Raw.framed ctx e.2 M) F) := by
    simp only [Stk.step, hw, ↓reduceIte]
    rw [xlen_fctx, rbind_of ht]
    simp only [trFun_type, hty, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hfits' : M.frames + size ctx r e.2 ≤ ctx.platform.frameRoom := by
    have := hfits; unfold Raw.FrameFits at this; rw [hfr] at this; exact this
  have hX := H.fb
  have e2 := step_tp (c := fctx ctx r) (STK := STK) (MT := mixB FB (Raw.framed ctx e.2 M) F)
    (A := ⟨trFun ctx r e.2, (trFun ctx r e.2).body.entry, Raw.Regs.init⟩)
    (code_entry _ _) hT (by show _ < 2 ^ Raw.xlen ctx; omega)
    (T' := FB + M.frames + size ctx r e.2) (by simp only [lay_size]; omega)
    (by show _ < 2 ^ Raw.xlen ctx; omega)
  have hR1 := hR.scratch reserved_tp (by decide) (v := .int (FB + M.frames + size ctx r e.2)) rfl
  refine ⟨1, _, strict_cons_any rfl e1 hR.noAgg (strict_cons (n := 0) e2 hR1.noAgg rfl),
    hfit, ⟨F, rfl⟩, ?_, ?_⟩
  · show M.frames + ctx.platform.frame e.2.name ≤ _
    rw [hfr]; exact hfits'
  · refine SS.run (a := ⟨e.2, e.2.body.entry, Raw.Regs.init⟩) hg hR1 rfl
      (show FB + (M.frames + ctx.platform.frame e.2.name) = FB + M.frames + size ctx r e.2 by
        rw [hfr]; omega)
      ⟨fun _ _ _ => trivial, fun _ _ e => by cases e⟩ (hsk.agree fun _ _ _ => rfl)

/-- The step from a return to the caller (§6.8.6.4p3). -/
theorem sim_retst {R RT : Raw.Regs} {stk STK : List Stk.Activation} {M M' : Raw.Mem}
    {F : Nat → UInt8} {s' : Stk.State}
    (hR : RG ctx top R RT) (hT : RT Stk.tp = .int (FB + M.frames))
    (hsk : SK ctx r BE FB (mixB FB M F) (FB + M.frames) stk STK) (hfit : Fits FB M)
    (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.ret R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.ret RT STK) (mixB FB M F) := by
  generalize hB : FB + M.frames = B at hT hsk
  cases hsk with
  | nil => cases h
  | @cons a b stk STK hg hfs hsk' =>
    obtain ⟨rfl, hM⟩ := rpure_ok h
    rw [hM]
    have e1 : Stk.step (fctx ctx r) (.ret RT (tact ctx r a :: STK)) (mixB FB M F) =
        .ok (.run (tact ctx r a) RT STK, mixB FB M F) := rfl
    have hs : (Stk.strictLts (fctx ctx r)).step (Stk.State.ret RT (tact ctx r a :: STK),
        mixB FB M F) = .ok (.run (tact ctx r a) RT STK, mixB FB M F) := by
      simp only [Stk.strictLts, e1, Stk.State.regs, hR.noAgg, ↓reduceIte]
    exact ⟨0, _, (LTS.run_succ (L := Stk.strictLts (fctx ctx r)) rfl hs 0).trans rfl, hfit,
      ⟨F, rfl⟩, hroom, .run hg hR hT hB hfs hsk'⟩

/-! ## Running states -/

theorem sim_run (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat}
    {s' : Stk.State} (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) (hn : Stk.noAgg s'.regs = true) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  cases hc : a.fd.body.code[a.pc]? with
  | none => simp only [Stk.step, hc] at h; cases h
  | some i =>
    have hok := (hg.instr hc).1
    cases i with
    | jump n s => exact sim_jump hc hg hR hT hE hfs hsk hfit hroom h
    | alloc n s => exact sim_alloc hc hg hR hT hE hfs hsk hfit hroom h
    | cond t s1 s2 => exact sim_cond H hc hg hR hT hE hfs hsk hfit hroom h
    | jumpTable t cs d => exact sim_jumpTable H hc hg hR hT hE hfs hsk hfit hroom h
    | ret n t => exact sim_ret H hc hg hR hT hE hfs hsk hfit hroom h hn
    | copy d s n al nx => exact sim_copy H hc hg hR hT hE hfs hsk hfit hroom h
    | ldf => simp [instrOk] at hok
    | stf => simp [instrOk] at hok
    | unreachable => simp only [Stk.step, hc] at h; cases h
    | exit => exact sim_exit hc hR hfit hroom h
    | op o s =>
      cases o with
      | mv d x => exact sim_mv H hc hg hR hT hE hfs hsk hfit hroom h hn
      | call d fty f args => exact sim_callop H hc hg hR hT hE hfs hsk hfit hroom h
      | _ => exact sim_op H hc trivial (fun _ _ e => by cases e) hg hR hT hE hfs hsk hfit hroom h

/-! ## The simulation -/

/-- Related states end alike: `main` returns a word in `a0`. -/
theorem final_eq {s S : Stk.State} {M MT : Raw.Mem} (h : SS ctx r BE FB top M MT s S)
    (hp : ((Stk.strictLts ctx).final (s, M)).isSome ∨
      ∃ a', (Stk.strictLts ctx).step (s, M) = .ok a') :
    (Stk.strictLts (fctx ctx r)).final (S, MT) = (Stk.strictLts ctx).final (s, M) := by
  cases h with
  | run => rfl
  | call => rfl
  | ret hR hT hsk =>
    rename_i R RT stk STK
    generalize hB : FB + M.frames = B at hT hsk
    cases hsk with
    | cons => rfl
    | nil =>
      have hl := hR.regs (Abi.argReg 0) (by decide) reserved_a0
      show (match RT (Abi.argReg 0) with
          | .int n => some (ctx.dm.convert .int n)
          | _ => none) =
        (match R (Abi.argReg 0) with
          | .int n => some (ctx.dm.convert .int n)
          | _ => none)
      cases e : R (Abi.argReg 0) with
      | int n => rw [hl (by rw [e]; rfl), e]
      | agg _ =>
        exfalso
        rcases hp with hp | ⟨a', hp⟩
        · simp [Stk.strictLts, Stk.lts, e] at hp
        · simp only [Stk.strictLts, Stk.step, Raw.stuck] at hp; cases hp
      | undef =>
        exfalso
        rcases hp with hp | ⟨a', hp⟩
        · simp [Stk.strictLts, Stk.lts, e] at hp
        · simp only [Stk.strictLts, Stk.step, Raw.stuck] at hp; cases hp
  | halt hR =>
    rename_i R RT
    have hl := hR.regs (Abi.argReg 0) (by decide) reserved_a0
    show (match RT (Abi.argReg 0) with
        | .int n => some (ctx.dm.convert .int n)
        | _ => none) =
      (match R (Abi.argReg 0) with
        | .int n => some (ctx.dm.convert .int n)
        | _ => none)
    cases e : R (Abi.argReg 0) with
    | int n => rw [hl (by rw [e]; rfl), e]
    | agg _ =>
      exfalso
      rcases hp with hp | ⟨a', hp⟩
      · simp [Stk.strictLts, Stk.lts, e] at hp
      · simp only [Stk.strictLts, Stk.step, Raw.stuck] at hp; cases hp
    | undef =>
      exfalso
      rcases hp with hp | ⟨a', hp⟩
      · simp [Stk.strictLts, Stk.lts, e] at hp
      · simp only [Stk.strictLts, Stk.step, Raw.stuck] at hp; cases hp

/-- The forward simulation of the strict stack-pointer machine by itself
running the program with its slots in frames. -/
def frameSim (H : Hyp ctx r BE FB top) :
    FwdSim (Stk.strictLts ctx) (Stk.strictLts (fctx ctx r)) where
  R := SR ctx r BE FB top
  measure := fun _ => 0
  final := fun {a _} h hp => final_eq h.2.2.2 hp
  events := fun {a b} h => by
    obtain ⟨-, ⟨F, hF⟩, -⟩ := h
    show b.2.events.reverse = a.2.events.reverse
    rw [hF]
    rfl
  step := fun {a b a'} h _ hs => .inl (by
    obtain ⟨s, M⟩ := a
    obtain ⟨S, MT⟩ := b
    obtain ⟨s', M'⟩ := a'
    obtain ⟨hfit, ⟨F, hF⟩, hroom, hss⟩ := h
    simp only at hfit hF hroom hss
    subst hF
    have key : Stk.step ctx s M = .ok (s', M') ∧ Stk.noAgg s'.regs = true := by
      simp only [Stk.strictLts] at hs
      split at hs
      · rename_i s1 M1 e
        split at hs
        · cases hs; exact ⟨e, by assumption⟩
        · cases hs
      · cases hs
    obtain ⟨hs', hn⟩ := key
    cases hss with
    | run hg hR hT hE hfs hsk => exact sim_run H hg hR hT hE hfs hsk hfit hroom hs' hn
    | call hR hT hfv hsk => exact sim_call H hR hT hfv hsk hfit hs'
    | ret hR hT hsk => exact sim_retst hR hT hsk hfit hroom hs'
    | halt => cases hs')

end safecc.Compiler.FrameProof
