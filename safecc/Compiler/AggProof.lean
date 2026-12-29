-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AggRun
import safecc.Compiler.StackProof

/-!
# Pass 8, struct values: the proof

The translation of `Agg` keeps the behaviour of a program on the
stack-pointer machine. A step of the source from related states is matched
by one step of the target (`aggSim`): runs follow `step_run`, calls
`step_call` and returns `step_ret`. Struct values the source holds in
registers lie, in the target, in the registers' buffers from `gp`, which
start-up sets to the top of the stack (`Stk.runProgram`); the memory below
the top is the same. No register of the target holds a struct value
(`LR`), so the target runs strictly (`Stk.strictLts`), as the passes after
this one need.

As for the other passes, the theorem `agg_correct` says that a program
whose run does not fail keeps its exit status, trace, divergence and trace
prefixes (§5.1.2.3p6).
-/

namespace safecc.Compiler.AggProof

open safecc.C (callable sameSlot sameSlots sameSlot_ptr sameSlot_eq sameSlots_length Ident CType Ctx Slot Placement AllocId Mem Pointer Platform startProgram mainType)
open Agg (Kind KMap)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok lookupFun_of run_one safe_step
  stk_eventsGrow start_stack sp_def low_le_init)

variable {sz : CType → Nat} {dk : Kind} {al : CType → Nat} {Z top : Nat} {mn : Ident} {ctx : Ctx Stk.Graph}

/-! ## Calls and returns -/

/-- The function at an address in the target is the translated one
(§6.5.2.2p1). -/
theorem lookupFun_tctx {a : Nat} {M M1 : Raw.Mem} {f : Stk.FunDef}
    (B : Nat → UInt8) (h : Raw.lookupFun ctx a M = .ok (f, M1)) :
    M1 = Raw.framed ctx f M ∧ (∃ e ∈ ctx.funcs, e.2 = f) ∧
      Raw.lookupFun (tctx sz dk al Z ctx) a (mixB top M B) = .ok (trFun sz dk al Z f, mixB top M1 B) := by
  obtain ⟨id, hl, hc, rfl⟩ := Raw.lookupFun_ok h
  refine ⟨rfl, ⟨_, List.mem_of_find?_eq_some hl, rfl⟩, ?_⟩
  refine Raw.lookupFun_of (id := id) ?_ hc
  simp only [tctx, List.find?_map, Function.comp_def]
  exact congrArg (Option.map _) hl

/-- A type that may stand for another has its representation (§6.2.5p28). -/
theorem kindOf_same {t u : CType} (h : sameSlot t u = true) : Agg.kindOf sz t = Agg.kindOf sz u := by
  by_cases hp : ∃ q a, u = .pointer q a
  · obtain ⟨q, a, rfl⟩ := hp
    obtain ⟨q', a', rfl⟩ := sameSlot_ptr h
    rfl
  · rw [sameSlot_eq h fun q a e => hp ⟨q, a, e⟩]

theorem getElem?_same : ∀ {ps qs : List CType}, sameSlots ps qs = true → ∀ i : Nat,
    (ps[i]? = none ∧ qs[i]? = none) ∨ ∃ t u, ps[i]? = some t ∧ qs[i]? = some u ∧ sameSlot t u = true
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | t :: _, u :: _, h, i => by
    simp only [sameSlots, Bool.and_eq_true] at h
    cases i with
    | zero => exact .inr ⟨t, u, rfl, rfl, h.1⟩
    | succ i => simpa using getElem?_same h.2 i
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [sameSlots] at h

theorem isComposite_same {t u : CType} (h : sameSlot t u = true) : Agg.isComposite t = Agg.isComposite u := by
  by_cases hp : ∃ q a, u = .pointer q a
  · obtain ⟨q, a, rfl⟩ := hp
    obtain ⟨q', a', rfl⟩ := sameSlot_ptr h
    rfl
  · rw [sameSlot_eq h fun q a e => hp ⟨q, a, e⟩]

/-- So the registers hold the same kinds at the entry of the function. -/
theorem entryKinds_same {ps qs : List CType} (h : sameSlots ps qs = true) (N : Nat) :
    Agg.entryKinds sz dk N ps = Agg.entryKinds sz dk N qs := by
  unfold Agg.entryKinds
  rw [sameSlots_length h]
  refine List.map_congr_left fun l _ => ?_
  rcases getElem?_same h (l - 10) with ⟨h1, h2⟩ | ⟨t, u, h1, h2, h3⟩
  · rw [h1, h2]
  · simp only [h1, h2, isComposite_same h3, kindOf_same (sz := sz) h3]

/-- The step from a call (§6.5.2.2p9): the callee's entry kinds hold. -/
theorem step_call (hctx : ∀ e ∈ ctx.funcs, Ok sz dk Z ctx.mainName e.2)
    {r : CType} {ps : List CType} {va : Bool} {fv fv' : Raw.Val} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {B : Nat → UInt8} {s' : Stk.State}
    (hfv : fv.isWord = true → fv' = fv)
    (hR : RR Z top (mixB top M B) (Agg.entryKinds sz dk 32 ps) R RT)
    (hSK : SK sz dk al Z ctx.mainName (Agg.kindOf sz r) stk STK) (hf : Fits top M)
    (h : Stk.step ctx (.call (.function r ps va) fv R stk) M = .ok (s', M')) :
    Post sz dk al Z top ctx.mainName ctx s' M' (.call (.function r ps va) fv' RT STK) (mixB top M B) := by
  dsimp only [Stk.step] at h
  cases hw : fv.isWord
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; cases h
  cases hfv hw
  simp only [hw, ↓reduceIte] at h
  obtain ⟨fd, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, ⟨e, he, rfl⟩, ht⟩ := lookupFun_tctx (sz := sz) (dk := dk) (al := al) (Z := Z) (top := top) B h1
  have hty : (!callable e.2.type (.function r ps va)) = false := by
    cases e' : (!callable e.2.type (.function r ps va))
    · rfl
    · simp only [e', ↓reduceIte] at h2; cases h2
  simp only [hty, Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  have hok := hctx e he
  have hcl : callable e.2.type (.function r ps va) = true := by simpa using hty
  simp only [safecc.C.Fun.type, callable, Bool.and_eq_true] at hcl
  rw [← kindOf_same hcl.1.1] at hSK
  rw [← entryKinds_same hcl.1.2 32] at hR
  obtain ⟨K0, hK0, hle0⟩ := hok.entry
  unfold Post
  dsimp only [Stk.step]
  simp only [hw, ↓reduceIte]
  rw [xlen_tctx, rbind_of ht]
  simp only [trFun_type, hty, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, rfl, hf, ⟨B, rfl⟩, ?_⟩
  refine SS.run (a := ⟨e.2, e.2.body.entry, Raw.Regs.init⟩) hok hK0
    (hR.mono fun l hl _ => ?_) (fun l hl => ?_) hSK
  · rw [← entryKinds_reg sz _ _ hl (le_width _)]
    exact KMap.le_get hle0 l
  · have h1 := KMap.le_get hle0 l
    refine SL.mono (k := .word) ⟨rfl, rfl⟩ ?_
    by_cases hw : l < Agg.width e.2.body
    · rw [KMap.get_of_lt _ (by simpa [Agg.entryKinds] using hw)] at h1
      simpa [Agg.entryKinds, show 32 ≤ l from hl] using h1
    · rw [KMap.get_of_ge _ (by simp [Agg.entryKinds]; omega)] at h1
      rcases Kind.le_cases h1 with h | h <;> rw [h] <;> exact Kind.le_any _

/-- The step from a return (§6.8.6.4p3): the caller's kinds hold. -/
theorem step_ret {rk : Kind} {R RT : Raw.Regs} {stk STK : List Stk.Activation}
    {M M' : Raw.Mem} {B : Nat → UInt8} {s' : Stk.State}
    (hR : RR Z top (mixB top M B) (retKinds dk rk) R RT) (hSK : SK sz dk al Z ctx.mainName rk stk STK)
    (hf : Fits top M) (h : Stk.step ctx (.ret R stk) M = .ok (s', M')) :
    Post sz dk al Z top ctx.mainName ctx s' M' (.ret RT STK) (mixB top M B) := by
  cases hSK with
  | nil => cases h
  | cons hfr hSK =>
    rename_i a A _ _
    obtain ⟨AF, AP, AS⟩ := A
    obtain ⟨rfl, rfl, hok, K, hK, hle, hS⟩ := hfr
    obtain ⟨rfl, rfl⟩ := rpure_ok h
    exact ⟨_, _, rfl, hf, ⟨B, rfl⟩, .run hok hK (hR.mono hle) hS hSK⟩

/-! ## The simulation -/

/-- Related states end alike: `main` returns a word in `a0`. -/
theorem final_eq {s S : Stk.State} {MT : Raw.Mem} (h : SS sz dk al Z mn top MT s S) (M : Raw.Mem) :
    (Stk.lts (tctx sz dk al Z ctx)).final (S, MT) = (Stk.lts ctx).final (s, M) := by
  cases h with
  | run => rfl
  | call => rfl
  | ret hR hSK =>
    cases hSK with
    | nil =>
      have h0 := hR.2 (Abi.argReg 0) (by decide) (by decide)
      rw [retKinds_get _ _ (by decide)] at h0
      simp only [beq_self_eq_true, ↓reduceIte] at h0
      simp only [Stk.lts]
      rw [h0.2]
      rfl
    | cons => rfl

/-- No register of the target holds a struct value. -/
theorem RR.noAgg {MT : Raw.Mem} {K : KMap} {R RT : Raw.Regs} (h : RR Z top MT K R RT) :
    Stk.noAgg RT = true := by
  unfold Stk.noAgg
  refine List.all_eq_true.2 fun l hl => ?_
  have hl := List.mem_range.1 hl
  by_cases hg : l = Stk.gp
  · subst hg; rw [h.1]
  · have := (h.2 l hl hg).tgt
    revert this
    cases RT l <;> simp [isAgg]

theorem SS.noAgg {MT : Raw.Mem} {s S : Stk.State} (h : SS sz dk al Z mn top MT s S) :
    Stk.noAgg S.regs = true := by
  cases h with
  | run _ _ hR => exact hR.noAgg
  | call _ _ hR => exact hR.noAgg
  | ret hR => exact hR.noAgg

/-- A step of the target that ends related to the source is a step of the
strict machine. -/
theorem strict_step {S S' : Stk.State} {MT MT' : Raw.Mem} {s' : Stk.State} {M' : Raw.Mem}
    (e : Stk.step (tctx sz dk al Z ctx) S MT = .ok (S', MT')) (hr : SR sz dk al Z mn top (s', M') (S', MT')) :
    (Stk.strictLts (tctx sz dk al Z ctx)).step (S, MT) = .ok (S', MT') := by
  simp only [Stk.strictLts, e, hr.2.2.noAgg, ↓reduceIte]

/-- The strict machine's trace only grows. -/
theorem strict_eventsGrow (ctx : Ctx Stk.Graph) : (Stk.strictLts ctx).EventsGrow := by
  intro s s' h
  simp only [Stk.strictLts] at h
  split at h
  · split at h
    · cases h
      rename_i e _
      exact stk_eventsGrow ctx _ _ e
    · cases h
  · cases h

section Sim

variable (hsz : ∀ ty s a, safecc.C.sizeAlign ctx.dm ctx.tenv ty = some (s, a) → sz ty = s)
  (hal : ∀ ty s a, safecc.C.sizeAlign ctx.dm ctx.tenv ty = some (s, a) → al ty = a)
  (hctx : ∀ e ∈ ctx.funcs, Ok sz dk Z ctx.mainName e.2)

/-- The forward simulation of the stack-pointer machine by itself running
the translated program, with the registers' struct values in buffers: the
target runs strictly, as no register of it receives a struct value. -/
def aggSim : FwdSim (Stk.lts ctx) (Stk.strictLts (tctx sz dk al Z ctx)) where
  R := SR sz dk al Z ctx.mainName top
  measure := fun _ => 0
  final := fun {a _} h _ => final_eq h.2.2 a.2
  events := fun {a b} h => by
    obtain ⟨-, ⟨B, hB⟩, -⟩ := h
    show b.2.events.reverse = a.2.events.reverse
    rw [hB]
    rfl
  step := fun {a b a'} h hfin hs => .inl (by
    obtain ⟨s, M⟩ := a
    obtain ⟨S, MT⟩ := b
    obtain ⟨s', M'⟩ := a'
    obtain ⟨hf, ⟨B, hB⟩, hss⟩ := h
    simp only at hf hB hss
    subst hB
    have hs' : Stk.step ctx s M = .ok (s', M') := hs
    have hfb : (Stk.strictLts (tctx sz dk al Z ctx)).final (S, mixB top M B) = none := by
      show (Stk.lts (tctx sz dk al Z ctx)).final (S, mixB top M B) = none
      rw [final_eq hss M]; exact hfin
    have key : Post sz dk al Z top ctx.mainName ctx s' M' S (mixB top M B) := by
      cases hss with
      | run hok hK hR hS hSK => exact step_run hsz hal hok hK hR hS hSK hf hs'
      | call hfty hfv hR hSK => subst hfty; exact step_call hctx hfv hR hSK hf hs'
      | ret hR hSK => exact step_ret hR hSK hf hs'
    obtain ⟨S', MT', e, hr⟩ := key
    exact ⟨0, (S', MT'), by rw [LTS.run_succ hfb (strict_step e hr)]; rfl, hr⟩)

end Sim

/-! ## The theorem -/

/-- Start-up takes the name of `main` from the program. -/
theorem start_main {B : Type} {t : safecc.Target} {prog : safecc.C.Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    ctx.mainName = prog.main := by
  unfold startProgram safecc.C.initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  cases hr
  split at h
  · cases h; rfl
  · cases h

theorem funcs_agg (ids : List AllocId) (fs : List Stk.FunDef) :
    (ids.zip fs.reverse).map (fun e => (e.1, trFun sz dk al Z e.2)) =
      ids.zip (fs.map (trFun sz dk al Z)).reverse := by
  rw [← List.map_reverse, List.zip_map_right]
  rfl

/-- The translated program starts up as the original, with the translated
functions. -/
theorem startProgram_agg (sz : CType → Nat) (dk : Kind) (al : CType → Nat) (Z : Nat) (t : safecc.Target) (prog : Stk.Program)
    (pf : Platform) :
    startProgram t { prog with funs := prog.funs.map (trFun sz dk al Z) } pf =
      (fun (r : Ctx Stk.Graph × Mem × Pointer) => (tctx sz dk al Z r.1, r.2.1, r.2.2)) <$>
        startProgram t prog pf := by
  have hn : (prog.funs.map (trFun sz dk al Z)).map (·.name) = prog.funs.map (·.name) := by
    simp [trFun, Function.comp_def]
  simp only [startProgram, safecc.C.initProgram, hn]
  cases safecc.C.startup t.dataModel t.xlen prog.composites prog.globals
    (prog.funs.map (·.name)) pf with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    simp only [tctx]
    split <;> simp only [funcs_agg]

/-- **The struct-value pass is correct.** If start-up succeeds and the run
of `main` on the stack-pointer machine does not fail, the translated
program starts up alike and, run strictly with `gp` at the top of the
stack, does not fail either; it terminates exactly when the source does, with the same
exit status and trace, and otherwise produces the same trace prefixes. -/
theorem agg_correct {t : safecc.Target} {prog prog' : Stk.Program} {pf : Platform}
    {top : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer}
    (htr : Agg.trProg t prog = .ok prog')
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (Stk.lts ctx).Safe (.call mainType (.int p.addr)
      (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
      Stk.initMem m (Placement.sp top m.slots))) :
    startProgram t prog' (Stk.stackPlatform pf top) =
      .ok (tctx (Stack.sizeOf t prog.composites) (Agg.dkOf prog) (Agg.alignOf t prog.composites)
        (Agg.maxSize (Stack.sizeOf t prog.composites) prog.composites) ctx, m, p) ∧
    (Stk.strictLts (tctx (Stack.sizeOf t prog.composites) (Agg.dkOf prog) (Agg.alignOf t prog.composites)
        (Agg.maxSize (Stack.sizeOf t prog.composites) prog.composites) ctx)).Safe
      (.call mainType (.int p.addr) ((Raw.Regs.init.set Stk.sp
        (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) ∧
    (∀ v tr, (Stk.lts ctx).Terminates (.call mainType (.int p.addr)
        (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) v tr ↔
      (Stk.strictLts (tctx (Stack.sizeOf t prog.composites) (Agg.dkOf prog) (Agg.alignOf t prog.composites)
        (Agg.maxSize (Stack.sizeOf t prog.composites) prog.composites) ctx)).Terminates
        (.call mainType (.int p.addr) ((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
          Stk.initMem m (Placement.sp top m.slots)) v tr) ∧
    ((Stk.lts ctx).Diverges (.call mainType (.int p.addr)
        (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) ↔
      (Stk.strictLts (tctx (Stack.sizeOf t prog.composites) (Agg.dkOf prog) (Agg.alignOf t prog.composites)
        (Agg.maxSize (Stack.sizeOf t prog.composites) prog.composites) ctx)).Diverges
        (.call mainType (.int p.addr) ((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
          Stk.initMem m (Placement.sp top m.slots))) ∧
    (∀ tr, (Stk.lts ctx).Observes (.call mainType (.int p.addr)
        (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) tr ↔
      (Stk.strictLts (tctx (Stack.sizeOf t prog.composites) (Agg.dkOf prog) (Agg.alignOf t prog.composites)
        (Agg.maxSize (Stack.sizeOf t prog.composites) prog.composites) ctx)).Observes
        (.call mainType (.int p.addr) ((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
          Stk.initMem m (Placement.sp top m.slots)) tr) := by
  unfold Agg.trProg at htr
  dsimp only at htr
  generalize hsz : Stack.sizeOf t prog.composites = sz at htr ⊢
  generalize hZ : Agg.maxSize sz prog.composites = Z at htr ⊢
  generalize hal : Agg.alignOf t prog.composites = al at htr ⊢
  generalize hdk : Agg.dkOf prog = dk at htr ⊢
  cases hfind : prog.funs.find? fun f =>
      !(Agg.mainOk prog.main f && Agg.check sz dk Z f (Agg.kinds sz dk f)) with
  | some f => simp only [hfind, reduceCtorEq] at htr
  | none =>
  simp only [hfind, Except.ok.injEq] at htr
  subst htr
  have hok0 : ∀ f ∈ prog.funs, Ok sz dk Z ctx.mainName f := by
    intro f hf
    have := List.find?_eq_none.1 hfind f hf
    rw [start_main h]
    simpa [Ok] using this
  obtain ⟨hai, -, hmem, hdm, htenv⟩ := start_stack h
  have hstart : startProgram t { prog with funs := prog.funs.map (trFun sz dk al Z) }
      (Stk.stackPlatform pf top) = .ok (tctx sz dk al Z ctx, m, p) := by
    rw [startProgram_agg, h]
    rfl
  have hsz' : ∀ ty s a, safecc.C.sizeAlign ctx.dm ctx.tenv ty = some (s, a) → sz ty = s := by
    intro ty s a e
    rw [← hsz]
    unfold Stack.sizeOf
    rw [← htenv, ← hdm, e]
    rfl
  have hal' : ∀ ty s a, safecc.C.sizeAlign ctx.dm ctx.tenv ty = some (s, a) → al ty = a := by
    intro ty s a e
    rw [← hal]
    unfold Agg.alignOf
    rw [← htenv, ← hdm, e]
    rfl
  have hctx : ∀ e ∈ ctx.funcs, Ok sz dk Z ctx.mainName e.2 := fun e he => hok0 _ (hmem e he)
  have hrel : SR sz dk al Z ctx.mainName top
      (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots))
      (.call mainType (.int p.addr) ((Raw.Regs.init.set Stk.sp
        (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) := by
    refine ⟨⟨?_, ?_⟩, ⟨_, (mixB_self _).symm⟩, .call rfl (fun _ => rfl) ⟨?_, fun l hl hg => ?_⟩ .nil⟩
    · show Placement.sp top m.slots ≤ top
      rw [sp_def]
      exact Nat.le_trans (low_le_init _ _) (Nat.div_mul_le_self top 16)
    · exact fun i s hs hf => hai.objs hs hf
    · simp [Raw.Regs.set]
    · have hv : ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
          (.int top)) l = (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) l := by
        simp [Raw.Regs.set, hg]
      have hna : isAgg ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) l) =
          false := by
        simp only [Raw.Regs.set]
        split <;> rfl
      cases hk : (Agg.entryKinds sz dk 32 []).get l with
      | word => exact ⟨hna, hv⟩
      | any => exact ⟨by rw [hv]; exact hna, fun _ => hv⟩
      | agg n =>
        exfalso
        rw [KMap.get_of_lt _ (by simp [Agg.entryKinds, hl])] at hk
        simp only [Agg.entryKinds, List.getElem_map, List.getElem_range] at hk
        have hd : dk ≠ .agg n := by
          rw [← hdk]
          unfold Agg.dkOf
          split <;> nofun
        split at hk
        · cases hk
        · split at hk
          · simp at hk; exact hd hk
          · exact hd hk
  exact ⟨hstart, (aggSim hsz' hal' hctx).preserves (strict_eventsGrow _) hrel hsafe⟩

end safecc.Compiler.AggProof
