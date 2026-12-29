-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelStart
import safecc.Compiler.AllocProof
import safecc.Compiler.SimplifyProof
import safecc.Compiler.CoalesceProof
import safecc.Compiler.CallConvProof
import safecc.Compiler.EraseProof
import safecc.Compiler.StackProof
import safecc.Compiler.AggProof
import safecc.Compiler.FrameStart
import safecc.Compiler.EmitThm
import safecc.Compiler.EmitStart
import safecc.Compiler.EmitElfProof
import safecc.Compiler.EmitExit

/-!
# The back end: passes 4 to 10, behind any front

The passes from the control-flow graphs to the RISC-V code, composed, as
`safecc.Compiler.Pipeline` composes them behind passes 1, 3 and 2. Here the
graphs come from *any* front: a transition system `A` and a state `a` of
it that the graph program refines (`Front`). Every theorem then relates
the output of its passes to `A` from `a`.

The compiler has two fronts. The plain one is passes 1, 3 and 2 from the C
machine (`Pipeline.toCfgReg_correct`); the checked one adds the run-time
checks of pass 3b and starts from the C machine with the checked semantics
(`Pipeline.toCfgChecked_correct`). The theorems of `Pipeline` are those of
this file behind the plain front; what each says is described there.
-/

namespace safecc.Compiler.Back

open safecc.C
open safecc.C.Interp

/-- What a front establishes: `B` from `b` does not fail, terminates
exactly when `A` from `a` does, with the same exit status and trace, and
otherwise produces the same trace prefixes. -/
def Front (A : LTS) (a : A.S) (B : LTS) (b : B.S) : Prop :=
  B.Safe b ∧ (∀ v tr, A.Terminates a v tr ↔ B.Terminates b v tr) ∧
    (A.Diverges a ↔ B.Diverges b) ∧ ∀ tr, A.Observes a tr ↔ B.Observes b tr

/-- Passes 4, 4b and 4c: from the graphs to the selection language,
simplified. -/
def toSel (t : safecc.Target) (cp : Cfg.Program) : Sel.Program :=
  Coalesce.trProg (Simplify.trProg t.xlen t.dataModel (Select.trProg t cp))

/-- The context the program of `toSel` runs in. -/
def selCtx (t : safecc.Target) (ctx : Ctx Cfg.Graph) : Ctx Sel.Graph :=
  CoalesceProof.tctx (SimplifyProof.tctx t.xlen t.dataModel (SelCorrect.sctx ctx t.xlen))

/-- `Pipeline.toSel_correct` for the graphs of any front (`Front`). -/
theorem toSel_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {pf : Platform}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (h : startProgram t cp pf = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    startProgram t (toSel t cp) pf = .ok (selCtx t ctx, m, p) ∧
    (Sel.lts (selCtx t ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Sel.lts (selCtx t ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    (A.Diverges a ↔
      (Sel.lts (selCtx t ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, A.Observes a tr ↔
      (Sel.lts (selCtx t ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨s1, t1, d1, o1⟩ := hfront
  obtain ⟨h2, s2, t2, d2, o2⟩ := SelStart.sel_correct ht hsup h s1
  obtain ⟨h3, s3, t3, d3, o3⟩ := SimplifyProof.simplify_correct ht h2 s2
  obtain ⟨h4, s4, t4, d4, o4⟩ := CoalesceProof.coalesce_correct h3 s3
  exact ⟨h4, s4, fun v tr => (((t1 v tr).trans (t2 v tr)).trans (t3 v tr)).trans (t4 v tr),
    ((d1.trans d2).trans d3).trans d4, fun tr => (((o1 tr).trans (o2 tr)).trans (o3 tr)).trans (o4 tr)⟩

/-- Passes 4 and 5: to the location language. Fails if the allocation of
some function does not pass its check. -/
def toLoc (t : safecc.Target) (cp : Cfg.Program) : Except String Sel.Program :=
  Allocate.trProg (toSel t cp)

/-- The context the program of `toLoc` runs in. -/
def locCtx (t : safecc.Target) (ctx : Ctx Cfg.Graph) : Ctx Sel.Graph :=
  AllocProof.tctx (selCtx t ctx)

/-- `Pipeline.toLoc_correct` for the graphs of any front (`Front`). -/
theorem toLoc_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {pf : Platform} {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (cp) = true)
    (hloc : toLoc t cp = .ok prog')
    (h : startProgram t cp pf = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (locCtx t ctx, m, p) ∧
    (Loc.lts (locCtx t ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Loc.lts (locCtx t ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    (A.Diverges a ↔
      (Loc.lts (locCtx t ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, A.Observes a tr ↔
      (Loc.lts (locCtx t ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := toSel_correct ht hsup h hfront
  obtain ⟨h2, s2, t2, d2, o2⟩ := AllocProof.alloc_correct hloc h1 s1
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- Passes 4 to 6: to the calling-convention language.
Fails if the allocation or the calling convention of some function fails
its check. -/
def toAbi (t : safecc.Target) (cp : Cfg.Program) : Except String Sel.Program :=
  toLoc t cp >>= CallConv.trProg

/-- The context the program of `toAbi` runs in. -/
def abiCtx (t : safecc.Target) (ctx : Ctx Cfg.Graph) : Ctx Sel.Graph :=
  CallConvProof.tctx (locCtx t ctx)

/-- `Pipeline.toAbi_correct` for the graphs of any front (`Front`). -/
theorem toAbi_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {pf : Platform} {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog')
    (h : startProgram t cp pf = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (abiCtx t ctx, m, p) ∧
    (Abi.lts (abiCtx t ctx)).Safe (.call mainType (.ptr p) Sel.Regs.init [], m) ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Abi.lts (abiCtx t ctx)).Terminates (.call mainType (.ptr p) Sel.Regs.init [], m) v tr) ∧
    (A.Diverges a ↔
      (Abi.lts (abiCtx t ctx)).Diverges (.call mainType (.ptr p) Sel.Regs.init [], m)) ∧
    (∀ tr, A.Observes a tr ↔
      (Abi.lts (abiCtx t ctx)).Observes (.call mainType (.ptr p) Sel.Regs.init [], m) tr) := by
  unfold toAbi at habi
  cases hloc : toLoc t cp with
  | error e => rw [hloc] at habi; cases habi
  | ok lprog =>
  rw [hloc] at habi
  obtain ⟨h1, s1, t1, d1, o1⟩ := toLoc_correct ht hsup hloc h hfront
  obtain ⟨h2, s2, t2, d2, o2⟩ := CallConvProof.callconv_correct habi h1 s1
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- `Pipeline.toRaw_correct` for the graphs of any front (`Front`). -/
theorem toRaw_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {pf : Platform} {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog')
    (h : startProgram t cp pf = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (abiCtx t ctx, m, p) ∧
    (Raw.lts (abiCtx t ctx)).Safe (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Raw.lts (abiCtx t ctx)).Terminates (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)
        v tr) ∧
    (A.Diverges a ↔
      (Raw.lts (abiCtx t ctx)).Diverges (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)) ∧
    (∀ tr, A.Observes a tr ↔
      (Raw.lts (abiCtx t ctx)).Observes (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)
        tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := toAbi_correct ht hsup habi h hfront
  obtain ⟨s2, t2, d2, o2⟩ := Erase.erase_correct ht h1 s1
  exact ⟨h1, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- Passes 4 to 8: to the stack-pointer language. Fails if the
allocation, the calling convention or the layout of some function fails its
check. -/
def toStk (t : safecc.Target) (cp : Cfg.Program) : Except String Stk.Program :=
  toAbi t cp >>= Stack.trProg t

/-- `Pipeline.toStk_correct` for the graphs of any front (`Front`). -/
theorem toStk_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' : Stk.Program} {pf : Platform} {top : Nat} {ctx : Ctx Cfg.Graph} {m : Mem}
    {p : Pointer} (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog'' (Stk.stackPlatform pf top) =
      .ok (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx), m, p) ∧
    (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Safe
      (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Terminates
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots)) v tr) ∧
    (A.Diverges a ↔
      (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Diverges
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots))) ∧
    (∀ tr, A.Observes a tr ↔
      (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Observes
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots)) tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := toRaw_correct ht hsup habi h hfront
  obtain ⟨h2, s2, t2, d2, o2⟩ := StackProof.stack_correct hstk h1 s1
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- Passes 4 to 8 with its second part: struct values out of registers.
Fails if a check of passes 5, 6 or 8 fails. -/
def toAgg (t : safecc.Target) (cp : Cfg.Program) : Except String Stk.Program :=
  toStk t cp >>= Agg.trProg t

/-- `Pipeline.toAgg_correct` for the graphs of any front (`Front`). -/
theorem toAgg_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA : Stk.Program} {pf : Platform} {top : Nat} {ctx : Ctx Cfg.Graph}
    {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    let sz := Stack.sizeOf t prog''.composites
    let actx := AggProof.tctx sz (Agg.dkOf prog'') (Agg.alignOf t prog''.composites) (Agg.maxSize sz prog''.composites)
      (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))
    let s0 : Stk.State × Raw.Mem := (.call mainType (.int p.addr)
      ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
      Stk.initMem m (Placement.sp top m.slots))
    startProgram t progA (Stk.stackPlatform pf top) = .ok (actx, m, p) ∧
    (Stk.strictLts actx).Safe s0 ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Stk.strictLts actx).Terminates s0 v tr) ∧
    (A.Diverges a ↔ (Stk.strictLts actx).Diverges s0) ∧
    (∀ tr, A.Observes a tr ↔
      (Stk.strictLts actx).Observes s0 tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := toStk_correct ht hsup habi hstk h hfront
  obtain ⟨h2, s2, t2, d2, o2⟩ := AggProof.agg_correct hagg h1 s1
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- Passes 4 to 9: the slots of every activation in its frame. Fails if a
check of passes 5, 6, 8 or 9 fails. -/
def toFrame (t : safecc.Target) (cp : Cfg.Program) : Except String Stk.Program :=
  toAgg t cp >>= Frame.trProg t

/-- `Pipeline.toFrame_correct` for the graphs of any front (`Front`). -/
theorem toFrame_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top FB : Nat} {ctx : Ctx Cfg.Graph}
    {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hX : FB + pf.frameRoom < 2 ^ t.xlen)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    let sz := Stack.sizeOf t prog''.composites
    let actx := AggProof.tctx sz (Agg.dkOf prog'') (Agg.alignOf t prog''.composites) (Agg.maxSize sz prog''.composites)
      (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))
    let fctx := FrameProof.fctx actx (Frame.room t.dataModel.sizeofPointer progA)
    let s0 : Stk.State × Raw.Mem := (.call mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set
        Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    startProgram t progF (Stk.stackPlatform pf top) = .ok (fctx, m, p) ∧
    (Stk.strictLts fctx).Safe s0 ∧
    (∀ v tr, A.Terminates a v tr ↔
      (Stk.strictLts fctx).Terminates s0 v tr) ∧
    (A.Diverges a ↔ (Stk.strictLts fctx).Diverges s0) ∧
    (∀ tr, A.Observes a tr ↔
      (Stk.strictLts fctx).Observes s0 tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := toAgg_correct ht hsup habi hstk hagg h hfront
  obtain ⟨h2, s2, t2, d2, o2⟩ := FrameProof.frame_correct ht hfr hpf hfb hX h1 s1
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- `Pipeline.toRv_of` for the graphs of any front (`Front`). -/
theorem toRv_of {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {H : Nat} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m))
    (L : LTS) (r0 : L.S)
    (hE : ∀ s0 : Stk.State × Raw.Mem, s0 = (.call mainType (.int p'.addr)
        (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m'.slots))).set Stk.gp
          (.int top)).set Stk.tp (.int FB)) [],
        Stk.initMem m' (Placement.sp top m'.slots)) →
      (EmitProof.srcLts ctx').Safe s0 →
      L.Safe r0 ∧
      (∀ v tr, (EmitProof.srcLts ctx').Terminates s0 v tr ↔ L.Terminates r0 v tr) ∧
      ((EmitProof.srcLts ctx').Diverges s0 ↔ L.Diverges r0) ∧
      (∀ tr, (EmitProof.srcLts ctx').Observes s0 tr ↔ L.Observes r0 tr)) :
    L.Safe r0 ∧
    (∀ v tr, L.Terminates r0 v tr ↔
      ∃ tr0, A.Terminates a v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    (A.Diverges a ↔ L.Diverges r0) ∧
    (∀ tr, L.Observes r0 tr ↔
      ∃ tr0, A.Observes a tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := toFrame_correct ht hsup habi hstk hagg hfr hpf hfb
    (by omega) h hfront
  obtain ⟨-, hst, -, -, -, -, -⟩ := EmitProof.linkProgram_ok hl
  have hπ : deviceEvents ctx'.platform = deviceEvents pf := by
    rw [(FrameProof.start_platform hst).1]; rfl
  rw [h1] at hst
  cases hst
  obtain ⟨es, et, ed, eo⟩ := hE _ rfl (LTS.safe_mapEvents.2 s1)
  refine ⟨es, fun v tr => ?_, d1.trans (LTS.diverges_mapEvents.symm.trans ed), fun tr => ?_⟩
  · refine (et v tr).symm.trans (LTS.terminates_mapEvents.trans ?_)
    rw [hπ]
    exact ⟨fun ⟨tr0, h0, he⟩ => ⟨tr0, (t1 v tr0).2 h0, he⟩,
      fun ⟨tr0, h0, he⟩ => ⟨tr0, (t1 v tr0).1 h0, he⟩⟩
  · refine (eo tr).symm.trans (LTS.observes_mapEvents.trans ?_)
    rw [hπ]
    constructor
    · rintro ⟨n, s', hr, hp⟩
      exact ⟨_, (o1 _).2 ⟨n, s', hr, List.prefix_refl _⟩, hp⟩
    · rintro ⟨tr0, ho, hp⟩
      obtain ⟨n, s', hr, l, hl'⟩ := (o1 tr0).1 ho
      refine ⟨n, s', hr, hp.trans ?_⟩
      rw [← hl']
      unfold deviceEvents
      rw [List.filterMap_append]
      exact List.prefix_append _ _

/-- `Pipeline.toRv_correct` for the graphs of any front (`Front`). -/
theorem toRv_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {H : Nat} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m)) :
    let r0 := Emit.initState m' c top FB p'.addr
    let L := Rv.flts (c.cfg t ctx' V)
    L.Safe r0 ∧
    (∀ v tr, L.Terminates r0 v tr ↔
      ∃ tr0, A.Terminates a v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    (A.Diverges a ↔ L.Diverges r0) ∧
    (∀ tr, L.Observes r0 tr ↔
      ∃ tr0, A.Observes a tr0 ∧
        tr <+: deviceEvents pf tr0) :=
  toRv_of ht hsup habi hstk hagg hfr hl hpf hfb hfit h hfront _ _ fun _ e hs =>
    e ▸ EmitProof.emit_correct_fetch ht hl hbuf hfit hdev htb hram (e ▸ hs)

/-- `Pipeline.toRv_start_correct` for the graphs of any front (`Front`). -/
theorem toRv_start_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {τ : Bool} {H : Nat} {is : List Rv.Instr}
    (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (his : is = Emit.startOf t m' top FB p'.addr) (hlen : 4 * is.length ≤ H)
    (hval : ∀ i ∈ is, i.valid t.xlen = true)
    (hvac : ∀ a, H - 4 * is.length ≤ a → a < H → V a = true)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m))
    {s : Rv.State} (hpc : s.pc = H - 4 * is.length) (hev : s.events = [])
    (hmem : ∀ a, V a = false → s.mem a = (Emit.initState m' c top FB p'.addr).mem a)
    (hcode : Rv.Loaded (c.startCfg t ctx' is V) s) :
    let L := Rv.flts ((c.startCfg t ctx' is V).withAligned τ)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, A.Terminates a v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    (A.Diverges a ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, A.Observes a tr0 ∧
        tr <+: deviceEvents pf tr0) :=
  toRv_of ht hsup habi hstk hagg hfr hl hpf hfb hfit h hfront _ _ fun _ e hs =>
e ▸ EmitProof.start_correct ht hl hbuf hfit hdev htb hram hal his hlen hval hvac (e ▸ hs) hpc hev
      hmem fun a i hc => hcode a i hc

/-- `Pipeline.toRv_elf_correct` for the graphs of any front (`Front`). -/
theorem toRv_elf_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {H lo : Nat} {f : List UInt8}
    {img : Rv.Elf.Image} {s : Rv.State} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hf : Emit.elfFile t m' c top FB p'.addr lo = .ok f) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse f = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.flts (c.startCfg t ctx' (Emit.startOf t m' top FB p'.addr) V)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, A.Terminates a v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    (A.Diverges a ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, A.Observes a tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨img', hp', hi⟩ := Emit.elfFile_spec hf
  rw [hp] at hp'
  cases hp'
  obtain ⟨hlen, hval, hvac, hpc, hmem, hcode⟩ := EmitProof.elf_state hl hbuf htb hi hlo hV hs
  have := toRv_start_correct (τ := false) ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit hdev htb
    hram (fun h => by cases h) rfl hlen hval hvac h hfront hpc hs.events hmem hcode
  rwa [EmitProof.startCfg_lax] at this

/-- `Pipeline.toRv_elf_exit_correct` for the graphs of any front (`Front`), and,
with `τ`, for the machine that faults when the address of a load or store is
no multiple of its width (`Rv.Config.aligned`). There the objects must end
and the frames start at multiples of 16, and the room for frames be one: the
stack pointer is aligned to 128 bits (RISC-V ELF psABI, "Integer Calling
Convention"). -/
theorem toRv_elf_exit_correct {A : LTS} {a : A.S}
    {t : safecc.Target} {cp : Cfg.Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {τ : Bool} {H lo : Nat} {f : List UInt8}
    {img : Rv.Elf.Image} {s : Rv.State} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (cp) = true)
    (habi : toAbi t cp = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (hf : Emit.elfFile t m' c top FB p'.addr lo = .ok f) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length)
    (h : startProgram t cp (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hfront : Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse f = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts ((c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V).withAligned τ)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, A.Terminates a v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    (A.Diverges a ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, A.Observes a tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨img', hp', hi⟩ := Emit.elfFile_spec hf
  rw [hp] at hp'
  cases hp'
  exact toRv_of ht hsup habi hstk hagg hfr hl hpf hfb hfit h hfront _ _ fun _ e hs' =>
    e ▸ EmitProof.elf_exit_correct ht hl hbuf hfit hdev htb hram hal hi hlo hV (e ▸ hs') hs

end safecc.Compiler.Back
