-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameSim
import safecc.Compiler.AggProof

/-!
# Pass 9, frames: the start of a program and correctness

Start-up (§5.1.2) leaves no frames in use (`StackProof.startup_frames`), so
the frames' stack starts empty at `FB`, which `tp` holds. The translated
program starts up as the original, with the translated functions
(`startProgram_frame`). With the platform charging every call its
function's frame size (`Frame.sizes`), the run of `main` with its slots in
frames behaves as the run with slots in the activation
(`frame_correct`).
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx Mem Pointer Platform Placement startProgram mainType)
open Stk (Graph)
open Frame
open AggProof (mixB Fits isAgg mixB_self)
open StackProof (start_stack startup_frames)

/-! ## The translated program -/

/-- The body translation of `trFrames`: the layout depends on the body only. -/
def trB (w r : Nat) (g : Graph) : Graph := trBody ⟨r, frameSize w r g⟩ g

theorem trFrames_eq {t : safecc.Target} {prog prog' : Stk.Program} (h : trFrames t prog = .ok prog') :
    (prog.funs.map (·.name)).Nodup ∧ (∀ f ∈ prog.funs, funOk f.body = true) ∧
      prog' = Kit.mapProg (trB t.dataModel.sizeofPointer (room t.dataModel.sizeofPointer prog))
        prog := by
  unfold trFrames at h
  dsimp only at h
  by_cases hn : (prog.funs.map (·.name)).Nodup
  case neg => simp only [hn, decide_false, Bool.not_false, ↓reduceIte] at h; cases h
  simp only [hn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hf : prog.funs.find? fun f => !funOk f.body with
  | some f => simp only [hf, reduceCtorEq] at h
  | none =>
    simp only [hf, Except.ok.injEq] at h
    refine ⟨hn, fun f hm => ?_, h ▸ rfl⟩
    have := List.find?_eq_none.1 hf f hm
    simpa using this

/-- Start-up gives the context the platform it was given, and leaves no
frames in use (§5.1.2). -/
theorem start_platform {B : Type} {t : safecc.Target} {prog : safecc.C.Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    ctx.platform = pf ∧ m.frames = 0 := by
  unfold startProgram safecc.C.initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · cases h
    exact ⟨rfl, startup_frames hsu⟩
  · cases h

/-- Start-up gives the memory the platform's floor. -/
theorem start_floor {B : Type} {t : safecc.Target} {prog : safecc.C.Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    m.floor = pf.floor := by
  unfold startProgram safecc.C.initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · cases h
    exact StackProof.startup_floor hsu
  · cases h

theorem mapCtx_fctx {ctx : Ctx Graph} (r : Nat) :
    Kit.mapCtx (trB (Stk.wordBytes ctx) r) ctx = fctx ctx r := rfl

/-- The translated program starts up as the original, with the translated
functions. -/
theorem startProgram_frame {t : safecc.Target} {prog prog' : Stk.Program} {pf : Platform}
    {ctx : Ctx Graph} {m : Mem} {p : Pointer} (htr : trFrames t prog = .ok prog')
    (h : startProgram t prog pf = .ok (ctx, m, p)) :
    startProgram t prog' pf = .ok (fctx ctx (room t.dataModel.sizeofPointer prog), m, p) := by
  obtain ⟨-, -, rfl⟩ := trFrames_eq htr
  obtain ⟨hdm, -⟩ := SelStart.start_sel h
  rw [Kit.startProgram_map, h]
  show Except.ok (Kit.mapCtx _ ctx, m, p) = _
  rw [← mapCtx_fctx]
  unfold Stk.wordBytes
  rw [hdm]

/-! ## Frame sizes -/

theorem find_name {fs : List Stk.FunDef} (hn : (fs.map (·.name)).Nodup) {f : Stk.FunDef}
    (hf : f ∈ fs) : fs.find? (·.name == f.name) = some f := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hf with rfl | hf
    · simp [List.find?]
    · have hne : g.name ≠ f.name := fun e => hn.1 (e ▸ List.mem_map_of_mem hf)
      have hb : (g.name == f.name) = false := by simp [hne]
      simp only [List.find?, hb]
      exact ih hn.2 hf

/-! ## Correctness -/

/-- **The frames pass is correct.** If the translation succeeds, start-up
succeeds and the strict run of `main` does not fail, with the platform
charging every call its function's frame size, then the translated program
starts up alike and, run strictly with `tp` at `FB`, above the buffers,
does not fail either; it terminates exactly when the source does, with the
same exit status and trace, and otherwise produces the same trace
prefixes. The frames must fit the address space above `FB`. -/
theorem frame_correct {t : safecc.Target} {prog prog' : Stk.Program} {pf : Platform}
    {top FB : Nat} {ctx : Ctx Graph} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (htr : trFrames t prog = .ok prog')
    (hpf : pf.frame = sizes t prog) (hfb : top + bufEnd prog ≤ FB)
    (hX : FB + pf.frameRoom < 2 ^ t.xlen)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (Stk.strictLts ctx).Safe (.call mainType (.int p.addr)
      ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
      Stk.initMem m (Placement.sp top m.slots))) :
    startProgram t prog' (Stk.stackPlatform pf top) =
      .ok (fctx ctx (room t.dataModel.sizeofPointer prog), m, p) ∧
    (Stk.strictLts (fctx ctx (room t.dataModel.sizeofPointer prog))).Safe
      (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
        (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
        Stk.initMem m (Placement.sp top m.slots)) ∧
    (∀ v tr, (Stk.strictLts ctx).Terminates (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) v tr ↔
      (Stk.strictLts (fctx ctx (room t.dataModel.sizeofPointer prog))).Terminates
        (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
          Stk.initMem m (Placement.sp top m.slots)) v tr) ∧
    ((Stk.strictLts ctx).Diverges (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) ↔
      (Stk.strictLts (fctx ctx (room t.dataModel.sizeofPointer prog))).Diverges
        (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
          Stk.initMem m (Placement.sp top m.slots))) ∧
    (∀ tr, (Stk.strictLts ctx).Observes (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots)) tr ↔
      (Stk.strictLts (fctx ctx (room t.dataModel.sizeofPointer prog))).Observes
        (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
          (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
          Stk.initMem m (Placement.sp top m.slots)) tr) := by
  have hstart := startProgram_frame htr h
  obtain ⟨hnd, hok, -⟩ := trFrames_eq htr
  obtain ⟨hai, -, hmem, hdm, -⟩ := start_stack h
  obtain ⟨-, -, -, hsb, -⟩ := SelStart.start_sel h
  obtain ⟨hpl, hfr⟩ := start_platform h
  generalize hw : t.dataModel.sizeofPointer = w at hstart ⊢
  have hwb : Stk.wordBytes ctx = w := by rw [← hw, ← hdm]; rfl
  have hxl : Raw.xlen ctx = t.xlen := by
    show 8 * ctx.dm.sizeofPointer = t.xlen
    rw [hdm]
    exact (SelSim.dmok_all t ht).ptr
  have hpos : 0 < w := by
    have h1 := (SelSim.dmok_all t ht).ptr
    have h2 := (SelSim.dmok_all t ht).pos
    rw [hw] at h1
    omega
  have hsp : Placement.sp top m.slots ≤ top := by
    rw [StackProof.sp_def]
    exact Nat.le_trans (StackProof.low_le_init _ _) (Nat.div_mul_le_self top 16)
  have htop : top ≤ FB := Nat.le_trans (Nat.le_add_right _ _) hfb
  have htX : top < 2 ^ Raw.xlen ctx := by
    rw [hxl]; exact Nat.lt_of_le_of_lt (Nat.le_trans htop (Nat.le_add_right _ _)) hX
  have H : Hyp ctx (room w prog) (bufEnd prog) FB top := by
    refine ⟨by rw [hwb]; exact hpos, by rw [hwb]; exact w_le_room w prog,
      by rw [hpl, hxl]; exact hX, hfb, fun x q hq => ?_, fun f q hq => ?_, fun e he => ?_⟩
    · rw [hxl]
      exact hsb.addrs (x, q) (List.mem_append_left _ (RegSim.mem_of_lookup hq))
    · rw [hxl]
      exact hsb.addrs (f, q) (List.mem_append_right _ (RegSim.mem_of_lookup hq))
    · have hm := hmem e he
      refine ⟨hok _ hm, slotCopy_le_room w hm, bufEndF_le hm, ?_⟩
      rw [hpl]
      show pf.frame e.2.name = frameSize (Stk.wordBytes ctx) (room w prog) e.2.body
      rw [hpf, hwb]
      unfold sizes
      simp only [hw, find_name hnd hm]
  have hM0 : (Stk.initMem m (Placement.sp top m.slots)).frames = 0 := hfr
  have hrel : SR ctx (room w prog) (bufEnd prog) FB top
      (.call mainType (.int p.addr)
        ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
        Stk.initMem m (Placement.sp top m.slots))
      (.call mainType (.int p.addr) (((Raw.Regs.init.set Stk.sp
        (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set Stk.tp (.int FB)) [],
        Stk.initMem m (Placement.sp top m.slots)) := by
    refine ⟨⟨Nat.le_trans hsp htop, fun i s hs hf => Nat.le_trans (hai.objs hs hf) htop⟩,
      ⟨_, (mixB_self _).symm⟩, by rw [hM0]; exact Nat.zero_le _, ?_⟩
    refine .call ⟨fun l _ hl => ?_, fun l n e => ?_, fun l _ => ?_, ?_, ?_, fun l => ?_⟩
      (by rw [hM0]; simp [Raw.Regs.set]) (fun _ => rfl) (by rw [hM0]; exact .nil)
    · have : l ≠ Stk.tp := fun e => by simp [e, reserved] at hl
      intro _
      simp [Raw.Regs.set, this]
    · simp only [Raw.Regs.set, Raw.Regs.init] at e
      split at e
      · cases e; exact htX
      · split at e
        · cases e; exact Nat.lt_of_le_of_lt hsp htX
        · cases e
    · simp only [Raw.Regs.set, Raw.Regs.init]
      split <;> (try split) <;> rfl
    · simp [Raw.Regs.set]
    · simp [Raw.Regs.set, Stk.gp, Stk.tp]
    · simp only [Raw.Regs.set, Raw.Regs.init]
      split <;> (try split) <;> (try split) <;> rfl
  exact ⟨hstart, (frameSim H).preserves (AggProof.strict_eventsGrow _) hrel hsafe⟩

end safecc.Compiler.FrameProof
