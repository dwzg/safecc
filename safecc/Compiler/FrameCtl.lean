-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameMv

/-!
# Pass 9, frames: control

Jumps and allocations stay as they are; a branch, a call and a return read
their location through `t5` when it is a slot. A return gives the frame
back (`tp` moves down by its size) before it returns, as the semantics
gives back the bytes a call takes (`Raw.leaveFun`).
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg leaveV leave_eq)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable {ctx : Ctx Stk.Graph} {r BE FB top : Nat}

theorem reserved_sp : reserved Stk.sp = false := rfl
theorem reserved_a0 : reserved (Abi.argReg 0) = false := rfl

/-! ## Reading a location -/

/-- The load that starts an expansion reading location `t` (`readLoc`). -/
theorem exec_read (H : Hyp ctx r BE FB top) {a : Stk.Activation} {i : Instr}
    (hc : a.fd.body.code[a.pc]? = some i) (hg : Good ctx r BE a.fd) {t : Nat}
    (ht : t ∈ Instr.locs i) {tl : Seq}
    (htr : trInstr (lay ctx r a.fd) i = (readLoc (lay ctx r a.fd) t t5).1 ++ tl)
    {R RT : Raw.Regs} {STK : List Stk.Activation} {MT : Raw.Mem} {b : Nat}
    (hRG : RG ctx top R RT) (hT : RT Stk.tp = .int (b + size ctx r a.fd))
    (hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx) (hfs : FS ctx r MT b a) :
    ∃ RT', (Stk.strictLts (fctx ctx r)).run (readLoc (lay ctx r a.fd) t t5).1.length
        (.run (TA ctx r a 0) RT STK, MT) =
        .ok (.run (TA ctx r a (readLoc (lay ctx r a.fd) t t5).1.length) RT' STK, MT) ∧
      RG ctx top R RT' ∧ RT' Stk.tp = RT Stk.tp ∧ (readLoc (lay ctx r a.fd) t t5).2 < 32 ∧
      (readLoc (lay ctx r a.fd) t t5).2 ≠ Stk.tp ∧
      LX (Raw.view R a.slots t) (RT' (readLoc (lay ctx r a.fd) t t5).2) := by
  by_cases h32 : 32 ≤ t
  · have hl := lt_nslots hc ht h32
    have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
      (f := fun nx => .ldf t5 ((lay ctx r a.fd).off t) nx)
      (by rw [htr]; simp [readLoc, h32])
    obtain ⟨n, e1, x1⟩ := step_ldf_slot (STK := STK) H hcode (by decide) hT hB hfs h32 hl
    have hR1 := hRG.scratch reserved_t5 (by decide) (v := .int n) rfl
    simp only [readLoc, h32, ↓reduceIte, List.length_singleton]
    refine ⟨_, strict_cons (n := 0) e1 hR1.noAgg rfl, hR1, rfl, by decide, by decide, ?_⟩
    simp only [Raw.view, show ¬ t < 32 from Nat.not_lt.2 h32, ↓reduceIte]
    exact x1
  · simp only [readLoc, h32, ↓reduceIte, List.length_nil]
    have hr := (hg.instr hc).2 t ht
    refine ⟨RT, rfl, hRG, rfl, by omega, ne_of_reserved hr reserved_tp, ?_⟩
    simp only [Raw.view, Nat.lt_of_not_le h32, ↓reduceIte]
    exact hRG.regs t (by omega) hr

/-- The node after the reads of an expansion. -/
theorem code_after {a : Stk.Activation} {i : Instr} (hc : a.fd.body.code[a.pc]? = some i)
    {pre tl : Seq} {f : Node → Instr} (htr : trInstr (lay ctx r a.fd) i = pre ++ f :: tl) :
    (TA ctx r a pre.length).fd.body.code[(TA ctx r a pre.length).pc]? =
      some (f (4 * a.pc + pre.length + 1)) := by
  refine code_TA' hc ?_
  rw [htr, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ## Jumps and allocations -/

theorem sim_jump {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat} {n s : Nat}
    {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.jump n s))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  simp only [Stk.step, hc] at h
  obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  obtain ⟨p, hp, hpn, rfl, rfl⟩ := AggProof.free_ok h1
  have hpT := hR.regs Stk.sp (by decide) reserved_sp (by rw [hp]; rfl)
  rw [hp] at hpT
  have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
    (f := fun _ => .jump n (node s)) (by simp [trInstr])
  have e1 := step_jump (c := fctx ctx r) (STK := STK) hcode
    (StackProof.free_eq (ctx' := fctx ctx r) hpT hpn (mixB FB M F))
  have hR1 := hR.set reserved_sp (v := .int (p + n)) (v' := .int (p + n))
    (fun m hm => by cases hm; exact hpn) rfl (fun _ => rfl) rfl
  refine ⟨0, _, strict_cons e1 hR1.noAgg rfl, hfit, ⟨F, rfl⟩, hroom, ?_⟩
  exact .run hg hR1 hT hE
    ((hfs.agree (MT' := { mixB FB M F with autoLo := p + n }) fun _ _ _ => rfl).congr rfl rfl)
    (hsk.agree (MT' := { mixB FB M F with autoLo := p + n }) fun _ _ _ => rfl)

/-- The end of the program from inside a call. -/
theorem sim_exit {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some .exit) (hR : RG ctx top R RT)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  simp only [Stk.step, hc] at h
  obtain ⟨rfl, hM⟩ := rpure_ok h
  rw [hM]
  have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
    (f := fun _ => .exit) (by simp [trInstr])
  have e1 : Stk.step (fctx ctx r) (.run (TA ctx r a 0) RT STK) (mixB FB M F) =
      .ok (.ret RT [], mixB FB M F) := by
    simp only [Stk.step, hcode]
    rfl
  exact ⟨0, _, strict_cons e1 hR.noAgg rfl, hfit, ⟨F, rfl⟩, hroom, .halt hR⟩

theorem sim_alloc {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat} {n s : Nat}
    {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.alloc n s))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  simp only [Stk.step, hc] at h
  obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  obtain ⟨p, hp, hpn, rfl, rfl⟩ := AggProof.alloc_ok h1
  have hpT := hR.regs Stk.sp (by decide) reserved_sp (by rw [hp]; rfl)
  rw [hp] at hpT
  have hpX := hR.bnd Stk.sp p hp
  have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
    (f := fun _ => .alloc n (node s)) (by simp [trInstr])
  have e1 := step_alloc (c := fctx ctx r) (STK := STK) hcode
    (StackProof.alloc_eq hpT (mixB FB M F) hpn)
  have hR1 := hR.set reserved_sp (v := .int (p - n)) (v' := .int (p - n))
    (fun m hm => by cases hm; omega) rfl (fun _ => rfl) rfl
  refine ⟨0, _, strict_cons e1 hR1.noAgg rfl, hfit, ⟨F, rfl⟩, hroom, ?_⟩
  exact .run hg hR1 hT hE
    ((hfs.agree (MT' := { mixB FB M F with autoLo := p - n }) fun _ _ _ => rfl).congr rfl rfl)
    (hsk.agree (MT' := { mixB FB M F with autoLo := p - n }) fun _ _ _ => rfl)

/-! ## Branches -/

theorem lookup_map_node (cases : List (Nat × Nat)) (x : Nat) :
    (cases.map fun c => (c.1, node c.2)).lookup x = (cases.lookup x).map node := by
  induction cases with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨k, v⟩
    simp only [List.map_cons, List.lookup]
    split <;> simp_all

theorem sim_cond (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat}
    {t s1 s2 : Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.cond t s1 s2))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  simp only [Stk.step, hc] at h
  split at h
  case isFalse => cases h
  rename_i hw
  obtain ⟨rfl, hM⟩ := rpure_ok h
  rw [hM]
  have htr : trInstr (lay ctx r a.fd) (.cond t s1 s2) = (readLoc (lay ctx r a.fd) t t5).1 ++
      [fun _ => .cond (readLoc (lay ctx r a.fd) t t5).2 (node s1) (node s2)] := rfl
  obtain ⟨RT1, hrun, hR1, hT1, hlt, -, hx⟩ :=
    exec_read H hc hg (by simp [Instr.locs]) htr (STK := STK) (MT := mixB FB M F) hR hT hB hfs
  have hcode := code_after (ctx := ctx) (r := r) hc htr
  have hv := hx hw
  have e2 : Stk.step (fctx ctx r) (.run (TA ctx r a (readLoc (lay ctx r a.fd) t t5).1.length)
      RT1 STK) (mixB FB M F) = .ok (.run (tact ctx r { a with
        pc := if (Raw.view R a.slots t).bits (Raw.xlen ctx) != 0 then s1 else s2 }) RT1 STK,
        mixB FB M F) := by
    have hv' : Raw.view RT1 (TA ctx r a (readLoc (lay ctx r a.fd) t t5).1.length).slots
        (readLoc (lay ctx r a.fd) t t5).2 = Raw.view R a.slots t := by
      simp only [Raw.view, hlt, ↓reduceIte]; exact hv
    simp only [Stk.step, hcode, hv', hw, ↓reduceIte, xlen_fctx]
    rw [← apply_ite node]
    rfl
  refine ⟨_, _, (LTS.run_add_ok hrun).trans (strict_cons (n := 0) e2 hR1.noAgg rfl), hfit,
    ⟨F, rfl⟩, hroom, ?_⟩
  exact .run hg hR1 (hT1.trans hT) hE (hfs.congr rfl rfl) hsk

theorem sim_jumpTable (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat}
    {t : Nat} {cases : List (Nat × Nat)} {dflt : Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.jumpTable t cases dflt))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  simp only [Stk.step, hc] at h
  split at h
  case isFalse => cases h
  rename_i hw
  obtain ⟨rfl, hM⟩ := rpure_ok h
  rw [hM]
  have htr : trInstr (lay ctx r a.fd) (.jumpTable t cases dflt) =
      (readLoc (lay ctx r a.fd) t t5).1 ++ [fun _ => .jumpTable (readLoc (lay ctx r a.fd) t t5).2
        (cases.map fun c => (c.1, node c.2)) (node dflt)] := rfl
  obtain ⟨RT1, hrun, hR1, hT1, hlt, -, hx⟩ :=
    exec_read H hc hg (by simp [Instr.locs]) htr (STK := STK) (MT := mixB FB M F) hR hT hB hfs
  have hcode := code_after (ctx := ctx) (r := r) hc htr
  have hv := hx hw
  have e2 : Stk.step (fctx ctx r) (.run (TA ctx r a (readLoc (lay ctx r a.fd) t t5).1.length)
      RT1 STK) (mixB FB M F) = .ok (.run (tact ctx r { a with
        pc := (cases.lookup ((Raw.view R a.slots t).bits (Raw.xlen ctx))).getD dflt }) RT1 STK,
        mixB FB M F) := by
    have hv' : Raw.view RT1 (TA ctx r a (readLoc (lay ctx r a.fd) t t5).1.length).slots
        (readLoc (lay ctx r a.fd) t t5).2 = Raw.view R a.slots t := by
      simp only [Raw.view, hlt, ↓reduceIte]; exact hv
    simp only [Stk.step, hcode, hv', hw, ↓reduceIte, lookup_map_node, xlen_fctx]
    cases (List.lookup (Raw.Val.bits (Raw.xlen ctx) (Raw.view R a.slots t)) cases) <;> rfl
  refine ⟨_, _, (LTS.run_add_ok hrun).trans (strict_cons (n := 0) e2 hR1.noAgg rfl), hfit,
    ⟨F, rfl⟩, hroom, ?_⟩
  exact .run hg hR1 (hT1.trans hT) hE (hfs.congr rfl rfl) hsk

/-! ## Calls -/

theorem sim_callop (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat}
    {d : Nat} {fty : CType} {f : Flat.Callee} {args : List Nat} {s : Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.op (.call d fty f args) s))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  simp only [Stk.step, hc] at h
  obtain ⟨fv, M1, h1, h⟩ := rbind_ok h
  obtain ⟨rfl, hM⟩ := rpure_ok h
  obtain ⟨rfl, hfv⟩ := Raw.callee_ok ctx h1
  rw [hM]
  have hsk' : SK ctx r BE FB (mixB FB M1 F) (FB + M1.frames) ({ a with pc := s } :: stk)
      (tact ctx r { a with pc := s } :: STK) := by
    rw [hE]
    exact SK.cons (a := { a with pc := s }) hg (hfs.congr rfl rfl) hsk
  cases f with
  | tmp f =>
    cases h1
    have htr : trInstr (lay ctx r a.fd) (.op (.call d fty (.tmp f) args) s) =
        (readLoc (lay ctx r a.fd) f t5).1 ++ [fun _ => .op (.call (Abi.argReg 0) fty
          (.tmp (readLoc (lay ctx r a.fd) f t5).2) []) (node s)] := rfl
    obtain ⟨RT1, hrun, hR1, hT1, hlt, -, hx⟩ :=
      exec_read H hc hg (by simp [Instr.locs, Allocate.Op.uses, Flat.Callee.temps]) htr (STK := STK)
        (MT := mixB FB M1 F) hR hT hB hfs
    have hcode := code_after (ctx := ctx) (r := r) hc htr
    have e2 : Stk.step (fctx ctx r) (.run (TA ctx r a (readLoc (lay ctx r a.fd) f t5).1.length)
        RT1 STK) (mixB FB M1 F) = .ok (.call fty (RT1 (readLoc (lay ctx r a.fd) f t5).2) RT1
          (tact ctx r { a with pc := s } :: STK), mixB FB M1 F) := by
      simp only [Stk.step, hcode, Raw.callee, Raw.view, hlt, ↓reduceIte]
      rfl
    exact ⟨_, _, (LTS.run_add_ok hrun).trans (strict_cons (n := 0) e2 hR1.noAgg rfl), hfit,
      ⟨F, rfl⟩, hroom, .call hR1 (by rw [hT1, hT, hE]) hx hsk'⟩
  | fn g =>
    have htr : trInstr (lay ctx r a.fd) (.op (.call d fty (.fn g) args) s) =
        [] ++ [fun _ => .op (.call (Abi.argReg 0) fty (.fn g) []) (node s)] := rfl
    have hcode : (TA ctx r a 0).fd.body.code[(TA ctx r a 0).pc]? =
        some (.op (.call (Abi.argReg 0) fty (.fn g) []) (node s)) :=
      code_after (ctx := ctx) (r := r) hc htr
    have hfv' : Raw.callee (fctx ctx r) (Raw.view RT (TA ctx r a 0).slots) (.fn g) (mixB FB M1 F) =
        .ok (fv, mixB FB M1 F) := hfv _
    have e2 : Stk.step (fctx ctx r) (.run (TA ctx r a 0) RT STK) (mixB FB M1 F) =
        .ok (.call fty fv RT (tact ctx r { a with pc := s } :: STK), mixB FB M1 F) := by
      simp only [Stk.step, hcode]
      rw [rbind_of hfv']
      rfl
    exact ⟨_, _, strict_cons (n := 0) e2 hR.noAgg rfl, hfit, ⟨F, rfl⟩, hroom,
      .call hR (by rw [hT, hE]) (fun _ => rfl) hsk'⟩

/-! ## Returns -/

/-- The value a return leaves in `a0` agrees where the source's is a word. -/
theorem leaveV_LX (c : Ctx Stk.Graph) (fd : Stk.FunDef) {t t' : Option Raw.Val}
    (h : ∀ v, t = some v → ∃ v', t' = some v' ∧ LX v v') (hn : t = none → t' = none) :
    LX (leaveV c fd t) (leaveV c fd t') := by
  rcases t with _ | v
  · rw [hn rfl]; intro _; rfl
  · obtain ⟨v', rfl, hv⟩ := h v rfl
    cases v with
    | int n => rw [hv rfl]; intro _; rfl
    | agg _ => intro hw; cases hw
    | undef => intro hw; cases hw

theorem leaveV_bnd (c : Ctx Stk.Graph) (fd : Stk.FunDef) {t : Option Raw.Val}
    (h : ∀ v, t = some v → Bnd c v) : Bnd c (leaveV c fd t) := by
  rcases t with _ | v
  · simp only [leaveV]
    intro n e
    split at e
    · cases e
    · split at e
      · cases e; exact Nat.two_pow_pos _
      · cases e
  · cases v with
    | int m =>
      simp only [leaveV]
      intro n e
      split at e <;> (cases e; exact SelSim.ofInt_lt _ _)
    | agg _ => intro n e; cases e
    | undef => intro n e; cases e

theorem sim_ret (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat}
    {n : Nat} {t : Option Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.ret n t))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) (hn : Stk.noAgg s'.regs = true) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  have hFB : FB ≤ b := hsk.le
  simp only [Stk.step, hc] at h
  obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨v, M2, h3, h4⟩ := rbind_ok h2
  obtain ⟨rfl, rfl⟩ := rpure_ok h4
  obtain ⟨p, hp, hpn, rfl, rfl⟩ := AggProof.free_ok h1
  rw [leave_eq _ _ _ _ (AggProof.leave_ok _ _ h3)] at h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h3)
  have hpT := hR.regs Stk.sp (by decide) reserved_sp (by rw [hp]; rfl)
  rw [hp] at hpT
  have hres := (hg.instr hc).2
  -- the read of the returned location, if any
  obtain ⟨pre, t', RT1, hpre, hrun, hR1, hT1, ht', hlx, hnone⟩ : ∃ (pre : Seq) (t' : Option Nat)
      (RT1 : Raw.Regs),
      trInstr (lay ctx r a.fd) (.ret n t) = pre ++
        [fun nx => .op (.alui .add Stk.tp Stk.tp (-((lay ctx r a.fd).size : Int))) nx,
          fun _ => .ret n t'] ∧
      (Stk.strictLts (fctx ctx r)).run pre.length (.run (TA ctx r a 0) RT STK, mixB FB M F) =
        .ok (.run (TA ctx r a pre.length) RT1 STK, mixB FB M F) ∧
      RG ctx top R RT1 ∧ RT1 Stk.tp = RT Stk.tp ∧ (∀ x, t' = some x → x < 32 ∧ x ≠ Stk.tp) ∧
      (∀ v, t.map (Raw.view R a.slots) = some v →
        ∃ v', t'.map RT1 = some v' ∧ LX v v') ∧ (t = none → t' = none) := by
    rcases t with _ | x
    · refine ⟨[], none, RT, rfl, rfl, hR, rfl, ?_, ?_, fun _ => rfl⟩
      · intro x hx; cases hx
      · intro v hv; cases hv
    · have htr : trInstr (lay ctx r a.fd) (.ret n (some x)) =
          (readLoc (lay ctx r a.fd) x t5).1 ++
          [fun nx => .op (.alui .add Stk.tp Stk.tp (-((lay ctx r a.fd).size : Int))) nx,
            fun _ => .ret n (some (readLoc (lay ctx r a.fd) x t5).2)] := rfl
      obtain ⟨RT1, hrun, hR1, hT1, hlt, hne, hx⟩ :=
        exec_read H hc hg (by simp [Instr.locs]) htr (STK := STK) (MT := mixB FB M F) hR hT hB hfs
      refine ⟨_, _, RT1, htr, hrun, hR1, hT1, fun y hy => by cases hy; exact ⟨hlt, hne⟩,
        fun v hv => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      cases hv
      exact hx
  have hc1 := code_after (ctx := ctx) (r := r) (f := fun nx => .op (.alui .add Stk.tp Stk.tp
    (-((lay ctx r a.fd).size : Int))) nx) hc hpre
  have e1 := step_tp (c := fctx ctx r) (STK := STK) (MT := mixB FB M F) hc1 (T' := b)
    (hT1.trans hT) hB (by simp only [lay_size]; omega) (by show b < 2 ^ Raw.xlen ctx; omega)
  have hpre' : trInstr (lay ctx r a.fd) (.ret n t) = (pre ++
      [fun nx => .op (.alui .add Stk.tp Stk.tp (-((lay ctx r a.fd).size : Int))) nx]) ++
        [fun _ => .ret n t'] := by rw [hpre]; simp
  have hc2 := code_after (ctx := ctx) (r := r) hc hpre'
  simp only [List.length_append, List.length_singleton] at hc2
  have hR2 := hR1.scratch reserved_tp (by decide) (v := .int b) rfl
  have hpT2 : (RT1.set Stk.tp (.int b)) Stk.sp = .int p := by
    simp only [Raw.Regs.set, show Stk.sp ≠ Stk.tp by decide, ↓reduceIte]
    rw [hR1.regs Stk.sp (by decide) reserved_sp (by rw [hp]; rfl), hp]
  have hval : t'.map (Raw.view (RT1.set Stk.tp (.int b)) (TA ctx r a (pre.length + 1)).slots) =
      t'.map RT1 := by
    rcases t' with _ | x
    · rfl
    · obtain ⟨hx, hxt⟩ := ht' x rfl
      simp only [Option.map_some, Raw.view, hx, ↓reduceIte, Raw.Regs.set, hxt]
  have e2 : Stk.step (fctx ctx r) (.run (TA ctx r a (pre.length + 1)) (RT1.set Stk.tp (.int b))
      STK) (mixB FB M F) = .ok (.ret (((RT1.set Stk.tp (.int b)).set Stk.sp (.int (p + n))).set
        (Abi.argReg 0) (leaveV ctx a.fd (t'.map RT1))) STK,
        mixB FB (Raw.unframed ctx a.fd { M with autoLo := p + n }) F) := by
    simp only [Stk.step, hc2]
    rw [rbind_of (StackProof.free_eq (ctx' := fctx ctx r) hpT2 hpn _)]
    rw [rbind_of (leave_eq _ _ _ _ fun bs hb => by
      rw [hval] at hb
      rcases t' with _ | x
      · cases hb
      · simp only [Option.map_some, Option.some.injEq] at hb
        have := hR1.tgt x
        rw [hb] at this
        cases this), hval]
    rfl
  -- the registers after the return
  have hbv : Bnd ctx (leaveV ctx a.fd (t.map (Raw.view R a.slots))) := by
    refine leaveV_bnd ctx a.fd fun v hv => ?_
    rcases t with _ | x
    · cases hv
    · cases hv
      simp only [Raw.view]
      split
      · exact hR.bnd x
      · exact hfs.bnd _
  have hsv : isAgg (leaveV ctx a.fd (t.map (Raw.view R a.slots))) = false := by
    have := noAgg_get hn (show Abi.argReg 0 < 32 by decide)
    simpa [Stk.State.regs, Raw.Regs.set] using this
  have htv : isAgg (leaveV ctx a.fd (t'.map RT1)) = false :=
    AggProof.leaveV_word ctx a.fd fun w hw => by
      rcases t' with _ | x
      · cases hw
      · cases hw; exact hR1.tgt x
  have hR3 := (hR2.set reserved_sp (v := .int (p + n)) (v' := .int (p + n))
    (fun m hm => by cases hm; exact hpn) rfl (fun _ => rfl) rfl).set reserved_a0 hbv hsv
    (leaveV_LX ctx a.fd hlx (fun h => by
      rcases t with _ | x
      · rw [hnone rfl]; rfl
      · cases h)) htv
  have hfr := hg.frame
  refine ⟨pre.length + 1, _, (LTS.run_add_ok hrun).trans (strict_cons e1 hR2.noAgg
    (strict_cons (n := 0) e2 hR3.noAgg rfl)), hfit, ⟨F, rfl⟩, ?_, ?_⟩
  · show M.frames - ctx.platform.frame a.fd.name ≤ _
    omega
  · have hb : FB + (Raw.unframed ctx a.fd { M with autoLo := p + n }).frames = b := by
      show FB + (M.frames - ctx.platform.frame a.fd.name) = b
      omega
    refine .ret hR3 ?_ ?_
    · rw [hb]; rfl
    · rw [hb]; exact hsk.agree fun _ _ _ => rfl

end safecc.Compiler.FrameProof
