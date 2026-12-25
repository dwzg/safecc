-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameOp

/-!
# Pass 9, frames: moves

A move between registers stays; one from a slot loads it, one to a slot
stores the word, and one between slots copies the slot's bytes, which
holds a struct value as well as a word.
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg read_write_same)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable {ctx : Ctx Stk.Graph} {r BE FB top : Nat}

theorem noAgg_get {R : Raw.Regs} (h : Stk.noAgg R = true) {l : Nat} (hl : l < 32) :
    isAgg (R l) = false := by
  unfold Stk.noAgg at h
  have := List.all_eq_true.1 h l (List.mem_range.2 hl)
  revert this
  cases R l <;> simp [isAgg]

/-- A copy between two places of the frame. -/
theorem step_copy_frame {c : Ctx Stk.Graph} {A : Stk.Activation} {RT : Raw.Regs}
    {STK : List Stk.Activation} {MT : Raw.Mem} {od os : Int} {n al nx : Nat}
    (hc : A.fd.body.code[A.pc]? = some (.copy (.frame od) (.frame os) n al nx))
    {T ad as : Nat} (hT : RT Stk.tp = .int T) (hTX : T < 2 ^ Raw.xlen c)
    (hd : (T : Int) + od = ad) (hdX : ad < 2 ^ Raw.xlen c)
    (hs : (T : Int) + os = as) (hsX : as < 2 ^ Raw.xlen c) :
    Stk.step c (.run A RT STK) MT =
      .ok (.run { A with pc := nx } RT STK, MT.write ad (MT.read as n)) := by
  simp only [Stk.step, hc, Stk.readPlace, Stk.writePlace, Stk.placeAligned, Bool.and_self, ↓reduceIte]
  rw [rbind_of (rbind_of (frameAddr_eq (c := c) (R := Raw.view RT A.slots) hT hTX hs hsX MT))]
  rw [rbind_of (rbind_of (frameAddr_eq (c := c) (R := Raw.view RT A.slots) hT hTX hd hdX MT))]
  rfl

theorem sim_mv (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat} {d x : Nat}
    {s : Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.op (.mv d x) s))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) (hn : Stk.noAgg s'.regs = true) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  have hFB : FB ≤ b := hsk.le
  obtain ⟨v, h1, rfl⟩ := step_op_inv hc trivial h
  obtain ⟨rfl, hM⟩ := rpure_ok h1
  rw [hM]
  have hres := (hg.instr hc).2
  have hdr : d < 32 → reserved d = false := fun _ => hres d (by simp [Instr.locs, Op.dest])
  have hxr : x < 32 → reserved x = false := fun _ =>
    hres x (by simp [Instr.locs, Allocate.Op.uses])
  have hW := H.room
  simp only [Op.dest, Raw.setDest, Raw.write] at hn ⊢
  by_cases hd : d < 32
  · simp only [hd, ↓reduceIte] at hn ⊢
    have hv : isAgg (Raw.view R a.slots x) = false := by
      have := noAgg_get hn hd
      simpa [Raw.Regs.set, Stk.State.regs] using this
    by_cases hx : x < 32
    · have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
        (f := fun _ => .op (.mv d x) (node s)) (by simp [trInstr, hd, hx])
      have e1 := step_op (c := fctx ctx r) (STK := STK) (RT := RT) (MT := mixB FB M F)
        (MT1 := mixB FB M F) hcode trivial (v := some (RT x))
        (by simp only [Raw.Op.eval, Raw.view, hx, ↓reduceIte]; rfl)
      simp only [Op.dest, Raw.setDest, Raw.write, hd, ↓reduceIte] at e1
      have hR1 := hR.set (hdr hd) (v := R x) (v' := RT x) (hR.bnd x) (hR.src x hx)
        (hR.regs x hx (hxr hx)) (hR.tgt x)
      refine ⟨0, _, strict_cons e1 hR1.noAgg rfl, hfit, ⟨F, rfl⟩, hroom, ?_⟩
      simp only [Raw.view, hx, ↓reduceIte]
      refine .run hg hR1 ?_ hE (hfs.congr rfl rfl) hsk
      simp only [Raw.Regs.set, RG.tp_ne (hdr hd), ↓reduceIte]; exact hT
    · have hl := lt_nslots hc (show x ∈ Instr.locs (.op (.mv d x) s) by
        simp [Instr.locs, Allocate.Op.uses]) (by omega)
      have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
        (f := fun _ => .ldf d ((lay ctx r a.fd).off x) (node s)) (by simp [trInstr, hd, hx])
      obtain ⟨n, e1, x1⟩ := step_ldf_slot (STK := STK) H hcode hd hT hB hfs (by omega) hl
      simp only [Raw.view, hx, ↓reduceIte] at hv ⊢
      have hR1 := hR.set (hdr hd) (hfs.bnd _) hv x1 rfl
      refine ⟨0, _, strict_cons e1 hR1.noAgg rfl, hfit, ⟨F, rfl⟩, hroom, ?_⟩
      refine .run hg hR1 ?_ hE (hfs.congr rfl rfl) hsk
      simp only [Raw.Regs.set, RG.tp_ne (hdr hd), ↓reduceIte]; exact hT
  · simp only [hd, ↓reduceIte]
    have hl := lt_nslots hc (show d ∈ Instr.locs (.op (.mv d x) s) by
      simp [Instr.locs, Op.dest]) (by omega)
    have hin := slot_in (ctx := ctx) (r := r) (b := b) (show 32 ≤ d by omega) hl
    by_cases hx : x < 32
    · have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
        (f := fun _ => .stf ((lay ctx r a.fd).off d) x (node s)) (by simp [trInstr, hd, hx])
      have e1 := step_stf (c := fctx ctx r) (STK := STK) (MT := mixB FB M F) hcode
        hT hB (slot_addr b a.fd d) (by show _ < 2 ^ Raw.xlen ctx; omega)
      refine ⟨0, _, strict_cons e1 hR.noAgg rfl, hfit, mix_write _ (by omega), hroom, ?_⟩
      simp only [Raw.view, hx, ↓reduceIte]
      refine .run hg hR hT hE ?_ (hsk.agree fun y hy hyb => ?_)
      · refine (hfs.write_slot (show 32 ≤ d by omega) hl
          (by rw [safecc.C.Mem.leBytes_length]; exact hW) ?_ (hR.bnd x)).congr rfl rfl
        cases e : R x with
        | int m =>
          have hm := hR.bnd x m e
          rw [hR.regs x hx (hxr hx) (by rw [e]; rfl), e]
          show SV ctx (.int m) (Raw.Mem.read (Raw.Mem.write _ _
            (safecc.C.Mem.leBytes (Stk.wordBytes ctx) (m % 2 ^ Raw.xlen ctx))) _ _)
          rw [Nat.mod_eq_of_lt hm]
          exact SV_word _ _ _ _ hW
        | agg _ => have := hR.src x hx; rw [e] at this; cases this
        | undef => trivial
      · simp only [Raw.Mem.write, show ¬(b + (d - 32) * r ≤ y ∧ y < b + (d - 32) * r +
          (safecc.C.Mem.leBytes (Stk.wordBytes (fctx ctx r))
            ((RT x).bits (Raw.xlen (fctx ctx r)))).length) by omega, ↓reduceIte]
    · have hlx := lt_nslots hc (show x ∈ Instr.locs (.op (.mv d x) s) by
        simp [Instr.locs, Allocate.Op.uses]) (by omega)
      have hinx := slot_in (ctx := ctx) (r := r) (b := b) (show 32 ≤ x by omega) hlx
      have hcode := code_TA' (ctx := ctx) (r := r) (j := 0) hc
        (f := fun _ => .copy (.frame ((lay ctx r a.fd).off d)) (.frame ((lay ctx r a.fd).off x))
          (lay ctx r a.fd).room 8 (node s)) (by simp [trInstr, hd, hx])
      have e1 := step_copy_frame (c := fctx ctx r) (STK := STK) (MT := mixB FB M F) hcode
        hT hB (slot_addr b a.fd d) (by show _ < 2 ^ Raw.xlen ctx; omega)
        (slot_addr b a.fd x) (by show _ < 2 ^ Raw.xlen ctx; omega)
      refine ⟨0, _, strict_cons e1 hR.noAgg rfl, hfit, mix_write _ (by omega), hroom, ?_⟩
      simp only [Raw.view, hx, ↓reduceIte]
      have hlen : ((mixB FB M F).read (b + (x - 32) * r) (lay ctx r a.fd).room).length = r :=
        read_length _ _ _
      refine .run hg hR hT hE ?_ (hsk.agree fun y hy hyb => ?_)
      · refine (hfs.write_slot (show 32 ≤ d by omega) hl (Nat.le_of_eq hlen) ?_
          (hfs.bnd _)).congr rfl rfl
        have := read_write_same (mixB FB M F) (b + (d - 32) * r)
          ((mixB FB M F).read (b + (x - 32) * r) (lay ctx r a.fd).room)
        rw [hlen] at this
        rw [this]
        exact hfs.slots x (by omega) hlx
      · simp only [Raw.Mem.write, hlen, show ¬(b + (d - 32) * r ≤ y ∧
          y < b + (d - 32) * r + r) by omega, ↓reduceIte]

end safecc.Compiler.FrameProof
