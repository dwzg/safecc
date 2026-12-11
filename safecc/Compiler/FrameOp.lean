-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameRun

/-!
# Pass 9, frames: operations

The expansion of an operation other than a move and a call: the slots it
reads are loaded into `t5` and `t6`, the operation runs on registers, and
a result for a slot goes through `t5` to the slot's bytes in the frame.
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

/-- The target, after one step or more, is related to the source after its
step. -/
def Post (ctx : Ctx Stk.Graph) (r BE FB top : Nat) (s' : Stk.State) (M' : Raw.Mem)
    (S : Stk.State) (MT : Raw.Mem) : Prop :=
  ∃ n t', (Stk.strictLts (fctx ctx r)).run (n + 1) (S, MT) = .ok t' ∧
    SR ctx r BE FB top (s', M') t'

variable {ctx : Ctx Stk.Graph} {r BE FB top : Nat}

/-! ## Steps of operations -/

theorem step_op_def {c : Ctx Stk.Graph} {A : Stk.Activation} {R : Raw.Regs}
    {stk : List Stk.Activation} {o : Op} {nx : Nat}
    (hc : A.fd.body.code[A.pc]? = some (.op o nx)) (ho : NotCall o) (M : Raw.Mem) :
    Stk.step c (.run A R stk) M = (do
      let v ← Raw.Op.eval c [] (Raw.view R A.slots) o
      let w := Raw.setDest R A.slots o.dest v
      pure (Stk.State.run { A with pc := nx, slots := w.2 } w.1 stk)) M := by
  cases o with
  | call => exact absurd ho id
  | _ => simp only [Stk.step, hc]

theorem step_op_inv {c : Ctx Stk.Graph} {A : Stk.Activation} {R : Raw.Regs}
    {stk : List Stk.Activation} {o : Op} {nx : Nat} {M M' : Raw.Mem} {s' : Stk.State}
    (hc : A.fd.body.code[A.pc]? = some (.op o nx)) (ho : NotCall o)
    (h : Stk.step c (.run A R stk) M = .ok (s', M')) :
    ∃ v, Raw.Op.eval c [] (Raw.view R A.slots) o M = .ok (v, M') ∧
      s' = .run { A with pc := nx, slots := (Raw.setDest R A.slots o.dest v).2 }
        (Raw.setDest R A.slots o.dest v).1 stk := by
  rw [step_op_def hc ho] at h
  obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  exact ⟨v, h1, rfl⟩

theorem notCall_map {o : Op} (ho : NotCall o) (f g : Nat → Nat) : NotCall (Op.map f g o) := by
  cases o with
  | call => exact absurd ho id
  | _ => trivial

theorem dest_map (f g : Nat → Nat) (o : Op) : (Op.map f g o).dest = o.dest.map g := by
  cases o <;> rfl

/-- The slots of an activation, after a step that keeps its function and
slots. -/
theorem FS.congr {MT : Raw.Mem} {b : Nat} {a : Stk.Activation} (h : FS ctx r MT b a)
    {a' : Stk.Activation} (hfd : a'.fd = a.fd) (hsl : a'.slots = a.slots) : FS ctx r MT b a' := by
  refine ⟨fun l h1 h2 => ?_, fun i => ?_⟩
  · rw [hsl]; rw [hfd] at h2; exact h.slots l h1 h2
  · rw [hsl]; exact h.bnd i

/-- The bytes from `FB` up are the frames. -/
theorem high_eq {M M' : Raw.Mem} {F : Nat → UInt8} {x : Nat} (hx : FB ≤ x) :
    (mixB FB M' F).bytes x = (mixB FB M F).bytes x :=
  AggProof.mixB_bytes_high x hx

theorem ren_lt {o : Op} (ho : NotCall o) {l : Nat} (hl : l ∈ Allocate.Op.uses o) :
    ren o l < 32 := by
  rcases Nat.lt_or_ge l 32 with h | h
  · rw [ren_low h]; exact h
  · rcases uses_slots ho hl h with e | e
    · rw [ren_slot1 e]; decide
    · rw [ren_slot2 e]; decide

theorem locs_dest {o : Op} {s d : Nat} (hd : o.dest = some d) : d ∈ Instr.locs (.op o s) := by
  simp only [Instr.locs, List.mem_append, hd, Option.toList_some, List.mem_singleton, or_true]

/-! ## The simulation of an operation -/

theorem sim_op (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat} {o : Op}
    {s : Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.op o s)) (ho : NotCall o) (hmv : ∀ d x, o ≠ .mv d x)
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  have hFB : FB ≤ b := hsk.le
  obtain ⟨v, h1, rfl⟩ := step_op_inv hc ho h
  obtain ⟨hok, hres⟩ := hg.instr hc
  have hst : ∀ t x off y, o = .store t x off y → Agg.isComposite t = false := by
    rintro t x off y rfl; cases t <;> first | rfl | (simp [instrOk] at hok)
  have hld : ∀ d t x off, o = .load d t x off → Agg.isComposite t = false := by
    rintro d t x off rfl; cases t <;> first | rfl | (simp [instrOk] at hok)
  have hlow := AggProof.low_eval (top := FB) ctx [] (Raw.view R a.slots) o
  have hf1 := hlow.fits hfit trivial h1
  have h1' := hlow.run hfit trivial h1 F
  have hkeep := keeps_eval ctx [] (Raw.view R a.slots) o M v M' h1
  have hroom' : M'.frames ≤ ctx.platform.frameRoom := by rw [hkeep]; exact hroom
  have hE' : FB + M'.frames = b + size ctx r a.fd := by rw [hkeep]; exact hE
  obtain ⟨RT1, hrun, hR1, hT1, hLX⟩ :=
    exec_loads H hc hg ho hmv (STK := STK) (MT := mixB FB M F) hR hT hB hfs
  have hrd : ∀ (g : Nat → Nat) (A : Stk.Activation), A.slots = Raw.Regs.init →
      Raw.Op.eval (fctx ctx r) [] (Raw.view RT1 A.slots) (Op.map (ren o) g o) (mixB FB M F) =
        .ok (v, mixB FB M' F) := by
    intro g A hA
    rw [eval_fctx, eval_map]
    refine eval_lax ctx [] h1' hmv hst fun l hl hw => ?_
    have := hLX l hl hw
    simp only [Raw.view, ren_lt ho hl, ↓reduceIte]
    exact this
  have hfs' : FS ctx r (mixB FB M' F) b a := hfs.agree fun x hx _ => high_eq (Nat.le_trans hFB hx)
  have hsk' : SK ctx r BE FB (mixB FB M' F) b stk STK :=
    hsk.agree fun y hy _ => high_eq hy
  have htr := trInstr_op (lay ctx r a.fd) ho hmv s
  generalize hk : (loads (lay ctx r a.fd) o).length = k at hrun
  cases hd : o.dest with
  | none =>
    have hcode : (TA ctx r a k).fd.body.code[(TA ctx r a k).pc]? =
        some (.op (Op.map (ren o) id o) (node s)) := by
      refine code_TA' hc (f := fun _ => .op (Op.map (ren o) id o) (node s)) ?_
      rw [htr]
      simp only [trOp, hd]
      rw [← hk, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have e2 := step_op (c := fctx ctx r) (STK := STK) hcode (notCall_map ho _ _) (hrd id _ rfl)
    simp only [dest_map, hd, Option.map_none, Raw.setDest] at e2
    refine ⟨k, _, (LTS.run_add_ok hrun).trans (strict_cons e2 hR1.noAgg rfl),
      hf1, ⟨F, rfl⟩, hroom', ?_⟩
    simp only [Raw.setDest]
    exact .run hg hR1 (hT1.trans hT) hE' (hfs'.congr rfl rfl) hsk'
  | some d =>
    obtain ⟨w, rfl⟩ := AggProof.eval_dest ctx [] h1 hd
    obtain ⟨n, rfl, hn⟩ := eval_int ctx h1 (bounded_view H hR hfs) hmv hld
    have hdr := hres d (locs_dest hd)
    by_cases h32 : 32 ≤ d
    · have hl := lt_nslots hc (locs_dest hd) h32
      have hcode1 : (TA ctx r a k).fd.body.code[(TA ctx r a k).pc]? =
          some (.op (Op.map (ren o) (fun _ => t5) o) (4 * a.pc + k + 1)) := by
        refine code_TA' hc (f := fun nx => .op (Op.map (ren o) (fun _ => t5) o) nx) ?_
        rw [htr]
        simp only [trOp, hd, h32, ↓reduceIte]
        rw [← hk, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hcode2 : (TA ctx r a (k + 1)).fd.body.code[(TA ctx r a (k + 1)).pc]? =
          some (.stf ((lay ctx r a.fd).off d) t5 (node s)) := by
        refine code_TA' hc (f := fun _ => .stf ((lay ctx r a.fd).off d) t5 (node s)) ?_
        rw [htr]
        simp only [trOp, hd, h32, ↓reduceIte]
        rw [← hk, List.getElem?_append_right (Nat.le_succ _), Nat.succ_sub (Nat.le_refl _), Nat.sub_self]
        rfl
      have e2 := step_op (c := fctx ctx r) (STK := STK) hcode1 (notCall_map ho _ _)
        (hrd (fun _ => t5) _ rfl)
      simp only [dest_map, hd, Option.map_some, Raw.setDest, Raw.write,
        show t5 < 32 by decide, ↓reduceIte] at e2
      have hR2 := hR1.scratch reserved_t5 (by decide) (v := .int n) rfl
      have hin := slot_in (ctx := ctx) (r := r) (b := b) h32 hl
      have hW := H.room
      have e3 := step_stf (c := fctx ctx r) (STK := STK) (MT := mixB FB M' F) hcode2
        (RT := RT1.set t5 (.int n)) (hT1.trans hT) hB (slot_addr b a.fd d)
        (by show _ < 2 ^ Raw.xlen ctx; omega)
      have hbits : (Raw.view (RT1.set t5 (.int n)) (TA ctx r a (k + 1)).slots t5).bits
          (Raw.xlen (fctx ctx r)) = n := by
        show (Raw.Val.int n).bits (Raw.xlen ctx) = n
        exact Nat.mod_eq_of_lt hn
      rw [hbits, wordBytes_fctx] at e3
      have hrun2 := (LTS.run_add_ok hrun).trans
          (strict_cons e2 hR2.noAgg (strict_cons (n := 0) e3 hR2.noAgg rfl))
      refine ⟨k + 1, _, hrun2, hf1, ?_, hroom', ?_⟩
      · exact mix_write _ (by omega)
      · simp only [Raw.setDest, Raw.write, Nat.not_lt.2 h32, ↓reduceIte]
        refine .run hg hR2 (hT1.trans hT) hE' ?_ (hsk'.agree fun y hy hyb => ?_)
        · refine (hfs'.write_slot h32 hl (by rw [safecc.C.Mem.leBytes_length]; exact hW)
            (SV_word _ _ _ _ hW) ?_).congr rfl rfl
          intro m hm; cases hm; exact hn
        · simp only [Raw.Mem.write, show ¬(b + (d - 32) * r ≤ y ∧
            y < b + (d - 32) * r + (safecc.C.Mem.leBytes (Stk.wordBytes ctx) n).length) by omega,
            ↓reduceIte]
    · have hcode : (TA ctx r a k).fd.body.code[(TA ctx r a k).pc]? =
          some (.op (Op.map (ren o) id o) (node s)) := by
        refine code_TA' hc (f := fun _ => .op (Op.map (ren o) id o) (node s)) ?_
        rw [htr]
        simp only [trOp, hd, h32, ↓reduceIte]
        rw [← hk, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have e2 := step_op (c := fctx ctx r) (STK := STK) hcode (notCall_map ho _ _) (hrd id _ rfl)
      simp only [dest_map, hd, Option.map_some, id, Raw.setDest, Raw.write,
        Nat.lt_of_not_le h32, ↓reduceIte] at e2
      have hR2 := hR1.set hdr (v := .int n) (v' := .int n) (fun m hm => by cases hm; exact hn)
        rfl (fun _ => rfl) rfl
      refine ⟨k, _, (LTS.run_add_ok hrun).trans (strict_cons e2 hR2.noAgg rfl),
        hf1, ⟨F, rfl⟩, hroom', ?_⟩
      simp only [Raw.setDest, Raw.write, Nat.lt_of_not_le h32, ↓reduceIte]
      refine .run hg hR2 ?_ hE' (hfs'.congr rfl rfl) hsk'
      simp only [Raw.Regs.set, RG.tp_ne hdr, ↓reduceIte]
      exact hT1.trans hT

end safecc.Compiler.FrameProof
