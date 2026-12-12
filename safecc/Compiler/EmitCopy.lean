-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitCtl

/-!
# Pass 10, emit: copies

A `copy` (§6.5.16.1p2: assignment of a structure; §6.7.9p13: its
initialisation) moves `n` bytes one at a time through `t4`, with `ra`
holding an address whose offset does not fit an immediate. The places are
equal or apart, so the bytes the machine reads are the source's.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config trunc)
open Sel (ofInt)
open SelSim (ofInt_lt)
open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open StackProof (rbind_ok rpure_ok)

/-! ## The machine's bytes -/

section Bytes

/-- The address `rs + off`, through `ra` when the offset does not fit. -/
def viaRa (X : Nat) (rs : Reg) (off : Int) (k : Reg → Int → Instr) : List Instr :=
  if Rv.fits 12 off then [k rs off]
  else Emit.li X Emit.ra (ofInt X off) ++ [.op .add Emit.ra Emit.ra rs, k Emit.ra 0]

theorem copyBytes_eq (X : Nat) (dst src : Stk.Place) (n : Nat) :
    Emit.copyBytes X dst src n = (List.range n).flatMap fun (j : Nat) =>
      viaRa X (Emit.base src).1 ((Emit.base src).2 + (j : Int))
          (fun r i => .load .lbu Emit.t4 r i) ++
        viaRa X (Emit.base dst).1 ((Emit.base dst).2 + (j : Int))
          (fun r i => .store .sb r Emit.t4 i) := by
  unfold Emit.copyBytes viaRa
  generalize Emit.base src = p
  generalize Emit.base dst = q
  rfl

variable (cfg : Config)

theorem viaRa_simple (rs : Reg) (off : Int) (k : Reg → Int → Instr)
    (hk : ∀ r i, simple (k r i) = true) : ∀ i ∈ viaRa cfg.xlen rs off k, simple i = true := by
  unfold viaRa
  split
  · simp [hk]
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact li_simple _ _ _ i hi
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl
      · rfl
      · exact hk _ _

theorem viaRa_noMem (rs : Reg) (off : Int) (k : Reg → Int → Instr)
    (hk : ∀ r i, isMem (k r i) = false) : ∀ i ∈ viaRa cfg.xlen rs off k, isMem i = false := by
  unfold viaRa
  split
  · simp [hk]
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact li_noMem _ _ _ i hi
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl
      · rfl
      · exact hk _ _

/-- `viaRa` reaches memory only through its last instruction, at the
address `rs + off`: the instructions before it neither load nor store. -/
theorem viaRa_clean {rs : Reg} (hrs : rs ≠ Emit.ra) (off : Int) (k : Reg → Int → Instr)
    (s : State)
    (hk : ∀ y r i, trunc cfg.xlen ((s.set Emit.ra y).get r + i) = trunc cfg.xlen (s.get rs + off) →
      noFault cfg (s.set Emit.ra y) (k r i)) :
    Clean cfg s (viaRa cfg.xlen rs off k) := by
  unfold viaRa
  split
  · have := hk (s.get Emit.ra) rs off (by rw [set_get_self s ra_ne_zero])
    rw [set_get_self s ra_ne_zero] at this
    exact (clean_cons cfg).2 ⟨this, clean_nil cfg _⟩
  · refine (clean_append cfg).2 ⟨clean_noMem cfg _ (li_noMem _ _ _), ?_⟩
    rw [li_spec cfg ra_ne_zero]
    refine (clean_cons cfg).2 ⟨trivial, (clean_cons cfg).2 ⟨?_, clean_nil cfg _⟩⟩
    have e : sexec cfg (s.set Emit.ra (ofInt cfg.xlen off % 2 ^ cfg.xlen))
        (.op .add Emit.ra Emit.ra rs) =
        s.set Emit.ra (trunc cfg.xlen ((ofInt cfg.xlen off : Nat) + s.get rs)) := by
      simp only [sexec]
      rw [St.get_set_same ra_ne_zero, St.get_set_ne hrs, Nat.mod_eq_of_lt (ofInt_lt _ _),
        St.set_set_same]
      rfl
    rw [e]
    refine hk _ _ _ ?_
    rw [St.get_set_same ra_ne_zero, Int.add_zero, trunc_nat (trunc_lt _ _),
      show ((ofInt cfg.xlen off : Nat) : Int) = (trunc cfg.xlen off : Nat) from rfl,
      trunc_add_trunc, Int.add_comm]

theorem viaRa_spec {rs : Reg} (hrs : rs ≠ Emit.ra) (off : Int) (k : Reg → Int → Instr)
    (s : State) :
    ∃ y r i, (viaRa cfg.xlen rs off k).foldl (sexec cfg) s = sexec cfg (s.set Emit.ra y) (k r i) ∧
      trunc cfg.xlen ((s.set Emit.ra y).get r + i) = trunc cfg.xlen (s.get rs + off) := by
  unfold viaRa
  split
  · refine ⟨s.get Emit.ra, rs, off, ?_, ?_⟩ <;> rw [set_get_self s ra_ne_zero]; rfl
  · refine ⟨trunc cfg.xlen ((ofInt cfg.xlen off : Nat) + s.get rs), Emit.ra, 0, ?_, ?_⟩
    · rw [List.foldl_append, li_spec cfg ra_ne_zero, List.foldl_cons, List.foldl_cons,
        List.foldl_nil]
      simp only [sexec]
      rw [St.get_set_same ra_ne_zero, St.get_set_ne hrs, Nat.mod_eq_of_lt (ofInt_lt _ _),
        St.set_set_same]
      rfl
    · rw [St.get_set_same ra_ne_zero, Int.add_zero, trunc_nat (trunc_lt _ _),
        show ((ofInt cfg.xlen off : Nat) : Int) = (trunc cfg.xlen off : Nat) from rfl,
        trunc_add_trunc, Int.add_comm]

theorem leBytes_one (b : UInt8) : safecc.C.Mem.leBytes 1 (b.toNat % 2 ^ (8 * 1)) = [b] := by
  simp only [safecc.C.Mem.leBytes, List.cons.injEq, and_true]
  rw [Nat.mod_eq_of_lt (by have := b.toNat_lt; simpa using this),
    Nat.mod_eq_of_lt (by have := b.toNat_lt; simpa using this)]
  exact UInt8.ofNat_toNat

/-- One byte: from `bs + os` to `bd + od`, through `t4`; only `t4` and `ra`
change among the registers. -/
theorem byte_spec (s : State) {bs bd : Reg} (hbs : bs ≠ Emit.ra) (hbd : bd ≠ Emit.ra)
    (hbd4 : bd ≠ Emit.t4) (os od : Int)
    (hs : safecc.C.Interp.inDevice cfg.platform (trunc cfg.xlen (s.get bs + os)) 1 = false)
    (hd : safecc.C.Interp.inDevice cfg.platform (trunc cfg.xlen (s.get bd + od)) 1 = false)
    (hl : accessOk cfg false (trunc cfg.xlen (s.get bs + os)) 1)
    (hr : accessOk cfg true (trunc cfg.xlen (s.get bd + od)) 1) :
    Clean cfg s (viaRa cfg.xlen bs os (fun r i => .load .lbu Emit.t4 r i) ++
        viaRa cfg.xlen bd od (fun r i => .store .sb r Emit.t4 i)) ∧
    ∃ s1 : State, (viaRa cfg.xlen bs os (fun r i => .load .lbu Emit.t4 r i) ++
        viaRa cfg.xlen bd od (fun r i => .store .sb r Emit.t4 i)).foldl (sexec cfg) s =
      s1.write (trunc cfg.xlen (s.get bd + od)) [s.mem (trunc cfg.xlen (s.get bs + os))] ∧
      s1.mem = s.mem ∧ s1.events = s.events ∧ s1.pc = s.pc ∧
      ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s1.get r = s.get r := by
  obtain ⟨y1, r1, i1, hf1, ha1⟩ := viaRa_spec cfg hbs os (fun r i => .load .lbu Emit.t4 r i) s
  have hcl : Clean cfg s (viaRa cfg.xlen bs os (fun r i => .load .lbu Emit.t4 r i) ++
      viaRa cfg.xlen bd od (fun r i => .store .sb r Emit.t4 i)) := by
    refine (clean_append cfg).2 ⟨?_, ?_⟩
    · refine viaRa_clean cfg hbs _ _ _ fun y r i h => ?_
      show accessOk cfg false (trunc cfg.xlen (_ + i)) 1
      rw [h]; exact hl
    rw [hf1]
    refine viaRa_clean cfg hbd _ _ _ fun y r i h => ?_
    show accessOk cfg true (trunc cfg.xlen (_ + i)) 1
    rw [h]
    have : (sexec cfg (s.set Emit.ra y1) (.load .lbu Emit.t4 r1 i1)).get bd = s.get bd := by
      simp only [sexec]
      rw [St.get_set_ne hbd4]
      unfold Rv.loadBytes
      split <;> exact St.get_set_ne hbd
    rw [this]; exact hr
  refine ⟨hcl, ?_⟩
  rw [List.foldl_append, hf1]
  generalize hA : trunc cfg.xlen (s.get bs + os) = A at hs ha1
  have hv : (sexec cfg (s.set Emit.ra y1) (.load .lbu Emit.t4 r1 i1)) =
      (s.set Emit.ra y1).set Emit.t4 (s.mem A).toNat := by
    simp only [sexec]
    rw [ha1]
    unfold Rv.loadBytes
    rw [show Rv.LdOp.lbu.bytes = 1 from rfl, hs]
    simp [State.read, safecc.C.Mem.leValue, Rv.LdOp.extend, Rv.LdOp.signed,
      St.set_mem]
  rw [hv]
  generalize hs2 : (s.set Emit.ra y1).set Emit.t4 (s.mem A).toNat = s2
  obtain ⟨y2, r2, i2, hf2, ha2⟩ := viaRa_spec cfg hbd od (fun r i => .store .sb r Emit.t4 i) s2
  rw [hf2]
  have hbd2 : s2.get bd = s.get bd := by
    rw [← hs2, St.get_set_ne hbd4, St.get_set_ne hbd]
  rw [hbd2] at ha2
  refine ⟨s2.set Emit.ra y2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sexec]
    rw [ha2, show (Rv.StOp.sb).bytes = 1 from rfl, storeBytes_low cfg _ _ hd,
      St.get_set_ne t4_ne_ra, ← hs2, St.get_set_same t4_ne_zero, leBytes_one]
  · rw [St.set_mem, ← hs2, St.set_mem, St.set_mem]
  · rw [St.set_events, ← hs2, St.set_events, St.set_events]
  · rw [St.set_pc, ← hs2, St.set_pc, St.set_pc]
  · intro r h1 h2
    rw [St.get_set_ne h1, ← hs2, St.get_set_ne h2, St.get_set_ne h1]

theorem trunc_add_nat {X : Nat} {z : Int} {A j : Nat} (h : trunc X z = A) (hj : A + j < 2 ^ X) :
    trunc X (z + j) = A + j := by
  rw [← trunc_add_trunc, h, show ((A : Nat) : Int) + (j : Int) = ((A + j : Nat) : Int) by push_cast; rfl]
  exact trunc_nat hj

/-- The bytes of a copy: what the machine leaves in memory is the bytes at
`As` copied to `Ad`, when the two ranges are equal or apart and hold no
device. -/
theorem copy_spec (s : State) {bs bd : Reg} (hbs : bs ≠ Emit.ra) (hbs4 : bs ≠ Emit.t4)
    (hbd : bd ≠ Emit.ra) (hbd4 : bd ≠ Emit.t4) (os od : Int) {n As Ad : Nat}
    (hAs : trunc cfg.xlen (s.get bs + os) = As) (hAd : trunc cfg.xlen (s.get bd + od) = Ad)
    (hs : As + n < 2 ^ cfg.xlen) (hd : Ad + n < 2 ^ cfg.xlen)
    (hov : As = Ad ∨ As + n ≤ Ad ∨ Ad + n ≤ As)
    (hdev : ∀ j < n, safecc.C.Interp.inDevice cfg.platform (As + j) 1 = false ∧
      safecc.C.Interp.inDevice cfg.platform (Ad + j) 1 = false)
    (hrom : ∀ j < n, accessOk cfg false (As + j) 1 ∧ accessOk cfg true (Ad + j) 1) :
    Clean cfg s ((List.range n).flatMap fun (j : Nat) =>
        viaRa cfg.xlen bs (os + (j : Int)) (fun r i => .load .lbu Emit.t4 r i) ++
          viaRa cfg.xlen bd (od + (j : Int)) (fun r i => .store .sb r Emit.t4 i)) ∧
    ∃ s', ((List.range n).flatMap fun (j : Nat) =>
        viaRa cfg.xlen bs (os + (j : Int)) (fun r i => .load .lbu Emit.t4 r i) ++
          viaRa cfg.xlen bd (od + (j : Int)) (fun r i => .store .sb r Emit.t4 i)).foldl
          (sexec cfg) s = s' ∧
      (∀ y, s'.mem y = if Ad ≤ y ∧ y < Ad + n then s.mem (As + (y - Ad)) else s.mem y) ∧
      s'.events = s.events ∧ s'.pc = s.pc ∧
      ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s'.get r = s.get r := by
  suffices key : ∀ m ≤ n, Clean cfg s ((List.range m).flatMap fun (j : Nat) =>
        viaRa cfg.xlen bs (os + (j : Int)) (fun r i => .load .lbu Emit.t4 r i) ++
          viaRa cfg.xlen bd (od + (j : Int)) (fun r i => .store .sb r Emit.t4 i)) ∧
      ∃ s', ((List.range m).flatMap fun (j : Nat) =>
        viaRa cfg.xlen bs (os + (j : Int)) (fun r i => .load .lbu Emit.t4 r i) ++
          viaRa cfg.xlen bd (od + (j : Int)) (fun r i => .store .sb r Emit.t4 i)).foldl
          (sexec cfg) s = s' ∧
      (∀ y, s'.mem y = if Ad ≤ y ∧ y < Ad + m then s.mem (As + (y - Ad)) else s.mem y) ∧
      s'.events = s.events ∧ s'.pc = s.pc ∧
      ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s'.get r = s.get r from key n (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨clean_nil cfg _, s, rfl, fun y => ?_, rfl, rfl, fun _ _ _ => rfl⟩
    simp only [Nat.add_zero]
    split
    · omega
    · rfl
  | succ m ih =>
    intro hm
    obtain ⟨hcl1, s1, hf, hmem, hev, hpc, hreg⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.foldl_append, hf, List.flatMap_singleton,
      clean_append, hf]
    have hgs : s1.get bs = s.get bs := hreg bs hbs hbs4
    have hgd : s1.get bd = s.get bd := hreg bd hbd hbd4
    have hAs' : trunc cfg.xlen (s1.get bs + (os + (m : Int))) = As + m := by
      rw [hgs, ← Int.add_assoc]; exact trunc_add_nat hAs (by omega)
    have hAd' : trunc cfg.xlen (s1.get bd + (od + (m : Int))) = Ad + m := by
      rw [hgd, ← Int.add_assoc]; exact trunc_add_nat hAd (by omega)
    obtain ⟨hd1, hd2⟩ := hdev m (by omega)
    obtain ⟨hcl2, s2, hf2, hm2, he2, hp2, hr2⟩ := byte_spec cfg s1 hbs hbd hbd4 (os + (m : Int))
      (od + (m : Int)) (by rw [hAs']; exact hd1) (by rw [hAd']; exact hd2)
      (by rw [hAs']; exact (hrom m (by omega)).1) (by rw [hAd']; exact (hrom m (by omega)).2)
    rw [hf2, hAs', hAd']
    refine ⟨⟨hcl1, hcl2⟩, _, rfl, fun y => ?_, by show s2.events = _; rw [he2, hev], ?_, ?_⟩
    · have hsrc : s1.mem (As + m) = s.mem (As + m) := by
        rw [hmem]
        split
        · omega
        · rfl
      simp only [State.write, List.length_singleton]
      split
      · rename_i hy
        have : y = Ad + m := by omega
        subst this
        simp only [Nat.sub_self, List.getD_cons_zero, hsrc]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
          show As + (Ad + m - Ad) = As + m by omega]
      · rename_i hy
        rw [hm2, hmem]
        split <;> split <;> first | rfl | omega
    · show s2.pc = s.pc
      rw [hp2, hpc]
    · intro r h1 h2
      show s2.get r = s.get r
      rw [hr2 r h1 h2, hreg r h1 h2]

end Bytes

/-! ## The source's places -/

section Places

variable {β : Type} {ctx : Ctx Stk.Graph}

/-- Address `A` holds the `n` bytes of place `p`, as the source computes
it with registers `r` and memory `M`. -/
def PlaceAt (ctx : Ctx Stk.Graph) (r : Raw.Regs) (M : Raw.Mem) : Stk.Place → Nat → Nat → Prop
  | .mem t off, n, A => A = Stk.memAddr ctx r t off ∧ M.canAccess A n = true
  | .buf off, _, A => ∃ g, r Stk.gp = .int g ∧ A = g + off
  | .frame off, _, A => (r Stk.tp).isWord = true ∧
      A = ofInt (Raw.xlen ctx) ((r Stk.tp).bits (Raw.xlen ctx) + off)
  | .slot _, _, _ => False

theorem get_ok {M M1 x : Raw.Mem} (h : (get : Raw.Act Raw.Mem) M = .ok (x, M1)) : x = M ∧ M1 = M := by
  cases h; exact ⟨rfl, rfl⟩

theorem modify_ok {f : Raw.Mem → Raw.Mem} {M M1 : Raw.Mem} {u : PUnit}
    (h : (modify f : Raw.Act PUnit) M = .ok (u, M1)) : M1 = f M := by
  cases h; rfl

theorem readPlace_ok {r : Raw.Regs} {p : Stk.Place} {n : Nat} {M M1 : Raw.Mem}
    {bs : List UInt8} (h : Stk.readPlace ctx r p n M = .ok (bs, M1)) (hns : ∀ l, p ≠ .slot l) :
    M1 = M ∧ ∃ A, bs = M.read A n ∧ PlaceAt ctx r M p n A := by
  cases p with
  | mem t off =>
    simp only [Stk.readPlace] at h
    split at h
    case isFalse => cases h
    obtain ⟨u, M2, h1, h2⟩ := rbind_ok h
    obtain ⟨hca, rfl⟩ := access_inv h1
    obtain ⟨x, M3, h3, h4⟩ := rbind_ok h2
    obtain ⟨rfl, rfl⟩ := get_ok h3
    obtain ⟨rfl, rfl⟩ := rpure_ok h4
    exact ⟨rfl, _, rfl, rfl, hca⟩
  | buf off =>
    simp only [Stk.readPlace] at h
    cases hg : r Stk.gp with
    | int g =>
      rw [hg] at h
      obtain ⟨x, M3, h3, h4⟩ := rbind_ok h
      obtain ⟨rfl, rfl⟩ := get_ok h3
      obtain ⟨rfl, rfl⟩ := rpure_ok h4
      exact ⟨rfl, _, rfl, g, hg, rfl⟩
    | _ => rw [hg] at h; cases h
  | slot l => exact absurd rfl (hns l)
  | frame off =>
    simp only [Stk.readPlace] at h
    obtain ⟨A, M2, h1, h2⟩ := rbind_ok h
    unfold Stk.frameAddr at h1
    split at h1
    case isFalse => cases h1
    rename_i hw
    obtain ⟨rfl, rfl⟩ := rpure_ok h1
    obtain ⟨x, M3, h3, h4⟩ := rbind_ok h2
    obtain ⟨rfl, rfl⟩ := get_ok h3
    obtain ⟨rfl, rfl⟩ := rpure_ok h4
    exact ⟨rfl, _, rfl, hw, rfl⟩

theorem writePlace_ok {R sl : Raw.Regs} {p : Stk.Place} {bs : List UInt8} {M M1 : Raw.Mem}
    {w : Raw.Regs × Raw.Regs} (h : Stk.writePlace ctx R sl p bs M = .ok (w, M1))
    (hns : ∀ l, p ≠ .slot l) :
    w = (R, sl) ∧ ∃ A, M1 = M.write A bs ∧ PlaceAt ctx (Raw.view R sl) M p bs.length A := by
  cases p with
  | mem t off =>
    simp only [Stk.writePlace] at h
    split at h
    case isFalse => cases h
    obtain ⟨u, M2, h1, h2⟩ := rbind_ok h
    obtain ⟨hca, rfl⟩ := access_inv h1
    obtain ⟨x, M3, h3, h4⟩ := rbind_ok h2
    have := modify_ok h3
    subst this
    obtain ⟨rfl, rfl⟩ := rpure_ok h4
    exact ⟨rfl, _, rfl, rfl, hca⟩
  | buf off =>
    simp only [Stk.writePlace] at h
    cases hg : R Stk.gp with
    | int g =>
      rw [hg] at h
      obtain ⟨x, M3, h3, h4⟩ := rbind_ok h
      have := modify_ok h3
      subst this
      obtain ⟨rfl, rfl⟩ := rpure_ok h4
      refine ⟨rfl, _, rfl, g, ?_, rfl⟩
      rw [view_low (by decide)]; exact hg
    | _ => rw [hg] at h; cases h
  | slot l => exact absurd rfl (hns l)
  | frame off =>
    simp only [Stk.writePlace] at h
    obtain ⟨A, M2, h1, h2⟩ := rbind_ok h
    unfold Stk.frameAddr at h1
    split at h1
    case isFalse => cases h1
    rename_i hw
    obtain ⟨rfl, rfl⟩ := rpure_ok h1
    obtain ⟨x, M3, h3, h4⟩ := rbind_ok h2
    have := modify_ok h3
    subst this
    obtain ⟨rfl, rfl⟩ := rpure_ok h4
    exact ⟨rfl, _, rfl, hw, rfl⟩

end Places

/-! ## What the check says of a copy -/

section Check

/-- What the check asks of a place of a copy of `n` bytes, in a frame of
`S` bytes, with the buffers' first `B` bytes in use. -/
def PlaceOk (S : Int) (B : Nat) : Stk.Place → Nat → Prop
  | .mem t _, _ => t < 32 ∧ owned t = false
  | .buf off, n => off + n ≤ B
  | .frame off, n => -S ≤ off ∧ off + n ≤ 0
  | .slot _, _ => False

/-- The two places of a copy are not two objects, and two places of one
base are equal or apart. -/
def Apart : Stk.Place → Stk.Place → Nat → Prop
  | .buf a, .buf b, n => Emit.apart a b n = true
  | .frame a, .frame b, n => Emit.apart a b n = true
  | .mem .., .mem .., _ => False
  | _, _, _ => True

theorem instrOk_copy {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {dst src : Stk.Place} {n nx : Nat}
    (h : Emit.instrOk X dm B S en (.copy dst src n nx) = true) :
    PlaceOk S B dst n ∧ PlaceOk S B src n ∧ Apart dst src n := by
  unfold Emit.instrOk at h
  cases dst <;> cases src <;>
    simp_all [Emit.regs, PlaceOk, Apart, Emit.inBuf, Emit.inFrame]

end Check

/-! ## Where the places lie on the machine -/

section Zones

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- Where the `n` bytes at `A` of a place lie: objects below `top`, the
buffers from `top`, the frame of the running function, which ends at `E`,
from its suspended activations' end `e`. -/
def Zone (top FB e E : Nat) : Stk.Place → Nat → Nat → Prop
  | .mem .., n, A => A + n ≤ top
  | .buf off, n, A => A = top + off ∧ A + n ≤ FB
  | .frame off, n, A => (A : Int) = E + off ∧ e ≤ A ∧ A + n ≤ E
  | .slot _, _, _ => False

theorem place_machine (H : Hyp t ctx c) (L : Lay t ctx c V B FB top) {R sl : Raw.Regs} {M : Raw.Mem}
    {s : State} {e f : Nat} (hmi : MI ctx top S0 M) (hrg : RG t ctx top R s)
    (htp : R Stk.tp = .int (e + f)) (hef : e + f ≤ FB + room ctx)
    (he2 : e + f + room ctx < 2 ^ t.xlen) (hte : top ≤ e)
    {p : Stk.Place} {n A : Nat} (hok : PlaceOk f B p n) (hp : PlaceAt ctx (Raw.view R sl) M p n A) :
    (Emit.base p).1 ≠ Emit.ra ∧ (Emit.base p).1 ≠ Emit.t4 ∧
      trunc t.xlen (s.get (Emit.base p).1 + (Emit.base p).2) = A ∧ A + n ≤ FB + room ctx ∧
      max 4096 ctx.platform.floor ≤ A ∧ Zone top FB e (e + f) p n A ∧ ∀ k < n, Clear ctx (A + k) := by
  have hfit := L.fit
  have hbuf := L.buf
  cases p with
  | mem u off =>
    obtain ⟨hu, huo⟩ := hok
    obtain ⟨rfl, hca⟩ := hp
    have hlt := hmi.access hca
    refine ⟨reg_ne_ra hu huo, reg_ne_t4 hu huo, ?_, by omega, hmi.access_low hca, hlt,
      fun k hk => hmi.clear_access hca (by omega) (by omega)⟩
    show trunc t.xlen (s.get (reg u) + off) = _
    rw [hrg.regs u hu huo]
    unfold Stk.memAddr
    rw [view_low hu, H.xlen]
    rfl
  | buf off =>
    have hok : off + n ≤ B := hok
    obtain ⟨g, hg, rfl⟩ := hp
    rw [view_low (by decide), hrg.gp] at hg
    cases hg
    have htop : top < 2 ^ t.xlen := by omega
    refine ⟨show reg Stk.gp ≠ Emit.ra by decide, show reg Stk.gp ≠ Emit.t4 by decide, ?_,
      by omega, by have := hmi.floor; omega, ⟨rfl, by omega⟩, fun k _ => hmi.clear_high (by omega)⟩
    show trunc t.xlen (s.get (reg Stk.gp) + (off : Int)) = _
    rw [hrg.regs _ (by decide) (by decide), hrg.gp, bits_int htop,
      show ((top : Nat) : Int) + (off : Int) = ((top + off : Nat) : Int) by push_cast; rfl]
    exact trunc_nat (by omega)
  | slot l => exact hok.elim
  | frame off =>
    obtain ⟨hlo, hhi⟩ : -(f : Int) ≤ off ∧ off + n ≤ 0 := hok
    obtain ⟨-, rfl⟩ := hp
    rw [view_low (by decide), htp, H.xlen, bits_int (by omega)]
    have hzl : ((e + f : Nat) : Int) + off < (2 : Int) ^ t.xlen := by
      have : ((e + f : Nat) : Int) < ((2 ^ t.xlen : Nat) : Int) := by exact_mod_cast (by omega)
      push_cast at this; omega
    have hA : ((ofInt t.xlen (((e + f : Nat) : Int) + off) : Nat) : Int) = ((e + f : Nat) : Int) + off := by
      unfold ofInt
      rw [Int.emod_eq_of_lt (by omega) hzl, Int.toNat_of_nonneg (by omega)]
    refine ⟨show reg Stk.tp ≠ Emit.ra by decide, show reg Stk.tp ≠ Emit.t4 by decide, ?_,
      by omega, by have := hmi.floor; omega, ⟨hA, by omega, by omega⟩,
      fun k _ => hmi.clear_high (by omega)⟩
    show trunc t.xlen (s.get (reg Stk.tp) + off) = _
    rw [hrg.regs _ tp_lt tp_owned, htp, bits_int (by omega)]
    rfl

/-- The two places of a copy hold equal or apart ranges. -/
theorem zones_apart {e E : Nat} (hb : top ≤ FB) (hFe : FB ≤ e) {dst src : Stk.Place}
    {n Ad As : Nat} (hap : Apart dst src n) (hd : Zone top FB e E dst n Ad)
    (hs : Zone top FB e E src n As) : As = Ad ∨ As + n ≤ Ad ∨ Ad + n ≤ As := by
  cases dst <;> cases src <;> simp only [Zone, Apart] at hd hs hap
  all_goals first
    | exact hap.elim
    | exact hd.elim
    | exact hs.elim
    | omega
    | (simp only [Emit.apart, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hap; omega)

end Zones

/-! ## The step -/

section Step

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

theorem RG.of_get {R : Raw.Regs} {s s' : State} (h : RG t ctx top R s)
    (hg : ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s'.get r = s.get r) : RG t ctx top R s' :=
  ⟨fun l hl ho => by rw [hg _ (reg_ne_ra hl ho) (reg_ne_t4 hl ho)]; exact h.regs l hl ho,
    h.bnd, h.gp, h.sp⟩

theorem read_getD (M : Raw.Mem) {A n i : Nat} (hi : i < n) :
    (M.read A n).getD i 0 = M.bytes (A + i) := by
  simp [Raw.Mem.read, List.getD_eq_getElem?_getD, hi]

/-- `copy` (§6.5.16.1p2, §6.7.9p13): the bytes of one place go to the
other, one at a time. -/
theorem sim_copy (H : Hyp t ctx c) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {dst src : Stk.Place} {n nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.copy dst src n nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨hcl0, -⟩ := open_of hg hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
  obtain ⟨htpe, -⟩ := hop hcl0
  obtain ⟨S, hS, hsz, hok, -⟩ := hg.node hc
  obtain ⟨S', hS', -, -, -, hSnn⟩ := hg.frame
  rw [hS] at hS'; cases hS'
  have hSf : S = ((fsz a.fd : Nat) : Int) := by rw [hsz]; exact hSnn.symm
  obtain ⟨hdo, hso, hap⟩ := instrOk_copy hok
  rw [hSf] at hdo hso
  obtain ⟨hFe, hef, he2⟩ := frame_bounds L hk hg hmi hfr
  have hns : ∀ (p : Stk.Place) l, PlaceOk (fsz a.fd) B p n → p ≠ .slot l := by
    rintro p l hp rfl; exact hp
  -- the source
  simp only [Stk.step, hc] at h
  obtain ⟨bs, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨e1, As, hbs, hpa⟩ := readPlace_ok h1 (fun l => hns _ l hso)
  subst M1 bs
  obtain ⟨w, M2, h3, h4⟩ := rbind_ok h2
  obtain ⟨hw, Ad, hM2, hpd⟩ := writePlace_ok h3 (fun l => hns _ l hdo)
  subst w M2
  obtain ⟨e5, e6⟩ := rpure_ok h4
  subst st' M'
  have hlen : (M.read As n).length = n := by simp [Raw.Mem.read]
  rw [hlen] at hpd
  -- the machine
  have hte : top ≤ e := by have := L.buf; omega
  obtain ⟨hsr, hs4, hAs, hAsn, hAsl, hzs, hcs⟩ :=
    place_machine H L hmi hrg htpe hef he2 hte hso hpa
  obtain ⟨hdr, hd4, hAd, hAdn, hAdl, hzd, hcd⟩ :=
    place_machine H L hmi hrg htpe hef he2 hte hdo hpd
  have hov := zones_apart (top := top) (by have := L.buf; omega) hFe hap hzd hzs
  have hfit := L.fit
  obtain ⟨hcln, s', hf, hm, hev', -, hreg⟩ := copy_spec (cfgOf t ctx c V) s hsr hs4 hdr hd4 _ _
    hAs hAd (by show _ < 2 ^ t.xlen; omega) (by show _ < 2 ^ t.xlen; omega) hov
    (fun j hj => ⟨L.not_dev' (by omega) Nat.one_pos (by omega),
      L.not_dev' (by omega) Nat.one_pos (by omega)⟩)
    (fun j hj => ⟨load_ok L fun k hk => ⟨by omega, by unfold room at *; omega⟩,
      store_ok H L fun k hk => ⟨⟨by omega, by unfold room at *; omega⟩,
        by have := hcd j hj; rwa [show Ad + j + k = Ad + j by omega]⟩⟩)
  rw [show (cfgOf t ctx c V).xlen = t.xlen from rfl] at hf hcln
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.copy dst src n nx) =
      (Emit.copyBytes t.xlen dst src n).map fixed ++ [jmp nx] := rfl
  rw [copyBytes_eq] at he
  have hl : ∀ x ∈ (List.range n).flatMap (fun (j : Nat) =>
      viaRa t.xlen (Emit.base src).1 ((Emit.base src).2 + (j : Int))
          (fun r i => .load .lbu Emit.t4 r i) ++
        viaRa t.xlen (Emit.base dst).1 ((Emit.base dst).2 + (j : Int))
          (fun r i => .store .sb r Emit.t4 i)), simple x = true := by
    intro x hx
    obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_append.1 hx with hx | hx
    · exact viaRa_simple (cfgOf t ctx c V) _ _ _ (fun _ _ => rfl) x hx
    · exact viaRa_simple (cfgOf t ctx c V) _ _ _ (fun _ _ => rfl) x hx
  refine sim_line H hrel (sl := a.slots) hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
    (by simp [Emit.succs]) he hl hcln (hmi.write _ _) ?_ ?_ ?_ rfl rfl ?_ <;> rw [hf]
  · intro y hy hcy
    rw [hm y]
    simp only [Raw.Mem.write, hlen]
    split
    · rename_i hy'
      rw [read_getD M (by omega)]
      exact hmr _ (by omega) (hcs _ (by omega))
    · exact hmr y hy hcy
  · rw [hev']; exact hev
  · exact hrg.of_get hreg
  · intro y hy
    rw [hm y]
    split
    · omega
    · rfl

end Step

end safecc.Compiler.EmitProof
