-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitCtl

/-!
# Pass 10, emit: copies

A `copy` (§6.5.16.1p2: assignment of a structure; §6.7.9p13: its
initialisation) moves `n` bytes through `t4`, in parts of at most a word
(`Emit.copyParts`), with `ra` holding an address whose offset does not fit
an immediate. The places are equal or apart, so the bytes the machine
reads are the source's.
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
abbrev viaRa (X : Nat) (rs : Reg) (off : Int) (k : Reg → Int → Instr) : List Instr :=
  Emit.through X Emit.ra rs off k

/-- The instructions of one part: `w` bytes from `rs + os` to `rd + od`. -/
abbrev partOf (X : Nat) (bs bd : Reg) (os od : Int) (w : Nat) : List Instr :=
  viaRa X bs os (fun r i => .load (Emit.ldn X w) Emit.t4 r i) ++
    viaRa X bd od (fun r i => .store (Emit.stn w) r Emit.t4 i)

theorem copyBytes_eq (X : Nat) (dst src : Stk.Place) (n al : Nat) :
    Emit.copyBytes X dst src n al =
      (Emit.copyParts (Emit.copyWidths X al) 0 n).flatMap fun p =>
        partOf X (Emit.base src).1 (Emit.base dst).1 ((Emit.base src).2 + (p.1 : Int))
          ((Emit.base dst).2 + (p.1 : Int)) p.2 := rfl

/-- A width of a load and a store on a machine with `X`-bit words. -/
def Width (X w : Nat) : Prop := (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ 8 * w ≤ X

theorem ldn_bytes {X w : Nat} (h : Width X w) : (Emit.ldn X w).bytes = w := by
  rcases h.1 with rfl | rfl | rfl | rfl <;> by_cases hX : X = 32 <;>
    simp [Emit.ldn, hX, Rv.LdOp.bytes]

theorem stn_bytes {X w : Nat} (h : Width X w) : (Emit.stn w).bytes = w := by
  rcases h.1 with rfl | rfl | rfl | rfl <;> rfl

/-- The low bytes of what a load puts in the register are those it read. -/
theorem extend_mod {X : Nat} (o : Rv.LdOp) (hX : 8 * o.bytes ≤ X) {n : Nat}
    (hn : n < 2 ^ (8 * o.bytes)) : o.extend X n % 2 ^ (8 * o.bytes) = n := by
  unfold Rv.LdOp.extend
  split
  · have hd : (2 : Int) ^ (8 * o.bytes) ∣ (2 : Int) ^ X := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hX
      exact ⟨2 ^ k, Int.pow_add 2 _ _⟩
    have hn' : (n : Int) < (2 : Int) ^ (8 * o.bytes) := by exact_mod_cast hn
    have hp : (0 : Int) < (2 : Int) ^ X := Int.pow_pos (by decide)
    have key : ((Rv.asSigned (8 * o.bytes) n % (2 : Int) ^ X) % (2 : Int) ^ (8 * o.bytes)) = n := by
      rw [Int.emod_emod_of_dvd _ hd]
      unfold Rv.asSigned
      split
      · exact Int.emod_eq_of_lt (by omega) hn'
      · rw [Int.sub_emod_right]
        exact Int.emod_eq_of_lt (by omega) hn'
    unfold trunc
    have h0 := Int.emod_nonneg (Rv.asSigned (8 * o.bytes) n) (Int.ne_of_gt hp)
    have : ((((Rv.asSigned (8 * o.bytes) n % (2 : Int) ^ X).toNat % 2 ^ (8 * o.bytes) : Nat)) : Int)
        = n := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg h0]
      simpa using key
    exact_mod_cast this
  · exact Nat.mod_eq_of_lt hn

theorem leBytes_leValue : ∀ bs : List UInt8,
    safecc.C.Mem.leBytes bs.length (safecc.C.Mem.leValue bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb := b.toNat_lt
    simp only [safecc.C.Mem.leValue, List.length_cons, safecc.C.Mem.leBytes]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add,
      leBytes_leValue bs, UInt8.ofNat_toNat]

/-- What a store of a loaded value writes: the bytes the load read. -/
theorem stored {X w : Nat} (h : Width X w) {bs : List UInt8} (hl : bs.length = w) :
    safecc.C.Mem.leBytes w
      ((Emit.ldn X w).extend X (safecc.C.Mem.leValue bs) % 2 ^ (8 * w)) = bs := by
  have hb := ldn_bytes h
  have hlt : safecc.C.Mem.leValue bs < 2 ^ (8 * (Emit.ldn X w).bytes) := by
    rw [hb, Nat.pow_mul, ← hl]
    exact FrameProof.leValue_lt bs
  have := extend_mod (Emit.ldn X w) (by rw [hb]; exact h.2) hlt
  rw [hb] at this
  rw [this, ← hl]
  exact leBytes_leValue bs

/-- The parts `ps` follow one another from byte `j` to byte `n`, each of a
width the machine has, at a multiple of its width, which divides `al`. -/
def Parts (X al : Nat) : List (Nat × Nat) → Nat → Nat → Prop
  | [], j, n => j = n
  | (i, w) :: ps, j, n => i = j ∧ Width X w ∧ w ∣ j ∧ w ∣ al ∧ Parts X al ps (j + w) n

theorem parts_le {X al : Nat} : ∀ {ps : List (Nat × Nat)} {j n : Nat}, Parts X al ps j n → j ≤ n
  | [], _, _, h => Nat.le_of_eq h
  | (_, _) :: _, _, _, ⟨_, _, _, _, h⟩ => Nat.le_trans (Nat.le_add_right _ _) (parts_le h)

theorem parts_range {X al w : Nat} (hw : Width X w) (hal : w ∣ al) (j n : Nat) (hj : w ∣ j) : ∀ (k : Nat) (ps : List (Nat × Nat)),
    Parts X al ps (j + k * w) n →
      Parts X al ((List.range k).map (fun i => (j + i * w, w)) ++ ps) j n
  | 0, ps, h => by simpa using h
  | k + 1, ps, h => by
    rw [List.range_succ, List.map_append, List.append_assoc]
    refine parts_range hw hal j n hj k _ ⟨rfl, hw, Nat.dvd_add hj (Nat.dvd_mul_left w k), hal, ?_⟩
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact h

theorem copyParts_parts {X al : Nat} : ∀ (ws : List Nat) (j n : Nat), j ≤ n →
    (∀ w ∈ ws, Width X w ∧ w ∣ al ∧ w ∣ j) → ws.Pairwise (fun a b => b ∣ a) → 8 ≤ X →
    Parts X al (Emit.copyParts (ws ++ [1]) j n) j n
  | [], j, n, hj, _, _, hX => by
    simp only [List.nil_append, Emit.copyParts, Nat.div_one]
    refine parts_range ⟨.inl rfl, by omega⟩ (Nat.one_dvd _) j n (Nat.one_dvd _) (n - j) [] ?_
    show j + (n - j) * 1 = n
    omega
  | w :: ws, j, n, hj, hw, hp, hX => by
    simp only [List.cons_append, Emit.copyParts]
    have := Nat.div_mul_le_self (n - j) w
    obtain ⟨h1, h2, h3⟩ := hw w (List.mem_cons_self ..)
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    exact parts_range h1 h2 j n h3 _ _
      (copyParts_parts ws _ n (by omega) (fun w' h => by
        obtain ⟨h4, h5, h6⟩ := hw w' (List.mem_cons_of_mem _ h)
        exact ⟨h4, h5, Nat.dvd_add h6 (Nat.dvd_trans (hp1 w' h) (Nat.dvd_mul_left w _))⟩) hp2 hX)

/-- The parts of a copy cover its bytes, each at a multiple of its width. -/
theorem copyParts_ok {X : Nat} (hX : 8 ≤ X) (al n : Nat) :
    Parts X al (Emit.copyParts (Emit.copyWidths X al) 0 n) 0 n := by
  refine copyParts_parts _ 0 n (Nat.zero_le _) (fun w hw => ?_)
    (List.Pairwise.filter _ (by decide)) hX
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  refine ⟨⟨?_, h2.1⟩, Nat.dvd_of_mod_eq_zero h2.2, Nat.dvd_zero _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  omega

variable (cfg : Config)

theorem viaRa_simple (rs : Reg) (off : Int) (k : Reg → Int → Instr)
    (hk : ∀ r i, simple (k r i) = true) : ∀ i ∈ viaRa cfg.xlen rs off k, simple i = true :=
  through_simple _ _ rs off k hk

theorem viaRa_clean {rs : Reg} (hrs : rs ≠ Emit.ra) (off : Int) (k : Reg → Int → Instr)
    (s : State)
    (hk : ∀ y r i, trunc cfg.xlen ((s.set Emit.ra y).get r + i) = trunc cfg.xlen (s.get rs + off) →
      noFault cfg (s.set Emit.ra y) (k r i)) :
    Clean cfg s (viaRa cfg.xlen rs off k) :=
  through_clean cfg ra_ne_zero hrs off k s hk

theorem viaRa_spec {rs : Reg} (hrs : rs ≠ Emit.ra) (off : Int) (k : Reg → Int → Instr)
    (s : State) :
    ∃ y r i, (viaRa cfg.xlen rs off k).foldl (sexec cfg) s = sexec cfg (s.set Emit.ra y) (k r i) ∧
      trunc cfg.xlen ((s.set Emit.ra y).get r + i) = trunc cfg.xlen (s.get rs + off) :=
  through_spec cfg ra_ne_zero hrs off k s

/-- One part: `w` bytes from `bs + os` to `bd + od`, through `t4`; only
`t4` and `ra` change among the registers. -/
theorem part_spec (s : State) {bs bd : Reg} (hbs : bs ≠ Emit.ra) (hbd : bd ≠ Emit.ra)
    (hbd4 : bd ≠ Emit.t4) (os od : Int) {w : Nat} (hw : Width cfg.xlen w)
    (hs : safecc.C.Interp.inDevice cfg.platform (trunc cfg.xlen (s.get bs + os)) w = false)
    (hd : safecc.C.Interp.inDevice cfg.platform (trunc cfg.xlen (s.get bd + od)) w = false)
    (hl : accessOk cfg false (trunc cfg.xlen (s.get bs + os)) w)
    (hr : accessOk cfg true (trunc cfg.xlen (s.get bd + od)) w) :
    Clean cfg s (partOf cfg.xlen bs bd os od w) ∧
    ∃ s1 : State, (partOf cfg.xlen bs bd os od w).foldl (sexec cfg) s =
      s1.write (trunc cfg.xlen (s.get bd + od)) (s.read (trunc cfg.xlen (s.get bs + os)) w) ∧
      s1.mem = s.mem ∧ s1.events = s.events ∧ s1.pc = s.pc ∧
      ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s1.get r = s.get r := by
  have hlb := ldn_bytes hw
  have hsb := stn_bytes hw
  have hst : ∀ bs : List UInt8, bs.length = w → safecc.C.Mem.leBytes w
      ((Emit.ldn cfg.xlen w).extend cfg.xlen (safecc.C.Mem.leValue bs) % 2 ^ (8 * w)) = bs :=
    fun bs hb => stored hw hb
  unfold partOf
  generalize Emit.ldn cfg.xlen w = lo at hlb hst ⊢
  generalize Emit.stn w = so at hsb ⊢
  obtain ⟨y1, r1, i1, hf1, ha1⟩ := viaRa_spec cfg hbs os (fun r i => .load lo Emit.t4 r i) s
  have hcl : Clean cfg s (viaRa cfg.xlen bs os (fun r i => .load lo Emit.t4 r i) ++
      viaRa cfg.xlen bd od (fun r i => .store so r Emit.t4 i)) := by
    refine (clean_append cfg).2 ⟨?_, ?_⟩
    · refine viaRa_clean cfg hbs _ _ _ fun y r i h => ?_
      show accessOk cfg false (trunc cfg.xlen (_ + i)) lo.bytes
      rw [h, hlb]; exact hl
    rw [hf1]
    refine viaRa_clean cfg hbd _ _ _ fun y r i h => ?_
    show accessOk cfg true (trunc cfg.xlen (_ + i)) so.bytes
    rw [h, hsb]
    have : (sexec cfg (s.set Emit.ra y1) (.load lo Emit.t4 r1 i1)).get bd = s.get bd := by
      simp only [sexec]
      rw [St.get_set_ne hbd4]
      unfold Rv.loadBytes
      split <;> exact St.get_set_ne hbd
    rw [this]; exact hr
  refine ⟨hcl, ?_⟩
  rw [List.foldl_append, hf1]
  generalize hA : trunc cfg.xlen (s.get bs + os) = A at hs ha1
  generalize hV : lo.extend cfg.xlen (safecc.C.Mem.leValue (s.read A w)) = V at *
  have hv : (sexec cfg (s.set Emit.ra y1) (.load lo Emit.t4 r1 i1)) =
      (s.set Emit.ra y1).set Emit.t4 V := by
    simp only [sexec]
    rw [ha1, hlb]
    unfold Rv.loadBytes
    rw [hs]
    simp only [Bool.false_eq_true, ↓reduceIte, read_set, hV]
  rw [hv]
  generalize hs2 : (s.set Emit.ra y1).set Emit.t4 V = s2
  obtain ⟨y2, r2, i2, hf2, ha2⟩ := viaRa_spec cfg hbd od (fun r i => .store so r Emit.t4 i) s2
  rw [hf2]
  have hbd2 : s2.get bd = s.get bd := by
    rw [← hs2, St.get_set_ne hbd4, St.get_set_ne hbd]
  rw [hbd2] at ha2
  refine ⟨s2.set Emit.ra y2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sexec]
    rw [ha2, hsb, storeBytes_low cfg _ _ hd,
      St.get_set_ne t4_ne_ra, ← hs2, St.get_set_same t4_ne_zero, ← hV,
      hst _ (by simp [State.read])]
  · rw [St.set_mem, ← hs2, St.set_mem, St.set_mem]
  · rw [St.set_events, ← hs2, St.set_events, St.set_events]
  · rw [St.set_pc, ← hs2, St.set_pc, St.set_pc]
  · intro r h1 h2
    rw [St.get_set_ne h1, ← hs2, St.get_set_ne h2, St.get_set_ne h1]

theorem trunc_add_nat {X : Nat} {z : Int} {A j : Nat} (h : trunc X z = A) (hj : A + j < 2 ^ X) :
    trunc X (z + j) = A + j := by
  rw [← trunc_add_trunc, h, show ((A : Nat) : Int) + (j : Int) = ((A + j : Nat) : Int) by push_cast; rfl]
  exact trunc_nat hj

/-- The parts of a copy: what the machine leaves in memory is the bytes at
`As` copied to `Ad`, when the two ranges are equal or apart and hold no
device. -/
theorem copy_spec (s : State) {bs bd : Reg} (hbs : bs ≠ Emit.ra) (hbs4 : bs ≠ Emit.t4)
    (hbd : bd ≠ Emit.ra) (hbd4 : bd ≠ Emit.t4) (os od : Int) {n As Ad al : Nat}
    (hAs : trunc cfg.xlen (s.get bs + os) = As) (hAd : trunc cfg.xlen (s.get bd + od) = Ad)
    (hs : As + n < 2 ^ cfg.xlen) (hd : Ad + n < 2 ^ cfg.xlen)
    (hov : As = Ad ∨ As + n ≤ Ad ∨ Ad + n ≤ As)
    (hdev : ∀ j w, 0 < w → j + w ≤ n →
      safecc.C.Interp.inDevice cfg.platform (As + j) w = false ∧
      safecc.C.Interp.inDevice cfg.platform (Ad + j) w = false)
    (hrom : ∀ j w, j + w ≤ n → Width cfg.xlen w → w ∣ j → w ∣ al →
      accessOk cfg false (As + j) w ∧ accessOk cfg true (Ad + j) w)
    {ps : List (Nat × Nat)} (hps : Parts cfg.xlen al ps 0 n) :
    Clean cfg s (ps.flatMap fun p =>
        partOf cfg.xlen bs bd (os + (p.1 : Int)) (od + (p.1 : Int)) p.2) ∧
    ∃ s', (ps.flatMap fun p =>
        partOf cfg.xlen bs bd (os + (p.1 : Int)) (od + (p.1 : Int)) p.2).foldl (sexec cfg) s = s' ∧
      (∀ y, s'.mem y = if Ad ≤ y ∧ y < Ad + n then s.mem (As + (y - Ad)) else s.mem y) ∧
      s'.events = s.events ∧ s'.pc = s.pc ∧
      ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s'.get r = s.get r := by
  -- from a state `s1` where the bytes below `j` are copied
  suffices key : ∀ (ps : List (Nat × Nat)) (j : Nat) (s1 : State), Parts cfg.xlen al ps j n →
      (∀ y, s1.mem y = if Ad ≤ y ∧ y < Ad + j then s.mem (As + (y - Ad)) else s.mem y) →
      s1.events = s.events → s1.pc = s.pc →
      (∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s1.get r = s.get r) →
      Clean cfg s1 (ps.flatMap fun p =>
        partOf cfg.xlen bs bd (os + (p.1 : Int)) (od + (p.1 : Int)) p.2) ∧
      ∃ s', (ps.flatMap fun p =>
          partOf cfg.xlen bs bd (os + (p.1 : Int)) (od + (p.1 : Int)) p.2).foldl (sexec cfg) s1
            = s' ∧
        (∀ y, s'.mem y = if Ad ≤ y ∧ y < Ad + n then s.mem (As + (y - Ad)) else s.mem y) ∧
        s'.events = s.events ∧ s'.pc = s.pc ∧
        ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s'.get r = s.get r from
    key ps 0 s hps (fun y => by
      simp only [Nat.add_zero]
      split
      · omega
      · rfl) rfl rfl fun _ _ _ => rfl
  intro ps
  induction ps with
  | nil =>
    intro j s1 hp hmem hev hpc hreg
    cases (hp : j = n)
    exact ⟨clean_nil cfg _, s1, rfl, hmem, hev, hpc, hreg⟩
  | cons p ps ih =>
    obtain ⟨i, w⟩ := p
    intro j s1 hp hmem hev hpc hreg
    obtain ⟨rfl, hw, hwi, hwa, hp⟩ := hp
    have hle : i + w ≤ n := parts_le hp
    have hw0 : 0 < w := by have := hw.1; omega
    rw [List.flatMap_cons, List.foldl_append, clean_append]
    have hgs : s1.get bs = s.get bs := hreg bs hbs hbs4
    have hgd : s1.get bd = s.get bd := hreg bd hbd hbd4
    have hAs' : trunc cfg.xlen (s1.get bs + (os + (i : Int))) = As + i := by
      rw [hgs, ← Int.add_assoc]; exact trunc_add_nat hAs (by omega)
    have hAd' : trunc cfg.xlen (s1.get bd + (od + (i : Int))) = Ad + i := by
      rw [hgd, ← Int.add_assoc]; exact trunc_add_nat hAd (by omega)
    obtain ⟨hd1, hd2⟩ := hdev i w hw0 hle
    obtain ⟨hcl2, s2, hf2, hm2, he2, hp2, hr2⟩ := part_spec cfg s1 hbs hbd hbd4 (os + (i : Int))
      (od + (i : Int)) hw (by rw [hAs']; exact hd1) (by rw [hAd']; exact hd2)
      (by rw [hAs']; exact (hrom i w hle hw hwi hwa).1) (by rw [hAd']; exact (hrom i w hle hw hwi hwa).2)
    rw [hAs', hAd'] at hf2
    have hlen : (s1.read (As + i) w).length = w := by simp [State.read]
    dsimp only
    rw [hf2]
    have hm3 : ∀ y, (s2.write (Ad + i) (s1.read (As + i) w)).mem y =
        if Ad ≤ y ∧ y < Ad + (i + w) then s.mem (As + (y - Ad)) else s.mem y := by
      intro y
      simp only [State.write, hlen]
      split
      · rename_i hy
        have hsrc : s1.mem (As + (y - Ad)) = s.mem (As + (y - Ad)) := by
          rw [hmem]
          split
          · rcases hov with rfl | h | h
            · omega
            · omega
            · omega
          · rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← hsrc]
        simp only [State.read, List.getD_eq_getElem?_getD]
        rw [List.getElem?_map, List.getElem?_range (by omega)]
        show s1.mem (As + i + (y - (Ad + i))) = _
        rw [show As + i + (y - (Ad + i)) = As + (y - Ad) by omega]
      · rename_i hy
        rw [hm2, hmem]
        split <;> split <;> first | rfl | omega
    obtain ⟨hcl3, s3, hf3, h3⟩ := ih (i + w) (s2.write (Ad + i) (s1.read (As + i) w)) hp hm3
      (by show s2.events = _; rw [he2, hev]) (by show s2.pc = _; rw [hp2, hpc])
      (fun r h1 h2 => by show s2.get r = _; rw [hr2 r h1 h2, hreg r h1 h2])
    exact ⟨⟨hcl2, hcl3⟩, s3, hf3, h3⟩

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
  | .buf off, n => off + n ≤ B ∧ off % 8 = 0
  | .frame off, n => (-S ≤ off ∧ off + n ≤ 0) ∧ off % 8 = 0
  | .slot _, _ => False

/-- The two places of a copy are not two objects, and two places of one
base are equal or apart. -/
def Apart : Stk.Place → Stk.Place → Nat → Prop
  | .buf a, .buf b, n => Emit.apart a b n = true
  | .frame a, .frame b, n => Emit.apart a b n = true
  | .mem .., .mem .., _ => False
  | _, _, _ => True

theorem instrOk_copy {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {dst src : Stk.Place} {n al nx : Nat}
    (h : Emit.instrOk X dm B S en (.copy dst src n al nx) = true) :
    PlaceOk S B dst n ∧ PlaceOk S B src n ∧ Apart dst src n := by
  unfold Emit.instrOk at h
  cases dst <;> cases src <;>
    simp_all [Emit.regs, PlaceOk, Apart, Emit.inBuf, Emit.inFrame, Emit.evenPlace]

end Check

/-! ## Where the places lie on the machine -/

section Zones

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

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
      max 4096 ctx.platform.floor ≤ A ∧ Zone top FB e (e + f) p n A := by
  have hfit := L.fit
  have hbuf := L.buf
  cases p with
  | mem u off =>
    obtain ⟨hu, huo⟩ := hok
    obtain ⟨rfl, hca⟩ := hp
    have hlt := hmi.access hca
    refine ⟨reg_ne_ra hu huo, reg_ne_t4 hu huo, ?_, by omega, hmi.access_low hca, hlt⟩
    show trunc t.xlen (s.get (reg u) + off) = _
    rw [hrg.regs u hu huo]
    unfold Stk.memAddr
    rw [view_low hu, H.xlen]
    rfl
  | buf off =>
    have hok : off + n ≤ B := hok.1
    obtain ⟨g, hg, rfl⟩ := hp
    rw [view_low (by decide), hrg.gp] at hg
    cases hg
    have htop : top < 2 ^ t.xlen := by omega
    refine ⟨show reg Stk.gp ≠ Emit.ra by decide, show reg Stk.gp ≠ Emit.t4 by decide, ?_,
      by omega, by have := hmi.floor; omega, ⟨rfl, by omega⟩⟩
    show trunc t.xlen (s.get (reg Stk.gp) + (off : Int)) = _
    rw [hrg.regs _ (by decide) (by decide), hrg.gp, bits_int htop,
      show ((top : Nat) : Int) + (off : Int) = ((top + off : Nat) : Int) by push_cast; rfl]
    exact trunc_nat (by omega)
  | slot l => exact hok.elim
  | frame off =>
    obtain ⟨hlo, hhi⟩ : -(f : Int) ≤ off ∧ off + n ≤ 0 := hok.1
    obtain ⟨-, rfl⟩ := hp
    rw [view_low (by decide), htp, H.xlen, bits_int (by omega)]
    have hzl : ((e + f : Nat) : Int) + off < (2 : Int) ^ t.xlen := by
      have : ((e + f : Nat) : Int) < ((2 ^ t.xlen : Nat) : Int) := by exact_mod_cast (by omega)
      push_cast at this; omega
    have hA : ((ofInt t.xlen (((e + f : Nat) : Int) + off) : Nat) : Int) = ((e + f : Nat) : Int) + off := by
      unfold ofInt
      rw [Int.emod_eq_of_lt (by omega) hzl, Int.toNat_of_nonneg (by omega)]
    refine ⟨show reg Stk.tp ≠ Emit.ra by decide, show reg Stk.tp ≠ Emit.t4 by decide, ?_,
      by omega, by have := hmi.floor; omega, ⟨hA, by omega, by omega⟩⟩
    show trunc t.xlen (s.get (reg Stk.tp) + off) = _
    rw [hrg.regs _ tp_lt tp_owned, htp, bits_int (by omega)]
    rfl

/-- Where the machine checks alignment, a place of a copy is at a multiple
of every width of the copy, which divides 8 and `al`. -/
theorem place_al (L : Lay t ctx c V B FB top) {r : Raw.Regs} {M : Raw.Mem} {E f al : Nat}
    (hE : V.aligned = true → E % 16 = 0) {p : Stk.Place} {n A : Nat} {e : Nat}
    (hok : PlaceOk f B p n) (hpa : Stk.placeAligned ctx r al p = true) (hp : PlaceAt ctx r M p n A)
    (hz : Zone top FB e E p n A) {j w : Nat} (hw : Width t.xlen w) (hj : w ∣ j) (hal : w ∣ al)
    (h : V.aligned = true) : (A + j) % w = 0 := by
  have h8 : w ∣ 8 := by
    rcases hw.1 with rfl | rfl | rfl | rfl <;> decide
  refine Nat.mod_eq_zero_of_dvd (Nat.dvd_add ?_ hj)
  cases p with
  | mem u off =>
    obtain ⟨rfl, -⟩ := hp
    simp only [Stk.placeAligned, Bool.and_eq_true, beq_iff_eq] at hpa
    exact Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero hpa.2)
  | buf off =>
    have h1 := (L.al h).1
    have h2 : off % 8 = 0 := hok.2
    have h3 : A = top + off := hz.1
    exact Nat.dvd_trans h8 (Nat.dvd_of_mod_eq_zero (by omega))
  | slot l => exact hok.elim
  | frame off =>
    have h1 := hE h
    have h2 : off % 8 = 0 := hok.2
    have h3 : (A : Int) = E + off := hz.1
    exact Nat.dvd_trans h8 (Nat.dvd_of_mod_eq_zero (by omega))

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

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

theorem RG.of_get {R : Raw.Regs} {s s' : State} (h : RG t ctx top R s)
    (hg : ∀ r, r ≠ Emit.ra → r ≠ Emit.t4 → s'.get r = s.get r) : RG t ctx top R s' :=
  ⟨fun l hl ho => by rw [hg _ (reg_ne_ra hl ho) (reg_ne_t4 hl ho)]; exact h.regs l hl ho,
    h.bnd, h.gp, h.sp⟩

theorem read_getD (M : Raw.Mem) {A n i : Nat} (hi : i < n) :
    (M.read A n).getD i 0 = M.bytes (A + i) := by
  simp [Raw.Mem.read, List.getD_eq_getElem?_getD, hi]

/-- `copy` (§6.5.16.1p2, §6.7.9p13): the bytes of one place go to the
other, in parts. -/
theorem sim_copy (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {dst src : Stk.Place} {n al nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.copy dst src n al nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.run a R stk, M) (st', M') s := by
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
  split at h
  case isFalse => cases h
  rename_i hpal
  rw [Bool.and_eq_true] at hpal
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
  obtain ⟨hsr, hs4, hAs, hAsn, hAsl, hzs⟩ :=
    place_machine H L hmi hrg htpe hef he2 hte hso hpa
  obtain ⟨hdr, hd4, hAd, hAdn, hAdl, hzd⟩ :=
    place_machine H L hmi hrg htpe hef he2 hte hdo hpd
  have hov := zones_apart (top := top) (by have := L.buf; omega) hFe hap hzd hzs
  have hfit := L.fit
  have hX8 : 8 ≤ t.xlen := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  obtain ⟨hcln, s', hf, hm, hev', -, hreg⟩ := copy_spec (cfgOf t ctx c V) s hsr hs4 hdr hd4 _ _
    hAs hAd (by show _ < 2 ^ t.xlen; omega) (by show _ < 2 ^ t.xlen; omega) hov
    (fun j w hw hj => ⟨L.not_dev' (by omega) hw (by omega), L.not_dev' (by omega) hw (by omega)⟩)
    (fun j w hj hw hwj hwa => ⟨load_ok L (fun k hk => ⟨by omega, by unfold room at *; omega⟩)
        (place_al L (frame_al L hk hg) hso hpal.2 hpa hzs hw hwj hwa),
      store_ok L (fun k hk => ⟨by omega, by unfold room at *; omega⟩)
        (place_al L (frame_al L hk hg) hdo hpal.1 hpd hzd hw hwj hwa)⟩)
    (copyParts_ok (X := t.xlen) hX8 al n)
  rw [show (cfgOf t ctx c V).xlen = t.xlen from rfl] at hf hcln
  have he : trI t ctx c a.fd a.pc (.copy dst src n al nx) =
      sq t ctx c a.fd a.pc (Emit.copyBytes t.xlen dst src n al) nx := rfl
  rw [copyBytes_eq] at he
  have hl : ∀ x ∈ (Emit.copyParts (Emit.copyWidths t.xlen al) 0 n).flatMap (fun p =>
      partOf t.xlen (Emit.base src).1 (Emit.base dst).1 ((Emit.base src).2 + (p.1 : Int))
        ((Emit.base dst).2 + (p.1 : Int)) p.2), simple x = true := by
    intro x hx
    obtain ⟨p, -, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_append.1 hx with hx | hx
    · exact viaRa_simple (cfgOf t ctx c V) _ _ _ (fun _ _ => rfl) x hx
    · exact viaRa_simple (cfgOf t ctx c V) _ _ _ (fun _ _ => rfl) x hx
  refine sim_line H hrel (sl := a.slots) hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
    (by simp [Emit.succs]) he hl hcln (hmi.write _ _) ?_ ?_ ?_ rfl rfl ?_ <;> rw [hf]
  · intro y hy
    rw [hm y]
    simp only [Raw.Mem.write, hlen]
    split
    · rename_i hy'
      rw [read_getD M (by omega)]
      exact hmr _ (by omega)
    · exact hmr y hy
  · rw [hev']; exact hev
  · exact hrg.of_get hreg
  · intro y hy
    rw [hm y]
    split
    · omega
    · rfl

end Step

end safecc.Compiler.EmitProof
