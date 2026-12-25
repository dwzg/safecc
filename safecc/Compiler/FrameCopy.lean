-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameCtl

/-!
# Pass 9, frames: copies

A `copy` reads and writes memory, a buffer or a slot. Its address in
memory, if a slot, is loaded first (`t5` for the destination, `t6` for the
source); a slot becomes its bytes in the frame. Memory and buffers lie
below the frames, so the target reads and writes there what the source
does.
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable {ctx : Ctx Stk.Graph} {r BE FB top : Nat}

/-- A place of the source and its translation, with the target's registers
`RT` after the loads; an address in memory is read from `x` or from the
register the source reads. -/
def PR (ctx : Ctx Stk.Graph) (r : Nat) (R : Raw.Regs) (a : Stk.Activation) (RT : Raw.Regs)
    (x : Nat) : Place → Place → Prop
  | .mem t off, p' => ∃ t', p' = .mem t' off ∧ t' < 32 ∧ (t' = x ∨ reserved t' = false) ∧
      LX (Raw.view R a.slots t) (RT t')
  | .buf off, p' => p' = .buf off
  | .slot l, p' => p' = .frame ((lay ctx r a.fd).off l)
  | .frame _, _ => False

theorem PR.keep {R RT RT' : Raw.Regs} {a : Stk.Activation} {x : Nat} {p p' : Place}
    (h : PR ctx r R a RT x p p') {y : Nat} (hy : y ≠ x) (hyr : reserved y = true)
    (he : ∀ z, z ≠ y → RT' z = RT z) : PR ctx r R a RT' x p p' := by
  cases p with
  | mem t off =>
    obtain ⟨t', rfl, h1, h2, h3⟩ := h
    refine ⟨t', rfl, h1, h2, ?_⟩
    have : t' ≠ y := by
      rcases h2 with e | e
      · rw [e]; exact Ne.symm hy
      · exact ne_of_reserved e hyr
    rw [he t' this]; exact h3
  | buf => exact h
  | slot => exact h
  | frame => exact h

/-- The load that starts the translation of a place of a `copy`. -/
theorem exec_place (H : Hyp ctx r BE FB top) {a : Stk.Activation} {i : Instr}
    (hc : a.fd.body.code[a.pc]? = some i) (hg : Good ctx r BE a.fd) {p : Place}
    (hp : placeOk p = true) (hloc : ∀ t off, p = .mem t off → t ∈ Instr.locs i)
    {x : Nat} (hx : x < 32) (hxr : reserved x = true) (hxg : x ≠ Stk.gp) (hxt : Stk.tp ≠ x)
    {pre tl : Seq}
    (htr : trInstr (lay ctx r a.fd) i = pre ++ ((place (lay ctx r a.fd) p x).1 ++ tl))
    {R RT : Raw.Regs} {STK : List Stk.Activation} {MT : Raw.Mem} {b : Nat}
    (hRG : RG ctx top R RT) (hT : RT Stk.tp = .int (b + size ctx r a.fd))
    (hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx) (hfs : FS ctx r MT b a) :
    ∃ RT', (Stk.strictLts (fctx ctx r)).run (place (lay ctx r a.fd) p x).1.length
        (.run (TA ctx r a pre.length) RT STK, MT) =
        .ok (.run (TA ctx r a (pre.length + (place (lay ctx r a.fd) p x).1.length)) RT' STK, MT) ∧
      RG ctx top R RT' ∧ RT' Stk.tp = RT Stk.tp ∧ (∀ y, y ≠ x → RT' y = RT y) ∧
      PR ctx r R a RT' x p (place (lay ctx r a.fd) p x).2 := by
  cases p with
  | mem t off =>
    have ht := hloc t off rfl
    by_cases h32 : 32 ≤ t
    · have hl := lt_nslots hc ht h32
      have hcode := code_TA' (ctx := ctx) (r := r) (j := pre.length) hc
        (f := fun nx => .ldf x ((lay ctx r a.fd).off t) nx)
        (by rw [htr, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            simp [place, readLoc, h32])
      obtain ⟨n, e1, x1⟩ := step_ldf_slot (STK := STK) H hcode hx hT hB hfs h32 hl
      have hR1 := hRG.scratch hxr hxg (v := .int n) rfl
      simp only [place, readLoc, h32, ↓reduceIte, List.length_singleton]
      refine ⟨_, strict_cons (n := 0) e1 hR1.noAgg rfl, hR1, ?_, fun y hy => ?_,
        ⟨x, rfl, hx, .inl rfl, ?_⟩⟩
      · simp only [Raw.Regs.set, hxt, ↓reduceIte]
      · simp only [Raw.Regs.set, hy, ↓reduceIte]
      · simp only [Raw.view, Nat.not_lt.2 h32, ↓reduceIte, Raw.Regs.set]
        exact x1
    · have hr := (hg.instr hc).2 t ht
      simp only [place, readLoc, h32, ↓reduceIte, List.length_nil, Nat.add_zero]
      refine ⟨RT, rfl, hRG, rfl, fun _ _ => rfl, ⟨t, rfl, Nat.lt_of_not_le h32, .inr hr, ?_⟩⟩
      simp only [Raw.view, Nat.lt_of_not_le h32, ↓reduceIte]
      exact hRG.regs t (Nat.lt_of_not_le h32) hr
  | buf off =>
    exact ⟨RT, rfl, hRG, rfl, fun _ _ => rfl, rfl⟩
  | slot l =>
    exact ⟨RT, rfl, hRG, rfl, fun _ _ => rfl, rfl⟩
  | frame => cases hp

theorem access_ok {a n : Nat} {M M1 : Raw.Mem} {u : Unit} (h : Raw.access a n M = .ok (u, M1)) :
    M.canAccess a n = true ∧ M1 = M := by
  unfold Raw.access at h
  change (if M.canAccess a n = true then (pure () : Raw.Act Unit)
    else Raw.stuck "raw: access outside every object") M = _ at h
  split at h
  · rename_i hc; cases h; exact ⟨hc, rfl⟩
  · cases h

/-- The address of a place in memory, from the target's registers. -/
theorem memAddr_eq {R RT : Raw.Regs} {a : Stk.Activation} {A : Stk.Activation}
    {t t' : Nat} (ht' : t' < 32) {off : Int}
    (hv : RT t' = Raw.view R a.slots t) :
    Stk.memAddr (fctx ctx r) (Raw.view RT A.slots) t' off = Stk.memAddr ctx (Raw.view R a.slots) t off := by
  simp only [Stk.memAddr, Raw.view, ht', ↓reduceIte, hv]
  rfl

theorem view_low {RT S : Raw.Regs} {t : Nat} (ht : t < 32) : Raw.view RT S t = RT t := by
  simp only [Raw.view, ht, ↓reduceIte]

/-- A read from a place of a `copy`. -/
theorem read_place {a : Stk.Activation} {R RT : Raw.Regs} {M : Raw.Mem} {F : Nat → UInt8}
    {b x : Nat} (hR : RG ctx top R RT) (hT : RT Stk.tp = .int (b + size ctx r a.fd))
    (hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx) (hfs : FS ctx r (mixB FB M F) b a)
    (hfit : Fits FB M) {p p' : Place} (hpr : PR ctx r R a RT x p p') {n : Nat}
    (hbuf : ∀ off, p = .buf off → top + off + n ≤ FB)
    (hslot : ∀ l, p = .slot l → 32 ≤ l ∧ l < 32 + nslots a.fd.body)
    {bs : List UInt8} {M1 : Raw.Mem}
    (h : Stk.readPlace ctx (Raw.view R a.slots) p n M = .ok (bs, M1)) :
    M1 = M ∧ bs.length = n ∧ ∀ A : Stk.Activation, A.slots = Raw.Regs.init →
      Stk.readPlace (fctx ctx r) (Raw.view RT A.slots) p' n (mixB FB M F) =
        .ok (bs, mixB FB M F) := by
  cases p with
  | mem t off =>
    obtain ⟨t', rfl, ht', -, hlx⟩ := hpr
    unfold Stk.readPlace at h
    by_cases hw : (Raw.view R a.slots t).isWord = true
    case neg => simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; cases h
    simp only [hw, ↓reduceIte] at h
    obtain ⟨u, M2, h1, h2⟩ := rbind_ok h
    obtain ⟨hc, rfl⟩ := access_ok h1
    cases h2
    refine ⟨rfl, read_length _ _ _, fun A hA => ?_⟩
    have hv := hlx hw
    have hw' : (Raw.view RT A.slots t').isWord = true := by rw [view_low ht', hv]; exact hw
    rw [AggProof.readPlace_mem (fctx ctx r) hw' (by
      rw [memAddr_eq ht' hv, AggProof.mixB_canAccess]; exact hc), memAddr_eq ht' hv,
      AggProof.mixB_read (AggProof.fits_access hfit hc)]
  | buf off =>
    rw [AggProof.readPlace_buf ctx (r := Raw.view R a.slots) (g := top)
      (by rw [view_low (by decide)]; exact hR.gp) off n M] at h
    cases h
    refine ⟨rfl, read_length _ _ _, fun A hA => ?_⟩
    cases hpr
    rw [AggProof.readPlace_buf (fctx ctx r) (g := top) (by rw [view_low (by decide)]; exact hR.gpT),
      AggProof.mixB_read (by have := hbuf off rfl; omega)]
  | slot l =>
    obtain ⟨h32, hl⟩ := hslot l rfl
    cases hpr
    unfold Stk.readPlace at h
    dsimp only at h
    simp only [Raw.view, Nat.not_lt.2 h32, ↓reduceIte] at h
    cases e : a.slots (l - 32) with
    | agg cs =>
      rw [e] at h
      by_cases hn : cs.length = n
      case neg => simp only [hn, ↓reduceIte] at h; cases h
      simp only [hn, ↓reduceIte] at h
      cases h
      refine ⟨rfl, hn, fun A hA => ?_⟩
      have hsv := hfs.slots l h32 hl
      rw [e] at hsv
      obtain ⟨hle, htk⟩ := hsv
      have hin := slot_in (ctx := ctx) (r := r) (b := b) h32 hl
      unfold Stk.readPlace
      dsimp only
      rw [rbind_of (frameAddr_eq (c := fctx ctx r) (R := Raw.view RT A.slots)
        (by rw [view_low (by decide)]; exact hT) hB (slot_addr b a.fd l)
        (by show _ < 2 ^ Raw.xlen ctx; omega) _)]
      show Except.ok ((mixB FB M F).read (b + (l - 32) * r) n, mixB FB M F) = _
      rw [read_length] at hle
      rw [← hn, ← read_take _ _ hle, htk]
    | int _ => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | frame => exact absurd hpr id

/-- A write to a place of a `copy`. -/
theorem write_place {a : Stk.Activation} {R RT : Raw.Regs} {stk STK : List Stk.Activation}
    {M : Raw.Mem} {F : Nat → UInt8} {b x : Nat} (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd))
    (hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx) (hfs : FS ctx r (mixB FB M F) b a)
    (hsk : SK ctx r BE FB (mixB FB M F) b stk STK) (hFB : FB ≤ b) (hfit : Fits FB M)
    {p p' : Place} (hpr : PR ctx r R a RT x p p') {bs : List UInt8}
    (hbuf : ∀ off, p = .buf off → top + off + bs.length ≤ FB)
    (hslot : ∀ l, p = .slot l → 32 ≤ l ∧ l < 32 + nslots a.fd.body ∧ bs.length ≤ r)
    {R' sl' : Raw.Regs} {M2 : Raw.Mem}
    (h : Stk.writePlace ctx R a.slots p bs M = .ok ((R', sl'), M2)) :
    R' = R ∧ Fits FB M2 ∧ M2.frames = M.frames ∧ ∀ A : Stk.Activation,
      A.slots = Raw.Regs.init → ∃ MT', Stk.writePlace (fctx ctx r) RT A.slots p' bs
        (mixB FB M F) = .ok ((RT, A.slots), MT') ∧ (∃ F', MT' = mixB FB M2 F') ∧
        FS ctx r MT' b { a with slots := sl' } ∧ SK ctx r BE FB MT' b stk STK := by
  cases p with
  | mem t off =>
    obtain ⟨t', rfl, ht', -, hlx⟩ := hpr
    unfold Stk.writePlace at h
    by_cases hw : (Raw.view R a.slots t).isWord = true
    case neg => simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; cases h
    simp only [hw, ↓reduceIte] at h
    obtain ⟨u, M3, h1, h2⟩ := rbind_ok h
    obtain ⟨hc, rfl⟩ := access_ok h1
    cases h2
    refine ⟨rfl, hfit, rfl, fun A hA => ?_⟩
    have hv := hlx hw
    have hw' : (Raw.view RT A.slots t').isWord = true := by rw [view_low ht', hv]; exact hw
    have hlow := AggProof.fits_access hfit hc
    refine ⟨_, AggProof.writePlace_mem (fctx ctx r) hw' (by
      rw [memAddr_eq ht' hv, AggProof.mixB_canAccess]; exact hc), ⟨F, ?_⟩, ?_, ?_⟩
    · rw [memAddr_eq ht' hv]; exact AggProof.mixB_write hlow
    · rw [memAddr_eq ht' hv, AggProof.mixB_write hlow]
      exact (hfs.agree fun y hy _ => high_eq (Nat.le_trans hFB hy)).congr rfl rfl
    · rw [memAddr_eq ht' hv, AggProof.mixB_write hlow]
      exact hsk.agree fun y hy _ => high_eq hy
  | buf off =>
    rw [AggProof.writePlace_buf ctx (g := top) hR.gp off bs M] at h
    cases h
    cases hpr
    have hlow := hbuf off rfl
    refine ⟨rfl, hfit, rfl, fun A hA => ⟨_, AggProof.writePlace_buf (fctx ctx r) hR.gpT off bs _,
      ⟨F, AggProof.mixB_write (by omega)⟩, ?_, ?_⟩⟩
    · rw [AggProof.mixB_write (by omega)]
      exact (hfs.agree fun y hy _ => high_eq (Nat.le_trans hFB hy)).congr rfl rfl
    · rw [AggProof.mixB_write (by omega)]
      exact hsk.agree fun y hy _ => high_eq hy
  | slot l =>
    obtain ⟨h32, hl, hbr⟩ := hslot l rfl
    cases hpr
    rw [AggProof.writePlace_slot] at h
    simp only [Raw.write, Nat.not_lt.2 h32, ↓reduceIte] at h
    cases h
    have hin := slot_in (ctx := ctx) (r := r) (b := b) h32 hl
    refine ⟨rfl, hfit, rfl, fun A hA => ⟨(mixB FB M F).write (b + (l - 32) * r) bs, ?_,
      mix_write _ (by omega), ?_, ?_⟩⟩
    · unfold Stk.writePlace
      dsimp only
      rw [rbind_of (frameAddr_eq (c := fctx ctx r) (R := Raw.view RT A.slots)
        (by rw [view_low (by decide)]; exact hT) hB (slot_addr b a.fd l)
        (by show _ < 2 ^ Raw.xlen ctx; omega) _)]
      rfl
    · exact hfs.write_slot h32 hl hbr (SV_agg _ _ _ _ hbr) (fun m hm => by cases hm)
    · refine hsk.agree fun y hy hyb => ?_
      simp only [Raw.Mem.write, show ¬(b + (l - 32) * r ≤ y ∧ y < b + (l - 32) * r + bs.length)
        by omega, ↓reduceIte]
  | frame => exact absurd hpr id

/-- The target's places are aligned where the source's are. -/
theorem place_aligned {a : Stk.Activation} {R RT : Raw.Regs} {x al : Nat} {p p' : Place}
    (hpr : PR ctx r R a RT x p p') (h : Stk.placeAligned ctx (Raw.view R a.slots) al p = true)
    (A : Stk.Activation) : Stk.placeAligned (fctx ctx r) (Raw.view RT A.slots) al p' = true := by
  cases p with
  | mem t off =>
    obtain ⟨t', rfl, ht', -, hlx⟩ := hpr
    simp only [Stk.placeAligned, Bool.and_eq_true] at h ⊢
    have hv := hlx h.1
    exact ⟨by rw [view_low ht', hv]; exact h.1, by rw [memAddr_eq ht' hv]; exact h.2⟩
  | buf off => cases hpr; rfl
  | slot l => cases hpr; rfl
  | frame => exact absurd hpr id

theorem sim_copy (H : Hyp ctx r BE FB top) {a : Stk.Activation} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {F : Nat → UInt8} {b : Nat}
    {dst src : Place} {n al s : Nat} {s' : Stk.State}
    (hc : a.fd.body.code[a.pc]? = some (.copy dst src n al s))
    (hg : Good ctx r BE a.fd) (hR : RG ctx top R RT)
    (hT : RT Stk.tp = .int (b + size ctx r a.fd)) (hE : FB + M.frames = b + size ctx r a.fd)
    (hfs : FS ctx r (mixB FB M F) b a) (hsk : SK ctx r BE FB (mixB FB M F) b stk STK)
    (hfit : Fits FB M) (hroom : M.frames ≤ ctx.platform.frameRoom)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post ctx r BE FB top s' M' (.run (tact ctx r a) RT STK) (mixB FB M F) := by
  have hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx := by have := H.fb; omega
  have hFB : FB ≤ b := hsk.le
  have hok := (hg.instr hc).1
  have hpd : placeOk dst = true ∧ placeOk src = true := by simpa [instrOk] using hok
  have hreach := bufReach_le hc
  have hroomc := copyRoom_le hc
  have hbe := hg.buf
  have hcp := hg.copy
  have hbuf := H.buf
  simp only [Stk.step, hc] at h
  split at h
  case isFalse => cases h
  rename_i hpal
  rw [Bool.and_eq_true] at hpal
  obtain ⟨bs, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨⟨R', sl'⟩, M2, h3, h4⟩ := rbind_ok h2
  obtain ⟨rfl, rfl⟩ := rpure_ok h4
  have htr : trInstr (lay ctx r a.fd) (.copy dst src n al s) =
      (place (lay ctx r a.fd) dst t5).1 ++ ((place (lay ctx r a.fd) src t6).1 ++
        [fun _ => .copy (place (lay ctx r a.fd) dst t5).2 (place (lay ctx r a.fd) src t6).2 n al
          (node s)]) := by simp [trInstr]
  have hlocd : ∀ t off, dst = .mem t off → t ∈ Instr.locs (.copy dst src n al s) := by
    rintro t off rfl; simp [Instr.locs, Frame.Place.locs]
  have hlocs : ∀ t off, src = .mem t off → t ∈ Instr.locs (.copy dst src n al s) := by
    rintro t off rfl; simp [Instr.locs, Frame.Place.locs]
  obtain ⟨RT1, hrun1, hR1, hT1, -, hpr1⟩ := exec_place (pre := []) H hc hg hpd.1 hlocd
    (x := t5) (by decide) rfl (by decide) (by decide) htr (STK := STK) (MT := mixB FB M F)
    hR hT hB hfs
  obtain ⟨RT2, hrun2, hR2, hT2, he2, hpr2⟩ := exec_place H hc hg hpd.2 hlocs
    (x := t6) (by decide) rfl (by decide) (by decide) htr (STK := STK) (MT := mixB FB M F)
    hR1 (hT1.trans hT) hB hfs
  have hpr1' := hpr1.keep (y := t6) (by decide) rfl he2
  simp only [List.length_nil, Nat.zero_add] at hrun1
  -- the read
  obtain ⟨hM1, hlen, hrd⟩ := read_place hR2 (hT2.trans (hT1.trans hT)) hB hfs hfit hpr2
    (n := n) (fun off e => by
      subst e
      have : off + n ≤ bufReach (.copy dst (.buf off) n al s) := by
        simp only [bufReach, Frame.Place.reach]; omega
      omega)
    (fun l e => by
      subst e
      exact ⟨by simpa [placeOk] using hpd.2,
        lt_nslots hc (by simp [Instr.locs, Frame.Place.locs]) (by simpa [placeOk] using hpd.2)⟩)
    h1
  rw [hM1] at h3
  -- the write
  obtain ⟨rfl, hfit2, hfr2, hwr⟩ := write_place (x := t5) hR2 (hT2.trans (hT1.trans hT)) hB hfs hsk
    hFB hfit hpr1' (bs := bs)
    (fun off e => by
      subst e
      have : off + n ≤ bufReach (.copy (.buf off) src n al s) := by
        simp only [bufReach, Frame.Place.reach]; omega
      omega)
    (fun l e => by
      subst e
      have h32 : 32 ≤ l := by simpa [placeOk] using hpd.1
      refine ⟨h32, lt_nslots hc (by simp [Instr.locs, Frame.Place.locs]) h32, ?_⟩
      have : copyRoom (.copy (.slot l) src n al s) = n := by simp [copyRoom, Frame.Place.isSlot]
      omega)
    h3
  obtain ⟨MT', hw', ⟨F', hF'⟩, hfs', hsk'⟩ := hwr (TA ctx r a ((place (lay ctx r a.fd) dst t5).1.length +
    (place (lay ctx r a.fd) src t6).1.length)) rfl
  have htr' : trInstr (lay ctx r a.fd) (.copy dst src n al s) =
      ((place (lay ctx r a.fd) dst t5).1 ++ (place (lay ctx r a.fd) src t6).1) ++
        [fun _ => .copy (place (lay ctx r a.fd) dst t5).2 (place (lay ctx r a.fd) src t6).2 n al
          (node s)] := by rw [htr, List.append_assoc]
  have hcode := code_after (ctx := ctx) (r := r) hc htr'
  simp only [List.length_append] at hcode
  have e3 : Stk.step (fctx ctx r) (.run (TA ctx r a ((place (lay ctx r a.fd) dst t5).1.length +
      (place (lay ctx r a.fd) src t6).1.length)) RT2 STK) (mixB FB M F) =
      .ok (.run (tact ctx r { a with pc := s, slots := sl' }) RT2 STK, MT') := by
    simp only [Stk.step, hcode]
    rw [if_pos (by rw [place_aligned hpr1' hpal.1, place_aligned hpr2 hpal.2]; rfl)]
    rw [rbind_of (hrd _ rfl), rbind_of hw']
    rfl
  refine ⟨(place (lay ctx r a.fd) dst t5).1.length + (place (lay ctx r a.fd) src t6).1.length,
    (.run (tact ctx r { a with pc := s, slots := sl' }) RT2 STK, MT'), ?_, hfit2, ⟨F', hF'⟩, by rw [hfr2]; exact hroom, ?_⟩
  · rw [Nat.add_assoc]
    exact (LTS.run_add_ok hrun1).trans ((LTS.run_add_ok hrun2).trans
      (strict_cons (n := 0) e3 hR2.noAgg rfl))
  · exact .run hg hR2 (hT2.trans (hT1.trans hT)) (by rw [hfr2]; exact hE)
      (hfs'.congr rfl rfl) hsk'

end safecc.Compiler.FrameProof
