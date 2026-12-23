-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AggSim
import safecc.Compiler.StackStep

/-!
# Pass 8, struct values: a step of an activation

One step of a running activation of the source is matched by one step of
the target (`step_run`). Most instructions are left alone by the
translation and do the same on related registers; loads, stores and moves
of struct values become copies through the buffers.
-/

namespace safecc.Compiler.AggProof

open safecc.C (Ident CType Ctx Slot Placement)
open Sel (Op)
open Agg (Kind KMap)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

variable {sz : CType → Nat} {Z top : Nat}

/-! ## The stack pointer -/

theorem free_ok {ctx' : Ctx Stk.Graph} {n : Nat} {R R' : Raw.Regs} {M M' : Raw.Mem}
    (h : Stk.free ctx' n R M = .ok (R', M')) :
    ∃ p, R Stk.sp = .int p ∧ p + n < 2 ^ Raw.xlen ctx' ∧ R' = R.set Stk.sp (.int (p + n)) ∧
      M' = { M with autoLo := p + n } := by
  cases e : R Stk.sp with
  | int p =>
    by_cases hp : p + n < 2 ^ Raw.xlen ctx'
    · rw [StackProof.free_eq e hp] at h; cases h; exact ⟨p, rfl, hp, rfl, rfl⟩
    · unfold Stk.free at h; rw [e] at h; simp only [hp, ↓reduceIte] at h; cases h
  | agg _ => unfold Stk.free at h; rw [e] at h; cases h
  | undef => unfold Stk.free at h; rw [e] at h; cases h

theorem alloc_ok {n : Nat} {R R' : Raw.Regs} {M M' : Raw.Mem}
    (h : Stk.alloc n R M = .ok (R', M')) :
    ∃ p, R Stk.sp = .int p ∧ n + max 4096 M.floor ≤ p ∧ R' = R.set Stk.sp (.int (p - n)) ∧
      M' = { M with autoLo := p - n } := by
  cases e : R Stk.sp with
  | int p =>
    by_cases hp : p < n + max 4096 M.floor
    · unfold Stk.alloc at h; rw [e] at h
      simp only [hp, ↓reduceIte] at h
      cases h
    · rw [StackProof.alloc_eq e M (by omega)] at h; cases h
      exact ⟨p, rfl, by omega, rfl, rfl⟩
  | agg _ => unfold Stk.alloc at h; rw [e] at h; cases h
  | undef => unfold Stk.alloc at h; rw [e] at h; cases h

theorem fits_autoLo {M : Raw.Mem} (h : Fits top M) (x : Nat) :
    Fits top { M with autoLo := x } := h

theorem mixB_autoLo (M : Raw.Mem) (B : Nat → UInt8) (x : Nat) :
    { mixB top M B with autoLo := x } = mixB top { M with autoLo := x } B := rfl

/-- Registers after a write of register `d`. -/
theorem RR.set {MT : Raw.Mem} {K K' : KMap} {R RT : Raw.Regs} {d : Nat} {v v' : Raw.Val}
    (h : RR Z top MT K R RT) (hd : d < 32) (hg : d ≠ Stk.gp)
    (hK : ∀ l, l ≠ d → K'.get l = K.get l) (hl : LR Z top MT d (K'.get d) v v') :
    RR Z top MT K' (R.set d v) (RT.set d v') := by
  have := h.write (slots := Raw.Regs.init) (slots' := Raw.Regs.init) hg hK fun _ => hl
  simpa [Raw.write, hd] using this

/-- The registers after the stack pointer moved. -/
theorem RR.sp {MT : Raw.Mem} {K : KMap} {R RT : Raw.Regs} (h : RR Z top MT K R RT)
    (hw : K.get Stk.sp = .word) (x : Nat) :
    RR Z top MT K (R.set Stk.sp (.int x)) (RT.set Stk.sp (.int x)) :=
  h.set (by decide) (by decide) (fun _ _ => rfl) (by rw [hw]; exact ⟨rfl, rfl⟩)

/-! ## The next node -/

theorem ss_next {a : Stk.Activation} {nx : Nat} {K' Ks : KMap} {MT : Raw.Mem}
    {R RT sl : Raw.Regs} {stk STK : List Stk.Activation} (hok : Ok sz Z a.fd)
    (hn : (Agg.kinds sz a.fd)[nx]?.join = some Ks) (hle : K'.le Ks = true)
    (hR : RR Z top MT K' R RT) (hS : SLs K' sl)
    (hSK : SK sz Z (Agg.kindOf sz a.fd.ret) stk STK) :
    SS sz Z top MT (.run { fd := a.fd, pc := nx, slots := sl } R stk)
      (.run { fd := trFun sz Z a.fd, pc := nx, slots := sl } RT STK) :=
  .run (a := { fd := a.fd, pc := nx, slots := sl }) hok hn
    (hR.mono fun l _ _ => KMap.le_get hle l) (hS.mono fun l _ => KMap.le_get hle l) hSK

theorem xlen_tctx {ctx : Ctx Stk.Graph} : Raw.xlen (tctx sz Z ctx) = Raw.xlen ctx := rfl

theorem lookup_mem {cases : List (Nat × Nat)} {x n : Nat} (h : cases.lookup x = some n) :
    n ∈ cases.map (·.2) := by
  induction cases with
  | nil => cases h
  | cons c cs ih =>
    rcases c with ⟨k, v⟩
    simp only [List.lookup] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## Returns -/

/-- The value `Raw.leaveFun` returns. -/
def leaveV {B : Type} (ctx : Ctx B) (fd : safecc.C.Fun B) : Option Raw.Val → Raw.Val
  | none => if fd.ret == .void then .undef else if fd.name == ctx.mainName then .int 0 else .undef
  | some (.int n) =>
    match fd.ret with
    | .int k => .int (Sel.ofInt (Raw.xlen ctx) (ctx.dm.convert k n))
    | _ => .int (Sel.ofInt (Raw.xlen ctx) n)
  | some v => v

theorem leave_eq {B : Type} (ctx : Ctx B) (fd : safecc.C.Fun B) (t : Option Raw.Val)
    (M : Raw.Mem) (hok : ∀ bs, t = some (.agg bs) → Raw.scalarRet fd.ret = false) :
    Raw.leaveFun ctx fd [] t M = .ok (leaveV ctx fd t, Raw.unframed ctx fd M) := by
  unfold Raw.leaveFun Raw.killAll Raw.popFrame
  rcases t with _ | w
  · simp only [List.foldl_nil, leaveV]
    split <;> (try split) <;> rfl
  · cases w with
    | int n => simp only [leaveV]; cases fd.ret <;> rfl
    | agg bs => simp only [hok bs rfl, Bool.false_eq_true, ↓reduceIte]; rfl
    | undef => rfl

/-- A function that returns leaves no struct value for an integer or a
pointer type (§6.8.6.4p3). -/
theorem leave_ok {B : Type} (ctx : Ctx B) (fd : safecc.C.Fun B) {t : Option Raw.Val}
    {M M' : Raw.Mem} {v : Raw.Val} (h : Raw.leaveFun ctx fd [] t M = .ok (v, M')) :
    ∀ bs, t = some (.agg bs) → Raw.scalarRet fd.ret = false := by
  intro bs ht
  subst ht
  cases hs : Raw.scalarRet fd.ret
  · rfl
  · unfold Raw.leaveFun Raw.killAll Raw.popFrame at h
    simp only [hs, ↓reduceIte] at h
    cases h

theorem leaveV_word {B : Type} (ctx : Ctx B) (fd : safecc.C.Fun B) {t : Option Raw.Val}
    (h : ∀ w, t = some w → isAgg w = false) : isAgg (leaveV ctx fd t) = false := by
  rcases t with _ | w
  · simp only [leaveV]
    split
    · rfl
    · split <;> rfl
  · cases w with
    | int n => simp only [leaveV]; cases fd.ret <;> rfl
    | agg bs => exact h _ rfl
    | undef => rfl

theorem leaveV_tctx (ctx : Ctx Stk.Graph) (fd : Stk.FunDef) (t : Option Raw.Val) :
    leaveV (tctx sz Z ctx) (trFun sz Z fd) t = leaveV ctx fd t := rfl

/-- A location of kind `word` holds no struct value. -/
theorem view_nonagg {MT : Raw.Mem} {K : KMap} {R RT slots : Raw.Regs}
    (h : RR Z top MT K R RT) (hs : SLs K slots) {l : Nat} (hg : l ≠ Stk.gp)
    (hw : K.get l = .word) : isAgg (Raw.view R slots l) = false := by
  unfold Raw.view
  split
  · rename_i hl
    have := h.2 l hl hg
    rw [hw] at this
    exact this.1
  · have := hs l (by omega)
    rw [hw] at this
    exact this

theorem succ_ret {ret : CType} {K : KMap} {n : Nat} {t : Option Nat}
    {ss : List (Cfg.Node × KMap)} (h : Agg.succKinds sz ret K (.ret n t) = some ss) :
    (Agg.isComposite ret = true →
        t = some (Abi.argReg 0) ∧ K.get (Abi.argReg 0) = Agg.kindOf sz ret) ∧
      (Agg.isComposite ret = false → ∀ x, t = some x → K.get x = .word ∨ Raw.scalarRet ret = true) := by
  refine ⟨fun hc => ?_, fun hc x hx => ?_⟩
  · simp only [Agg.succKinds, hc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i h'; exact h'
    · cases h
  · subst hx
    simp only [Agg.succKinds, hc, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.or_eq_true] at h
    split at h
    · assumption
    · cases h

/-! ## Operations -/

theorem eval_dest {B : Type} (ctx : Ctx B) (env : Raw.Env) {r : Raw.Regs} {o : Op}
    {M M1 : Raw.Mem} {v : Option Raw.Val} {d : Nat}
    (h : Raw.Op.eval ctx env r o M = .ok (v, M1)) (hd : o.dest = some d) : ∃ w, v = some w := by
  cases o with
  | store => cases hd
  | vstore => cases hd
  | call => cases h
  | li => cases h; exact ⟨_, rfl⟩
  | mv => cases h; exact ⟨_, rfl⟩
  | alu =>
    simp only [Raw.Op.eval] at h
    split at h <;> cases h; exact ⟨_, rfl⟩
  | alui =>
    simp only [Raw.Op.eval] at h
    split at h <;> cases h; exact ⟨_, rfl⟩
  | ext =>
    simp only [Raw.Op.eval] at h
    split at h <;> cases h; exact ⟨_, rfl⟩
  | toInt d a =>
    simp only [Raw.Op.eval] at h
    generalize r a = w at h
    cases w <;> cases h; exact ⟨_, rfl⟩
  | toPtr d a =>
    simp only [Raw.Op.eval] at h
    generalize r a = w at h
    cases w <;> cases h; exact ⟨_, rfl⟩
  | la | lfun =>
    simp only [Raw.Op.eval] at h
    obtain ⟨w, M2, -, h2⟩ := rbind_ok h
    cases h2; exact ⟨_, rfl⟩
  | load | vload =>
    simp only [Raw.Op.eval] at h
    split at h
    case isFalse => cases h
    obtain ⟨w, M2, -, h2⟩ := rbind_ok h
    cases h2; exact ⟨_, rfl⟩

theorem mixB_bytes_high {M M1 : Raw.Mem} {B : Nat → UInt8} (a : Nat) (ha : top ≤ a) :
    (mixB top M1 B).bytes a = (mixB top M B).bytes a := by
  simp only [mixB, show ¬a < top by omega, ↓reduceIte]

theorem gp_of {o : Op} {nx : Nat} (h : Stk.gp ∉ Agg.Instr.temps (.op o nx)) :
    ∀ l, l ∈ Allocate.Op.uses o ∨ o.dest = some l → l ≠ Stk.gp := by
  intro l hl e
  subst e
  apply h
  simp only [Agg.Instr.temps, List.mem_append]
  rcases hl with hl | hl
  · exact .inl hl
  · right; simp [hl]

/-- A location that passes `addrOk` holds the same value in the target. -/
theorem view_addr {MT : Raw.Mem} {K : KMap} {R RT slots : Raw.Regs} (h : RR Z top MT K R RT)
    {l : Nat} (hg : l ≠ Stk.gp) (ha : Agg.addrOk K l = true) :
    Raw.view RT slots l = Raw.view R slots l := by
  unfold Agg.addrOk at ha
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
  exact view_word h hg fun hl => ha.resolve_left (by omega)

/-! ## Copies -/

section Copies

variable {B : Type} (ctx' : Ctx Stk.Graph)

theorem readPlace_buf {r : Raw.Regs} {g : Nat} (hg : r Stk.gp = .int g) (off n : Nat)
    (M : Raw.Mem) : Stk.readPlace ctx' r (.buf off) n M = .ok (M.read (g + off) n, M) := by
  unfold Stk.readPlace
  rw [hg]
  rfl

theorem readPlace_slot {r : Raw.Regs} {l : Nat} {bs : List UInt8} (hl : r l = .agg bs) (n : Nat)
    (hn : bs.length = n) (M : Raw.Mem) : Stk.readPlace ctx' r (.slot l) n M = .ok (bs, M) := by
  unfold Stk.readPlace
  dsimp only
  rw [hl]
  simp only [hn, ↓reduceIte]
  rfl

theorem readPlace_mem {r : Raw.Regs} {t : Nat} {off : Int} {n : Nat} {M : Raw.Mem}
    (hw : (r t).isWord = true) (hc : M.canAccess (Stk.memAddr ctx' r t off) n = true) :
    Stk.readPlace ctx' r (.mem t off) n M = .ok (M.read (Stk.memAddr ctx' r t off) n, M) := by
  unfold Stk.readPlace
  simp only [hw, ↓reduceIte]
  unfold Raw.access
  change ((if M.canAccess (Stk.memAddr ctx' r t off) n = true then (pure () : Raw.Act Unit)
    else Raw.stuck "raw: access outside every object") >>= fun _ =>
      (get >>= fun m => pure (m.read (Stk.memAddr ctx' r t off) n) : Raw.Act (List UInt8))) M = _
  rw [hc]
  rfl

theorem writePlace_buf {regs slots : Raw.Regs} {g : Nat} (hg : regs Stk.gp = .int g)
    (off : Nat) (bs : List UInt8) (M : Raw.Mem) :
    Stk.writePlace ctx' regs slots (.buf off) bs M = .ok ((regs, slots), M.write (g + off) bs) := by
  unfold Stk.writePlace
  rw [hg]
  rfl

theorem writePlace_slot (regs slots : Raw.Regs) (l : Nat) (bs : List UInt8) (M : Raw.Mem) :
    Stk.writePlace ctx' regs slots (.slot l) bs M = .ok (Raw.write regs slots l (.agg bs), M) :=
  rfl

theorem writePlace_mem {regs slots : Raw.Regs} {t : Nat} {off : Int} {bs : List UInt8}
    {M : Raw.Mem} (hw : (Raw.view regs slots t).isWord = true)
    (hc : M.canAccess (Stk.memAddr ctx' (Raw.view regs slots) t off) bs.length = true) :
    Stk.writePlace ctx' regs slots (.mem t off) bs M =
      .ok ((regs, slots), M.write (Stk.memAddr ctx' (Raw.view regs slots) t off) bs) := by
  unfold Stk.writePlace
  simp only [hw, ↓reduceIte]
  unfold Raw.access
  change ((if M.canAccess (Stk.memAddr ctx' (Raw.view regs slots) t off) bs.length = true then
      (pure () : Raw.Act Unit) else Raw.stuck "raw: access outside every object") >>= fun _ =>
      ((modify fun m => m.write (Stk.memAddr ctx' (Raw.view regs slots) t off) bs) >>=
        fun _ => pure (regs, slots) : Raw.Act (Raw.Regs × Raw.Regs))) M = _
  rw [hc]
  rfl

end Copies

theorem loadVal_agg {B : Type} {ctx : Ctx B} {kd : safecc.C.CompositeKind} {tag : String}
    {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    (h : Raw.loadVal ctx (.composite kd tag) a M = .ok (v, M1)) :
    ∃ s al, safecc.C.sizeAlign ctx.dm ctx.tenv (.composite kd tag) = some (s, al) ∧
      M.canAccess a s = true ∧ M1 = M ∧ v = .agg (M.read a s) := by
  unfold Raw.loadVal at h
  obtain ⟨⟨s, al⟩, M2, h1, h2⟩ := rbind_ok h
  unfold Raw.sizeAlignOf at h1
  revert h1
  cases e : safecc.C.sizeAlign ctx.dm ctx.tenv (.composite kd tag) with
  | none => intro h1; cases h1
  | some p =>
    intro h1
    cases h1
    obtain ⟨u, M3, h3, h4⟩ := rbind_ok h2
    unfold Raw.access at h3
    obtain ⟨M5, M6, h5, h6⟩ := rbind_ok h3
    cases h5
    revert h6
    cases hc : M.canAccess a s with
    | false => intro h6; cases h6
    | true =>
      intro h6
      cases h6
      cases h4
      exact ⟨s, al, rfl, hc, rfl, rfl⟩

theorem storeVal_agg {B : Type} {ctx : Ctx B} {kd : safecc.C.CompositeKind} {tag : String}
    {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem} {u : Unit}
    (h : Raw.storeVal ctx (.composite kd tag) a v M = .ok (u, M1)) :
    ∃ s al bs, safecc.C.sizeAlign ctx.dm ctx.tenv (.composite kd tag) = some (s, al) ∧
      v = .agg bs ∧ bs.length = s ∧ M.canAccess a s = true ∧ M1 = M.write a bs := by
  unfold Raw.storeVal at h
  obtain ⟨⟨s, al⟩, M2, h1, h2⟩ := rbind_ok h
  unfold Raw.sizeAlignOf at h1
  revert h1
  cases e : safecc.C.sizeAlign ctx.dm ctx.tenv (.composite kd tag) with
  | none => intro h1; cases h1
  | some p =>
    intro h1
    cases h1
    cases v with
    | int n => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
    | undef => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
    | agg bs =>
      dsimp only at h2
      by_cases hl : bs.length = s
      · simp only [hl, ↓reduceIte] at h2
        obtain ⟨_, _, h3, h4⟩ := rbind_ok h2
        cases h3
        obtain ⟨_, M7, h7, h8⟩ := rbind_ok h4
        unfold Raw.access at h7
        obtain ⟨M5, M6, h5, h6⟩ := rbind_ok h7
        cases h5
        revert h6
        cases hc : M.canAccess a s with
        | false => intro h6; cases h6
        | true =>
          intro h6
          cases h6
          cases h8
          exact ⟨s, al, bs, rfl, rfl, hl, hc, rfl⟩
      · simp only [hl, ↓reduceIte] at h2
        obtain ⟨_, _, h3, -⟩ := rbind_ok h2
        cases h3

theorem fits_get {K : KMap} (h : K.all (Agg.Kind.fits Z) = true) (l : Nat) :
    (K.get l).fits Z = true := by
  by_cases hl : l < K.length
  · rw [KMap.get_of_lt K hl]
    exact List.all_eq_true.1 h _ (List.getElem_mem hl)
  · rw [KMap.get_of_ge K (by omega)]
    rfl

/-- Reading the struct value of a location of kind `agg n`. -/
theorem read_src (ctx' : Ctx Stk.Graph) {MT : Raw.Mem} {K : KMap} {R RT slots : Raw.Regs}
    (hR : RR Z top MT K R RT) (hS : SLs K slots) {x n : Nat} (hx : x ≠ Stk.gp)
    (hk : K.get x = .agg n) :
    ∃ bs, Raw.view R slots x = .agg bs ∧ bs.length = n ∧
      Stk.readPlace ctx' (Raw.view RT slots) (Agg.place Z x) n MT = .ok (bs, MT) := by
  by_cases hx32 : x < 32
  · have := hR.2 x hx32 hx
    rw [hk] at this
    obtain ⟨bs, h1, h2, h3, -⟩ := this
    refine ⟨bs, by simp [Raw.view, hx32, h1], h2, ?_⟩
    simp only [Agg.place, hx32, ↓reduceIte]
    rw [readPlace_buf ctx' (g := top) (by simp [Raw.view, show Stk.gp < 32 by decide, hR.1]),
      h3]
  · have := hS x (by omega)
    rw [hk] at this
    obtain ⟨bs, h1, h2⟩ := this
    refine ⟨bs, by simp [Raw.view, hx32, h1], h2, ?_⟩
    simp only [Agg.place, hx32, ↓reduceIte]
    exact readPlace_slot ctx' (by simp [Raw.view, hx32, h1]) n h2 MT

/-- Writing a struct value of `n` bytes to location `d`. -/
theorem write_dest (ctx' : Ctx Stk.Graph) {M : Raw.Mem} {B : Nat → UInt8} {K : KMap}
    {R RT slots : Raw.Regs} (hR : RR Z top (mixB top M B) K R RT) (hS : SLs K slots)
    {d n : Nat} {bs : List UInt8} (hd : d ≠ Stk.gp) (hdl : d < K.length)
    (hfit : (K.set d (.agg n)).all (Agg.Kind.fits Z) = true) (hbs : bs.length = n) :
    ∃ w MT', Stk.writePlace ctx' RT slots (Agg.place Z d) bs (mixB top M B) = .ok (w, MT') ∧
      w.2 = (Raw.write R slots d (.agg bs)).2 ∧ (∃ B', MT' = mixB top M B') ∧
      RR Z top MT' (K.set d (.agg n)) (Raw.write R slots d (.agg bs)).1 w.1 ∧
      SLs (K.set d (.agg n)) (Raw.write R slots d (.agg bs)).2 := by
  have hne : ∀ l, l ≠ d → (K.set d (.agg n)).get l = K.get l :=
    fun l hl => KMap.get_set_ne K _ hl
  have hget : (K.set d (.agg n)).get d = .agg n := by
    rw [KMap.get_set]; simp [hdl]
  by_cases hd32 : d < 32
  · simp only [Agg.place, hd32, ↓reduceIte]
    rw [writePlace_buf ctx' hR.1]
    have hn : n ≤ Z := by
      have := fits_get hfit d
      rw [hget] at this
      simpa [Agg.Kind.fits] using this
    refine ⟨_, _, rfl, by simp [Raw.write, hd32], ⟨_, write_high bs (by omega)⟩, ?_, ?_⟩
    · simp only [Raw.write, hd32, ↓reduceIte]
      exact hR.buf hd32 hd hbs hne (by rw [hget]; exact Kind.le_refl _) hfit hn
    · simp only [Raw.write, hd32, ↓reduceIte]
      exact hS.mono fun l hl => by rw [hne l (by omega)]; exact Kind.le_refl _
  · simp only [Agg.place, hd32, ↓reduceIte]
    rw [writePlace_slot]
    refine ⟨_, _, rfl, write_slots R RT slots d (fun _ => rfl), ⟨B, rfl⟩, ?_, ?_⟩
    · exact hR.write hd hne fun h => absurd h hd32
    · exact hS.write hne fun _ => by rw [hget]; exact ⟨bs, rfl, hbs⟩

section Op

variable {ctx : Ctx Stk.Graph}

/-- An operation the translation leaves alone, other than a move and a call. -/
theorem step_eval {a : Stk.Activation} {K K' Ks : KMap} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {B : Nat → UInt8} {s' : Stk.State}
    {o : Op} {nx : Nat}
    (hok : Ok sz Z a.fd) (hR : RR Z top (mixB top M B) K R RT) (hS : SLs K a.slots)
    (hSK : SK sz Z (Agg.kindOf sz a.fd.ret) stk STK) (hf : Fits top M)
    (hKs : (Agg.kinds sz a.fd)[nx]?.join = some Ks) (hle : K'.le Ks = true)
    (hgp : ∀ l, l ∈ Allocate.Op.uses o ∨ o.dest = some l → l ≠ Stk.gp)
    (hmv : ∀ d s, o ≠ .mv d s)
    (hst : ∀ t a off b, o = .store t a off b → Agg.isComposite t = false)
    (hld : ∀ d t a off, o = .load d t a off → Agg.isComposite t = false)
    (hadd : ∀ l ∈ addrs o, Raw.view RT a.slots l = Raw.view R a.slots l)
    (hK1 : ∀ d, o.dest = some d → K' = K.set d .word) (hK2 : o.dest = none → K' = K)
    (h : (Raw.Op.eval ctx [] (Raw.view R a.slots) o >>= fun v =>
      pure (Stk.State.run { fd := a.fd, pc := nx, slots := (Raw.setDest R a.slots o.dest v).2 }
        (Raw.setDest R a.slots o.dest v).1 stk)) M = .ok (s', M')) :
    ∃ S' MT', (Raw.Op.eval (tctx sz Z ctx) [] (Raw.view RT a.slots) o >>= fun v =>
      pure (Stk.State.run
        { fd := trFun sz Z a.fd, pc := nx, slots := (Raw.setDest RT a.slots o.dest v).2 }
        (Raw.setDest RT a.slots o.dest v).1 STK)) (mixB top M B) = .ok (S', MT') ∧
      SR sz Z top (s', M') (S', MT') := by
  obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  have e1 : Raw.Op.eval (tctx sz Z ctx) [] (Raw.view RT a.slots) o =
      Raw.Op.eval ctx [] (Raw.view RT a.slots) o :=
    StackProof.eval_ctx ctx (tctx sz Z ctx) rfl rfl rfl rfl rfl [] _ o
  have h1' := eval_regs ctx [] h1 hmv hst
    (fun l hl hv => view_eq hR (hgp l (.inl hl)) hv) hadd
  have hlow := low_eval (top := top) ctx [] (Raw.view RT a.slots) o
  have hf1 := hlow.fits hf trivial h1'
  rw [e1, rbind_of (hlow.run hf trivial h1' B)]
  refine ⟨_, _, rfl, hf1, ⟨B, rfl⟩, ?_⟩
  have hR' : RR Z top (mixB top M' B) K R RT := hR.high fun x hx => mixB_bytes_high x hx
  cases hd : o.dest with
  | none =>
    simp only [Raw.setDest]
    rw [hK2 hd] at hle
    exact ss_next hok hKs hle hR' hS hSK
  | some d =>
    obtain ⟨w, rfl⟩ := eval_dest ctx [] h1 hd
    have hw : isAgg w = false := eval_word ctx [] h1 hmv hld
    have hK' := hK1 d hd
    subst hK'
    have hg := hgp d (.inr hd)
    simp only [Raw.setDest]
    rw [write_slots R RT a.slots d (fun _ => rfl)]
    refine ss_next hok hKs hle (hR'.write hg (fun l hl => KMap.get_set_ne K _ hl)
      fun _ => LR.mono (k := .word) ⟨hw, rfl⟩ (KMap.le_set K d _))
      (hS.write (fun l hl => KMap.get_set_ne K _ hl)
        fun _ => SL.mono (k := .word) hw (KMap.le_set K d _)) hSK

/-- A move the translation leaves alone. -/
theorem step_mv {a : Stk.Activation} {K Ks : KMap} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M : Raw.Mem} {B : Nat → UInt8} {d x nx : Nat}
    (hok : Ok sz Z a.fd) (hR : RR Z top (mixB top M B) K R RT) (hS : SLs K a.slots)
    (hSK : SK sz Z (Agg.kindOf sz a.fd.ret) stk STK) (hf : Fits top M)
    (hKs : (Agg.kinds sz a.fd)[nx]?.join = some Ks) (hle : (K.set d (K.get x)).le Ks = true)
    (hd : d ≠ Stk.gp)
    (heq : 32 ≤ d → Raw.view RT a.slots x = Raw.view R a.slots x)
    (hl : d < 32 → LR Z top (mixB top M B) d (K.get x) (Raw.view R a.slots x)
      (Raw.view RT a.slots x))
    (hsl : 32 ≤ d → SL (K.get x) (Raw.view R a.slots x)) :
    ∃ S' MT', (Raw.Op.eval (tctx sz Z ctx) [] (Raw.view RT a.slots) (.mv d x) >>= fun v =>
      pure (Stk.State.run
        { fd := trFun sz Z a.fd, pc := nx, slots := (Raw.setDest RT a.slots (some d) v).2 }
        (Raw.setDest RT a.slots (some d) v).1 STK)) (mixB top M B) = .ok (S', MT') ∧
      SR sz Z top (Stk.State.run
          ⟨a.fd, nx, (Raw.setDest R a.slots (some d) (some (Raw.view R a.slots x))).2⟩
          (Raw.setDest R a.slots (some d) (some (Raw.view R a.slots x))).1 stk, M)
        (S', MT') := by
  refine ⟨_, _, rfl, hf, ⟨B, rfl⟩, ?_⟩
  have hne : ∀ l, l ≠ d → (K.set d (K.get x)).get l = K.get l :=
    fun l hl => KMap.get_set_ne K _ hl
  simp only [Raw.setDest]
  rw [write_slots R RT a.slots d heq]
  exact ss_next hok hKs hle
    (hR.write hd hne fun h => (hl h).mono (KMap.le_set K d _))
    (hS.write hne fun h => (hsl h).mono (KMap.le_set K d _)) hSK

end Op

/-! ## A step of a running activation -/

section Run

variable {ctx : Ctx Stk.Graph}

variable (sz Z top ctx) in
/-- A step of the target from `S` with memory `MT` to a state related to
the source's `s'` with memory `M'`. -/
def Post (s' : Stk.State) (M' : Raw.Mem) (S : Stk.State) (MT : Raw.Mem) : Prop :=
  ∃ S' MT', Stk.step (tctx sz Z ctx) S MT = .ok (S', MT') ∧ SR sz Z top (s', M') (S', MT')

/-! ## Calls -/

/-- The kinds after a call: the result's kind in `a0`, the callee's
registers unknown, the rest unchanged. -/
theorem afterCall_eq {K : KMap} {r : CType} {ps : List CType} {va : Bool}
    (hkept : ∀ l, l < 32 → Agg.kept l = true → K.get l = .word) (h32 : 32 ≤ K.length) :
    (∀ l < 32, (retKinds (Agg.kindOf sz r)).get l =
      (Agg.afterCall sz K (.function r ps va)).get l) ∧
    ∀ l, 32 ≤ l → K.get l = (Agg.afterCall sz K (.function r ps va)).get l := by
  have hlen : (Agg.afterCall sz K (.function r ps va)).length = K.length := by
    simp [Agg.afterCall]
  have hget : ∀ l, l < K.length → (Agg.afterCall sz K (.function r ps va)).get l =
      if l == Abi.argReg 0 then Agg.kindOf sz r
      else if l < 32 && !Agg.kept l then .any else K.get l := by
    intro l hl
    rw [KMap.get_of_lt _ (by rw [hlen]; exact hl)]
    simp only [Agg.afterCall, List.getElem_map, List.getElem_range]
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [retKinds_get _ hl, hget l (by omega)]
    by_cases ha : (l == Abi.argReg 0) = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : Agg.kept l = true
      · simp only [hk, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
        rw [hkept l hl hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
          decide_eq_true hl]
  · by_cases hl' : l < K.length
    · rw [hget l hl']
      have h1 : (l == Abi.argReg 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Abi.argReg]; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte, show ¬l < 32 by omega, decide_false,
        Bool.false_and]
    · rw [KMap.get_of_ge _ (by omega), KMap.get_of_ge _ (by rw [hlen]; omega)]

/-- The kinds at a call are at most the callee's entry kinds. -/
theorem entry_le {K : KMap} {r : CType} {ps : List CType} {va : Bool}
    (hkept : ∀ l, l < 32 → Agg.kept l = true → K.get l = .word)
    (hargs : Agg.argsOk sz K (.function r ps va) = true) (l : Nat) (hl : l < 32) :
    Kind.le (K.get l) ((Agg.entryKinds sz 32 ps).get l) = true := by
  rw [KMap.get_of_lt (Agg.entryKinds sz 32 ps) (by simp [Agg.entryKinds, hl])]
  simp only [Agg.entryKinds, List.getElem_map, List.getElem_range]
  by_cases h1 : (decide (32 ≤ l) || Agg.calleeSaved l || l == Stk.sp) = true
  · simp only [h1, ↓reduceIte]
    have hk : Agg.kept l = true := by
      unfold Agg.kept
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 ⊢
      rcases h1 with (h | h) | h
      · omega
      · exact .inl h
      · exact .inr h
    rw [hkept l hl hk]
    exact Kind.le_refl _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hr
      split
      · rename_i t ht
        split
        · rename_i hc
          unfold Agg.argsOk at hargs
          simp only [Bool.and_eq_true, List.all_eq_true] at hargs
          have := hargs.2 (t, l - 10) (List.mem_zipIdx_iff_getElem?.2 ht)
          simp only [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at this
          rw [show Abi.argReg (l - 10) = l by unfold Abi.argReg; omega] at this
          rw [this]
          exact Kind.le_refl _
        · exact Kind.le_any _
      · exact Kind.le_any _
    · exact Kind.le_any _

theorem step_run
    (hsz : ∀ ty s a, safecc.C.sizeAlign ctx.dm ctx.tenv ty = some (s, a) → sz ty = s)
    {a : Stk.Activation} {K : KMap} {R RT : Raw.Regs}
    {stk STK : List Stk.Activation} {M M' : Raw.Mem} {B : Nat → UInt8} {s' : Stk.State}
    (hok : Ok sz Z a.fd) (hK : (Agg.kinds sz a.fd)[a.pc]?.join = some K)
    (hR : RR Z top (mixB top M B) K R RT) (hS : SLs K a.slots)
    (hSK : SK sz Z (Agg.kindOf sz a.fd.ret) stk STK) (hf : Fits top M)
    (h : Stk.step ctx (.run a R stk) M = .ok (s', M')) :
    Post sz Z top ctx s' M' (.run { a with fd := trFun sz Z a.fd } RT STK) (mixB top M B) := by
  obtain ⟨i, hi, hlen, hfit, hkept, ss, hss, hsucc⟩ := hok.node hK
  have hgp := hok.noGp hi
  have hcode := trFun_code (Z := Z) hK hi
  dsimp only [Stk.step] at h
  rw [hi] at h
  dsimp only at h
  unfold Post
  dsimp only [Stk.step]
  rw [hcode]
  have hspw : K.get Stk.sp = .word := hkept _ (by decide) (by decide)
  have hsp : RT Stk.sp = R Stk.sp := by
    have := hR.2 Stk.sp (by decide) (by decide)
    rw [hspw] at this
    exact this.2
  cases i with
  | jump n nx =>
    simp only [Agg.succKinds, Option.some.injEq] at hss
    subst hss
    obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
    dsimp only [Agg.trInstr]
    obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
    obtain ⟨rfl, rfl⟩ := rpure_ok h2
    obtain ⟨p, hp, hpn, rfl, rfl⟩ := free_ok h1
    rw [rbind_of (StackProof.free_eq (ctx' := tctx sz Z ctx) (hsp.trans hp) hpn _)]
    refine ⟨_, _, rfl, fits_autoLo hf _, ⟨B, mixB_autoLo _ _ _⟩, ?_⟩
    exact ss_next hok hKs hle ((hR.sp hspw _).high fun _ _ => rfl) hS hSK
  | alloc n nx =>
    simp only [Agg.succKinds, Option.some.injEq] at hss
    subst hss
    obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
    dsimp only [Agg.trInstr]
    obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
    obtain ⟨rfl, rfl⟩ := rpure_ok h2
    obtain ⟨p, hp, hpn, rfl, rfl⟩ := alloc_ok h1
    rw [rbind_of (StackProof.alloc_eq (hsp.trans hp) (mixB top M B) hpn)]
    refine ⟨_, _, rfl, fits_autoLo hf _, ⟨B, mixB_autoLo _ _ _⟩, ?_⟩
    exact ss_next hok hKs hle ((hR.sp hspw _).high fun _ _ => rfl) hS hSK
  | cond t s1 s2 =>
    simp only [Agg.succKinds, Option.some.injEq] at hss
    subst hss
    obtain ⟨K1, hK1, hle1, -⟩ := hsucc (s1, K) (by simp)
    obtain ⟨K2, hK2, hle2, -⟩ := hsucc (s2, K) (by simp)
    dsimp only [Agg.trInstr]
    by_cases hw : (Raw.view R a.slots t).isWord = true
    · simp only [hw, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      have ht : t ≠ Stk.gp := fun e => hgp (by simp [Agg.Instr.temps, e])
      have e := view_eq (slots := a.slots) hR ht (isAgg_of_isWord hw)
      simp only [e, hw, ↓reduceIte]
      refine ⟨_, _, rfl, hf, ⟨B, rfl⟩, ?_⟩
      by_cases hb : (Raw.Val.bits (Raw.xlen ctx) (Raw.view R a.slots t) != 0) = true
      · simp only [xlen_tctx, hb, ↓reduceIte]
        exact ss_next hok hK1 hle1 hR hS hSK
      · simp only [xlen_tctx, hb, Bool.false_eq_true, ↓reduceIte]
        exact ss_next hok hK2 hle2 hR hS hSK
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | jumpTable t cases dflt =>
    simp only [Agg.succKinds, Option.some.injEq] at hss
    subst hss
    dsimp only [Agg.trInstr]
    by_cases hw : (Raw.view R a.slots t).isWord = true
    · simp only [hw, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      have ht : t ≠ Stk.gp := fun e => hgp (by simp [Agg.Instr.temps, e])
      have e := view_eq (slots := a.slots) hR ht (isAgg_of_isWord hw)
      simp only [e, hw, ↓reduceIte]
      refine ⟨_, _, rfl, hf, ⟨B, rfl⟩, ?_⟩
      have hmem : ((cases.lookup ((Raw.view R a.slots t).bits (Raw.xlen ctx))).getD dflt,
          K) ∈ (dflt, K) :: cases.map fun c => (c.2, K) := by
        cases hl : cases.lookup ((Raw.view R a.slots t).bits (Raw.xlen ctx)) with
        | none => simp
        | some n =>
          have := lookup_mem hl
          simp only [Option.getD_some, List.mem_cons, Prod.mk.injEq, and_true, List.mem_map]
          right
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
          exact ⟨c, hc, rfl⟩
      obtain ⟨Kn, hKn, hlen', -⟩ := hsucc _ hmem
      exact ss_next hok hKn hlen' hR hS hSK
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | unreachable => cases h
  | exit =>
    simp only [Agg.succKinds] at hss
    split at hss
    · rename_i hw
      dsimp only [Agg.trInstr]
      obtain ⟨rfl, rfl⟩ := rpure_ok h
      refine ⟨_, _, rfl, hf, ⟨B, rfl⟩, .ret (rk := .word) (hR.mono fun l hl _ => ?_) .nil⟩
      rw [retKinds_get _ hl]
      by_cases la : l = Abi.argReg 0
      · subst la
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [beq_iff_eq.1 hw]
        exact Kind.le_refl _
      · simp only [show (l == Abi.argReg 0) = false from beq_false_of_ne la,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hk : Agg.kept l = true
        · simp only [hk, ↓reduceIte]
          rw [hkept l hl hk]
          exact Kind.le_refl _
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          exact Kind.le_any _
    · cases hss
  | copy => simp only [Agg.succKinds, reduceCtorEq] at hss
  | ldf => simp only [Agg.succKinds, reduceCtorEq] at hss
  | stf => simp only [Agg.succKinds, reduceCtorEq] at hss
  | ret n t =>
    · have hokr := succ_ret hss
      dsimp only [Agg.trInstr]
      obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
      obtain ⟨p, hp, hpn, rfl, rfl⟩ := free_ok h1
      have hsok : ∀ bs, Option.map (Raw.view R a.slots) t = some (.agg bs) →
          Raw.scalarRet a.fd.ret = false := by
        obtain ⟨_, _, h3, -⟩ := rbind_ok h2
        exact leave_ok _ _ h3
      have htok : ∀ bs, Option.map (Raw.view RT a.slots) t = some (.agg bs) →
          Raw.scalarRet a.fd.ret = false := by
        intro bs hb
        rcases t with _ | x
        · cases hb
        · simp only [Option.map_some, Option.some.injEq] at hb
          have hx : x ≠ Stk.gp := fun e => hgp (by simp [Agg.Instr.temps, e])
          unfold Raw.view at hb
          split at hb
          · rename_i hl
            have := (hR.2 x hl hx).tgt
            rw [hb] at this
            cases this
          · exact hsok bs (by simp [Raw.view, *])
      rw [rbind_of (leave_eq _ _ _ _ hsok)] at h2
      rw [rbind_of (StackProof.free_eq (ctx' := tctx sz Z ctx) (hsp.trans hp) hpn _),
        rbind_of (leave_eq _ (trFun sz Z a.fd) _ _ htok), leaveV_tctx]
      obtain ⟨rfl, rfl⟩ := rpure_ok h2
      refine ⟨_, _, rfl, ⟨hf.1, hf.2⟩, ⟨B, rfl⟩, .ret (rk := Agg.kindOf sz a.fd.ret)
        ⟨?_, fun l hl hg => ?_⟩ hSK⟩
      · simp only [Raw.Regs.set, show Stk.gp ≠ Abi.argReg 0 by decide,
          show Stk.gp ≠ Stk.sp by decide, ↓reduceIte]
        exact hR.1
      have hR1 := ((hR.sp hspw (p + n)).high (MT' := mixB top { M with autoLo := p + n } B)
        fun _ _ => rfl).2 l hl hg
      rw [retKinds_get _ hl]
      by_cases la : l = Abi.argReg 0
      · subst la
        simp only [Raw.Regs.set, ↓reduceIte, beq_self_eq_true]
        by_cases hc : Agg.isComposite a.fd.ret = true
        · obtain ⟨kd, tag, hret⟩ : ∃ kd tag, a.fd.ret = .composite kd tag := by
            revert hc; cases a.fd.ret <;> simp [Agg.isComposite]
          obtain ⟨rfl, hka⟩ := hokr.1 hc
          have hla := hR.2 (Abi.argReg 0) (by decide) (by decide)
          rw [hka, hret] at hla
          rw [hret]
          obtain ⟨bs, hb1, hb2, hb3, hb4⟩ := hla
          refine ⟨bs, ?_, hb2, hb3, ?_⟩
          · simp only [Option.map_some, Raw.view, show Abi.argReg 0 < 32 by decide,
              ↓reduceIte, hb1]
            rfl
          · refine leaveV_word _ _ fun w hw => ?_
            simp only [Option.map_some, Option.some.injEq] at hw
            subst hw
            simpa [Raw.view, show Abi.argReg 0 < 32 by decide] using hb4
        · have hokr := hokr.2 (by simpa using hc)
          have hkw : Agg.kindOf sz a.fd.ret = .word := by
            cases e : a.fd.ret <;> simp_all [Agg.kindOf, Agg.isComposite]
          rw [hkw]
          rcases t with _ | x
          · exact ⟨leaveV_word _ _ (fun _ h => by cases h), rfl⟩
          · have hx : x ≠ Stk.gp := fun e => hgp (by simp [Agg.Instr.temps, e])
            rcases hokr x rfl with hokr | hsc
            · have e := view_word (slots := a.slots) hR hx (fun _ => hokr)
              simp only [Option.map_some, e]
              exact ⟨leaveV_word _ _ fun w hw => by
                cases hw; exact view_nonagg hR hS hx hokr, rfl⟩
            · -- a struct value would have stopped the source (§6.8.6.4p3)
              have hv : isAgg (Raw.view R a.slots x) = false := by
                cases hw : Raw.view R a.slots x with
                | agg bs =>
                  have := hsok bs (by simp [hw])
                  rw [hsc] at this
                  cases this
                | _ => rfl
              have e := view_nonagg_eq (slots := a.slots) hR hx hv
              simp only [Option.map_some, e]
              exact ⟨leaveV_word _ _ fun w hw => by cases hw; exact hv, rfl⟩
      · have hR2 : LR Z top (mixB top { M with autoLo := p + n } B) l (K.get l)
            ((R.set Stk.sp (.int (p + n))).set (Abi.argReg 0) (leaveV ctx a.fd
              (Option.map (Raw.view R a.slots) t)) l)
            ((RT.set Stk.sp (.int (p + n))).set (Abi.argReg 0) (leaveV ctx a.fd
              (Option.map (Raw.view RT a.slots) t)) l) := by
          simp only [Raw.Regs.set, la, ↓reduceIte] at hR1 ⊢
          exact hR1
        simp only [show (l == Abi.argReg 0) = false from beq_false_of_ne la,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hk : Agg.kept l = true
        · simp only [hk, ↓reduceIte]
          rw [hkept l hl hk] at hR2
          exact hR2
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          exact hR2.mono (Kind.le_any _)
  | op o nx =>
    have hg := gp_of hgp
    cases o with
    | call d fty f args =>
      simp only [Agg.succKinds, Agg.opKinds] at hss
      split at hss
      · rename_i hca
        simp only [Bool.and_eq_true] at hca
        obtain ⟨hadr, hargs⟩ := hca
        obtain ⟨r, ps, va, rfl⟩ : ∃ r ps va, fty = .function r ps va := by
          revert hargs; cases fty <;> simp [Agg.argsOk]
        simp only [Option.map_some, Option.some.injEq] at hss
        subst hss
        obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
        simp only at hle
        have hadd : ∀ l ∈ f.temps, Raw.view RT a.slots l = Raw.view R a.slots l := fun l hl =>
          view_addr (slots := a.slots) hR (hg l (.inl (by simp [Allocate.Op.uses, hl])))
            (List.all_eq_true.1 hadr l hl)
        have h32 : 32 ≤ K.length := by rw [hlen]; exact le_width _
        have hac := afterCall_eq (sz := sz) (ps := ps) (va := va) (r := r) hkept h32
        dsimp only [Agg.trInstr]
        obtain ⟨fv, M1, h1, h⟩ := rbind_ok h
        obtain ⟨rfl, rfl⟩ := rpure_ok h
        obtain ⟨rfl, hfv⟩ := Raw.callee_ok ctx h1
        have h1' : Raw.callee (tctx sz Z ctx) (Raw.view RT a.slots) f (mixB top M' B) =
            .ok (fv, mixB top M' B) := by
          rw [Raw.callee_congr ctx (ctx' := tctx sz Z ctx) rfl hadd]
          exact hfv _
        rw [rbind_of h1']
        refine ⟨_, _, rfl, hf, ⟨B, rfl⟩, .call rfl
          (hR.mono fun l hl _ => entry_le hkept hargs l hl)
          (.cons ⟨rfl, hok, Ks, hKs, fun l hl _ => ?_, hS.mono fun l hl => ?_⟩ hSK)⟩
        · rw [hac.1 l hl]; exact KMap.le_get hle l
        · rw [hac.2 l hl]; exact KMap.le_get hle l
      · cases hss
    | mv d x =>
      simp only [Agg.succKinds, Agg.opKinds] at hss
      split at hss
      · rename_i hmo
        simp only [Option.map_some, Option.some.injEq] at hss
        subst hss
        obtain ⟨Ks, hKs, hle, hfit'⟩ := hsucc _ (List.mem_singleton_self _)
        simp only at hle hfit'
        have hx := hg x (.inl (by simp [Allocate.Op.uses]))
        have hd := hg d (.inr rfl)
        have hdl : d < K.length := by
          rw [hlen]; exact lt_width hi (by simp [Agg.Instr.temps, Sel.Op.dest])
        obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
        obtain ⟨rfl, rfl⟩ := rpure_ok h2
        cases h1
        cases ek : K.get x with
        | agg n =>
          by_cases hdx : (d < 32 || x < 32) = true
          · simp only [Agg.trInstr, ek, hdx, ↓reduceIte]
            obtain ⟨bs, hv, hbl, hrd⟩ := read_src (tctx sz Z ctx) hR hS hx ek
            rw [rbind_of hrd]
            rw [ek] at hfit' hle
            obtain ⟨w, MT', hw, hw2, hB', hRR, hSL⟩ :=
              write_dest (tctx sz Z ctx) hR hS hd hdl hfit' hbl
            rw [rbind_of hw]
            refine ⟨_, _, rfl, hf, hB', ?_⟩
            simp only [Raw.setDest, hv]
            rw [hw2]
            exact ss_next hok hKs hle hRR hSL hSK
          · have hd32 : ¬d < 32 := fun h => hdx (by simp [h])
            have hx32 : ¬x < 32 := fun h => hdx (by simp [h])
            simp only [Agg.trInstr, ek, hd32, hx32, decide_false, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte]
            have hxv : Raw.view RT a.slots x = Raw.view R a.slots x := by
              simp [Raw.view, show ¬x < 32 by omega]
            exact step_mv hok hR hS hSK hf hKs hle hd (fun _ => hxv)
              (fun h => absurd h hd32) fun _ => by
                have := hS x (Nat.le_of_not_lt hx32)
                simpa [Raw.view, hx32] using this
        | word =>
          simp only [Agg.trInstr, ek]
          have hxv := view_word (slots := a.slots) hR hx (fun _ => ek)
          have hna := view_nonagg hR hS hx ek
          exact step_mv hok hR hS hSK hf hKs hle hd (fun _ => hxv)
            (fun _ => by rw [ek, hxv]; exact ⟨hna, rfl⟩) fun _ => by rw [ek]; exact hna
        | any =>
          simp only [Agg.trInstr, ek]
          unfold Agg.moveOk at hmo
          simp only [ek, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
            reduceCtorEq, bne_self_eq_false, Bool.false_eq_true, false_or, decide_eq_true_eq] at hmo
          exact step_mv hok hR hS hSK hf hKs hle hd
            (fun h => by
              have : ¬x < 32 := by
                rcases hmo.2 with h' | h'
                · exact absurd h'.1 (by omega)
                · exact Nat.not_lt.mpr h'.2
              simp [Raw.view, this])
            (fun hd32 => by
              have hx32 : x < 32 := by
                rcases hmo.2 with h' | h'
                · exact h'.2
                · exact absurd hd32 (Nat.not_lt.mpr h'.1)
              rw [ek]
              refine ⟨?_, fun hv => view_eq hR hx hv⟩
              have := (hR.2 x hx32 hx).tgt
              simpa [Raw.view, hx32] using this) fun _ => by rw [ek]; trivial
      · cases hss
    | load d t ad off =>
      simp only [Agg.succKinds, Agg.opKinds] at hss
      have hx := hg ad (.inl (by simp [Allocate.Op.uses]))
      have hd := hg d (.inr rfl)
      by_cases hadr : Agg.addrOk K ad = true
      · simp only [hadr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hss
        have hadd := view_addr (slots := a.slots) hR hx hadr
        by_cases hc : Agg.isComposite t = true
        · simp only [hc, ↓reduceIte] at hss
          split at hss
          · cases hss
          simp only [Option.map_some, Option.some.injEq] at hss
          subst hss
          obtain ⟨Ks, hKs, hle, hfit'⟩ := hsucc _ (List.mem_singleton_self _)
          simp only at hle hfit'
          have hdl : d < K.length := by
            rw [hlen]; exact lt_width hi (by simp [Agg.Instr.temps, Sel.Op.dest])
          obtain ⟨kd, tag, rfl⟩ : ∃ kd tag, t = .composite kd tag := by
            revert hc; cases t <;> simp [Agg.isComposite]
          simp only [Agg.trInstr, hc, ↓reduceIte]
          obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
          obtain ⟨rfl, rfl⟩ := rpure_ok h2
          simp only [Raw.Op.eval] at h1
          split at h1
          case isFalse => cases h1
          rename_i hwd
          obtain ⟨w, M2, h3, h4⟩ := rbind_ok h1
          obtain ⟨rfl, rfl⟩ := rpure_ok h4
          obtain ⟨n, al, hsa, hca, rfl, rfl⟩ := loadVal_agg h3
          have hs := hsz _ _ _ hsa
          have hkd : Agg.kindOf sz (.composite kd tag) = .agg n := by
            simp [Agg.kindOf, hs]
          rw [hkd] at hfit' hle
          rw [hs]
          have hbnd := fits_access hf hca
          have hma : Stk.memAddr (tctx sz Z ctx) (Raw.view RT a.slots) ad off =
              Sel.ofInt (Raw.xlen ctx) ((Raw.view R a.slots ad).bits (Raw.xlen ctx) + off) := by
            unfold Stk.memAddr; rw [hadd]; rfl
          rw [rbind_of (readPlace_mem (tctx sz Z ctx) (by rw [hadd]; exact hwd)
              (by rw [mixB_canAccess, hma]; exact hca)),
            hma, mixB_read hbnd]
          obtain ⟨w, MT', hw, hw2, hB', hRR, hSL⟩ :=
            write_dest (tctx sz Z ctx) hR hS hd hdl hfit' (bs := M'.read
              (Sel.ofInt (Raw.xlen ctx) ((Raw.view R a.slots ad).bits (Raw.xlen ctx) + off)) n)
              (by simp [Raw.Mem.read])
          rw [rbind_of hw]
          refine ⟨_, _, rfl, hf, hB', ?_⟩
          simp only [Raw.setDest]
          rw [hw2]
          exact ss_next hok hKs hle hRR hSL hSK
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some,
            Option.some.injEq] at hss
          subst hss
          obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
          simp only [Agg.trInstr, hc, Bool.false_eq_true, ↓reduceIte]
          exact step_eval hok hR hS hSK hf hKs hle hg (fun _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ e => by cases e; simpa using hc)
            (fun l hl => by
              simp only [addrs, List.mem_singleton] at hl
              subst hl
              exact hadd)
            (fun _ hd => by cases hd; rfl) (fun hd => by cases hd) h
      · simp only [hadr, Bool.not_false, ↓reduceIte] at hss
        cases hss
    | store t ad off b =>
      simp only [Agg.succKinds, Agg.opKinds] at hss
      have hx := hg ad (.inl (by simp [Allocate.Op.uses]))
      have hb := hg b (.inl (by simp [Allocate.Op.uses]))
      by_cases hadr : Agg.addrOk K ad = true
      · have hadd := view_addr (slots := a.slots) hR hx hadr
        by_cases hc : Agg.isComposite t = true
        · obtain ⟨kd, tag, rfl⟩ : ∃ kd tag, t = .composite kd tag := by
            revert hc; cases t <;> simp [Agg.isComposite]
          split at hss
          · cases hss
          rename_i hok2
          simp only [Option.map_some, Option.some.injEq] at hss
          subst hss
          obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
          simp only at hle
          simp only [Agg.trInstr, hc, ↓reduceIte]
          obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
          obtain ⟨rfl, rfl⟩ := rpure_ok h2
          simp only [Raw.Op.eval] at h1
          split at h1
          case isFalse => cases h1
          rename_i hwd
          obtain ⟨u, M2, h3, h4⟩ := rbind_ok h1
          obtain ⟨rfl, rfl⟩ := rpure_ok h4
          obtain ⟨n, al, bs, hsa, hv, hbl, hca, rfl⟩ := storeVal_agg h3
          have hs := hsz _ _ _ hsa
          rw [hs]
          have hbnd := fits_access hf hca
          have hrd : Stk.readPlace (tctx sz Z ctx) (Raw.view RT a.slots) (Agg.place Z b) n
              (mixB top M B) = .ok (bs, mixB top M B) := by
            by_cases hb32 : b < 32
            · have hkb : K.get b = .agg n := by
                simp only [hadr, Bool.not_true, hc, hb32, decide_true, Bool.true_and,
                  Bool.false_or, bne_iff_ne, ne_eq, Decidable.not_not] at hok2
                rw [hok2]; simp [Agg.kindOf, hs]
              obtain ⟨bs', hv', hbl', hrd⟩ := read_src (tctx sz Z ctx) hR hS hb hkb
              rw [hv] at hv'
              cases hv'
              exact hrd
            · simp only [Agg.place, hb32, ↓reduceIte]
              exact readPlace_slot _ (by simpa [Raw.view, hb32] using hv) n hbl _
          rw [rbind_of hrd]
          have hma : Stk.memAddr (tctx sz Z ctx) (Raw.view RT a.slots) ad off =
              Sel.ofInt (Raw.xlen ctx) ((Raw.view R a.slots ad).bits (Raw.xlen ctx) + off) := by
            unfold Stk.memAddr; rw [hadd]; rfl
          rw [rbind_of (writePlace_mem (tctx sz Z ctx) (by rw [hadd]; exact hwd)
            (by rw [mixB_canAccess, hma, hbl]; exact hca)), hma, mixB_write (by omega)]
          refine ⟨_, _, rfl, ⟨hf.1, hf.2⟩, ⟨B, rfl⟩, ?_⟩
          exact ss_next hok hKs hle (hR.high fun x hx => mixB_bytes_high x hx) hS hSK
        · split at hss
          · cases hss
          simp only [Option.map_some, Option.some.injEq] at hss
          subst hss
          obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
          simp only [Agg.trInstr, hc, Bool.false_eq_true, ↓reduceIte]
          exact step_eval hok hR hS hSK hf hKs hle hg (fun _ _ h => by cases h)
            (fun _ _ _ _ e => by cases e; simpa using hc)
            (fun _ _ _ _ h => by cases h)
            (fun l hl => by
              simp only [addrs, List.mem_singleton] at hl
              subst hl
              exact hadd)
            (fun _ hd => by cases hd) (fun _ => rfl) h
      · simp only [hadr, Bool.not_false, Bool.true_or, ↓reduceIte] at hss
        cases hss
    | vload d k ad =>
      simp only [Agg.succKinds, Agg.opKinds] at hss
      split at hss
      · rename_i hadr
        simp only [Option.map_some, Option.some.injEq] at hss
        subst hss
        obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
        dsimp only [Agg.trInstr]
        exact step_eval hok hR hS hSK hf hKs hle hg (fun _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun l hl => by
            simp only [addrs, List.mem_singleton] at hl
            subst hl
            exact view_addr hR (hg _ (.inl (by simp [Allocate.Op.uses]))) hadr)
          (fun _ hd => by cases hd; rfl) (fun hd => by cases hd) h
      · simp at hss
    | vstore k ad b =>
      simp only [Agg.succKinds, Agg.opKinds] at hss
      split at hss
      · rename_i hadr
        simp only [Option.map_some, Option.some.injEq] at hss
        subst hss
        obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
        dsimp only [Agg.trInstr]
        exact step_eval hok hR hS hSK hf hKs hle hg (fun _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun l hl => by
            simp only [addrs, List.mem_singleton] at hl
            subst hl
            exact view_addr hR (hg _ (.inl (by simp [Allocate.Op.uses]))) hadr)
          (fun _ hd => by cases hd) (fun _ => rfl) h
      · simp at hss
    | _ =>
      simp only [Agg.succKinds, Agg.opKinds, Sel.Op.dest, Option.map_some,
        Option.some.injEq] at hss
      subst hss
      obtain ⟨Ks, hKs, hle, -⟩ := hsucc _ (List.mem_singleton_self _)
      dsimp only [Agg.trInstr]
      exact step_eval hok hR hS hSK hf hKs hle hg (fun _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun l hl => by simp [addrs] at hl)
        (fun _ hd => by cases hd; rfl) (fun hd => by cases hd) h

end Run

end safecc.Compiler.AggProof
