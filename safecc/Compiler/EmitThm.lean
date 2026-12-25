-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitCall
import safecc.Compiler.FrameStart

/-!
# Pass 10, emit: the simulation

The steps of `EmitMem`, `EmitFrame`, `EmitCtl`, `EmitCopy` and `EmitCall`
make a forward simulation of the stack-pointer machine, run strictly and
seen through its device events, by the RISC-V machine running the linked
code. Only a call node stutters: the machine stays at its `jalr` while the
source moves to its call state.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config trunc)
open Emit (reg owned Linked)
open Stk (Activation)

/-! ## The machine's trace grows -/

section Grow

theorem exec_events (cfg : Config) {s s' : State} {i : Instr} (h : Rv.exec cfg s i = .ok s') :
    ∃ l, s'.events = l ++ s.events := by
  have hj : ∀ {u : State} {tg : Nat}, Rv.jumpTo u tg = .ok s' → u.events = s.events →
      ∃ l, s'.events = l ++ s.events := by
    intro u tg hj hu
    unfold Rv.jumpTo at hj
    split at hj
    · cases hj; exact ⟨[], hu⟩
    · cases hj
  cases i with
  | lui | auipc | opimm | op =>
    simp only [Rv.exec] at h
    cases h
    exact ⟨[], St.set_events _ _ _⟩
  | jal rd off =>
    exact hj h (St.set_events _ _ _)
  | jalr rd rs off =>
    exact hj h (St.set_events _ _ _)
  | branch op a b off =>
    simp only [Rv.exec] at h
    split at h
    · exact hj h rfl
    · cases h; exact ⟨[], rfl⟩
  | load op rd rs off =>
    simp only [Rv.exec] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    show ∃ l, (State.set _ _ _).events = _
    rw [St.set_events]
    unfold Rv.loadBytes
    split
    · exact ⟨[_], rfl⟩
    · exact ⟨[], rfl⟩
  | store op a b off =>
    simp only [Rv.exec] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    show ∃ l, (Rv.storeBytes _ _ _ _ _).events = _
    unfold Rv.storeBytes
    split
    · exact ⟨[_], rfl⟩
    · exact ⟨[], rfl⟩
  | ecall => cases h

theorem rv_eventsGrow (cfg : Config) : (Rv.lts cfg).EventsGrow := by
  intro s s' h
  change Rv.step cfg s = .ok s' at h
  unfold Rv.step at h
  split at h
  · cases h
  · split at h
    · obtain ⟨l, hl⟩ := exec_events cfg h
      show s.events.reverse <+: s'.events.reverse
      rw [hl, List.reverse_append]
      exact List.prefix_append _ _
    · cases h

end Grow

/-! ## The steps -/

section Steps

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

open StackProof (rpure_ok)

/-- What the proof of pass 10 assumes: the target, the context and the
code (`Hyp`), where things lie (`Lay`), the code linked with the bases of
start-up's slots `S0` as the functions' addresses, and every function
accepted by the check. -/
structure Asm (t : safecc.Target) (ctx : Ctx Stk.Graph) (c : Linked) (V : Checks)
    (B FB top : Nat)
    (S0 : List Slot) : Prop where
  hyp : Hyp t ctx c
  target : t ∈ safecc.Target.all
  lay : Lay t ctx c V B FB top
  link : ∃ CB, Emit.link t ctx (fun id => S0[id]?.map (·.base)) CB c.halt = .ok c
  good : ∀ id f, (id, f) ∈ ctx.funcs → Good t ctx B f

theorem of_strict {S : Stk.State} {M : Raw.Mem} {a' : Stk.State × Raw.Mem}
    (h : (Stk.strictLts ctx).step (S, M) = .ok a') : Stk.step ctx S M = .ok a' := by
  simp only [Stk.strictLts] at h
  split at h
  · next s' m' heq =>
    split at h
    · cases h; exact heq
    · cases h
  · cases h

/-- One step of the source: the machine follows, or stays while the source
stutters. -/
theorem sim_step (A : Asm t ctx c V B FB top S0) {S : Stk.State} {M : Raw.Mem} {s : State}
    (hab : Rel t ctx c B FB top S0 (S, M) s) {a' : Stk.State × Raw.Mem}
    (h : Stk.step ctx S M = .ok a') :
    Follows t ctx c V B FB top S0 (S, M) a' s := by
  obtain ⟨S', M'⟩ := a'
  cases S with
  | run act R stk =>
    cases hc : act.fd.body.code[act.pc]? with
    | none => simp only [Stk.step, hc] at h; cases h
    | some i =>
      cases i with
      | jump n nx => exact sim_jump A.hyp hab hc h
      | op o nx =>
        by_cases hcall : ∃ d fty f args, o = .call d fty f args
        · obtain ⟨d, fty, f, args, rfl⟩ := hcall
          have hr := sim_callNode A.hyp hab hc h
          simp only [Stk.step, hc] at h
          obtain ⟨fv, M1, -, h⟩ := StackProof.rbind_ok h
          obtain ⟨rfl, rfl⟩ := rpure_ok h
          exact .inr ⟨by simp only [measure]; omega, hr⟩
        · have hnc : FrameProof.NotCall o := by
            cases o <;> first | trivial | exact absurd ⟨_, _, _, _, rfl⟩ hcall
          exact sim_nc A.hyp A.target A.lay hab hc hnc h
      | cond u s1 s2 => exact .inl (sim_cond A.hyp hab hc h)
      | jumpTable u cs d => exact .inl (sim_jumpTable A.hyp hab hc h)
      | alloc n nx => exact sim_alloc A.hyp hab hc h
      | ret n tr => exact .inl (sim_retNode A.hyp A.lay hab hc h)
      | copy dst src n al nx => exact sim_copy A.hyp A.target A.lay hab hc h
      | ldf d off nx => exact sim_ldf A.hyp A.target A.lay hab hc h
      | stf off x nx => exact sim_stf A.hyp A.target A.lay hab hc h
      | unreachable => simp only [Stk.step, hc] at h; cases h
      | exit =>
        obtain ⟨TB, hl⟩ := A.link
        exact .inl (sim_exit A.hyp A.lay (link_halt hl) hab hc h)
  | call fty fv R stk =>
    obtain ⟨TB, hl⟩ := A.link
    exact .inl (sim_callState A.hyp A.lay hl (fun _ => rfl) A.good hab h)
  | ret R stk =>
    cases stk with
    | nil => simp only [Stk.step] at h; cases h
    | cons a stk => exact sim_resume A.hyp hab h

end Steps

/-! ## Final states and traces -/

section Final

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

open StackProof (rbind_ok rpure_ok)

theorem call_step_run {fty : safecc.C.CType} {fv : Raw.Val} {R : Raw.Regs}
    {stk : List Activation} {M M' : Raw.Mem} {S' : Stk.State}
    (h : Stk.step ctx (.call fty fv R stk) M = .ok (S', M')) :
    ∃ a R' stk', S' = .run a R' stk' := by
  simp only [Stk.step] at h
  split at h
  · obtain ⟨fd, M1, h1, h2⟩ := rbind_ok h
    split at h2
    · cases h2
    · obtain ⟨rfl, rfl⟩ := rpure_ok h2
      exact ⟨_, _, _, rfl⟩
  · cases h

/-- `int` is 32 bits, signed, on every target. -/
theorem convert_int (ht : t ∈ safecc.Target.all) (n : Int) :
    t.dataModel.convert .int n = Int.bmod n (2 ^ 32) := by
  have h : t.dataModel.isSigned .int = true ∧ t.dataModel.width .int = 32 := by
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold safecc.C.DataModel.convert
  rw [h.1, h.2]
  rfl

/-- The machine is where it halts exactly when the source returns
from `main`, and with its exit status (§5.1.2.2.3: `main`'s value, here
`a0`'s low 32 bits). -/
theorem sim_final (A : Asm t ctx c V B FB top S0) {S : Stk.State} {M : Raw.Mem} {s : State}
    (hab : Rel t ctx c B FB top S0 (S, M) s)
    (hcase : ((Stk.lts ctx).final (S, M)).isSome ∨ ∃ a', Stk.step ctx S M = .ok a') :
    (Rv.lts (cfgOf t ctx c V)).final s = (Stk.lts ctx).final (S, M) := by
  have hB : (Rv.lts (cfgOf t ctx c V)).final s =
      if s.pc = c.halt then some (Rv.exitStatus s) else none := rfl
  rw [hB]
  have hnz : c.halt < s.pc → (if s.pc = c.halt then some (Rv.exitStatus s) else none) = none :=
    fun h => by simp only [Nat.ne_of_gt h, ↓reduceIte]
  obtain ⟨hmi, hmr, hev, hss⟩ := hab
  cases S with
  | run act R stk =>
    cases hss with
    | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
    rw [hnz (by rw [hspc]; exact hp.pos _)]
    rfl
  | call fty fv R stk =>
    show _ = none
    rcases hcase with h | ⟨⟨S', M'⟩, h⟩
    · cases h
    obtain ⟨a, R', stk', rfl⟩ := call_step_run h
    obtain ⟨TB, hl⟩ := A.link
    obtain ⟨n, s', hrun, -, -, -, hss'⟩ :=
      sim_callState A.hyp A.lay hl (fun _ => rfl) A.good ⟨hmi, hmr, hev, hss⟩ h
    by_cases h0 : s.pc = c.halt
    · rw [LTS.run_final (show (Rv.lts (cfgOf t ctx c V)).final s = some (Rv.exitStatus s) by
        rw [hB]; simp only [h0, ↓reduceIte])] at hrun
      cases hrun
      cases hss' with
      | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
      have := hp.pos a.pc
      omega
    · simp only [h0, ↓reduceIte]
  | ret R stk =>
    -- the machine is where it halts: `main` has returned, or the program
    -- has ended from inside a call
    have key : RG t ctx top R s → s.pc = c.halt →
        (((Stk.lts ctx).final (.ret R [], M)).isSome ∨
          ∃ a', Stk.step ctx (.ret R []) M = .ok a') →
        (if s.pc = c.halt then some (Rv.exitStatus s) else none) =
          (Stk.lts ctx).final (.ret R [], M) := by
      intro hrg hpc hcase
      simp only [hpc, ↓reduceIte]
      have hfin : (Stk.lts ctx).final (.ret R [], M) = match R (Abi.argReg 0) with
          | .int n => some (ctx.dm.convert .int n)
          | _ => none := rfl
      rw [hfin]
      cases hR : R (Abi.argReg 0) with
      | int n =>
        have hn := hrg.bnd _ _ hR
        have hg : s.get 10 = n := by
          have := hrg.regs (Abi.argReg 0) (by decide) (by decide)
          rw [hR, bits_int hn] at this
          exact this
        show some (Rv.exitStatus s) = some _
        unfold Rv.exitStatus
        rw [hg, A.hyp.dm, convert_int A.target,
          asSigned_eq_sgn (by decide) (Nat.mod_lt _ (by decide))]
        unfold Sel.sgn
        rw [Int.natCast_emod, Int.emod_bmod]
      | agg bs =>
        rcases hcase with h | ⟨a', h⟩
        · rw [hfin, hR] at h; cases h
        · exact absurd h (by rw [show Stk.step ctx (.ret R []) M = .error (.stuck "stk: return from the program") from rfl]; nofun)
      | undef =>
        rcases hcase with h | ⟨a', h⟩
        · rw [hfin, hR] at h; cases h
        · exact absurd h (by rw [show Stk.step ctx (.ret R []) M = .error (.stuck "stk: return from the program") from rfl]; nofun)
    cases hss with
    | halt hrg hpc => exact key hrg hpc hcase
    | @ret _ _ e r q hk hfr hrg htp hpc =>
    cases stk with
    | nil =>
      cases hk
      exact key hrg hpc hcase
    | cons a stk =>
      cases hk with
      | cons hk' hg hp hpc' hcl hra hrt =>
      rw [hnz (by rw [hpc]; exact hrt.2.1)]
      rfl

end Final

/-! ## The simulation -/

section Sim

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks} {B FB top : Nat} {S0 : List Slot}

/-- The source run strictly, seen through its device events
(§5.1.2.3p6): the trace pass 10 keeps. -/
abbrev srcLts (ctx : Ctx Stk.Graph) : LTS :=
  (Stk.strictLts ctx).mapEvents (safecc.C.Interp.deviceEvents ctx.platform)

/-- The machine's trace is the source's device events. -/
theorem sim_events {a : Stk.State × Raw.Mem} {s : State}
    (hab : Rel t ctx c B FB top S0 a s) :
    (Rv.lts (cfgOf t ctx c V)).events s = (srcLts ctx).events a := by
  show s.events.reverse = safecc.C.Interp.deviceEvents ctx.platform a.2.events.reverse
  rw [hab.2.2.1]
  unfold safecc.C.Interp.deviceEvents
  rw [List.filterMap_reverse]

/-- **The forward simulation of pass 10**: the RISC-V machine running the
linked code follows the stack-pointer machine run strictly. -/
def sim (A : Asm t ctx c V B FB top S0) : FwdSim (srcLts ctx) (Rv.lts (cfgOf t ctx c V)) where
  R := Rel t ctx c B FB top S0
  measure := measure
  final := fun {a _} hab hcase => by
    obtain ⟨S, M⟩ := a
    exact sim_final A hab (hcase.imp id fun ⟨a', h⟩ => ⟨a', of_strict h⟩)
  events := sim_events
  step := fun {a _ _} hab _ h => by
    obtain ⟨S, M⟩ := a
    exact sim_step A hab (of_strict h)

/-- From related states, a safe source run is matched by the machine: it
is safe, terminates exactly when the source does, with the same exit status
and device events, and otherwise produces the same trace prefixes. -/
theorem emit_preserves (A : Asm t ctx c V B FB top S0) {a : Stk.State × Raw.Mem} {s : State}
    (hab : Rel t ctx c B FB top S0 a s) (hs : (srcLts ctx).Safe a) :
    (Rv.lts (cfgOf t ctx c V)).Safe s ∧
    (∀ v tr, (srcLts ctx).Terminates a v tr ↔ (Rv.lts (cfgOf t ctx c V)).Terminates s v tr) ∧
    ((srcLts ctx).Diverges a ↔ (Rv.lts (cfgOf t ctx c V)).Diverges s) ∧
    (∀ tr, (srcLts ctx).Observes a tr ↔ (Rv.lts (cfgOf t ctx c V)).Observes s tr) :=
  (sim A).preserves (rv_eventsGrow _) hab hs

end Sim

/-! ## Start-up -/

section Start

open safecc.C (Mem Pointer Platform Placement startProgram)

/-- Start-up records no events (§5.1.2). -/
theorem startup_events {dm : safecc.C.DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List safecc.C.Ident} {pf : Platform}
    {r : safecc.C.Startup} (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) :
    r.mem.events = [] := by
  refine StackProof.startup_inv (fun m => m.events = []) (fun _ => rfl) ?_ ?_ (fun _ h => h) h
  · intro m m' _ _ _ _ _ _ hm hal
    unfold Mem.alloc at hal
    dsimp only at hal
    split at hal
    · cases hal; exact hm
    · cases hal
  · intro m m' _ _ _ hm hst
    unfold Mem.storeBytes at hst
    simp only [bind, Except.bind] at hst
    split at hst
    · cases hst
    · split at hst
      · cases hst
      · split at hst
        · cases hst
        · cases hst; exact hm

/-- Start-up records no events, leaves no frames in use, and gives `main`'s
address. -/
theorem start_emit {B : Type} {t : safecc.Target} {prog : safecc.C.Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    m.events = [] ∧ m.frames = 0 ∧ ctx.funPtrs.lookup prog.main = some p := by
  have hfr := (FrameProof.start_platform h).2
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
  · next mp hmp =>
    cases h
    exact ⟨startup_events hsu, hfr, hmp⟩
  · cases h

theorem reg_inj {l k : Nat} (hl : l < 32) (hk : k < 32) : reg l = reg k ↔ l = k := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [reg, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hk] at this
    exact this
  · intro h; rw [h]

/-- What `funsHigh` checks: the 8 bytes from each function's address are
between the start of the code and the text. -/
theorem funsHigh_fns {ctx : Ctx Stk.Graph} {CB : Nat} (h : Emit.funsHigh ctx CB = true) :
    ∀ fp ∈ ctx.funPtrs, CB ≤ fp.2.addr ∧ fp.2.addr + 8 ≤ Emit.textBase CB ctx.funcs.length := by
  intro fp hfp
  unfold Emit.funsHigh at h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.1 h fp hfp

/-- The source's and the machine's states at start-up are related: `main`
is called with the return address where the machine stops, no frames are in use, and the registers
and memory agree. -/
theorem start_rel {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks}
    {B FB top : Nat}
    (H : Hyp t ctx c) (L : Lay t ctx c V B FB top) {prog : Stk.Program} {pf : Platform}
    {m : Mem} {p : Pointer}
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsp4 : max 4096 ctx.platform.floor ≤ Placement.sp top m.slots) :
    Rel t ctx c B FB top m.slots
      (.call safecc.C.mainType (.int p.addr)
        (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
          (.int top)).set Stk.tp (.int FB)) [],
        Stk.initMem m (Placement.sp top m.slots))
      (Emit.initState m c top FB p.addr) := by
  obtain ⟨hev, hfr, hmain⟩ := start_emit h
  have hai := (StackProof.start_stack h).1
  have hfl : m.floor = ctx.platform.floor := by
    rw [(FrameProof.start_platform h).1]; exact FrameProof.start_floor h
  have hsp : Placement.sp top m.slots ≤ top :=
    Nat.le_trans (StackProof.low_le_init _ _) (Nat.div_mul_le_self top 16)
  have hb := L.buf
  have hf := L.fit
  have hp := H.funs _ _ hmain
  refine ⟨⟨rfl, fun _ _ hs hf => hai.objs hs hf, hsp, ?_, hfl ▸ hai.low, hsp4, by omega, hfl⟩,
    fun y hy => ?_, ?_, ?_⟩
  · show m.frames ≤ _
    rw [hfr]; exact Nat.zero_le _
  · have hr := L.code y (by unfold room at *; omega)
    unfold Linked.rom at hr
    show Rv.loadCode c.code _ y = _
    unfold Rv.loadCode
    cases hc : c.code (y / 4 * 4) with
    | none => rfl
    | some i => rw [hc] at hr; cases hr
  · show [] = safecc.C.Interp.deviceEvents ctx.platform m.events
    rw [hev]; rfl
  · refine SS.call (e := FB) (r := c.halt) (q := 0) .nil (by show m.frames = 0; exact hfr)
      ⟨?_, ?_, ?_, ?_⟩ ?_ (.inl ⟨rfl, rfl, (bits_int hp).symm, ?_⟩)
    · intro l hl ho
      have h0 : l ≠ 0 := by rintro rfl; cases ho
      have hr0 : reg l ≠ 0 := fun e => h0 ((reg_inj hl (by decide)).1 e)
      show (if reg l = 0 then 0 else _) = _
      rw [ite_eq_right_iff.mpr (fun e => absurd e hr0)]
      have e : ∀ k, k < 32 → (reg l = reg k) = (l = k) := fun k hk => propext (reg_inj hl hk)
      show (if reg l = reg Stk.sp then Placement.sp top m.slots else if reg l = reg Stk.gp then top
        else if reg l = reg Stk.tp then FB else if reg l = Emit.ra then c.halt else 0) = _
      simp only [e Stk.sp (by decide), e Stk.gp (by decide), e Stk.tp (by decide),
        eq_false (reg_ne_ra hl ho), ↓reduceIte]
      rcases (by unfold Stk.sp Stk.gp Stk.tp; omega :
          l = Stk.sp ∨ l = Stk.gp ∨ l = Stk.tp ∨ (l ≠ Stk.sp ∧ l ≠ Stk.gp ∧ l ≠ Stk.tp)) with
        rfl | rfl | rfl | ⟨a, b, d⟩
      · show _ = (Raw.Val.int (Placement.sp top m.slots)).bits t.xlen
        rw [bits_int (by omega)]; rfl
      · show _ = (Raw.Val.int top).bits t.xlen
        rw [bits_int (by omega)]; rfl
      · show _ = (Raw.Val.int FB).bits t.xlen
        rw [bits_int (by omega)]; rfl
      · simp only [Raw.Regs.set, a, b, d, ↓reduceIte]
        rfl
    · intro l n hn
      simp only [Raw.Regs.set, Raw.Regs.init] at hn
      split at hn
      · cases hn; omega
      split at hn
      · cases hn; omega
      split at hn
      · cases hn; omega
      cases hn
    · rfl
    · intro q hq
      have e : q = Placement.sp top m.slots := by
        simpa [Raw.Regs.set, Stk.sp, Stk.gp, Stk.tp] using hq.symm
      omega
    · rfl
    · rfl

end Start

/-! ## The theorem -/

section Correct

open safecc.C (Mem Pointer Platform Placement startProgram)

/-- What `linkProgram` did: the check passed, start-up succeeded, and the
code linked with the slots' bases as the functions' addresses; the stack
pointer starts above the first page and at or above the platform's floor. -/
theorem linkProgram_ok {t : safecc.Target} {prog : Stk.Program} {top B CB : Nat} {pf : Platform}
    {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked} {H : Nat}
    (h : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) :
    Emit.check t prog B pf.frame = .ok () ∧
    startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p) ∧
    Emit.funsHigh ctx CB = true ∧
    Emit.link t ctx (fun id => m.slots[id]?.map (·.base)) CB H = .ok c ∧
    max 4096 pf.floor ≤ Placement.sp top m.slots ∧ H % 4 = 0 ∧ H < max 4096 pf.floor := by
  unfold Emit.linkProgram at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next hc =>
  split at h
  · next r hr =>
    obtain ⟨ctx', m', p'⟩ := r
    cases hf : Emit.funsHigh ctx' CB with
    | false => simp only [hf, Bool.not_false, ↓reduceIte, reduceCtorEq] at h
    | true =>
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hs4 : Placement.sp top m'.slots < max 4096 pf.floor
      · simp only [hs4, ↓reduceIte] at h
        cases h
      simp only [hs4, ↓reduceIte] at h
      by_cases hH : (H % 4 != 0 || decide (max 4096 pf.floor ≤ H)) = true
      · simp only [hH, ↓reduceIte] at h
        cases h
      simp only [hH, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not,
        Nat.not_le] at hH
      cases hc' : Emit.link t ctx' (fun id => m'.slots[id]?.map (·.base)) CB H with
      | error e => simp only [hc', reduceCtorEq] at h
      | ok c' =>
        simp only [hc', Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hc, hr, hf, hc', by omega, hH.1, hH.2⟩
  · cases h


/-- The linked code stops where `linkProgram` was told `main` returns to. -/
theorem linkProgram_halt {t : safecc.Target} {prog : Stk.Program} {top B CB : Nat} {pf : Platform}
    {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked} {H : Nat}
    (h : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) : c.halt = H := by
  obtain ⟨-, -, -, hlink, -⟩ := linkProgram_ok h
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := link_eq hlink
  rfl

/-- `main`'s address is where the code starts or above, and its trampoline
ends at or below the text, in the address space. The platform's memory
starts below the top of the objects. -/
theorem main_addr {t : safecc.Target} {prog : Stk.Program} {top B CB : Nat} {pf : Platform}
    {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked} {H : Nat}
    (h : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) :
    CB ≤ p.addr ∧ p.addr + 8 ≤ c.TB ∧ c.TB < 2 ^ t.xlen ∧ max 4096 pf.floor ≤ top := by
  obtain ⟨-, hst, hfc, hlink, hsp4, -, -⟩ := linkProgram_ok h
  obtain ⟨-, -, hmain⟩ := start_emit hst
  obtain ⟨h1, h2⟩ := funsHigh_fns hfc (_, p) (RegSim.mem_of_lookup hmain)
  have hsp : Placement.sp top m.slots ≤ top :=
    Nat.le_trans (StackProof.low_le_init _ _) (Nat.div_mul_le_self top 16)
  have hx : c.TB < 2 ^ t.xlen := by
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, hx, _⟩ := link_eq hlink
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hx
  refine ⟨h1, ?_, hx, by omega⟩
  rw [(link_bases hlink).2.1]
  exact h2

/-- Where the code of a linked program starts, `CB`, and where its text
does: above the trampolines, which are at the functions' addresses. -/
theorem linkProgram_bases {t : safecc.Target} {prog : Stk.Program} {top B CB : Nat} {pf : Platform}
    {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked} {H : Nat}
    (h : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) :
    c.CB = CB ∧ c.TB = Emit.textBase CB ctx.funcs.length ∧ CB ≤ c.TB := by
  obtain ⟨-, -, -, hlink, -, -, -⟩ := linkProgram_ok h
  exact link_bases hlink

/-- Where the code of a linked program lies: every word of it, a
trampoline or in the text, is at or above `CB` and ends at or below the
end of the text. -/
theorem linkProgram_rom {t : safecc.Target} {prog : Stk.Program} {top B CB : Nat} {pf : Platform}
    {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked} {H : Nat}
    (h : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) {a : Nat}
    (ha : a % 4 = 0) (hr : c.rom a = true) :
    CB ≤ a ∧ a + 4 ≤ c.TB + 4 * c.text.length := by
  obtain ⟨-, -, -, hlink, -, -, -⟩ := linkProgram_ok h
  refine ⟨link_rom hlink hr, ?_⟩
  have h4 : c.TB % 4 = 0 := by
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, _, h4, _⟩ := link_eq hlink; exact h4
  unfold Linked.rom Linked.code at hr
  rw [show a / 4 * 4 = a by omega] at hr
  split at hr
  · split at hr
    · have hlen : (a - c.TB) / 4 < c.text.length := by
        cases e : c.text[(a - c.TB) / 4]? with
        | none => rw [e] at hr; cases hr
        | some i => exact (List.getElem?_eq_some_iff.1 e).1
      omega
    · cases hr
  · omega

/-- The check accepts every function of the program (§6.9.1). -/
theorem check_ok {t : safecc.Target} {prog : Stk.Program} {B : Nat} {fr : safecc.C.Ident → Nat}
    (h : Emit.check t prog B fr = .ok ()) :
    ∀ f ∈ prog.funs, Emit.funOk t.xlen t.dataModel B (fr f.name) f.body = true := by
  intro f hf
  unfold Emit.check at h
  split at h
  · cases h
  next hn =>
  have := List.find?_eq_none.1 hn f hf
  simpa using this

/-- **Pass 10 is correct** on the supported targets, when `linkProgram`
succeeds (the check accepts every function, start-up succeeds and the code
links), with the buffers' first `B` bytes below `FB`, the frames and the
return addresses above `FB` in the address space, and every device above
them or below the memory; the machine has memory from the end of the first page, or from the
platform's floor if that is higher, to the end of
the return addresses (no address there is vacant, `V`), and faults when a
load or store reaches a vacant address outside the devices. With `τ` it
also faults when the address of a load or store is no multiple of its width;
the objects then end, and the frames start, at multiples of 16, and the room
for frames is one. From `main`'s
call on the stack-pointer machine, run strictly and
seen through its device events (§5.1.2.3p6), and the machine at `main`'s
address (`Emit.initState`): if the source does not fail, then neither does
the machine; it halts where `main` returns to (`H`, by default 0) exactly
when the source terminates, with the same exit status (§5.1.2.2.3) and
trace, and otherwise produces the same trace prefixes. -/
theorem emit_correct {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {τ : Bool} {H : Nat} (ht : t ∈ safecc.Target.all)
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (hsafe : (srcLts ctx).Safe (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))) :
    let s0 : Stk.State × Raw.Mem := (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    let r0 := Emit.initState m c top FB p.addr
    (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).Safe r0 ∧
    (∀ v tr, (srcLts ctx).Terminates s0 v tr ↔ (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).Terminates r0 v tr) ∧
    ((srcLts ctx).Diverges s0 ↔ (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).Diverges r0) ∧
    (∀ tr, (srcLts ctx).Observes s0 tr ↔ (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).Observes r0 tr) := by
  obtain ⟨hck, hst, hfc, hlink, hsp4, hH4, hHlt⟩ := linkProgram_ok hl
  have hCB : c.CB = CB := (link_bases hlink).1
  have hH : c.halt = H := by obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := link_eq hlink; rfl
  obtain ⟨-, -, hmem, hdm, -⟩ := StackProof.start_stack hst
  obtain ⟨-, -, -, hsb, -⟩ := SelStart.start_sel hst
  have hpl := (FrameProof.start_platform hst).1
  have hok := (SelSim.dmok_all t ht).ptr
  have H : Hyp t ctx c := by
    refine ⟨fun _ _ hc => link_valid hlink hc, ?_, ?_, ?_, hdm, fun x q hq => ?_,
      fun f q hq => ?_⟩
    · show 8 * ctx.dm.sizeofPointer = t.xlen
      rw [hdm]; exact hok
    · simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    · exact hok
    · exact hsb.addrs (x, q) (List.mem_append_left _ (RegSim.mem_of_lookup hq))
    · exact hsb.addrs (f, q) (List.mem_append_right _ (RegSim.mem_of_lookup hq))
  have L : Lay t ctx c ⟨V, τ⟩ B FB top := by
    refine ⟨hbuf, ?_, ?_, ?_, fun y hy => ?_, fun a h1 h2 => ?_, by rw [hH, hpl]; exact ⟨hH4, hHlt⟩,
      fun h => ?_⟩
    rotate_right
    · show _ ∧ _ ∧ ctx.platform.frameRoom % 16 = 0
      rw [hpl]; exact hal h
    rotate_right
    · have h1' : max 4096 ctx.platform.floor ≤ a := h1
      have h2' : a < FB + 2 * ctx.platform.frameRoom := h2
      rw [hpl] at h1' h2'
      exact hram a h1' h2'
    · show FB + 2 * ctx.platform.frameRoom < _
      rw [hpl]; exact hfit
    · intro d hd
      show FB + 2 * ctx.platform.frameRoom ≤ _ ∨ _ ≤ max 4096 ctx.platform.floor
      rw [hpl] at hd ⊢; exact hdev d hd
    · show FB + 2 * ctx.platform.frameRoom ≤ _
      rw [hpl, hCB]; exact htb
    · have hy : y < FB + 2 * ctx.platform.frameRoom := hy
      rw [hpl] at hy
      cases h : c.rom y with
      | false => rfl
      | true => have := link_rom hlink h; have htb' : FB + 2 * pf.frameRoom ≤ CB := htb; exact absurd hy (by show ¬ y < FB + 2 * pf.frameRoom; omega)
  have A : Asm t ctx c ⟨V, τ⟩ B FB top m.slots := by
    refine ⟨H, ht, L, ⟨CB, by rw [hH]; exact hlink⟩, fun id f hf => ?_⟩
    have := check_ok hck f (hmem (id, f) hf)
    show Emit.funOk _ _ _ (ctx.platform.frame f.name) _ = true
    rw [hpl]; exact this
  exact emit_preserves A (start_rel H L hst (by rw [hpl]; exact hsp4)) hsafe

/-- The machine of linked code has the code as its read-only bytes, at
multiples of 4. -/
theorem image_cfgOf {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Checks}
    {base : Nat → Option Nat} {CB H : Nat} (ht : t ∈ safecc.Target.all)
    (hlink : Emit.link t ctx base CB H = .ok c) : Rv.Image (cfgOf t ctx c V) where
  xlen := by
    show t.xlen = 32 ∨ t.xlen = 64
    simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  aligned := fun _ _ hc => link_aligned hlink hc
  valid := fun _ _ hc => link_valid hlink hc
  rom := fun _ => rfl

/-- **Pass 10, on the machine that fetches its instructions from memory**
(`Rv.flts`): under the hypotheses of `emit_correct`, with the code loaded
in memory at start-up and read-only, the same holds. In particular the
machine never loads from or stores to a vacant address: every access of
the compiled program outside the devices lies from the end of the first
page to the end of the return addresses. -/
theorem emit_correct_fetch {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {H : Nat} (ht : t ∈ safecc.Target.all)
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hsafe : (srcLts ctx).Safe (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))) :
    let s0 : Stk.State × Raw.Mem := (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    let r0 := Emit.initState m c top FB p.addr
    (Rv.flts (c.cfg t ctx V)).Safe r0 ∧
    (∀ v tr, (srcLts ctx).Terminates s0 v tr ↔ (Rv.flts (c.cfg t ctx V)).Terminates r0 v tr) ∧
    ((srcLts ctx).Diverges s0 ↔ (Rv.flts (c.cfg t ctx V)).Diverges r0) ∧
    (∀ tr, (srcLts ctx).Observes s0 tr ↔ (Rv.flts (c.cfg t ctx V)).Observes r0 tr) := by
  intro s0 r0
  obtain ⟨hs, hte, hd, ho⟩ := emit_correct (τ := false) ht hl hbuf hfit hdev htb hram (fun h => by cases h) hsafe
  obtain ⟨-, -, -, hlink, -, -, -⟩ := linkProgram_ok hl
  have hI : Rv.Image (cfgOf t ctx c ⟨V, false⟩) := image_cfgOf ht hlink
  have hL : Rv.Loaded (cfgOf t ctx c ⟨V, false⟩) r0 :=
    Rv.loaded_loadCode (fun _ _ hc => link_aligned hlink hc) rfl
  exact ⟨(Rv.fetch_safe hI hL).2 hs, fun v tr => (hte v tr).trans (Rv.fetch_terminates hI hL).symm,
    hd.trans (Rv.fetch_diverges hI hL).symm, fun tr => (ho tr).trans (Rv.fetch_observes hI hL).symm⟩

end Correct

end safecc.Compiler.EmitProof
