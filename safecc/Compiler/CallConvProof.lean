-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.CallConvSim
import safecc.Compiler.SelStart

/-!
# Pass 6: the simulation proof

A forward simulation of the location machine (`safecc.Compiler.Loc`) by
the calling-convention machine (`safecc.Compiler.Abi`) for programs that
`CallConv.trProg` accepts (`docs/planning/04-compiler.md`, pass 6). Every
step of the location machine is matched by one or more steps of the
calling-convention machine: an instruction other than a call or a return by
itself, a call by the moves that put its arguments in place and the call, a
return by the restores and the return, the start of a function by the
saves and the words for registers read before they are written, and the return to a caller by the move of the result.

The matching relation keeps memory, scopes, environments and program
counters equal. A location of the location machine holds the same value as
in the calling-convention machine, or no value at all (`LD`): the
location machine forgets the caller-saved registers at a return, and never
writes the save and staging slots. Each activation also remembers the
registers `E` its caller had: the save slots hold the saved ones, and the
callee-saved registers the function does not mention still hold theirs.
A frame waiting for a call needs only the slots and the registers a call
keeps, and those registers are what the callee gives back.
-/

namespace safecc.Compiler.CallConvProof

open safecc.C (CType Value Pointer Env Ctx Act Mem Fun mainType startProgram Platform)
open safecc.C.Interp
open Sel (Val Regs Op Instr Graph)
open CallConv
open Kit (mapFun mapCtx bind_ok bind_ok_of pure_ok)
open SelCorrect (stuck_ok lookupFun_mem)

/-- The context of the translated program. -/
abbrev tctx (ctx : Ctx Graph) : Ctx Graph := mapCtx trBody ctx

/-- The translated activation, with the slots `S`. -/
def bact (a : Sel.Activation) (S : Regs) : Abi.Activation :=
  { fd := mapFun trBody a.fd, params := a.params, pc := a.pc, env := a.env, scopes := a.scopes,
    slots := S }

/-- The invariant of a running activation of the function with body `g`:
its locations `r` in the location machine, `V` in the calling-convention
machine, and the registers `E` at its entry. -/
structure Inv (g : Graph) (r V E : Regs) : Prop where
  ok : bodyOk g = true
  ld : ∀ l : Nat, LD (r l) (V l)
  fresh : ∀ l : Nat, slotBase g ≤ l → r l = .undef
  save : ∀ j (hj : j < (saved g).length), V (saveSlot g j) = E (saved g)[j]
  keep : ∀ s : Nat, s < 32 → Loc.callerSaved s = false → s ∉ saved g → V s = E s

/-- The invariant of an activation waiting for a call to return: as `Inv`,
but only for the locations a call keeps. -/
structure FInv (g : Graph) (r V E : Regs) : Prop where
  ok : bodyOk g = true
  ld : ∀ l : Nat, (l < 32 → Loc.callerSaved l = false) → LD (r l) (V l)
  fresh : ∀ l : Nat, slotBase g ≤ l → r l = .undef
  save : ∀ j (hj : j < (saved g).length), V (saveSlot g j) = E (saved g)[j]
  keep : ∀ s : Nat, s < 32 → Loc.callerSaved s = false → s ∉ saved g → V s = E s

/-- Matching call stacks, below an activation whose registers are `C` when
it returns. -/
inductive RS : Regs → Sel.Stack → List Abi.Activation → Prop
  | nil (C : Regs) : RS C [] []
  | cons {C E S : Regs} {f : Sel.Frame} {p : Nat} {stk : Sel.Stack} {bstk : List Abi.Activation}
      (hp : (trBody f.act.fd.body).code[p]? = some (.op (.mv f.d (Abi.argReg 0)) f.act.pc))
      (hd : Mentions f.act.fd.body f.d)
      (inv : FInv f.act.fd.body f.act.regs (Abi.view C S) E)
      (tail : RS E stk bstk) :
      RS C (f :: stk) ({ bact f.act S with pc := p } :: bstk)

/-- Matching machine states. -/
inductive MS : Sel.State → Abi.State → Prop
  | run {a : Sel.Activation} {S R E : Regs} {stk : Sel.Stack} {bstk : List Abi.Activation}
      (inv : Inv a.fd.body a.regs (Abi.view R S) E) (hst : RS E stk bstk) :
      MS (.run a stk) (.run (bact a S) R bstk)
  | call {fty : CType} {fv fv' : Val} {vs : List Val} {R : Regs} {stk : Sel.Stack}
      {bstk : List Abi.Activation} (hf : LD fv fv') (hlen : vs.length ≤ 8)
      (hargs : ∀ i (hi : i < vs.length), LD vs[i] (R (Abi.argReg i))) (hst : RS R stk bstk) :
      MS (.call fty fv vs stk) (.call fty fv' R bstk)
  | ret {v : Val} {R : Regs} {stk : Sel.Stack} {bstk : List Abi.Activation}
      (hv : R (Abi.argReg 0) = v) (hst : RS R stk bstk) :
      MS (.ret v stk) (.ret R bstk)

/-- Every function of the context can be translated. -/
def CtxOK (ctx : Ctx Graph) : Prop :=
  ∀ fd ∈ ctx.funcs.map (·.2), bodyOk fd.body = true

/-! ## The invariants -/

theorem callerSaved_ge {l : Nat} (h : 32 ≤ l) : Loc.callerSaved l = false := by
  cases hc : Loc.callerSaved l
  · rfl
  · simp [Loc.callerSaved] at hc
    rcases hc with ((h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega

theorem lt_32_of_callerSaved {l : Nat} (h : Loc.callerSaved l = true) : l < 32 :=
  Nat.lt_of_not_le fun h' => by rw [callerSaved_ge h'] at h; cases h

/-- A location the function mentions, other than one a call keeps, is no
location of `saved`, and lies below the slots. -/
theorem keep_ne {g : Graph} (hok : bodyOk g = true) {d s : Nat} (hd : Mentions g d)
    (hs : s < 32) (hc : Loc.callerSaved s = false) (hns : s ∉ saved g) : s ≠ d := by
  rintro rfl
  exact hns (mem_saved hok hd hs hc)

theorem FInv.congr {g : Graph} {r V V' E : Regs} (h : FInv g r V E)
    (he : ∀ l : Nat, (l < 32 → Loc.callerSaved l = false) → V' l = V l) : FInv g r V' E where
  ok := h.ok
  ld := fun l hl => by rw [he l hl]; exact h.ld l hl
  fresh := h.fresh
  save := fun j hj => by
    rw [he (saveSlot g j) fun h' =>
      absurd h' (Nat.not_lt.2 (Nat.le_trans (le_slotBase g) (Nat.le_add_right _ _)))]
    exact h.save j hj
  keep := fun s hs hc hns => by rw [he s fun _ => hc]; exact h.keep s hs hc hns

theorem RS.congr {C C' : Regs} {stk : Sel.Stack} {bstk : List Abi.Activation} (h : RS C stk bstk)
    (he : ∀ s : Nat, s < 32 → Loc.callerSaved s = false → C' s = C s) : RS C' stk bstk := by
  cases h with
  | nil => exact .nil C'
  | cons hp hd inv tail =>
    refine .cons hp hd (inv.congr fun l hl => ?_) tail
    by_cases h32 : l < 32
    · rw [view_lt h32, view_lt h32]; exact he l h32 (hl h32)
    · rw [view_ge (Nat.le_of_not_lt h32), view_ge (Nat.le_of_not_lt h32)]

/-- A move or an operation writes a location the function mentions. -/
theorem Inv.write {g : Graph} {r V E : Regs} (h : Inv g r V E) {d : Nat} (hd : Mentions g d)
    {x y : Val} (hxy : LD x y) : Inv g (r.set d x) (fun l : Nat => if l = d then y else V l) E where
  ok := h.ok
  ld := fun l => by
    by_cases e : l = d
    · subst e; simp only [Sel.Regs.set, ↓reduceIte]; exact hxy
    · simp only [Sel.Regs.set, e, ↓reduceIte]; exact h.ld l
  fresh := fun l hl => by
    have := lt_slotBase hd
    simp only [Sel.Regs.set, show l ≠ d by omega, ite_false]
    exact h.fresh l hl
  save := fun j hj => by
    have := lt_slotBase hd
    simp only [show saveSlot g j ≠ d by simp only [saveSlot]; omega, ↓reduceIte]
    exact h.save j hj
  keep := fun s hs hc hns => by
    simp only [keep_ne h.ok hd hs hc hns, ↓reduceIte]
    exact h.keep s hs hc hns

theorem Inv.setDest {g : Graph} {r R S E : Regs} (h : Inv g r (Abi.view R S) E)
    {dst : Option Nat} (hd : ∀ d, dst = some d → Mentions g d) {v v' : Option Val}
    (hv : LDo v v') :
    Inv g (Sel.setDest r dst v) (Abi.view (Abi.setDest R S dst v').1 (Abi.setDest R S dst v').2)
      E := by
  cases dst with
  | none => exact h
  | some d =>
    cases v <;> cases v' <;> simp only [LDo] at hv
    · exact h
    · rename_i x y
      have := h.write (hd d rfl) hv
      simp only [Sel.setDest, Abi.setDest]
      have e : Abi.view (Abi.write R S d y).1 (Abi.write R S d y).2 =
          fun l : Nat => if l = d then y else Abi.view R S l := funext (view_write R S d y)
      rw [e]
      exact this

theorem Inv.finv {g : Graph} {r V E : Regs} (h : Inv g r V E) : FInv g r V E :=
  ⟨h.ok, fun l _ => h.ld l, h.fresh, h.save, h.keep⟩

/-- The invariant of a caller at a call: the moves of the call write only
the staging slots and the argument registers. -/
theorem Inv.finv_below {g : Graph} {r V V' E : Regs} (h : Inv g r V E)
    (he : ∀ l : Nat, (l < 32 → Loc.callerSaved l = false) → l < slotBase g + 12 → V' l = V l) :
    FInv g r V' E where
  ok := h.ok
  ld := fun l hl => by
    by_cases hb : l < slotBase g
    · rw [he l hl (by omega)]; exact h.ld l
    · rw [h.fresh l (by omega)]; exact LD.undef _
  fresh := h.fresh
  save := fun j hj => by
    have := saved_length g
    have h32 := le_slotBase g
    rw [he (saveSlot g j) (fun h' => by simp only [saveSlot] at h'; omega)
      (by simp only [saveSlot]; omega)]
    exact h.save j hj
  keep := fun s hs hc hns => by
    have h32 := le_slotBase g
    rw [he s (fun _ => hc) (by omega)]
    exact h.keep s hs hc hns

/-! ## Steps -/

@[simp] theorem bact_slots (a : Sel.Activation) (S : Regs) : (bact a S).slots = S := rfl

section Steps
variable (ctx : Ctx Graph)

theorem step_callop {a : Abi.Activation} {R : Regs} {bstk : List Abi.Activation} {d : Nat}
    {fty : CType} {f : Flat.Callee} {args : List Nat} {p : Nat} {m m1 : Mem} {fv : Sel.Val}
    (hh : a.fd.body.code[a.pc]? = some (.op (.call d fty f args) p))
    (hf : Sel.callee ctx (Abi.view R a.slots) f m = .ok (fv, m1)) :
    Abi.step ctx (.run a R bstk) m = .ok (.call fty fv R ({ a with pc := p } :: bstk), m1) := by
  simp only [Abi.step, hh]
  exact bind_ok_of hf rfl

theorem step_retop {a : Abi.Activation} {R : Regs} {bstk : List Abi.Activation}
    {t : Option Nat} (hh : a.fd.body.code[a.pc]? = some (.ret t)) (m : Mem) :
    Abi.step ctx (.run a R bstk) m = (do
      let _ ← Cfg.closeScopes a.scopes.length a.env a.scopes
      let v ← leaveFun ctx a.fd a.params
        (.ret (t.map fun t => Sel.toValue ctx.dm a.fd.ret (Abi.view R a.slots t)))
      pure (Abi.State.ret (R.set (Abi.argReg 0) (Sel.ofValue (Sel.xlen ctx) v)) bstk)) m := by
  simp only [Abi.step, hh]

/-- The moves before a return: the returned location to `a0`. -/
def retMs (t : Option Nat) : List (Nat × Nat) := t.toList.map fun u => (Abi.argReg 0, u)

theorem argReg0_notSaved (g : Graph) : Abi.argReg 0 ∉ saved g := fun h => by
  have := (saved_spec h).2
  rw [show Abi.argReg 0 = 10 from rfl] at this
  cases this

theorem step_run {a : Sel.Activation} {S R E : Regs} {stk : Sel.Stack}
    {bstk : List Abi.Activation} (inv : Inv a.fd.body a.regs (Abi.view R S) E)
    (hst : RS E stk bstk) {m m' : Mem} {s' : Sel.State}
    (hs : Loc.step ctx (.run a stk) m = .ok (s', m')) :
    ∃ t', Plus (tctx ctx) (.run (bact a S) R bstk, m) (t', m') ∧ MS s' t' := by
  have hs : Sel.step ctx (.run a stk) m = .ok (s', m') := hs
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
  | some i =>
  obtain ⟨next, hn, hx⟩ := trBody_node a.fd.body hi
  have hmen : ∀ l ∈ Allocate.Instr.temps i, Mentions a.fd.body l := fun l hl => mentions_temp hi hl
  cases i with
  | jump k s =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have hc : (bact a S).fd.body.code[(bact a S).pc]? = some (.jump k s) := hn
    refine ⟨.run (bact { a with pc := s, env := r.1, scopes := r.2 } S) R bstk,
      plus_step _ rfl ?_ (star_refl _ _), .run inv hst⟩
    simp only [Abi.step, hc]
    exact bind_ok_of h1 rfl
  | cond t s1 s2 =>
    simp only [Sel.step, hi] at hs
    split at hs
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have ht : Abi.view R S t = a.regs t := (inv.ld t).isWord hw
      have hc : (bact a S).fd.body.code[(bact a S).pc]? = some (.cond t s1 s2) := hn
      refine ⟨.run (bact { a with pc := if (a.regs t).bits (Sel.xlen ctx) != 0 then s1 else s2 } S)
        R bstk, plus_step _ rfl ?_ (star_refl _ _), .run inv hst⟩
      have hS : (bact a S).slots = S := rfl
      simp only [Abi.step, hc, hS, ht, hw, ↓reduceIte]
      rfl
    · exact (stuck_ok hs).elim
  | jumpTable t cases dflt =>
    simp only [Sel.step, hi] at hs
    split at hs
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have ht : Abi.view R S t = a.regs t := (inv.ld t).isWord hw
      have hc : (bact a S).fd.body.code[(bact a S).pc]? = some (.jumpTable t cases dflt) := hn
      refine ⟨.run (bact { a with pc := (cases.lookup ((a.regs t).bits (Sel.xlen ctx))).getD dflt }
        S) R bstk, plus_step _ rfl ?_ (star_refl _ _), .run inv hst⟩
      have hS : (bact a S).slots = S := rfl
      simp only [Abi.step, hc, hS, ht, hw, ↓reduceIte]
      rfl
    · exact (stuck_ok hs).elim
  | enter decls s =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have hc : (bact a S).fd.body.code[(bact a S).pc]? = some (.enter decls s) := hn
    refine ⟨.run (bact { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes } S) R bstk,
      plus_step _ rfl ?_ (star_refl _ _), .run inv hst⟩
    simp only [Abi.step, hc]
    exact bind_ok_of h1 rfl
  | uninit x ty s =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have hc : (bact a S).fd.body.code[(bact a S).pc]? = some (.uninit x ty s) := hn
    refine ⟨.run (bact { a with pc := s } S) R bstk, plus_step _ rfl ?_ (star_refl _ _),
      .run inv hst⟩
    simp only [Abi.step, hc]
    exact bind_ok_of h1 rfl
  | unreachable => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
  | exit t =>
    cases hw : a.regs t with
    | int n =>
      simp only [Sel.step, hi, hw] at hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have ht : Abi.view R S t = .int n :=
        ((inv.ld t).resolve_left (by rw [hw]; nofun)).symm.trans hw
      obtain ⟨e, hch, he⟩ : ∃ e, Chain (trBody a.fd.body).code a.pc
          ([(Abi.argReg 0, t)].map mvOp) e ∧
          (trBody a.fd.body).code[e]? = some (.exit (Abi.argReg 0)) :=
        layout_chain [.mv (Abi.argReg 0) t] (.exit (Abi.argReg 0)) next a.pc hn hx
      let W := execMv [(Abi.argReg 0, t)] (R, S)
      have hstar := chain_mv (tctx ctx) _ (bact a S) R bstk m e hch
      let A : Abi.Activation := { bact a S with pc := e, slots := W.2 }
      have hW : Abi.view W.1 W.2 (Abi.argReg 0) = .int n := by
        show Abi.view (Abi.write R S (Abi.argReg 0) (Abi.view R S t)).1
          (Abi.write R S (Abi.argReg 0) (Abi.view R S t)).2 (Abi.argReg 0) = _
        rw [view_write]
        simp only [↓reduceIte]
        exact ht
      have hstep : Abi.step (tctx ctx) (.run A W.1 bstk) m =
          .ok (.ret (W.1.set (Abi.argReg 0) (.int n)) [], m) := by
        have hA : A.fd.body.code[A.pc]? = some (.exit (Abi.argReg 0)) := he
        have hAs : Abi.view W.1 A.slots (Abi.argReg 0) = .int n := hW
        simp only [Abi.step, hA, hAs]
        rfl
      exact ⟨_, star_plus _ hstar (plus_step _ rfl hstep (star_refl _ _)),
        .ret (by simp [Sel.Regs.set]) (.nil _)⟩
    | _ => simp only [Sel.step, hi, hw] at hs; exact (stuck_ok hs).elim
  | ret t =>
    simp only [Sel.step, hi] at hs
    obtain ⟨c, m1, h1, h⟩ := bind_ok hs
    obtain ⟨v, m2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    let g := a.fd.body
    have hlay : ∃ e, Chain (trBody g).code a.pc ((retMs t ++ restoreMs g).map mvOp) e ∧
        (trBody g).code[e]? = some (.ret (t.map fun _ => Abi.argReg 0)) := by
      cases t with
      | some u =>
        have := layout_chain (.mv (Abi.argReg 0) u :: restoreOps g) (.ret (some (Abi.argReg 0)))
          next a.pc hn hx
        simpa [retMs, restoreOps_eq, mvOp] using this
      | none =>
        have := layout_chain (restoreOps g) (.ret none) next a.pc hn hx
        simpa [retMs, restoreOps_eq] using this
    obtain ⟨e, hch, he⟩ := hlay
    let W := execMv (retMs t ++ restoreMs g) (R, S)
    have hstar := chain_mv (tctx ctx) _ (bact a S) R bstk m e hch
    let A : Abi.Activation := { bact a S with pc := e, slots := W.2 }
    have hW : ∀ l, Abi.view W.1 W.2 l = vw (execMv (restoreMs g) (execMv (retMs t) (R, S))) l :=
      fun l => by
        show vw W l = _
        simp only [W, execMv_append]
    have hpre : ∀ l, l ≠ Abi.argReg 0 → vw (execMv (retMs t) (R, S)) l = Abi.view R S l := by
      intro l hl
      refine execMv_other _ _ l fun q hq e => hl ?_
      cases t <;> simp [retMs] at hq
      rw [← e, hq]
    -- the returned value is defined, so it is the same in both machines
    have hval : (t.map fun _ => Abi.argReg 0).map
        (fun t => Sel.toValue ctx.dm a.fd.ret (Abi.view W.1 W.2 t)) =
        t.map fun t => Sel.toValue ctx.dm a.fd.ret (a.regs t) := by
      cases t with
      | none => rfl
      | some u =>
        have hu : a.regs u ≠ .undef := fun hu => by
          rw [Option.map_some, hu, toValue_undef] at h2
          exact leaveFun_missing h2
        have : Abi.view W.1 W.2 (Abi.argReg 0) = Abi.view R S u := by
          rw [hW, restore_other _ _ (argReg0_notSaved g)]
          simp only [retMs, Option.toList_some, List.map_cons, List.map_nil, execMv_cons,
            execMv_nil]
          rfl
        simp only [Option.map_some, this, (inv.ld u).eq hu]
    have hstep : Abi.step (tctx ctx) (.run A W.1 bstk) m =
        .ok (.ret (W.1.set (Abi.argReg 0) (Sel.ofValue (Sel.xlen ctx) v)) bstk, m2) := by
      rw [step_retop (tctx ctx) (a := A) he]
      refine bind_ok_of h1 (bind_ok_of ?_ rfl)
      show leaveFun (tctx ctx) (mapFun trBody a.fd) a.params
        (.ret ((t.map fun _ => Abi.argReg 0).map
          fun t => Sel.toValue ctx.dm a.fd.ret (Abi.view W.1 W.2 t))) m1 = _
      rw [hval, Kit.leaveFun_map]
      exact h2
    refine ⟨_, star_plus _ hstar (plus_step _ rfl hstep (star_refl _ _)), .ret ?_ ?_⟩
    · simp [Sel.Regs.set]
    · refine hst.congr fun s hs hc => ?_
      have hs0 : s ≠ Abi.argReg 0 := fun e => by
        subst e
        rw [show Abi.argReg 0 = 10 from rfl] at hc
        cases hc
      simp only [Sel.Regs.set, hs0, ↓reduceIte]
      rw [← view_lt (R := W.1) (S := W.2) hs, hW]
      by_cases hsv : s ∈ saved g
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsv
        have h32 := le_slotBase g
        rw [restore_hit _ _ hj, hpre _ (by simp only [saveSlot, Abi.argReg]; omega)]
        exact inv.save j hj
      · rw [restore_other _ _ hsv, hpre _ hs0]
        exact inv.keep s hs hc hsv
  | op o s =>
    by_cases hcall : ∃ d fty f args, o = .call d fty f args
    · obtain ⟨d, fty, f, args, rfl⟩ := hcall
      simp only [Sel.step, hi] at hs
      obtain ⟨fv, m1, hfv, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have hok := inv.ok
      have hlen := call_args_le hok hi
      have hm : ∀ u, (u ∈ f.temps ∨ u ∈ args) → u < slotBase a.fd.body := fun u hu =>
        lt_slotBase (hmen u (by
          simp only [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Op.uses, List.mem_append]
          exact .inl hu))
      have hchain : Chain (trBody a.fd.body).code a.pc (callOps a.fd.body d fty f args) s :=
        expand_chain _ s next a.pc (by unfold callOps; split <;> simp) hn hx
      obtain ⟨ms, f', heq, harg, hcallee, hoth⟩ := callOps_spec a.fd.body d fty f args hlen hm
      rw [heq] at hchain
      obtain ⟨mid, h1, h2⟩ := Chain.append hchain
      obtain ⟨p, hp, q, hq, hqs⟩ := h2
      have hqs : q = s := hqs
      subst q
      let W := execMv ms (R, S)
      have hstar := chain_mv (tctx ctx) ms (bact a S) R bstk m mid h1
      let A : Abi.Activation := { bact a S with pc := mid, slots := W.2 }
      -- the called pointer
      obtain ⟨rfl, fv', hfv', hld⟩ : m1 = m ∧ ∃ fv',
          Sel.callee (tctx ctx) (Abi.view W.1 W.2) f' m = .ok (fv', m) ∧ LD fv fv' := by
        have hm1 := Sel.callee_ok hfv
        subst hm1
        rcases hcallee with ⟨h, rfl, rfl⟩ | ⟨l, l', rfl, rfl, hl⟩
        · exact ⟨rfl, fv, hfv, LD.refl _⟩
        · cases hfv
          refine ⟨rfl, _, rfl, ?_⟩
          show LD (a.regs l) (vw W l')
          rw [show vw W l' = vw (R, S) l from hl _]
          exact inv.ld l
      have hstep := step_callop (tctx ctx) (a := A) (R := W.1) (bstk := bstk) hp hfv'
      refine ⟨_, star_plus _ hstar (plus_step _ rfl hstep (star_refl _ _)), .call hld ?_ ?_ ?_⟩
      · simpa using hlen
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        have h8 : Abi.argReg i < 32 := by simp only [Abi.argReg]; omega
        rw [← view_lt (R := W.1) (S := W.2) h8, show Abi.view W.1 W.2 (Abi.argReg i) =
          vw (R, S) args[i] from harg _ i hi]
        exact inv.ld args[i]
      · refine RS.cons (f := ⟨d, { a with pc := s }⟩) (S := W.2) (p := p) hq
          (hmen d (by simp [Allocate.Instr.temps, Allocate.Instr.dest, Sel.Op.dest]))
          (inv.finv_below fun l hl hb => ?_) hst
        exact hoth _ l (ne_argReg hlen hl) hb
    · have hnc : SelSim.Op.isCall o = false := by
        cases o with
        | call d fty f args => exact (hcall ⟨d, fty, f, args, rfl⟩).elim
        | _ => rfl
      have hc : (bact a S).fd.body.code[(bact a S).pc]? = some (.op o s) := by
        have : (trNode a.fd.body next (.op o s)).1 = .op o s := by
          cases o with
          | call d fty f args => exact (hcall ⟨d, fty, f, args, rfl⟩).elim
          | _ => rfl
        rw [← this]
        exact hn
      rw [SelSim.step_op ctx hi hnc] at hs
      cases he : o.eval ctx a.env a.regs m with
      | error e => rw [he] at hs; cases hs
      | ok p =>
      rw [he] at hs
      cases hs
      obtain ⟨v', hv', hld⟩ := eval_ld inv.ld he
      refine ⟨.run (bact { a with pc := s, regs := Sel.setDest a.regs o.dest p.1 }
        (Abi.setDest R S o.dest v').2) (Abi.setDest R S o.dest v').1 bstk,
        plus_step _ rfl ?_ (star_refl _ _), .run (inv.setDest (fun d hd => hmen d ?_) hld) hst⟩
      · rw [step_op _ hc hnc]
        show (o.eval (tctx ctx) a.env (Abi.view R S) m).bind _ = _
        rw [eval_map, hv']
        rfl
      · simp [Allocate.Instr.temps, Allocate.Instr.dest, hd]

theorem step_call (hc : CtxOK ctx) {fty : CType} {fv fv' : Val} {vs : List Val} {R : Regs}
    {stk : Sel.Stack} {bstk : List Abi.Activation} (hf : LD fv fv') (hlen : vs.length ≤ 8)
    (hargs : ∀ i (hi : i < vs.length), LD vs[i] (R (Abi.argReg i))) (hst : RS R stk bstk)
    {m m' : Mem} {s' : Sel.State} (hs : Loc.step ctx (.call fty fv vs stk) m = .ok (s', m')) :
    ∃ t', Plus (tctx ctx) (.call fty fv' R bstk, m) (t', m') ∧ MS s' t' := by
  have hs : Sel.step ctx (.call fty fv vs stk) m = .ok (s', m') := hs
  simp only [Sel.step] at hs
  obtain ⟨p, m1, h1, h⟩ := bind_ok hs
  obtain ⟨fd, m2, h2, h⟩ := bind_ok h
  obtain ⟨br, m3, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  have hfv : fv' = fv := hf.eq fun e => by subst e; exact asPtr_undef h1
  subst hfv
  obtain ⟨hpl, hvs⟩ := args_eq h3 hargs
  have hok : bodyOk fd.body = true := hc fd (lookupFun_mem h2)
  let A : Abi.Activation :=
    { fd := mapFun trBody fd, params := br.2, pc := (trBody fd.body).entry, env := br.1,
      scopes := [], slots := Sel.Regs.init }
  have hstep : Abi.step (tctx ctx) (.call fty fv' R bstk) m = .ok (.run A R bstk, m3) := by
    simp only [Abi.step]
    refine bind_ok_of h1 (bind_ok_of (Kit.lookupFun_map _ ctx h2) ?_)
    have hn : ¬ Abi.nArgRegs < (mapFun trBody fd).params.length := by
      simp only [Abi.nArgRegs, mapFun]; omega
    simp only [hn, ↓reduceIte]
    show (bindParams (tctx ctx) fty fd.type fd.params (Sel.argValues ctx.dm fd.params
      ((List.range fd.params.length).map fun i => R (Abi.argReg i))) >>= _) m2 = _
    rw [hvs, SelCorrect.bindParams_map]
    exact bind_ok_of h3 rfl
  have hchain := trBody_entry fd.body
  unfold entryOps at hchain
  rw [saveOps_eq] at hchain
  obtain ⟨mid, hch1, hch2⟩ := Chain.append hchain
  have hstar1 := chain_mv (tctx ctx) (saveMs fd.body) A R bstk m3 mid hch1
  let W0 := execMv (saveMs fd.body) (R, Sel.Regs.init)
  have hstar2 := chain_li (tctx ctx) (unset fd.body) { A with pc := mid, slots := W0.2 } W0.1 bstk
    m3 fd.body.entry hch2
  let W := execLi (unset fd.body) W0
  let a0 : Sel.Activation :=
    { fd, params := br.2, pc := fd.body.entry, env := br.1, scopes := [], regs := Sel.Regs.init }
  refine ⟨.run (bact a0 W.2) W.1 bstk, plus_step _ rfl hstep (star_trans _ hstar1 hstar2),
    .run (E := R) ?_ hst⟩
  have hW : ∀ l, Abi.view W.1 W.2 l = vw W l := fun _ => rfl
  exact {
    ok := hok
    ld := fun _ => LD.undef _
    fresh := fun _ _ => rfl
    save := fun j hj => by
      have h32 := le_slotBase fd.body
      rw [hW, execLi_other _ _ _ fun h => by
        have := (unset_spec h).1
        simp only [saveSlot] at this
        omega, save_hit _ _ hj]
      exact view_lt (saved_lt (List.getElem_mem hj))
    keep := fun s hs hcs _ => by
      have hn : s ∉ unset fd.body := fun h => by
        rw [(unset_spec h).2.1] at hcs
        cases hcs
      rw [hW, execLi_other _ _ _ hn, save_other _ _ hs]
      exact view_lt hs }

theorem step_ret {v : Val} {R : Regs} {stk : Sel.Stack} {bstk : List Abi.Activation}
    (hv : R (Abi.argReg 0) = v) (hst : RS R stk bstk) {m m' : Mem} {s' : Sel.State}
    (hs : Loc.step ctx (.ret v stk) m = .ok (s', m')) :
    ∃ t', Plus (tctx ctx) (.ret R bstk, m) (t', m') ∧ MS s' t' := by
  cases hst with
  | nil => simp only [Loc.step, Sel.step] at hs; exact (stuck_ok hs).elim
  | @cons _ E S f p stk bstk hp hd inv tail =>
    simp only [Loc.step] at hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    let A : Abi.Activation := { bact f.act S with pc := p }
    have h1 : Abi.step (tctx ctx) (.ret R (A :: bstk)) m = .ok (.run A R bstk, m) := rfl
    have h2 := step_mv (tctx ctx) (a := A) (R := R) (stk := bstk) hp m
    have h0 : Abi.view R S (Abi.argReg 0) = v := by
      rw [view_lt (by simp only [Abi.argReg]; omega), hv]
    let w := Abi.write R S f.d (Abi.view R S (Abi.argReg 0))
    refine ⟨.run (bact { f.act with regs := (Loc.clobber f.act.regs).set f.d v } w.2) w.1 bstk,
      plus_step _ rfl h1 (star_step _ rfl h2 (star_refl _ _)), .run (E := E) ?_ tail⟩
    have hw : ∀ l, Abi.view w.1 w.2 l = if l = f.d then v else Abi.view R S l := fun l => by
      rw [view_write, h0]
    have hdl := lt_slotBase hd
    have hw' : ∀ l, l ≠ f.d → Abi.view w.1 w.2 l = Abi.view R S l := fun l hl => by
      rw [hw]; simp [hl]
    show Inv f.act.fd.body _ _ E
    exact {
      ok := inv.ok
      ld := fun l => by
        rw [hw]
        by_cases e : l = f.d
        · subst e; simp only [Sel.Regs.set, ↓reduceIte]; exact LD.refl v
        · simp only [Sel.Regs.set, e, ↓reduceIte, Loc.clobber]
          cases hcs : Loc.callerSaved l
          · exact inv.ld l fun _ => hcs
          · exact LD.undef _
      fresh := fun l hl => by
        simp only [Sel.Regs.set, show l ≠ f.d by omega, ↓reduceIte, Loc.clobber,
          callerSaved_ge (Nat.le_trans (le_slotBase f.act.fd.body) hl), Bool.false_eq_true]
        exact inv.fresh l hl
      save := fun j hj => by
        rw [hw' (saveSlot f.act.fd.body j)
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le hdl (Nat.le_add_right _ _)))]
        exact inv.save j hj
      keep := fun s hs hc hns => by
        rw [hw' _ (keep_ne inv.ok hd hs hc hns)]
        exact inv.keep s hs hc hns }

theorem final_eq {s : Sel.State} {t : Abi.State} (h : MS s t) (m : Mem) :
    (Abi.lts (tctx ctx)).final (t, m) = (Loc.lts ctx).final (s, m) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret v R stk bstk hv hst =>
    cases hst with
    | nil => simp only [Abi.lts, Loc.lts, hv]; cases v <;> rfl
    | cons => cases v <;> rfl

/-- The forward simulation of the location machine by the
calling-convention machine. -/
def sim (hc : CtxOK ctx) : FwdSim (Loc.lts ctx) (Abi.lts (tctx ctx)) where
  R := fun a b => MS a.1 b.1 ∧ b.2 = a.2
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst he
    exact final_eq ctx hm _
  events := fun {a b} h => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨-, he⟩ := h
    dsimp only at he
    subst he
    rfl
  step := fun {a b a'} h _ hs => .inl (by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m0⟩ := b
    obtain ⟨s', m'⟩ := a'
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst m0
    have hs' : Loc.step ctx s m = .ok (s', m') := hs
    obtain ⟨t', ht, hm'⟩ : ∃ t', Plus (tctx ctx) (t, m) (t', m') ∧ MS s' t' := by
      cases hm with
      | run inv hst => exact step_run ctx inv hst hs'
      | call hf hlen hargs hst => exact step_call ctx hc hf hlen hargs hst hs'
      | ret hv hst => exact step_ret ctx hv hst hs'
    obtain ⟨n, hn⟩ := ht
    exact ⟨n, (t', m'), hn, hm', rfl⟩)

/-- The calling convention preserves the behaviour of a program from the
call of `main`, if every function can be translated. -/
theorem callconv_sim_correct (hc : CtxOK ctx) {m : Mem} {p : Pointer}
    (hsafe : (Loc.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    (Abi.lts (tctx ctx)).Safe (.call mainType (.ptr p) Sel.Regs.init [], m) ∧
    (∀ v tr, (Loc.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Abi.lts (tctx ctx)).Terminates (.call mainType (.ptr p) Sel.Regs.init [], m) v tr) ∧
    ((Loc.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Abi.lts (tctx ctx)).Diverges (.call mainType (.ptr p) Sel.Regs.init [], m)) ∧
    (∀ tr, (Loc.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Abi.lts (tctx ctx)).Observes (.call mainType (.ptr p) Sel.Regs.init [], m) tr) :=
  (sim ctx hc).preserves (Abi.lts_eventsGrow _)
    ⟨.call (LD.refl _) (by simp) (fun i hi => by simp at hi) (.nil _), rfl⟩ hsafe

end Steps

/-! ## The theorem -/

/-- A successful translation is the program with every body translated, and
every function can be. -/
theorem trProg_ok {prog prog' : Sel.Program} (h : CallConv.trProg prog = .ok prog') :
    prog' = Kit.mapProg trBody prog ∧ ∀ fd ∈ prog.funs, bodyOk fd.body = true := by
  unfold CallConv.trProg at h
  split at h
  · cases h
  · rename_i hf
    cases h
    refine ⟨rfl, fun fd hfd => ?_⟩
    have := List.find?_eq_none.1 hf fd hfd
    simpa using this

/-- **Pass 6 is correct.** If the calling-convention translation succeeds
and the location program starts up, so does the translated program, with
the same memory; and if the location program does not fail, then neither
does the translated program, which terminates exactly when the location
program does, with the same exit status and trace, and otherwise produces
the same trace prefixes. -/
theorem callconv_correct {t : safecc.Target} {prog prog' : Sel.Program} {pf : Platform}
    {ctx : Ctx Graph} {m : Mem} {p : Pointer} (ha : CallConv.trProg prog = .ok prog')
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Loc.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (tctx ctx, m, p) ∧
    (Abi.lts (tctx ctx)).Safe (.call mainType (.ptr p) Sel.Regs.init [], m) ∧
    (∀ v tr, (Loc.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Abi.lts (tctx ctx)).Terminates (.call mainType (.ptr p) Sel.Regs.init [], m) v tr) ∧
    ((Loc.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Abi.lts (tctx ctx)).Diverges (.call mainType (.ptr p) Sel.Regs.init [], m)) ∧
    (∀ tr, (Loc.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Abi.lts (tctx ctx)).Observes (.call mainType (.ptr p) Sel.Regs.init [], m) tr) := by
  obtain ⟨rfl, hok⟩ := trProg_ok ha
  obtain ⟨-, -, hfuns, -⟩ := SelStart.start_sel h
  exact ⟨by rw [Kit.startProgram_map, h]; rfl,
    callconv_sim_correct ctx (fun fd hfd => hok fd (hfuns fd hfd)) hsafe⟩

end safecc.Compiler.CallConvProof
