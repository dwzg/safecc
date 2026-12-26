-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.CallConvLayout
import safecc.Compiler.SelCorrect

/-!
# Pass 6: lemmas for the simulation proof

The simulation proof of pass 6 (`safecc.Compiler.CallConvProof`) relates a
location with no value (`undef`) in the location machine to anything in
the calling-convention machine (`LD`): a register the callee clobbered, a
slot never written. This module shows that nothing observable depends on
such a location:

* an operation that succeeds reads no location with no value, except a
  move (`eval_ld`): arithmetic, conditions and conversions need a word
  (`Sel.Val.isWord`), loads and stores need a pointer, and storing,
  passing or returning `undef` (the C `missing` value) is undefined
  (§6.9.1p12; `storeVal`, `bindParams`, `retCheck`);
* runs of moves (`execMv`), as the translation lays them out, and what
  they leave in each location.
-/

namespace safecc.Compiler.CallConv

open safecc.C (CType Value Pointer Env Ctx Act Mem Fun Ident AllocId)
open safecc.C.Interp
open Sel (Val Regs Op Instr Graph)
open Kit (mapFun mapCtx bind_ok bind_ok_of pure_ok)
open SelCorrect (stuck_ok)

/-! ## Less defined -/

/-- `v` is `w`, or has no value. -/
def LD (v w : Val) : Prop := v = .undef ∨ v = w

/-- `LD` for the optional result of an operation. -/
def LDo : Option Val → Option Val → Prop
  | none, none => True
  | some v, some w => LD v w
  | _, _ => False

theorem LD.refl (v : Val) : LD v v := .inr rfl

theorem LD.undef (w : Val) : LD .undef w := .inl rfl

theorem LD.eq {v w : Val} (h : LD v w) (hv : v ≠ .undef) : w = v := by
  rcases h with h | h
  · exact (hv h).elim
  · exact h.symm

theorem LD.isWord {v w : Val} (h : LD v w) (hv : v.isWord = true) : w = v :=
  h.eq fun e => by rw [e] at hv; cases hv

/-! ## Locations of the calling-convention machine -/

theorem view_lt {R S : Regs} {l : Nat} (h : l < 32) : Abi.view R S l = R l := by
  simp [Abi.view, h]

theorem view_ge {R S : Regs} {l : Nat} (h : 32 ≤ l) : Abi.view R S l = S (l - 32) := by
  simp [Abi.view, Nat.not_lt.2 h]

theorem view_write (R S : Regs) (d : Nat) (v : Val) (l : Nat) :
    Abi.view (Abi.write R S d v).1 (Abi.write R S d v).2 l =
      if l = d then v else Abi.view R S l := by
  unfold Abi.view Abi.write
  by_cases hd : d < 32
  · by_cases hl : l < 32
    · simp only [hd, hl, ↓reduceIte, Sel.Regs.set]
    · have : l ≠ d := by omega
      simp only [hd, hl, this, ↓reduceIte]
  · by_cases hl : l < 32
    · have : l ≠ d := by omega
      simp only [hd, hl, this, ↓reduceIte]
    · simp only [hd, hl, ↓reduceIte, Sel.Regs.set]
      by_cases e : l = d
      · simp [e]
      · simp [e, show l - 32 ≠ d - 32 by omega]

/-- The registers and slots, as one function. -/
def vw (rs : Regs × Regs) : Regs := Abi.view rs.1 rs.2

/-- A move `d := s`, as an operation. -/
def mvOp (p : Nat × Nat) : Op := .mv p.1 p.2

/-- The registers and slots after the moves `ms`. -/
def execMv (ms : List (Nat × Nat)) (rs : Regs × Regs) : Regs × Regs :=
  ms.foldl (fun rs p => Abi.write rs.1 rs.2 p.1 (vw rs p.2)) rs

theorem execMv_nil (rs : Regs × Regs) : execMv [] rs = rs := rfl

theorem execMv_cons (p : Nat × Nat) (ms : List (Nat × Nat)) (rs : Regs × Regs) :
    execMv (p :: ms) rs = execMv ms (Abi.write rs.1 rs.2 p.1 (vw rs p.2)) := rfl

theorem execMv_append (ms1 ms2 : List (Nat × Nat)) (rs : Regs × Regs) :
    execMv (ms1 ++ ms2) rs = execMv ms2 (execMv ms1 rs) := by
  simp [execMv, List.foldl_append]

theorem vw_write (rs : Regs × Regs) (d : Nat) (v : Val) (l : Nat) :
    vw (Abi.write rs.1 rs.2 d v) l = if l = d then v else vw rs l :=
  view_write rs.1 rs.2 d v l

/-- A location no move writes keeps its value. -/
theorem execMv_other : ∀ (ms : List (Nat × Nat)) (rs : Regs × Regs) (l : Nat),
    (∀ p ∈ ms, p.1 ≠ l) → vw (execMv ms rs) l = vw rs l
  | [], _, _, _ => rfl
  | p :: ms, rs, l, h => by
    rw [execMv_cons, execMv_other ms _ l (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      vw_write]
    simp [Ne.symm (h p (List.mem_cons_self ..))]

/-- If no move reads a location another one writes, and every move to `d`
reads `s`, then `d` ends with the value `s` had. -/
theorem execMv_hit : ∀ (ms : List (Nat × Nat)) (rs : Regs × Regs) (d s : Nat),
    (d, s) ∈ ms → (∀ p ∈ ms, ∀ q ∈ ms, p.2 ≠ q.1) → (∀ q ∈ ms, q.1 = d → q.2 = s) →
      vw (execMv ms rs) d = vw rs s
  | [], _, _, _, h, _, _ => by cases h
  | (d', s') :: ms, rs, d, s, hm, hdis, hq => by
    have hdis' : ∀ p ∈ ms, ∀ q ∈ ms, p.2 ≠ q.1 :=
      fun p hp q hq => hdis p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have hs : s ≠ d' := hdis (d, s) hm (d', s') (List.mem_cons_self ..)
    rw [execMv_cons]
    by_cases hin : (d, s) ∈ ms
    · rw [execMv_hit ms _ d s hin hdis' (fun q h => hq q (List.mem_cons_of_mem _ h)),
        vw_write]
      simp [hs]
    · rcases List.mem_cons.1 hm with e | e
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have ho : ∀ p ∈ ms, p.1 ≠ d := fun q hq' e =>
          hin (by rw [← hq q (List.mem_cons_of_mem _ hq') e, ← e]; exact hq')
        rw [execMv_other ms _ d ho, vw_write]
        simp
      · exact (hin e).elim

/-! ## No value is never used -/

theorem storeVal_missing {B : Type} {ctx : Ctx B} {t : CType} {p : Pointer} {m : Mem}
    {r : Unit × Mem} (h : storeVal ctx t p .missing m = .ok r) : False := by
  unfold storeVal at h
  obtain ⟨⟨_, _⟩, m1, _, h⟩ := bind_ok h
  cases t with
  | float kf => cases kf <;> exact nomatch h
  | _ => exact nomatch h

theorem volatileStore_missing {B : Type} {ctx : Ctx B} {k : safecc.C.IntKind} {p : Pointer}
    {m : Mem} {r : Value × Mem} (h : volatileStore ctx k p .missing m = .ok r) : False := by
  unfold volatileStore at h
  obtain ⟨_, m1, _, h⟩ := bind_ok h
  obtain ⟨_, m2, h2, _⟩ := bind_ok h
  unfold asIntFor at h2
  split at h2 <;> cases h2

theorem volatileWrite_missing {B : Type} {ctx : Ctx B} {t : CType} {p : Pointer}
    {m : Mem} {r : Value × Mem} (h : volatileWrite ctx t p .missing m = .ok r) : False := by
  unfold volatileWrite at h
  split at h
  · exact volatileStore_missing h
  · unfold volatilePtrStore at h
    obtain ⟨_, m1, _, h⟩ := bind_ok h
    obtain ⟨_, m2, h2, _⟩ := bind_ok h
    cases h2
  · cases h

theorem leaveFun_missing {B : Type} {ctx : Ctx B} {fd : Fun B} {ids : List AllocId} {m : Mem}
    {r : Value × Mem} (h : leaveFun ctx fd ids (.ret (some .missing)) m = .ok r) : False := by
  unfold leaveFun at h
  obtain ⟨_, m0, _, h⟩ := bind_ok h
  obtain ⟨_, m1, _, h⟩ := bind_ok h
  obtain ⟨_, m2, h2, _⟩ := bind_ok h
  unfold retCheck at h2
  cases h : fd.ret with
  | float kf => rw [h] at h2; cases kf <;> cases h2
  | _ => rw [h] at h2; cases h2

theorem asPtr_undef {m : Mem} {r : Pointer × Mem} (h : Sel.asPtr .undef m = .ok r) : False :=
  stuck_ok h

theorem toValue_undef (dm : safecc.C.DataModel) (t : CType) :
    Sel.toValue dm t .undef = .missing := rfl

theorem forIn_nomissing {f : (Ident × CType) × Value → PUnit → Act (ForInStep PUnit)}
    (hf : ∀ p v m r, f (p, v) ⟨⟩ m = .ok r → v ≠ .missing ∧ r.1 = .yield ⟨⟩) :
    ∀ (zs : List ((Ident × CType) × Value)) (m : Mem) (r : PUnit × Mem),
      forIn zs ⟨⟩ f m = .ok r → ∀ z ∈ zs, z.2 ≠ .missing
  | [], _, _, _, z, hz => by cases hz
  | (p, v) :: zs, m, r, h, z, hz => by
    simp only [List.forIn_cons] at h
    obtain ⟨st, m1, h1, h2⟩ := bind_ok h
    obtain ⟨hv, hst⟩ := hf p v m _ h1
    dsimp only at hst
    subst hst
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hv
    · exact forIn_nomissing hf zs m1 r h2 z hz

/-- Binding parameters that succeeds takes as many arguments as there are
parameters, and none of them is `missing` (§6.9.1p12). -/
theorem bindParams_ok {B : Type} {ctx : Ctx B} {fty fdty : CType} {ps : List (Ident × CType)}
    {args : List Value} {m : Mem} {r : (Env × List AllocId) × Mem}
    (h : bindParams ctx fty fdty ps args m = .ok r) :
    ps.length = args.length ∧ ∀ v ∈ args, v ≠ .missing := by
  unfold bindParams at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; cases h1
  rename_i hc
  have hl : ps.length = args.length := by
    simp only [bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
    exact hc.2
  refine ⟨hl, ?_⟩
  dsimp only at h
  obtain ⟨⟨env, ids⟩, m2, h2, h⟩ := bind_ok h
  obtain ⟨u3, m3, h3, h⟩ := bind_ok h
  have hz := forIn_nomissing ?_ _ _ _ h3
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine hz (ps[i]'(by omega), args[i]) ?_
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hl, hi], by simp⟩
  · intro p v m r hf
    obtain ⟨x, t⟩ := p
    dsimp only at hf
    cases hlk : List.lookup x env with
    | some q =>
      rw [hlk] at hf
      obtain ⟨u, m', hs, hf⟩ := bind_ok hf
      refine ⟨fun e => ?_, (pure_ok hf).1.symm⟩
      subst e
      exact storeVal_missing hs
    | none =>
      rw [hlk] at hf
      obtain ⟨_, _, hs, _⟩ := bind_ok hf
      exact (stuck_ok hs).elim

/-- The arguments of a call that binds its parameters: the values in the
argument registers, if they are at least as defined. -/
theorem args_eq {B : Type} {ctx : Ctx B} {fty fdty : CType} {ps : List (Ident × CType)}
    {vs : List Val} {m : Mem} {r : (Env × List AllocId) × Mem} {R : Regs}
    (h : bindParams ctx fty fdty ps (Sel.argValues ctx.dm ps vs) m = .ok r)
    (hld : ∀ i (hi : i < vs.length), LD vs[i] (R (Abi.argReg i))) :
    ps.length = vs.length ∧ (List.range ps.length).map (fun i => R (Abi.argReg i)) = vs := by
  obtain ⟨hl, hm⟩ := bindParams_ok h
  rw [SelCorrect.argValues_length] at hl
  refine ⟨hl, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
  simp only [List.getElem_map, List.getElem_range]
  have hi' : i < (Sel.argValues ctx.dm ps vs).length := by
    rw [SelCorrect.argValues_length]; exact h2
  refine (hld i h2).eq fun e => hm _ (List.getElem_mem hi') ?_
  simp only [Sel.argValues, List.getElem_mapIdx, e]
  rfl

/-- An operation that succeeds reads no location with no value, except a
move. -/
theorem eval_defined {ctx : Ctx Graph} {o : Op} {env : Env} {r : Regs} {m m' : Mem}
    {v : Option Val} (h : o.eval ctx env r m = .ok (v, m')) (hmv : ∀ d a, o ≠ .mv d a) :
    ∀ u ∈ Allocate.Op.uses o, r u ≠ .undef := by
  intro u hu hund
  cases o with
  | li | la | lfun => cases hu
  | mv d a => exact hmv d a rfl
  | call => exact stuck_ok h
  | alu o d a b =>
    simp only [Sel.Op.eval] at h
    split at h
    · rename_i hw
      simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
      rw [Bool.and_eq_true] at hw
      rcases hu with rfl | rfl
      · rw [hund] at hw; cases hw.1
      · rw [hund] at hw; cases hw.2
    · exact stuck_ok h
  | alui o d a imm =>
    simp only [Sel.Op.eval] at h
    split at h
    · rename_i hw
      simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu; rw [hund] at hw; cases hw
    · exact stuck_ok h
  | ext d a sg w =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    simp only [Sel.Op.eval, hund] at h
    exact stuck_ok h
  | toInt d a =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    simp only [Sel.Op.eval, hund] at h
    exact stuck_ok h
  | toPtr d a =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    simp only [Sel.Op.eval, hund] at h
    exact stuck_ok h
  | load d t a off =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    simp only [Sel.Op.eval, hund] at h
    obtain ⟨_, _, h1, _⟩ := bind_ok h
    exact asPtr_undef h1
  | vload d k a =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    simp only [Sel.Op.eval, hund] at h
    obtain ⟨_, _, h1, _⟩ := bind_ok h
    exact asPtr_undef h1
  | store t a off b =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    simp only [Sel.Op.eval] at h
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    rcases hu with rfl | rfl
    · rw [hund] at h1; exact asPtr_undef h1
    · obtain ⟨_, _, h2, _⟩ := bind_ok h
      rw [hund, toValue_undef] at h2
      exact storeVal_missing h2
  | vstore k a b =>
    simp only [Allocate.Op.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
    simp only [Sel.Op.eval] at h
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    rcases hu with rfl | rfl
    · rw [hund] at h1; exact asPtr_undef h1
    · obtain ⟨_, _, h2, _⟩ := bind_ok h
      rw [hund, toValue_undef] at h2
      exact volatileWrite_missing h2

/-- An operation reads only its operands. -/
theorem eval_congr (ctx : Ctx Graph) {o : Op} {env : Env} {r r' : Regs}
    (hu : ∀ u ∈ Allocate.Op.uses o, r u = r' u) :
    o.eval ctx env r = o.eval ctx env r' := by
  cases o with
  | li | la | lfun | call => rfl
  | mv d a => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]
  | alu o d a b =>
    simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses]), hu b (by simp [Allocate.Op.uses])]
  | store t a off b =>
    simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses]), hu b (by simp [Allocate.Op.uses])]
  | vstore k a b =>
    simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses]), hu b (by simp [Allocate.Op.uses])]
  | alui o d a imm => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]
  | ext d a sg w => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]
  | toInt d a => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]
  | toPtr d a => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]
  | load d t a off => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]
  | vload d k a => simp only [Sel.Op.eval, hu a (by simp [Allocate.Op.uses])]

theorem eval_map (g : Graph → Graph) (ctx : Ctx Graph) (o : Op) (env : Env) (r : Regs) :
    o.eval (mapCtx g ctx) env r = o.eval ctx env r := by
  cases o <;> rfl

/-- An operation that succeeds succeeds the same way on more defined
locations, with a more defined result. -/
theorem eval_ld {ctx : Ctx Graph} {o : Op} {env : Env} {r r' : Regs} {m m' : Mem}
    {v : Option Val} (hld : ∀ l, LD (r l) (r' l)) (h : o.eval ctx env r m = .ok (v, m')) :
    ∃ v', o.eval ctx env r' m = .ok (v', m') ∧ LDo v v' := by
  by_cases hmv : ∃ d a, o = .mv d a
  · obtain ⟨d, a, rfl⟩ := hmv
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨some (r' a), rfl, hld a⟩
  · have hmv' : ∀ d a, o ≠ .mv d a := fun d a e => hmv ⟨d, a, e⟩
    have hd := eval_defined h hmv'
    refine ⟨v, ?_, ?_⟩
    · rw [← eval_congr ctx (fun u hu => ((hld u).eq (hd u hu)).symm)]
      exact h
    · cases v with
      | none => trivial
      | some w => exact LD.refl w

/-! ## The moves the translation inserts -/

/-- The saves at the entry. -/
def saveMs (g : Graph) : List (Nat × Nat) := (saved g).zipIdx.map fun p => (saveSlot g p.2, p.1)

/-- The restores before a return. -/
def restoreMs (g : Graph) : List (Nat × Nat) :=
  (saved g).zipIdx.map fun p => (p.1, saveSlot g p.2)

/-- The arguments and the called function, to their staging slots. -/
def stageMs (g : Graph) (f : Flat.Callee) (args : List Nat) : List (Nat × Nat) :=
  args.zipIdx.map (fun p => (stageSlot g p.2, p.1)) ++
    f.temps.map fun l => (stageSlot g args.length, l)

/-- The arguments, to the argument registers. -/
def directMs (args : List Nat) : List (Nat × Nat) :=
  args.zipIdx.map fun p => (Abi.argReg p.2, p.1)

/-- The staged arguments, to the argument registers. -/
def argMs (g : Graph) (n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => (Abi.argReg i, stageSlot g i)

theorem saveOps_eq (g : Graph) : saveOps g = (saveMs g).map mvOp := by
  simp [saveOps, saveMs, mvOp, List.map_map, Function.comp_def]

theorem restoreOps_eq (g : Graph) : restoreOps g = (restoreMs g).map mvOp := by
  simp [restoreOps, restoreMs, mvOp, List.map_map, Function.comp_def]

theorem mem_zipIdx_map {α β : Type} {l : List α} {f : α × Nat → β} {q : β}
    (h : q ∈ l.zipIdx.map f) : ∃ j, ∃ hj : j < l.length, q = f (l[j], j) := by
  obtain ⟨⟨x, j⟩, hp, rfl⟩ := List.mem_map.1 h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hp)
  exact ⟨j, hj, rfl⟩

theorem zipIdx_map_mem {α β : Type} {l : List α} (f : α × Nat → β) {j : Nat} (hj : j < l.length) :
    f (l[j], j) ∈ l.zipIdx.map f :=
  List.mem_map.2 ⟨(l[j], j), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj), rfl⟩

theorem saved_nodup (g : Graph) : (saved g).Nodup :=
  List.Pairwise.filter _ (by decide : Loc.calleeRegs.Nodup)

theorem saved_lt {g : Graph} {s : Nat} (h : s ∈ saved g) : s < 32 := (saved_spec h).1

theorem calleeRegs_length : Loc.calleeRegs.length = 12 := rfl

theorem save_hit (g : Graph) (rs : Regs × Regs) {j : Nat} (hj : j < (saved g).length) :
    vw (execMv (saveMs g) rs) (saveSlot g j) = vw rs (saved g)[j] := by
  have h32 := le_slotBase g
  refine execMv_hit _ rs _ _ (zipIdx_map_mem (fun p => (saveSlot g p.2, p.1)) hj) ?_ ?_
  · intro p hp q hq
    obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hp
    obtain ⟨j2, h2, rfl⟩ := mem_zipIdx_map hq
    have := saved_lt (List.getElem_mem h1)
    simp only [saveSlot]
    omega
  · intro q hq e
    obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hq
    simp only [saveSlot] at e
    have : j1 = j := by omega
    subst this
    rfl

theorem save_other (g : Graph) (rs : Regs × Regs) {l : Nat} (hl : l < 32) :
    vw (execMv (saveMs g) rs) l = vw rs l := by
  have h32 := le_slotBase g
  refine execMv_other _ rs l fun q hq => ?_
  obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hq
  simp only [saveSlot]
  omega

theorem restore_hit (g : Graph) (rs : Regs × Regs) {j : Nat} (hj : j < (saved g).length) :
    vw (execMv (restoreMs g) rs) (saved g)[j] = vw rs (saveSlot g j) := by
  have h32 := le_slotBase g
  refine execMv_hit _ rs _ _ (zipIdx_map_mem (fun p => (p.1, saveSlot g p.2)) hj) ?_ ?_
  · intro p hp q hq
    obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hp
    obtain ⟨j2, h2, rfl⟩ := mem_zipIdx_map hq
    have := saved_lt (List.getElem_mem h2)
    simp only [saveSlot]
    omega
  · intro q hq e
    obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hq
    have : j1 = j := (saved_nodup g).eq_of_getElem_eq h1 hj e
    subst this
    rfl

theorem restore_other (g : Graph) (rs : Regs × Regs) {l : Nat} (hl : l ∉ saved g) :
    vw (execMv (restoreMs g) rs) l = vw rs l := by
  refine execMv_other _ rs l fun q hq e => ?_
  obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hq
  exact hl (e ▸ List.getElem_mem h1)

section Stage
variable (g : Graph) (f : Flat.Callee) (args : List Nat) (rs : Regs × Regs)
  (hm : ∀ u, (u ∈ f.temps ∨ u ∈ args) → u < slotBase g)

theorem mem_stage {q : Nat × Nat} (hq : q ∈ stageMs g f args) :
    (∃ j, ∃ hj : j < args.length, q = (stageSlot g j, args[j])) ∨
      ∃ l ∈ f.temps, q = (stageSlot g args.length, l) := by
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨j, hj, rfl⟩ := mem_zipIdx_map hq
    exact .inl ⟨j, hj, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq
    exact .inr ⟨l, hl, rfl⟩

theorem temps_single {f : Flat.Callee} {l l' : Nat} (h : l ∈ f.temps) (h' : l' ∈ f.temps) :
    l = l' := by
  cases f with
  | tmp t => rw [List.mem_singleton.1 h, List.mem_singleton.1 h']
  | fn g => cases h

include hm

theorem stage_dis : ∀ p ∈ stageMs g f args, ∀ q ∈ stageMs g f args, p.2 ≠ q.1 := by
  intro p hp q hq
  have h1 : slotBase g ≤ q.1 := by
    rcases mem_stage g f args hq with ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩ <;> simp only [stageSlot] <;> omega
  have h2 : p.2 < slotBase g := by
    rcases mem_stage g f args hp with ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
    · exact hm _ (.inr (List.getElem_mem hj))
    · exact hm _ (.inl hl)
  omega

theorem stage_arg {i : Nat} (hi : i < args.length) :
    vw (execMv (stageMs g f args) rs) (stageSlot g i) = vw rs args[i] := by
  refine execMv_hit _ rs _ _ (List.mem_append_left _
    (zipIdx_map_mem (fun p => (stageSlot g p.2, p.1)) hi)) (stage_dis g f args hm) ?_
  intro q hq e
  rcases mem_stage g f args hq with ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · simp only [stageSlot] at e
    have : j = i := by omega
    subst this
    rfl
  · simp only [stageSlot] at e
    omega

theorem stage_f {l : Nat} (hl : l ∈ f.temps) :
    vw (execMv (stageMs g f args) rs) (stageSlot g args.length) = vw rs l := by
  refine execMv_hit _ rs _ _ (List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩))
    (stage_dis g f args hm) ?_
  intro q hq e
  rcases mem_stage g f args hq with ⟨j, hj, rfl⟩ | ⟨l', hl', rfl⟩
  · simp only [stageSlot] at e
    omega
  · rw [temps_single hl hl']

end Stage

theorem stage_other (g : Graph) (f : Flat.Callee) (args : List Nat) (rs : Regs × Regs) {l : Nat}
    (hl : l < slotBase g + 12) : vw (execMv (stageMs g f args) rs) l = vw rs l := by
  refine execMv_other _ rs l fun q hq => ?_
  rcases mem_stage g f args hq with ⟨j, hj, rfl⟩ | ⟨l', hl', rfl⟩ <;>
    simp only [stageSlot, calleeRegs_length] <;> omega

theorem arg_hit (g : Graph) {n : Nat} (hn : n ≤ 8) (rs : Regs × Regs) {i : Nat} (hi : i < n) :
    vw (execMv (argMs g n) rs) (Abi.argReg i) = vw rs (stageSlot g i) := by
  have h32 := le_slotBase g
  refine execMv_hit _ rs _ _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) ?_ ?_
  · intro p hp q hq
    obtain ⟨j1, _, rfl⟩ := List.mem_map.1 hp
    obtain ⟨j2, h2, rfl⟩ := List.mem_map.1 hq
    simp only [stageSlot, Abi.argReg, calleeRegs_length]
    have := List.mem_range.1 h2
    omega
  · intro q hq e
    obtain ⟨j1, _, rfl⟩ := List.mem_map.1 hq
    simp only [Abi.argReg] at e
    have : j1 = i := by omega
    subst this
    rfl

theorem arg_other (g : Graph) (n : Nat) (rs : Regs × Regs) {l : Nat}
    (hl : ∀ i < n, l ≠ Abi.argReg i) : vw (execMv (argMs g n) rs) l = vw rs l := by
  refine execMv_other _ rs l fun q hq e => ?_
  obtain ⟨j1, h1, rfl⟩ := List.mem_map.1 hq
  exact hl j1 (List.mem_range.1 h1) e.symm

/-- What the copies of a call do (`callOps`): they put the arguments in the
argument registers and the called pointer where the call takes it from,
and leave every location but those registers and the staging slots. -/
theorem callOps_spec (g : Graph) (d : Nat) (fty : CType) (f : Flat.Callee) (args : List Nat)
    (hn : args.length ≤ 8) (hm : ∀ u, (u ∈ f.temps ∨ u ∈ args) → u < slotBase g) :
    ∃ ms f', callOps g d fty f args =
        ms.map mvOp ++ [.call (Abi.argReg 0) fty f' [], .mv d (Abi.argReg 0)] ∧
      (∀ rs i (hi : i < args.length), vw (execMv ms rs) (Abi.argReg i) = vw rs args[i]) ∧
      ((∃ h, f = .fn h ∧ f' = .fn h) ∨
        ∃ l l', f = .tmp l ∧ f' = .tmp l' ∧ ∀ rs, vw (execMv ms rs) l' = vw rs l) ∧
      ∀ rs l, (∀ i < args.length, l ≠ Abi.argReg i) → l < slotBase g + 12 →
        vw (execMv ms rs) l = vw rs l := by
  have h32 := le_slotBase g
  by_cases hd : direct f args = true
  · -- straight to the argument registers
    have hds : ∀ u, (u ∈ f.temps ∨ u ∈ args) → ∀ i < args.length, u ≠ Abi.argReg i := by
      intro u hu i hi e
      have := List.all_eq_true.1 hd u (List.mem_append.2 hu)
      have e : u = 10 + i := e
      subst e
      simp at this
      omega
    have hoth : ∀ rs l, (∀ i < args.length, l ≠ Abi.argReg i) →
        vw (execMv (directMs args) rs) l = vw rs l := fun rs l hl => by
      refine execMv_other _ rs l fun q hq e => ?_
      obtain ⟨j, hj, rfl⟩ := mem_zipIdx_map hq
      exact hl j hj e.symm
    refine ⟨directMs args, f, ?_, fun rs i hi => ?_, ?_, fun rs l hl _ => hoth rs l hl⟩
    · simp [callOps, hd, directMs, mvOp, List.map_map, Function.comp_def]
    · refine execMv_hit _ rs _ _ (zipIdx_map_mem (fun p => (Abi.argReg p.2, p.1)) hi) ?_ ?_
      · intro p hp q hq
        obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hp
        obtain ⟨j2, h2, rfl⟩ := mem_zipIdx_map hq
        exact hds _ (.inr (List.getElem_mem h1)) j2 h2
      · intro q hq e
        obtain ⟨j1, h1, rfl⟩ := mem_zipIdx_map hq
        simp only [Abi.argReg] at e
        have : j1 = i := by omega
        subst this
        rfl
    · cases f with
      | fn h => exact .inl ⟨h, rfl, rfl⟩
      | tmp l => exact .inr ⟨l, l, rfl, rfl, fun rs =>
          hoth rs l (hds l (.inl (List.mem_singleton_self l)))⟩
  · -- through the staging slots
    refine ⟨stageMs g f args ++ argMs g args.length, f.map fun _ => stageSlot g args.length,
      ?_, fun rs i hi => ?_, ?_, fun rs l hl hb => ?_⟩
    · simp [callOps, hd, stageMs, argMs, mvOp, List.map_map, Function.comp_def]
    · rw [execMv_append, arg_hit _ hn _ hi, stage_arg _ _ _ _ hm hi]
    · cases f with
      | fn h => exact .inl ⟨h, rfl, rfl⟩
      | tmp l =>
        refine .inr ⟨l, _, rfl, rfl, fun rs => ?_⟩
        rw [execMv_append, arg_other _ _ _ (fun i _ => by simp only [stageSlot, Abi.argReg]; omega),
          stage_f _ _ _ _ hm (List.mem_singleton_self l)]
    · rw [execMv_append, arg_other _ _ _ hl, stage_other _ _ _ _ hb]

/-- A location that a call keeps is no argument register. -/
theorem ne_argReg {l n : Nat} (hn : n ≤ 8) (hl : l < 32 → Loc.callerSaved l = false) :
    ∀ i < n, l ≠ Abi.argReg i := by
  intro i hi e
  subst e
  have := argReg_spec (i := i) (by omega)
  rw [hl this.1] at this
  cases this.2

/-! ## Runs of the calling-convention machine -/

section Runs
variable (c : Ctx Graph)

/-- The machine goes from `x` to `y` in some steps. -/
def Star (x y : Abi.State × Mem) : Prop := ∃ n, (Abi.lts c).run n x = .ok y

/-- The machine goes from `x` to `y` in at least one step. -/
def Plus (x y : Abi.State × Mem) : Prop := ∃ n, (Abi.lts c).run (n + 1) x = .ok y

theorem star_refl (x : Abi.State × Mem) : Star c x x := ⟨0, rfl⟩

theorem star_step {x y z : Abi.State × Mem} (hf : (Abi.lts c).final x = none)
    (hs : Abi.step c x.1 x.2 = .ok y) (h : Star c y z) : Star c x z := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by rw [LTS.run_succ (L := Abi.lts c) hf hs]; exact h⟩

theorem plus_step {x y z : Abi.State × Mem} (hf : (Abi.lts c).final x = none)
    (hs : Abi.step c x.1 x.2 = .ok y) (h : Star c y z) : Plus c x z := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by rw [LTS.run_succ (L := Abi.lts c) hf hs]; exact h⟩

theorem star_trans {x y z : Abi.State × Mem} (h1 : Star c x y) (h2 : Star c y z) : Star c x z := by
  obtain ⟨a, h1⟩ := h1
  obtain ⟨n, h2⟩ := h2
  exact ⟨a + n, by rw [LTS.run_add_ok h1]; exact h2⟩

theorem star_plus {x y z : Abi.State × Mem} (h1 : Star c x y) (h2 : Plus c y z) : Plus c x z := by
  obtain ⟨a, h1⟩ := h1
  obtain ⟨n, h2⟩ := h2
  exact ⟨a + n, by rw [show a + n + 1 = a + (n + 1) by omega, LTS.run_add_ok h1]; exact h2⟩

theorem plus_star {x y z : Abi.State × Mem} (h1 : Plus c x y) (h2 : Star c y z) : Plus c x z := by
  obtain ⟨a, h1⟩ := h1
  obtain ⟨n, h2⟩ := h2
  exact ⟨a + n, by rw [show a + n + 1 = (a + 1) + n by omega, LTS.run_add_ok h1]; exact h2⟩

/-- The step of an operation that is not a call. -/
theorem step_op {a : Abi.Activation} {R : Regs} {stk : List Abi.Activation} {o : Op} {s : Nat}
    (hh : a.fd.body.code[a.pc]? = some (.op o s)) (hc : SelSim.Op.isCall o = false) (m : Mem) :
    Abi.step c (.run a R stk) m = (o.eval c a.env (Abi.view R a.slots) m).bind fun p =>
      .ok (.run { a with pc := s, slots := (Abi.setDest R a.slots o.dest p.1).2 }
        (Abi.setDest R a.slots o.dest p.1).1 stk, p.2) := by
  cases o with
  | call => simp [SelSim.Op.isCall] at hc
  | _ => simp only [Abi.step, hh]; rfl

/-- The step of a move. -/
theorem step_mv {a : Abi.Activation} {R : Regs} {stk : List Abi.Activation} {d s p : Nat}
    (hh : a.fd.body.code[a.pc]? = some (.op (.mv d s) p)) (m : Mem) :
    Abi.step c (.run a R stk) m =
      .ok (.run { a with pc := p, slots := (Abi.write R a.slots d (Abi.view R a.slots s)).2 }
        (Abi.write R a.slots d (Abi.view R a.slots s)).1 stk, m) := by
  rw [step_op c hh rfl]; rfl

/-- A chain of moves runs as one step per move. -/
theorem chain_mv : ∀ (ms : List (Nat × Nat)) (a : Abi.Activation) (R : Regs)
    (stk : List Abi.Activation) (m : Mem) (e : Nat),
    Chain a.fd.body.code a.pc (ms.map mvOp) e →
    Star c (.run a R stk, m)
      (.run { a with pc := e, slots := (execMv ms (R, a.slots)).2 } (execMv ms (R, a.slots)).1 stk, m)
  | [], a, R, stk, m, e, h => by
    have he : a.pc = e := h
    subst he
    exact star_refl c _
  | (d, s) :: ms, a, R, stk, m, e, h => by
    obtain ⟨p, hp, h⟩ := h
    exact star_step c rfl (step_mv c hp m)
      (chain_mv ms { a with pc := p, slots := (Abi.write R a.slots d (Abi.view R a.slots s)).2 }
        _ stk m e h)

/-- The registers and slots after `li l 0` for each `l` of `ls`. -/
def execLi (ls : List Nat) (rs : Regs × Regs) : Regs × Regs :=
  ls.foldl (fun rs l => Abi.write rs.1 rs.2 l (.int 0)) rs

/-- A location that is not in `ls` keeps its value. -/
theorem execLi_other : ∀ (ls : List Nat) (rs : Regs × Regs) (l : Nat), l ∉ ls →
    vw (execLi ls rs) l = vw rs l
  | [], _, _, _ => rfl
  | d :: ls, rs, l, h => by
    simp only [List.mem_cons, not_or] at h
    show vw (execLi ls (Abi.write rs.1 rs.2 d (.int 0))) l = _
    rw [execLi_other ls _ l h.2, vw_write]
    simp only [h.1, ↓reduceIte]

/-- A chain of `li l 0` runs as one step for each. -/
theorem chain_li : ∀ (ls : List Nat) (a : Abi.Activation) (R : Regs)
    (stk : List Abi.Activation) (m : Mem) (e : Nat),
    Chain a.fd.body.code a.pc (ls.map fun l => .li l 0) e →
    Star c (.run a R stk, m)
      (.run { a with pc := e, slots := (execLi ls (R, a.slots)).2 } (execLi ls (R, a.slots)).1 stk, m)
  | [], a, R, stk, m, e, h => by
    have he : a.pc = e := h
    subst he
    exact star_refl c _
  | d :: ls, a, R, stk, m, e, h => by
    obtain ⟨p, hp, h⟩ := h
    refine star_step c rfl (?_ : Abi.step c (.run a R stk) m =
      .ok (.run { a with pc := p, slots := (Abi.write R a.slots d (.int 0)).2 }
        (Abi.write R a.slots d (.int 0)).1 stk, m))
      (chain_li ls { a with pc := p, slots := (Abi.write R a.slots d (.int 0)).2 } _ stk m e h)
    rw [step_op c hp rfl]
    simp only [Sel.Op.eval, Nat.zero_mod]
    rfl

end Runs

end safecc.Compiler.CallConv
