-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Program
import safecc.Front.Wide.MachSim
import safecc.Compiler.Flat

/-!
# The lowered program behaves as the program

The simulation (`machSim`, `checkedSim`) from the start of `main`: on a target with
registers of 32 bits the program without 64-bit integers, in the plain semantics
and with checks at run time, ends exactly when the core program does, with the
same status and events, and runs forever exactly when it does, with the same
events (`lowered_behaves`, `lowered_checked`).
-/

namespace safecc.Compiler

open safecc.C safecc.C.Interp

theorem grows_switchTarget (dm : DataModel) (b : Stmt) (v : Value) : Grows (switchTarget dm b v) := by
  unfold switchTarget; grows

/-- A step of the C machine only adds events. -/
theorem grows_cStep (ctx : Ctx Stmt) (s : safecc.C.Machine.State) : Grows (safecc.C.Machine.step ctx s) := by
  match s with
  | .lv env e k => cases e <;> simp only [safecc.C.Machine.step] <;> grows
  | .rv env e k => cases e <;> simp only [safecc.C.Machine.step] <;> grows
  | .args env es k => cases es <;> simp only [safecc.C.Machine.step] <;> grows
  | .stmt env s tgt k =>
    cases s with
    | «for» c st b => cases c <;> cases tgt <;> simp only [safecc.C.Machine.step] <;> grows
    | «return» e => cases e <;> cases tgt <;> simp only [safecc.C.Machine.step] <;> grows
    | _ => cases tgt <;> simp only [safecc.C.Machine.step] <;> grows
  | .call .. => simp only [safecc.C.Machine.step]; grows
  | .retLv p [] | .retRv v [] | .retArgs vs [] | .out o [] => simp only [safecc.C.Machine.step]; grows
  | .retLv p (f :: k) => cases f <;> simp only [safecc.C.Machine.step] <;> grows
  | .retRv v (f :: k) =>
    cases f with
    | switchF env b => simp only [safecc.C.Machine.step]; exact grows_bind (grows_switchTarget _ _ _) fun _ => by grows
    | _ => simp only [safecc.C.Machine.step]; grows
  | .retArgs vs (f :: k) => cases f <;> simp only [safecc.C.Machine.step] <;> grows
  | .out o (f :: k) => cases f <;> simp only [safecc.C.Machine.step] <;> grows

/-- The trace of the C machine only grows. -/
theorem cLTS_eventsGrow (ctx : Ctx Stmt) : (cLTS ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_cStep ctx s.1).prop h)

/-- It does with checks at run time. -/
theorem cChecked_eventsGrow (ctx : Ctx Stmt) : (cChecked ctx).EventsGrow :=
  LTS.withTraps_eventsGrow (cLTS_eventsGrow ctx) (by
    rintro ⟨s, m⟩ f t h
    have : t = cTrapped m := by
      cases s with
      | retRv v k =>
        cases k with
        | nil => cases h
        | cons φ k =>
          have h : (if frameTraps ctx.dm v φ = true then some (cTrapped m) else none) = some t := h
          split at h <;> cases h; rfl
      | _ => cases h
    rw [this]; exact List.prefix_refl _)

end safecc.Compiler

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler

/-- The state `b` of `B` behaves as the state `a` of `A`: it does not fail, it ends exactly when `a` does, with the same
status and events, it runs forever exactly when `a` does, and it gives the same events until then (§5.1.2.3p6). -/
def Behaves (A B : LTS) (a : A.S) (b : B.S) : Prop :=
  B.Safe b ∧ (∀ v tr, A.Terminates a v tr ↔ B.Terminates b v tr) ∧ (A.Diverges a ↔ B.Diverges b) ∧
    ∀ tr, A.Observes a tr ↔ B.Observes b tr

/-- The call of `main` (§5.1.2.2.1). -/
def mainCall (q : Pointer) (m : Mem) : safecc.C.Machine.State × Mem := (.call mainType (.ptr q) [] [], m)

section
variable {chk : Bool} {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

theorem main_rel {m m' : Mem} {q : Pointer} (hq : PtrR id m.allocs.length q q) (hr : R (ctx := ctx) (ctx' := ctx') {}
    id m m') :
    Rel chk used gs ctx ctx' (mainCall q m) (mainCall q m') :=
  .inl ⟨id, hr, .call (fty := mainType) (ps := []) (W := .main) ⟨rfl, fun r ps' va e => by cases e; exact ⟨rfl, rfl⟩⟩
    ⟨q, rfl, hq⟩ trivial trivial .nil⟩
end

/-- **The lowered program behaves as the core program** on a target with registers of 32 bits: `lowered chk p` is the
program without 64-bit integers, with checks at run time (`chk`) or without.

If the core program does not fail, the lowered one does not either, and it does the same (`Behaves`). "Does not fail"
means that the C machine never faults from the call of `main` on:
* In the plain semantics (`cLTS`) every undefined behaviour is a fault, and so is running out of memory.
* In the checked semantics (`cChecked`) undefined arithmetic (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4) is no
  fault but an end of the program with the status 134; everything else undefined is a fault, and so is running out of
  memory.

What is asked besides that: the program is one for which the lowering is proved (`okProg`), its names and tags are not
those of the lowering, and the lowered program starts on the platform `userPlatform t p pf chk`, which has as much less
memory than `pf` as its additional functions may need. That the core program starts there too, `p` with functions in
front that it does not call (`withAdded`), and the lowered one on `pf`, is a conclusion. -/
theorem lowered_behaves {chk : Bool} {t : Target} (ht : t ∈ Target.all) {p : Program} (hc : changes t p = true)
    (hok : okProg t.dataModel p = true) (h1 : ∀ d ∈ p.composites, d.tag ≠ tag)
    (h2 : ((lowered t.dataModel chk p).funs.map (·.name)).Nodup) {pf : Platform} {top code : Nat} (hp : pf.place =
        .stack top code)
    (htop : top ≤ 2 ^ t.xlen) (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ (top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ pf.floor)) {ctx :
        Ctx Stmt}
    {m : Mem} {q : Pointer} (hs : startProgram t (lowered t.dataModel chk p) (userPlatform t p pf chk) = .ok (ctx, m,
        q)) :
    ∃ ctx0 ctx1 m', startProgram t (withAdded t p chk) (userPlatform t p pf chk) = .ok (ctx0, m, q) ∧
      startProgram t (lowered t.dataModel chk p) pf = .ok (ctx1, m', q) ∧
      ((cLTS ctx0).Safe (mainCall q m) → Behaves (cLTS ctx0) (cLTS ctx1) (mainCall q m) (mainCall q m')) ∧
      (chk = true → (cChecked ctx0).Safe (mainCall q m) → Behaves (cChecked ctx0) (cChecked ctx1) (mainCall q m)
          (mainCall q m')) := by
  have hx : t.xlen < 64 := by unfold changes at hc; simp at hc; exact hc.1
  obtain ⟨hd, hx⟩ := target_narrow t ht hx
  rw [hd] at h2 hs ⊢
  obtain ⟨ctx0, ctx1, h3, -, h4, hq, h5, h6, h7⟩ := low_room hd hx hc hok h1 h2 hp htop hdev hs
  have : Spare False {} (usedBy chk p) (gens .ilp32 p) ctx0 ctx1 := ⟨.inr ⟨rfl, h7⟩⟩
  refine ⟨ctx0, ctx1, _, h3, h4, fun hsafe => ?_, fun hchk hsafe => ?_⟩
  · exact (machSim h5).preserves (cLTS_eventsGrow ctx1) (main_rel hq h6) hsafe
  · subst hchk
    exact (checkedSim h5).preserves (cChecked_eventsGrow ctx1) (main_rel hq h6) hsafe

theorem Behaves.refl {A : LTS} {a : A.S} (h : A.Safe a) : Behaves A A a a := ⟨h, fun _ _ => .rfl, .rfl, fun _ => .rfl⟩

/-- The program that the target takes has the objects of the core program at the same addresses. -/
theorem LowerOk.globals {chk : Bool} {t : Target} (ht : t ∈ Target.all) {p prog : Program} (h : LowerOk t chk p prog)
    (hw : changes t p = true → okProg t.dataModel p = true) {pf : Platform} {top code : Nat} (hp : pf.place = .stack top code)
    (htop : top ≤ 2 ^ t.xlen) (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ (top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ pf.floor))
    {ctx ctx0 : Ctx Stmt} {m m0 : Mem} {q q0 : Pointer} (hs : startProgram t prog (userPlatform t p pf chk) = .ok (ctx, m, q))
    (hs0 : startProgram t (withAdded t p chk) (userPlatform t p pf chk) = .ok (ctx0, m0, q0)) :
    ctx0.globals = ctx.globals := by
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl, h1, h2⟩
  · have e : withAdded t prog chk = prog := by simp [withAdded, addedFuns, hc, Fp.withFuns]
    rw [e, hs] at hs0
    cases hs0; rfl
  · have hx : t.xlen < 64 := by unfold changes at hc; simp at hc; exact hc.1
    obtain ⟨hd, hx⟩ := target_narrow t ht hx
    have hok := hw hc
    rw [hd] at h2 hs
    obtain ⟨c0, c1, h3, hgl, -⟩ := low_room hd hx hc hok h1 h2 hp htop hdev hs
    rw [h3] at hs0
    cases hs0; exact hgl

/-- `lowered_behaves` for any program that the target takes for `p`, changed or not. -/
theorem LowerOk.behaves {chk : Bool} {t : Target} (ht : t ∈ Target.all) {p prog : Program} (h : LowerOk t chk p prog)
    (hw : changes t p = true → okProg t.dataModel p = true) {pf : Platform} {top code : Nat} (hp : pf.place = .stack top code)
    (htop : top ≤ 2 ^ t.xlen) (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ (top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ pf.floor))
    {ctx : Ctx Stmt} {m : Mem} {q : Pointer} (hs : startProgram t prog (userPlatform t p pf chk) = .ok (ctx, m, q)) :
    ∃ ctx0 ctx1 m', startProgram t (withAdded t p chk) (userPlatform t p pf chk) = .ok (ctx0, m, q) ∧
      startProgram t prog pf = .ok (ctx1, m', q) ∧
      ((cLTS ctx0).Safe (mainCall q m) → Behaves (cLTS ctx0) (cLTS ctx1) (mainCall q m) (mainCall q m')) ∧
      (chk = true → (cChecked ctx0).Safe (mainCall q m) →
        Behaves (cChecked ctx0) (cChecked ctx1) (mainCall q m) (mainCall q m')) := by
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl, h1, h2⟩
  · have e : withAdded t prog chk = prog := by simp [withAdded, addedFuns, hc, Fp.withFuns]
    have e2 : userPlatform t prog pf chk = pf := by simp [userPlatform, hc]
    rw [e2] at hs ⊢
    rw [e]
    exact ⟨ctx, ctx, m, hs, hs, .refl, fun _ => .refl⟩
  · exact lowered_behaves ht hc (hw hc) h1 h2 hp htop hdev hs

/-- **The program that the compiler takes behaves as the program**, on any target and with no condition on its run: `forTarget_room` for a
program that need not end. For a program that the lowering does not change the two are the same. -/
theorem forTarget_behaves {t : Target} (ht : t ∈ Target.all) {p p' : Program} (h : forTarget t p = .ok p')
    (hw : changes t p = true → okProg t.dataModel p = true) {pf : Platform} {top code : Nat} (hp : pf.place = .stack top code)
    (htop : top ≤ 2 ^ t.xlen) (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ (top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ pf.floor))
    {ctx : Ctx Stmt} {m : Mem} {q : Pointer} (hs : startProgram t p' (userPlatform t p pf) = .ok (ctx, m, q)) :
    ∃ ctx0 ctx1 m', startProgram t (withAdded t p) (userPlatform t p pf) = .ok (ctx0, m, q) ∧
      startProgram t p' pf = .ok (ctx1, m', q) ∧
      ((cLTS ctx0).Safe (mainCall q m) → Behaves (cLTS ctx0) (cLTS ctx1) (mainCall q m) (mainCall q m')) := by
  obtain ⟨ctx0, ctx1, m', a1, a2, a3, -⟩ := (forTarget_lower ht h).behaves ht hw hp htop hdev hs
  exact ⟨ctx0, ctx1, m', a1, a2, a3⟩

end safecc.Front.Wide
