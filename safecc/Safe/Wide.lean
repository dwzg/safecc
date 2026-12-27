-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Thm
import safecc.Front.Wide.MachThm

/-!
# The safe profile with 64-bit integers on RV32

`compileSafe_correct` and `compileBounded_correct` are about the program
that the compiler takes. On RV32 that is not the core program if it has
integers of 64 bits, but the one the lowering makes of it (`Wide.lowered`),
and few of those are in the safe profile: it follows assignments object by
object, and a call that gets the address of an object hides one.

Here the check is asked of the core program itself, so the profile is the
same on both targets. That program does not fail in the checked semantics
(`checked_safe`), so the lowered one does what it does
(`Wide.lowered_behaves`), and so does the executable
(`compileChecked_correct`).

The core program has empty functions in front, which nobody calls, at the
addresses of the functions that the lowering adds (`Wide.withAdded`), and
it has as much less memory as those may need (`Wide.userPlatform`).
-/

namespace safecc.Safe

open safecc.C safecc.C.Interp safecc.Front safecc.Compiler

/-- Setting room aside keeps where the stack is. -/
theorem userPlatform_stack (t : Target) (p : Program) (pf : Platform) (top : Nat) (chk : Bool) :
    Stk.stackPlatform (Wide.userPlatform t p (Stk.stackPlatform pf top) chk) top =
      Wide.userPlatform t p (Stk.stackPlatform pf top) chk := by
  unfold Wide.userPlatform
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The devices of a compiled program are above its objects or below its
stack, which are in the address space (as `Front.Sem.compile_devices`, for
any program of the back end). -/
theorem compileCfg_devices {t : Target} {cp : Cfg.Program} {ly : Layout} {o : Compiled} (hc : compileCfg t cp ly = .ok o) :
    o.top ≤ 2 ^ t.xlen ∧ ∀ d ∈ o.pf.devices, 4096 ≤ d.1 ∧ (o.top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ o.pf.floor) := by
  unfold compileCfg at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  simp only at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i hl
  split at hc <;> try cases hc
  rename_i hlay
  split at hc <;> try cases hc
  rename_i hdev
  split at hc <;> try cases hc
  obtain ⟨h1, -, h2, h3⟩ := hlay
  have h6 := (EmitProof.linkProgram_bases hl).2.2
  dsimp only [Layout.platform] at h1 h2 h3 hdev ⊢
  refine ⟨by omega, fun d hd => ?_⟩
  obtain ⟨h4, -, h5⟩ := hdev d hd
  exact ⟨h4, h5.imp (fun h => by omega) (fun h => h)⟩

/-- **The safe profile, from the core program to the executable, with 64-bit
integers on RV32.** As `compileSafe_correct`, where the compiler takes
`prog` for the core program `p` (`Wide.LowerOk`). The check is asked of
`p`, with the empty functions in front (`Wide.withAdded`), and the
behaviour of the process is that of `p`, in the checked semantics: undefined
arithmetic ends it with `trapStatus` (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3,
§6.5.7p4). The one assumption on the execution of `p` is that it does not
run out of memory (§5.2.4.1), of which it has less than the executable, by
what the functions of the lowering may need. For a program that the
lowering does not change, `prog` is `p`, and this is
`compileSafe_correct`. -/
theorem compileSafe_wide {t : Target} {p prog : Program} {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem}
    {q : Pointer} {img : Rv.Elf.Image} {s : Rv.State} {dev : Nat → Nat → Bool} (ht : t ∈ Target.all)
    (hl : Wide.LowerOk t true p prog) (hw : Wide.changes t p = true → Wide.okProg t.dataModel p = true)
    (hchk : check t (Wide.withAdded t p true) dev = .ok ()) (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (h : startProgram t prog (Wide.userPlatform t p (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, q))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    ∃ ctx0, startProgram t (Wide.withAdded t p true) (Wide.userPlatform t p (Stk.stackPlatform o.pf o.top) true) =
        .ok (ctx0, m, q) ∧
      ((∀ n, (cChecked ctx0).run n (Wide.mainCall q m) ≠ .error .outOfMemory) →
        let L := Rv.eflts (o.cfg t)
        L.Safe s ∧
        (∀ v tr, L.Terminates s v tr ↔
          ∃ tr0, (cChecked ctx0).Terminates (Wide.mainCall q m) v tr0 ∧ deviceEvents o.pf tr0 = tr) ∧
        ((cChecked ctx0).Diverges (Wide.mainCall q m) ↔ L.Diverges s) ∧
        (∀ tr, L.Observes s tr ↔
          ∃ tr0, (cChecked ctx0).Observes (Wide.mainCall q m) tr0 ∧ tr <+: deviceEvents o.pf tr0)) := by
  obtain ⟨htop, hd⟩ := compileCfg_devices hc
  obtain ⟨ctx0, ctx1, m', h1, h2, -, h3⟩ := hl.behaves ht hw (pf := Stk.stackPlatform o.pf o.top) rfl htop hd h
  refine ⟨ctx0, h1, fun hroom => ?_⟩
  have hsafe := checked_safe ht hchk
    (fun a s h => (Wide.userPlatform_inDevice t p (Stk.stackPlatform o.pf o.top) true a s).trans (hdev a s h)) h1 hroom
  obtain ⟨b1, b2, b3, b4⟩ := h3 rfl hsafe
  obtain ⟨k1, k2, k3, k4⟩ := compileChecked_correct ht hc h2 b1 hp hs
  refine ⟨k1, fun v tr => (k2 v tr).trans ?_, b3.trans k3, fun tr => (k4 tr).trans ?_⟩
  · exact exists_congr fun tr0 => and_congr_left fun _ => (b2 v tr0).symm
  · exact exists_congr fun tr0 => and_congr_left fun _ => (b4 tr0).symm

/-- **The same with a bound on the memory**: as `compileBounded_correct`. The
bound is asked of the core program, on the platform with as much less
memory as the functions of the lowering may need, and no assumption on the
execution is left. -/
theorem compileBounded_wide {t : Target} {p prog : Program} {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem}
    {q : Pointer} {img : Rv.Elf.Image} {s : Rv.State} {dev : Nat → Nat → Bool} (ht : t ∈ Target.all)
    (hl : Wide.LowerOk t true p prog) (hw : Wide.changes t p = true → Wide.okProg t.dataModel p = true)
    (hchk : check t (Wide.withAdded t p true) dev = .ok ()) (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t (Wide.withAdded t p true) (Wide.userPlatform t p (Stk.stackPlatform o.pf o.top) true) o.top = true)
    (h : startProgram t prog (Wide.userPlatform t p (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, q))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    ∃ ctx0, startProgram t (Wide.withAdded t p true) (Wide.userPlatform t p (Stk.stackPlatform o.pf o.top) true) =
        .ok (ctx0, m, q) ∧
      let L := Rv.eflts (o.cfg t)
      L.Safe s ∧
      (∀ v tr, L.Terminates s v tr ↔
        ∃ tr0, (cChecked ctx0).Terminates (Wide.mainCall q m) v tr0 ∧ deviceEvents o.pf tr0 = tr) ∧
      ((cChecked ctx0).Diverges (Wide.mainCall q m) ↔ L.Diverges s) ∧
      (∀ tr, L.Observes s tr ↔
        ∃ tr0, (cChecked ctx0).Observes (Wide.mainCall q m) tr0 ∧ tr <+: deviceEvents o.pf tr0) := by
  obtain ⟨ctx0, h1, h2⟩ := compileSafe_wide ht hl hw hchk hdev hc h hp hs
  refine ⟨ctx0, h1, h2 (checked_room ht hchk (fun a s h => ?_) (by rw [userPlatform_stack]; exact h1) hb)⟩
  exact (Wide.userPlatform_inDevice t p (Stk.stackPlatform o.pf o.top) true a s).trans (hdev a s h)

end safecc.Safe
