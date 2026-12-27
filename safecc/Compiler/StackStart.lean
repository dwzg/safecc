-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackCall
import safecc.Compiler.EraseStart

/-!
# Pass 8: the start of a program

Start-up (§5.1.2, §6.7.9p10) with the stack oracle (`Placement.stack`)
puts every object and function at a multiple of 16, so the stack pointer
of its allocations is one too (`AI`). The translated program starts up as
the original, with the translated functions (`startProgram_tr`).
-/

namespace safecc.Compiler.StackProof

open safecc.C (Ident CType Ctx Slot Placement AllocId Fun Prog Mem MemByte Pointer Platform
  startProgram)

/-! ## Start-up under the stack oracle -/

/-- A memory of the stack oracle whose allocations lie at multiples of 16,
above the first page and at or above the floor (`Mem.fits`), and whose
objects lie below `top`. -/
structure AI (top : Nat) (m : Mem) : Prop where
  place : ∃ code, m.place = Placement.stack top code
  align : ∀ s ∈ m.slots, s.base % 16 = 0
  below : ∀ a ∈ m.allocs, a.kind = .object → a.base + a.size ≤ top
  low : ∀ s ∈ m.slots, max 4096 m.floor ≤ s.base

/-- The slots of the raw memory that are not functions' lie below `top`. -/
theorem AI.objs {top : Nat} {m : Mem} (h : AI top m) {i : Nat} {s : Slot}
    (hs : m.slots[i]? = some s) (hf : i ∉ Raw.funIds m) : s.base + s.size ≤ top := by
  simp only [Mem.slots, List.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  refine h.below a (List.mem_of_getElem? ha) ?_
  cases hk : a.kind with
  | object => rfl
  | function n =>
    refine absurd (List.mem_map.2 ⟨(a, i), List.mem_filter.2
      ⟨List.mem_zipIdx_iff_getElem?.2 ha, by simp [hk]⟩, rfl⟩) hf

theorem AI.alloc {top : Nat} {m m' : Mem} {kind : safecc.C.AllocKind} {s a : Nat}
    {ro : Bool} {init : List MemByte} {id : AllocId} (h : AI top m)
    (ha : m.alloc kind s a ro init = some (m', id)) : AI top m' := by
  unfold Mem.alloc at ha
  dsimp only at ha
  split at ha
  · rename_i hfit
    cases ha
    refine ⟨h.place, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    rotate_right
    · simp only [Mem.slots, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact h.low x hx
      · subst hx
        simp only [safecc.C.Allocation.slot]
        simp only [Mem.fits, Bool.and_eq_true, decide_eq_true_eq] at hfit
        exact hfit.1.1.2
    · simp only [Mem.slots, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact h.align x hx
      · subst hx
        obtain ⟨code, hp⟩ := h.place
        simp only [safecc.C.Allocation.slot, hp, Placement.stack]
        cases kind <;> exact Nat.mul_mod_left _ _
    · intro hk
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact h.below x hx hk
      · subst hx
        obtain ⟨code, hp⟩ := h.place
        simp only at hk ⊢
        subst hk
        rw [hp] at hfit ⊢
        simp only [Mem.fits, Bool.and_eq_true, decide_eq_true_eq] at hfit
        obtain ⟨⟨⟨-, h4096⟩, -⟩, -⟩ := hfit
        have e1 := Nat.div_mul_le_self (Placement.sp top m.slots - max s 1 - 1) 16
        have e2 : Placement.sp top m.slots ≤ top / 16 * 16 := by
          rw [sp_def]; exact low_le_init _ _
        have e3 := Nat.div_mul_le_self top 16
        simp only [Placement.stack] at h4096 ⊢
        show (Placement.sp top m.slots - max s 1 - 1) / 16 * 16 + max s 1 ≤ top
        have h4096 : max 4096 m.floor ≤ (Placement.sp top m.slots - max s 1 - 1) / 16 * 16 := h4096
        omega
  · cases ha

theorem storeBytes_place {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m'.place = m.place := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl

theorem storeBytes_floor {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m'.floor = m.floor := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl

/-- A store changes the bytes of an allocation only. -/
theorem storeBytes_allocs {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') :
    ∀ a ∈ m'.allocs, ∃ b ∈ m.allocs, a.kind = b.kind ∧ a.base = b.base ∧ a.size = b.size := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i c hc
  split at h
  · cases h
  cases h
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with ha | rfl
  · exact ⟨a, ha, rfl, rfl, rfl⟩
  · exact ⟨c, List.mem_of_getElem? hc, rfl, rfl, rfl⟩

theorem AI.store {top : Nat} {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : AI top m) (hs : m.storeBytes p bs al = .ok m') : AI top m' :=
  ⟨by rw [storeBytes_place hs]; exact h.place, by rw [Erase.storeBytes_slots hs]; exact h.align,
    fun a ha hk => by
      obtain ⟨b, hb, e1, e2, e3⟩ := storeBytes_allocs hs a ha
      rw [e2, e3]; exact h.below b hb (e1 ▸ hk),
    by rw [Erase.storeBytes_slots hs, storeBytes_floor hs]; exact h.low⟩

theorem AI.readOnly {top : Nat} {m : Mem} (h : AI top m) (id : AllocId) :
    AI top { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } :=
  ⟨h.place, by rw [Erase.slots_readOnly]; exact h.align, fun a ha hk => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
      simp only [List.getElem_modify] at e
      have hm : m.allocs[j]'(by simpa using hj) ∈ m.allocs := List.getElem_mem _
      have hb := h.below _ hm
      split at e <;> subst e <;> exact hb hk,
    by rw [Erase.slots_readOnly]; exact h.low⟩

/-- An invariant of start-up: one that holds of the empty memory and that
allocation, stores and making objects read-only keep (§5.1.2, §6.7.9p10). -/
theorem startup_inv {dm : safecc.C.DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (P : Mem → Prop)
    (h0 : ∀ l, P { Mem.empty xlen pf.place with limit := l, floor := pf.floor, devs := pf.devices })
    (ha : ∀ {m m' : Mem} {kind : safecc.C.AllocKind} {s a : Nat} {ro : Bool}
      {init : List MemByte} {id : AllocId}, P m → m.alloc kind s a ro init = some (m', id) → P m')
    (hs : ∀ {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat},
      P m → m.storeBytes p bs al = .ok m' → P m')
    (hr : ∀ {m : Mem} (id : AllocId), P m →
      P { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } })
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : P r.mem := by
  unfold safecc.C.startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  have g1 : P v1.1 := by
    refine RegStart.forIn_inv gs (fun s => P s.1) ?_ _ _ (h0 _) hv1
    intro g s r hs' hf
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        exact ha hs' hal
      · cases hf
    · cases hf
  split at h
  · cases h
  rename_i v2 hv2
  have g2 : P v2.1 := by
    refine RegStart.forIn_inv fs (fun s => P s.1) ?_ _ _ g1 hv2
    intro f s r hs' hf
    split at hf
    · rename_i m' id hal
      cases hf
      exact ha hs' hal
    · cases hf
  split at h
  · cases h
  rename_i v3 hv3
  have g3 : P v3 := by
    refine RegStart.forIn_inv gs (fun s => P s) ?_ _ _ g2 hv3
    intro g s r hs' hf
    split at hf
    · split at hf
      · cases hf
      · rename_i m' hin
        cases hf
        refine RegStart.forIn_inv g.init (fun s => P s) ?_ _ _ hs' hin
        intro item s1 r1 hs1 hf1
        split at hf1
        · rename_i m2 hm2
          cases hf1
          split at hm2
          · exact hs hs1 hm2
          · split at hm2
            · exact hs hs1 hm2
            · cases hm2
        · cases hf1
    · cases hf
  split at h
  · cases h
  rename_i v4 hv4
  have g4 : P v4 := by
    refine RegStart.forIn_inv gs (fun s => P s) ?_ _ _ g3 hv4
    intro g s r hs' hf
    split at hf
    · split at hf
      · cases hf
        exact hr _ hs'
      · cases hf; exact hs'
    · cases hf; exact hs'
  cases h
  exact g4

theorem startup_ai {dm : safecc.C.DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    {top : Nat} (hp : ∃ code, pf.place = Placement.stack top code)
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : AI top r.mem :=
  startup_inv (AI top)
    (fun _ => ⟨hp, fun a ha => by simp [Mem.empty, Mem.slots] at ha,
      fun a ha => by simp [Mem.empty] at ha,
      fun a ha => by simp [Mem.empty, Mem.slots] at ha⟩)
    AI.alloc AI.store (fun id h => h.readOnly id) h

/-- Start-up gives the memory the platform's floor. -/
theorem startup_floor {dm : safecc.C.DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : r.mem.floor = pf.floor := by
  refine startup_inv (fun m => m.floor = pf.floor) (fun _ => rfl) ?_ ?_ (fun _ h => h) h
  · intro m m' _ _ _ _ _ _ hm hal
    unfold Mem.alloc at hal
    dsimp only at hal
    split at hal
    · cases hal; exact hm
    · cases hal
  · intro m m' _ _ _ hm hst
    rw [storeBytes_floor hst]; exact hm

/-- Start-up leaves no frames in use (pass 9). -/
theorem startup_frames {dm : safecc.C.DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : r.mem.frames = 0 := by
  refine startup_inv (fun m => m.frames = 0) (fun _ => rfl) ?_ ?_ (fun _ h => h) h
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

/-- What start-up gives the proof of pass 8. -/
theorem start_stack {B : Type} {t : safecc.Target} {prog : Prog B} {pf : Platform}
    {top : Nat} {ctx : Ctx B} {m : Mem} {p : Pointer}
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p)) :
    AI top m ∧ (∀ e ∈ ctx.funcs, ∃ s : Slot, m.slots[e.1]? = some s ∧ s.live = true) ∧
      (∀ e ∈ ctx.funcs, e.2 ∈ prog.funs) ∧ ctx.dm = t.dataModel ∧
      ctx.tenv = Select.tenvOf t.dataModel prog.composites := by
  obtain ⟨hdm, htenv, hfs, -, -⟩ := SelStart.start_sel h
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
  · cases h
    refine ⟨startup_ai ⟨_, rfl⟩ hsu, fun e he => ?_, fun e he => hfs _ (List.mem_map_of_mem he),
      hdm, htenv⟩
    exact (Erase.startup_si hsu).2 e.1 (List.of_mem_zip he).1
  · cases h

/-! ## The translated program -/

theorem funcs_tr (sz : CType → Nat) (ids : List AllocId) (fs : List Sel.FunDef) :
    (ids.zip fs.reverse).map (fun e => (e.1, Stack.trFun sz e.2)) =
      ids.zip (fs.map (Stack.trFun sz)).reverse := by
  rw [← List.map_reverse, List.zip_map_right]
  rfl

/-- The translated program starts up as the original, with the translated
functions. -/
theorem startProgram_tr (sz : CType → Nat) (t : safecc.Target) (prog : Sel.Program)
    (pf : Platform) :
    startProgram t { prog with funs := prog.funs.map (Stack.trFun sz) } pf =
      (fun (r : Ctx Sel.Graph × Mem × Pointer) => (tctx sz r.1, r.2.1, r.2.2)) <$>
        startProgram t prog pf := by
  have hn : (prog.funs.map (Stack.trFun sz)).map (·.name) = prog.funs.map (·.name) := by
    simp [Stack.trFun, Function.comp_def]
  simp only [startProgram, safecc.C.initProgram, hn]
  cases safecc.C.startup t.dataModel t.xlen prog.composites prog.globals
    (prog.funs.map (·.name)) pf with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    simp only [tctx]
    split <;> simp only [funcs_tr]

end safecc.Compiler.StackProof
