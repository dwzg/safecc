-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelCorrect
import safecc.Compiler.RegStart

/-!
# Pass 4: the start of a program

Program start-up (§5.1.2, §6.7.9p10) allocates every object below the
address limit, which is at most `2^XLEN`: so the memory is bounded and the
addresses of objects and functions are words. Together with a supported
program (`Select.supported`) this establishes what the simulation of pass 4
needs (`SelCorrect.CtxOK`), and composes it into the theorem for pass 4.
-/

namespace safecc.Compiler.SelStart

open safecc.C (Ident CType Value Pointer Env Ctx Act Mem AllocId Prog Platform MemByte
  Allocation startProgram initProgram mainType DataModel TypeEnv)
open safecc.C.Interp
open SelSim (AddrsOK dmok_all)
open SelCorrect
open RegStart (forIn_inv)

/-- Start-up memory and addresses: bounded below `2^X`. -/
structure SB (X : Nat) (m : Mem) (ps : List (Ident × Pointer)) : Prop where
  bounded : m.Bounded
  limit : m.limit ≤ 2 ^ X
  addrs : AddrsOK X ps

theorem SB.ext {X : Nat} {m m' : Mem} {ps : List (Ident × Pointer)} (h : SB X m ps)
    (hx : Mem.Extends m m') : SB X m' ps :=
  ⟨hx.bounded h.bounded, by rw [hx.limit]; exact h.limit, h.addrs⟩

theorem alloc_addr {m m' : Mem} {kind : safecc.C.AllocKind} {s a : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (hb : m.Bounded)
    (h : m.alloc kind s a ro init = some (m', id)) : m'.allocs[id]!.base < m'.limit := by
  have hx := Mem.alloc_extends h
  obtain ⟨al, ha, -⟩ := Mem.alloc_slot h
  have hq : (al.base, al.size) ∈ m'.places := by
    unfold Mem.places
    exact List.mem_map.2 ⟨al, List.mem_of_getElem? ha, rfl⟩
  have := hx.bounded hb _ hq
  rw [getElem!_pos m'.allocs id (List.getElem?_eq_some_iff.1 ha).1]
  rw [(List.getElem?_eq_some_iff.1 ha).2]
  omega

theorem foldl_min_le (F : Nat) (l : List (Nat × Nat)) (a : Nat) :
    l.foldl (fun l d => if F ≤ d.1 then min l d.1 else l) a ≤ a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    refine Nat.le_trans (ih _) ?_
    show (if F ≤ x.1 then min a x.1 else a) ≤ a
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

/-- The limit of the platform is at most the end of the address space. -/
theorem limit_le (pf : Platform) (a : Nat) : pf.limit a ≤ a := foldl_min_le _ _ _

theorem places_readOnly (m : Mem) (id : AllocId) :
    ({ m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } : Mem).places =
      m.places := by
  apply Mem.places_ext
  · intro i a hi
    simp only [List.getElem?_modify, hi]
    exact ⟨_, rfl, by split <;> rfl, by split <;> rfl⟩
  · intro i hi
    simp [List.getElem?_modify, hi]

theorem startup_sb {dm : DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : SB xlen r.mem (r.globals ++ r.funPtrs) := by
  unfold safecc.C.startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i tenv _
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  -- the objects with static storage duration
  have g1 : SB xlen v1.1 v1.2.1 := by
    refine forIn_inv gs (fun s => SB xlen s.1 s.2.1) ?_ _ _
      ⟨fun q hq => by simp [Mem.places, Mem.empty] at hq, limit_le _ _, fun _ h => by
        simp at h⟩ hv1
    intro g s r hs hf
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        have hx := Mem.alloc_extends hal
        have hlt := alloc_addr hs.bounded hal
        refine ⟨hx.bounded hs.bounded, (by show m'.limit ≤ 2 ^ xlen; rw [hx.limit]; exact hs.limit), fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · show m'.allocs[id]!.base < 2 ^ xlen
          have := hs.limit; rw [← hx.limit] at this; omega
        · exact hs.addrs e he
      · cases hf
    · cases hf
  split at h
  · cases h
  rename_i v2 hv2
  -- the functions
  have g2 : SB xlen v2.1 (v1.2.1 ++ v2.2.1) := by
    refine forIn_inv fs (fun s => SB xlen s.1 (v1.2.1 ++ s.2.1)) ?_ _ _
      ⟨g1.bounded, g1.limit, by simpa [AddrsOK] using g1.addrs⟩ hv2
    intro f s r hs hf
    split at hf
    · rename_i m' id hal
      cases hf
      have hx := Mem.alloc_extends hal
      have hlt := alloc_addr hs.bounded hal
      refine ⟨hx.bounded hs.bounded, (by show m'.limit ≤ 2 ^ xlen; rw [hx.limit]; exact hs.limit), fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hs.addrs e (List.mem_append_left _ he)
      · rcases List.mem_cons.mp he with rfl | he
        · show m'.allocs[id]!.base < 2 ^ xlen
          have := hs.limit; rw [← hx.limit] at this; omega
        · exact hs.addrs e (List.mem_append_right _ he)
    · cases hf
  split at h
  · cases h
  rename_i v3 hv3
  -- the constant initialisers
  have g3 : SB xlen v3 (v1.2.1 ++ v2.2.1) := by
    refine forIn_inv gs (fun s => SB xlen s (v1.2.1 ++ v2.2.1)) ?_ _ _ g2 hv3
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
      · rename_i m' hin
        cases hf
        refine forIn_inv g.init (fun s => SB xlen s (v1.2.1 ++ v2.2.1)) ?_ _ _ hs hin
        intro item s1 r1 hs1 hf1
        split at hf1
        · rename_i m2 hm2
          cases hf1
          split at hm2
          · exact hs1.ext (Mem.storeBytes_extends hm2)
          · split at hm2
            · exact hs1.ext (Mem.storeBytes_extends hm2)
            · cases hm2
        · cases hf1
    · cases hf
  split at h
  · cases h
  rename_i v4 hv4
  -- objects defined `const` become read-only
  have g4 : SB xlen v4 (v1.2.1 ++ v2.2.1) := by
    refine forIn_inv gs (fun s => SB xlen s (v1.2.1 ++ v2.2.1)) ?_ _ _ g3 hv4
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
        refine ⟨?_, hs.limit, hs.addrs⟩
        intro q hq
        have hq' : q ∈ s.places := by rw [← places_readOnly s ‹_›]; exact hq
        exact hs.bounded q hq'
      · cases hf; exact hs
    · cases hf; exact hs
  cases h
  exact g4


theorem foldlM_tenv {dm : DataModel} (f : TypeEnv → safecc.C.CompositeDef → Except safecc.C.Stop TypeEnv)
    (hf : ∀ e d e', f e d = .ok e' → TypeEnv.define dm e d = some e') :
    ∀ (cs : List safecc.C.CompositeDef) (env t : TypeEnv), cs.foldlM f env = .ok t →
      cs.foldlM (fun env d => TypeEnv.define dm env d) env = some t
  | [], env, t, h => by cases h; rfl
  | d :: cs, env, t, h => by
    rw [List.foldlM_cons] at h ⊢
    cases he : f env d with
    | error e => rw [he] at h; cases h
    | ok e' =>
      rw [he] at h
      rw [hf env d e' he]
      exact foldlM_tenv f hf cs e' t h

theorem startup_tenv {dm : DataModel} {xlen : Nat} {cs : List safecc.C.CompositeDef}
    {gs : List safecc.C.GlobalVar} {fs : List Ident} {pf : Platform} {r : safecc.C.Startup}
    (h : safecc.C.startup dm xlen cs gs fs pf = .ok r) : Select.tenvOf dm cs = r.tenv := by
  unfold safecc.C.startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i tenv htenv
  have ht : Select.tenvOf dm cs = tenv := by
    unfold Select.tenvOf
    rw [foldlM_tenv _ (fun e d e' h => by split at h <;> cases h; assumption) cs [] tenv htenv]
  rw [ht]
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl


/-! ## The theorem -/

/-- What start-up gives: the target's data model, the type environment
`Select.tenvOf` builds, the program's functions, memory and addresses
bounded below `2^XLEN`, and `main` among the functions. -/
theorem start_sel {B : Type} {t : safecc.Target} {prog : Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = Select.tenvOf t.dataModel prog.composites ∧
      (∀ fd ∈ ctx.funcs.map (·.2), fd ∈ prog.funs) ∧ SB t.xlen m (ctx.globals ++ ctx.funPtrs) ∧
      ∃ x, (x, p) ∈ ctx.funPtrs := by
  unfold startProgram initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · rename_i hm
    cases h
    refine ⟨rfl, (startup_tenv hsu).symm, fun fd hfd => ?_, startup_sb hsu, _,
      RegSim.mem_of_lookup hm⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hfd
    exact List.mem_reverse.1 (List.of_mem_zip he).2
  · cases h

theorem trProg_eq (t : safecc.Target) (prog : Cfg.Program) :
    Select.trProg t prog =
      Kit.mapProg (Select.trBody t.xlen t.dataModel (Select.tenvOf t.dataModel prog.composites))
        prog := rfl

/-- **Pass 4 is correct.** If the graph program starts up, so does its
selected form, with the same memory; and if the graph program does not
fail, then neither does the selected program, which terminates exactly
when the graph program does, with the same exit status and trace, and
otherwise produces the same trace prefixes. The target must be one of the
supported ones and the program must be supported on it
(`Select.supported`: on RV32, no 64-bit integer in a register). -/
theorem sel_correct {t : safecc.Target} {prog : Cfg.Program} {pf : Platform}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t prog = true)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Cfg.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (Select.trProg t prog) pf = .ok (sctx ctx t.xlen, m, p) ∧
    (Sel.lts (sctx ctx t.xlen)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Cfg.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Sel.lts (sctx ctx t.xlen)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Cfg.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Sel.lts (sctx ctx t.xlen)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Cfg.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Sel.lts (sctx ctx t.xlen)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨hdm, htenv, hfuns, hsb, x, hp⟩ := start_sel h
  refine ⟨by rw [trProg_eq, Kit.startProgram_map, h]; simp only [sctx, hdm, htenv]; rfl, ?_⟩
  have hc : CtxOK ctx t.xlen :=
    { dm := hdm ▸ dmok_all t ht
      funs := fun fd hfd => by
        have := hfuns fd hfd
        simp only [Select.supported, List.all_eq_true] at hsup
        rw [hdm]; exact hsup fd this
      globals := fun e he => hsb.addrs e (List.mem_append_left _ he)
      funPtrs := fun e he => hsb.addrs e (List.mem_append_right _ he) }
  exact sel_sim_correct hc hsb.bounded hsb.limit
    (hsb.addrs _ (List.mem_append_right _ hp)) hsafe

end safecc.Compiler.SelStart
