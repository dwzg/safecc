-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Correct
import safecc.Front.Elab.Link
import safecc.Front.Sem.ElabStart

/-!
# The functions in the programs that the elaborator gives

`fp_correct` for the core program that `elabProgram` gives: it has the
functions its floating-point operations use (`elabProgram_needed`), and
start-up puts them where the program calls them (`startProgram_linked`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

/-- The program that `elabProgram` gives contains the functions that it
uses and those that they call. -/
theorem elabProgram_needed {t : Target} {tus : List (String × Ast.TransUnit)} {guard conv : Bool}
    {p p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard conv = .ok p)
    (h0 : Elab.elabUnits t.dataModel tus guard conv = .ok (p0, used)) :
    ∀ fd ∈ needed used, fd ∈ p.funs := by
  unfold Elab.elabProgram at h
  simp only [h0, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · rename_i hu
    have : used = [] := by simpa using hu
    subst this
    intro fd hfd
    have e : needed [] = [] := by decide +kernel
    rw [e] at hfd; cases hfd
  · split at h
    · cases h
    · cases h
      intro fd hfd
      exact List.mem_append_left _ hfd

theorem storeBytes_keep {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m'.limit = m.limit ∧
      ∀ i : Nat, (m'.allocs[i]?).map (·.base) = (m.allocs[i]?).map (·.base) := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i x _
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  cases h
  refine ⟨rfl, fun i => ?_⟩
  simp only [List.getElem?_set]
  split
  · rename_i hi
    subst hi
    rw [ha]
    split <;> simp_all
  · rfl

/-- After program start-up (§5.1.2.2.1) every function of the program is
at its pointer, and the addresses of the memory fit in a pointer. -/
theorem startProgram_linked {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt} {m : Mem}
    {mainPtr : Pointer} (ht : t.xlen ≤ 8 * t.dataModel.sizeofPointer)
    (hn : (prog.funs.map (·.name)).Nodup) (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.dm = t.dataModel ∧ Base ctx m ∧ ∀ fd ∈ prog.funs, Linked ctx fd.name fd := by
  unfold startProgram initProgram startup at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i v hv
  split at hv
  · cases hv
  rename_i w hw
  split at hw
  · cases hw
  rename_i E hE
  split at hw
  · cases hw
  split at hw
  · cases hw
  rename_i g1 hg1
  split at hw
  · cases hw
  rename_i r hr
  split at hw
  · cases hw
  rename_i m2 hm2
  split at hw
  · cases hw
  rename_i m3 hm3
  cases hw
  cases hv
  split at h
  rotate_left
  · cases h
  cases h
  have l1 : g1.1.limit ≤ 2 ^ t.xlen := by
    refine Sem.forIn_inv (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) =>
      s.1.limit ≤ 2 ^ t.xlen) _ _ _ _ (fun g _ s r0 hi h0 => ?_) ?_ hg1
    · split at h0
      · split at h0
        · cases h0
          obtain ⟨-, -, -, -, e⟩ := Sem.alloc_fits (by assumption)
          exact ⟨_, rfl, by rw [e]; exact hi⟩
        · cases h0
      · cases h0
    · have : ∀ (l : List (Nat × Nat)) (a : Nat),
          l.foldl (fun l d => if pf.floor ≤ d.1 then min l d.1 else l) a ≤ a := by
        intro l
        induction l with
        | nil => intro a; exact Nat.le_refl _
        | cons d l ih =>
          intro a
          refine Nat.le_trans (ih _) ?_
          dsimp only
          split
          · exact Nat.min_le_left _ _
          · exact Nat.le_refl _
      exact this _ _
  have l2 : r.1.limit = g1.1.limit := by
    refine Sem.forIn_inv (fun s : Mem × List (Ident × Pointer) × List AllocId =>
      s.1.limit = g1.1.limit) _ _ _ _ (fun f _ s r0 hi h0 => ?_) rfl hr
    split at h0
    · cases h0
      obtain ⟨-, -, -, -, e⟩ := Sem.alloc_fits (by assumption)
      exact ⟨_, rfl, e.trans hi⟩
    · cases h0
  obtain ⟨-, hF2, hF3, -⟩ := Sem.forIn_funsG g1.1.allocs prog.funs [] (g1.1, [], []) r
    ⟨⟨[], by simp, by simp⟩, by simp, by simp, fun i a g hle ha _ =>
      absurd (List.getElem?_eq_some_iff.1 ha).1 (Nat.not_lt.2 hle)⟩ (by simpa using hn) hr
  -- the initializers and the read-only objects leave the allocations where they are
  let K (m : Mem) : Prop := m.limit = r.1.limit ∧
    ∀ i : Nat, (m.allocs[i]?).map (·.base) = (r.1.allocs[i]?).map (·.base)
  have k2 : K m2 := by
    refine Sem.forIn_inv K _ _ _ _ (fun g _ s r0 hi h0 => ?_) ⟨rfl, fun _ => rfl⟩ hm2
    split at h0
    · split at h0
      · cases h0
      · rename_i m' hm'
        cases h0
        refine ⟨_, rfl, Sem.forIn_inv K _ _ _ _ (fun i _ s1 r1 hi1 h1 => ?_) hi hm'⟩
        split at h1
        · rename_i m'' hm''
          cases h1
          have key : ∀ {p bs al}, s1.storeBytes p bs al = .ok m'' → K m'' := fun h => by
            obtain ⟨e1, e2⟩ := storeBytes_keep h
            exact ⟨e1.trans hi1.1, fun i => (e2 i).trans (hi1.2 i)⟩
          refine ⟨_, rfl, ?_⟩
          split at hm''
          · exact key hm''
          · split at hm''
            · exact key hm''
            · cases hm''
        · cases h1
    · cases h0
  have k3 : K m3 := by
    refine Sem.forIn_inv K _ _ _ _ (fun g _ s r0 hi h0 => ?_) k2 hm3
    split at h0
    · split at h0
      · cases h0
        refine ⟨_, rfl, hi.1, fun i => ?_⟩
        rw [← hi.2 i]
        simp only [List.getElem?_modify]
        cases s.allocs[i]? <;> simp
        split <;> rfl
      · cases h0; exact ⟨_, rfl, hi⟩
    · cases h0; exact ⟨_, rfl, hi⟩
  refine ⟨rfl, ⟨?_, fun c p hp => ?_⟩, fun fd hfd => ⟨by simpa using hF3 fd (by simpa using hfd)⟩⟩
  · show m3.limit ≤ _
    rw [k3.1, l2]
    exact Nat.le_trans l1 (Nat.pow_le_pow_right (by decide) ht)
  · obtain ⟨id, a, h1, -, h2, h3⟩ := hF2 c p hp
    have := k3.2 id
    rw [h2] at this
    obtain ⟨b, hb, hbb⟩ := Option.map_eq_some_iff.1 this
    exact ⟨id, b, h1, hb, hbb.trans h3⟩

/-- A memory that keeps the functions where they are and its address range
is one the functions can be called in. -/
theorem Base.of_funsAt {ctx : Ctx Stmt} {m : Mem} (h : Sem.FunsAt ctx m)
    (hl : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) : Base ctx m := ⟨hl, h.1⟩

/-- After a call of a function the memory is again one they can be called
in. -/
theorem After.base {ctx : Ctx Stmt} {m m' : Mem} (h : After m m') (hb : Base ctx m) : Base ctx m' := by
  obtain ⟨dead, rfl, -⟩ := h
  refine ⟨hb.limit, fun c p hp => ?_⟩
  obtain ⟨id, a, h1, h2, h3⟩ := hb.funs c p hp
  exact ⟨id, a, h1, by
    show (m.allocs ++ dead)[id]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2, h3⟩

/-- **A program that the elaborator gives computes floating-point
arithmetic as the model says.** For the core program `p` of some
translation units, for either target, started on any platform: the memory
of start-up is one that the functions can be called in (`Base`), and in
every such memory a call of a function `name` that the program uses, for
arguments for which the model gives the value `v` (`Elab.Fp.evalInt`),
returns `v` and leaves the memory as it was (`After`), or finds no room
for an object or a frame. -/
theorem fp_program {t : Target} (ht : t = .rv64 ∨ t = .rv32) {tus : List (String × Ast.TransUnit)}
    {guard : Bool} {p p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard = .ok p)
    (h0 : Elab.elabUnits t.dataModel tus guard = .ok (p0, used))
    (hn : (p.funs.map (·.name)).Nodup) {pf : Platform} {ctx : Ctx Stmt} {m0 : Mem} {mainPtr : Pointer}
    (hs : startProgram t p pf = .ok (ctx, m0, mainPtr)) :
    Base ctx m0 ∧ ∀ {name : String}, name ∈ used → ∀ {k : IntKind} {args : List Int} {v : Int},
      Elab.Fp.evalInt name args = some (k, v) → ∃ ks, (name, k, ks) ∈ sigs ∧ args.length = ks.length ∧
      ((∀ x ∈ ks.zip args, ctx.dm.inRange x.1 x.2) →
        ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some q ∧ ∀ m, Base ctx m → ∃ N,
        (∀ f, N ≤ f → callFun ctx f (.function (.int k) (ks.map .int) false) (.ptr q)
          (List.zipWith Value.int ks args) m = .error .outOfMemory) ∨
        ∃ m', (∀ f, N ≤ f → callFun ctx f (.function (.int k) (ks.map .int) false) (.ptr q)
          (List.zipWith Value.int ks args) m = .ok (.int k v, m')) ∧ After m m') := by
  have hx : t.xlen ≤ 8 * t.dataModel.sizeofPointer := by rcases ht with rfl | rfl <;> decide
  have hd : DmOk t.dataModel := by
    rcases ht with rfl | rfl
    · exact dmOk_lp64
    · exact dmOk_ilp32
  obtain ⟨e, hb, hl⟩ := startProgram_linked hx hn hs
  refine ⟨hb, fun hu k args v hv => ?_⟩
  obtain ⟨ks, h1, h2⟩ := evalInt_sig hv
  exact ⟨ks, h1, h2, fun hr => fp_correct (e ▸ hd)
    (fun fd hfd => hl fd (elabProgram_needed h h0 fd hfd)) hu h1 h2 hr hv⟩

end safecc.Front.Fp
