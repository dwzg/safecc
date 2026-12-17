-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabFun

/-!
# Program start-up of a program of functions

What the core program start-up (`startProgram`, §5.1.2.2.1) gives for a
program of functions only, without objects of static storage duration
and without structure types (`startProgram_funs`): the context has the
target's data model, no composites and no objects, the platform and the
name of `main`; the memory is small (`Small`): each allocation is one
byte, and each pointer to a function is at its allocation (§6.2.4p2: a
function exists throughout the execution); and each function of the
program is the core function at its pointer.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable {dm : DataModel}

/-- The largest value of `ptrdiff_t` is at least 1 (§7.20.3p2 asks for
at least 65535; a signed type of at least one byte has at least 127). -/
theorem one_le_maxValue (hs : PSane dm) : (1 : Int) ≤ dm.maxValue (pdKind dm) := by
  have hsg := hs.signed
  have hp := hs.sane.pos (pdKind dm)
  generalize pdKind dm = k at hsg hp
  have hw : 2 ≤ dm.width k := by
    cases k <;> simp_all [DataModel.isSigned, DataModel.width, DataModel.charBit] <;> omega
  unfold DataModel.maxValue
  simp only [hsg, ↓reduceIte]
  have : (2 : Nat) ^ 1 ≤ 2 ^ (dm.width k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : (2 : Int) ≤ 2 ^ (dm.width k - 1) := by exact_mod_cast this
  omega

/-- An allocation appends one allocation of at least one byte to the
memory; its ID is the number of earlier allocations (§6.2.4p2). -/
theorem alloc_some {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (h : m.alloc k sz al ro init = some (m', id)) :
    ∃ a : Allocation, m'.allocs = m.allocs ++ [a] ∧ id = m.allocs.length ∧
      a.size = max sz 1 := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl, rfl⟩
  · cases h

/-- What the loop of start-up over the functions keeps, having allocated
the functions `F`: every allocation is of one byte, each pointer to a
function is at the base of its allocation (§6.2.4p2), and each function
of `F` is at its pointer, its allocation paired with it in the functions
of the context. -/
def StartInv (F : List (Fun Stmt)) (s : Mem × List (Ident × Pointer) × List AllocId) : Prop :=
  (∀ a ∈ s.1.allocs, a.size = 1) ∧
  (∀ c p, s.2.1.lookup c = some p →
    ∃ id a, p.prov = .alloc id ∧ s.1.allocs[id]? = some a ∧ a.base = p.addr) ∧
  (∀ fd ∈ F, ∃ p id, s.2.1.lookup fd.name = some p ∧ p.prov = .alloc id ∧
    (s.2.2.zip F.reverse).lookup id = some fd)

/-- The loop of start-up that allocates the functions `G` (one byte each)
after the functions `F` keeps `StartInv`, for functions of distinct
names (§6.9p3, §6.2.4p2). -/
theorem forIn_funs :
    ∀ (G F : List (Fun Stmt)) (s r : Mem × List (Ident × Pointer) × List AllocId),
    StartInv F s → ((F ++ G).map (·.name)).Nodup →
    forIn (G.map (·.name)) s (fun f (s : Mem × List (Ident × Pointer) × List AllocId) =>
      match s.1.alloc (AllocKind.function f) 1 1 true with
      | some (m', id) =>
        Except.ok (ForInStep.yield
          (m', (f, ({ prov := Provenance.alloc id, addr := m'.allocs[id]!.base } : Pointer))
            :: s.2.1, id :: s.2.2))
      | _ => (Except.error Stop.outOfMemory : Except Stop _)) = .ok r →
    StartInv (F ++ G) r
  | [], F, s, r, hi, _, h => by cases h; simpa using hi
  | g :: G, F, s, r, hi, hn, h => by
    simp only [List.map_cons, List.forIn_cons] at h
    split at h
    · rename_i m' id ha
      obtain ⟨a, hal, hid, hsz⟩ := alloc_some ha
      have hget : m'.allocs[id]? = some a := by
        rw [hal, hid, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hget! : m'.allocs[id]! = a := by
        rw [getElem!_pos m'.allocs id (List.getElem?_eq_some_iff.1 hget).1]
        exact (List.getElem?_eq_some_iff.1 hget).2
      have hold : ∀ i b, s.1.allocs[i]? = some b → m'.allocs[i]? = some b ∧ i ≠ id := by
        intro i b hb
        have hi := (List.getElem?_eq_some_iff.1 hb).1
        exact ⟨by rw [hal, List.getElem?_append_left hi]; exact hb,
          by rw [hid]; exact Nat.ne_of_lt hi⟩
      have e : F ++ g :: G = (F ++ [g]) ++ G := by simp
      rw [e] at hn ⊢
      refine forIn_funs G (F ++ [g]) _ r ⟨?_, ?_, ?_⟩ hn h
      · intro b hb
        rw [hal] at hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hi.1 b hb
        · rw [hsz]; rfl
      · intro c p hp
        simp only [List.lookup_cons] at hp
        split at hp
        · cases hp
          exact ⟨id, a, rfl, hget, by rw [hget!]⟩
        · obtain ⟨i, b, hpi, hb, hbase⟩ := hi.2.1 c p hp
          exact ⟨i, b, hpi, (hold i b hb).1, hbase⟩
      · have hnd : ∀ fd ∈ F, fd.name ≠ g.name := by
          intro fd hfd heq
          rw [List.map_append, List.map_append] at hn
          have := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.2
          exact this _ (List.mem_map_of_mem hfd) _ (by simp) heq
        intro fd hfd
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.zip_cons_cons, List.mem_append, List.mem_singleton] at hfd ⊢
        rcases hfd with hfd | rfl
        · obtain ⟨p, i, hp, hpi, hl⟩ := hi.2.2 fd hfd
          obtain ⟨j, b, hpj, hb, -⟩ := hi.2.1 _ p hp
          rw [hpi] at hpj
          cases hpj
          refine ⟨p, i, ?_, hpi, ?_⟩
          · rw [List.lookup_cons, beq_eq_false_iff_ne.2 (hnd fd hfd)]
            exact hp
          · rw [List.lookup_cons, beq_eq_false_iff_ne.2 (hold i b hb).2]
            exact hl
        · exact ⟨⟨.alloc id, a.base⟩, id, by simp [hget], rfl,
            by simp⟩
    · cases h

/-- Program start-up (§5.1.2.2.1) for a program of functions of distinct
names, without objects of static storage duration and without structure
types: the context has the target's data model, no composites, no
objects, the platform and the name of `main`, whose pointer start-up
gives; the memory is small, each function at its pointer (§6.2.4p2: a
function exists throughout the execution); and each function of the
program is the core function at its pointer (§6.5.2.2p1). -/
theorem startProgram_funs {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hg : prog.globals = []) (hc : prog.composites = []) (hn : (prog.funs.map (·.name)).Nodup)
    (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = [] ∧ ctx.globals = [] ∧ ctx.platform = pf ∧
    ctx.mainName = prog.main ∧ ctx.funPtrs.lookup prog.main = some mainPtr ∧
    Small t.dataModel ctx m ∧
    ∀ fd ∈ prog.funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd := by
  unfold startProgram initProgram startup at h
  simp only [hg, hc, bind, Except.bind, List.foldlM_nil, pure, Except.pure, List.forIn_nil] at h
  split at h
  · cases h
  rename_i v hv
  split at hv
  · cases hv
  rename_i w hw
  split at hw
  · cases hw
  split at hw
  · cases hw
  rename_i r hr
  cases hw
  cases hv
  split at h
  · rename_i mp hmp
    cases h
    obtain ⟨h1, h2, h3⟩ :=
      forIn_funs prog.funs [] _ r ⟨by simp [Mem.empty], by simp, by simp⟩
      (by simpa using hn) hr
    simp only [List.nil_append] at h3
    refine ⟨rfl, rfl, rfl, rfl, rfl, hmp, ⟨fun a ha => ?_, h2⟩, h3⟩
    rw [h1 a ha]
    exact_mod_cast one_le_maxValue hs
  · cases h

end safecc.Front.Sem
