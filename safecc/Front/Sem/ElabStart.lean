-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabFun
import safecc.Front.Sem.ElabTag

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

With objects of static storage duration (`startProgram_globals`): each
object is a fresh, zero-filled, writable allocation of the size of its
type, distinct from the others and from the functions (§6.2.4p3,
§6.7.9p10), and the memory of start-up is what storing the constant
initializers of the objects, in order, gives (`storeAll`), with the
`const` objects then in read-only storage (`startProgram_globalsRO`,
`markRO`, §6.7.3p6).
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

/-- An allocation appends one allocation, alive, of the kind, size (at
least one byte) and contents asked for, to the memory; its ID is the
number of earlier allocations (§6.2.4p2, §7.22.3p1). -/
theorem alloc_eq {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (h : m.alloc k sz al ro init = some (m', id)) :
    ∃ a : Allocation, m'.allocs = m.allocs ++ [a] ∧ id = m.allocs.length ∧ a.kind = k ∧
      a.size = max sz 1 ∧ a.live = true ∧ a.readOnly = ro ∧
      a.bytes = (init ++ List.replicate (max sz 1) MemByte.uninit).take (max sz 1) := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- An allocation is aligned as asked, ends below the limit of the
memory, which it keeps (§6.2.8p1, `Mem.fits`). -/
theorem alloc_fits {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (h : m.alloc k sz al ro init = some (m', id)) :
    ∃ a : Allocation, m'.allocs[id]? = some a ∧ a.base % max al 1 = 0 ∧
      a.base + a.size < m.limit ∧ m'.limit = m.limit := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Mem.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    exact ⟨Allocation.mk k (m.place k m.slots (max sz 1) (max al 1)) (max sz 1) true ro false
      (List.take (max sz 1) (init ++ List.replicate (max sz 1) MemByte.uninit)),
      by simp, hf.1.1.1, by dsimp only; omega, rfl⟩
  · cases h

/-- What the loop of start-up over the functions keeps, having allocated
the functions `F` after the allocations `A0` (of the objects with static
storage duration): the allocations `A0` stay, each later one is of one
byte, each pointer to a function is at the base of its allocation, after
`A0` (§6.2.4p2), and each function of `F` is at its pointer, its
allocation paired with it in the functions of the context. -/
def StartInvG (A0 : List Allocation) (F : List (Fun Stmt))
    (s : Mem × List (Ident × Pointer) × List AllocId) : Prop :=
  (∃ ext, s.1.allocs = A0 ++ ext ∧ ∀ a ∈ ext, a.size = 1) ∧
  (∀ c p, s.2.1.lookup c = some p →
    ∃ id a, p.prov = .alloc id ∧ A0.length ≤ id ∧ s.1.allocs[id]? = some a ∧ a.base = p.addr) ∧
  (∀ fd ∈ F, ∃ p id, s.2.1.lookup fd.name = some p ∧ p.prov = .alloc id ∧
    (s.2.2.zip F.reverse).lookup id = some fd) ∧
  (∀ id a g, A0.length ≤ id → s.1.allocs[id]? = some a → a.kind = .function g →
    s.2.1.lookup g = some ⟨.alloc id, a.base⟩ ∧ g ∈ F.map (·.name))

/-- The loop of start-up that allocates the functions `G` (one byte each)
after the functions `F` keeps `StartInvG`, for functions of distinct
names (§6.9p3, §6.2.4p2). -/
theorem forIn_funsG (A0 : List Allocation) :
    ∀ (G F : List (Fun Stmt)) (s r : Mem × List (Ident × Pointer) × List AllocId),
    StartInvG A0 F s → ((F ++ G).map (·.name)).Nodup →
    forIn (G.map (·.name)) s (fun f (s : Mem × List (Ident × Pointer) × List AllocId) =>
      match s.1.alloc (AllocKind.function f) 1 1 true with
      | some (m', id) =>
        Except.ok (ForInStep.yield
          (m', (f, ({ prov := Provenance.alloc id, addr := m'.allocs[id]!.base } : Pointer))
            :: s.2.1, id :: s.2.2))
      | _ => (Except.error Stop.outOfMemory : Except Stop _)) = .ok r →
    StartInvG A0 (F ++ G) r
  | [], F, s, r, hi, _, h => by cases h; simpa using hi
  | g :: G, F, s, r, hi, hn, h => by
    simp only [List.map_cons, List.forIn_cons] at h
    split at h
    · rename_i m' id ha
      obtain ⟨a, hal, hid, hkd, hsz, -⟩ := alloc_eq ha
      obtain ⟨ext, he, hext⟩ := hi.1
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
      have hnd : ∀ fd ∈ F, fd.name ≠ g.name := by
        intro fd hfd heq
        rw [List.map_append, List.map_append] at hn
        have := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.2
        exact this _ (List.mem_map_of_mem hfd) _ (by simp) heq
      refine forIn_funsG A0 G (F ++ [g]) _ r ⟨⟨ext ++ [a], by rw [hal, he]; simp, ?_⟩, ?_, ?_, ?_⟩ hn h
      rotate_left 3
      · intro i b g' hle hb hk
        rw [hal] at hb
        by_cases hi' : i < s.1.allocs.length
        · rw [List.getElem?_append_left hi'] at hb
          obtain ⟨h1, h2⟩ := hi.2.2.2 i b g' hle hb hk
          obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 h2
          refine ⟨?_, List.mem_map_of_mem (List.mem_append_left _ hfd)⟩
          rw [List.lookup_cons, beq_eq_false_iff_ne.2 (hnd fd hfd)]
          exact h1
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi')] at hb
          have hlt := (List.getElem?_eq_some_iff.1 hb).1
          simp only [List.length_singleton] at hlt
          obtain e : i = s.1.allocs.length := by omega
          rw [e, Nat.sub_self] at hb
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          rw [hkd] at hk
          cases hk
          refine ⟨?_, by simp⟩
          rw [e, ← hid]
          simp [hget!]
      · intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hext b hb
        · rw [hsz]; rfl
      · intro c p hp
        simp only [List.lookup_cons] at hp
        split at hp
        · cases hp
          refine ⟨id, a, rfl, ?_, hget, by rw [hget!]⟩
          rw [hid, he, List.length_append]
          exact Nat.le_add_right _ _
        · obtain ⟨i, b, hpi, hle, hb, hbase⟩ := hi.2.1 c p hp
          exact ⟨i, b, hpi, hle, (hold i b hb).1, hbase⟩
      · intro fd hfd
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.zip_cons_cons, List.mem_append, List.mem_singleton] at hfd ⊢
        rcases hfd with hfd | rfl
        · obtain ⟨p, i, hp, hpi, hl⟩ := hi.2.2.1 fd hfd
          obtain ⟨j, b, hpj, -, hb, -⟩ := hi.2.1 _ p hp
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

/-- The loop of start-up that allocates the functions `G` (one byte each)
after the functions `F` keeps `StartInv`, for functions of distinct
names (§6.9p3, §6.2.4p2). -/
theorem forIn_funs :
    ∀ (G F : List (Fun Stmt)) (s r : Mem × List (Ident × Pointer) × List AllocId),
    StartInv F s → ((F ++ G).map (·.name)).Nodup →
    (∀ id a g, s.1.allocs[id]? = some a → a.kind = .function g →
      s.2.1.lookup g = some ⟨.alloc id, a.base⟩ ∧ g ∈ F.map (·.name)) →
    forIn (G.map (·.name)) s (fun f (s : Mem × List (Ident × Pointer) × List AllocId) =>
      match s.1.alloc (AllocKind.function f) 1 1 true with
      | some (m', id) =>
        Except.ok (ForInStep.yield
          (m', (f, ({ prov := Provenance.alloc id, addr := m'.allocs[id]!.base } : Pointer))
            :: s.2.1, id :: s.2.2))
      | _ => (Except.error Stop.outOfMemory : Except Stop _)) = .ok r →
    StartInv (F ++ G) r ∧ (∀ id a g, r.1.allocs[id]? = some a → a.kind = .function g →
      r.2.1.lookup g = some ⟨.alloc id, a.base⟩) := by
  intro G F s r hi hn hk h
  obtain ⟨⟨ext, he, hext⟩, h2, h3, h4⟩ := forIn_funsG [] G F s r
    ⟨⟨s.1.allocs, rfl, hi.1⟩, fun c p hp => by
      obtain ⟨id, a, h1, h2, h3⟩ := hi.2.1 c p hp
      exact ⟨id, a, h1, Nat.zero_le _, h2, h3⟩, hi.2.2,
      fun id a g _ ha hg => hk id a g ha hg⟩ hn h
  refine ⟨⟨fun a ha => hext a (by simpa [he] using ha), fun c p hp => ?_, h3⟩,
    fun id a g ha hg => (h4 id a g (Nat.zero_le _) ha hg).1⟩
  obtain ⟨id, a, h1, -, h2, h3⟩ := h2 c p hp
  exact ⟨id, a, h1, h2, h3⟩

/-- Allocating the functions keeps the memory well formed. -/
theorem forIn_funs_wf : ∀ (G : List String) (s r : Mem × List (Ident × Pointer) × List AllocId),
    s.1.WF →
    forIn G s (fun f (s : Mem × List (Ident × Pointer) × List AllocId) =>
      match s.1.alloc (AllocKind.function f) 1 1 true with
      | some (m', id) =>
        Except.ok (ForInStep.yield
          (m', (f, ({ prov := Provenance.alloc id, addr := m'.allocs[id]!.base } : Pointer))
            :: s.2.1, id :: s.2.2))
      | _ => (Except.error Stop.outOfMemory : Except Stop _)) = .ok r → r.1.WF
  | [], s, r, hw, h => by cases h; exact hw
  | g :: G, s, r, hw, h => by
    simp only [List.forIn_cons] at h
    split at h
    · rename_i m' id ha
      exact forIn_funs_wf G _ r (Mem.alloc_wf hw ha) h
    · cases h

/-- Allocating the functions keeps the addresses ones a pointer represents. -/
theorem forIn_funs_addrs : ∀ (G : List String) (s r : Mem × List (Ident × Pointer) × List AllocId),
    AddrsOk dm s.1 →
    forIn G s (fun f (s : Mem × List (Ident × Pointer) × List AllocId) =>
      match s.1.alloc (AllocKind.function f) 1 1 true with
      | some (m', id) =>
        Except.ok (ForInStep.yield
          (m', (f, ({ prov := Provenance.alloc id, addr := m'.allocs[id]!.base } : Pointer))
            :: s.2.1, id :: s.2.2))
      | _ => (Except.error Stop.outOfMemory : Except Stop _)) = .ok r → AddrsOk dm r.1
  | [], s, r, hw, h => by cases h; exact hw
  | g :: G, s, r, hw, h => by
    simp only [List.forIn_cons] at h
    split at h
    · rename_i m' id ha
      exact forIn_funs_addrs G _ r (hw.alloc ha) h
    · cases h

theorem startLimit_le (pf : Platform) (top : Nat) : pf.limit top ≤ top := by
  unfold Platform.limit
  generalize pf.devices = l
  induction l generalizing top with
  | nil => exact Nat.le_refl _
  | cons d l ih =>
    simp only [List.foldl_cons]
    split
    · exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
    · exact ih _

/-- The memory of start-up before anything is allocated: its addresses end
at `2^XLEN` or below, and a pointer is as wide as a register
(`Target.ptr_width`). -/
theorem startMem_addrs (t : Target) (pf : Platform) {m : Mem} (hl : m.limit = pf.limit (2 ^ t.xlen))
    (h : m.allocs = []) : AddrsOk t.dataModel m := by
  refine .nil ?_ h
  rw [hl, Nat.mul_comm, t.ptr_width]
  exact startLimit_le pf _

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
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ :=
      forIn_funs prog.funs [] _ r ⟨by simp [Mem.empty], by simp, by simp⟩
      (by simpa using hn) (by simp [Mem.empty]) hr
    simp only [List.nil_append] at h3
    refine ⟨rfl, rfl, rfl, rfl, rfl, hmp,
      ⟨fun a ha => ?_, ⟨h2, h4⟩, forIn_funs_wf _ _ r (by intro a ha; simp [Mem.empty] at ha) hr,
        forIn_funs_addrs _ _ r (startMem_addrs t pf rfl rfl) hr⟩, h3⟩
    rw [h1 a ha]
    exact_mod_cast one_le_maxValue hs
  · cases h

/-! ## Program start-up with objects of static storage duration -/

/-- Store the constant initializer `i` into the object at `p` in `m`
(§6.7.9p4, §6.7.9p10): an integer of its kind's size (§6.2.6.2), or the
address of an object with static storage duration or of a function, with
an offset (§6.6p9), looked up first among the objects `gl`, then among the
functions `fp`. It mirrors the loop of start-up over the initializers. -/
def storeItem (dm : DataModel) (gl fp : List (Ident × Pointer)) (p : Pointer) (m : Mem) :
    InitItem → Except UB Mem
  | .int off k v =>
    m.storeBytes { p with addr := p.addr + off } (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)) 1
  | .addr off x delta =>
    match gl.lookup x <|> fp.lookup x with
    | some q => m.storeBytes { p with addr := p.addr + off }
        (Mem.encodePtr dm.sizeofPointer { q with addr := q.addr + delta }) 1
    | none => .error .invalidDeref

/-- Store the constant initializers `items` of the object at `p`, in
order (§6.7.9p10, §6.7.9p17): `storeItem` for each. -/
def storeItems (dm : DataModel) (gl fp : List (Ident × Pointer)) (p : Pointer) :
    List InitItem → Mem → Except UB Mem
  | [], m => .ok m
  | i :: is, m =>
    match storeItem dm gl fp p m i with
    | .ok m' => storeItems dm gl fp p is m'
    | .error u => .error u

/-- Store the constant initializers of the objects with static storage
duration `G`, one object after another, each at its pointer in `gl`
(§6.2.4p3, §6.7.9p10): what start-up does after it has allocated the
objects and the functions. -/
def storeAll (dm : DataModel) (gl fp : List (Ident × Pointer)) :
    List GlobalVar → Mem → Except UB Mem
  | [], m => .ok m
  | g :: G, m =>
    match gl.lookup g.name with
    | some p =>
      match storeItems dm gl fp p g.init m with
      | .ok m' => storeAll dm gl fp G m'
      | .error u => .error u
    | none => .error .invalidDeref

variable {ctx : Ctx Stmt}

theorem storeItem_small {dm' : DataModel} {gl fp : List (Ident × Pointer)} {p : Pointer} {m m' : Mem}
    {i : InitItem} (hm : Small dm ctx m) (h : storeItem dm' gl fp p m i = .ok m') :
    Small dm ctx m' := by
  cases i with
  | int => exact hm.store h
  | addr off x delta =>
    simp only [storeItem] at h
    split at h
    · exact hm.store h
    · cases h

theorem storeItems_small {dm' : DataModel} {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ {is : List InitItem} {m m' : Mem}, Small dm ctx m →
    storeItems dm' gl fp p is m = .ok m' → Small dm ctx m'
  | [], m, m', hm, h => by cases h; exact hm
  | i :: is, m, m', hm, h => by
    simp only [storeItems] at h
    split at h
    · rename_i m1 h1
      exact storeItems_small (storeItem_small hm h1) h
    · cases h

theorem storeAll_small {dm' : DataModel} {gl fp : List (Ident × Pointer)} :
    ∀ {G : List GlobalVar} {m m' : Mem}, Small dm ctx m →
    storeAll dm' gl fp G m = .ok m' → Small dm ctx m'
  | [], m, m', hm, h => by cases h; exact hm
  | g :: G, m, m', hm, h => by
    simp only [storeAll] at h
    split at h
    · split at h
      · rename_i m1 h1
        exact storeAll_small (storeItems_small hm h1) h
      · cases h
    · cases h

/-- The loop of start-up over the initializers of one object computes
`storeItems`, if each step computes `storeItem`. -/
theorem forIn_storeItems {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ (is : List InitItem) (f : InitItem → Mem → Except Stop (ForInStep Mem)) (m m' : Mem),
    (∀ i m r, f i m = .ok r → ∃ m', r = .yield m' ∧ storeItem dm gl fp p m i = .ok m') →
    forIn is m f = .ok m' → storeItems dm gl fp p is m = .ok m'
  | [], f, m, m', _, h => by simp only [List.forIn_nil] at h; cases h; rfl
  | i :: is, f, m, m', hf, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r hr
    obtain ⟨m1, rfl, h1⟩ := hf i m r hr
    simp only [storeItems, h1]
    exact forIn_storeItems is f m1 m' hf h

/-- The loop of start-up over the initializers of the objects computes
`storeAll`, if each step stores the initializers of its object at its
pointer. -/
theorem forIn_storeAll {gl fp : List (Ident × Pointer)} :
    ∀ (G : List GlobalVar) (f : GlobalVar → Mem → Except Stop (ForInStep Mem)) (m m' : Mem),
    (∀ g m r, f g m = .ok r → ∃ p m', r = .yield m' ∧ gl.lookup g.name = some p ∧
      storeItems dm gl fp p g.init m = .ok m') →
    forIn G m f = .ok m' → storeAll dm gl fp G m = .ok m'
  | [], f, m, m', _, h => by simp only [List.forIn_nil] at h; cases h; rfl
  | g :: G, f, m, m', hf, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r hr
    obtain ⟨p, m1, rfl, hp, h1⟩ := hf g m r hr
    simp only [storeAll, hp, h1]
    exact forIn_storeAll G f m1 m' hf h

/-- A loop whose every step leaves the memory alone leaves it alone: the
marking of read-only objects (§6.7.3p6) when no object is `const`. -/
theorem forIn_keep {α : Type} :
    ∀ (l : List α) (f : α → Mem → Except Stop (ForInStep Mem)) (m m' : Mem),
    (∀ x ∈ l, ∀ m, f x m = .ok (.yield m)) → forIn l m f = .ok m' → m' = m
  | [], f, m, m', _, h => by simp only [List.forIn_nil] at h; cases h; rfl
  | x :: l, f, m, m', hf, h => by
    simp only [List.forIn_cons, bind, Except.bind, hf x List.mem_cons_self] at h
    exact forIn_keep l f m m' (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h

/-- The memory `m` with the object `g` with static storage duration, at
its pointer in `gl`, in read-only storage if it is defined with a
`const`-qualified type, as start-up places it once it is initialized
(§6.7.3p6, footnote 132). -/
def markOne (gl : List (Ident × Pointer)) (m : Mem) (g : GlobalVar) : Mem :=
  if g.readOnly then
    match gl.lookup g.name with
    | some p => protectAt p m
    | none => m
  else m

/-- The memory `m` with the `const` objects of `gs`, at their pointers
in `gl`, in read-only storage, in order (`markOne`, §6.7.3p6). -/
def markRO (gl : List (Ident × Pointer)) (gs : List GlobalVar) (m : Mem) : Mem :=
  gs.foldl (markOne gl) m

/-- The loop of start-up that places the `const` objects in read-only
storage computes `markRO`, if each step does what `markOne` does. -/
theorem forIn_mark (gl : List (Ident × Pointer)) :
    ∀ (l : List GlobalVar) (f : GlobalVar → Mem → Except Stop (ForInStep Mem)) (m m' : Mem),
    (∀ g ∈ l, ∀ m, f g m = .ok (.yield (markOne gl m g))) → forIn l m f = .ok m' →
      m' = markRO gl l m
  | [], f, m, m', _, h => by simp only [List.forIn_nil] at h; cases h; rfl
  | g :: l, f, m, m', hf, h => by
    simp only [List.forIn_cons, bind, Except.bind, hf g List.mem_cons_self] at h
    exact forIn_mark gl l f _ m' (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h

/-- Read-only storage changes no allocation but its being read-only: the
sizes and bases stay, and so the memory stays small (`Small`). -/
theorem protectAt_small {ctx : Ctx Stmt} {m : Mem} (p : Pointer) (h : Small dm ctx m) :
    Small dm ctx (protectAt p m) := by
  unfold protectAt
  split
  · rename_i id _
    refine ⟨fun a ha => ?_, h.2.1.keep (fun i a ha => ?_) (fun i a' ha' hl => ?_), fun a ha => ?_,
      h.2.2.2.of rfl fun a ha => ?_⟩
    rotate_right
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      have hj' : j < m.allocs.length := by simpa using hj
      simp only [List.getElem_modify]
      exact ⟨_, List.getElem_mem hj', by split <;> rfl, by split <;> rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      have hj' : j < m.allocs.length := by simpa using hj
      have := h.1 _ (List.getElem_mem hj')
      simp only [List.getElem_modify]
      split <;> exact this
    · rw [List.getElem?_modify]
      simp only [ha]
      split <;> exact ⟨_, rfl, rfl, rfl⟩
    · have := (List.getElem?_eq_some_iff.1 ha').1
      simp only [List.length_modify] at this
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      have hj' : j < m.allocs.length := by simpa using hj
      have := h.2.2.1 _ (List.getElem_mem hj')
      simp only [List.getElem_modify]
      split <;> exact this
  · exact h

theorem markRO_small {ctx : Ctx Stmt} (gl : List (Ident × Pointer)) :
    ∀ (gs : List GlobalVar) {m : Mem}, Small dm ctx m → Small dm ctx (markRO gl gs m)
  | [], _, h => h
  | g :: gs, m, h => by
    simp only [markRO, List.foldl_cons]
    refine markRO_small gl gs ?_
    unfold markOne
    split
    · split
      · exact protectAt_small _ h
      · exact h
    · exact h

/-- When no object is defined `const`, none is placed in read-only
storage. -/
theorem markRO_none (gl : List (Ident × Pointer)) :
    ∀ (gs : List GlobalVar) (m : Mem), (∀ g ∈ gs, g.readOnly = false) → markRO gl gs m = m
  | [], _, _ => rfl
  | g :: gs, m, h => by
    simp only [markRO, List.foldl_cons, markOne, h g List.mem_cons_self, Bool.false_eq_true,
      ↓reduceIte]
    exact markRO_none gl gs m fun g' hg' => h g' (List.mem_cons_of_mem _ hg')

/-- A loop whose every step yields a state that keeps `I`, from a state
that has it, keeps `I`. -/
theorem forIn_inv {α β : Type} (I : β → Prop) :
    ∀ (l : List α) (f : α → β → Except Stop (ForInStep β)) (s r : β),
    (∀ a ∈ l, ∀ s r, I s → f a s = .ok r → ∃ s', r = .yield s' ∧ I s') → I s →
    forIn l s f = .ok r → I r
  | [], f, s, r, _, hi, h => by simp only [List.forIn_nil] at h; cases h; exact hi
  | a :: l, f, s, r, hf, hi, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r0 hr0
    obtain ⟨s', rfl, hi'⟩ := hf a List.mem_cons_self s r0 hi hr0
    exact forIn_inv I l f s' r (fun b hb => hf b (List.mem_cons_of_mem _ hb)) hi' h

/-- A new allocation has not had its address exposed (TS 6010,
§6.3.2.3p5): nothing has converted a pointer to it to an integer. -/
theorem alloc_unexposed {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId}
    (hx : ∀ (i : AllocId) (a : Allocation), m.allocs[i]? = some a → a.exposed = false)
    (h : m.alloc k sz al ro init = some (m', id)) :
    ∀ (i : AllocId) (a : Allocation), m'.allocs[i]? = some a → a.exposed = false := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro i a ha
    rw [List.getElem?_append] at ha
    split at ha
    · exact hx i a ha
    · simp only [List.getElem?_singleton] at ha
      split at ha
      · cases ha; rfl
      · cases ha
  · cases h

/-- With structure and union types of nonzero size (§6.2.5p20), a
complete object type has at least one byte (§6.5.3.4p2, §6.7.6.2p1:
arrays have at least one element). -/
theorem sizeAlign_posE (hs : PSane dm) {E : TypeEnv} (hE : ∀ ci ∈ E, 0 < ci.size) :
    ∀ (t : CType) {sz al : Nat}, sizeAlign dm E t = some (sz, al) → 0 < sz
  | .void, _, _, h => by simp [sizeAlign] at h
  | .int k, _, _, h => by
    simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hs.sane.pos k
  | .float k, _, _, h => by
    cases k <;> simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at h <;> omega
  | .pointer .., _, _, h => by
    simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hs.ptr
  | .array t n, _, _, h => by
    rw [sizeAlign] at h
    split at h
    · cases h
    split at h
    · rename_i s a ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact Nat.mul_pos (by omega) (sizeAlign_posE hs hE t ht)
    · cases h
  | .function .., _, _, h => by simp [sizeAlign] at h
  | .composite k tag, _, _, h => by
    simp only [sizeAlign, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨ci, hci, rfl, -⟩ := h
    simp only [TypeEnv.find?] at hci
    exact hE ci (List.mem_of_find?_eq_some hci)

/-- Without composites, a complete object type has at least one byte
(§6.2.5p20, §6.5.3.4p2, §6.7.6.2p1: arrays have at least one element). -/
theorem sizeAlign_pos (hs : PSane dm) :
    ∀ (t : CType) {sz al : Nat}, sizeAlign dm [] t = some (sz, al) → 0 < sz :=
  sizeAlign_posE hs (fun _ h => by cases h)

/-- The loop of start-up over the structure and union types defines them
one after the other (`defineAll`, §6.7.2.1). -/
theorem foldlM_define (dm : DataModel) :
    ∀ (l : List CompositeDef) (env E : TypeEnv), defineAll dm l env = some E →
      l.foldlM (m := Except Stop) (init := env) (fun env d =>
        match TypeEnv.define dm env d with
        | some env' => .ok env'
        | none => .error (.stuck s!"invalid composite definition {d.tag}")) = .ok E
  | [], env, E, h => by
    simp only [defineAll, Option.some.injEq] at h
    subst h; rfl
  | d :: l, env, E, h => by
    simp only [defineAll, Option.bind_eq_some_iff] at h
    obtain ⟨env', h1, h2⟩ := h
    simp only [List.foldlM_cons, h1, bind, Except.bind]
    exact foldlM_define dm l env' E h2

/-- The object `g` with static storage duration is, in `m`, at its
pointer in `gl`: an allocation for an object, alive and writable, of the
size of its type and zero-filled (§6.2.4p3, §6.7.9p10). -/
def GlobalAt (dm : DataModel) (E : TypeEnv) (gl : List (Ident × Pointer)) (m : Mem)
    (g : GlobalVar) : Prop :=
  ∃ p id a sz al, gl.lookup g.name = some p ∧ p.prov = .alloc id ∧ m.allocs[id]? = some a ∧
    a.base = p.addr ∧ sizeAlign dm E g.ty = some (sz, al) ∧ a.size = sz ∧
    a.bytes = List.replicate sz (.byte 0 .empty) ∧ a.kind = .object ∧ a.live = true ∧
    a.readOnly = false ∧ a.base % max (Nat.lcm al (max g.align 1)) 1 = 0 ∧ a.base + a.size < m.limit

theorem GlobalAt.mono {E : TypeEnv} {gl gl' : List (Ident × Pointer)} {m m' : Mem}
    {g : GlobalVar} (h : GlobalAt dm E gl m g) (hl : gl'.lookup g.name = gl.lookup g.name)
    (hm : ∀ (i : AllocId) (a : Allocation), m.allocs[i]? = some a → m'.allocs[i]? = some a)
    (hlim : m'.limit = m.limit) :
    GlobalAt dm E gl' m' g := by
  obtain ⟨p, id, a, sz, al, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨p, id, a, sz, al, hl.trans h1, h2, hm id a h3, h4, h5, h6, h7, h8, h9, h10, h11,
    by rw [hlim]; exact h12⟩

/-- What the loop of start-up over the objects with static storage
duration keeps, having allocated the objects `G`: each allocation is no
larger than the largest value of `ptrdiff_t` (§5.2.4.1); each pointer is
to an allocation, of an object of `G`, and distinct objects are distinct
allocations (§6.2.4p2); each object of `G` is at its pointer
(`GlobalAt`). -/
def GlobalsInv (dm : DataModel) (E : TypeEnv) (G : List GlobalVar)
    (s : Mem × List (Ident × Pointer) × List (Ident × AllocId)) : Prop :=
  (∀ a ∈ s.1.allocs, (a.size : Int) ≤ dm.maxValue (pdKind dm)) ∧
  (∀ x p, s.2.1.lookup x = some p →
    x ∈ G.map (·.name) ∧ ∃ id, p.prov = .alloc id ∧ id < s.1.allocs.length) ∧
  (∀ x y p q id, s.2.1.lookup x = some p → s.2.1.lookup y = some q →
    p.prov = .alloc id → q.prov = .alloc id → x = y) ∧
  (∀ g ∈ G, GlobalAt dm E s.2.1 s.1 g)

/-- The loop of start-up that allocates the objects with static storage
duration `G` after the objects `F` keeps `GlobalsInv`, for objects of
distinct names whose sizes are no larger than the largest value of
`ptrdiff_t`, if each step allocates its object zero-filled (§6.7.9p10). -/
theorem forIn_globals (hs : PSane dm) {E : TypeEnv} (hE : ∀ ci ∈ E, 0 < ci.size) :
    ∀ (G F : List GlobalVar)
    (f : GlobalVar → Mem × List (Ident × Pointer) × List (Ident × AllocId) →
      Except Stop (ForInStep (Mem × List (Ident × Pointer) × List (Ident × AllocId))))
    (s r : Mem × List (Ident × Pointer) × List (Ident × AllocId)),
    (∀ g s r, f g s = .ok r → ∃ m' id sz al, sizeAlign dm E g.ty = some (sz, al) ∧
      s.1.alloc .object sz (Nat.lcm al (max g.align 1)) false (List.replicate sz (.byte 0 .empty)) = some (m', id) ∧
      r = .yield (m', (g.name, ⟨.alloc id, m'.allocs[id]!.base⟩) :: s.2.1, (g.name, id) :: s.2.2)) →
    (∀ g ∈ G, ∀ sz al, sizeAlign dm E g.ty = some (sz, al) →
      (sz : Int) ≤ dm.maxValue (pdKind dm)) →
    ((F ++ G).map (·.name)).Nodup → GlobalsInv dm E F s → forIn G s f = .ok r →
    GlobalsInv dm E (F ++ G) r
  | [], F, f, s, r, _, _, _, hi, h => by
    simp only [List.forIn_nil] at h; cases h; simpa using hi
  | g :: G, F, f, s, r, hf, hsz, hn, hi, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r0 hr0
    obtain ⟨m', id, sz, al, hsa, ha, rfl⟩ := hf g s r0 hr0
    have hpos := sizeAlign_posE hs hE g.ty hsa
    have hmax : max sz 1 = sz := by omega
    obtain ⟨a, hal, hid, hk, hasz, hlive, hro, hbytes⟩ := alloc_eq ha
    obtain ⟨a', hfa, hfl⟩ := alloc_fits ha
    rw [hmax] at hasz hbytes
    have hget : m'.allocs[id]? = some a := by
      rw [hal, hid, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hget! : m'.allocs[id]! = a := by
      rw [getElem!_pos m'.allocs id (List.getElem?_eq_some_iff.1 hget).1]
      exact (List.getElem?_eq_some_iff.1 hget).2
    have hold : ∀ (i : AllocId) (b : Allocation), s.1.allocs[i]? = some b →
        m'.allocs[i]? = some b := by
      intro i b hb
      rw [hal, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb
    have hlen : m'.allocs.length = s.1.allocs.length + 1 := by simp [hal]
    have hnd : ∀ g' ∈ F, g'.name ≠ g.name := by
      intro g' hg' heq
      rw [List.map_append] at hn
      exact (List.nodup_append.1 hn).2.2 _ (List.mem_map_of_mem hg') _ (by simp) heq
    have e : F ++ g :: G = (F ++ [g]) ++ G := by simp
    rw [e] at hn ⊢
    refine forIn_globals hs hE G (F ++ [g]) f _ r hf
      (fun g' hg' => hsz g' (List.mem_cons_of_mem _ hg')) hn ⟨?_, ?_, ?_, ?_⟩ h
    · intro b hb
      dsimp only at hb
      rw [hal] at hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hi.1 b hb
      · rw [hasz]; exact hsz g List.mem_cons_self sz al hsa
    · intro x p hp
      dsimp only at hp ⊢
      simp only [List.lookup_cons] at hp
      split at hp
      · rename_i hx
        cases hp
        refine ⟨by simp [beq_iff_eq.1 hx], id, rfl, ?_⟩
        rw [hlen, hid]; exact Nat.lt_succ_self _
      · obtain ⟨hx, i, hpi, hlt⟩ := hi.2.1 x p hp
        refine ⟨by simp only [List.map_append, List.mem_append]; exact .inl hx, i, hpi, ?_⟩
        rw [hlen]; exact Nat.lt_succ_of_lt hlt
    · intro x y p q i hp hq hpi hqi
      dsimp only at hp hq
      simp only [List.lookup_cons] at hp hq
      split at hp <;> split at hq
      · rename_i hx _ hy
        exact (beq_iff_eq.1 hx).trans (beq_iff_eq.1 hy).symm
      · cases hp
        obtain ⟨-, j, hqj, hlt⟩ := hi.2.1 y q hq
        have h1 := Provenance.alloc.inj hpi
        have h2 := Provenance.alloc.inj (hqj.symm.trans hqi)
        rw [h2.trans h1.symm, hid] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · cases hq
        obtain ⟨-, j, hpj, hlt⟩ := hi.2.1 x p hp
        have h1 := Provenance.alloc.inj hqi
        have h2 := Provenance.alloc.inj (hpj.symm.trans hpi)
        rw [h2.trans h1.symm, hid] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · exact hi.2.2.1 x y p q i hp hq hpi hqi
    · intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with hg' | rfl
      · refine (hi.2.2.2 g' hg').mono ?_ hold hfl.2.2
        dsimp only
        rw [List.lookup_cons, beq_eq_false_iff_ne.2 (hnd g' hg')]
      · refine ⟨⟨.alloc id, m'.allocs[id]!.base⟩, id, a, sz, al, by simp, rfl, hget,
          by rw [hget!], hsa, hasz, ?_,
          hk, hlive, hro, ?_, ?_⟩
        · rw [hbytes]
          simp
        · obtain rfl := Option.some.inj (hfa.symm.trans hget); exact hfl.1
        · obtain rfl := Option.some.inj (hfa.symm.trans hget)
          dsimp only; rw [hfl.2.2]; exact hfl.2.1

/-- The objects `gs` with static storage duration of a core program
allocated in `m`, in order, as `allocObjs` allocates those of a
translation unit, with the types `E` (§6.2.4p3, §6.7.9p10). -/
def allocGs (dm : DataModel) (E : TypeEnv) : List GlobalVar → Mem → Option Mem
  | [], m => some m
  | g :: gs, m =>
    match sizeAlign dm E g.ty with
    | some (sz, al) =>
      match m.alloc .object sz (Nat.lcm al (max g.align 1)) false (List.replicate sz (.byte 0 .empty)) with
      | some (m', _) => allocGs dm E gs m'
      | none => none
    | none => none

/-- The loop of start-up over the objects with static storage duration
allocates them as `allocGs` does. -/
theorem forIn_allocGs {E : TypeEnv}
    (f : GlobalVar → Mem × List (Ident × Pointer) × List (Ident × AllocId) →
      Except Stop (ForInStep (Mem × List (Ident × Pointer) × List (Ident × AllocId))))
    (hf : ∀ g s r, f g s = .ok r → ∃ m' id sz al, sizeAlign dm E g.ty = some (sz, al) ∧
      s.1.alloc .object sz (Nat.lcm al (max g.align 1)) false (List.replicate sz (.byte 0 .empty)) = some (m', id) ∧
      r = .yield (m', (g.name, ⟨.alloc id, m'.allocs[id]!.base⟩) :: s.2.1, (g.name, id) :: s.2.2)) :
    ∀ (G : List GlobalVar) (s r : Mem × List (Ident × Pointer) × List (Ident × AllocId)),
      forIn G s f = .ok r → allocGs dm E G s.1 = some r.1
  | [], s, r, h => by
    simp only [List.forIn_nil] at h; cases h; rfl
  | g :: G, s, r, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r0 hr0
    obtain ⟨m', id, sz, al, hsa, ha, rfl⟩ := hf g s r0 hr0
    rw [allocGs, hsa]
    simp only [ha]
    exact forIn_allocGs f hf G _ r h

/-- The loop of start-up over the functions allocates them as
`allocFuns` does. -/
theorem forIn_allocFuns :
    ∀ (G : List String) (s r : Mem × List (Ident × Pointer) × List AllocId),
    forIn G s (fun f (s : Mem × List (Ident × Pointer) × List AllocId) =>
      match s.1.alloc (AllocKind.function f) 1 1 true with
      | some (m', id) =>
        Except.ok (ForInStep.yield
          (m', (f, ({ prov := Provenance.alloc id, addr := m'.allocs[id]!.base } : Pointer))
            :: s.2.1, id :: s.2.2))
      | _ => (Except.error Stop.outOfMemory : Except Stop _)) = .ok r →
    allocFuns G s.1 = some r.1
  | [], s, r, h => by cases h; rfl
  | g :: G, s, r, h => by
    simp only [List.forIn_cons] at h
    split at h
    · rename_i m' id ha
      rw [allocFuns, ha]
      exact forIn_allocFuns G _ r h
    · cases h

/-- Program start-up (§5.1.2.2.1) for a program of functions and objects
with static storage duration, of distinct names, and of structure and
union types that define, one after the other, the type environment `E`
of types of nonzero size (§6.2.5p20, §6.7.2.1): the context has the
target's data model, the types `E`, the
platform and the name of `main`, whose pointer start-up gives; each
function of the program is the core function at its pointer (§6.5.2.2p1).
There is a small memory `m0`, the functions where they are (§6.2.4p2), in
which each object is a distinct, fresh allocation, alive, writable, of the
size of its type and zero-filled (§6.2.4p3, §6.7.9p10), not a function's;
storing the constant initializers of the objects in it, in order, and
then placing the `const` objects in read-only storage (`markRO`,
§6.7.3p6), gives the memory of start-up, which is small too
(§6.7.9p10). No allocation of `m0` has had its address exposed (TS
6010), and each pointer to a function is that of a function of the
program. -/
theorem startProgram_globalsE {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel) {E : TypeEnv}
    (hc : defineAll t.dataModel prog.composites [] = some E) (hpos : ∀ ci ∈ E, 0 < ci.size)
    (hn : (prog.funs.map (·.name)).Nodup) (hgn : (prog.globals.map (·.name)).Nodup)
    (hsz : ∀ g ∈ prog.globals, ∃ sz al, sizeAlign t.dataModel E g.ty = some (sz, al) ∧
      (sz : Int) ≤ t.dataModel.maxValue (pdKind t.dataModel))
    (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = E ∧ ctx.platform = pf ∧
    ctx.mainName = prog.main ∧ ctx.funPtrs.lookup prog.main = some mainPtr ∧
    (∀ fd ∈ prog.funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd) ∧
    ∃ m0, Small t.dataModel ctx m0 ∧
      (∀ g ∈ prog.globals, ∃ p id a sz al, ctx.globals.lookup g.name = some p ∧
        p.prov = .alloc id ∧ m0.allocs[id]? = some a ∧ a.base = p.addr ∧
        sizeAlign t.dataModel E g.ty = some (sz, al) ∧ a.size = sz ∧
        a.bytes = List.replicate sz (.byte 0 .empty) ∧ a.kind = .object ∧ a.live = true ∧
        a.readOnly = false ∧ a.base % max (Nat.lcm al (max g.align 1)) 1 = 0 ∧ a.base + a.size < m0.limit) ∧
      (∀ x p, ctx.globals.lookup x = some p → x ∈ prog.globals.map (·.name)) ∧
      (∀ x y p q id, ctx.globals.lookup x = some p → ctx.globals.lookup y = some q →
        p.prov = .alloc id → q.prov = .alloc id → x = y) ∧
      (∀ x c p q, ctx.globals.lookup x = some p → ctx.funPtrs.lookup c = some q →
        p.prov ≠ q.prov) ∧
      (∃ m2, storeAll t.dataModel ctx.globals ctx.funPtrs prog.globals m0 = .ok m2 ∧
        m = markRO ctx.globals prog.globals m2) ∧
      Small t.dataModel ctx m ∧
      (∀ (id : AllocId) (a : Allocation), m0.allocs[id]? = some a → a.exposed = false) ∧
      (∀ c p, ctx.funPtrs.lookup c = some p → c ∈ prog.funs.map (·.name)) ∧
      (allocGs t.dataModel E prog.globals (emptyMem t.xlen pf)).bind
        (allocFuns (prog.funs.map (·.name))) = some m0 := by
  unfold startProgram initProgram startup at h
  have hf : List.foldlM (fun env d => match TypeEnv.define t.dataModel env d with
      | some env' => Except.ok env'
      | none => Except.error (Stop.stuck (toString "invalid composite definition " ++ toString d.tag)))
      [] prog.composites = Except.ok E := foldlM_define _ _ _ _ hc
  simp only [bind, Except.bind, pure, Except.pure] at h
  erw [hf] at h
  simp only at h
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
  rename_i mp hmp
  cases h
  have hsz' : ∀ g ∈ prog.globals, ∀ sz al, sizeAlign t.dataModel E g.ty = some (sz, al) →
      (sz : Int) ≤ t.dataModel.maxValue (pdKind t.dataModel) := by
    intro g hg sz al ha
    obtain ⟨sz', al', ha', hle⟩ := hsz g hg
    rw [ha] at ha'
    cases ha'
    exact hle
  obtain ⟨hG1, hG2, hG3, hG4⟩ := forIn_globals hs hpos prog.globals [] _ _ g1 (by
      intro g s r0 hr0
      split at hr0
      · split at hr0
        · cases hr0
          exact ⟨_, _, _, _, by assumption, by assumption, rfl⟩
        · cases hr0
      · cases hr0) hsz' (by simpa using hgn) ⟨by simp [Mem.empty], by simp, by simp, by simp⟩ hg1
  obtain ⟨⟨ext, he, hext⟩, hF2, hF3, hF4⟩ := forIn_funsG g1.1.allocs prog.funs [] (g1.1, [], []) r
    ⟨⟨[], by simp, by simp⟩, by simp, by simp, fun i a g hle ha _ =>
      absurd (List.getElem?_eq_some_iff.1 ha).1 (Nat.not_lt.2 hle)⟩ (by simpa using hn) hr
  have hst := forIn_storeAll (dm := t.dataModel) (gl := g1.2.1) (fp := r.2.1) prog.globals _ r.1 m2
    (by
      intro g m0 r0 hr0
      split at hr0
      · rename_i base hb
        split at hr0
        · cases hr0
        · rename_i m' hm'
          cases hr0
          refine ⟨base, m', rfl, hb, forIn_storeItems g.init _ m0 m' ?_ hm'⟩
          intro i m1 r1 hr1
          split at hr1
          · rename_i m'' hm''
            cases hr1
            exact ⟨m'', rfl, by cases i <;> exact hm''⟩
          · cases hr1
      · cases hr0) hm2
  have hidg : ∀ x, (g1.2.2.lookup x).map Provenance.alloc = (g1.2.1.lookup x).map (·.prov) := by
    refine forIn_inv (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) =>
      ∀ x, (s.2.2.lookup x).map Provenance.alloc = (s.2.1.lookup x).map (·.prov))
      _ _ _ _ (fun g _ s r0 hi h0 => ?_) (by simp) hg1
    split at h0
    · split at h0
      · cases h0
        refine ⟨_, rfl, fun x => ?_⟩
        simp only [List.lookup_cons]
        split
        · rfl
        · exact hi x
      · cases h0
    · cases h0
  have e3 := forIn_mark g1.2.1 prog.globals _ m2 m3 (fun g _ m => by
    have hx := hidg g.name
    unfold markOne
    cases hro : g.readOnly
    · simp
    · cases hl : g1.2.2.lookup g.name <;> cases hp : g1.2.1.lookup g.name <;>
        simp only [hl, hp, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq]
          at hx ⊢
      · simp
      · simp [protectAt, ← hx]) hm3
  subst e3
  dsimp only at hmp ⊢
  have hobj : ∀ a ∈ g1.1.allocs, a.kind = .object :=
    forIn_inv (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) =>
      ∀ a ∈ s.1.allocs, a.kind = .object)
      _ _ _ _ (fun g _ s r0 hi h0 => by
        split at h0
        · split at h0
          · cases h0
            obtain ⟨a', hal, -, hk, -⟩ := alloc_eq (by assumption)
            refine ⟨_, rfl, fun b hb => ?_⟩
            rw [hal, List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact hi b hb
            · exact hk
          · cases h0
        · cases h0) (by simp [Mem.empty]) hg1
  have hkind : ∀ id a g, r.1.allocs[id]? = some a → a.kind = .function g →
      r.2.1.lookup g = some ⟨.alloc id, a.base⟩ := by
    intro id a g ha hg
    by_cases hle : g1.1.allocs.length ≤ id
    · exact (hF4 id a g hle ha hg).1
    · rw [he, List.getElem?_append_left (Nat.lt_of_not_le hle)] at ha
      rw [hobj a (List.mem_of_getElem? ha)] at hg
      cases hg
  have hsm : Small t.dataModel
      ({ platform := pf, dm := t.dataModel, tenv := E, globals := g1.snd.fst,
         funPtrs := r.snd.fst, funcs := r.snd.snd.zip prog.funs.reverse,
         mainName := prog.main } : Ctx Stmt) r.1 := by
    refine ⟨fun a ha => ?_, ⟨fun c p hp => ?_, hkind⟩, forIn_funs_wf _ _ r ?_ hr,
      forIn_funs_addrs _ _ r ?_ hr⟩
    rotate_left 2
    rotate_left
    · exact forIn_inv (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) => AddrsOk t.dataModel s.1)
        _ _ _ _ (fun g _ s r0 hi h0 => by
          split at h0
          · split at h0
            · cases h0
              exact ⟨_, rfl, hi.alloc (by assumption)⟩
            · cases h0
          · cases h0) (startMem_addrs t pf rfl rfl) hg1
    rotate_right
    · exact forIn_inv (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) => s.1.WF)
        _ _ _ _ (fun g _ s r0 hi h0 => by
          split at h0
          · split at h0
            · cases h0
              exact ⟨_, rfl, Mem.alloc_wf hi (by assumption)⟩
            · cases h0
          · cases h0) (by intro a ha; simp [Mem.empty] at ha) hg1
    · rw [he, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hG1 a ha
      · rw [hext a ha]
        exact_mod_cast one_le_maxValue hs
    · obtain ⟨id, a, h1, -, h2, h3⟩ := hF2 c p hp
      exact ⟨id, a, h1, h2, h3⟩
  refine ⟨rfl, rfl, rfl, rfl, hmp, by simpa using hF3, r.1, hsm, fun g hg => ?_,
    fun x p hp => by simpa using (hG2 x p hp).1, hG3, ?_, ⟨m2, hst, rfl⟩,
    markRO_small _ _ (storeAll_small hsm hst), ?_, ?_, ?_⟩
  · refine (hG4 g (by simpa using hg)).mono rfl (fun i a hi => ?_) ?_
    · rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
      exact hi
    · refine forIn_inv (fun s : Mem × List (Ident × Pointer) × List AllocId =>
        s.1.limit = g1.1.limit) _ _ _ _ (fun f _ s r0 hi h0 => ?_) rfl hr
      split at h0
      · cases h0
        obtain ⟨-, -, -, -, e⟩ := alloc_fits (by assumption)
        exact ⟨_, rfl, e.trans hi⟩
      · cases h0
  · intro x c p q hp hq heq
    obtain ⟨-, i, hpi, hlt⟩ := hG2 x p hp
    obtain ⟨j, a, hqj, hle, -, -⟩ := hF2 c q hq
    rw [hpi, hqj] at heq
    rw [Provenance.alloc.inj heq] at hlt
    exact absurd (Nat.lt_of_lt_of_le hlt hle) (Nat.lt_irrefl _)

  · refine forIn_inv (fun s : Mem × List (Ident × Pointer) × List AllocId =>
      ∀ (id : AllocId) (a : Allocation), s.1.allocs[id]? = some a → a.exposed = false)
      _ _ _ _ (fun f _ s r0 hi h0 => ?_) (forIn_inv (fun s : Mem × List (Ident × Pointer) ×
        List (Ident × AllocId) =>
      ∀ (id : AllocId) (a : Allocation), s.1.allocs[id]? = some a → a.exposed = false)
      _ _ _ _ (fun g _ s r0 hi h0 => ?_) (by simp [Mem.empty]) hg1) hr
    · split at h0
      · cases h0
        exact ⟨_, rfl, alloc_unexposed hi (by assumption)⟩
      · cases h0
    · split at h0
      · split at h0
        · cases h0
          exact ⟨_, rfl, alloc_unexposed hi (by assumption)⟩
        · cases h0
      · cases h0
  · refine forIn_inv (fun s : Mem × List (Ident × Pointer) × List AllocId =>
      ∀ c p, s.2.1.lookup c = some p → c ∈ prog.funs.map (·.name))
      _ _ _ _ (fun f hf s r0 hi h0 => ?_) (by simp) hr
    split at h0
    · cases h0
      refine ⟨_, rfl, fun c p hp => ?_⟩
      simp only [List.lookup_cons] at hp
      split at hp
      · rename_i hc
        rw [beq_iff_eq.1 hc]; exact hf
      · exact hi c p hp
    · cases h0
  · have h1 := forIn_allocGs (E := E) _ (by
      intro g s r0 hr0
      split at hr0
      · split at hr0
        · cases hr0
          exact ⟨_, _, _, _, by assumption, by assumption, rfl⟩
        · cases hr0
      · cases hr0) prog.globals _ g1 hg1
    have h2 := forIn_allocFuns _ (g1.1, [], []) r hr
    erw [h1]
    exact h2

/-- `startProgram_globalsE` for a program without structure types: the
context has no composites. -/
theorem startProgram_globalsRO {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel) (hc : prog.composites = [])
    (hn : (prog.funs.map (·.name)).Nodup) (hgn : (prog.globals.map (·.name)).Nodup)
    (hsz : ∀ g ∈ prog.globals, ∃ sz al, sizeAlign t.dataModel [] g.ty = some (sz, al) ∧
      (sz : Int) ≤ t.dataModel.maxValue (pdKind t.dataModel))
    (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = [] ∧ ctx.platform = pf ∧
    ctx.mainName = prog.main ∧ ctx.funPtrs.lookup prog.main = some mainPtr ∧
    (∀ fd ∈ prog.funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd) ∧
    ∃ m0, Small t.dataModel ctx m0 ∧
      (∀ g ∈ prog.globals, ∃ p id a sz al, ctx.globals.lookup g.name = some p ∧
        p.prov = .alloc id ∧ m0.allocs[id]? = some a ∧ a.base = p.addr ∧
        sizeAlign t.dataModel [] g.ty = some (sz, al) ∧ a.size = sz ∧
        a.bytes = List.replicate sz (.byte 0 .empty) ∧ a.kind = .object ∧ a.live = true ∧
        a.readOnly = false ∧ a.base % max (Nat.lcm al (max g.align 1)) 1 = 0 ∧ a.base + a.size < m0.limit) ∧
      (∀ x p, ctx.globals.lookup x = some p → x ∈ prog.globals.map (·.name)) ∧
      (∀ x y p q id, ctx.globals.lookup x = some p → ctx.globals.lookup y = some q →
        p.prov = .alloc id → q.prov = .alloc id → x = y) ∧
      (∀ x c p q, ctx.globals.lookup x = some p → ctx.funPtrs.lookup c = some q →
        p.prov ≠ q.prov) ∧
      (∃ m2, storeAll t.dataModel ctx.globals ctx.funPtrs prog.globals m0 = .ok m2 ∧
        m = markRO ctx.globals prog.globals m2) ∧
      Small t.dataModel ctx m ∧
      (∀ (id : AllocId) (a : Allocation), m0.allocs[id]? = some a → a.exposed = false) ∧
      (∀ c p, ctx.funPtrs.lookup c = some p → c ∈ prog.funs.map (·.name)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, m0, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ :=
    startProgram_globalsE hs (E := []) (by rw [hc]; rfl) (fun _ h => by cases h) hn hgn hsz h
  exact ⟨h1, h2, h3, h4, h5, h6, m0, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Program start-up (§5.1.2.2.1) for a program of functions and objects
with static storage duration, of distinct names, none `const`, without
structure types: as `startProgram_globalsRO` says, where no object is
placed in read-only storage, so that storing the constant initializers
of the objects in `m0`, in order, gives the memory of start-up. -/
theorem startProgram_globals {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel) (hc : prog.composites = [])
    (hn : (prog.funs.map (·.name)).Nodup) (hgn : (prog.globals.map (·.name)).Nodup)
    (hro : ∀ g ∈ prog.globals, g.readOnly = false)
    (hsz : ∀ g ∈ prog.globals, ∃ sz al, sizeAlign t.dataModel [] g.ty = some (sz, al) ∧
      (sz : Int) ≤ t.dataModel.maxValue (pdKind t.dataModel))
    (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = [] ∧ ctx.platform = pf ∧
    ctx.mainName = prog.main ∧ ctx.funPtrs.lookup prog.main = some mainPtr ∧
    (∀ fd ∈ prog.funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd) ∧
    ∃ m0, Small t.dataModel ctx m0 ∧
      (∀ g ∈ prog.globals, ∃ p id a sz al, ctx.globals.lookup g.name = some p ∧
        p.prov = .alloc id ∧ m0.allocs[id]? = some a ∧ a.base = p.addr ∧
        sizeAlign t.dataModel [] g.ty = some (sz, al) ∧ a.size = sz ∧
        a.bytes = List.replicate sz (.byte 0 .empty) ∧ a.kind = .object ∧ a.live = true ∧
        a.readOnly = false ∧ a.base % max (Nat.lcm al (max g.align 1)) 1 = 0 ∧ a.base + a.size < m0.limit) ∧
      (∀ x p, ctx.globals.lookup x = some p → x ∈ prog.globals.map (·.name)) ∧
      (∀ x y p q id, ctx.globals.lookup x = some p → ctx.globals.lookup y = some q →
        p.prov = .alloc id → q.prov = .alloc id → x = y) ∧
      (∀ x c p q, ctx.globals.lookup x = some p → ctx.funPtrs.lookup c = some q →
        p.prov ≠ q.prov) ∧
      storeAll t.dataModel ctx.globals ctx.funPtrs prog.globals m0 = .ok m ∧
      Small t.dataModel ctx m ∧
      (∀ (id : AllocId) (a : Allocation), m0.allocs[id]? = some a → a.exposed = false) ∧
      (∀ c p, ctx.funPtrs.lookup c = some p → c ∈ prog.funs.map (·.name)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, m0, h7, h8, h9, h10, h11, ⟨m2, h12, rfl⟩, h13, h14, h15⟩ :=
    startProgram_globalsRO hs hc hn hgn hsz h
  rw [markRO_none _ _ _ hro] at h13 ⊢
  exact ⟨h1, h2, h3, h4, h5, h6, m0, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end safecc.Front.Sem
