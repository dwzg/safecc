-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.Fast

/-!
# Start-up, for the compiled compiler

`startup` stores the constant initialisers (§6.7.9p10) one after another in
the memory, whose objects are lists of bytes: each store takes time linear
in the size of the object, and an array with an initialiser for every
element time quadratic in its size. `startupFast` keeps the bytes of the
object being initialised in an array. It is proved equal (`startup_eq_fast`),
and the compiler and the interpreters start programs with it.
-/

namespace safecc.C

namespace Mem

/-- The array `arr` with `bs` from index `o` on. -/
def blit : Array MemByte → Nat → List MemByte → Array MemByte
  | arr, _, [] => arr
  | arr, o, b :: bs => blit (arr.setIfInBounds o b) (o + 1) bs

theorem writeAt_cons (l bs : List MemByte) (o : Nat) (b : MemByte) (h : o < l.length) :
    writeAt (l.set o b) (o + 1) bs = writeAt l o (b :: bs) := by
  unfold writeAt
  have h1 : (l.set o b).take (o + 1) = l.take o ++ [b] := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_take, List.length_set] at h1
    by_cases hi : i = o
    · subst hi; simp [Nat.min_eq_left (Nat.le_of_lt h)]
    · rw [List.getElem_take, List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
  rw [h1, List.drop_set_of_lt (by omega), List.length_cons,
    show o + 1 + bs.length = o + (bs.length + 1) by omega]
  simp

theorem blit_toList : ∀ (bs : List MemByte) (arr : Array MemByte) (o : Nat),
    o + bs.length ≤ arr.size → (blit arr o bs).toList = writeAt arr.toList o bs
  | [], arr, o, _ => by simp [blit, writeAt]
  | b :: bs, arr, o, h => by
    simp only [List.length_cons] at h
    rw [blit, blit_toList bs _ _ (by simp; omega), Array.toList_setIfInBounds,
      writeAt_cons _ _ _ _ (by simpa using (by omega : o < arr.size))]

end Mem

namespace FastStart

section Items

variable (dm : DataModel) (look : Ident → Option Pointer) (base : Pointer)

/-- The bytes that the item of a constant initialiser stores, and their
offset (`startup`, §6.7.9p10), if the address in it is that of an object or
a function. -/
def itemBytes : InitItem → Option (Nat × List MemByte)
  | .int off k v => some (off, Mem.encodeInt (dm.sizeOf k) (dm.convert k v))
  | .addr off x delta =>
    (look x).map fun p => (off, Mem.encodePtr dm.sizeofPointer { p with addr := p.addr + delta })

/-- Store an item in the memory, as `startup` does. -/
def storeItem (m : Mem) (i : InitItem) : Except UB Mem :=
  match itemBytes dm look i with
  | some (off, bs) => m.storeBytes { base with addr := base.addr + off } bs 1
  | none => .error .invalidDeref

/-- Store items in the memory one after another. -/
def storeItems : List InitItem → Mem → Except UB Mem
  | [], m => .ok m
  | i :: is, m => storeItem dm look base m i >>= storeItems is

/-- Store items in the bytes `arr` of an object of `size` bytes at `lo`. -/
def blitItems (lo size : Nat) : List InitItem → Array MemByte → Except UB (Array MemByte)
  | [], arr => .ok arr
  | i :: is, arr =>
    match itemBytes dm look i with
    | some (off, bs) =>
      if base.addr + off < lo ∨ lo + size < base.addr + off + bs.length then .error .outOfBounds
      else blitItems lo size is (Mem.blit arr (base.addr + off - lo) bs)
    | none => .error .invalidDeref

/-- `storeItems` with the bytes of the object in an array. -/
def storeItemsFast (is : List InitItem) (m : Mem) : Except UB Mem :=
  match is, base.prov with
  | [], _ => .ok m
  | is, .empty => storeItems dm look base is m
  | is, .alloc id =>
    match m.allocs[id]? with
    | none => storeItems dm look base is m
    | some a =>
      if a.live && a.kind == .object && !a.readOnly && a.bytes.length == a.size then
        match blitItems dm look base a.base a.size is a.bytes.toArray with
        | .ok arr => .ok { m with allocs := m.allocs.set id { a with bytes := arr.toList } }
        | .error e => .error e
      else storeItems dm look base is m

theorem blitItems_eq {m : Mem} {id : AllocId} {a : Allocation} (hp : base.prov = .alloc id)
    (ha : m.allocs[id]? = some a) (hl : a.live = true) (hk : a.kind = .object)
    (hr : a.readOnly = false) : ∀ (is : List InitItem) (arr : Array MemByte), arr.size = a.size →
    storeItems dm look base is { m with allocs := m.allocs.set id { a with bytes := arr.toList } } =
      match blitItems dm look base a.base a.size is arr with
      | .ok arr => .ok { m with allocs := m.allocs.set id { a with bytes := arr.toList } }
      | .error e => .error e
  | [], arr, _ => rfl
  | i :: is, arr, hs => by
    have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
    simp only [storeItems, blitItems, storeItem]
    cases itemBytes dm look i with
    | none => rfl
    | some q =>
      obtain ⟨off, bs⟩ := q
      have hg : (m.allocs.set id { a with bytes := arr.toList })[id]? =
          some { a with bytes := arr.toList } := by simp [hid]
      by_cases hb : base.addr + off < a.base ∨ a.base + a.size < base.addr + off + bs.length
      · simp [Mem.storeBytes, Mem.check, hp, hid, hl, hk, hb, bind, Except.bind]
      · have hw := Mem.blit_toList bs arr (base.addr + off - a.base) (by omega)
        have hsz : (Mem.blit arr (base.addr + off - a.base) bs).size = a.size := by
          rw [← hs, ← Array.length_toList, hw, Mem.writeAt_length _ _ _ (by simpa using (by omega :
            base.addr + off - a.base + bs.length ≤ arr.size)), Array.length_toList]
        have ih := blitItems_eq hp ha hl hk hr is _ hsz
        simp only [hb, ↓reduceIte]
        rw [← ih, hw]
        simp [Mem.storeBytes, Mem.check, hp, hid, hl, hk, hr, hb, bind, Except.bind, Nat.mod_one]

theorem storeItems_eq_fast (is : List InitItem) (m : Mem) :
    storeItems dm look base is m = storeItemsFast dm look base is m := by
  unfold storeItemsFast
  split
  · rfl
  · rfl
  · rename_i id _ hp
    split
    · rfl
    · rename_i a ha
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hl, hk⟩, hr⟩, hs⟩ := hc
        rw [← blitItems_eq dm look base hp ha hl hk hr _ a.bytes.toArray (by simpa using hs)]
        congr 1
        have hid := List.getElem?_eq_some_iff.1 ha
        obtain ⟨h1, h2⟩ := hid
        have : m.allocs.set id { a with bytes := a.bytes.toArray.toList } = m.allocs := by
          have e : ({ a with bytes := a.bytes.toArray.toList } : Allocation) = a := by simp
          rw [e, ← h2]
          exact List.set_getElem_self h1
        rw [this]
      · rfl

/-- The loop of `startup` over the items of an initialiser. -/
theorem items_loop (msg : UB → Stop) : ∀ (is : List InitItem) (m : Mem),
    (forIn is m (fun item (m : Mem) =>
      match (match item with
        | .int off k v => m.storeBytes { prov := base.prov, addr := base.addr + off }
            (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)) 1
        | .addr off x delta =>
          match look x with
          | some p => m.storeBytes { prov := base.prov, addr := base.addr + off }
              (Mem.encodePtr dm.sizeofPointer { prov := p.prov, addr := p.addr + delta }) 1
          | none => .error .invalidDeref : Except UB Mem) with
      | .ok m' => pure (.yield m')
      | .error u => do
        (.error (msg u) : Except Stop PUnit)
        pure (.yield m)) : Except Stop Mem) =
    match storeItems dm look base is m with
    | .ok m' => .ok m'
    | .error u => .error (msg u)
  | [], m => rfl
  | i :: is, m => by
    have h1 : (match i with
        | .int off k v => m.storeBytes { prov := base.prov, addr := base.addr + off }
            (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)) 1
        | .addr off x delta =>
          match look x with
          | some p => m.storeBytes { prov := base.prov, addr := base.addr + off }
              (Mem.encodePtr dm.sizeofPointer { prov := p.prov, addr := p.addr + delta }) 1
          | none => .error .invalidDeref) = storeItem dm look base m i := by
      cases i with
      | int => rfl
      | addr off x delta => simp only [storeItem, itemBytes]; cases look x <;> rfl
    rw [List.forIn_cons, h1]
    simp only [storeItems]
    cases storeItem dm look base m i with
    | error u => rfl
    | ok m' => exact items_loop msg is m'

end Items

end FastStart

open FastStart

/-- `startup` with `storeItemsFast`. -/
def startupFast (dm : DataModel) (xlen : Nat) (composites : List CompositeDef)
    (globalVars : List GlobalVar) (funNames : List Ident) (pf : Platform) :
    Except Stop Startup := do
  let tenv ← composites.foldlM (init := ([] : TypeEnv)) fun env d =>
    match TypeEnv.define dm env d with
    | some env' => .ok env'
    | none => .error (.stuck s!"invalid composite definition {d.tag}")
  if pf.devices.any (fun (b, n) => b < 4096 || (b < pf.floor && pf.floor < b + n)) then
    .error (.stuck
      "device regions must lie at or above address 4096 and on one side of the floor")
  -- allocations stay between the floor and the lowest device region above it
  let mut m := Mem.empty xlen pf.place
  m := { m with limit := pf.limit m.limit, floor := pf.floor, devs := pf.devices }
  let mut globals : List (Ident × Pointer) := []
  let mut ids : List (Ident × AllocId) := []
  for g in globalVars do
    let some (s, a) := sizeAlign dm tenv g.ty | .error (.stuck s!"global {g.name} has no size")
    let some (m', id) := m.alloc .object s (Nat.lcm a (max g.align 1)) false (List.replicate s (.byte 0 .empty))
      | .error .outOfMemory
    m := m'
    globals := (g.name, ⟨.alloc id, m.allocs[id]!.base⟩) :: globals
    ids := (g.name, id) :: ids
  let mut funPtrs : List (Ident × Pointer) := []
  let mut funIds : List AllocId := []
  for f in funNames do
    let some (m', id) := m.alloc (.function f) 1 1 true | .error .outOfMemory
    m := m'
    funPtrs := (f, ⟨.alloc id, m.allocs[id]!.base⟩) :: funPtrs
    funIds := id :: funIds
  -- constant initialisers
  for g in globalVars do
    let some base := globals.lookup g.name | .error (.stuck "global")
    m ← match storeItemsFast dm (fun x => globals.lookup x <|> funPtrs.lookup x) base g.init m with
      | .ok m' => Except.ok m'
      | .error u => .error (.stuck s!"invalid initialiser for {g.name}: {repr u}")
  -- objects defined `const` become read-only once initialised
  for g in globalVars do
    if g.readOnly then
      if let some id := ids.lookup g.name then
        m := { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } }
  return { tenv, globals, funPtrs, funIds, mem := m }

@[csimp] theorem startup_eq_fast : @startup = @startupFast := by
  funext dm xlen cs gs fs pf
  unfold startup startupFast
  refine bind_congr fun tenv => ?_
  split
  · rfl
  refine bind_congr fun s => bind_congr fun s1 => ?_
  refine congrArg (· >>= _) (congrArg (forIn gs s1.1) (funext fun g => funext fun m => ?_))
  cases s.2.1.lookup g.name with
  | none => rfl
  | some base =>
    refine (congrArg (· >>= fun m' => (pure (.yield m') : Except Stop (ForInStep Mem)))
      (items_loop dm (fun x => s.2.1.lookup x <|> s1.2.1.lookup x) base
        (fun u => .stuck s!"invalid initialiser for {g.name}: {repr u}") g.init m)).trans ?_
    rw [storeItems_eq_fast]
    dsimp only
    cases storeItemsFast dm _ base g.init m <;> rfl

/-! `startup_eq_fast` serves the code that is compiled after it. The
functions of `safecc.C.Interp` that start programs were compiled before, so
they get copies, which are the same but for that. -/

/-- `initProgram` with `startupFast`. -/
def initProgramFast {B : Type} (dm : DataModel) (xlen : Nat) (prog : Prog B)
    (pf : Platform := {}) : Except Stop (Ctx B × Mem) := do
  let r ← startupFast dm xlen prog.composites prog.globals (prog.funs.map (·.name)) pf
  let ctx : Ctx B := { platform := pf, dm := dm, tenv := r.tenv, globals := r.globals,
                       funPtrs := r.funPtrs, funcs := r.funIds.zip prog.funs.reverse,
                       mainName := prog.main }
  return (ctx, r.mem)

@[csimp] theorem initProgram_eq_fast : @initProgram = @initProgramFast := by
  funext B dm xlen prog pf
  unfold initProgram initProgramFast
  rw [startup_eq_fast]

/-- `startProgram` with `initProgramFast`. -/
def startProgramFast {B : Type} (t : safecc.Target) (prog : Prog B) (pf : Platform := {}) :
    Except Stop (Ctx B × Mem × Pointer) := do
  let (ctx, m) ← initProgramFast t.dataModel t.xlen prog pf
  let some mainPtr := ctx.funPtrs.lookup prog.main | .error (.stuck "no main function")
  return (ctx, m, mainPtr)

@[csimp] theorem startProgram_eq_fast : @startProgram = @startProgramFast := by
  funext B t prog pf
  unfold startProgram startProgramFast
  rw [initProgram_eq_fast]
  rfl

/-- `runMain` with `startProgramFast`. -/
def runMainFast (t : safecc.Target) (prog : Program) (pf : Platform) (fuel : Nat) :
    Except Stop (Value × Mem) := do
  let (ctx, m, mainPtr) ← startProgramFast t prog pf
  Interp.callFun ctx fuel mainType (.ptr mainPtr) [] m

@[csimp] theorem runMain_eq_fast : @runMain = @runMainFast := by
  funext t prog pf fuel
  unfold runMain runMainFast
  rw [startProgram_eq_fast]

/-- `runProgram` with `runMainFast`. -/
def runProgramFast (t : safecc.Target) (prog : Program) (fuel : Nat := 1000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (v, _) ← runMainFast t prog pf fuel
  exitStatus v

@[csimp] theorem runProgram_eq_fast : @runProgram = @runProgramFast := by
  funext t prog fuel pf
  unfold runProgram runProgramFast
  rw [runMain_eq_fast]

/-- `runTrace` with `runMainFast`. -/
def runTraceFast (t : safecc.Target) (prog : Program) (pf : Platform := {})
    (fuel : Nat := 1000000) : Except Stop (Int × List Event) := do
  let (v, m) ← runMainFast t prog pf fuel
  return (← exitStatus v, m.events.reverse)

@[csimp] theorem runTrace_eq_fast : @runTrace = @runTraceFast := by
  funext t prog pf fuel
  unfold runTrace runTraceFast
  rw [runMain_eq_fast]

/-! ## With the stack allocation oracle

`startup` takes time linear in the number of objects and functions for each
of them: to find where the next one goes, to check that it fits, and to
look up its name. The compiled program starts with the oracle
`Placement.stack`, for which `startupStack` keeps what it needs of the
allocations so far, the allocations in an array and the names in hash
tables. -/

namespace FastStart

/-- Allocations with the oracle `Placement.stack top code`, and what the
oracle and the check that one fits need of them: the lowest base, how many
lie at `code` or above, and a bound on the end of each. -/
structure Allocs (top code : Nat) where
  arr : Array Allocation
  low : Nat
  high : Nat
  above : Nat
  hlow : low = Placement.sp top (arr.toList.map Allocation.slot)
  hhigh : ∀ s ∈ arr.toList.map Allocation.slot, s.base + s.size ≤ high
  habove : above = (arr.toList.map Allocation.slot).countP fun s => code / 16 * 16 ≤ s.base

/-- The memory with the allocations `A`, and otherwise as `m`. -/
def Allocs.mem {top code : Nat} (m : Mem) (A : Allocs top code) : Mem :=
  { m with allocs := A.arr.toList }

theorem sp_le (top : Nat) : ∀ (l : List Slot) (b : Nat),
    l.foldl (fun b s => if s.live then min b s.base else b) b ≤ b ∧
    ∀ s ∈ l, s.live = true →
      l.foldl (fun b s => if s.live then min b s.base else b) b ≤ s.base
  | [], b => ⟨Nat.le_refl _, nofun⟩
  | s :: l, b => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := sp_le top l (if s.live then min b s.base else b)
    refine ⟨Nat.le_trans h1 (by split <;> omega), fun x hx hl => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans h1 (by rw [hl]; simp; omega)
    · exact h2 x hx hl

variable {top code : Nat}

/-- One more allocation, live, at `base`. -/
def Allocs.push (A : Allocs top code) (a : Allocation) (hl : a.live = true) : Allocs top code where
  arr := A.arr.push a
  low := min A.low a.base
  high := max A.high (a.base + a.size)
  above := A.above + if code / 16 * 16 ≤ a.base then 1 else 0
  hlow := by
    simp [Placement.sp, List.foldl_append, A.hlow, Allocation.slot, hl]
  hhigh := by
    intro s hs
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact Nat.le_trans (A.hhigh s hs) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
  habove := by
    rw [Array.toList_push, List.map_append, List.countP_append, ← A.habove]
    simp [List.countP_cons, Allocation.slot]

/-- `Mem.alloc` on `Allocs`: the allocations with the new one, and its
base. -/
def Allocs.alloc (A : Allocs top code) (limit floor : Nat) (kind : AllocKind) (size align : Nat)
    (readOnly : Bool) (bytes : List MemByte) : Option (Allocs top code × Nat) :=
  let size := max size 1
  let align := max align 1
  let base := match kind with
    | .object => (A.low - size - 1) / 16 * 16
    | .function _ => (code / 16 + A.above) * 16
  if base % align == 0 && max 4096 floor ≤ base && base + size + 1 ≤ limit &&
      (base + size < A.low || A.high < base ||
        A.arr.all fun a => !a.live || base + size < a.base || a.base + a.size < base) then
    some (A.push { kind, base, size, live := true, readOnly, exposed := false, bytes } rfl, base)
  else none

theorem alloc_eq (m : Mem) (A : Allocs top code) (hp : m.place = .stack top code)
    (kind : AllocKind) (size align : Nat) (readOnly : Bool) (init : List MemByte) :
    (A.mem m).alloc kind size align readOnly init =
      (A.alloc m.limit m.floor kind size align readOnly
        ((init ++ List.replicate (max size 1) MemByte.uninit).take (max size 1))).map
        fun r => (r.1.mem m, A.arr.size) := by
  have hb : (A.mem m).place kind (A.mem m).slots (max size 1) (max align 1) =
      match kind with
      | .object => (A.low - max size 1 - 1) / 16 * 16
      | .function _ => (code / 16 + A.above) * 16 := by
    show m.place kind _ _ _ = _
    rw [hp, A.hlow, A.habove]
    cases kind <;> rfl
  unfold Mem.alloc Allocs.alloc
  dsimp only
  rw [hb]
  generalize (match kind with
    | .object => (A.low - max size 1 - 1) / 16 * 16
    | .function _ => (code / 16 + A.above) * 16) = base
  have hall : (A.mem m).slots.all (fun a => !a.live || base + max size 1 < a.base ||
      a.base + a.size < base) = (decide (base + max size 1 < A.low) || decide (A.high < base) ||
        A.arr.all fun a => !a.live || base + max size 1 < a.base || a.base + a.size < base) := by
    have h0 : (A.mem m).slots.all (fun a => !a.live || base + max size 1 < a.base ||
        a.base + a.size < base) =
        A.arr.all fun a => !a.live || base + max size 1 < a.base || a.base + a.size < base := by
      simp only [Mem.slots, Allocs.mem, List.all_map, ← Array.all_toList]
      rfl
    rw [h0]
    by_cases h1 : base + max size 1 < A.low
    · simp only [h1, decide_true, Bool.true_or]
      rw [← h0]
      refine List.all_eq_true.2 fun s hs => ?_
      cases hl : s.live
      · rfl
      · have := (sp_le top _ (top / 16 * 16)).2 s hs hl
        have h2 : A.low ≤ s.base := by rw [A.hlow]; exact this
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
        left; omega
    · by_cases h2 : A.high < base
      · simp only [h2, decide_true, Bool.or_true, Bool.true_or]
        rw [← h0]
        refine List.all_eq_true.2 fun s hs => ?_
        have := A.hhigh s hs
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      · simp only [h1, h2, decide_false, Bool.false_or]
  have hfits : (A.mem m).fits base (max size 1) (max align 1) =
      (base % max align 1 == 0 && decide (max 4096 m.floor ≤ base) &&
        decide (base + max size 1 + 1 ≤ m.limit) && (decide (base + max size 1 < A.low) ||
          decide (A.high < base) || A.arr.all fun a =>
            !a.live || base + max size 1 < a.base || a.base + a.size < base)) := by
    rw [← hall]; rfl
  rw [hfits]
  split
  · simp [Allocs.mem, Allocs.push]
  · rfl

/-- No allocation. -/
def Allocs.empty : Allocs top code where
  arr := #[]
  low := top / 16 * 16
  high := 0
  above := 0
  hlow := rfl
  hhigh := by simp
  habove := by simp

/-- `storeItemsFast` in an array of allocations. -/
def storeItemsArr (dm : DataModel) (look : Ident → Option Pointer) (base : Pointer)
    (m : Mem) (is : List InitItem) (arr : Array Allocation) : Except UB (Array Allocation) :=
  match is, base.prov with
  | [], _ => .ok arr
  | is, .empty => (storeItems dm look base is { m with allocs := arr.toList }).map (·.allocs.toArray)
  | is, .alloc id =>
    match arr[id]? with
    | none => (storeItems dm look base is { m with allocs := arr.toList }).map (·.allocs.toArray)
    | some a =>
      if a.live && a.kind == .object && !a.readOnly && a.bytes.length == a.size then
        match blitItems dm look base a.base a.size is a.bytes.toArray with
        | .ok b => .ok (arr.setIfInBounds id { a with bytes := b.toList })
        | .error e => .error e
      else (storeItems dm look base is { m with allocs := arr.toList }).map (·.allocs.toArray)

theorem storeBytes_only {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m' = { m with allocs := m'.allocs } := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

theorem storeItems_only (dm : DataModel) (look : Ident → Option Pointer) (base : Pointer) :
    ∀ (is : List InitItem) (m m' : Mem), storeItems dm look base is m = .ok m' →
      m' = { m with allocs := m'.allocs }
  | [], m, m', h => by cases h; rfl
  | i :: is, m, m', h => by
    simp only [storeItems, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i m1 h1
      have h2 := storeItems_only dm look base is m1 m' h
      unfold storeItem at h1
      split at h1
      · rw [h2, storeBytes_only h1]
      · cases h1

theorem storeItemsArr_eq (dm : DataModel) (look : Ident → Option Pointer) (base : Pointer)
    (m : Mem) (is : List InitItem) (arr : Array Allocation) :
    storeItemsFast dm look base is { m with allocs := arr.toList } =
      (storeItemsArr dm look base m is arr).map fun a => { m with allocs := a.toList } := by
  have hslow : storeItems dm look base is { m with allocs := arr.toList } =
      ((storeItems dm look base is { m with allocs := arr.toList }).map (·.allocs.toArray)).map
        fun a => { m with allocs := a.toList } := by
    cases h : storeItems dm look base is { m with allocs := arr.toList } with
    | error e => rfl
    | ok m' =>
      have := storeItems_only dm look base is _ m' h
      simp only [Except.map]
      rw [this]
  unfold storeItemsFast storeItemsArr
  split
  · rfl
  · exact hslow
  · rename_i id _ hp
    simp only [Array.getElem?_toList]
    cases arr[id]? with
    | none => exact hslow
    | some a =>
      dsimp only
      split
      · cases blitItems dm look base a.base a.size _ a.bytes.toArray with
        | error e => rfl
        | ok b => simp [Except.map]
      · exact hslow

/-! The steps of the four loops of `startup`: one more object, one more
function, the initialiser of an object, and an object that is read-only from
now on. -/

section Steps

variable (dm : DataModel) (tenv : TypeEnv) (m : Mem)

def objStep (g : GlobalVar) (s : Allocs top code × List (Ident × Pointer) × List (Ident × AllocId)) :
    Except Stop (Allocs top code × List (Ident × Pointer) × List (Ident × AllocId)) :=
  match sizeAlign dm tenv g.ty with
  | some (n, a) =>
    match s.1.alloc m.limit m.floor .object n (Nat.lcm a (max g.align 1)) false
        ((List.replicate n (MemByte.byte 0 .empty) ++ List.replicate (max n 1) MemByte.uninit).take
          (max n 1)) with
    | some (A, base) =>
      .ok (A, (g.name, ⟨.alloc s.1.arr.size, base⟩) :: s.2.1, (g.name, s.1.arr.size) :: s.2.2)
    | none => .error .outOfMemory
  | none => .error (.stuck s!"global {g.name} has no size")

def funStep (f : Ident) (s : Allocs top code × List (Ident × Pointer) × List AllocId) :
    Except Stop (Allocs top code × List (Ident × Pointer) × List AllocId) :=
  match s.1.alloc m.limit m.floor (.function f) 1 1 true [MemByte.uninit] with
  | some (A, base) => .ok (A, (f, ⟨.alloc s.1.arr.size, base⟩) :: s.2.1, s.1.arr.size :: s.2.2)
  | none => .error .outOfMemory

def iniStep (globals funs : Std.HashMap Ident Pointer) (g : GlobalVar) (arr : Array Allocation) :
    Except Stop (Array Allocation) :=
  match globals[g.name]? with
  | some base =>
    match storeItemsArr dm (fun x => globals[x]? <|> funs[x]?) base m g.init arr with
    | .ok arr => .ok arr
    | .error u => .error (.stuck s!"invalid initialiser for {g.name}: {repr u}")
  | none => .error (.stuck "global")

def roStep (ids : Std.HashMap Ident AllocId) (g : GlobalVar) (arr : Array Allocation) :
    Array Allocation :=
  if g.readOnly then
    match ids[g.name]? with
    | some id => arr.modify id fun a => { a with readOnly := true }
    | none => arr
  else arr

end Steps

end FastStart

/-- `startup` with the oracle `Placement.stack top pf.code`. -/
def startupStack (dm : DataModel) (xlen : Nat) (composites : List CompositeDef)
    (globalVars : List GlobalVar) (funNames : List Ident) (pf : Platform) (top : Nat) :
    Except Stop Startup := do
  let tenv ← composites.foldlM (init := ([] : TypeEnv)) fun env d =>
    match TypeEnv.define dm env d with
    | some env' => .ok env'
    | none => .error (.stuck s!"invalid composite definition {d.tag}")
  if pf.devices.any (fun (b, n) => b < 4096 || (b < pf.floor && pf.floor < b + n)) then
    .error (.stuck
      "device regions must lie at or above address 4096 and on one side of the floor")
  else
  let e := Mem.empty xlen (Placement.stack top pf.code)
  let m : Mem := { e with limit := pf.limit e.limit, floor := pf.floor, devs := pf.devices }
  let s ← globalVars.foldlM (fun s g => objStep dm tenv m g s)
    ((Allocs.empty : Allocs top pf.code), [], [])
  let s1 ← funNames.foldlM (fun s f => funStep m f s) (s.1, [], [])
  let globalTab := table s.2.1
  let funTab := table s1.2.1
  let idTab := table s.2.2
  let arr ← globalVars.foldlM (fun arr g => iniStep dm m globalTab funTab g arr) s1.1.arr
  let arr := globalVars.foldl (fun arr g => roStep idTab g arr) arr
  return { tenv, globals := s.2.1, funPtrs := s1.2.1, funIds := s1.2.2,
           mem := { m with allocs := arr.toList } }

/-- A loop that always goes on, whose state is an image of that of a fold. -/
theorem forIn_foldlM {α σ τ ε : Type} (ψ : σ → τ) {f : α → τ → Except ε (ForInStep τ)}
    {g : σ → α → Except ε σ} (h : ∀ a s, f a (ψ s) = (g s a).map fun s' => .yield (ψ s')) :
    ∀ (l : List α) (s : σ), forIn l (ψ s) f = (l.foldlM g s).map ψ
  | [], s => rfl
  | a :: l, s => by
    rw [List.forIn_cons, h, List.foldlM_cons]
    cases g s a with
    | error e => rfl
    | ok s' => exact forIn_foldlM ψ h l s'

/-- `forIn_foldlM` for a loop and what follows it. -/
theorem loop_foldlM {α σ τ ε β : Type} (ψ : σ → τ) {f : α → τ → Except ε (ForInStep τ)}
    (g : σ → α → Except ε σ) {k : τ → Except ε β} {l : List α} {t : τ} (s : σ) (ht : t = ψ s)
    (h : ∀ a s, f a (ψ s) = (g s a).map fun s' => .yield (ψ s')) :
    (forIn l t f >>= k) = (l.foldlM g s >>= fun s' => k (ψ s')) := by
  rw [ht, forIn_foldlM ψ h l s]
  cases l.foldlM g s <;> rfl

theorem alloc_base {top code : Nat} {A A' : Allocs top code} {limit floor size align : Nat}
    {kind : AllocKind} {ro : Bool} {bytes : List MemByte} {base : Nat}
    (h : A.alloc limit floor kind size align ro bytes = some (A', base)) :
    (A'.arr.toList[A.arr.size]!).base = base := by
  unfold Allocs.alloc at h
  dsimp only at h
  generalize (match kind with
    | .object => (A.low - max size 1 - 1) / 16 * 16
    | .function _ => (code / 16 + A.above) * 16) = b at h
  split at h
  · cases h
    simp [Allocs.push]
  · cases h

theorem startup_stack (dm : DataModel) (xlen : Nat) (cs : List CompositeDef)
    (gs : List GlobalVar) (fs : List Ident) (pf : Platform) (top : Nat) :
    startup dm xlen cs gs fs { pf with place := .stack top pf.code } =
      startupStack dm xlen cs gs fs pf top := by
  rw [startup_eq_fast]
  unfold startupFast startupStack
  refine bind_congr fun tenv => ?_
  by_cases hd : (pf.devices.any fun (b, n) =>
      b < 4096 || (b < pf.floor && pf.floor < b + n)) = true
  · simp only [hd, ↓reduceIte]; rfl
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  let m : Mem := { Mem.empty xlen (Placement.stack top pf.code) with
    limit := pf.limit (Mem.empty xlen (Placement.stack top pf.code)).limit
    floor := pf.floor, devs := pf.devices }
  have hp : m.place = .stack top pf.code := rfl
  -- the objects
  refine Eq.trans (loop_foldlM
    (fun s : Allocs top pf.code × List (Ident × Pointer) × List (Ident × AllocId) =>
      (s.1.mem m, s.2)) (fun s g => objStep dm tenv m g s) (Allocs.empty, [], []) rfl
    fun g s => ?_) (bind_congr fun s => ?_)
  · unfold objStep
    dsimp only
    cases sizeAlign dm tenv g.ty with
    | none => rfl
    | some q =>
      obtain ⟨n, a⟩ := q
      dsimp only
      rw [alloc_eq m s.1 hp]
      cases h : s.1.alloc m.limit m.floor .object n (a.lcm (max g.align 1)) false
          ((List.replicate n (MemByte.byte 0 Provenance.empty) ++
            List.replicate (max n 1) MemByte.uninit).take (max n 1)) with
      | none => rfl
      | some r =>
        obtain ⟨A, base⟩ := r
        simp only [Option.map_some, Except.map]
        rw [show (Allocs.mem m A).allocs = A.arr.toList from rfl, alloc_base h]
        rfl
  -- the functions
  refine Eq.trans (loop_foldlM
    (fun s : Allocs top pf.code × List (Ident × Pointer) × List AllocId => (s.1.mem m, s.2))
    (fun s f => funStep m f s) (s.1, [], []) rfl fun f s => ?_) (bind_congr fun s1 => ?_)
  · unfold funStep
    dsimp only
    rw [alloc_eq m s.1 hp]
    rw [show (([] : List MemByte) ++ List.replicate (max 1 1) MemByte.uninit).take (max 1 1) =
      [MemByte.uninit] from rfl]
    cases h : s.1.alloc m.limit m.floor (.function f) 1 1 true [MemByte.uninit] with
    | none => rfl
    | some r =>
      obtain ⟨A, base⟩ := r
      simp only [Option.map_some, Except.map]
      rw [show (Allocs.mem m A).allocs = A.arr.toList from rfl, alloc_base h]
      rfl
  dsimp only
  -- the initialisers
  refine Eq.trans (loop_foldlM (fun arr : Array Allocation => { m with allocs := arr.toList })
    (fun arr g => iniStep dm m (table s.2.1) (table s1.2.1) g arr) s1.1.arr rfl
    fun g arr => ?_) (bind_congr fun arr => ?_)
  · unfold iniStep
    simp only [table_get]
    cases s.2.1.lookup g.name with
    | none => rfl
    | some base =>
      dsimp only
      rw [storeItemsArr_eq]
      cases storeItemsArr dm _ base m g.init arr <;> rfl
  -- the objects that are read-only
  refine Eq.trans (loop_foldlM (fun arr : Array Allocation => { m with allocs := arr.toList })
    (fun arr g => .ok (roStep (table s.2.2) g arr)) arr rfl fun g arr => ?_) ?_
  · unfold roStep
    simp only [table_get]
    split
    · cases s.2.2.lookup g.name with
      | none => rfl
      | some id => simp [Except.map]; rfl
    · rfl
  · have : ∀ (l : List GlobalVar) (arr : Array Allocation),
        l.foldlM (fun arr g => (.ok (roStep (table s.2.2) g arr) : Except Stop _)) arr =
          .ok (l.foldl (fun arr g => roStep (table s.2.2) g arr) arr) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons g l ih => intro arr; exact ih _
    rw [this]
    rfl

/-- `startProgram` with `startupStack`. -/
def startProgramStack {B : Type} (t : safecc.Target) (prog : Prog B) (pf : Platform) (top : Nat) :
    Except Stop (Ctx B × Mem × Pointer) := do
  let r ← startupStack t.dataModel t.xlen prog.composites prog.globals (prog.funs.map (·.name)) pf top
  let ctx : Ctx B := { platform := { pf with place := .stack top pf.code }, dm := t.dataModel,
                       tenv := r.tenv, globals := r.globals, funPtrs := r.funPtrs,
                       funcs := r.funIds.zip prog.funs.reverse, mainName := prog.main }
  let some mainPtr := ctx.funPtrs.lookup prog.main | .error (.stuck "no main function")
  return (ctx, r.mem, mainPtr)

theorem startProgram_stack {B : Type} (t : safecc.Target) (prog : Prog B) (pf : Platform)
    (top : Nat) : startProgram t prog { pf with place := .stack top pf.code } =
      startProgramStack t prog pf top := by
  unfold startProgram startProgramStack initProgram
  rw [startup_stack]
  simp only [bind_assoc, pure_bind]
  rfl

end safecc.C
