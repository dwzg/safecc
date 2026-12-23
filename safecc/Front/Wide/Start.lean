-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Layout
import safecc.Front.Wide.SimStmt
import safecc.Front.Fp.Correct128
import safecc.Front.Fp.Program
import safecc.Front.Fp.Front
import safecc.Compiler.StackStart

/-!
# The start of the lowered program

The lowered program starts with the memory of the core program with as
many functions of the same names in front (`withDummies`): its objects
have the same sizes, and an initializer of a wide integer is stored as the
bytes of its two words (`startup_low`). That memory is related to itself
(`start_rel`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-! ## Initializers -/

theorem writeAt_append (l : List MemByte) (off : Nat) (as bs : List MemByte) (h : off + as.length ≤ l.length) :
    Mem.writeAt (Mem.writeAt l off as) (off + as.length) bs = Mem.writeAt l off (as ++ bs) := by
  have h1 : (l.take off ++ as).length = off + as.length := by simp; omega
  unfold Mem.writeAt
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (Nat.le_of_eq h1),
    List.drop_append, List.drop_eq_nil_of_le (by omega), h1, List.drop_drop, List.length_append]
  simp only [List.nil_append, List.append_assoc]
  congr 4
  omega

theorem storeBytes_iff {m m1 : Mem} {p : Pointer} {bs : List MemByte} :
    m.storeBytes p bs 1 = .ok m1 ↔ ∃ id a, p.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.live = true ∧
      a.kind = .object ∧ a.readOnly = false ∧ a.base ≤ p.addr ∧ p.addr + bs.length ≤ a.base + a.size ∧
      m1 = { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes (p.addr - a.base) bs } } := by
  constructor
  · intro h
    unfold Mem.storeBytes Mem.check at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i r hr
    split at hr
    · cases hr
    rename_i id hid
    split at hr
    · cases hr
    rename_i a ha
    split at hr
    · cases hr
    rename_i hl
    split at hr
    · cases hr
    rename_i hk
    split at hr
    · cases hr
    rename_i hb
    split at hr
    · cases hr
    cases hr
    simp only [ha] at h
    split at h
    · cases h
    rename_i hro
    cases h
    exact ⟨id, a, hid, ha, by simpa using hl, by simpa using hk, by simpa using hro, by omega, by omega, rfl⟩
  · rintro ⟨id, a, hid, ha, hl, hk, hro, h1, h2, rfl⟩
    have hb : ¬ (p.addr < a.base ∨ a.base + a.size < p.addr + bs.length) := by omega
    unfold Mem.storeBytes Mem.check
    simp [hid, ha, hl, hk, hro, hb, bind, Except.bind, Nat.mod_one]

/-- Two stores at successive addresses are one of all the bytes. -/
theorem storeBytes_append {m m1 m2 : Mem} (hw : m.WF) {p : Pointer} {as bs : List MemByte}
    (h1 : m.storeBytes p as 1 = .ok m1) (h2 : m1.storeBytes { p with addr := p.addr + as.length } bs 1 = .ok m2) :
    m.storeBytes p (as ++ bs) 1 = .ok m2 := by
  obtain ⟨id, a, hid, ha, hl, hk, hro, g1, g2, rfl⟩ := storeBytes_iff.1 h1
  obtain ⟨id', b, hid', hb, -, -, -, g3, g4, rfl⟩ := storeBytes_iff.1 h2
  obtain rfl : id' = id := by
    have : p.prov = .alloc id' := hid'
    rw [hid] at this; cases this; rfl
  have hlt := (List.getElem?_eq_some_iff.1 ha).1
  rw [show (m.allocs.set id' _)[id']? = some _ from List.getElem?_set_self hlt] at hb
  cases hb
  have hlen : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  dsimp only at g3 g4 ⊢
  refine storeBytes_iff.2 ⟨id', a, hid, ha, hl, hk, hro, g1, by rw [List.length_append]; omega, ?_⟩
  rw [List.set_set, show p.addr + as.length - a.base = p.addr - a.base + as.length by omega,
    writeAt_append _ _ _ _ (by omega)]

theorem encodeInt_wide {k : IntKind} (hk : wide .ilp32 k = true) (v : Int) :
    Mem.encodeInt (DataModel.ilp32.sizeOf k) (DataModel.ilp32.convert k v) =
      Mem.encodeInt (DataModel.ilp32.sizeOf .uint)
        (DataModel.ilp32.convert .uint (((v % 2 ^ 64).toNat % 2 ^ 32 : Nat) : Int)) ++
      Mem.encodeInt (DataModel.ilp32.sizeOf .uint)
        (DataModel.ilp32.convert .uint (((v % 2 ^ 64).toNat / 2 ^ 32 : Nat) : Int)) := by
  have e1 : ((DataModel.ilp32.convert k v) % (2 : Int) ^ (8 * 8)).toNat = rep v := by
    rw [← rep_convert (wide_iff.1 hk) v]; rfl
  have e2 : ∀ x : Nat, x < 4294967296 → Mem.encodeInt (DataModel.ilp32.sizeOf .uint)
      (DataModel.ilp32.convert .uint (x : Int)) = (Mem.leBytes 4 x).map (MemByte.byte · .empty) := by
    intro x hx
    have : ((DataModel.ilp32.convert .uint (x : Int)) % (2 : Int) ^ (8 * 4)).toNat = x := by
      show (((x : Int) % 4294967296) % 4294967296).toNat = x
      omega
    show List.map _ (Mem.leBytes 4 ((DataModel.ilp32.convert .uint (x : Int)) % (2 : Int) ^ (8 * 4)).toNat) = _
    rw [this]
  have h : (v % 2 ^ 64).toNat = rep v := rfl
  have hlt := rep_lt v
  rw [h, e2 _ (Nat.mod_lt _ (by decide)), e2 _ (by omega), width_wide hk]
  unfold Mem.encodeInt
  rw [e1, ← List.map_append]
  congr 1
  have h1 := Fp.leBytes_add 4 4 (rep v)
  rw [← Fp.leBytes_mod 4 (rep v)] at h1
  exact h1

/-! ## The loops of start-up -/

open Sem (storeItem storeItems storeAll)

theorem storeItem_wf {dm : DataModel} {gl fp : List (Ident × Pointer)} {p : Pointer} {i : InitItem} {m m1 : Mem}
    (hw : m.WF) (h : storeItem dm gl fp p m i = .ok m1) : m1.WF := by
  cases i with
  | int off k v => exact Compiler.Erase.storeBytes_wf hw h
  | addr off x delta =>
    simp only [storeItem] at h
    split at h
    · exact Compiler.Erase.storeBytes_wf hw h
    · cases h

theorem storeItems_low {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ (l : List InitItem) (m m' : Mem), m.WF → storeItems .ilp32 gl fp p (l.flatMap (item .ilp32)) m = .ok m' →
    storeItems .ilp32 gl fp p l m = .ok m' ∧ m'.WF
  | [], m, m', hw, h => by cases h; exact ⟨rfl, hw⟩
  | i :: l, m, m', hw, h => by
    rw [List.flatMap_cons] at h
    have hone : item .ilp32 i = [i] → storeItems .ilp32 gl fp p (i :: l) m = .ok m' ∧ m'.WF := fun e => by
      rw [e, List.singleton_append] at h
      simp only [storeItems] at h ⊢
      split at h
      · rename_i m1 h1
        exact storeItems_low l m1 m' (storeItem_wf hw h1) h
      · cases h
    cases i with
    | addr off x delta => exact hone rfl
    | int off k v =>
      by_cases hk : wide .ilp32 k = true
      · rw [show item .ilp32 (.int off k v) = [.int off .uint (((v % 2 ^ 64).toNat % 2 ^ 32 : Nat) : Int),
            .int (off + 4) .uint (((v % 2 ^ 64).toNat / 2 ^ 32 : Nat) : Int)] by simp only [item, hk, ite_true],
          List.cons_append, List.singleton_append] at h
        simp only [storeItems] at h ⊢
        split at h
        · rename_i m1 h1
          split at h
          · rename_i m2 h2
            have h3 : storeItem .ilp32 gl fp p m (.int off k v) = .ok m2 := by
              simp only [storeItem] at h1 h2 ⊢
              rw [encodeInt_wide hk]
              refine storeBytes_append hw h1 ?_
              have hlen : ∀ x, (Mem.encodeInt (DataModel.ilp32.sizeOf .uint) x).length = 4 := fun x => by
                simp [Mem.encodeInt, Mem.leBytes_length]; rfl
              rw [hlen]
              rw [← Nat.add_assoc] at h2
              exact h2
            rw [h3]
            exact storeItems_low l m2 m' (storeItem_wf hw h3) h
          · cases h
        · cases h
      · exact hone (by simp only [item, hk]; rfl)

theorem storeAll_low {gl fp : List (Ident × Pointer)} : ∀ (G : List GlobalVar) (m m' : Mem), m.WF →
    storeAll .ilp32 gl fp (G.map (global .ilp32)) m = .ok m' → storeAll .ilp32 gl fp G m = .ok m'
  | [], m, m', _, h => h
  | g :: G, m, m', hw, h => by
    simp only [List.map_cons, storeAll, show (global .ilp32 g).name = g.name from rfl,
      show (global .ilp32 g).init = g.init.flatMap (item .ilp32) from rfl] at h ⊢
    split at h
    · split at h
      · rename_i m1 h1
        obtain ⟨h2, h3⟩ := storeItems_low g.init m m1 hw h1
        rw [h2]
        exact storeAll_low G m1 m' h3 h
      · cases h
    · cases h

/-- The loop over the initializers of one object, from what it computes. -/
theorem forIn_ofItems {dm : DataModel} {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ (is : List InitItem) (f : InitItem → Mem → Except Stop (ForInStep Mem)) (m m' : Mem),
    (∀ i m m', storeItem dm gl fp p m i = .ok m' → f i m = .ok (.yield m')) →
    storeItems dm gl fp p is m = .ok m' → forIn is m f = .ok m'
  | [], f, m, m', _, h => by cases h; rfl
  | i :: is, f, m, m', hf, h => by
    simp only [storeItems] at h
    split at h
    · rename_i m1 h1
      simp only [List.forIn_cons, hf i m m1 h1]
      exact forIn_ofItems is f m1 m' hf h
    · cases h

/-- The loop over the objects, from what it computes. -/
theorem forIn_ofAll {dm : DataModel} {gl fp : List (Ident × Pointer)} :
    ∀ (G : List GlobalVar) (f : GlobalVar → Mem → Except Stop (ForInStep Mem)) (m m' : Mem),
    (∀ g m m' p, gl.lookup g.name = some p → storeItems dm gl fp p g.init m = .ok m' → f g m = .ok (.yield m')) →
    storeAll dm gl fp G m = .ok m' → forIn G m f = .ok m'
  | [], f, m, m', _, h => by cases h; rfl
  | g :: G, f, m, m', hf, h => by
    simp only [storeAll] at h
    split at h
    · rename_i p hp
      split at h
      · rename_i m1 h1
        simp only [List.forIn_cons, hf g m m1 p hp h1]
        exact forIn_ofAll G f m1 m' hf h
      · cases h
    · cases h

/-- **The lowered program starts with the memory of the program**, if it
starts. -/
theorem startup_low {cs : List CompositeDef} {gs : List GlobalVar} {ns : List Ident} {pf : Platform} {r' : Startup}
    (ht : ∀ d ∈ cs, d.tag ≠ tag) (hc : cs.all (fun d => d.members.all fun m => tyOk m.ty) = true)
    (hg : gs.all (fun g => tyOk g.ty) = true)
    (h : startup .ilp32 32 (sDef .ilp32 :: cs.map (defn .ilp32)) (gs.map (global .ilp32)) ns pf = .ok r') :
    ∃ r, startup .ilp32 32 cs gs ns pf = .ok r ∧ r' = { r with tenv := envLow r.tenv } ∧ NoTag r.tenv := by
  obtain ⟨f1, f2⟩ := fold_all ht hc
  unfold startup at h ⊢
  erw [f1] at h
  cases hF : cs.foldlM (init := ([] : TypeEnv)) (Fp.defStep .ilp32) with
  | error e => rw [hF] at h; cases h
  | ok E =>
    rw [hF] at h
    erw [hF]
    have hE := f2 E hF
    simp only [Except.map, bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · cases h
    rename_i hdev
    rw [ite_eq_right hdev]
    rw [Fp.forIn_map_congr (f := global .ilp32) gs _ (fun g hgm s => by
      have := ty_size hE g.ty (List.all_eq_true.1 hg g hgm)
      simp only [global, this]
      rfl)] at h
    split at h
    · cases h
    rename_i g1 hg1
    have hw1 : g1.1.WF := by
      refine Sem.forIn_inv (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) => s.1.WF)
        _ _ _ _ (fun g _ s r0 hi h0 => ?_) (fun a ha => by simp [Mem.empty] at ha) hg1
      split at h0
      · split at h0
        · rename_i m2 id ha
          cases h0
          exact ⟨_, rfl, Mem.alloc_wf hi ha⟩
        · cases h0
      · cases h0
    split at h
    · cases h
    rename_i g2 hg2
    have hw2 : g2.1.WF := Sem.forIn_funs_wf ns _ g2 hw1 hg2
    split at h
    · cases h
    rename_i m3 hm3
    have h3 := Sem.forIn_storeAll (dm := .ilp32) (gl := g1.2.1) (fp := g2.2.1) _ _ g2.1 m3 (by
      intro g m0 r0 hr0
      split at hr0
      · rename_i base hb
        split at hr0
        · cases hr0
        · rename_i m' hm'
          cases hr0
          refine ⟨base, m', rfl, hb, Sem.forIn_storeItems g.init _ m0 m' ?_ hm'⟩
          intro i m1 r1 hr1
          split at hr1
          · rename_i m'' hm''
            cases hr1
            exact ⟨m'', rfl, by cases i <;> exact hm''⟩
          · cases hr1
      · cases hr0) hm3
    have h4 := storeAll_low gs g2.1 m3 hw2 h3
    split at h
    · cases h
    rename_i m4 hm4
    cases h
    refine ⟨⟨E, g1.2.1, g2.2.1, g2.2.2, m4⟩, ?_, rfl, hE⟩
    rw [forIn_ofAll (dm := .ilp32) (gl := g1.2.1) (fp := g2.2.1) gs _ g2.1 m3 (by
      intro g m0 m1 p hp hi
      simp only [hp]
      rw [forIn_ofItems (dm := .ilp32) (gl := g1.2.1) (fp := g2.2.1) (p := p) g.init _ m0 m1 (by
        intro i m2 m2' h2
        cases i with
        | int off k v => simp only [storeItem] at h2; simp only [h2]
        | addr off x delta =>
          simp only [storeItem] at h2
          split at h2
          · rename_i q hq; simp only [hq, h2]
          · cases h2) hi]) h4]
    simp only
    rw [Fp.forIn_map_congr (f := global .ilp32) gs _ (fun g hgm s => rfl)] at hm4
    simp only [show ∀ g, (global .ilp32 g).readOnly = g.readOnly from fun _ => rfl,
      show ∀ g, (global .ilp32 g).name = g.name from fun _ => rfl] at hm4
    rw [hm4]

/-! ## The memory of start-up -/

/-- The memory `m` of start-up, whose functions are the allocations `ids`. -/
structure StartMem (pf : Platform) (ids : List AllocId) (m : Mem) : Prop where
  limit : m.limit = pf.limit (2 ^ 32)
  live : ∀ a ∈ m.allocs, a.live = true
  top : ∀ a ∈ m.allocs, a.base + a.size < m.limit
  funs : ∀ i ∈ ids, ∃ a n, m.allocs[i]? = some a ∧ a.kind = .function n

theorem StartMem.alloc {pf : Platform} {ids : List AllocId} {m m' : Mem} {k : AllocKind} {s a : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : StartMem pf ids m) (ha : m.alloc k s a ro init = some (m', id)) :
    StartMem pf ids m' ∧ ∃ b, m'.allocs[id]? = some b ∧ b.kind = k := by
  unfold Mem.alloc at ha
  dsimp only at ha
  split at ha
  · rename_i hfit
    cases ha
    simp only [Mem.fits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    refine ⟨⟨h.limit, fun x hx => ?_, fun x hx => ?_, fun i hi => ?_⟩, _,
      by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact h.live x hx
      · rw [List.mem_singleton] at hx; subst hx; rfl
    · rcases List.mem_append.1 hx with hx | hx
      · exact h.top x hx
      · rw [List.mem_singleton] at hx; subst hx
        have := hfit.1.2
        dsimp only at this ⊢
        omega
    · obtain ⟨b, n, h1, h2⟩ := h.funs i hi
      exact ⟨b, n, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1, h2⟩
  · cases ha

theorem StartMem.store {pf : Platform} {ids : List AllocId} {m m' : Mem} {p : Pointer} {bs : List MemByte}
    (h : StartMem pf ids m) (hs : m.storeBytes p bs 1 = .ok m') : StartMem pf ids m' := by
  obtain ⟨id, a, -, ha, hl, hk, -, -, -, rfl⟩ := storeBytes_iff.1 hs
  have hm := List.mem_of_getElem? ha
  refine ⟨h.limit, fun x hx => ?_, fun x hx => ?_, fun i hi => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.live x hx
    · exact hl
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.top x hx
    · exact h.top a hm
  · obtain ⟨b, n, h1, h2⟩ := h.funs i hi
    by_cases hii : id = i
    · subst hii; rw [ha] at h1; cases h1; rw [hk] at h2; cases h2
    · exact ⟨b, n, (List.getElem?_set_ne hii).trans h1, h2⟩

theorem StartMem.readOnly {pf : Platform} {ids : List AllocId} {m : Mem} (h : StartMem pf ids m) (id : AllocId) :
    StartMem pf ids { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } := by
  have key : ∀ x ∈ m.allocs.modify id (fun a => { a with readOnly := true }),
      ∃ a ∈ m.allocs, x.live = a.live ∧ x.base = a.base ∧ x.size = a.size := fun x hx => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx
    simp only [List.getElem_modify] at e
    have hj' : j < m.allocs.length := by simpa using hj
    refine ⟨m.allocs[j], List.getElem_mem hj', ?_⟩
    split at e <;> subst e <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨h.limit, fun x hx => ?_, fun x hx => ?_, fun i hi => ?_⟩
  · obtain ⟨a, ha, e, -⟩ := key x hx; rw [e]; exact h.live a ha
  · obtain ⟨a, ha, -, e1, e2⟩ := key x hx; rw [e1, e2]; exact h.top a ha
  · obtain ⟨b, n, h1, h2⟩ := h.funs i hi
    simp only [List.getElem?_modify, h1]
    refine ⟨_, n, rfl, ?_⟩
    split <;> exact h2

/-- Start-up gives such a memory (§5.1.2, §6.7.9p10). -/
theorem startup_mem {dm : DataModel} {cs : List CompositeDef} {gs : List GlobalVar} {fs : List Ident} {pf : Platform}
    {r : Startup} (h : startup dm 32 cs gs fs pf = .ok r) : StartMem pf r.funIds r.mem := by
  unfold startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  have g1 : StartMem pf [] v1.1 := by
    refine Compiler.RegStart.forIn_inv gs (fun s => StartMem pf [] s.1) ?_ _ _
      ⟨rfl, fun _ h => by simp [Mem.empty] at h, fun _ h => by simp [Mem.empty] at h, fun _ h => by cases h⟩ hv1
    intro g s r hs' hf
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        exact (hs'.alloc hal).1
      · cases hf
    · cases hf
  split at h
  · cases h
  rename_i v2 hv2
  have g2 : StartMem pf v2.2.2 v2.1 := by
    refine Compiler.RegStart.forIn_inv fs (fun s => StartMem pf s.2.2 s.1) ?_ _ _ g1 hv2
    intro f s r hs' hf
    split at hf
    · rename_i m' id hal
      cases hf
      obtain ⟨h1, b, h2, h3⟩ := hs'.alloc hal
      refine ⟨h1.limit, h1.live, h1.top, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨b, f, h2, h3⟩
      · exact h1.funs i hi
    · cases hf
  split at h
  · cases h
  rename_i v3 hv3
  have g3 : StartMem pf v2.2.2 v3 := by
    refine Compiler.RegStart.forIn_inv gs (fun s => StartMem pf v2.2.2 s) ?_ _ _ g2 hv3
    intro g s r hs' hf
    split at hf
    · split at hf
      · cases hf
      · rename_i m' hin
        cases hf
        refine Compiler.RegStart.forIn_inv g.init (fun s => StartMem pf v2.2.2 s) ?_ _ _ hs' hin
        intro item s1 r1 hs1 hf1
        split at hf1
        · rename_i m2 hm2
          cases hf1
          split at hm2
          · exact hs1.store hm2
          · split at hm2
            · exact hs1.store hm2
            · cases hm2
        · cases hf1
    · cases hf
  split at h
  · cases h
  rename_i v4 hv4
  have g4 : StartMem pf v2.2.2 v4 := by
    refine Compiler.RegStart.forIn_inv gs (fun s => StartMem pf v2.2.2 s) ?_ _ _ g3 hv4
    intro g s r hs' hf
    split at hf
    · split at hf
      · cases hf
        exact hs'.readOnly _
      · cases hf; exact hs'
    · cases hf; exact hs'
  cases h
  exact g4

/-- The memory of start-up is related to itself. -/
theorem startup_mr {dm : DataModel} {cs : List CompositeDef} {gs : List GlobalVar} {fs : List Ident} {pf : Platform}
    {r : Startup} {top : Nat} (hp : pf.place = .stack top) (h : startup dm 32 cs gs fs pf = .ok r) :
    MR {} id r.mem r.mem := by
  have h1 := startup_mem h
  have h2 := (Compiler.Erase.startup_si h).1
  have h3 := Compiler.StackProof.startup_ai hp h
  exact {
    get := fun i a ha => ⟨a, ha, ⟨rfl, rfl, rfl, rfl, rfl, .refl _⟩⟩
    inj := fun i j _ _ h => h
    dead := fun j b hj _ => .inl ⟨j, (List.getElem?_eq_some_iff.1 hj).1, rfl⟩
    loc := fun x hx => by cases hx
    limit := rfl, events := rfl, place := rfl, frames := rfl, floor := rfl
    wf := h2.wf, sep := h2.sep, stack := ⟨top, h3.place⟩
    lim32 := by rw [h1.limit]; exact Compiler.SelStart.limit_le _ _
    fit := fun i a ha _ => by
      have hm := List.mem_of_getElem? ha
      exact ⟨h3.low a.slot (List.mem_map_of_mem hm), h1.top a hm⟩ }

/-! ## The programs -/

/-- A function of the core language that the program never calls. It takes
the place of the function `g` of the lowering in the memory. -/
def dummy (g : FunDef) : FunDef := { g with ret := S, params := [], body := .skip }

/-- The program with a function in front for each one of the lowering: it
has the objects and functions of the lowered program at the same
addresses. -/
def withDummies (p : Program) : Program := Fp.withFuns ((inFront .ilp32 p).map dummy) p

/-- The functions of the two programs, in pairs. -/
def pairs (p : Program) : List (FunDef × FunDef) :=
  (inFront .ilp32 p).map (fun g => (dummy g, g)) ++ p.funs.map fun f => (f, fn .ilp32 f)

theorem lookup_zip_map {α β γ : Type} [BEq α] (f : β → γ) (x : α) : ∀ (as : List α) (bs : List β),
    (as.zip (bs.map f)).lookup x = ((as.zip bs).lookup x).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_zip_map f x as bs

theorem mem_lookup {α β : Type} [BEq α] [LawfulBEq α] {x : α} {b : β} : ∀ {l : List (α × β)},
    l.lookup x = some b → (x, b) ∈ l
  | (a, c) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_lookup h)

theorem lookup_zip_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} {b : β} {as : List α} {bs : List β}
    (h : (as.zip bs).lookup x = some b) : x ∈ as ∧ b ∈ bs :=
  List.of_mem_zip (mem_lookup h)

/-- The names of the functions of `Core.funs` that the lowered program
calls. -/
def usedBy (p : Program) : List Ident :=
  ((gens .ilp32 p).map (Gen.fn .ilp32) ++ p.funs.map (fn .ilp32)).flatMap fun f => Fp.calleesS f.body

/-- The context after start-up. -/
def ctxOf (pf : Platform) (r : Startup) (E : TypeEnv) (funs : List FunDef) (main : Ident) : Ctx Stmt where
  platform := pf
  dm := .ilp32
  tenv := E
  globals := r.globals
  funPtrs := r.funPtrs
  funcs := r.funIds.zip funs.reverse
  mainName := main

theorem startProgram_iff {t : Target} (hdm : t.dataModel = .ilp32) (hx : t.xlen = 32) {p : Program} {pf : Platform}
    {ctx : Ctx Stmt} {m : Mem} {q : Pointer} : startProgram t p pf = .ok (ctx, m, q) ↔
      ∃ r, startup .ilp32 32 p.composites p.globals (p.funs.map (·.name)) pf = .ok r ∧
        ctx = ctxOf pf r r.tenv p.funs p.main ∧ m = r.mem ∧ r.funPtrs.lookup p.main = some q := by
  unfold startProgram initProgram
  rw [hdm, hx]
  cases startup .ilp32 32 p.composites p.globals (p.funs.map (·.name)) pf with
  | error e => exact ⟨fun h => (by cases h), by rintro ⟨_, h, _⟩; cases h⟩
  | ok r =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases h : r.funPtrs.lookup p.main with
    | none => exact ⟨fun h => (by cases h), by rintro ⟨_, h1, _, _, h2⟩; cases h1; rw [h] at h2; cases h2⟩
    | some q' =>
      constructor
      · intro h; cases h; exact ⟨r, rfl, rfl, rfl, ‹_›⟩
      · rintro ⟨_, h1, rfl, rfl, h2⟩; cases h1; rw [h] at h2; cases h2; rfl

/-- The contexts of the two programs are related as the simulation asks. -/
theorem ctx_rel {p : Program} {pf : Platform} {F F' : List FunDef} {r : Startup} (hE : NoTag r.tenv)
    (hf : p.funs.all (okFn .ilp32 p.main) = true) (e1 : F = (pairs p).map (·.1)) (e2 : F' = (pairs p).map (·.2))
    (hr : startup .ilp32 32 p.composites p.globals (F.map (·.name)) pf = .ok r)
    (hlk : ∀ fd ∈ F', Linked (ctxOf pf r (envLow r.tenv) F' p.main) fd) :
    CtxR (usedBy p) (gens .ilp32 p) (ctxOf pf r r.tenv F p.main) (ctxOf pf r (envLow r.tenv) F' p.main) := by
  have hT : TC (ctxOf pf r (envLow r.tenv) F' p.main) := tc_low hE rfl rfl
  have l1 : ∀ id, (ctxOf pf r r.tenv F p.main).funcs.lookup id =
      ((r.funIds.zip (pairs p).reverse).lookup id).map (·.1) := fun id => by
    show (r.funIds.zip F.reverse).lookup id = _
    rw [e1, ← List.map_reverse, lookup_zip_map]
  have l2 : ∀ id, (ctxOf pf r (envLow r.tenv) F' p.main).funcs.lookup id =
      ((r.funIds.zip (pairs p).reverse).lookup id).map (·.2) := fun id => by
    show (r.funIds.zip F'.reverse).lookup id = _
    rw [e2, ← List.map_reverse, lookup_zip_map]
  have hsb := Compiler.SelStart.startup_sb hr
  have hfront : ∀ fd ∈ inFront .ilp32 p, fd ∈ F' := fun fd h => by
    rw [e2, pairs, List.map_append, List.map_map]
    exact List.mem_append_left _ (List.mem_map.2 ⟨fd, h, rfl⟩)
  have hgen : ∀ g ∈ gens .ilp32 p, g.fn .ilp32 ∈ inFront .ilp32 p := fun g h =>
    List.mem_append_right _ (List.mem_map_of_mem h)
  exact {
    dm := rfl, tc := hT, platform := rfl, mainName := rfl, globals := rfl, funPtrs := rfl
    size := fun t ht => ty_size hE t ht
    member := fun k tg f h => member_low k tg f h
    funcs := fun id fd h => by
      rw [l1] at h
      obtain ⟨⟨a, b⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have hm := List.mem_reverse.1 (lookup_zip_mem h1).2
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨g, -, e⟩ := List.mem_map.1 hm
        cases e; exact .inl rfl
      · obtain ⟨f, hfm, e⟩ := List.mem_map.1 hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine .inr ⟨List.all_eq_true.1 hf f hfm, by rw [l2, h1]; rfl, fun g hg => ?_, fun g hg => ?_⟩
        · exact List.mem_flatMap.2 ⟨fn .ilp32 f, List.mem_append_right _ (List.mem_map_of_mem hfm), hg⟩
        · exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨f, hfm, hg⟩)
    funcs' := fun id g h => by
      rw [l2] at h
      obtain ⟨⟨a, b⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨a, by rw [l1, h1]; rfl⟩
    calls := needs_calls hT fun fd h => hlk fd (hfront fd (List.mem_append_left _ h))
    gens := fun g h => ⟨hlk _ (hfront _ (hgen g h)), fun x hx =>
      List.mem_flatMap.2 ⟨g.fn .ilp32, List.mem_append_left _ (List.mem_map_of_mem h), hx⟩⟩
    globalAddr := fun x p h => hsb.addrs (x, p) (List.mem_append_left _ (mem_lookup h))
    funAddr := fun x p h => hsb.addrs (x, p) (List.mem_append_right _ (mem_lookup h))
    devices := fun a s _ h => by
      have hlim := (startup_mem hr).limit
      have hfl := Compiler.StackProof.startup_floor hr
      simp only [inDevice, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨d, hd, h1, h2⟩, -⟩ := h
      rcases (Compiler.Erase.startup_si hr).1.devices d hd with h3 | h3
      · right; rw [hlim] at h3; exact Nat.le_trans h3 h1
      · left; rw [hfl] at h3; show a + s ≤ max 4096 pf.floor; omega }

theorem pairs_names (p : Program) : (pairs p).map (fun x => x.2.name) = (pairs p).map fun x => x.1.name := by
  simp [pairs, dummy, fn, Function.comp_def]

theorem withDummies_funs (p : Program) : (withDummies p).funs = (pairs p).map (·.1) := by
  simp [withDummies, Fp.withFuns, pairs, Function.comp_def]

theorem lowered_funs (p : Program) : (lowered .ilp32 p).funs = (pairs p).map (·.2) := by
  simp [lowered, pairs, Function.comp_def]

/-- The starts of a program `P` with the types, objects and functions of
the lowered one and of `Q` with those of the program. -/
theorem start_rel_of {t : Target} (hdm : t.dataModel = .ilp32) (hx : t.xlen = 32) {p P Q : Program} {pf : Platform}
    {top : Nat} (hp : pf.place = .stack top) (hc : p.composites.all (fun d => d.members.all fun m => tyOk m.ty) = true)
    (hg : p.globals.all (fun g => tyOk g.ty) = true) (hf : p.funs.all (okFn .ilp32 p.main) = true)
    (ht : ∀ d ∈ p.composites, d.tag ≠ tag) (hn : (P.funs.map (·.name)).Nodup)
    (p1 : P.composites = sDef .ilp32 :: p.composites.map (defn .ilp32)) (p2 : P.globals = p.globals.map (global .ilp32))
    (p3 : P.main = p.main) (p4 : P.funs = (pairs p).map (·.2))
    (q1 : Q.composites = p.composites) (q2 : Q.globals = p.globals) (q3 : Q.main = p.main)
    (q4 : Q.funs = (pairs p).map (·.1))
    {ctx' : Ctx Stmt} {m : Mem} {q : Pointer} (h : startProgram t P pf = .ok (ctx', m, q)) :
    ∃ ctx, startProgram t Q pf = .ok (ctx, m, q) ∧ CtxR (usedBy p) (gens .ilp32 p) ctx ctx' ∧
      R (ctx := ctx) (ctx' := ctx') {} id m m := by
  obtain ⟨-, hb, hl⟩ := Fp.startProgram_linked (by rw [hdm, hx]; decide) hn h
  have hnames : P.funs.map (·.name) = Q.funs.map (·.name) := by
    rw [p4, q4, List.map_map, List.map_map]; exact pairs_names p
  obtain ⟨r', hr', hctx, hm, hq⟩ := (startProgram_iff hdm hx).1 h
  rw [hnames, p1, p2] at hr'
  obtain ⟨r, hr, hrr, hE⟩ := startup_low ht hc hg hr'
  subst hrr
  dsimp only at hctx hm hq
  subst hm
  rw [p3] at hq hctx
  have hctx : ctx' = ctxOf pf r (envLow r.tenv) P.funs p.main := hctx
  subst hctx
  have hsm := startup_mem hr
  refine ⟨ctxOf pf r r.tenv Q.funs p.main, ?_, ctx_rel hE hf q4 p4 hr fun fd h => ⟨(hl fd h).ptr⟩, ?_⟩
  · exact (startProgram_iff hdm hx).2 ⟨r, by rw [q1, q2]; exact hr, by rw [q3], rfl, by rw [q3]; exact hq⟩
  · exact {
      mr := startup_mr hp hr
      base := hb
      funs := fun id fd h => ⟨rfl, hsm.funs id (lookup_zip_mem h).1⟩
      live := fun id a n h _ => hsm.live a (List.mem_of_getElem? h)
      floor := Compiler.StackProof.startup_floor hr
      limit := Nat.le_of_eq hsm.limit }

/-- **The start of the lowered program**: the core program with functions
in front starts with the same memory, and the contexts and the memory are
related as the simulation asks (`CtxR`, `R`). -/
theorem start_rel {t : Target} (hdm : t.dataModel = .ilp32) (hx : t.xlen = 32) {p : Program} {pf : Platform}
    {top : Nat} (hp : pf.place = .stack top) (hok : okProg .ilp32 p = true)
    (ht : ∀ d ∈ p.composites, d.tag ≠ tag) (hn : ((lowered .ilp32 p).funs.map (·.name)).Nodup)
    {ctx' : Ctx Stmt} {m : Mem} {q : Pointer} (h : startProgram t (lowered .ilp32 p) pf = .ok (ctx', m, q)) :
    ∃ ctx, startProgram t (withDummies p) pf = .ok (ctx, m, q) ∧ CtxR (usedBy p) (gens .ilp32 p) ctx ctx' ∧
      R (ctx := ctx) (ctx' := ctx') {} id m m := by
  have p1 : (lowered .ilp32 p).composites = sDef .ilp32 :: p.composites.map (defn .ilp32) := by unfold lowered; rfl
  have p2 : (lowered .ilp32 p).globals = p.globals.map (global .ilp32) := by unfold lowered; rfl
  have p3 : (lowered .ilp32 p).main = p.main := by unfold lowered; rfl
  have q1 : (withDummies p).composites = p.composites := by unfold withDummies Fp.withFuns; rfl
  have q2 : (withDummies p).globals = p.globals := by unfold withDummies Fp.withFuns; rfl
  have q3 : (withDummies p).main = p.main := by unfold withDummies Fp.withFuns; rfl
  have p4 := lowered_funs p
  have q4 := withDummies_funs p
  simp only [okProg, Bool.and_eq_true] at hok
  generalize lowered .ilp32 p = P at *
  generalize withDummies p = Q at *
  exact start_rel_of hdm hx hp hok.1.1 hok.1.2 hok.2 ht hn p1 p2 p3 p4 q1 q2 q3 q4 h

/-- **The lowered program does what the program does**: when `main` of the
program, with functions in front that it does not call, returns an
integer, `main` of the lowered program returns it with the same events, or
ends at a limit (`Lim`): there is no room for an object or a frame, or a
pointer that was kept in an integer of 64 bits is not the one it was. -/
theorem runMain_low {t : Target} (hdm : t.dataModel = .ilp32) (hx : t.xlen = 32) {p : Program} {pf : Platform}
    {top : Nat} (hp : pf.place = .stack top) (hok : okProg .ilp32 p = true)
    (ht : ∀ d ∈ p.composites, d.tag ≠ tag) (hn : ((lowered .ilp32 p).funs.map (·.name)).Nodup)
    {n : Nat} {x : Int} {m1 : Mem} (h : runMain t (withDummies p) pf n = .ok (.int .int x, m1))
    {ctx' : Ctx Stmt} {m : Mem} {q : Pointer} (hs : startProgram t (lowered .ilp32 p) pf = .ok (ctx', m, q)) :
    ∃ N, (∃ e, Lim e ∧ ∀ k, N ≤ k → runMain t (lowered .ilp32 p) pf k = .error e) ∨
      ∃ m1', (∀ k, N ≤ k → runMain t (lowered .ilp32 p) pf k = .ok (.int .int x, m1')) ∧ m1'.events = m1.events := by
  obtain ⟨ctx, h1, hc, hr⟩ := start_rel hdm hx hp hok ht hn hs
  have hq : q.addr < 4294967296 := by
    obtain ⟨r, -, rfl, -, h2⟩ := (startProgram_iff hdm hx).1 h1
    exact hc.funAddr _ q h2
  unfold runMain at h ⊢
  simp only [h1, hs, bind, Except.bind] at h ⊢
  obtain ⟨N, ⟨e, he, h2⟩ | ⟨w, m1', h2, h3, f1, h4, -⟩⟩ := (sim hc n).call (fty := mainType) (fv := .ptr q) (fw := .ptr q)
    (vs := []) (ws := []) rfl ⟨hq, q, rfl, rfl⟩ trivial (fun _ _ _ e => by cases e; trivial) hr h
  · exact ⟨N, .inl ⟨e, he, h2⟩⟩
  · obtain rfl := (h3.slim rfl).1
    exact ⟨N, .inr ⟨m1', h2, h4.mr.events⟩⟩

end safecc.Front.Wide
