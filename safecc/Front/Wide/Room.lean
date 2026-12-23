-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Start

/-!
# The memory for the functions on 64-bit integers

The lowered program needs memory that the core program does not need: for
the parameters, the objects and the frames of the functions that the
lowering adds. These call no function of the program and not each other
in a cycle, so what they need has a bound, which is computed from the
program (`memNeed`), and they never run out of memory where that much is
left (`setAside`, by `safecc.Safe.fineAll`).

So the statement about the lowered program can say what the room is for:
the core program runs on a platform with that much less memory (`aside`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {st : Bool}

/-- What the functions that the lowering adds to the program `p` need at
most, all calls included, as they do not call each other in a cycle: bytes
of objects and bytes of frames, whose sizes are `frame` (§5.2.4.1). -/
def memNeed (frame : Ident → Nat) (p : Program) : Option (Nat × Nat) :=
  let fs := inFront .ilp32 p
  let tab := safecc.Safe.needTab .ilp32 (Compiler.Select.tenvOf .ilp32 (lowered .ilp32 p).composites) frame fs fs.length
  fs.foldr (fun f n => safecc.Safe.both (tab.lookup f.name).join n) (some (0, 0))

/-- The platform with `n.1` bytes less for objects and `n.2` bytes less for
frames. -/
def aside (n : Nat × Nat) (pf : Platform) : Platform :=
  { pf with floor := max 4096 pf.floor + n.1, frameRoom := pf.frameRoom - n.2 }

theorem within_fold (g : FunDef → Option (Nat × Nat)) {n : Nat × Nat} : ∀ fs : List FunDef,
    safecc.Safe.Within n (fs.foldr (fun f n => safecc.Safe.both (g f) n) (some (0, 0))) →
    ∀ f ∈ fs, safecc.Safe.Within n (g f)
  | [], _, _, h => by cases h
  | f :: fs, h, x, hx => by
    rw [List.foldr_cons, safecc.Safe.within_both] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact within_fold g fs h.2 x hx

/-- **The functions have the room they need** on the platform `pf`, if the
core program runs on `aside n pf`. -/
theorem setAside {p : Program} {pf : Platform} {top : Nat} {n : Nat × Nat} (hn : memNeed pf.frame p = some n)
    (hfr : n.2 ≤ pf.frameRoom) (hp : pf.place = .stack top) (htop : top ≤ pf.limit (2 ^ 32))
    (hlow : max 4096 pf.floor + n.1 ≤ top / 16 * 16) {ctx ctx' : Ctx Stmt} (hc : ctx.platform = aside n pf)
    {r : Startup} {main : Ident}
    (hc' : ctx' = ctxOf pf r (Compiler.Select.tenvOf .ilp32 (lowered .ilp32 p).composites) (lowered .ilp32 p).funs main)
    (hl : ∀ fd ∈ (lowered .ilp32 p).funs, Linked ctx' fd) : SetAside (usedBy p) (gens .ilp32 p) ctx ctx' := by
  have hpf : ctx'.platform = pf := by rw [hc']; rfl
  have hfront : ∀ fd ∈ inFront .ilp32 p, fd ∈ (lowered .ilp32 p).funs := fun fd h => by
    unfold lowered; exact List.mem_append_left _ h
  have htab : safecc.Safe.FunTable ctx' (inFront .ilp32 p) := fun g fd h => by
    have h1 := List.mem_of_find?_eq_some h
    have h2 : fd.name = g := by simpa using List.find?_some h
    obtain ⟨q, id, k1, k2, k3⟩ := (hl fd (hfront fd h1)).ptr
    exact ⟨q, id, h2 ▸ k1, k2, k3⟩
  have hcal : ∀ fd ∈ inFront .ilp32 p,
      safecc.Safe.Within n (safecc.Safe.cal ctx' (inFront .ilp32 p) (inFront .ilp32 p).length fd.name) := fun fd h => by
    have e : safecc.Safe.cal ctx' (inFront .ilp32 p) (inFront .ilp32 p).length fd.name =
        ((safecc.Safe.needTab .ilp32 (Compiler.Select.tenvOf .ilp32 (lowered .ilp32 p).composites) pf.frame
          (inFront .ilp32 p) (inFront .ilp32 p).length).lookup fd.name).join := by
      rw [hc']; rfl
    rw [e]
    exact within_fold (fun f => ((safecc.Safe.needTab .ilp32 (Compiler.Select.tenvOf .ilp32
      (lowered .ilp32 p).composites) pf.frame (inFront .ilp32 p) (inFront .ilp32 p).length).lookup f.name).join) _
      ⟨n, hn, Nat.le_refl _, Nat.le_refl _⟩ fd h
  refine ⟨top, n, by rw [hpf]; exact hp, by rw [hpf]; exact htop, by rw [hpf, hc]; exact Nat.le_refl _,
    by rw [hc]; exact hlow, by rw [hpf, hc]; show pf.frameRoom - n.2 + n.2 ≤ _; omega, fun g hg q hq m hm f fty vs => ?_⟩
  -- the function is one of those in front
  obtain ⟨fd, h1, rfl⟩ : ∃ fd ∈ inFront .ilp32 p, fd.name = g := by
    rcases hg with ⟨h1, h2⟩ | h1
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h2
      obtain ⟨fd, h3, rfl⟩ := mem_of_F hs
      refine ⟨fd, ?_, rfl⟩
      unfold inFront
      exact List.mem_append_left _ (Fp.needs_mem _ _ fd h3 h1)
    · obtain ⟨x, h2, rfl⟩ := List.mem_map.1 h1
      refine ⟨x.fn .ilp32, ?_, by cases x <;> rfl⟩
      unfold inFront
      exact List.mem_append_right _ (List.mem_map_of_mem h2)
  have := (safecc.Safe.fineAll (top := top) htab f).call _ fd.name q fty vs n hq (hcal fd h1) m hm
  intro he
  rw [he] at this
  exact this rfl

/-! ## The start on a platform with more memory -/

section
variable {F fr : Nat} {pf : Platform}

/-- A loop on related states. -/
theorem forIn_rel {α σ τ : Type} (φ : σ → τ) (I : σ → Prop) {f : α → σ → Except Stop (ForInStep σ)}
    {g : α → τ → Except Stop (ForInStep τ)} : ∀ (l : List α),
    (∀ a ∈ l, ∀ s r, I s → f a s = .ok r → ∃ s', r = .yield s' ∧ I s' ∧ g a (φ s) = .ok (.yield (φ s'))) →
    ∀ s r, I s → forIn l s f = .ok r → I r ∧ forIn l (φ s) g = .ok (φ r)
  | [], _, s, r, hi, h => by cases h; exact ⟨hi, rfl⟩
  | a :: l, hf, s, r, hi, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h ⊢
    split at h
    · cases h
    rename_i r0 h0
    obtain ⟨s', rfl, h1, h2⟩ := hf a List.mem_cons_self s r0 hi h0
    rw [h2]
    exact forIn_rel φ I l (fun b hb => hf b (List.mem_cons_of_mem _ hb)) s' r h1 h

theorem alloc_lower {G : Nat} {m m' : Mem} (hG : G ≤ m.floor) {k : AllocKind} {s a : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (h : m.alloc k s a ro init = some (m', id)) :
    m'.floor = m.floor ∧ (withFloor G m).alloc k s a ro init = some (withFloor G m', id) := by
  unfold Mem.alloc at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hf
    cases h
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left]
    · rfl
    · unfold Mem.fits at hf ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
      refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
      simp only [decide_eq_true_eq] at h2 ⊢
      show max 4096 G ≤ m.place m.slots _ _
      omega
  · cases h

theorem store_lower {G : Nat} {m m' : Mem} {p : Pointer} {bs : List MemByte} (h : m.storeBytes p bs 1 = .ok m') :
    m'.floor = m.floor ∧ (withFloor G m).storeBytes p bs 1 = .ok (withFloor G m') := by
  obtain ⟨id, a, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := storeBytes_iff.1 h
  exact ⟨rfl, storeBytes_iff.2 ⟨id, a, h1, h2, h3, h4, h5, h6, h7, rfl⟩⟩

/-- A program that starts on a platform starts in the same way on one with
more memory below and more room for frames. (For any `xlen`, not only 32:
with the literal, an independent checker, scripts/check-independent.sh, runs
out of stack.) -/
theorem startup_lower {dm : DataModel} {cs : List CompositeDef} {gs : List GlobalVar} {ns : List Ident}
    {xlen : Nat} (hF : pf.floor ≤ F) (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ ¬ (d.1 < pf.floor ∧ pf.floor < d.1 + d.2))
    (hlim : ({ pf with floor := F, frameRoom := fr } : Platform).limit (2 ^ xlen) = pf.limit (2 ^ xlen)) {r : Startup}
    (h : startup dm xlen cs gs ns { pf with floor := F, frameRoom := fr } = .ok r) :
    startup dm xlen cs gs ns pf = .ok { r with mem := withFloor pf.floor r.mem } := by
  unfold startup at h ⊢
  simp only [bind, Except.bind] at h ⊢
  split at h
  · cases h
  rename_i E hE
  split at h
  · cases h
  rw [ite_eq_right (by
    simp only [List.any_eq_true, not_exists, not_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or]
    exact fun d hd => ⟨by have := (hdev d hd).1; omega, by have := (hdev d hd).2; omega⟩)]
  split at h
  · cases h
  rename_i v1 hv1
  split at h
  · cases h
  rename_i v2 hv2
  split at h
  · cases h
  rename_i v3 hv3
  split at h
  · cases h
  rename_i v4 hv4
  cases h
  have hlim' : ({ pf with floor := F, frameRoom := fr } : Platform).limit (Mem.empty xlen pf.place).limit =
    pf.limit (Mem.empty xlen pf.place).limit := hlim
  rw [hlim'] at hv1
  obtain ⟨i1, k1⟩ := forIn_rel (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) =>
    (withFloor pf.floor s.1, s.2)) (fun s => s.1.floor = F) gs (g := fun g s =>
      match sizeAlign dm E g.ty with
      | some (s_1, a) =>
        match s.1.alloc .object s_1 (a.lcm (max g.align 1)) false (List.replicate s_1 (.byte 0 .empty)) with
        | some (m', id) => Except.ok (ForInStep.yield (m', (g.name, ⟨.alloc id, m'.allocs[id]!.base⟩) :: s.2.1,
            (g.name, id) :: s.2.2))
        | _ => Except.error Stop.outOfMemory
      | _ => Except.error (Stop.stuck s!"global {g.name} has no size")) (fun g _ s r hi hf => by
        split at hf
        · rename_i s0 a0 hs0
          split at hf
          · rename_i m' id hal
            cases hf
            obtain ⟨e1, e2⟩ := alloc_lower (G := pf.floor) (by rw [hi]; exact hF) hal
            exact ⟨_, rfl, e1.trans hi, by simp only [hs0]; erw [e2]; rfl⟩
          · cases hf
        · cases hf) _ v1 rfl hv1
  erw [k1]
  simp only
  obtain ⟨i2, k2⟩ := forIn_rel (fun s : Mem × List (Ident × Pointer) × List AllocId =>
    (withFloor pf.floor s.1, s.2)) (fun s => s.1.floor = F) ns (g := fun f s =>
      match s.1.alloc (.function f) 1 1 true with
      | some (m', id) => Except.ok (ForInStep.yield (m', (f, ⟨.alloc id, m'.allocs[id]!.base⟩) :: s.2.1, id :: s.2.2))
      | _ => Except.error Stop.outOfMemory) (fun f _ s r hi hf => by
        split at hf
        · rename_i m' id hal
          cases hf
          obtain ⟨e1, e2⟩ := alloc_lower (G := pf.floor) (by rw [hi]; exact hF) hal
          exact ⟨_, rfl, e1.trans hi, by erw [e2]; rfl⟩
        · cases hf) _ v2 i1 hv2
  erw [k2]
  simp only
  -- the initializers
  obtain ⟨i3, k3⟩ := forIn_rel (withFloor pf.floor) (fun s : Mem => s.floor = F) gs (g := fun g s =>
      match v1.2.1.lookup g.name with
      | some base => do
        let m' ← forIn g.init s fun item s =>
          match (match item with
            | .int off k v => s.storeBytes { base with addr := base.addr + off } (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)) 1
            | .addr off x delta =>
              match v1.2.1.lookup x <|> v2.2.1.lookup x with
              | some p => s.storeBytes { base with addr := base.addr + off }
                  (Mem.encodePtr dm.sizeofPointer { p with addr := p.addr + delta }) 1
              | none => .error .invalidDeref : Except UB Mem) with
          | .ok m' => Except.ok (ForInStep.yield m')
          | .error u => Except.error (Stop.stuck s!"invalid initialiser for {g.name}: {repr u}")
        Except.ok (ForInStep.yield m')
      | _ => Except.error (Stop.stuck "global")) (fun g _ s r hi hf => by
        split at hf
        · rename_i base hb
          split at hf
          · cases hf
          · rename_i m' hin
            cases hf
            obtain ⟨j1, j2⟩ := forIn_rel (withFloor pf.floor) (fun s : Mem => s.floor = F) g.init (g := fun item s =>
              match (match item with
                | .int off k v => s.storeBytes { base with addr := base.addr + off } (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)) 1
                | .addr off x delta =>
                  match v1.2.1.lookup x <|> v2.2.1.lookup x with
                  | some p => s.storeBytes { base with addr := base.addr + off }
                      (Mem.encodePtr dm.sizeofPointer { p with addr := p.addr + delta }) 1
                  | none => .error .invalidDeref : Except UB Mem) with
              | .ok m' => Except.ok (ForInStep.yield m')
              | .error u => Except.error (Stop.stuck s!"invalid initialiser for {g.name}: {repr u}"))
              (fun item _ s r hi hf => by
                split at hf
                · rename_i m2 hm2
                  cases hf
                  cases item with
                  | int off k v =>
                    obtain ⟨e1, e2⟩ := store_lower (G := pf.floor) hm2
                    exact ⟨_, rfl, e1.trans hi, by simp only [e2]⟩
                  | addr off x delta =>
                    simp only at hm2
                    split at hm2
                    · rename_i q hq
                      obtain ⟨e1, e2⟩ := store_lower (G := pf.floor) hm2
                      exact ⟨_, rfl, e1.trans hi, by simp only [hq, e2]⟩
                    · cases hm2
                · cases hf) s m' hi hin
            exact ⟨_, rfl, j1, by simp only [hb, j2, bind, Except.bind]⟩
        · cases hf) _ v3 i2 hv3
  erw [k3]
  simp only
  -- the `const` objects
  obtain ⟨-, k4⟩ := forIn_rel (withFloor pf.floor) (fun s : Mem => s.floor = F) gs (g := fun g s =>
      if g.readOnly = true then
        match v1.2.2.lookup g.name with
        | some id => Except.ok (ForInStep.yield { s with allocs := s.allocs.modify id fun a => { a with readOnly := true } })
        | _ => Except.ok (ForInStep.yield s)
      else Except.ok (ForInStep.yield s)) (fun g _ s r hi hf => by
        split at hf
        · rename_i hro
          split at hf
          · rename_i id hid
            cases hf
            exact ⟨_, rfl, hi, by simp only [hro, ite_true, hid]; rfl⟩
          · rename_i hid
            cases hf
            refine ⟨_, rfl, hi, ?_⟩
            simp only [hro, ite_true]
        · rename_i hro
          cases hf
          exact ⟨_, rfl, hi, by simp only [hro]; rfl⟩) _ v4 i3 hv4
  erw [k4]
  rfl

end

/-- A program that starts has its functions above the floor and at or
below the top of the stack, in the address space. -/
theorem start_top {t : Target} (hdm : t.dataModel = .ilp32) (hx : t.xlen = 32) {p : Program} {pf : Platform}
    {top : Nat} (hp : pf.place = .stack top) (hn : (p.funs.map (·.name)).Nodup) {ctx : Ctx Stmt} {m : Mem} {q : Pointer}
    (h : startProgram t p pf = .ok (ctx, m, q)) : max 4096 pf.floor ≤ top / 16 * 16 ∧ pf.floor < 2 ^ 32 := by
  obtain ⟨-, hb, -⟩ := Fp.startProgram_linked (by rw [hdm, hx]; decide) hn h
  obtain ⟨r, hr, rfl, rfl, hq⟩ := (startProgram_iff hdm hx).1 h
  have hai := Compiler.StackProof.startup_ai hp hr
  have hfl := Compiler.StackProof.startup_floor hr
  -- the function `main` is there
  obtain ⟨id, a, -, h0, -⟩ := hb.funs p.main q hq
  have hs : a.slot ∈ r.mem.slots := List.mem_map_of_mem (List.mem_of_getElem? h0)
  have h1 := hai.low _ hs
  have h2 := hai.below _ hs
  have h3 := hai.align _ hs
  have hsb := Compiler.SelStart.startup_sb hr
  have h4 := hsb.bounded (a.base, a.size) (List.mem_map.2 ⟨a, List.mem_of_getElem? h0, rfl⟩)
  have h5 := hsb.limit
  rw [hfl] at h1 h4
  exact ⟨by omega, Nat.lt_of_le_of_lt h4.1 (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h4.2) h5)⟩

end safecc.Front.Wide
