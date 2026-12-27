-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Guard.Value
import safecc.Safe.Act
import safecc.Safe.Still
import safecc.C.InterpMono
import safecc.Compiler.SelInstrLemmas

/-!
# The run of a program with checks

What the run of a program gives, the run of the program with checks put in
(`Rel`) gives too, with the same memory, or it stops at a check: the error
is one of integer arithmetic (`Arith`), which the checked semantics ends
the program with, or it is one that the check of the safe profile excludes.
`simAll` proves it for all the evaluation functions of the interpreter
together, by induction on the fuel of the run without checks.
-/

namespace safecc.Front.Guard

open safecc.C safecc.C.Interp safecc.Front.Sem

/-- The errors of integer arithmetic: overflow (§6.5p5), division
(§6.5.5p5, §6.5.5p6) and shifts (§6.5.7p3, §6.5.7p4). The checked semantics
ends the program there. -/
def Arith : Stop → Bool
  | .ub .signedOverflow | .ub .divByZero | .ub .divOverflow | .ub .shiftCount | .ub .shiftOverflow => true
  | _ => false

/-- An error that a check may stop the program with: neither lack of fuel,
which is no property of the program, nor of memory, which a check does not
use. -/
def Halts (e : Stop) : Prop := e ≠ .outOfFuel ∧ e ≠ .outOfMemory

theorem halts_ub (u : UB) : Halts (.ub u) := ⟨by simp, by simp⟩

/-- The action `x` does not run out of memory. -/
structure Frugal {α : Type} (x : Act α) : Prop where
  no : ∀ m, x m ≠ .error .outOfMemory

section

variable {α β : Type}

theorem Frugal.pure (a : α) : Frugal (pure a : Act α) := ⟨fun _ h => by cases h⟩
theorem Frugal.ub (u : UB) : Frugal (throw (.ub u) : Act α) := ⟨fun _ h => by cases h⟩
theorem Frugal.stuck (s : String) : Frugal (stuck s : Act α) := ⟨fun _ h => by cases h⟩
theorem Frugal.get : Frugal (get : Act Mem) := ⟨fun _ h => by cases h⟩
theorem Frugal.set (m : Mem) : Frugal (set m : Act Unit) := ⟨fun _ h => by cases h⟩

theorem Frugal.liftUB (x : Except UB α) : Frugal (liftUB x) := by
  cases x with
  | error u => exact .ub u
  | ok a => exact .pure a

theorem Frugal.bind {x : Act α} {f : α → Act β} (h : Frugal x) (hf : ∀ a, Frugal (f a)) : Frugal (x >>= f) := by
  constructor; intro m e
  have e : (do let (a, m1) ← x m; f a m1) = .error .outOfMemory := e
  cases hv : x m with
  | error g => rw [hv] at e; cases e; exact h.no m hv
  | ok r => rw [hv] at e; exact (hf _).no _ e

macro "frugal" : tactic => `(tactic| repeat' (first
  | with_reducible exact .pure _ | with_reducible exact .ub _ | with_reducible exact .stuck _
  | with_reducible exact .get | with_reducible exact .set _ | with_reducible exact .liftUB _
  | with_reducible refine .bind ?_ fun _ => ?_
  | split))

variable {B : Type} {ctx : Ctx B}

theorem frugal_asIntOf (k : IntKind) (v : Value) : Frugal (asIntOf k v) := by unfold asIntOf; frugal

theorem frugal_asPtr (v : Value) : Frugal (asPtr v) := by unfold asPtr; frugal

theorem frugal_tagInt (x : Int) (t : ByteTag) : Frugal (tagInt x t) := by unfold tagInt; frugal

theorem frugal_constVal (k : IntKind) (v : Int) : Frugal (Interp.constVal ctx k v) := by
  unfold Interp.constVal; frugal

theorem frugal_lookupVar (env : C.Env) (x : Ident) : Frugal (lookupVar ctx env x) := by
  unfold lookupVar; frugal

theorem frugal_loadVal (t : CType) (p : Pointer) : Frugal (loadVal ctx t p) := by
  unfold loadVal sizeAlignOf; frugal

theorem frugal_binopVal (o : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) :
    Frugal (binopVal ctx o k a v) := by
  unfold binopVal asPromInt asIntOf; frugal

theorem frugal_truth (v : Value) : Frugal (truth v) := by unfold truth tagInt; frugal

theorem frugal_castVal (t : CType) (v : Value) : Frugal (castVal ctx t v) := by
  unfold castVal exposeAddr
  repeat' (first
    | with_reducible exact frugal_truth _
    | with_reducible exact frugal_tagInt _ _
    | with_reducible exact .pure _ | with_reducible exact .ub _ | with_reducible exact .stuck _
    | with_reducible exact .get | with_reducible exact .set _
    | with_reducible refine .bind ?_ fun _ => ?_
    | split)

end

/-! ## Runs with enough fuel -/

/-- With enough fuel, `G` gives `r`. -/
def Goes {β : Type} (G : Nat → M β) (m : Mem) (r : Except Stop (β × Mem)) : Prop :=
  ∃ N, ∀ f, N ≤ f → G f m = r

section

variable {α β γ δ : Type}

theorem Goes.succ {G : Nat → M β} {m : Mem} {r : Except Stop (β × Mem)} (h : Goes (fun f => G (f + 1)) m r) :
    Goes G m r := by
  obtain ⟨N, h⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact h g (by omega)

theorem Goes.const {c : M β} {m : Mem} {r : Except Stop (β × Mem)} (h : c m = r) : Goes (fun _ => c) m r :=
  ⟨0, fun _ _ => h⟩

theorem Goes.bind {G : Nat → M β} {H : Nat → β → M δ} {m m1 : Mem} {b : β} {r : Except Stop (δ × Mem)}
    (h : Goes G m (.ok (b, m1))) (h2 : Goes (fun f => H f b) m1 r) : Goes (fun f => G f >>= H f) m r := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N2, h2⟩ := h2
  refine ⟨max N N2, fun f hf => ?_⟩
  show (do let (a, m') ← G f m; H f a m') = r
  rw [h f (by omega)]
  exact h2 f (by omega)

theorem Goes.bindErr {G : Nat → M β} {H : Nat → β → M δ} {m : Mem} {e : Stop}
    (h : Goes G m (.error e)) : Goes (fun f => G f >>= H f) m (.error e) := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun f hf => ?_⟩
  show (do let (a, m') ← G f m; H f a m') = _
  rw [h f hf]; rfl

theorem Goes.unique {G : Nat → M β} {m : Mem} {r r' : Except Stop (β × Mem)} (h : Goes G m r) (h' : Goes G m r') :
    r = r' := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N', h'⟩ := h'
  rw [← h (max N N') (by omega), ← h' (max N N') (by omega)]

theorem act_ok {x : Act α} {m m1 : Mem} {a : α} : act x m = .ok (a, m1) ↔ x m = .ok (a, m1) := by
  unfold act
  cases x m <;> simp

theorem act_err {x : Act α} {m : Mem} {f : Fault} (h : x m = .error f) : act x m = .error f.toStop := by
  unfold act; rw [h]

theorem halts_fault {x : Act α} (hx : Frugal x) {m : Mem} {f : Fault} (h : x m = .error f) : Halts f.toStop := by
  refine ⟨f.toStop_ne_outOfFuel, ?_⟩
  cases f with
  | outOfMemory => exact absurd h (hx.no m)
  | _ => simp [Fault.toStop]

/-- A primitive action gives something, or stops with an error. -/
theorem act_cases {x : Act α} (hx : Frugal x) (m : Mem) :
    (∃ a m1, x m = .ok (a, m1) ∧ act x m = .ok (a, m1)) ∨
      ∃ f : Fault, Halts f.toStop ∧ act x m = .error f.toStop := by
  cases h : x m with
  | error f => exact .inr ⟨f, halts_fault hx h, act_err h⟩
  | ok r => exact .inl ⟨r.1, r.2, rfl, act_ok.2 h⟩

/-! ## The simulation -/

/-- What `c` gives from `m`, `G` gives with enough fuel, with the same
memory and a value that `Q` relates to it; or it stops with an error of
arithmetic, and `E` holds, or with another error (one that the check of the
safe profile excludes). -/
def Sim (E : Mem → α → Prop) (Q : Mem → α → β → Prop) (m : Mem) (c : M α) (G : Nat → M β) : Prop :=
  ∀ a m1, c m = .ok (a, m1) → (∃ b, Goes G m (.ok (b, m1)) ∧ Q m1 a b) ∨
    ∃ e, Halts e ∧ Goes G m (.error e) ∧ (Arith e = true → E m1 a)

variable {E : Mem → α → Prop} {Q : Mem → α → β → Prop} {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop}
  {m : Mem} {c : M α} {G : Nat → M β}

theorem Sim.succ (h : Sim E Q m c fun f => G (f + 1)) : Sim E Q m c G := by
  intro a m1 hc
  rcases h a m1 hc with ⟨b, h1, h2⟩ | ⟨e, h1, h2, h3⟩
  · exact .inl ⟨b, h1.succ, h2⟩
  · exact .inr ⟨e, h1, h2.succ, h3⟩

theorem Sim.mono {E2 : Mem → α → Prop} {Q2 : Mem → α → β → Prop} (h : Sim E Q m c G)
    (hE : ∀ a m1, c m = .ok (a, m1) → E m1 a → E2 m1 a)
    (hQ : ∀ a m1 b, c m = .ok (a, m1) → Q m1 a b → Q2 m1 a b) : Sim E2 Q2 m c G := by
  intro a m1 hc
  rcases h a m1 hc with ⟨b, h1, h2⟩ | ⟨e, h1, h2, h3⟩
  · exact .inl ⟨b, h1, hQ _ _ _ hc h2⟩
  · exact .inr ⟨e, h1, h2, fun ha => hE _ _ hc (h3 ha)⟩

theorem Sim.bind {d : α → M γ} {H : Nat → β → M δ} (h : Sim E Q m c G)
    (hd : ∀ a b m1, c m = .ok (a, m1) → Q m1 a b → Sim E' Q' m1 (d a) fun f => H f b)
    (he : ∀ a m1 g m2, c m = .ok (a, m1) → E m1 a → d a m1 = .ok (g, m2) → E' m2 g) :
    Sim E' Q' m (c >>= d) fun f => G f >>= H f := by
  intro g m2 hr
  have hr : (do let (a, m') ← c m; d a m') = .ok (g, m2) := hr
  cases hc : c m with
  | error e => rw [hc] at hr; cases hr
  | ok r =>
    obtain ⟨a, m1⟩ := r
    rw [hc] at hr
    rcases h a m1 hc with ⟨b, h1, h2⟩ | ⟨e, h1, h2, h3⟩
    · rcases hd a b m1 hc h2 g m2 hr with ⟨b', h3, h4⟩ | ⟨e, h3, h4, h5⟩
      · exact .inl ⟨b', h1.bind h3, h4⟩
      · exact .inr ⟨e, h3, h1.bind h4, h5⟩
    · exact .inr ⟨e, h1, h2.bindErr, fun ha => he a m1 g m2 hc (h3 ha) hr⟩

/-- The same primitive action. -/
theorem Sim.act {Q : Mem → α → α → Prop} {x : Act α} (h : ∀ a m1, x m = .ok (a, m1) → Q m1 a a) :
    Sim E Q m (act x) fun _ => act x := by
  intro a m1 hc
  exact .inl ⟨a, .const hc, h a m1 (act_ok.1 hc)⟩

theorem Sim.pure {a : α} {b : β} (h : Q m a b) : Sim E Q m (pure a) fun _ => pure b := by
  intro a' m1 hc; cases hc; exact .inl ⟨b, .const rfl, h⟩

/-- Two primitive actions: `y` gives what `x` does, or fails. -/
theorem Sim.acts {x : Act α} {y : Act β} (h : ∀ a m1, x m = .ok (a, m1) →
    (∃ b, y m = .ok (b, m1) ∧ Q m1 a b) ∨ ∃ f, y m = .error f ∧ Halts f.toStop ∧ (Arith f.toStop = true → E m1 a)) :
    Sim E Q m (C.act x) fun _ => C.act y := by
  intro a m1 hc
  rcases h a m1 (act_ok.1 hc) with ⟨b, h1, h2⟩ | ⟨f, h1, h2, h3⟩
  · exact .inl ⟨b, .const (act_ok.2 h1), h2⟩
  · exact .inr ⟨_, h2, .const (act_err h1), h3⟩

theorem Sim.void {G : Nat → M β} (e : Stop) : Sim E Q m (throw e) G := by intro a m1 hc; cases hc

end

/-! ## Reading and writing where no object is -/

section

variable {B : Type} {ctx : Ctx B}

/-- What fails gives nothing. -/
theorem bind_ok {α β : Type} {x : Act α} {f : α → Act β} {m m2 : Mem} {b : β}
    (h : (x >>= f) m = .ok (b, m2)) : ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m2) := by
  have h : (do let (a, m1) ← x m; f a m1) = .ok (b, m2) := h
  cases hx : x m with
  | error e => rw [hx] at h; cases h
  | ok r => rw [hx] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem liftUB_ok {α : Type} {x : Except UB α} {m m1 : Mem} {a : α} (h : liftUB x m = .ok (a, m1)) :
    x = .ok a ∧ m1 = m := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨rfl, rfl⟩

theorem sizeAlignOf_ok {t : CType} {m m1 : Mem} {r : Nat × Nat} (h : sizeAlignOf ctx t m = .ok (r, m1)) :
    sizeAlign ctx.dm ctx.tenv t = some r ∧ m1 = m := by
  unfold sizeAlignOf at h
  cases h1 : sizeAlign ctx.dm ctx.tenv t with
  | none => rw [h1] at h; cases h
  | some p => rw [h1] at h; cases h; exact ⟨rfl, rfl⟩

variable (ctx) in
/-- Nothing can be read or written at `p`: it has no object, or it lies `j`
bytes at most after address 0 or after the end of its object, or anywhere after the end, or at most so many bytes after
an address a page before its object, as in a region of a device (`Mem.Paged.off`). -/
def Dead (m : Mem) (j : Nat) (p : Pointer) : Prop :=
  p.prov = .empty ∨ (p.addr ≤ j ∧ p.addr < 4096) ∨
    (∃ id b s i q, p.prov = .alloc id ∧ m.places[id]? = some (b, s) ∧ i ≤ j ∧ i < 4096 ∧
      2 * s < 2 ^ (8 * ctx.dm.sizeofPointer) ∧ p.addr + q * 2 ^ (8 * ctx.dm.sizeofPointer) = b + s + i) ∨
    (∃ id b s, p.prov = .alloc id ∧ m.places[id]? = some (b, s) ∧ b + s ≤ p.addr ∧
      p.addr < 2 ^ (8 * ctx.dm.sizeofPointer)) ∨
    ∃ id b s i, p.prov = .alloc id ∧ m.places[id]? = some (b, s) ∧ i ≤ j ∧ i < 4096 ∧ p.addr + 4096 ≤ b + i ∧
      p.addr < 2 ^ (8 * ctx.dm.sizeofPointer)

theorem Dead.mono {m m' : Mem} {j : Nat} {p : Pointer} (h : Dead ctx m j p) (he : Mem.Extends m m') :
    Dead ctx m' j p := by
  rcases h with h | h | ⟨id, b, s, i, q, h1, h2, h3⟩ | ⟨id, b, s, h1, h2, h3⟩ | ⟨id, b, s, i, h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨r, e⟩ := he.places
    refine .inr (.inr (.inl ⟨id, b, s, i, q, h1, ?_, h3⟩))
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2
  · obtain ⟨r, e⟩ := he.places
    refine .inr (.inr (.inr (.inl ⟨id, b, s, h1, ?_, h3⟩)))
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2
  · obtain ⟨r, e⟩ := he.places
    refine .inr (.inr (.inr (.inr ⟨id, b, s, i, h1, ?_, h3⟩)))
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2

theorem Dead.check (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) {m : Mem} {j : Nat} {p : Pointer} (h : Dead ctx m j p)
    (hp : m.Paged) {n al : Nat} (hn : 0 < n) {r : AllocId × Nat} : m.check p n al ≠ .ok r := by
  intro hc
  unfold Mem.check at hc
  cases hv : p.prov with
  | empty => rw [hv] at hc; cases hc
  | alloc id =>
    rw [hv] at hc
    cases ha : m.allocs[id]? with
    | none => simp only [ha] at hc; cases hc
    | some a =>
      have h2 : m.places[id]? = some (a.base, a.size) := by simp [Mem.places, ha]
      have hb : 4096 ≤ a.base := (hp (a.base, a.size) (List.mem_of_getElem? h2)).1
      have h10 : p.addr < a.base ∨ a.base + a.size < p.addr + n := by
        rcases h with h | h | ⟨id', b, s, i, q, h1, h3, h4, h5, h6, h7⟩ | ⟨id', b, s, h1, h3, h4, -⟩ |
          ⟨id', b, s, i, h1, h3, h4, h5, h6, -⟩
        · rw [hv] at h; cases h
        · exact .inl (by omega)
        · rw [hv] at h1; cases h1
          rw [h2] at h3; cases h3
          generalize 2 ^ (8 * ctx.dm.sizeofPointer) = X at *
          cases q with
          | zero => omega
          | succ q =>
            have : X ≤ (q + 1) * X := Nat.le_mul_of_pos_left _ (by omega)
            omega
        · rw [hv] at h1; cases h1
          rw [h2] at h3; cases h3
          exact .inr (by omega)
        · rw [hv] at h1; cases h1
          rw [h2] at h3; cases h3
          exact .inl (by omega)
      simp only [ha] at hc
      split at hc
      · cases hc
      split at hc
      · cases hc
      cases hc

theorem Dead.load (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer))
    (hz : ∀ t s a, sizeAlign ctx.dm ctx.tenv t = some (s, a) → 0 < s) {m : Mem} {j : Nat}
    {p : Pointer} (h : Dead ctx m j p) (hp : m.Paged) {t : CType} {r : Value × Mem} : loadVal ctx t p m ≠ .ok r := by
  intro hc
  obtain ⟨v, m1⟩ := r
  unfold loadVal at hc
  obtain ⟨⟨s, a⟩, m2, h1, h2⟩ := bind_ok hc
  obtain ⟨h3, h4⟩ := sizeAlignOf_ok h1
  rw [h4] at h2
  obtain ⟨m3, m4, h5, h6⟩ := bind_ok h2
  cases h5
  obtain ⟨bs, m5, h7, -⟩ := bind_ok h6
  have h8 := (liftUB_ok h7).1
  unfold Mem.loadBytes at h8
  cases h9 : m.check p s a with
  | error e => rw [h9] at h8; cases h8
  | ok r => exact h.check hM hp (hz _ _ _ h3) h9

theorem Dead.store (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer))
    (hz : ∀ t s a, sizeAlign ctx.dm ctx.tenv t = some (s, a) → 0 < s) {m : Mem} {j : Nat}
    {p : Pointer} (h : Dead ctx m j p) (hp : m.Paged) {t : CType} {v : Value} {r : Unit × Mem} :
    storeVal ctx t p v m ≠ .ok r := by
  intro hc
  obtain ⟨u, m1⟩ := r
  unfold storeVal at hc
  obtain ⟨⟨s, a⟩, m2, h1, h2⟩ := bind_ok hc
  obtain ⟨h3, h4⟩ := sizeAlignOf_ok h1
  rw [h4] at h2
  have hs := hz _ _ _ h3
  have hj : ∀ bs : List MemByte, 0 < bs.length → (do
      let m ← get
      set (← liftUB (m.storeBytes p bs a)) : Act Unit) m ≠ .ok (u, m1) := by
    intro bs hb h5
    obtain ⟨m4, m5, h8, h9⟩ := bind_ok h5
    cases h8
    obtain ⟨m6, m7, h10, -⟩ := bind_ok h9
    have h11 := (liftUB_ok h10).1
    unfold Mem.storeBytes at h11
    cases h12 : m.check p bs.length a with
    | error e => rw [h12] at h11; cases h11
    | ok r => exact h.check hM hp hb h12
  dsimp only at h2
  split at h2
  · exact hj _ (by simpa [Mem.encodeInt, Mem.leBytes_length] using hs) h2
  · split at h2
    · exact hj _ (by simp) h2
    · cases h2
  · exact hj _ (by simpa [Mem.encodePtr, Mem.leBytes_length] using hs) h2
  · split at h2
    · exact hj _ (by omega) h2
    · cases h2
  · exact hj _ (by simpa [Mem.encodeInt, Mem.leBytes_length] using hs) h2
  · exact hj _ (by simpa [Mem.encodeInt, Mem.leBytes_length] using hs) h2
  · split at h2
    · exact hj _ (by omega) h2
    · cases h2
  · cases h2
  · cases h2

theorem Dead.member (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) {m : Mem} {j o : Nat} {p : Pointer} (h : Dead ctx m j p)
    (hj : j + o < 4096) :
    Dead ctx m (j + o) { p with addr := (p.addr + o) % 2 ^ (8 * ctx.dm.sizeofPointer) } := by
  rcases h with h | h | ⟨id, b, s, i, q, h1, h2, h3, h4, h5, h6⟩ | ⟨id, b, s, h1, h2, h3, h4⟩ |
      ⟨id, b, s, i, h1, h2, h3, h4, h6, h7⟩
  · exact .inl h
  · refine .inr (.inl ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rotate_left
  rotate_left
  · by_cases h5 : p.addr + o < 2 ^ (8 * ctx.dm.sizeofPointer)
    · refine .inr (.inr (.inr (.inr ⟨id, b, s, i + o, h1, h2, by omega, by omega, ?_⟩)))
      dsimp only
      rw [Nat.mod_eq_of_lt h5]
      exact ⟨by omega, h5⟩
    · refine .inr (.inl ?_)
      dsimp only
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rotate_left
  · by_cases h5 : p.addr + o < 2 ^ (8 * ctx.dm.sizeofPointer)
    · refine .inr (.inr (.inr (.inl ⟨id, b, s, h1, h2, ?_⟩)))
      dsimp only
      rw [Nat.mod_eq_of_lt h5]
      exact ⟨by omega, h5⟩
    · refine .inr (.inl ?_)
      dsimp only
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · refine .inr (.inr (.inl ⟨id, b, s, i + o, q + (p.addr + o) / 2 ^ (8 * ctx.dm.sizeofPointer), h1, h2, by omega, by omega,
      h5, ?_⟩))
    generalize 2 ^ (8 * ctx.dm.sizeofPointer) = X at *
    have h7 := Nat.mod_add_div (p.addr + o) X
    dsimp only
    rw [Nat.add_mul, Nat.mul_comm (_ / X)]
    omega

end

/-! ## What a check of an index gives -/

section

variable {ctx : Ctx Stmt} {env : C.Env}

theorem loadVal_mem {t : CType} {p : Pointer} {m m1 : Mem} {v : Value} (h : loadVal ctx t p m = .ok (v, m1)) :
    m1 = m := by
  unfold loadVal at h
  obtain ⟨⟨s, a⟩, m2, h1, h2⟩ := bind_ok h
  obtain ⟨-, h4⟩ := sizeAlignOf_ok h1
  rw [h4] at h2
  obtain ⟨m3, m4, h5, h6⟩ := bind_ok h2
  cases h5
  obtain ⟨bs, m5, h7, h8⟩ := bind_ok h6
  rw [(liftUB_ok h7).2] at h8
  split at h8
  · exact (liftUB_ok h8).2
  · obtain ⟨q, m6, h9, h10⟩ := bind_ok h8
    cases h10; exact (liftUB_ok h9).2
  · cases h8; rfl
  · obtain ⟨q, m6, h9, h10⟩ := bind_ok h8
    cases h10; exact (liftUB_ok h9).2
  · obtain ⟨q, m6, h9, h10⟩ := bind_ok h8
    cases h10; exact (liftUB_ok h9).2
  · cases h8; rfl
  · cases h8

theorem lookupVar_ok {x : Ident} {m m1 : Mem} {p : Pointer} (h : lookupVar ctx env x m = .ok (p, m1)) :
    (env.lookup x <|> ctx.globals.lookup x) = some p ∧ m1 = m := by
  unfold lookupVar at h
  cases h1 : (env.lookup x <|> ctx.globals.lookup x) with
  | none => rw [h1] at h; cases h
  | some q => rw [h1] at h; cases h; exact ⟨rfl, rfl⟩

/-- An integer value. -/
def IntVal (v : Value) : Prop := (∃ k x, v = .int k x) ∨ (∃ k x t, v = .byte k x t) ∨ v = .missing

theorem IsKind.intVal {k : IntKind} {v : Value} (h : IsKind k v) : IntVal v := by
  rcases h with ⟨x, h⟩ | ⟨-, x, t, h⟩ | h
  · exact .inl ⟨_, _, h⟩
  · exact .inr (.inl ⟨_, _, _, h⟩)
  · exact .inr (.inr h)

theorem castInt_mem {k : IntKind} {v w : Value} {m m1 : Mem} (hv : IntVal v)
    (h : castVal ctx (.int k) v m = .ok (w, m1)) : m1 = m ∧ IntVal w := by
  refine ⟨?_, (kind_castVal.val _ _ _ h).intVal⟩
  rcases hv with ⟨k', x, rfl⟩ | ⟨k', x, t, rfl⟩ | rfl
  · have : castVal ctx (.int k) (.int k' x) = pure (.int k (ctx.dm.convert k x)) := by cases k <;> rfl
    rw [this] at h; cases h; rfl
  · cases hc : k.isChar with
    | true =>
      have : castVal ctx (.int k) (.byte k' x t) = pure (.byte k (ctx.dm.convert k x) t) := by
        cases k <;> first | rfl | cases hc
      rw [this] at h; cases h; rfl
    | false =>
      have : castVal ctx (.int k) (.byte k' x t) =
          (do return .int k (ctx.dm.convert k (← tagInt x t)) : Act Value) := by
        cases k <;> first | rfl | cases hc
      rw [this] at h
      cases t with
      | indet => cases h
      | prov => cases h; rfl
  · have : castVal ctx (.int k) .missing = throw (.ub .missingReturn) := by cases k <;> rfl
    rw [this] at h; cases h

theorem asIntOf_ok {k : IntKind} {v : Value} {m m1 : Mem} {x : Int} (h : asIntOf k v m = .ok (x, m1)) :
    v = .int k x ∧ m1 = m := by
  unfold asIntOf at h
  split at h
  · split at h
    · rename_i e; subst e; cases h; exact ⟨rfl, rfl⟩
    · cases h
  all_goals cases h

theorem binop_mem {o : DataModel.ArithOp} {k : IntKind} {a : Int} {v w : Value} {m m1 : Mem}
    (h : binopVal ctx o k a v m = .ok (w, m1)) : m1 = m ∧ IntVal w := by
  unfold binopVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  have h3 : m2 = m := by
    split at h1
    · unfold asPromInt at h1; split at h1 <;> cases h1; rfl
    · exact (asIntOf_ok h1).2
  rw [h3] at h2
  obtain ⟨c, m3, h4, h5⟩ := bind_ok h2
  cases h5
  exact ⟨(liftUB_ok h4).2, .inl ⟨_, _, rfl⟩⟩

/-- The operands of an operator, evaluated. -/
theorem goes_binop {o : DataModel.ArithOp} {k : IntKind} {a b : Expr} {m m1 m2 : Mem} {x : Int} {w : Value}
    {r : Except Stop (Value × Mem)}
    (h1 : Goes (fun f => evalRv ctx env f a) m (.ok (.int k x, m1)))
    (h2 : Goes (fun f => evalRv ctx env f b) m1 (.ok (w, m2))) (h3 : act (binopVal ctx o k x w) m2 = r) :
    Goes (fun f => evalRv ctx env f (.binop o k a b)) m r := by
  apply Goes.succ
  simp only [evalRv]
  refine h1.bind (Goes.bind (b := x) (m1 := m1) (.const ?_) (h2.bind (.const h3)))
  simp [asIntOf, act, pure, StateT.pure, Except.pure]

theorem goes_binop1 {o : DataModel.ArithOp} {k : IntKind} {a b : Expr} {m : Mem} {e : Stop}
    (h1 : Goes (fun f => evalRv ctx env f a) m (.error e)) :
    Goes (fun f => evalRv ctx env f (.binop o k a b)) m (.error e) := by
  apply Goes.succ
  simp only [evalRv]
  exact h1.bindErr

theorem goes_binop2 {o : DataModel.ArithOp} {k : IntKind} {a b : Expr} {m m1 : Mem} {x : Int} {e : Stop}
    (h1 : Goes (fun f => evalRv ctx env f a) m (.ok (.int k x, m1)))
    (h2 : Goes (fun f => evalRv ctx env f b) m1 (.error e)) :
    Goes (fun f => evalRv ctx env f (.binop o k a b)) m (.error e) := by
  apply Goes.succ
  simp only [evalRv]
  refine h1.bind (Goes.bind (b := x) (m1 := m1) (.const ?_) h2.bindErr)
  simp [asIntOf, act, pure, StateT.pure, Except.pure]

/-- A left operand of another kind stops the program, but not with an error
of arithmetic. -/
theorem goes_binopKind {o : DataModel.ArithOp} {k : IntKind} {a b : Expr} {m m1 : Mem} {w : Value}
    (h1 : Goes (fun f => evalRv ctx env f a) m (.ok (w, m1))) (hw : ∀ x, w ≠ .int k x) :
    ∃ e, Halts e ∧ Arith e = false ∧ Goes (fun f => evalRv ctx env f (.binop o k a b)) m (.error e) := by
  have h : ∃ f : Fault, asIntOf k w m1 = .error f ∧ Arith f.toStop = false := by
    unfold asIntOf
    split
    · split
      · rename_i x e; subst e; exact absurd rfl (hw _)
      · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  obtain ⟨f, h2, h3⟩ := h
  refine ⟨_, halts_fault (frugal_asIntOf ..) h2, h3, ?_⟩
  apply Goes.succ
  simp only [evalRv]
  exact h1.bind (Goes.bindErr (.const (act_err h2)))

/-- A term that only reads ends, without a change of the memory. -/
theorem pureT_goes : ∀ {c : Expr}, pureT c = true → ∀ m : Mem,
    (∃ v, IntVal v ∧ Goes (fun f => evalRv ctx env f c) m (.ok (v, m))) ∨
      ∃ e, Halts e ∧ Goes (fun f => evalRv ctx env f c) m (.error e) := by
  intro c
  fun_induction pureT c with
  | case1 k v =>
    intro _ m
    rcases act_cases (x := Interp.constVal ctx k v) (frugal_constVal ..) m with ⟨a, m1, h1, h2⟩ | ⟨f, h1, h2⟩
    · have hm : m1 = m ∧ IntVal a := by
        unfold Interp.constVal at h1; split at h1 <;> cases h1; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
      rw [hm.1] at h2
      exact .inl ⟨a, hm.2, .succ (by simp only [evalRv]; exact .const h2)⟩
    · exact .inr ⟨_, h1, .succ (by simp only [evalRv]; exact .const h2)⟩
  | case2 k x =>
    intro _ m
    rcases act_cases (x := lookupVar ctx env x) (frugal_lookupVar ..) m with ⟨p, m1, h1, h2⟩ | ⟨f, h1, h2⟩
    · have hm : m1 = m := (lookupVar_ok h1).2
      rw [hm] at h2
      have hv : Goes (fun f => evalLv ctx env f (.var x)) m (.ok (p, m)) :=
        .succ (by simp only [evalLv]; exact .const h2)
      rcases act_cases (x := loadVal ctx (.int k) p) (frugal_loadVal ..) m with ⟨a, m2, h3, h4⟩ | ⟨f, h3, h4⟩
      · rw [loadVal_mem h3] at h4
        exact .inl ⟨a, (kind_loadVal.val _ _ _ h3).intVal, .succ (by simp only [evalRv]; exact hv.bind (.const h4))⟩
      · exact .inr ⟨_, h3, .succ (by simp only [evalRv]; exact hv.bind (.const h4))⟩
    · refine .inr ⟨_, h1, .succ ?_⟩
      simp only [evalRv]
      exact Goes.bindErr (.succ (by simp only [evalLv]; exact .const h2))
  | case3 s k a ih =>
    intro h m
    rcases ih h m with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
    · rcases act_cases (x := castVal ctx (.int k) v) (frugal_castVal ..) m with ⟨a, m2, h3, h4⟩ | ⟨f, h3, h4⟩
      · obtain ⟨h5, h6⟩ := castInt_mem h1 h3
        rw [h5] at h4
        exact .inl ⟨a, h6, .succ (by simp only [evalRv]; exact h2.bind (.const h4))⟩
      · exact .inr ⟨_, h3, .succ (by simp only [evalRv]; exact h2.bind (.const h4))⟩
    · exact .inr ⟨e, h1, .succ (by simp only [evalRv]; exact h2.bindErr)⟩
  | case4 o k a b iha ihb =>
    intro h m
    simp only [Bool.and_eq_true] at h
    rcases iha h.1 m with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
    · by_cases hv : ∃ x, v = .int k x
      · obtain ⟨x, rfl⟩ := hv
        rcases ihb h.2 m with ⟨w, h3, h4⟩ | ⟨e, h3, h4⟩
        · rcases act_cases (x := binopVal ctx o k x w) (frugal_binopVal ..) m with ⟨a, m2, h5, h6⟩ | ⟨f, h5, h6⟩
          · obtain ⟨h7, h8⟩ := binop_mem h5
            rw [h7] at h6
            exact .inl ⟨a, h8, goes_binop h2 h4 h6⟩
          · exact .inr ⟨_, h5, goes_binop h2 h4 h6⟩
        · exact .inr ⟨e, h3, goes_binop2 h2 h4⟩
      · obtain ⟨e, h3, -, h4⟩ := goes_binopKind (o := o) (b := b) h2 fun x e => hv ⟨x, e⟩
        exact .inr ⟨e, h3, h4⟩
    · exact .inr ⟨e, h1, goes_binop1 h2⟩
  | case5 c h1 h2 h3 h4 => intro h; cases h

/-- What the check of an index gives, where the index is `y` and the term
`z`: the index, or an error of arithmetic (§6.5.7p4, §6.5p5). -/
theorem goes_checkedIx {k : IntKind} (hw' : 0 < ctx.dm.width k) (hk : ctx.dm.isSigned k = true)
    {a c : Expr} {m m1 : Mem} {y z : Int}
    (h1 : Goes (fun f => evalRv ctx env f a) m (.ok (.int k y, m1)))
    (h2 : Goes (fun f => evalRv ctx env f c) m1 (.ok (.int k z, m1))) (h0 : ctx.dm.inRange .int 0) :
    (0 ≤ y ∧ ctx.dm.inRange k y ∧ ctx.dm.inRange k (y + z) ∧
      Goes (fun f => evalRv ctx env f (checkedIx k a c)) m (.ok (.int k y, m1))) ∨
    (¬ (0 ≤ y ∧ ctx.dm.inRange k y ∧ ctx.dm.inRange k (y + z)) ∧ ∃ e, Halts e ∧
      Goes (fun f => evalRv ctx env f (checkedIx k a c)) m (.error e)) := by
  have hz : Goes (fun f => evalRv ctx env f (.intConst .int 0)) m1 (.ok (.int .int 0, m1)) := by
    apply Goes.succ; simp only [evalRv]; refine .const ?_
    simp [Interp.constVal, h0, act, pure, StateT.pure, Except.pure]
  by_cases hy : 0 ≤ y ∧ ctx.dm.inRange k y
  · have hs : act (binopVal ctx .shl k y (.int .int 0)) m1 = .ok (.int k y, m1) := by
      have : ctx.dm.arith .shl k y 0 = .ok y := by
        simp only [DataModel.arith, hk, ↓reduceIte, Int.toNat_zero, Int.pow_zero, Int.mul_one]
        rw [ite_eq_right (by omega), ite_eq_left ⟨hy.1, by simpa using hy.2⟩]
      simp only [binopVal, DataModel.ArithOp.isShift, ↓reduceIte, asPromInt, pure_bind, this, liftUB]
      rfl
    have h3 := goes_binop h1 hz hs
    by_cases ha : ctx.dm.inRange k (y + z)
    · refine .inl ⟨hy.1, hy.2, ha, ?_⟩
      have hp : act (binopVal ctx .add k y (.int k z)) m1 = .ok (.int k (y + z), m1) := by
        have : ctx.dm.arith .add k y z = .ok (y + z) := by
          simp only [DataModel.arith, DataModel.wrapOrOverflow, hk, ↓reduceIte, ha, decide_true]
        simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, this,
          liftUB]
        rfl
      refine goes_binop (goes_binop h3 h2 hp) h2 ?_
      have : ctx.dm.arith .sub k (y + z) z = .ok y := by
        simp only [DataModel.arith, DataModel.wrapOrOverflow, hk, ↓reduceIte, Int.add_sub_cancel, hy.2, decide_true]
      simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, this,
        liftUB]
      rfl
    · refine .inr ⟨fun h => ha h.2.2, .ub .signedOverflow, halts_ub _, ?_⟩
      refine goes_binop1 (goes_binop h3 h2 ?_)
      have : ctx.dm.arith .add k y z = .error .signedOverflow := by
        simp only [DataModel.arith, DataModel.wrapOrOverflow, hk, ↓reduceIte, ha, decide_false, Bool.false_eq_true]
      simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, this,
        liftUB]
      rfl
  · refine .inr ⟨fun h => hy ⟨h.1, h.2.1⟩, .ub .shiftOverflow, halts_ub _, ?_⟩
    refine goes_binop1 (goes_binop1 (goes_binop h1 hz ?_))
    have : ctx.dm.arith .shl k y 0 = .error .shiftOverflow := by
      simp only [DataModel.arith, hk, ↓reduceIte, Int.toNat_zero, Int.pow_zero, Int.mul_one]
      rw [ite_eq_right (by omega), ite_eq_right (by simpa using hy)]
    simp only [binopVal, DataModel.ArithOp.isShift, ↓reduceIte, asPromInt, pure_bind, this, liftUB]
    rfl

end

/-! ## The two programs -/

/-- The object of type `t` at `p`: an allocation of its size that starts
there. -/
def ObjAt (ctx : Ctx Stmt) (m : Mem) (p : Pointer) (t : CType) : Prop :=
  ∀ z al, sizeAlign ctx.dm ctx.tenv t = some (z, al) → ∃ id, p.prov = .alloc id ∧ m.places[id]? = some (p.addr, z)

theorem ObjAt.mono {ctx : Ctx Stmt} {m m' : Mem} {p : Pointer} {t : CType} (h : ObjAt ctx m p t)
    (he : Mem.Extends m m') : ObjAt ctx m' p t := by
  intro z al hz
  obtain ⟨id, h1, h2⟩ := h z al hz
  obtain ⟨r, e⟩ := he.places
  refine ⟨id, h1, ?_⟩
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2

/-- The objects in scope have the types that `Γ` says (§6.2.1p4). -/
def EnvOk (ctx : Ctx Stmt) (Γ : Scope) (env : C.Env) (m : Mem) : Prop :=
  ∀ x t p, Γ.lookup x = some t → (env.lookup x <|> ctx.globals.lookup x) = some p → ObjAt ctx m p t

/-- The objects in scope are allocations of the memory, and the elaborator's objects for an address and for a value are
two, those of the function or, if it has none, of the program (§6.2.1p4). -/
structure Own (ctx : Ctx Stmt) (e : C.Env) (m : Mem) : Prop where
  low : ∀ x p, (e.lookup x <|> ctx.globals.lookup x) = some p → ∃ id, p.prov = .alloc id ∧ id < m.places.length
  sep : ∀ p q, (e.lookup placeVar <|> ctx.globals.lookup placeVar) = some p →
    (e.lookup valueVar <|> ctx.globals.lookup valueVar) = some q → p.prov ≠ q.prov

theorem Own.mono {ctx : Ctx Stmt} {e : C.Env} {m m' : Mem} (h : Own ctx e m) (he : Mem.Extends m m') : Own ctx e m' :=
  ⟨fun x p hx => by
    obtain ⟨id, h1, h2⟩ := h.low x p hx
    exact ⟨id, h1, Nat.lt_of_lt_of_le h2 he.places.length_le⟩, h.sep⟩

/-- What holds where an expression or a statement in the scope `Γ` runs:
`G` are the types of the objects of static storage duration. -/
structure Good (ctx : Ctx Stmt) (G Γ : Scope) (e : C.Env) (m : Mem) : Prop where
  env : EnvOk ctx Γ e m
  globals : EnvOk ctx G [] m
  paged : m.Paged
  /-- The elaborator's objects. -/
  own : Own ctx e m
  /-- Those in a function that is called. -/
  ownG : Own ctx [] m

theorem Good.mono {ctx : Ctx Stmt} {G Γ : Scope} {env : C.Env} {m m' : Mem} (h : Good ctx G Γ env m)
    (he : Mem.Extends m m') : Good ctx G Γ env m' :=
  ⟨fun x t p h1 h2 => (h.env x t p h1 h2).mono he, fun x t p h1 h2 => (h.globals x t p h1 h2).mono he,
    he.paged h.paged, h.own.mono he, h.ownG.mono he⟩

/-- The program that runs in `ctx`, and the functions `F` that are its
functions with checks put in. -/
structure Setup (loose : Bool) (G : Scope) (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) : Prop where
  sane : Sane ctx.dm
  space : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer)
  sizes : ∀ t s a, sizeAlign ctx.dm ctx.tenv t = some (s, a) → 0 < s
  main : MainInt ctx
  funs : ∀ id, (ctx.funcs.lookup id = none ∧ F.lookup id = none) ∨ ∃ f g, F.lookup id = some f ∧
    ctx.funcs.lookup id = some g ∧ RelF loose ctx.dm ctx.tenv ctx.mainName G f g

/-- The context of the program with checks. -/
abbrev withFuncs (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) : Ctx Stmt := { ctx with funcs := F }

/-- The elaborator's object for an address holds a pointer through which
nothing can be read or written (`Dead`). -/
def PlDead (ctx : Ctx Stmt) (env : C.Env) (m : Mem) : Prop :=
  ∃ p id a q j, (env.lookup placeVar <|> ctx.globals.lookup placeVar) = some p ∧ p.prov = .alloc id ∧ m.allocs[id]? = some a ∧
    a.base = p.addr ∧ a.bytes.take ctx.dm.sizeofPointer = Mem.encodePtr ctx.dm.sizeofPointer q ∧
    q.addr < 2 ^ (8 * ctx.dm.sizeofPointer) ∧ Dead ctx m j q

/-- Where the program with checks may stop with an error of arithmetic, in
an lvalue. -/
def ELv (loose : Bool) (ctx : Ctx Stmt) : Mode → Mem → Pointer → Prop
  | .dl j, m, p => loose = true ∨ Dead ctx m j p
  | _, _, _ => loose = true

/-- Where the program with checks may stop with an error of arithmetic, in
an rvalue. -/
def ERv (loose : Bool) (ctx : Ctx Stmt) (env : C.Env) : Mode → Mem → Value → Prop
  | .dp j, m, v => loose = true ∨ ∃ p, v = .ptr p ∧ Dead ctx m j p
  | .pl, m, _ => loose = true ∨ PlDead ctx env m
  | _, _, _ => loose = true

/-- How the value `b` of the program with checks is related to the value `a`
of the program without. -/
def QRv (ctx : Ctx Stmt) : Mode → Mem → Value → Value → Prop
  | .ix, _, a, b => b = a ∨ ∃ k x, a.num? = some x ∧ b = .int k x
  | .cv k, _, a, b => ∀ y, b = .int k y → ∃ x, a.num? = some x ∧ (y = x ∨ y < 0 ∧ ctx.dm.maxValue k < x)
  | .tr, m, a, b => ∀ t m2, truth a m = .ok (t, m2) → truth b m = .ok (t, m2)
  | _, _, a, b => b = a

/-- What the mode says about the runs of two related expressions, the one
without checks with the fuel `n`. -/
def SimE (loose : Bool) (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) (n : Nat) (env : C.Env) (m : Mem) :
    Mode → Expr → Expr → Prop
  | .lv, a, b => Sim (ELv loose ctx .lv) (fun _ p q => q = p) m (evalLv ctx env n b)
      fun f => evalLv (withFuncs ctx F) env f a
  | .dl j, a, b => Sim (ELv loose ctx (.dl j)) (fun _ p q => q = p) m (evalLv ctx env n b)
      fun f => evalLv (withFuncs ctx F) env f a
  | mode, a, b => Sim (ERv loose ctx env mode) (QRv ctx mode) m (evalRv ctx env n b)
      fun f => evalRv (withFuncs ctx F) env f a

/-- The simulation for all the evaluation functions, with the fuel `n` for
the program without checks. -/
structure SimAll (loose : Bool) (G : Scope) (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) (n : Nat) : Prop where
  expr : ∀ {Γ : Scope} {mode : Mode} {a b : Expr} {env : C.Env} {m : Mem},
    Rel loose ctx.dm ctx.tenv Γ mode a b → Good ctx G Γ env m → SimE loose ctx F n env m mode a b
  args : ∀ {Γ : Scope} {as bs : List Expr} {env : C.Env} {m : Mem}, as.length = bs.length →
    (∀ p ∈ as.zip bs, Rel loose ctx.dm ctx.tenv Γ .rv p.1 p.2) → Good ctx G Γ env m →
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m (evalArgs ctx env n bs)
      fun f => evalArgs (withFuncs ctx F) env f as
  call : ∀ {t : CType} {fv : Value} {vs : List Value} {m : Mem}, Good ctx G G [] m →
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m (callFun ctx n t fv vs)
      fun f => callFun (withFuncs ctx F) f t fv vs
  stmt : ∀ {Γ : Scope} {s' s : Stmt} {tgt : Option Label} {env : C.Env} {m : Mem},
    RelS loose ctx.dm ctx.tenv Γ s' s → Good ctx G Γ env m →
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m (execStmt ctx env n s tgt)
      fun f => execStmt (withFuncs ctx F) env f s' tgt

section

variable {loose : Bool} {G : Scope} {ctx : Ctx Stmt} {F : List (AllocId × FunDef)}

/-- An action of the program without checks and the same action of the
program with them. -/
theorem Sim.prim {α : Type} {E : Mem → α → Prop} {m : Mem} {x : Act α} :
    Sim E (fun _ p q => q = p) m (C.act x) fun _ => C.act x := .act fun _ _ _ => rfl

theorem evalLv_ext (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {e : Expr} {m m1 : Mem} {p : Pointer}
    (h : evalLv ctx env n e m = .ok (p, m1)) : Mem.Extends m m1 := ((postAll H.sane n).lv env e m p m1 h).1

theorem evalRv_ext (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {e : Expr} {m m1 : Mem} {v : Value}
    (h : evalRv ctx env n e m = .ok (v, m1)) : Mem.Extends m m1 := ((postAll H.sane n).rv env e m v m1 h).1

/-- The left lvalue of an operator, and then the rest. -/
theorem Sim.lvThen {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Expr}
    {env : C.Env} {m : Mem} (hr : Rel loose ctx.dm ctx.tenv Γ .lv a b) (hg : Good ctx G Γ env m)
    {γ δ : Type} {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop} (hE : loose = true → ∀ m v, E' m v)
    {d : Pointer → M γ} {K : Nat → Pointer → M δ}
    (hd : ∀ p m1, Good ctx G Γ env m1 → Sim E' Q' m1 (d p) fun f => K f p) :
    Sim E' Q' m (evalLv ctx env n b >>= d) fun f => evalLv (withFuncs ctx F) env f a >>= K f :=
  Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact hd p m1 (hg.mono (evalLv_ext H hc)))
    fun _ _ _ _ _ h _ => hE h _ _

/-- An lvalue that may be dead, where the rest reads or writes through it. -/
theorem Sim.dlThen {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Expr}
    {env : C.Env} {m : Mem} {j : Nat} (hr : Rel loose ctx.dm ctx.tenv Γ (.dl j) a b) (hg : Good ctx G Γ env m)
    {γ δ : Type} {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop} (hE : loose = true → ∀ m v, E' m v)
    {d : Pointer → M γ} {K : Nat → Pointer → M δ}
    (hd : ∀ p m1, Good ctx G Γ env m1 → Sim E' Q' m1 (d p) fun f => K f p)
    (hx : ∀ p m1 r, Good ctx G Γ env m1 → Dead ctx m1 j p → d p m1 ≠ .ok r) :
    Sim E' Q' m (evalLv ctx env n b >>= d) fun f => evalLv (withFuncs ctx F) env f a >>= K f :=
  Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact hd p m1 (hg.mono (evalLv_ext H hc)))
    fun p m1 g m2 hc h hdp => by
      rcases h with h | h
      · exact hE h _ _
      · exact absurd hdp (hx p m1 _ (hg.mono (evalLv_ext H hc)) h)

/-- An rvalue, and then the rest. -/
theorem Sim.rvThen {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Expr}
    {env : C.Env} {m : Mem} (hr : Rel loose ctx.dm ctx.tenv Γ .rv a b) (hg : Good ctx G Γ env m)
    {γ δ : Type} {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop} (hE : loose = true → ∀ m v, E' m v)
    {d : Value → M γ} {K : Nat → Value → M δ}
    (hd : ∀ p m1, Good ctx G Γ env m1 → Sim E' Q' m1 (d p) fun f => K f p) :
    Sim E' Q' m (evalRv ctx env n b >>= d) fun f => evalRv (withFuncs ctx F) env f a >>= K f :=
  Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact hd p m1 (hg.mono (evalRv_ext H hc)))
    fun _ _ _ _ _ h _ => hE h _ _

/-- An index, and then the rest, for which only its number matters. -/
theorem Sim.ixThen {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Expr}
    {env : C.Env} {m : Mem} (hr : Rel loose ctx.dm ctx.tenv Γ .ix a b) (hg : Good ctx G Γ env m)
    {γ δ : Type} {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop} (hE : loose = true → ∀ m v, E' m v)
    {d : Value → M γ} {K : Nat → Value → M δ}
    (hd : ∀ p q m1, Good ctx G Γ env m1 → QRv ctx .ix m1 p q → Sim E' Q' m1 (d p) fun f => K f q) :
    Sim E' Q' m (evalRv ctx env n b >>= d) fun f => evalRv (withFuncs ctx F) env f a >>= K f :=
  Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => hd p q m1 (hg.mono (evalRv_ext H hc)) hq)
    fun _ _ _ _ _ h _ => hE h _ _

theorem truth_mem {v : Value} {m m1 : Mem} {t : Bool} (h : truth v m = .ok (t, m1)) : m1 = m := by
  unfold truth at h
  split at h
  · cases h; rfl
  · rename_i t'; cases t' <;> cases h; rfl
  · obtain ⟨m2, m3, h1, h2⟩ := bind_ok h
    cases h1
    obtain ⟨b, m4, h3, h4⟩ := bind_ok h2
    cases h4; exact (liftUB_ok h3).2
  · cases h
  · cases h

/-- A condition, and then the rest, for which only its truth matters. -/
theorem Sim.trThen {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Expr}
    {env : C.Env} {m : Mem} (hr : Rel loose ctx.dm ctx.tenv Γ .tr a b) (hg : Good ctx G Γ env m)
    {γ δ : Type} {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop} (hE : loose = true → ∀ m v, E' m v)
    {d : Bool → M γ} {K : Nat → Bool → M δ}
    (hd : ∀ t m1, Good ctx G Γ env m1 → Sim E' Q' m1 (d t) fun f => K f t) :
    Sim E' Q' m (evalRv ctx env n b >>= fun v => C.act (truth v) >>= d)
      fun f => evalRv (withFuncs ctx F) env f a >>= fun v => C.act (truth v) >>= K f :=
  Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by
      have hg1 := hg.mono (evalRv_ext H hc)
      refine Sim.bind (E := fun _ _ => False) (Q := fun _ x y => y = x) (Sim.acts fun t m2 h => ?_) ?_ ?_
      · exact .inl ⟨t, hq t m2 h, rfl⟩
      · intro t t' m2 h e
        cases e
        rw [truth_mem (act_ok.1 h)]
        exact hd t m1 hg1
      · intro _ _ _ _ _ h; exact h.elim)
    fun _ _ _ _ _ h _ => hE h _ _

/-- A primitive action that both programs do, and then the rest. -/
theorem Sim.primThen {α γ δ : Type} {Γ : Scope} {env : C.Env} {m : Mem} {x : Act α} (hx : Grows x)
    (hg : Good ctx G Γ env m) {E' : Mem → γ → Prop} {Q' : Mem → γ → δ → Prop}
    {d : α → M γ} {K : Nat → α → M δ}
    (hd : ∀ a m1, x m = .ok (a, m1) → Good ctx G Γ env m1 → Sim E' Q' m1 (d a) fun f => K f a) :
    Sim E' Q' m (C.act x >>= d) fun f => C.act x >>= K f :=
  Sim.bind (E := fun _ _ => False) Sim.prim
    (fun a b m1 h e => by cases e; exact hd a m1 (act_ok.1 h) (hg.mono (hx.ext _ _ _ (act_ok.1 h))))
    fun _ _ _ _ _ h => h.elim

/-- The program with checks goes on alone. -/
theorem Sim.right {α β δ : Type} {E : Mem → α → Prop} {Q : Mem → α → β → Prop} {E' : Mem → α → Prop}
    {Q' : Mem → α → δ → Prop} {m : Mem} {c : M α} {K : Nat → M β} {L : Nat → β → M δ} (h : Sim E Q m c K)
    (hE : ∀ a m1, c m = .ok (a, m1) → E m1 a → E' m1 a)
    (hd : ∀ a b m1, c m = .ok (a, m1) → Q m1 a b → (∃ b', Goes (fun f => L f b) m1 (.ok (b', m1)) ∧ Q' m1 a b') ∨
      ∃ e, Halts e ∧ Goes (fun f => L f b) m1 (.error e) ∧ (Arith e = true → E' m1 a)) :
    Sim E' Q' m c fun f => K f >>= L f := by
  intro a m1 hc
  rcases h a m1 hc with ⟨b, h1, h2⟩ | ⟨e, h1, h2, h3⟩
  · rcases hd a b m1 hc h2 with ⟨b', h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · exact .inl ⟨b', h1.bind h3, h4⟩
    · exact .inr ⟨e, h3, h1.bind h4, h5⟩
  · exact .inr ⟨e, h1, h2.bindErr, fun ha => hE _ _ hc (h3 ha)⟩

theorem asInt_ix {m : Mem} {a b : Value} (h : QRv ctx .ix m a b) : asInt b = asInt a := by
  rcases h with rfl | ⟨k, x, h1, rfl⟩
  · rfl
  · unfold Value.num? at h1
    split at h1 <;> cases h1 <;> rfl

theorem castVal_int {k k' : IntKind} {x : Int} : castVal ctx (.int k) (.int k' x) =
    pure (.int k (ctx.dm.convert k x)) := by cases k <;> rfl

theorem castVal_byte {k k' : IntKind} (hk : k.isChar = false) {x : Int} {t : ByteTag} :
    castVal ctx (.int k) (.byte k' x t) = (do return .int k (ctx.dm.convert k (← tagInt x t)) : Act Value) := by
  cases k <;> first | rfl | cases hk

theorem castVal_missing {k : IntKind} : castVal ctx (.int k) .missing = throw (.ub .missingReturn) := by
  cases k <;> rfl

/-- The conversion of an index to a kind that is no character type depends
on its number only (§6.3.1.3). -/
theorem castVal_ix {k : IntKind} (hk : k.isChar = false) {m : Mem} {a b : Value} (h : QRv ctx .ix m a b) :
    castVal ctx (.int k) b = castVal ctx (.int k) a := by
  rcases h with rfl | ⟨k', x, h1, rfl⟩
  · rfl
  · unfold Value.num? at h1
    split at h1 <;> cases h1
    · rw [castVal_int, castVal_int]
    · rw [castVal_int, castVal_byte hk]; rfl

theorem inKind_ok (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {e : Expr} {m m1 : Mem} {v : Value}
    (h : evalRv ctx env n e m = .ok (v, m1)) : InKind ctx.dm v := ((postAll H.sane n).rv env e m v m1 h).2

theorem Rel.castNum_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {s : CType} {k : IntKind} {a b : Expr}
    (hk : k.isChar = false ∨ isNum b = true) (hb : kindOf b = some k) (h : SimE loose ctx F n env m .ix a b) :
    SimE loose ctx F n env m .rv (.cast s (.int k) a) b := by
  apply Sim.succ
  simp only [evalRv]
  refine Sim.right h (fun _ _ _ h => h) fun v w m1 hc hq => ?_
  have hin := inKind_ok H hc
  have hint : (∃ x, v = .int k x) ∨ v = .missing := by
    rcases kindOf_val H.main n env b k hb m v m1 hc with h1 | ⟨h1, x, t, rfl⟩ | h1
    · exact .inl h1
    · rcases hk with hk | hk
      · rw [hk] at h1; cases h1
      · obtain ⟨_, _, h2⟩ := isNum_val H.main hk m _ m1 hc; cases h2
    · exact .inr h1
  rcases hint with ⟨x, rfl⟩ | rfl
  · refine .inl ⟨.int k x, .const (act_ok.2 ?_), rfl⟩
    have hx : ctx.dm.convert k x = x := ctx.dm.convert_of_inRange k x (H.sane.width k) hin
    rcases hq with rfl | ⟨k', x', h1, rfl⟩
    · rw [castVal_int, hx]; rfl
    · cases h1; rw [castVal_int, hx]; rfl
  · refine .inr ⟨.ub .missingReturn, halts_ub _, .const ?_, by simp [Arith]⟩
    rcases hq with rfl | ⟨k', x', h1, -⟩
    · rw [castVal_missing]; rfl
    · cases h1

theorem Rel.castCv_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {s : CType} {k k' : IntKind}
    {a b : Expr} (hk : k.isChar = false) (hs : ctx.dm.isSigned k = true) (hb : kindOf b = some k')
    (hw : ctx.dm.width k' ≤ ctx.dm.width k) (h : SimE loose ctx F n env m .ix a b) :
    SimE loose ctx F n env m (.cv k) (.cast s (.int k) a) b := by
  apply Sim.succ
  simp only [evalRv]
  refine Sim.right h (fun _ _ _ h => h) fun v w m1 hc hq => ?_
  have hin := inKind_ok H hc
  rw [show C.act (castVal (withFuncs ctx F) (.int k) w) = C.act (castVal ctx (.int k) w) from rfl, castVal_ix hk hq]
  -- the number of the index, if it has one, is one of its kind
  have hnum : (∃ x, v.num? = some x ∧ ctx.dm.inRange k' x ∧ castVal ctx (.int k) v = pure (.int k (ctx.dm.convert k x))) ∨
      ∃ u, castVal ctx (.int k) v = throw (.ub u) ∧ Arith (.ub u) = false := by
    rcases kindOf_val H.main n env b k' hb m v m1 hc with ⟨x, rfl⟩ | ⟨-, x, t, rfl⟩ | rfl
    · exact .inl ⟨x, rfl, hin, castVal_int⟩
    · rw [castVal_byte hk]
      cases t with
      | indet => exact .inr ⟨.uninitialized, rfl, rfl⟩
      | prov => exact .inl ⟨x, rfl, hin, rfl⟩
    · exact .inr ⟨.missingReturn, castVal_missing, rfl⟩
  rcases hnum with ⟨x, h1, h2, h3⟩ | ⟨u, h3, h4⟩
  · refine .inl ⟨_, .const (act_ok.2 (by rw [h3]; rfl)), fun y hy => ⟨x, h1, ?_⟩⟩
    cases hy
    have hp := H.sane.width k
    have hp' := H.sane.width k'
    by_cases hx : ctx.dm.inRange k x
    · exact .inl (ctx.dm.convert_of_inRange k x hp hx)
    · -- a value of an unsigned kind of the same width, in its upper half
      have hkb : k ≠ .bool := by rintro rfl; cases hs
      have e1 : (2 : Int) ^ ctx.dm.width k = 2 * 2 ^ (ctx.dm.width k - 1) := by
        obtain ⟨w, hw⟩ : ∃ w, ctx.dm.width k = w + 1 := ⟨ctx.dm.width k - 1, by omega⟩
        rw [hw, Int.pow_succ, Nat.add_sub_cancel]; omega
      have e2 : (2 : Int) ^ ctx.dm.width k' ≤ 2 ^ ctx.dm.width k := by
        exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) hw
      have e3 : (2 : Int) ^ (ctx.dm.width k' - 1) ≤ 2 ^ (ctx.dm.width k - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      have e4 : (0 : Int) < 2 ^ (ctx.dm.width k - 1) := Int.pow_pos (by decide)
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hs, ↓reduceIte] at h2 hx ⊢
      have h5 : (2 : Int) ^ (ctx.dm.width k - 1) ≤ x ∧ x < 2 ^ ctx.dm.width k := by
        split at h2 <;> omega
      refine .inr ⟨?_, by omega⟩
      simp only [DataModel.convert, hkb, ↓reduceIte, hs]
      have h6 : Int.bmod x (2 ^ ctx.dm.width k) = x - 2 ^ ctx.dm.width k := by
        have h7 : ((2 ^ ctx.dm.width k : Nat) : Int) = 2 ^ ctx.dm.width k := by exact_mod_cast rfl
        rw [Int.bmod_def, h7, Int.emod_eq_of_lt (by omega) h5.2]
        split <;> omega
      rw [h6]; omega
  · exact .inr ⟨.ub u, halts_ub _, .const (by rw [h3]; rfl), fun h => by rw [h4] at h; cases h⟩

/-- The check of an index, for a term that may depend on objects, with any
error where it fires. -/
theorem goes_checkedAny (H : Setup loose G ctx F) {k : IntKind} (hk : ctx.dm.isSigned k = true) {env : C.Env}
    {a c : Expr} (hp : pureT c = true) {m m1 : Mem} {w : Value}
    (h1 : Goes (fun f => evalRv (withFuncs ctx F) env f a) m (.ok (w, m1))) :
    (∃ y, w = .int k y ∧ 0 ≤ y ∧
      Goes (fun f => evalRv (withFuncs ctx F) env f (checkedIx k a c)) m (.ok (.int k y, m1))) ∨
    ∃ e, Halts e ∧ Goes (fun f => evalRv (withFuncs ctx F) env f (checkedIx k a c)) m (.error e) := by
  have h0 : ctx.dm.inRange .int 0 := inRange_zero H.sane _
  have hz : Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst .int 0)) m1 (.ok (.int .int 0, m1)) := by
    apply Goes.succ; simp only [evalRv]; refine .const ?_
    simp [Interp.constVal, h0, act, pure, StateT.pure, Except.pure]
  by_cases hy : ∃ y, w = .int k y
  · obtain ⟨y, rfl⟩ := hy
    rcases pureT_goes (ctx := withFuncs ctx F) (env := env) hp m1 with ⟨v, -, h2⟩ | ⟨e, h2, h3⟩
    · by_cases hv : ∃ z, v = .int k z
      · obtain ⟨z, rfl⟩ := hv
        rcases goes_checkedIx (ctx := withFuncs ctx F) (H.sane.width k) hk h1 h2 h0 with ⟨h3, -, -, h4⟩ | ⟨-, h4⟩
        · exact .inl ⟨y, rfl, h3, h4⟩
        · exact .inr h4
      · -- the term has another kind
        rcases act_cases (x := binopVal (withFuncs ctx F) .shl k y (.int .int 0)) (frugal_binopVal ..) m1 with ⟨b, m2, h3, h4⟩ | ⟨f, hf, h4⟩
        · have h5 := (binop_mem h3).1
          rw [h5] at h4
          have h6 : ∃ y', b = .int k y' := by
            unfold binopVal at h3
            obtain ⟨_, _, _, h7⟩ := bind_ok h3
            obtain ⟨_, _, _, h8⟩ := bind_ok h7
            cases h8; exact ⟨_, rfl⟩
          obtain ⟨y', rfl⟩ := h6
          rcases act_cases (x := binopVal (withFuncs ctx F) .add k y' v) (frugal_binopVal ..) m1 with ⟨b, m3, h7, -⟩ | ⟨f, hf, h7⟩
          · exfalso
            unfold binopVal at h7
            obtain ⟨_, _, h8, _⟩ := bind_ok h7
            exact hv ⟨_, (asIntOf_ok h8).1⟩
          · exact .inr ⟨_, hf, goes_binop1 (goes_binop (goes_binop h1 hz h4) h2 h7)⟩
        · exact .inr ⟨_, hf, goes_binop1 (goes_binop1 (goes_binop h1 hz h4))⟩
    · rcases act_cases (x := binopVal (withFuncs ctx F) .shl k y (.int .int 0)) (frugal_binopVal ..) m1 with ⟨b, m2, h4, h5⟩ | ⟨f, hf, h4⟩
      · have h6 := (binop_mem h4).1
        rw [h6] at h5
        have h6 : ∃ y', b = .int k y' := by
          unfold binopVal at h4
          obtain ⟨_, _, _, h7⟩ := bind_ok h4
          obtain ⟨_, _, _, h8⟩ := bind_ok h7
          cases h8; exact ⟨_, rfl⟩
        obtain ⟨y', rfl⟩ := h6
        exact .inr ⟨e, h2, goes_binop1 (goes_binop2 (goes_binop h1 hz h5) h3)⟩
      · exact .inr ⟨_, hf, goes_binop1 (goes_binop1 (goes_binop h1 hz h4))⟩
  · obtain ⟨e, h2, -, h3⟩ := goes_binopKind (ctx := withFuncs ctx F) (o := .shl) (b := .intConst .int 0) h1
      fun x e => hy ⟨x, e⟩
    exact .inr ⟨e, h2, goes_binop1 (goes_binop1 h3)⟩

theorem Rel.checkIx_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {k : IntKind} {a b c : Expr}
    (hl : loose = true) (hk : ctx.dm.isSigned k = true) (hp : pureT c = true)
    (h : SimE loose ctx F n env m (.cv k) a b) : SimE loose ctx F n env m .ix (checkedIx k a c) b := by
  intro v m1 hc
  rcases h v m1 hc with ⟨w, h1, h2⟩ | ⟨e, h1, h2, -⟩
  · rcases goes_checkedAny H hk hp h1 with ⟨y, rfl, h3, h4⟩ | ⟨e, h3, h4⟩
    · refine .inl ⟨_, h4, ?_⟩
      obtain ⟨x, h5, h6⟩ := h2 y rfl
      rcases h6 with rfl | h6
      · exact .inr ⟨k, y, h5, rfl⟩
      · omega
    · exact .inr ⟨e, h3, h4, fun _ => hl⟩
  · exact .inr ⟨e, h1, goes_binop1 (goes_binop1 (goes_binop1 h2)), fun _ => hl⟩

theorem Rel.checkRv_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {k : IntKind} {a b c : Expr}
    (hl : loose = true) (hk : ctx.dm.isSigned k = true) (hp : pureT c = true) (hb : kindOf b = some k)
    (hkc : k.isChar = false) (h : SimE loose ctx F n env m (.cv k) a b) :
    SimE loose ctx F n env m .rv (checkedIx k a c) b := by
  intro v m1 hc
  rcases h v m1 hc with ⟨w, h1, h2⟩ | ⟨e, h1, h2, -⟩
  · rcases goes_checkedAny H hk hp h1 with ⟨y, rfl, h3, h4⟩ | ⟨e, h3, h4⟩
    · refine .inl ⟨_, h4, ?_⟩
      obtain ⟨x, h5, h6⟩ := h2 y rfl
      obtain rfl : y = x := by omega
      rcases kindOf_val H.main n env b k hb m v m1 hc with ⟨x, rfl⟩ | ⟨h7, -⟩ | rfl
      · cases h5; rfl
      · rw [hkc] at h7; cases h7
      · cases h5
    · exact .inr ⟨e, h3, h4, fun _ => hl⟩
  · exact .inr ⟨e, h1, goes_binop1 (goes_binop1 (goes_binop1 h2)), fun _ => hl⟩

/-- `p != 0` for a pointer `p`. -/
theorem goes_nonnull {ctx : Ctx Stmt} {env : C.Env} {a : Expr} {t : CType} {m m1 : Mem} {v : Value}
    (h : Goes (fun f => evalRv ctx env f a) m (.ok (v, m1))) :
    (∃ p b, v = .ptr p ∧ m1.ptrEq p .null = .ok b ∧
      Goes (fun f => evalRv ctx env f (.ptrCmp .ne a (.nullPtr t))) m (.ok (intVal !b, m1))) ∨
    ∃ e, Halts e ∧ Goes (fun f => evalRv ctx env f (.ptrCmp .ne a (.nullPtr t))) m (.error e) ∧
      Arith e = false := by
  have hn : Goes (fun f => evalRv ctx env f (.nullPtr t)) m1 (.ok (.ptr .null, m1)) := by
    apply Goes.succ; simp only [evalRv]; exact .const rfl
  by_cases hv : ∃ p, v = .ptr p
  · obtain ⟨p, rfl⟩ := hv
    cases hb : m1.ptrEq p .null with
    | ok b =>
      refine .inl ⟨p, b, rfl, hb, .succ ?_⟩
      simp only [evalRv]
      refine h.bind (Goes.bind (b := p) (m1 := m1) (.const rfl) (hn.bind (.const ?_)))
      show act (do let b ← liftUB (m1.ptrEq p .null); pure (intVal !b) : Act Value) m1 = _
      rw [hb]; rfl
    | error u =>
      refine .inr ⟨.ub u, halts_ub _, .succ ?_, ?_⟩
      · simp only [evalRv]
        refine h.bind (Goes.bind (b := p) (m1 := m1) (.const rfl) (hn.bind (.const ?_)))
        show act (do let b ← liftUB (m1.ptrEq p .null); pure (intVal !b) : Act Value) m1 = _
        rw [hb]; rfl
      · unfold Mem.ptrEq at hb
        simp only [bind, Except.bind, Pointer.null] at hb
        split at hb
        · rename_i hb1
          cases hb
          split at hb1
          · cases hb1
          · split at hb1
            · split at hb1 <;> cases hb1; rfl
            · cases hb1
        · cases hb
  · have hp : ∃ f : Fault, asPtr v m1 = .error f ∧ Arith f.toStop = false := by
      unfold asPtr
      split
      · exact absurd ⟨_, rfl⟩ hv
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    obtain ⟨f, h1, h2⟩ := hp
    refine .inr ⟨_, halts_fault (frugal_asPtr ..) h1, .succ ?_, h2⟩
    simp only [evalRv]
    exact h.bind (Goes.bindErr (.const (act_err h1)))

theorem Rel.nonnull_sim {n : Nat} {env : C.Env} {m : Mem} {a b : Expr} {t : CType}
    (h : SimE loose ctx F n env m .rv a b) : SimE loose ctx F n env m .tr (.ptrCmp .ne a (.nullPtr t)) b := by
  intro v m1 hc
  rcases h v m1 hc with ⟨w, h1, h2⟩ | ⟨e, h1, h2, h3⟩
  · cases h2
    rcases goes_nonnull (t := t) h1 with ⟨p, r, rfl, h2, h3⟩ | ⟨e, h2, h3, h4⟩
    · refine .inl ⟨_, h3, fun t m2 ht => ?_⟩
      have : truth (.ptr p) m1 = .ok (!r, m1) := by
        show (do let b ← liftUB (m1.ptrEq p .null); pure !b : Act Bool) m1 = _
        rw [h2]; rfl
      rw [this] at ht
      cases ht
      cases r <;> rfl
    · exact .inr ⟨e, h2, h3, fun h => by rw [h4] at h; cases h⟩
  · refine .inr ⟨e, h1, .succ ?_, h3⟩
    simp only [evalRv]
    exact h2.bindErr

/-- What evaluation gives, in steps. -/
theorem bindM_ok {α β : Type} {c : M α} {d : α → M β} {m m2 : Mem} {b : β}
    (h : (c >>= d) m = .ok (b, m2)) : ∃ a m1, c m = .ok (a, m1) ∧ d a m1 = .ok (b, m2) := by
  have h : (do let (a, m1) ← c m; d a m1) = .ok (b, m2) := h
  cases hx : c m with
  | error e => rw [hx] at h; cases h
  | ok r => rw [hx] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem evalLv_var_ok {n : Nat} {env : C.Env} {x : Ident} {m m1 : Mem} {p : Pointer}
    (h : evalLv ctx env n (.var x) m = .ok (p, m1)) :
    lookupVar ctx env x m = .ok (p, m) ∧ m1 = m ∧ (env.lookup x <|> ctx.globals.lookup x) = some p := by
  cases n with
  | zero => rw [evalLv] at h; cases h
  | succ n =>
    rw [evalLv] at h
    have h := act_ok.1 h
    obtain ⟨h1, h2⟩ := lookupVar_ok h
    rw [h2] at h
    exact ⟨h, h2, h1⟩

theorem goes_var {env : C.Env} {x : Ident} {m : Mem} {p : Pointer} (h : lookupVar ctx env x m = .ok (p, m)) :
    Goes (fun f => evalLv (withFuncs ctx F) env f (.var x)) m (.ok (p, m)) := by
  apply Goes.succ; simp only [evalLv]; exact .const (act_ok.2 h)

/-- A pointer checked not to be null (`checkedPtr`), whose evaluation changes nothing: the check only fires where the
pointer has the address of a null pointer. -/
theorem checkedPtr_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {t' : CType}
    {a b : Expr} (hs : Safe.still a = true) (h : SimE loose ctx F n env m .rv a b) :
    Sim (fun _ v => loose = true ∨ ∃ p, v = .ptr p ∧ p.addr = 0) (fun _ p q => q = p) m (evalRv ctx env n b)
      fun f => evalRv (withFuncs ctx F) env f (checkedPtr t' a) := by
  intro v m1 hc
  have h1 : Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst .int 1)) m (.ok (.int .int 1, m)) := by
    apply Goes.succ; simp only [evalRv]; refine .const ?_
    have h0 : ctx.dm.inRange .int 1 := inRange_bit H.sane true
    simp [Interp.constVal, h0, act, pure, StateT.pure, Except.pure]
  rcases h v m1 hc with ⟨w, hl, hw⟩ | ⟨e, he1, he2, he3⟩
  rotate_left
  · refine .inr ⟨e, he1, .succ ?_, fun h => .inl (he3 h)⟩
    simp only [evalRv]
    refine Goes.bindErr (goes_binop2 h1 (.succ ?_))
    simp only [evalRv]
    exact he2.bindErr
  cases hw
  obtain rfl : m = m1 := by
    obtain ⟨N, hN⟩ := hl
    exact ((Safe.still_mem N a hs).1.run _ _ _ (hN N (Nat.le_refl _))).symm
  rcases goes_nonnull (t := t') hl with ⟨p, b, rfl, h3, h4⟩ | ⟨e, h2, h3, h4⟩
  · cases b with
    | false =>
      refine .inl ⟨.ptr p, .succ ?_, rfl⟩
      simp only [evalRv]
      refine Goes.bind (goes_binop (r := .ok (.int .int 1, m)) h1 h4 ?_) hl
      have h5 : ctx.dm.arith .div .int 1 1 = .ok 1 := by
        have h0 : ctx.dm.inRange .int 1 := inRange_bit H.sane true
        simp [DataModel.arith, h0]
      show act (binopVal ctx .div .int 1 (.int .int 1)) m = _
      simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, h5, liftUB]
      rfl
    | true =>
      refine .inr ⟨.ub .divByZero, halts_ub _, .succ ?_, fun _ => .inr ⟨p, rfl, ?_⟩⟩
      · simp only [evalRv]
        refine Goes.bindErr (goes_binop h1 h4 ?_)
        have h5 : ctx.dm.arith .div .int 1 0 = .error .divByZero := rfl
        show act (binopVal ctx .div .int 1 (.int .int 0)) m = _
        simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, h5,
          liftUB]
        rfl
      · have h5 : p.addr = 0 := by
          unfold Mem.ptrEq at h3
          simp only [bind, Except.bind, Pointer.null] at h3
          split at h3
          · cases h3
          · simpa [pure, Except.pure] using h3
        omega
  · refine .inr ⟨e, h2, .succ ?_, fun h => by rw [h4] at h; cases h⟩
    simp only [evalRv]
    exact Goes.bindErr (goes_binop2 h1 h3)

theorem Rel.checkPtr_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {t' : CType}
    {a b : Expr} (hs : Safe.still a = true) (h : SimE loose ctx F n env m .rv a b) :
    SimE loose ctx F n env m (.dp 0) (checkedPtr t' a) b :=
  (checkedPtr_sim H hs h).mono (fun _ _ _ h => h.imp_right fun ⟨p, h1, h2⟩ => ⟨p, h1, .inr (.inl (by omega))⟩)
    fun _ _ _ _ h => h

/-- A call through a null pointer is undefined (§6.5.2.2p1): no function is there. -/
theorem callFun_null {n : Nat} {t : CType} {p : Pointer} {vs : List Value} {m : Mem} (hp : p.addr = 0) (hm : m.Paged)
    (r : Value × Mem) : callFun ctx n t (.ptr p) vs m ≠ .ok r := by
  intro h
  cases n with
  | zero => rw [callFun] at h; cases h
  | succ n =>
    rw [callFun] at h
    obtain ⟨x, m1, h1, -⟩ := bindM_ok h
    have h1 := act_ok.1 h1
    unfold enterFun at h1
    obtain ⟨q, m2, h2, h3⟩ := bind_ok h1
    cases h2
    obtain ⟨fd, m3, h4, -⟩ := bind_ok h3
    unfold lookupFun at h4
    cases hv : p.prov with
    | empty => rw [hv] at h4; cases h4
    | alloc id =>
      rw [hv] at h4
      obtain ⟨m4, m5, h5, h6⟩ := bind_ok h4
      cases h5
      cases hf : ctx.funcs.lookup id with
      | none => simp only [hf] at h6; cases h6
      | some f =>
        cases ha : m.allocs[id]? with
        | none => simp only [hf, ha] at h6; cases h6
        | some a =>
          simp only [hf, ha] at h6
          split at h6
          · rename_i hb
            have h2 : m.places[id]? = some (a.base, a.size) := by simp [Mem.places, ha]
            have h7 : 4096 ≤ a.base := (hm _ (List.mem_of_getElem? h2)).1
            have hb := beq_iff_eq.1 hb
            omega
          · cases h6

theorem Rel.checkSub_sim (H : Setup loose G ctx F) {n : Nat} (IH : SimAll loose G ctx F n) {Γ : Scope}
    {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m) {t : CType} {x : Ident} {N : Nat} {k : IntKind} {a b : Expr}
    {c : Int} {z al : Nat} (hx : Γ.lookup x = some (.array t N))
    (hz : sizeAlign ctx.dm ctx.tenv (.array t N) = some (z, al)) (hM : 2 * z < 2 ^ (8 * ctx.dm.sizeofPointer))
    (hk : ctx.dm.isSigned k = true) (h0 : 0 ≤ c) (hN : 0 < N) (hcN : c + N = ctx.dm.maxValue k + 1)
    (hr : Rel loose ctx.dm ctx.tenv Γ (.cv k) a b) :
    SimE loose ctx F (n + 1) env m (.dp 0) (.ptrAdd t (.decay (.var x)) (checkedIx k a (.intConst k c)))
      (.ptrAdd t (.decay (.var x)) b) := by
  intro v m1 hc
  rw [evalRv] at hc
  obtain ⟨v1, m2, h1, h2⟩ := bindM_ok hc
  -- the array
  obtain ⟨p, rfl, rfl, hp, hd⟩ : ∃ p, v1 = .ptr p ∧ m = m2 ∧ (env.lookup x <|> ctx.globals.lookup x) = some p ∧
      Goes (fun f => evalRv (withFuncs ctx F) env f (.decay (.var x))) m (.ok (.ptr p, m)) := by
    cases n with
    | zero => rw [evalRv] at h1; cases h1
    | succ n =>
      rw [evalRv] at h1
      obtain ⟨p, m3, h3, h4⟩ := bindM_ok h1
      obtain ⟨h5, h6, h7⟩ := evalLv_var_ok h3
      cases h4
      refine ⟨p, rfl, h6.symm, h7, .succ ?_⟩
      simp only [evalRv]
      exact (goes_var h5).bind (.const rfl)
  obtain ⟨p', m2, h3, h4⟩ := bindM_ok h2
  have h3 := act_ok.1 h3
  cases h3
  obtain ⟨w, m2, h5, h6⟩ := bindM_ok h4
  have hg2 := hg.mono (evalRv_ext H h5)
  have h6 := act_ok.1 h6
  obtain ⟨id, hid, hpl⟩ := hg2.env x _ p hx hp z al hz
  -- what the checked program does before the subscript
  have hstep : ∀ {r}, Goes (fun f => evalRv (withFuncs ctx F) env f (checkedIx k a (.intConst k c))) m r →
      ∀ {r'}, (∀ v m', r = .ok (v, m') → act (ptrAddVal ctx t p v) m' = r') → (∀ e, r = .error e → r' = .error e) →
      Goes (fun f => evalRv (withFuncs ctx F) env f
        (.ptrAdd t (.decay (.var x)) (checkedIx k a (.intConst k c)))) m r' := by
    intro r hr r' h7 h8
    apply Goes.succ
    simp only [evalRv]
    refine hd.bind (Goes.bind (b := p) (m1 := m) (.const rfl) ?_)
    cases r with
    | ok r => exact hr.bind (.const (h7 _ _ rfl))
    | error e => rw [h8 e rfl]; exact hr.bindErr
  rcases IH.expr hr hg w m2 h5 with ⟨w', h7, h8⟩ | ⟨e, h7, h8, h9⟩
  rotate_left
  · exact .inr ⟨e, h7, hstep (goes_binop1 (goes_binop1 (goes_binop1 h8))) (by simp) (by simp), fun h => .inl (h9 h)⟩
  by_cases hw : ∃ y, w' = .int k y
  rotate_left
  · obtain ⟨e, h9, h10, h11⟩ := goes_binopKind (ctx := withFuncs ctx F) (o := .shl) (b := .intConst .int 0) h7
      fun x e => hw ⟨x, e⟩
    exact .inr ⟨e, h9, hstep (goes_binop1 (goes_binop1 h11)) (by simp) (by simp),
      fun h => by rw [h10] at h; cases h⟩
  obtain ⟨y, rfl⟩ := hw
  obtain ⟨i, h9, h10⟩ := h8 y rfl
  have hpos : (0 : Int) < 2 ^ (ctx.dm.width k - 1) := Int.pow_pos (by decide)
  have hmin : ctx.dm.minValue k = -2 ^ (ctx.dm.width k - 1) := by simp [DataModel.minValue, hk]
  have hmax : ctx.dm.maxValue k = 2 ^ (ctx.dm.width k - 1) - 1 := by simp [DataModel.maxValue, hk]
  have hcr : ctx.dm.inRange k c := by unfold DataModel.inRange; omega
  have hcg : Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst k c)) m2 (.ok (.int k c, m2)) := by
    apply Goes.succ; simp only [evalRv]; refine .const ?_
    simp [Interp.constVal, hcr, act, pure, StateT.pure, Except.pure]
  -- the pointer without the check
  obtain ⟨i', m3, h11, h12⟩ : ∃ i' m3, asInt w m2 = .ok (i', m3) ∧ _ := bind_ok (by unfold ptrAddVal at h6; exact h6)
  have h13 : i' = i ∧ m3 = m2 := by
    unfold Value.num? at h9
    split at h9 <;> cases h9 <;> cases h11 <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h13
  rcases goes_checkedIx (ctx := withFuncs ctx F) (H.sane.width k) hk h7 hcg (inRange_zero H.sane _) with
    ⟨h13, h14, h15, h16⟩ | ⟨h13, e, h14, h15⟩
  · -- the check lets the index through
    have hyi : y = i' := by omega
    subst hyi
    refine .inl ⟨v, hstep h16 (fun v2 m' e => ?_) (by simp), rfl⟩
    cases e
    rw [act_ok]
    have : ptrAddVal ctx t p (.int k y) = ptrAddVal ctx t p w := by
      unfold ptrAddVal
      have : asInt w = asInt (.int k y) := by
        unfold Value.num? at h9
        split at h9 <;> cases h9 <;> rfl
      rw [this]
    rw [this]; exact h6
  · -- the check fires
    refine .inr ⟨e, h14, hstep h15 (by simp) (by simp), fun _ => .inr ?_⟩
    obtain ⟨⟨s, al'⟩, m4, h16, h17⟩ := bind_ok h12
    obtain ⟨h18, h19⟩ := sizeAlignOf_ok h16
    subst h19
    obtain ⟨m5, m6, h20, h21⟩ := bind_ok h17
    cases h20
    obtain ⟨q, m7, h22, h23⟩ := bind_ok h21
    cases h23
    have h31 := (liftUB_ok h22).2
    have h22 := Mem.move_inv (liftUB_ok h22).1 hg2.paged (List.mem_of_getElem? hpl) (.inl ⟨by omega, by omega⟩)
    refine ⟨q, rfl, .inr (.inr (.inl ⟨id, p.addr, z, 0, 0, ?_⟩))⟩
    have hs := H.sizes _ _ _ h18
    have hzs : z = N * s := by
      have h := hz
      rw [sizeAlign, ite_eq_right (by omega), h18] at h
      cases h; rfl
    unfold Mem.ptrAdd at h22
    obtain ⟨al2, h24, h25, h26⟩ : ∃ al2, m4.allocs[id]? = some al2 ∧ al2.base = p.addr ∧ al2.size = z := by
      simp only [Mem.places, List.getElem?_map, Option.map_eq_some_iff] at hpl
      obtain ⟨al2, h1, h2⟩ := hpl
      rw [Prod.mk.injEq] at h2
      exact ⟨al2, h1, h2⟩
    simp only [bind, Except.bind, Mem.objectOf, hid, h24] at h22
    split at h22
    · cases h22
    rename_i r hr2
    split at hr2
    · cases hr2
    split at hr2
    · cases hr2
    cases hr2
    simp only [h25, h26] at h22
    split at h22
    · cases h22
    split at h22
    · cases h22
    rename_i h27
    cases h22
    have h28 : (N : Int) ≤ i' := by
      rcases h10 with rfl | h10
      · by_cases h29 : 0 ≤ y
        · have h30 : ¬ (ctx.dm.inRange k y ∧ ctx.dm.inRange k (y + c)) := fun h => h13 ⟨h29, h⟩
          unfold DataModel.inRange at h30
          omega
        · exfalso
          have : y * (s : Int) ≤ -1 * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      · omega
    have h29 : (N : Int) * s ≤ i' * s := Int.mul_le_mul_of_nonneg_right h28 (by omega)
    have h30 : (z : Int) = N * s := by rw [hzs]; exact Int.natCast_mul _ _
    refine ⟨rfl, by rw [h31]; exact hpl, by omega, by omega, hM, ?_⟩
    dsimp only
    omega

/-- What `p + c` gives where it has a meaning (§6.5.6p8). -/
theorem ptrAdd_inv {m : Mem} {p q : Pointer} {c : Int} {s : Nat} (h : m.ptrAdd p c s = .ok q) :
    ∃ id a, p.prov = .alloc id ∧ m.places[id]? = some (a.base, a.size) ∧ m.allocs[id]? = some a ∧ q.prov = .alloc id ∧
      a.base ≤ p.addr ∧ p.addr ≤ a.base + a.size ∧ (q.addr : Int) = p.addr + c * s ∧
      a.base ≤ q.addr ∧ q.addr ≤ a.base + a.size := by
  unfold Mem.ptrAdd Mem.objectOf at h
  simp only [bind, Except.bind] at h
  cases hp : p.prov with
  | empty => rw [hp] at h; cases h
  | alloc id =>
    rw [hp] at h
    cases ha : m.allocs[id]? with
    | none => simp only [ha] at h; cases h
    | some a =>
      simp only [ha] at h
      split at h
      · cases h
      rename_i r hr
      split at hr
      · cases hr
      split at hr
      · cases hr
      cases hr
      split at h
      · cases h
      split at h
      · cases h
      cases h
      dsimp only at *
      exact ⟨id, a, rfl, by simp [Mem.places, ha], ha, rfl, by omega, by omega, by omega, by omega, by omega⟩

/-- `a + i` for an array `a` that is a whole object, formed: the pointer may be one past the last
element (§6.5.6p8). Where the check fires, the plain program has no meaning. -/
theorem Rel.checkForm_sim (H : Setup loose G ctx F) {n : Nat} (IH : SimAll loose G ctx F n) {Γ : Scope}
    {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m) {t : CType} {x : Ident} {N : Nat} {k : IntKind} {a b : Expr}
    {c : Int} (hx : Γ.lookup x = some (.array t N))
    (hk : ctx.dm.isSigned k = true) (h0 : 0 ≤ c) (hN : 0 < N) (hcN : c + N = ctx.dm.maxValue k)
    (hr : Rel loose ctx.dm ctx.tenv Γ (.cv k) a b) :
    SimE loose ctx F (n + 1) env m .rv (.ptrAdd t (.decay (.var x)) (checkedIx k a (.intConst k c)))
      (.ptrAdd t (.decay (.var x)) b) := by
  intro v m1 hc
  rw [evalRv] at hc
  obtain ⟨v1, m2, h1, h2⟩ := bindM_ok hc
  -- the array
  obtain ⟨p, rfl, rfl, hp, hd⟩ : ∃ p, v1 = .ptr p ∧ m = m2 ∧ (env.lookup x <|> ctx.globals.lookup x) = some p ∧
      Goes (fun f => evalRv (withFuncs ctx F) env f (.decay (.var x))) m (.ok (.ptr p, m)) := by
    cases n with
    | zero => rw [evalRv] at h1; cases h1
    | succ n =>
      rw [evalRv] at h1
      obtain ⟨p, m3, h3, h4⟩ := bindM_ok h1
      obtain ⟨h5, h6, h7⟩ := evalLv_var_ok h3
      cases h4
      refine ⟨p, rfl, h6.symm, h7, .succ ?_⟩
      simp only [evalRv]
      exact (goes_var h5).bind (.const rfl)
  obtain ⟨p', m2, h3, h4⟩ := bindM_ok h2
  have h3 := act_ok.1 h3
  cases h3
  obtain ⟨w, m2, h5, h6⟩ := bindM_ok h4
  have hg2 := hg.mono (evalRv_ext H h5)
  have h6 := act_ok.1 h6
  -- what the checked program does before the subscript
  have hstep : ∀ {r}, Goes (fun f => evalRv (withFuncs ctx F) env f (checkedIx k a (.intConst k c))) m r →
      ∀ {r'}, (∀ v m', r = .ok (v, m') → act (ptrAddVal ctx t p v) m' = r') → (∀ e, r = .error e → r' = .error e) →
      Goes (fun f => evalRv (withFuncs ctx F) env f
        (.ptrAdd t (.decay (.var x)) (checkedIx k a (.intConst k c)))) m r' := by
    intro r hr r' h7 h8
    apply Goes.succ
    simp only [evalRv]
    refine hd.bind (Goes.bind (b := p) (m1 := m) (.const rfl) ?_)
    cases r with
    | ok r => exact hr.bind (.const (h7 _ _ rfl))
    | error e => rw [h8 e rfl]; exact hr.bindErr
  rcases IH.expr hr hg w m2 h5 with ⟨w', h7, h8⟩ | ⟨e, h7, h8, h9⟩
  rotate_left
  · exact .inr ⟨e, h7, hstep (goes_binop1 (goes_binop1 (goes_binop1 h8))) (by simp) (by simp), fun h => h9 h⟩
  by_cases hw : ∃ y, w' = .int k y
  rotate_left
  · obtain ⟨e, h9, h10, h11⟩ := goes_binopKind (ctx := withFuncs ctx F) (o := .shl) (b := .intConst .int 0) h7
      fun x e => hw ⟨x, e⟩
    exact .inr ⟨e, h9, hstep (goes_binop1 (goes_binop1 h11)) (by simp) (by simp),
      fun h => by rw [h10] at h; cases h⟩
  obtain ⟨y, rfl⟩ := hw
  obtain ⟨i, h9, h10⟩ := h8 y rfl
  have hpos : (0 : Int) < 2 ^ (ctx.dm.width k - 1) := Int.pow_pos (by decide)
  have hmin : ctx.dm.minValue k = -2 ^ (ctx.dm.width k - 1) := by simp [DataModel.minValue, hk]
  have hmax : ctx.dm.maxValue k = 2 ^ (ctx.dm.width k - 1) - 1 := by simp [DataModel.maxValue, hk]
  have hcr : ctx.dm.inRange k c := by unfold DataModel.inRange; omega
  have hcg : Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst k c)) m2 (.ok (.int k c, m2)) := by
    apply Goes.succ; simp only [evalRv]; refine .const ?_
    simp [Interp.constVal, hcr, act, pure, StateT.pure, Except.pure]
  -- the pointer without the check
  obtain ⟨i', m3, h11, h12⟩ : ∃ i' m3, asInt w m2 = .ok (i', m3) ∧ _ := bind_ok (by unfold ptrAddVal at h6; exact h6)
  have h13 : i' = i ∧ m3 = m2 := by
    unfold Value.num? at h9
    split at h9 <;> cases h9 <;> cases h11 <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h13
  rcases goes_checkedIx (ctx := withFuncs ctx F) (H.sane.width k) hk h7 hcg (inRange_zero H.sane _) with
    ⟨h13, h14, h15, h16⟩ | ⟨h13, e, h14, h15⟩
  · -- the check lets the index through
    have hyi : y = i' := by omega
    subst hyi
    refine .inl ⟨v, hstep h16 (fun v2 m' e => ?_) (by simp), rfl⟩
    cases e
    rw [act_ok]
    have : ptrAddVal ctx t p (.int k y) = ptrAddVal ctx t p w := by
      unfold ptrAddVal
      have : asInt w = asInt (.int k y) := by
        unfold Value.num? at h9
        split at h9 <;> cases h9 <;> rfl
      rw [this]
    rw [this]; exact h6
  · -- the check fires, and the pointer would leave the object
    exfalso
    obtain ⟨⟨s, al⟩, m4, h16, h17⟩ := bind_ok h12
    obtain ⟨h18, h19⟩ := sizeAlignOf_ok h16
    subst h19
    obtain ⟨m5, m6, h20, h21⟩ := bind_ok h17
    cases h20
    obtain ⟨q, m7, h22, h23⟩ := bind_ok h21
    have h22 := (liftUB_ok h22).1
    have hs := H.sizes _ _ _ h18
    have hz : sizeAlign ctx.dm ctx.tenv (.array t N) = some (N * s, al) := by
      rw [sizeAlign, ite_eq_right (by omega), h18]
    obtain ⟨id, hid, hpl⟩ := hg2.env x _ p hx hp _ _ hz
    obtain ⟨id', a2, a3, a4, -, -, a5, a6, a7, a8, a9⟩ := ptrAdd_inv
      (Mem.move_inv h22 hg2.paged (List.mem_of_getElem? hpl) (.inl ⟨by omega, by omega⟩))
    rw [hid] at a3; cases a3
    rw [hpl] at a4
    simp only [Option.some.injEq, Prod.mk.injEq] at a4
    obtain ⟨a10, a11⟩ := a4
    have h28 : (N : Int) < i' ∨ i' < 0 := by
      rcases h10 with rfl | h10
      · by_cases h29 : 0 ≤ y
        · have h30 : ¬ (ctx.dm.inRange k y ∧ ctx.dm.inRange k (y + c)) := fun h => h13 ⟨h29, h⟩
          unfold DataModel.inRange at h30
          omega
        · exact .inr (by omega)
      · omega
    have hNs : ((N * s : Nat) : Int) = N * s := Int.natCast_mul _ _
    rcases h28 with h28 | h28
    · have h29 : ((N : Int) + 1) * s ≤ i' * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul] at h29
      omega
    · have h29 : i' * (s : Int) ≤ -1 * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

theorem storeThen_ne {α : Type} (H : Setup loose G ctx F) {m : Mem} {j : Nat} {p : Pointer} (h : Dead ctx m j p)
    (hp : m.Paged) {t : CType} {v : Value} {d : Act α} {r : α × Mem} :
    (storeVal ctx t p v >>= fun _ => d) m ≠ .ok r := by
  intro hc
  obtain ⟨u, m1, h1, -⟩ := bind_ok hc
  exact h.store H.space H.sizes hp h1

/-! ## The address that is kept -/

/-- The little-endian bytes of `n` bytes depend on the value only modulo
`2^(8n)` (§6.2.6.1p4). -/
theorem leBytes_mod' : ∀ (n a : Nat), Mem.leBytes n (a % 2 ^ (8 * n)) = Mem.leBytes n a
  | 0, _ => rfl
  | n + 1, a => by
    have h2 : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [Mem.leBytes, h2]
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, leBytes_mod' n (a / 256)]

section

variable {loose : Bool} {G : Scope} {ctx : Ctx Stmt} {F : List (AllocId × FunDef)} {Γ : Scope} {env : C.Env}

theorem Dead.cap {m : Mem} {j : Nat} {p : Pointer} (h : Dead ctx m j p) : Dead ctx m 4095 p := by
  rcases h with h | h | ⟨id, b, s, i, q, h1, h2, h3, h4, h5⟩ | h | h
  · exact .inl h
  · exact .inr (.inl ⟨by omega, h.2⟩)
  · exact .inr (.inr (.inl ⟨id, b, s, i, q, h1, h2, by omega, h4, h5⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨id, b, s, i, h1, h2, h3, h4, h5⟩ := h
    exact .inr (.inr (.inr (.inr ⟨id, b, s, i, h1, h2, by omega, h4, h5⟩)))

/-- A pointer that is moved on by a number of elements that is not negative,
where nothing could be accessed at it (§6.5.6p8). -/
theorem Dead.ptrAdd (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) {m m1 : Mem} {j : Nat} {p : Pointer}
    (h : Dead ctx m j p) (hp : m.Paged) {t : CType} {k : IntKind} {i : Int} (h0 : 0 ≤ i) {w : Value}
    (hc : ptrAddVal ctx t p (.int k i) m = .ok (w, m1)) : m1 = m ∧ ∃ p', w = .ptr p' ∧ Dead ctx m j p' := by
  unfold ptrAddVal at hc
  obtain ⟨n, m2, h1, h2⟩ := bind_ok hc
  cases h1
  obtain ⟨⟨s, a⟩, m3, h3, h4⟩ := bind_ok h2
  obtain ⟨-, rfl⟩ := sizeAlignOf_ok h3
  obtain ⟨m4, m5, h5, h6⟩ := bind_ok h4
  cases h5
  obtain ⟨p', m6, h7, h8⟩ := bind_ok h6
  cases h8
  obtain ⟨h9, h10⟩ := liftUB_ok h7
  subst h10
  refine ⟨rfl, p', rfl, ?_⟩
  rcases Mem.move_ok h9 with ⟨hrg, rfl⟩ | h9
  · cases hv : p.prov with
    | empty => exact .inl rfl
    | alloc id =>
    have hst := Mem.regionStep_ok hrg
    have hpl : ∃ b s, m1.places[id]? = some (b, s) := by
      rcases h with h | h | ⟨id', b, s, _, _, h1, h3, -⟩ | ⟨id', b, s, h1, h3, -⟩ | ⟨id', b, s, _, h1, h3, -⟩
      · rw [hv] at h; cases h
      · omega
      all_goals rw [hv] at h1; cases h1; exact ⟨b, s, h3⟩
    obtain ⟨b, sz, hpl⟩ := hpl
    simp only [Mem.regionStep, Bool.and_eq_true] at hrg
    have hlt : ((p.addr : Int) + i * s).toNat < 2 ^ (8 * ctx.dm.sizeofPointer) := by
      have e : ((2 ^ (8 * ctx.dm.sizeofPointer) : Nat) : Int) = (2 : Int) ^ (8 * ctx.dm.sizeofPointer) := by simp
      omega
    rcases hp.off (List.mem_of_getElem? hpl) hrg.1 with ⟨-, h6⟩ | ⟨-, h6⟩
    · exact .inr (.inr (.inr (.inr ⟨id, b, sz, 0, rfl, hpl, by omega, by omega, by dsimp only at h6 ⊢; omega, hlt⟩)))
    · exact .inr (.inr (.inr (.inl ⟨id, b, sz, rfl, hpl, by dsimp only at h6 ⊢; omega, hlt⟩)))
  unfold Mem.ptrAdd Mem.objectOf at h9
  simp only [bind, Except.bind, pure, Except.pure] at h9
  cases hv : p.prov with
  | empty => simp only [hv] at h9; cases h9
  | alloc id =>
    simp only [hv] at h9
    cases ha : m1.allocs[id]? with
    | none => simp only [ha] at h9; cases h9
    | some a =>
      have hpl : m1.places[id]? = some (a.base, a.size) := by simp [Mem.places, ha]
      have hb : 4096 ≤ a.base := (hp (a.base, a.size) (List.mem_of_getElem? hpl)).1
      simp only [ha] at h9
      split at h9
      · cases h9
      rename_i r hr
      split at hr
      · cases hr
      split at hr
      · cases hr
      cases hr
      split at h9
      · cases h9
      rename_i h10
      split at h9
      · cases h9
      rename_i h11
      dsimp only at h10 h11
      cases h9
      have hi : 0 ≤ i * (s : Int) := Int.mul_nonneg h0 (by omega)
      have e : (⟨.alloc id, ((p.addr : Int) + i * s).toNat⟩ : Pointer) = p := by
        have h12 : p.addr = a.base + a.size := by
          rcases h with h | h | ⟨id', b, s', i', q, h1, h3, h4, h5, h6, h7⟩ | ⟨id', b, s', h1, h3, h4, -⟩ |
            ⟨id', b, s', i', h1, h3, h4, h5, h6, -⟩
          · rw [hv] at h; cases h
          · omega
          · rw [hv] at h1; cases h1
            rw [hpl] at h3; cases h3
            generalize 2 ^ (8 * ctx.dm.sizeofPointer) = X at *
            cases q with
            | zero => omega
            | succ q =>
              have : X ≤ (q + 1) * X := Nat.le_mul_of_pos_left _ (by omega)
              omega
          · rw [hv] at h1; cases h1
            rw [hpl] at h3; cases h3
            omega
          · rw [hv] at h1; cases h1
            rw [hpl] at h3; cases h3
            omega
        have h13 : ((p.addr : Int) + i * s).toNat = p.addr := by omega
        rw [h13, ← hv]
      rw [e]
      exact h

/-- The object for an address loaded, while it holds such a pointer. -/
theorem PlDead.load {m m1 : Mem} (hptr : 0 < ctx.dm.sizeofPointer) (h : PlDead ctx env m) {q : Quals} {t : CType}
    {p : Pointer} {v : Value} (hl : (env.lookup placeVar <|> ctx.globals.lookup placeVar) = some p)
    (hc : loadVal ctx (.pointer q t) p m = .ok (v, m1)) : ∃ p' j, v = .ptr p' ∧ Dead ctx m j p' := by
  obtain ⟨p0, id, a, q0, j, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [hl] at h1; cases h1
  unfold loadVal at hc
  obtain ⟨⟨s, al⟩, m2, h8, h9⟩ := bind_ok hc
  obtain ⟨h10, rfl⟩ := sizeAlignOf_ok h8
  cases h10
  obtain ⟨m3, m4, h11, h12⟩ := bind_ok h9
  cases h11
  obtain ⟨bs, m5, h13, h14⟩ := bind_ok h12
  obtain ⟨h15, rfl⟩ := liftUB_ok h13
  have hbs : bs = Mem.encodePtr ctx.dm.sizeofPointer q0 := by
    unfold Mem.loadBytes at h15
    cases h16 : m5.check p ctx.dm.sizeofPointer ctx.dm.sizeofPointer with
    | error e => simp only [h16, bind, Except.bind] at h15; cases h15
    | ok r =>
      obtain ⟨id', off⟩ := r
      obtain ⟨a', h17, h18, -, -, -, -, -, h19⟩ := Mem.check_some h16
      rw [h2] at h18; cases h18
      rw [h3] at h17; cases h17
      simp only [h16, bind, Except.bind, h3] at h15
      cases h15
      rw [h19, h4, Nat.sub_self, List.drop_zero, h5]
  rw [hbs] at h14
  obtain ⟨q1, m6, h20, h21⟩ := bind_ok h14
  obtain ⟨h22, rfl⟩ := liftUB_ok h20
  rw [safecc.Safe.decodePtr_encodePtr _ hptr h6] at h22
  cases h22; cases h21
  exact ⟨q0, j, rfl, h7⟩

/-- The object for an address assigned such a pointer (§6.5.16.1p2). -/
theorem PlDead.store (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) {m m1 : Mem} {q : Quals} {t : CType}
    {p w : Pointer} {v : Value} {j : Nat} (hl : (env.lookup placeVar <|> ctx.globals.lookup placeVar) = some p) (hd : Dead ctx m j w)
    {id : AllocId} {z : Nat} (hp : p.prov = .alloc id) (hpl : m.places[id]? = some (p.addr, z))
    (hc : assignVal ctx (.pointer q t) p (.ptr w) m = .ok (v, m1)) : PlDead ctx env m1 := by
  unfold assignVal at hc
  obtain ⟨u, m2, h1, h2⟩ := bind_ok hc
  have h2 := loadVal_mem h2
  rw [h2]
  have he := (grows_storeVal (ctx := ctx) (.pointer q t) p (.ptr w)).ext _ _ _ h1
  unfold storeVal at h1
  obtain ⟨⟨s, al⟩, m3, h3, h4⟩ := bind_ok h1
  obtain ⟨h5, rfl⟩ := sizeAlignOf_ok h3
  cases h5
  dsimp only at h4
  obtain ⟨bs, m4, hx, h4⟩ := bind_ok h4
  cases hx
  obtain ⟨m4, m5, h6, h7⟩ := bind_ok h4
  cases h6
  obtain ⟨m6, m7, h8, h9⟩ := bind_ok h7
  cases h9
  obtain ⟨h10, rfl⟩ := liftUB_ok h8
  obtain ⟨id', off, a, h11, h12, rfl⟩ := safecc.Safe.storeBytes_inv h10
  obtain ⟨a', h13, h14, -, -, -, -, -, h15⟩ := Mem.check_some h11
  rw [hp] at h14; cases h14
  rw [h12] at h13; cases h13
  have hb : a.base = p.addr := by
    simp only [Mem.places, List.getElem?_map, h12, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpl
    exact hpl.1
  have hlen : (Mem.encodePtr ctx.dm.sizeofPointer w).length = ctx.dm.sizeofPointer := by
    simp [Mem.encodePtr, Mem.leBytes_length]
  have hid : id < m7.allocs.length := (List.getElem?_eq_some_iff.1 h12).1
  refine ⟨p, id, { a with bytes := Mem.writeAt a.bytes off (Mem.encodePtr ctx.dm.sizeofPointer w) },
    { w with addr := w.addr % 2 ^ (8 * ctx.dm.sizeofPointer) }, 4095, hl, hp, by simp [hid], hb, ?_,
    Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  · dsimp only
    rw [h15, hb, Nat.sub_self]
    simp only [Mem.writeAt, List.take_zero, List.nil_append]
    rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm), List.take_of_length_le (Nat.le_of_eq hlen)]
    simp only [Mem.encodePtr, leBytes_mod']
  · have := hd.cap.member hM (o := 0) (by omega)
    simp only [Nat.add_zero] at this
    exact this.mono he

/-- An integer kept in the elaborator's object for one leaves the other. -/
theorem PlDead.value {m m1 : Mem} (hg : Good ctx G Γ env m) (h : PlDead ctx env m) {t : CType} {p : Pointer} {w v : Value}
    (hl : (env.lookup valueVar <|> ctx.globals.lookup valueVar) = some p) (hc : assignVal ctx t p w m = .ok (v, m1)) :
    PlDead ctx env m1 := by
  obtain ⟨p0, id, a, q0, j, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold assignVal at hc
  obtain ⟨u, m2, h8, h9⟩ := bind_ok hc
  rw [loadVal_mem h9]
  have he := (grows_storeVal (ctx := ctx) t p w).ext _ _ _ h8
  refine ⟨p0, id, a, q0, j, h1, h2, ?_, h4, h5, h6, h7.mono he⟩
  have hne := hg.own.sep _ _ h1 hl
  rw [h2] at hne
  have key : ∀ (bs : List MemByte) (al : Nat) (m' : Mem), m.storeBytes p bs al = .ok m' →
      m'.allocs[id]? = some a := fun bs al m' h => by
    obtain ⟨id', off, a', h11, h12, rfl⟩ := safecc.Safe.storeBytes_inv h
    obtain ⟨-, -, h14, -⟩ := Mem.check_some h11
    have : id' ≠ id := fun e => hne (by rw [h14, e])
    simp only [List.getElem?_set_ne this]
    exact h3
  unfold storeVal at h8
  obtain ⟨⟨s, al⟩, m3, h10, h11⟩ := bind_ok h8
  obtain ⟨-, rfl⟩ := sizeAlignOf_ok h10
  have hj : ∀ (bs : List MemByte), (do
      let m ← get
      set (← liftUB (m.storeBytes p bs al)) : Act Unit) m3 = .ok (u, m2) → m2.allocs[id]? = some a := by
    intro bs h
    obtain ⟨m4, m5, h12, h13⟩ := bind_ok h
    cases h12
    obtain ⟨m6, m7, h14, h15⟩ := bind_ok h13
    cases h15
    exact key _ _ _ (liftUB_ok h14).1
  dsimp only at h11
  split at h11 <;> first
    | exact hj _ h11
    | (split at h11 <;> first | exact hj _ h11 | cases h11)
    | cases h11

theorem deadLv_dead (hptr : 0 < ctx.dm.sizeofPointer) (hM : 8192 ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    ∀ {lv : Expr}, deadLv lv = true → ∀ {n : Nat} {m m1 : Mem} {p : Pointer}, Good ctx G Γ env m → PlDead ctx env m →
      evalLv ctx env n lv m = .ok (p, m1) → m1 = m ∧ ∃ j, Dead ctx m j p := by
  intro lv
  fun_induction deadLv lv with
  | case1 q t x =>
    intro hx n m m1 p hg hd hc
    have hx : x = placeVar := by simpa using hx
    subst hx
    cases n with
    | zero => rw [evalLv] at hc; cases hc
    | succ n =>
    rw [evalLv] at hc
    obtain ⟨v, m2, h1, h2⟩ := bindM_ok hc
    cases n with
    | zero => rw [evalRv] at h1; cases h1
    | succ n =>
    rw [evalRv] at h1
    obtain ⟨p0, m3, h3, h4⟩ := bindM_ok h1
    obtain ⟨-, rfl, h5⟩ := evalLv_var_ok h3
    have h4 := act_ok.1 h4
    obtain ⟨p', j, rfl, h6⟩ := hd.load hptr h5 h4
    rw [loadVal_mem h4] at h2
    have h2 := act_ok.1 h2
    cases h2
    exact ⟨rfl, j, h6⟩
  | case2 t lv k i ih =>
    intro hx n m m1 p hg hd hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    cases n with
    | zero => rw [evalLv] at hc; cases hc
    | succ n =>
    rw [evalLv] at hc
    obtain ⟨v, m2, h1, h2⟩ := bindM_ok hc
    cases n with
    | zero => rw [evalRv] at h1; cases h1
    | succ n =>
    rw [evalRv] at h1
    obtain ⟨v1, m3, h3, h4⟩ := bindM_ok h1
    obtain ⟨p1, m4, h5, h6⟩ := bindM_ok h4
    obtain ⟨v2, m5, h7, h8⟩ := bindM_ok h6
    obtain ⟨p2, rfl, h9⟩ : ∃ p2, v1 = .ptr p2 ∧ evalLv ctx env (n - 1) lv m = .ok (p2, m3) := by
      cases n with
      | zero => rw [evalRv] at h3; cases h3
      | succ n =>
        rw [evalRv] at h3
        obtain ⟨p2, m6, h10, h11⟩ := bindM_ok h3
        cases h11
        exact ⟨p2, rfl, h10⟩
    obtain ⟨rfl, j, h10⟩ := ih hx.2 hg hd h9
    have h5 := act_ok.1 h5
    cases h5
    obtain ⟨rfl, rfl⟩ : v2 = .int k i ∧ m5 = m3 := by
      cases n with
      | zero => rw [evalRv] at h7; cases h7
      | succ n =>
        rw [evalRv] at h7
        have h7 := act_ok.1 h7
        unfold Interp.constVal at h7
        split at h7 <;> cases h7
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, p', rfl, h11⟩ := h10.ptrAdd hM hg.paged hx.1 (act_ok.1 h8)
    have h2 := act_ok.1 h2
    cases h2
    exact ⟨rfl, j, h11⟩
  | case3 lv h1 h2 => intro h; cases h

/-- An expression that keeps an integer in the elaborator's object for one
leaves the object for an address. -/
theorem quietSet_dead {e : Expr} (h : quietSet e = true) {n : Nat} {m m1 : Mem} {v : Value}
    (hg : Good ctx G Γ env m) (hd : PlDead ctx env m) (hc : evalRv ctx env n e m = .ok (v, m1)) : PlDead ctx env m1 := by
  unfold quietSet at h
  split at h
  · rename_i k x a
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, ha⟩ := h
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok hc
    obtain ⟨-, rfl, h3⟩ := evalLv_var_ok h1
    obtain ⟨w, m3, h4, h5⟩ := bindM_ok h2
    have : m3 = m2 := by
      rcases pureT_goes (ctx := ctx) (env := env) ha m2 with ⟨w', -, N, h6⟩ | ⟨e, he, N, h6⟩
      · have := safecc.C.Interp.evalRv_mono env a (Nat.le_max_left n N) m2 (by rw [h4]; exact fun h => nomatch h)
        rw [h4] at this
        have h6 := h6 _ (Nat.le_max_right n N)
        dsimp only at h6
        rw [h6] at this
        cases this; rfl
      · have := safecc.C.Interp.evalRv_mono env a (Nat.le_max_left n N) m2 (by rw [h4]; exact fun h => nomatch h)
        rw [h4] at this
        have h6 := h6 _ (Nat.le_max_right n N)
        dsimp only at h6
        rw [h6] at this
        cases this
    subst this
    exact hd.value hg h3 (act_ok.1 h5)
  · cases h

theorem usesPl_ne (H : Setup loose G ctx F) (hptr : 0 < ctx.dm.sizeofPointer) :
    ∀ {e : Expr}, usesPl e = true → ∀ {n : Nat} {m : Mem} {r : Value × Mem}, Good ctx G Γ env m → PlDead ctx env m →
      evalRv ctx env n e m ≠ .ok r := by
  intro e
  have hlv := fun {lv : Expr} => deadLv_dead (G := G) (Γ := Γ) (env := env) hptr H.space (lv := lv)
  -- an operand that is evaluated first
  have first : ∀ {n : Nat} {a : Expr} {m : Mem} {α : Type} {d : Value → M α} {r : α × Mem},
      (∀ {n : Nat} {m : Mem} {r : Value × Mem}, Good ctx G Γ env m → PlDead ctx env m → evalRv ctx env n a m ≠ .ok r) →
      Good ctx G Γ env m → PlDead ctx env m → (evalRv ctx env n a >>= d) m ≠ .ok r := by
    intro n a m α d r ih hg hd hc
    obtain ⟨v, m1, h1, -⟩ := bindM_ok hc
    exact ih hg hd h1
  fun_induction usesPl e with
  | case1 a b iha ihb =>
    intro h n m r hg hd hc
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    obtain ⟨v, m1, h1, h2⟩ := bindM_ok hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · exact iha h hg hd h1
    · exact ihb h' (hg.mono (evalRv_ext H h1)) (quietSet_dead h hg hd h1) h2
  | case2 t x a ih =>
    intro h n m r hg hd hc
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    obtain ⟨p, m1, h1, h2⟩ := bindM_ok hc
    obtain ⟨-, rfl, -⟩ := evalLv_var_ok h1
    exact first (ih h) hg hd h2
  | case3 t lv a hn =>
    intro h n m r hg hd hc
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    obtain ⟨p, m1, h1, h2⟩ := bindM_ok hc
    obtain ⟨rfl, j, h3⟩ := hlv h hg hd h1
    obtain ⟨v, m2, h4, h5⟩ := bindM_ok h2
    have he := evalRv_ext H h4
    exact storeThen_ne H (h3.mono he) (he.paged hg.paged) (act_ok.1 h5)
  | case4 t lv =>
    intro h n m r hg hd hc
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    obtain ⟨p, m1, h1, h2⟩ := bindM_ok hc
    obtain ⟨rfl, j, h3⟩ := hlv h hg hd h1
    exact h3.load H.space H.sizes hg.paged (act_ok.1 h2)
  | case5 s d a ih | case6 o k a ih | case7 a ih | case8 o k a b ih | case9 o k a b ih =>
    intro h n m r hg hd hc
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    exact first (ih h) hg hd hc
  | case10 t f a as ih =>
    intro h n m r hg hd hc
    cases n with
    | zero => rw [evalRv] at hc; cases hc
    | succ n =>
    rw [evalRv] at hc
    obtain ⟨fv, m1, h1, h2⟩ := bindM_ok hc
    obtain rfl : m1 = m := by
      cases n with
      | zero => rw [evalRv] at h1; cases h1
      | succ n =>
        rw [evalRv] at h1
        have h1 := act_ok.1 h1
        unfold Interp.funcVal at h1
        cases hf : ctx.funPtrs.lookup f with
        | none => rw [hf] at h1; cases h1
        | some p => rw [hf] at h1; cases h1; rfl
    obtain ⟨vs, m2, h3, -⟩ := bindM_ok h2
    cases n with
    | zero => rw [evalArgs] at h3; cases h3
    | succ n =>
      rw [evalArgs] at h3
      exact first (ih h) hg hd h3
  | _ => intro h; cases h

end

/-! ## Checks of pointers that move -/

/-- With enough fuel, `G` gives a value and leaves the memory as it is, or it stops with an
error. -/
def Settles {α : Type} (H : Nat → M α) : Prop :=
  ∀ m, (∃ v, Goes H m (.ok (v, m))) ∨ ∃ e, Halts e ∧ Goes H m (.error e)

theorem Settles.act {α : Type} {x : Act α} (hx : Frugal x) (hi : Safe.Idle x) : Settles fun _ => act x := fun m => by
  rcases act_cases hx m with ⟨a, m1, h1, h2⟩ | ⟨f, h1, h2⟩
  · rw [hi.run _ _ _ h1] at h2
    exact .inl ⟨a, .const h2⟩
  · exact .inr ⟨_, h1, .const h2⟩

theorem Settles.bind {α β : Type} {H : Nat → M α} {K : Nat → α → M β} (h : Settles H) (hd : ∀ a, Settles fun f => K f a) :
    Settles fun f => H f >>= K f := fun m => by
  rcases h m with ⟨v, h1⟩ | ⟨e, h1, h2⟩
  · rcases hd v m with ⟨w, h3⟩ | ⟨e, h3, h4⟩
    · exact .inl ⟨w, h1.bind h3⟩
    · exact .inr ⟨e, h3, h1.bind h4⟩
  · exact .inr ⟨e, h1, h2.bindErr⟩

theorem Settles.succ {α : Type} {H : Nat → M α} (h : Settles fun f => H (f + 1)) : Settles H := fun m =>
  (h m).imp (fun ⟨v, h⟩ => ⟨v, h.succ⟩) fun ⟨e, h1, h2⟩ => ⟨e, h1, h2.succ⟩

theorem Settles.pure {α : Type} (a : α) : Settles fun _ => (pure a : M α) := fun _ => .inl ⟨a, .const rfl⟩

theorem frugal_memberPtr (p : Pointer) (k : CompositeKind) (t f : String) : Frugal (memberPtr ctx p k t f) := by
  unfold memberPtr; frugal

theorem frugal_asInt (v : Value) : Frugal (asInt v) := by unfold asInt tagInt; frugal

theorem frugal_cmpVal (o : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) : Frugal (cmpVal o k a v) := by
  unfold cmpVal asIntOf; frugal

theorem frugal_ptrCmpVal (o : DataModel.CmpOp) (p : Pointer) (v : Value) : Frugal (ptrCmpVal o p v) := by
  unfold ptrCmpVal asPtr; frugal

theorem frugal_ptrAddVal (t : CType) (p : Pointer) (v : Value) : Frugal (ptrAddVal ctx t p v) := by
  unfold ptrAddVal asInt tagInt sizeAlignOf; frugal

theorem pureO_settles {env : C.Env} : ∀ {e : Expr}, pureO e = true → Settles fun f => evalLv ctx env f e := by
  intro e
  fun_induction pureO e with
  | case1 x => exact fun _ => .succ (by simp only [evalLv]; exact .act (frugal_lookupVar ..) (Safe.idle_lookupVar ..))
  | case2 e k t f ih =>
    exact fun h => .succ (by
      simp only [evalLv]
      exact (ih h).bind fun p => .act (frugal_memberPtr ..) (Safe.idle_memberPtr ..))
  | case3 t e k c ih =>
    exact fun h => .succ (by
      simp only [evalLv]
      refine Settles.bind (.succ ?_) fun v => .act (frugal_asPtr ..) (Safe.idle_asPtr ..)
      simp only [evalRv]
      refine Settles.bind (.succ ?_) fun v => Settles.bind (.act (frugal_asPtr ..) (Safe.idle_asPtr ..)) fun p =>
        Settles.bind (.succ ?_) fun w => .act (frugal_ptrAddVal ..) (Safe.idle_ptrAddVal ..)
      · simp only [evalRv]
        exact (ih h).bind fun _ => .pure _
      · simp only [evalRv]
        exact .act (frugal_constVal ..) (Safe.idle_constVal ..))
  | case4 e h1 h2 h3 => intro h; cases h

/-- A check of a pointer that moves settles (`pureB`). -/
theorem pureB_settles {env : C.Env} : ∀ {e : Expr}, pureB e = true → Settles fun f => evalRv ctx env f e := by
  have hT : ∀ {e : Expr}, pureT e = true → Settles fun f => evalRv ctx env f e := fun h m =>
    (pureT_goes h m).imp (fun ⟨v, _, h⟩ => ⟨v, h⟩) fun h => h
  have two : ∀ {a b : Expr} {α : Type} {f : Value → Act α} {g : α → Value → Act Value},
      (Settles fun f => evalRv ctx env f a) → (Settles fun f => evalRv ctx env f b) →
      (∀ v, Frugal (f v) ∧ Safe.Idle (f v)) → (∀ x v, Frugal (g x v) ∧ Safe.Idle (g x v)) →
      Settles fun n => evalRv ctx env n a >>= fun v1 => act (f v1) >>= fun x => evalRv ctx env n b >>= fun v2 => act (g x v2) :=
    fun ha hb hf hg => ha.bind fun v => (Settles.act (hf v).1 (hf v).2).bind fun x => hb.bind fun w =>
      .act (hg x w).1 (hg x w).2
  intro e
  fun_induction pureB e with
  | case1 q t x =>
    exact fun _ => .succ (by
      simp only [evalRv]
      exact (pureO_settles (e := .var x) rfl).bind fun p => .act (frugal_loadVal ..) (Safe.idle_loadVal ..))
  | case2 t => exact fun _ => .succ (by simp only [evalRv]; exact .pure _)
  | case3 o k a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .succ (by
      simp only [evalRv]
      exact two (iha h.1) (ihb h.2) (fun v => ⟨frugal_asIntOf .., Safe.idle_asIntOf ..⟩)
        fun x v => ⟨frugal_cmpVal .., Safe.idle_cmpVal ..⟩)
  | case4 o a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .succ (by
      simp only [evalRv]
      exact two (iha h.1) (ihb h.2) (fun v => ⟨frugal_asPtr .., Safe.idle_asPtr ..⟩)
        fun x v => ⟨frugal_ptrCmpVal .., Safe.idle_ptrCmpVal ..⟩)
  | case5 t a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .succ (by
      simp only [evalRv]
      exact two (iha h.1) (ihb h.2) (fun v => ⟨frugal_asPtr .., Safe.idle_asPtr ..⟩)
        fun x v => ⟨frugal_ptrAddVal .., Safe.idle_ptrAddVal ..⟩)
  | case6 a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .succ (by simp only [evalRv]; exact (iha h.1).bind fun _ => ihb h.2)
  | case7 o k a b iha ihb =>
    intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .succ (by
        simp only [evalRv]
        exact two (iha h.1) (ihb h.2) (fun v => ⟨frugal_asIntOf .., Safe.idle_asIntOf ..⟩)
          fun x v => ⟨frugal_binopVal .., Safe.idle_binopVal ..⟩)
    · exact hT h
  | case8 e => exact fun h => .succ (by simp only [evalRv]; exact (pureO_settles h).bind fun _ => .pure _)
  | case9 e => exact fun h => .succ (by simp only [evalRv]; exact (pureO_settles h).bind fun _ => .pure _)
  | case10 e => exact fun h => hT h

theorem goes_one (H : Setup loose G ctx F) {env : C.Env} (m : Mem) :
    Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst .int 1)) m (.ok (.int .int 1, m)) := by
  apply Goes.succ; simp only [evalRv]; refine .const ?_
  have h0 : ctx.dm.inRange .int 1 := inRange_bit H.sane true
  simp [Interp.constVal, h0, act, pure, StateT.pure, Except.pure]

/-- A check that holds, and what follows it. -/
theorem goes_checked (H : Setup loose G ctx F) {env : C.Env} {m : Mem} {c a : Expr} {r : Except Stop (Value × Mem)}
    (hc : Goes (fun f => evalRv (withFuncs ctx F) env f c) m (.ok (.int .int 1, m)))
    (ha : Goes (fun f => evalRv (withFuncs ctx F) env f a) m r) :
    Goes (fun f => evalRv (withFuncs ctx F) env f (checked c a)) m r := by
  refine .succ ?_
  simp only [checked, evalRv]
  refine Goes.bind (goes_binop (r := .ok (.int .int 1, m)) (goes_one H m) hc ?_) ha
  have h5 : ctx.dm.arith .div .int 1 1 = .ok 1 := by
    have h0 : ctx.dm.inRange .int 1 := inRange_bit H.sane true
    simp [DataModel.arith, h0]
  show act (binopVal ctx .div .int 1 (.int .int 1)) m = _
  simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, h5, liftUB]
  rfl

/-- A check that does not hold. -/
theorem goes_checked0 (H : Setup loose G ctx F) {env : C.Env} {m : Mem} {c a : Expr}
    (hc : Goes (fun f => evalRv (withFuncs ctx F) env f c) m (.ok (.int .int 0, m))) :
    Goes (fun f => evalRv (withFuncs ctx F) env f (checked c a)) m (.error (.ub .divByZero)) := by
  refine .succ ?_
  simp only [checked, evalRv]
  refine Goes.bindErr (goes_binop (goes_one H m) hc ?_)
  have h5 : ctx.dm.arith .div .int 1 0 = .error .divByZero := rfl
  show act (binopVal ctx .div .int 1 (.int .int 0)) m = _
  simp only [binopVal, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, asIntOf, pure_bind, h5, liftUB]
  rfl

/-- A check that stops with an error. -/
theorem goes_checkedErr (H : Setup loose G ctx F) {env : C.Env} {m : Mem} {c a : Expr} {e : Stop}
    (hc : Goes (fun f => evalRv (withFuncs ctx F) env f c) m (.error e)) :
    Goes (fun f => evalRv (withFuncs ctx F) env f (checked c a)) m (.error e) := by
  refine .succ ?_
  simp only [checked, evalRv]
  exact Goes.bindErr (goes_binop2 (goes_one H m) hc)

theorem Rel.checkAny_sim (H : Setup loose G ctx F) {n : Nat} {env : C.Env} {m : Mem} {a b c : Expr} (hl : loose = true)
    (hc : pureB c = true) (ih : SimE loose ctx F n env m .rv a b) : SimE loose ctx F n env m .rv (checked c a) b := by
  intro v m1 hr
  rcases pureB_settles (ctx := withFuncs ctx F) (env := env) hc m with ⟨w, h1⟩ | ⟨e, h1, h2⟩
  rotate_left
  · exact .inr ⟨e, h1, goes_checkedErr H h2, fun _ => hl⟩
  -- what `1 / (c)` gives
  have hdiv : Settles fun f => evalRv (withFuncs ctx F) env f (.binop .div .int (.intConst .int 1) c) :=
    pureB_settles (by simp only [pureB, Bool.or_eq_true, Bool.and_eq_true]; exact .inl ⟨rfl, hc⟩)
  rcases hdiv m with ⟨w1, h2⟩ | ⟨e, h2, h3⟩
  · rcases ih v m1 hr with ⟨v', h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · exact .inl ⟨v', .succ (by simp only [checked, evalRv]; exact h2.bind h3), h4⟩
    · exact .inr ⟨e, h3, .succ (by simp only [checked, evalRv]; exact h2.bind h4), h5⟩
  · exact .inr ⟨e, h2, .succ (by simp only [checked, evalRv]; exact h3.bindErr), fun _ => hl⟩

/-! ### Checks that can only fire where the program has no meaning -/

/-- With enough fuel, `G` gives a value that `P` says something of and leaves the memory as it
is, or it stops with an error that is not one of arithmetic. -/
def Sure (H : Nat → M Value) (m : Mem) (P : Value → Prop) : Prop :=
  (∃ v, Goes H m (.ok (v, m)) ∧ P v) ∨ ∃ e, Halts e ∧ Arith e = false ∧ Goes H m (.error e)

theorem ptrAdd_notArith {m : Mem} {p : Pointer} {c : Int} {s : Nat} {u : UB} (h : m.ptrAdd p c s = .error u) :
    Arith (.ub u) = false := by
  unfold Mem.ptrAdd Mem.objectOf at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (rename_i hr; repeat' split at hr) <;> first | (cases hr; cases h; rfl) | (cases hr; done) | (cases h; done)

theorem move_notArith {w : Nat} {m : Mem} {p : Pointer} {c : Int} {s : Nat} {u : UB} (h : m.move w p c s = .error u) :
    Arith (.ub u) = false := ptrAdd_notArith (Mem.move_error h)

theorem ptrAddVal_eq {t : CType} {p : Pointer} {k : IntKind} {c : Int} {m : Mem} :
    (∃ s al q, sizeAlign ctx.dm ctx.tenv t = some (s, al) ∧ m.move (8 * ctx.dm.sizeofPointer) p c s = .ok q ∧
      ptrAddVal ctx t p (.int k c) m = .ok (.ptr q, m)) ∨
    ∃ f : Fault, ptrAddVal ctx t p (.int k c) m = .error f ∧ Arith f.toStop = false := by
  cases hU : sizeAlign ctx.dm ctx.tenv t with
  | none =>
    refine .inr ⟨.stuck s!"type {t} has no size", ?_, rfl⟩
    simp [ptrAddVal, asInt, sizeAlignOf, hU, stuck, bind, StateT.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, pure, StateT.pure, Except.pure]
  | some r =>
    obtain ⟨s, al⟩ := r
    cases hp : m.move (8 * ctx.dm.sizeofPointer) p c s with
    | ok q =>
      refine .inl ⟨s, al, q, rfl, hp, ?_⟩
      simp [ptrAddVal, asInt, sizeAlignOf, hU, hp, liftUB, bind, StateT.bind, Except.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
    | error u =>
      refine .inr ⟨.ub u, ?_, move_notArith hp⟩
      simp [ptrAddVal, asInt, sizeAlignOf, hU, hp, liftUB, bind, StateT.bind, Except.bind, get, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- The pointer object `y` holds `p0`. -/
def PtrIn (ctx : Ctx Stmt) (env : C.Env) (m : Mem) (y : Ident) (p0 : Pointer) : Prop :=
  ∃ py, lookupVar ctx env y m = .ok (py, m) ∧ ∀ q t, loadVal ctx (.pointer q t) py m = .ok (.ptr p0, m)

theorem loadVal_ptr_lt {q : Quals} {t : CType} {p p0 : Pointer} {m m1 : Mem}
    (h : loadVal ctx (.pointer q t) p m = .ok (.ptr p0, m1)) : p0.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  unfold loadVal at h
  obtain ⟨⟨s, al⟩, m2, h8, h9⟩ := bind_ok h
  obtain ⟨h10, rfl⟩ := sizeAlignOf_ok h8
  cases h10
  obtain ⟨m3, m4, h11, h12⟩ := bind_ok h9
  cases h11
  obtain ⟨bs, m5, h13, h14⟩ := bind_ok h12
  obtain ⟨h15, rfl⟩ := liftUB_ok h13
  obtain ⟨q1, m6, h20, h21⟩ := bind_ok h14
  obtain ⟨h22, rfl⟩ := liftUB_ok h20
  cases h21
  exact Compiler.SelSim.decodePtr_addr (by have := Compiler.SelSim.loadBytes_length h15; omega) h22

theorem PtrIn.lt {env : C.Env} {m : Mem} {y : Ident} {p : Pointer} (h : PtrIn ctx env m y p) :
    p.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  obtain ⟨py, -, h⟩ := h
  exact loadVal_ptr_lt (h {} .void)

theorem PtrIn.unique {env : C.Env} {m : Mem} {y : Ident} {p q : Pointer} (h : PtrIn ctx env m y p)
    (h' : PtrIn ctx env m y q) : p = q := by
  obtain ⟨py, h1, h2⟩ := h
  obtain ⟨py', h1', h2'⟩ := h'
  rw [h1] at h1'; cases h1'
  have := h2 {} .void
  rw [h2' {} .void] at this
  cases this; rfl

theorem PtrIn.goes {env : C.Env} {m : Mem} {y : Ident} {p : Pointer} (h : PtrIn ctx env m y p) (q : Quals) (t : CType) :
    Goes (fun f => evalRv (withFuncs ctx F) env f (.load (.pointer q t) (.var y))) m (.ok (.ptr p, m)) := by
  obtain ⟨py, h1, h2⟩ := h
  refine .succ ?_
  simp only [evalRv]
  exact (goes_var h1).bind (.const (act_ok.2 (h2 q t)))

theorem loadVal_ptr_any {q q' : Quals} {t t' : CType} (p : Pointer) (m : Mem) :
    loadVal ctx (.pointer q t) p m = loadVal ctx (.pointer q' t') p m := by
  simp only [loadVal, sizeAlignOf, sizeAlign]

theorem ptrIn_of {n : Nat} {env : C.Env} {m m1 : Mem} {y : Ident} {q : Quals} {t : CType} {v : Value}
    (h : evalRv ctx env n (.load (.pointer q t) (.var y)) m = .ok (v, m1)) :
    ∃ p, v = .ptr p ∧ m1 = m ∧ PtrIn ctx env m y p := by
  cases n with
  | zero => rw [evalRv] at h; cases h
  | succ n =>
    rw [evalRv] at h
    obtain ⟨p0, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨h3, h4, -⟩ := evalLv_var_ok h1
    rw [h4] at h2
    have h5 := act_ok.1 h2
    have h6 := loadVal_mem h5
    have h7 : ∃ p, v = .ptr p := by
      have : Gives (fun v => ∃ p, v = .ptr p) (loadVal ctx (.pointer q t) p0) := by
        unfold loadVal
        exact .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure ⟨_, rfl⟩
      exact this.val _ _ _ h5
    obtain ⟨p, rfl⟩ := h7
    rw [h6] at h5
    exact ⟨p, rfl, h6, p0, h3, fun q' t' => by rw [← h5]; exact loadVal_ptr_any _ _⟩

/-- What an expression that moves a pointer on by a constant gives (`stepOf`). -/
theorem stepOf_ok {n : Nat} {env : C.Env} {m m1 : Mem} {b : Expr} {y : Ident} {t : CType} {v : Int} {set post : Bool}
    {w : Value} (h : stepOf ctx.dm b = some (y, t, v, set, post)) (hr : evalRv ctx env n b m = .ok (w, m1)) :
    ∃ p0 P, PtrIn ctx env m y p0 ∧ (v = 0 ∧ set = false ∧ P = p0 ∨
      ∃ s al, sizeAlign ctx.dm ctx.tenv t = some (s, al) ∧ m.move (8 * ctx.dm.sizeofPointer) p0 v s = .ok P) ∧
      ((set && post) = false → w = .ptr P) := by
  unfold stepOf at h
  split at h
  · cases h
    obtain ⟨p, rfl, -, h1⟩ := ptrIn_of hr
    exact ⟨p, p, h1, .inl ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
  · rename_i t' q0 t2 y' g
    split at h
    · rename_i k0 v0 hg
      split at h <;> cases h
      rename_i ht
      cases n with
      | zero => rw [evalRv] at hr; cases hr
      | succ n =>
        rw [evalRv] at hr
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok hr
        obtain ⟨p, rfl, rfl, h3⟩ := ptrIn_of h1
        obtain ⟨p', m3, h4, h5⟩ := bindM_ok h2
        have h4 := act_ok.1 h4
        cases h4
        obtain ⟨v2, m3, h6, h7⟩ := bindM_ok h5
        obtain ⟨rfl, rfl⟩ := constVal?_val hg h6
        have h7 := act_ok.1 h7
        rcases ptrAddVal_eq (ctx := ctx) (t := t) (p := p) (k := k0) (c := v) (m := m3) with ⟨s, al, q, g1, g2, g3⟩ | ⟨f, g1, -⟩
        · rw [g3] at h7; cases h7
          exact ⟨p, q, h3, .inr ⟨s, al, g1, g2⟩, fun _ => rfl⟩
        · rw [g1] at h7; cases h7
    · cases h
  · rename_i t' post' y' g
    split at h
    · rename_i k0 v0 hg
      cases h
      cases n with
      | zero => rw [evalRv] at hr; cases hr
      | succ n =>
        rw [evalRv] at hr
        obtain ⟨py, m2, h1, h2⟩ := bindM_ok hr
        obtain ⟨h3, rfl, -⟩ := evalLv_var_ok h1
        obtain ⟨v2, m3, h6, h7⟩ := bindM_ok h2
        obtain ⟨rfl, rfl⟩ := constVal?_val hg h6
        obtain ⟨old, m4, h8, h9⟩ := bindM_ok h7
        have h8 := act_ok.1 h8
        unfold loadPtr at h8
        obtain ⟨vo, m5, h10, h11⟩ := bind_ok h8
        have h12 := loadVal_mem h10
        subst h12
        obtain ⟨rfl, rfl⟩ : vo = .ptr old ∧ m4 = m5 := by
          unfold asPtr at h11
          split at h11 <;> cases h11
          exact ⟨rfl, rfl⟩
        have h9 := act_ok.1 h9
        have hin : PtrIn ctx env m4 y old := ⟨py, h3, fun q t' => by rw [← h10]; exact loadVal_ptr_any _ _⟩
        unfold ptrAssignAddVal at h9
        obtain ⟨c0, m6, g1, g2⟩ := bind_ok h9
        cases g1
        obtain ⟨⟨s, al⟩, m7, g3, g4⟩ := bind_ok g2
        obtain ⟨g5, rfl⟩ := sizeAlignOf_ok g3
        obtain ⟨m8, m9, g6, g7⟩ := bind_ok g4
        cases g6
        obtain ⟨P, m10, g8, g9⟩ := bind_ok g7
        obtain ⟨g10, rfl⟩ := liftUB_ok g8
        obtain ⟨u, m11, -, g11⟩ := bind_ok g9
        cases g11
        refine ⟨old, P, hin, .inr ⟨s, al, g5, g10⟩, fun hp => ?_⟩
        have : post = false := by simpa using hp
        simp [this]
    · cases h
  · cases h

/-- The pointer that a check compares, `p + j` (`ptrOff`). -/
theorem ptrOff_sure {env : C.Env} {m : Mem} {l : Expr} {y : Ident} {t : CType} {j : Int} {p0 : Pointer}
    (h : ptrOff l = some (y, t, j)) (hp : PtrIn ctx env m y p0) :
    0 ≤ j ∧ Sure (fun f => evalRv (withFuncs ctx F) env f l) m fun w => ∃ P, w = .ptr P ∧ (j = 0 ∧ P = p0 ∨
      ∃ s al, sizeAlign ctx.dm ctx.tenv t = some (s, al) ∧ m.move (8 * ctx.dm.sizeofPointer) p0 j s = .ok P) := by
  unfold ptrOff at h
  split at h
  · cases h
    exact ⟨by omega, .inl ⟨_, hp.goes _ _, p0, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  · rename_i t' q t2 y' k j'
    split at h <;> cases h
    rename_i hc
    obtain ⟨rfl, h0⟩ := hc
    refine ⟨h0, ?_⟩
    by_cases hk : ctx.dm.inRange k j
    · have hcg : Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst k j)) m (.ok (.int k j, m)) := by
        apply Goes.succ; simp only [evalRv]; refine .const ?_
        simp [Interp.constVal, hk, act, pure, StateT.pure, Except.pure]
      rcases ptrAddVal_eq (ctx := ctx) (t := t2) (p := p0) (k := k) (c := j) (m := m) with ⟨s, al, q', g1, g2, g3⟩ | ⟨f, g1, g2⟩
      · refine .inl ⟨.ptr q', .succ ?_, q', rfl, .inr ⟨s, al, g1, g2⟩⟩
        simp only [evalRv]
        exact (hp.goes _ _).bind (Goes.bind (b := p0) (m1 := m) (.const rfl) (hcg.bind (.const (act_ok.2 g3))))
      · refine .inr ⟨_, halts_fault (frugal_ptrAddVal ..) g1, g2, .succ ?_⟩
        simp only [evalRv]
        exact (hp.goes _ _).bind (Goes.bind (b := p0) (m1 := m) (.const rfl) (hcg.bind (.const (act_err g1))))
    · refine .inr ⟨.stuck "constant out of range", ⟨by simp, by simp⟩, rfl, .succ ?_⟩
      simp only [evalRv]
      refine (hp.goes _ _).bind (Goes.bind (b := p0) (m1 := m) (.const rfl) (Goes.bindErr (.succ ?_)))
      simp only [evalRv]
      refine .const ?_
      rw [Interp.constVal, ite_eq_right (by simpa using hk)]; rfl
  · cases h

/-- An array of the scope, converted to a pointer to its first element. -/
theorem decay_sure {Γ : Scope} {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m) {x : Ident} {T : CType} {z al : Nat}
    (hx : Γ.lookup x = some T) (hz : sizeAlign ctx.dm ctx.tenv T = some (z, al)) :
    Sure (fun f => evalRv (withFuncs ctx F) env f (.decay (.var x))) m fun w => ∃ P id, w = .ptr P ∧ P.prov = .alloc id ∧
      m.places[id]? = some (P.addr, z) := by
  rcases act_cases (x := lookupVar ctx env x) (frugal_lookupVar ..) m with ⟨p, m1, h1, h2⟩ | ⟨f, h1, h2⟩
  · obtain ⟨h3, rfl⟩ := lookupVar_ok h1
    obtain ⟨id, h4, h5⟩ := hg.env x T p hx h3 z al hz
    refine .inl ⟨.ptr p, .succ ?_, p, id, rfl, h4, h5⟩
    simp only [evalRv]
    exact (goes_var h1).bind (.const rfl)
  · refine .inr ⟨f.toStop, h1, ?_, .succ ?_⟩
    · cases hl : (env.lookup x <|> ctx.globals.lookup x) with
      | some p =>
        have : act (lookupVar ctx env x) m = .ok (p, m) := by
          unfold lookupVar; rw [hl]; rfl
        rw [h2] at this; cases this
      | none =>
        have h3 : act (lookupVar ctx env x) m = .error (Fault.stuck s!"unknown object {x}").toStop := by
          unfold lookupVar; rw [hl]; rfl
        rw [h2] at h3
        rw [Except.error.injEq] at h3
        rw [h3]; rfl
    · simp only [evalRv]
      exact Goes.bindErr (.succ (by simp only [evalLv]; exact .const h2))

/-- One past the last element of an array that is a whole object (`endOf`). -/
theorem endOf_sure {Γ : Scope} {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m) {t : CType}
    {r : Expr} {x : Ident} {n : Nat} (h : endOf ctx.dm ctx.tenv Γ t r = some (x, n)) :
    ∃ s al, sizeAlign ctx.dm ctx.tenv t = some (s, al) ∧ 2 * (n * s) < 2 ^ (8 * ctx.dm.sizeofPointer) ∧
    Sure (fun f => evalRv (withFuncs ctx F) env f r) m fun w => ∃ P id b, w = .ptr P ∧ P.prov = .alloc id ∧
      m.places[id]? = some (b, n * s) ∧ P.addr = b + n * s := by
  unfold endOf at h
  split at h
  case h_2 => cases h
  rename_i t' x' k c
  split at h
  case h_2 => cases h
  rename_i u N hx
  split at h
  case h_2 => cases h
  rename_i z al hz
  split at h <;> cases h
  rename_i hc
  obtain ⟨rfl, rfl, rfl, hn, hM⟩ := hc
  obtain ⟨s, al', hs⟩ : ∃ s al', sizeAlign ctx.dm ctx.tenv u = some (s, al') := by
    have h := hz
    rw [sizeAlign, ite_eq_right (by omega)] at h
    cases hu : sizeAlign ctx.dm ctx.tenv u with
    | none => rw [hu] at h; cases h
    | some r => exact ⟨r.1, r.2, rfl⟩
  have hzs : z = n * s := by
    have h := hz
    rw [sizeAlign, ite_eq_right (by omega), hs] at h
    cases h; rfl
  subst hzs
  refine ⟨s, al', hs, hM, ?_⟩
  rcases decay_sure (F := F) hg hx hz with ⟨w, h1, p, id, rfl, h2, h3⟩ | ⟨e, h1, h2, h3⟩
  rotate_left
  · exact .inr ⟨e, h1, h2, .succ (by simp only [evalRv]; exact h3.bindErr)⟩
  by_cases hk : ctx.dm.inRange k n
  · have hcg : Goes (fun f => evalRv (withFuncs ctx F) env f (.intConst k n)) m (.ok (.int k n, m)) := by
      apply Goes.succ; simp only [evalRv]; refine .const ?_
      simp [Interp.constVal, hk, act, pure, StateT.pure, Except.pure]
    rcases ptrAddVal_eq (ctx := ctx) (t := u) (p := p) (k := k) (c := n) (m := m) with ⟨s', al2, q', g1, g2, g3⟩ | ⟨f, g1, g2⟩
    · rw [hs] at g1; cases g1
      obtain ⟨id', a, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ptrAdd_inv (Mem.move_inv g2 hg.paged (List.mem_of_getElem? h3) (.inl ⟨by omega, by omega⟩))
      rw [h2] at a1; cases a1
      refine .inl ⟨.ptr q', .succ ?_, q', id, p.addr, rfl, a4, h3, ?_⟩
      · simp only [evalRv]
        exact h1.bind (Goes.bind (b := p) (m1 := m) (.const rfl) (hcg.bind (.const (act_ok.2 g3))))
      · have : ((n * s : Nat) : Int) = (n : Int) * s := Int.natCast_mul _ _
        omega
    · refine .inr ⟨_, halts_fault (frugal_ptrAddVal ..) g1, g2, .succ ?_⟩
      simp only [evalRv]
      exact h1.bind (Goes.bind (b := p) (m1 := m) (.const rfl) (hcg.bind (.const (act_err g1))))
  · refine .inr ⟨.stuck "constant out of range", ⟨by simp, by simp⟩, rfl, .succ ?_⟩
    simp only [evalRv]
    refine h1.bind (Goes.bind (b := p) (m1 := m) (.const rfl) (Goes.bindErr (.succ ?_)))
    simp only [evalRv]
    refine .const ?_
    rw [Interp.constVal, ite_eq_right (by simpa using hk)]; rfl

theorem objectOf_notArith {m : Mem} {p : Pointer} {u : UB} (h : m.objectOf p = .error u) : Arith (.ub u) = false := by
  unfold Mem.objectOf at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- A check `l < r` of two pointers. -/
theorem lt_sure {env : C.Env} {m : Mem} {l r : Expr} {P Q : Value → Prop}
    (hl : Sure (fun f => evalRv (withFuncs ctx F) env f l) m fun w => (∃ p, w = .ptr p) ∧ P w)
    (hr : Sure (fun f => evalRv (withFuncs ctx F) env f r) m fun w => (∃ p, w = .ptr p) ∧ Q w) :
    (∃ b, Goes (fun f => evalRv (withFuncs ctx F) env f (.ptrCmp .lt l r)) m (.ok (intVal b, m)) ∧ (b = false →
      ∃ p q, P (.ptr p) ∧ Q (.ptr q) ∧ ((∃ id b s, p.prov = .alloc id ∧ q.prov = .alloc id ∧ m.places[id]? = some (b, s) ∧
          b ≤ p.addr ∧ p.addr ≤ b + s ∧ b ≤ q.addr ∧ q.addr ≤ b + s) ∨ Mem.oneRegion m.regions p.addr q.addr = true) ∧
        q.addr ≤ p.addr)) ∨
    ∃ e, Halts e ∧ Arith e = false ∧ Goes (fun f => evalRv (withFuncs ctx F) env f (.ptrCmp .lt l r)) m (.error e) := by
  rcases hl with ⟨w1, h1, ⟨p, rfl⟩, hP⟩ | ⟨e, h1, h2, h3⟩
  rotate_left
  · exact .inr ⟨e, h1, h2, .succ (by simp only [evalRv]; exact h3.bindErr)⟩
  rcases hr with ⟨w2, h2, ⟨q, rfl⟩, hQ⟩ | ⟨e, h2, h3, h4⟩
  rotate_left
  · exact .inr ⟨e, h2, h3, .succ (by
      simp only [evalRv]; exact h1.bind (Goes.bind (b := p) (m1 := m) (.const rfl) h4.bindErr))⟩
  have hall : ∀ {res}, act (ptrCmpVal .lt p (.ptr q)) m = res →
      Goes (fun f => evalRv (withFuncs ctx F) env f (.ptrCmp .lt l r)) m res := fun h => .succ (by
    simp only [evalRv]
    exact h1.bind (Goes.bind (b := p) (m1 := m) (.const rfl) (h2.bind (.const h))))
  cases hr : m.order p q with
  | error u =>
    refine .inr ⟨.ub u, halts_ub _, ?_, hall ?_⟩
    · unfold Mem.order at hr
      split at hr
      · cases hr
      unfold Mem.ptrRel at hr
      cases hop : m.objectOf p with
      | error e => rw [hop] at hr; cases hr; exact objectOf_notArith hop
      | ok x =>
      cases hoq : m.objectOf q with
      | error e => rw [hop, hoq] at hr; cases hr; exact objectOf_notArith hoq
      | ok y =>
      rw [hop, hoq] at hr
      simp only [bind, Except.bind] at hr
      repeat' split at hr
      all_goals cases hr
      all_goals rfl
    · show act (do let (a, b) ← liftUB (m.order p q); pure (.int .int (DataModel.cmp .lt a b)) : Act Value) m = _
      rw [hr]; rfl
  | ok ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨hid, rfl, rfl⟩ : ((∃ id b s, p.prov = .alloc id ∧ q.prov = .alloc id ∧ m.places[id]? = some (b, s) ∧
          b ≤ p.addr ∧ p.addr ≤ b + s ∧ b ≤ q.addr ∧ q.addr ≤ b + s) ∨ Mem.oneRegion m.regions p.addr q.addr = true) ∧
        a = p.addr ∧ b = q.addr := by
      refine ⟨?_, by have := Mem.order_ok hr; simp only [Prod.mk.injEq] at this; exact this⟩
      unfold Mem.order at hr
      split at hr
      · exact .inr ‹_›
      · exact .inl (Mem.ptrRel_in hr)
    refine .inl ⟨decide (p.addr < q.addr), hall ?_, fun hb => ⟨p, q, hP, hQ, hid, by simpa using hb⟩⟩
    show act (do let (a, b) ← liftUB (m.order p q); pure (.int .int (DataModel.cmp .lt a b)) : Act Value) m = _
    rw [hr]
    show Except.ok _ = _
    by_cases h5 : p.addr < q.addr <;> simp [intVal, DataModel.cmp, DataModel.cmpBool, h5]

/-- What a check that `sureOk` accepts gives: it holds, or it stops with an error that is not
one of arithmetic; or it does not hold, and then nothing can be read or written through
the pointer that the expression gives. -/
theorem sureOk_sure (H : Setup loose G ctx F) {Γ : Scope} {n : Nat} {env : C.Env} {m m1 : Mem} (hg : Good ctx G Γ env m)
    {use : Bool} {c b : Expr} {v : Value} (h : sureOk ctx.dm ctx.tenv Γ use c b = true)
    (hr : evalRv ctx env n b m = .ok (v, m1)) :
    Goes (fun f => evalRv (withFuncs ctx F) env f c) m (.ok (.int .int 1, m)) ∨
    (∃ e, Halts e ∧ Arith e = false ∧ Goes (fun f => evalRv (withFuncs ctx F) env f c) m (.error e)) ∨
    use = true ∧ Goes (fun f => evalRv (withFuncs ctx F) env f c) m (.ok (.int .int 0, m)) ∧
      ∃ P, v = .ptr P ∧ ∀ j, Dead ctx m j P := by
  unfold sureOk at h
  split at h
  case h_2 => cases h
  rename_i l r y t w set post hst
  obtain ⟨p0, P, hin, hP, hval⟩ := stepOf_ok hst hr
  have hlt := hin.lt
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · -- the end of the array
    split at h
    case h_2 => cases h
    rename_i y' t' j xN hoff hend
    obtain ⟨x, N⟩ := xN
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨h0, hl⟩ := ptrOff_sure (F := F) hoff hin
    obtain ⟨s, al, hs, hM, he⟩ := endOf_sure (F := F) hg hend
    have hs0 := H.sizes _ _ _ hs
    rcases lt_sure (hl.imp (fun ⟨v, h1, h2⟩ => ⟨v, h1, h2.imp fun _ h => h.1, h2⟩) id)
      (he.imp (fun ⟨v, h1, h2⟩ => ⟨v, h1, h2.imp fun _ ⟨_, _, h, _⟩ => h, h2⟩) id) with ⟨b0, h1, h2⟩ | h1
    rotate_left
    · exact .inr (.inl h1)
    cases b0 with
    | true => exact .inl h1
    | false =>
      obtain ⟨pl, pr, ⟨P1, e1, hpl⟩, ⟨P2, id', b1, e2, hpr1, hpr2, hpr3⟩, hid, h5⟩ := h2 rfl
      cases e1; cases e2
      obtain ⟨id, b2, s2, h3, h4, k1, k2⟩ | hreg := hid
      rotate_left
      · have := hg.paged.off (List.mem_of_getElem? hpr2) hreg
        dsimp only at this; omega
      obtain rfl : id = id' := by rw [h4] at hpr1; exact Provenance.alloc.inj hpr1
      rw [hpr2] at k1
      simp only [Option.some.injEq, Prod.mk.injEq] at k1
      obtain ⟨rfl, rfl⟩ := k1
      -- where the pointer is
      have hj : p0.prov = .alloc id ∧ ((b1 + N * s : Nat) : Int) ≤ p0.addr + j * s ∧ b1 ≤ p0.addr ∧ p0.addr ≤ b1 + N * s := by
        rcases hpl with ⟨rfl, rfl⟩ | ⟨s', al', g1, g2⟩
        · exact ⟨h3, by omega, k2.1, k2.2.1⟩
        · rw [hs] at g1; cases g1
          obtain ⟨i2, a, a1, a2, -, a4, a5, a6, a7, -⟩ :=
            ptrAdd_inv (Mem.move_inv g2 hg.paged (List.mem_of_getElem? hpr2) (.inr ⟨k2.1, k2.2.1⟩))
          rw [h3] at a4; cases a4
          rw [hpr2] at a2
          simp only [Option.some.injEq, Prod.mk.injEq] at a2
          exact ⟨a1, by omega, by omega, by omega⟩
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨s', al', g1, g2⟩
      · -- the pointer itself
        obtain ⟨hf, -⟩ | ⟨⟨hu, -⟩, hle⟩ := h
        · cases hf
        have : j = 0 := by omega
        subst this
        exact .inr (.inr ⟨hu, h1, P, hval rfl, fun j => .inr (.inr (.inr (.inl ⟨id, b1, N * s, hj.1, hpr2, by omega, hlt⟩)))⟩)
      · rw [hs] at g1; cases g1
        obtain ⟨i2, a, a1, a2, -, a4, a5, a6, a7, a8, a9⟩ := ptrAdd_inv (Mem.move_inv g2 hg.paged (List.mem_of_getElem? hpr2) (.inl hj.2.2))
        rw [hj.1] at a1; cases a1
        rw [hpr2] at a2
        simp only [Option.some.injEq, Prod.mk.injEq] at a2
        obtain ⟨rfl, a10⟩ := a2
        rcases h with ⟨-, hjv⟩ | ⟨⟨hu, hsp⟩, hle⟩
        · exfalso
          have : (j + 1) * (s : Int) ≤ w * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [Int.add_mul, Int.one_mul] at this
          omega
        · have h7 : j * (s : Int) ≤ w * s := Int.mul_le_mul_of_nonneg_right hle (by omega)
          have h8 : P.addr = a.base + N * s := by omega
          exact .inr (.inr ⟨hu, h1, P, hval hsp, fun j => .inr (.inr (.inl
            ⟨id, a.base, N * s, 0, 0, a4, hpr2, by omega, by omega, hM, by omega⟩))⟩)
  · -- the first element
    split at h
    case h_2 => cases h
    rename_i x q t' y'
    split at h
    case h_2 => cases h
    rename_i u N hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, rfl, hN, hw⟩, rfl⟩ := h
    obtain ⟨s, al, hs, hadd⟩ : ∃ s al, sizeAlign ctx.dm ctx.tenv u = some (s, al) ∧ m.move (8 * ctx.dm.sizeofPointer) p0 w s = .ok P := by
      rcases hP with ⟨-, h, -⟩ | h
      · cases h
      · exact h
    have hs0 := H.sizes _ _ _ hs
    have hz : sizeAlign ctx.dm ctx.tenv (.array u N) = some (N * s, al) := by
      rw [sizeAlign, ite_eq_right (by omega), hs]
    rcases lt_sure (P := fun w => ∃ P id, w = .ptr P ∧ P.prov = .alloc id ∧ m.places[id]? = some (P.addr, N * s))
      (Q := fun w => w = .ptr p0)
      ((decay_sure (F := F) hg hx hz).imp (fun ⟨v, h1, h2⟩ => ⟨v, h1, h2.imp fun _ ⟨_, h, _⟩ => h, h2⟩) id)
      (.inl ⟨_, hin.goes q u, ⟨p0, rfl⟩, rfl⟩) with ⟨b0, h1, h2⟩ | h1
    rotate_left
    · exact .inr (.inl h1)
    cases b0 with
    | true => exact .inl h1
    | false =>
      exfalso
      obtain ⟨pl, pr, ⟨P1, id', e1, g1, g2⟩, e2, hid, h5⟩ := h2 rfl
      cases e1; cases e2
      obtain ⟨id, b2, s2, h3, h4, k1, k2⟩ | hreg := hid
      rotate_left
      · have := hg.paged.off (List.mem_of_getElem? g2) hreg
        dsimp only at this; omega
      rw [h3] at g1; cases g1
      obtain ⟨i2, a, a1, a2, -, a4, a5, a6, a7, a8, a9⟩ := ptrAdd_inv (Mem.move_inv hadd hg.paged (List.mem_of_getElem? k1) (.inl ⟨k2.2.2.1, k2.2.2.2⟩))
      rw [h4] at a1; cases a1
      rw [g2] at a2
      simp only [Option.some.injEq, Prod.mk.injEq] at a2
      obtain ⟨a10, a11⟩ := a2
      have : w * (s : Int) ≤ -1 * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

theorem Rel.checkSure_sim (H : Setup loose G ctx F) {Γ : Scope} {n : Nat} {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m)
    {a b c : Expr} (hc : sureOk ctx.dm ctx.tenv Γ false c b = true) (ih : SimE loose ctx F n env m .rv a b) :
    SimE loose ctx F n env m .rv (checked c a) b := by
  intro v m1 hr
  rcases sureOk_sure H hg hc hr with h1 | ⟨e, h1, h2, h3⟩ | ⟨h1, -⟩
  · rcases ih v m1 hr with ⟨w, h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · exact .inl ⟨w, goes_checked H h1 h3, h4⟩
    · exact .inr ⟨e, h3, goes_checked H h1 h4, h5⟩
  · exact .inr ⟨e, h1, goes_checkedErr H h3, fun h => by rw [h2] at h; cases h⟩
  · cases h1

theorem Rel.checkUse_sim (H : Setup loose G ctx F) {Γ : Scope} {n : Nat} {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m)
    {a b c : Expr} {j : Nat} (hc : sureOk ctx.dm ctx.tenv Γ true c b = true) (ih : SimE loose ctx F n env m (.dp j) a b) :
    SimE loose ctx F n env m (.dp j) (checked c a) b := by
  intro v m1 hr
  rcases sureOk_sure H hg hc hr with h1 | ⟨e, h1, h2, h3⟩ | ⟨-, h1, P, rfl, h2⟩
  · rcases ih v m1 hr with ⟨w, h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · exact .inl ⟨w, goes_checked H h1 h3, h4⟩
    · exact .inr ⟨e, h3, goes_checked H h1 h4, h5⟩
  · exact .inr ⟨e, h1, goes_checkedErr H h3, fun h => by rw [h2] at h; cases h⟩
  · exact .inr ⟨_, halts_ub _, goes_checked0 H h1, fun _ => .inr ⟨P, rfl, (h2 j).mono (evalRv_ext H hr)⟩⟩

/-! ## Expressions -/

/-- `d` gives nothing if the rest of it, after an evaluation, gives nothing. -/
theorem bindM_ne {α β : Type} {c : M α} {d : α → M β} {m : Mem} (hd : ∀ a m1 r, c m = .ok (a, m1) → d a m1 ≠ .ok r)
    (r : β × Mem) : (c >>= d) m ≠ .ok r := by
  intro h
  obtain ⟨a, m1, h1, h2⟩ := bindM_ok h
  exact hd a m1 _ h1 h2

theorem rel_expr (H : Setup loose G ctx F) {n : Nat} (IH : SimAll loose G ctx F n) {Γ : Scope} {env : C.Env} {m : Mem}
    (hg : Good ctx G Γ env m) {mode : Mode} {a b : Expr} (hr : Rel loose ctx.dm ctx.tenv Γ mode a b) :
    SimE loose ctx F (n + 1) env m mode a b := by
  have hL : ∀ {mode : Mode}, loose = true → ∀ (m : Mem) (v : Value), ERv loose ctx env mode m v := by
    intro mode h m v; cases mode <;> first | exact h | exact .inl h
  induction hr with
  | dl_lv _ ih => exact ih.mono (fun _ _ _ h => .inl h) fun _ _ _ _ h => h
  | lv_dl hl _ ih => exact ih.mono (fun _ _ _ _ => hl) fun _ _ _ _ h => h
  | ix_rv _ ih => exact ih.mono (fun _ _ _ h => h) fun _ _ _ _ h => .inl h
  | tr_rv _ ih => exact ih.mono (fun _ _ _ h => h) fun _ _ _ _ h => by cases h; exact fun _ _ h => h
  | dp_rv _ ih => exact ih.mono (fun _ _ _ h => .inl h) fun _ _ _ _ h => h
  | @cv_rv a b k _ hk hc ih =>
    refine ih.mono (fun _ _ _ h => h) fun v m1 w _ h => ?_
    cases h
    intro y hy
    cases hy
    exact ⟨y, rfl, .inl rfl⟩
  | checkPtr hs _ ih => exact Rel.checkPtr_sim H hs ih
  | checkIx hl hk hp _ ih => exact Rel.checkIx_sim H hl hk hp ih
  | checkRv hl hk hp hb hkc _ ih => exact Rel.checkRv_sim H hl hk hp hb hkc ih
  | checkSub hx hz hM hk h0 hN hcN hr => exact Rel.checkSub_sim H IH hg hx hz hM hk h0 hN hcN hr
  | checkForm hx hk h0 hN hcN hr => exact Rel.checkForm_sim H IH hg hx hk h0 hN hcN hr
  | checkAny hl hc _ ih => exact Rel.checkAny_sim H hl hc ih
  | checkSure hc _ ih => exact Rel.checkSure_sim H hg hc ih
  | checkUse hc _ ih => exact Rel.checkUse_sim H hg hc ih
  | @constIx k k' v hv =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.acts fun a m1 h => .inl ?_
    unfold Interp.constVal at h
    split at h
    · cases h
      exact ⟨.int k v, by simp [Interp.constVal, hv, pure, StateT.pure, Except.pure], .inr ⟨_, _, rfl, rfl⟩⟩
    · cases h
  | @constNum k k' v b hv hb =>
    intro w m1 hc
    obtain ⟨rfl, rfl⟩ := constVal?_val hb hc
    refine .inl ⟨.int k v, .succ ?_, .inr ⟨_, _, rfl, rfl⟩⟩
    simp only [evalRv]
    refine .const ?_
    simp [Interp.constVal, hv, act, pure, StateT.pure, Except.pure]
  | @constCv k k' v hv =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.acts fun a m1 h => .inl ?_
    unfold Interp.constVal at h
    split at h
    · cases h
      refine ⟨.int k v, by simp [Interp.constVal, hv, pure, StateT.pure, Except.pure], fun y hy => ?_⟩
      cases hy
      exact ⟨_, rfl, .inl rfl⟩
    · cases h
  | constant hv hb =>
    intro v m1 hc
    obtain ⟨rfl, rfl⟩ := constVal?_val hb hc
    refine .inl ⟨_, .succ ?_, rfl⟩
    simp only [evalRv]
    refine .const ?_
    simp [Interp.constVal, hv, act, pure, StateT.pure, Except.pure]
  | castNum hk hb _ ih => exact Rel.castNum_sim H hk hb ih
  | castCv hk hs hb hw _ ih => exact Rel.castCv_sim H hk hs hb hw ih
  | nonnull _ ih => exact Rel.nonnull_sim ih
  | castIx hk hr =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.ixThen H IH hr hg hL fun p q m1 hg1 hq => ?_
    rw [show C.act (castVal (withFuncs ctx F) _ q) = C.act (castVal ctx _ q) from rfl, castVal_ix hk hq]
    exact Sim.prim
  | var =>
    apply Sim.succ
    simp only [evalLv]
    exact Sim.prim
  | deref hr =>
    apply Sim.succ
    simp only [evalLv]
    exact Sim.rvThen H IH hr hg (fun h _ _ => h) fun p m1 hg1 => Sim.prim
  | derefDp hr =>
    apply Sim.succ
    simp only [evalLv]
    refine Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact Sim.prim) fun v m1 p m2 _ h hp => ?_
    rcases h with h | ⟨p', rfl, h⟩
    · exact .inl h
    · cases hp; exact .inr h
  | addrOfDl hr =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact Sim.pure rfl) fun p m1 v m2 _ h hp => ?_
    cases hp
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨p, rfl, h⟩
  | decayDl hr =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact Sim.pure rfl) fun p m1 v m2 _ h hp => ?_
    cases hp
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨p, rfl, h⟩
  | @ptrAddDp t a b j k i h0 hr =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.bind (IH.expr hr hg) (fun v w m1 hc hq => ?_) fun v m1 w m2 hc h hp => ?_
    · cases hq
      have hg1 := hg.mono (evalRv_ext H hc)
      refine Sim.primThen (grows_asPtr _) hg1 fun p m2 _ hg2 =>
        Sim.bind (E := fun _ _ => False) (Q := fun _ p q => q = p) (fun a m3 h => ?_)
          (fun p q m3 _ hq => by cases hq; exact Sim.prim) fun _ _ _ _ _ h => h.elim
      cases n with
      | zero => rw [evalRv] at h; cases h
      | succ n =>
        rw [evalRv] at h
        exact .inl ⟨a, .succ (by simp only [evalRv]; exact .const h), rfl⟩
    · rcases h with h | ⟨p, rfl, h⟩
      · exact .inl h
      · obtain ⟨p1, m3, h1, h2⟩ := bindM_ok hp
        have h1 := act_ok.1 h1
        cases h1
        obtain ⟨v2, m4, h3, h4⟩ := bindM_ok h2
        obtain ⟨rfl, rfl⟩ : v2 = .int k i ∧ m4 = m1 := by
          cases n with
          | zero => rw [evalRv] at h3; cases h3
          | succ n =>
            rw [evalRv] at h3
            have h3 := act_ok.1 h3
            unfold Interp.constVal at h3
            split at h3 <;> cases h3
            exact ⟨rfl, rfl⟩
        obtain ⟨rfl, p', rfl, h5⟩ := h.ptrAdd H.space ((evalRv_ext H hc).paged hg.paged) h0 (act_ok.1 h4)
        exact .inr ⟨p', rfl, h5⟩
  | @placeSet q q' t t' a b j hx hr =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.bind (IH.expr .var hg) (fun p p2 m1 hc hq => ?_) fun _ _ _ _ _ h _ => .inl h
    cases hq
    obtain ⟨-, rfl, hl⟩ := evalLv_var_ok hc
    refine Sim.bind (IH.expr hr hg) (fun v w m2 hc2 hq => by cases hq; exact Sim.prim) fun v m2 w m3 hc2 h hp => ?_
    rcases h with h | ⟨p', rfl, h⟩
    · exact .inl h
    · obtain ⟨id, h1, h2⟩ := (hg.mono (evalRv_ext H hc2)).env _ _ _ hx hl _ _ rfl
      exact .inr (PlDead.store H.space hl h h1 h2 (act_ok.1 hp))
  | commaPl hm h1 hu h2 =>
    rcases hm with rfl | rfl | rfl <;>
    · apply Sim.succ
      simp only [evalRv]
      refine Sim.bind (IH.expr h1 hg) (fun p q m1 hc hq => IH.expr h2 (hg.mono (evalRv_ext H hc)))
        fun v m1 g m2 hc h hp => ?_
      rcases h with h | h
      · exact hL h _ _
      · exact absurd hp (usesPl_ne H (by have := H.space; revert this; cases ctx.dm.sizeofPointer <;> simp) hu
          (hg.mono (evalRv_ext H hc)) h)
  | member hr =>
    apply Sim.succ
    simp only [evalLv]
    exact Sim.lvThen H IH hr hg (fun h _ _ => h) fun p m1 hg1 => Sim.prim
  | memberDl ho hj hr =>
    apply Sim.succ
    simp only [evalLv]
    refine Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => by cases hq; exact Sim.prim) fun p m1 p' m2 _ h hp => ?_
    rcases h with h | h
    · exact .inl h
    · refine .inr ?_
      have hp := act_ok.1 hp
      unfold memberPtr at hp
      rw [ho] at hp
      cases hp
      exact h.member H.space hj
  | nullPtr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.pure rfl
  | funcAddr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.prim
  | load hr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.dlThen H IH hr hg hL (fun p m1 hg1 => Sim.prim) fun p m1 r hg1 h hc =>
      h.load H.space H.sizes hg1.paged (act_ok.1 hc)
  | addrOf hr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.lvThen H IH hr hg hL fun p m1 hg1 => Sim.pure rfl
  | decay hr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.lvThen H IH hr hg hL fun p m1 hg1 => Sim.pure rfl
  | unop hr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.rvThen H IH hr hg hL fun v m1 hg1 => Sim.prim
  | lnot hr =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.bind (IH.expr hr hg) (fun p q m1 hc hq => Sim.acts fun v m2 h => ?_) fun _ _ _ _ _ h _ => h
    unfold lnotVal at h ⊢
    obtain ⟨t, m3, h1, h2⟩ := bind_ok h
    refine .inl ⟨v, ?_, rfl⟩
    show (do let (a, m1) ← truth q m1; _) = _
    rw [hq _ _ h1]; exact h2
  | binop h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.rvThen H IH h1 hg hL fun v m1 hg1 => Sim.primThen (grows_asIntOf _ _) hg1 fun x m2 _ hg2 =>
      Sim.rvThen H IH h2 hg2 hL fun w m3 hg3 => Sim.prim
  | cmp h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.rvThen H IH h1 hg hL fun v m1 hg1 => Sim.primThen (grows_asIntOf _ _) hg1 fun x m2 _ hg2 =>
      Sim.rvThen H IH h2 hg2 hL fun w m3 hg3 => Sim.prim
  | ptrCmp h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.rvThen H IH h1 hg hL fun v m1 hg1 => Sim.primThen (grows_asPtr _) hg1 fun x m2 _ hg2 =>
      Sim.rvThen H IH h2 hg2 hL fun w m3 hg3 => Sim.prim
  | ptrDiff h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.rvThen H IH h1 hg hL fun v m1 hg1 => Sim.primThen (grows_asPtr _) hg1 fun x m2 _ hg2 =>
      Sim.rvThen H IH h2 hg2 hL fun w m3 hg3 => Sim.prim
  | @ptrAdd t _ _ _ _ h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.rvThen H IH h1 hg hL fun v m1 hg1 => Sim.primThen (grows_asPtr _) hg1 fun x m2 _ hg2 =>
      Sim.ixThen H IH h2 hg2 hL fun p q m3 hg3 hq => ?_
    have : ptrAddVal (withFuncs ctx F) t x q = ptrAddVal ctx t x p := by
      unfold ptrAddVal; rw [asInt_ix hq]; rfl
    rw [this]
    exact Sim.prim
  | cast hr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.rvThen H IH hr hg hL fun v m1 hg1 => Sim.prim
  | logAnd h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.trThen H IH h1 hg hL fun t m1 hg1 => ?_
    cases t with
    | false => exact Sim.pure rfl
    | true =>
      refine Sim.bind (IH.expr h2 hg1) (fun p q m1 hc hq => Sim.acts fun v m2 h => ?_) fun _ _ _ _ _ h _ => h
      unfold truthVal at h ⊢
      obtain ⟨t, m3, h1, h2⟩ := bind_ok h
      refine .inl ⟨v, ?_, rfl⟩
      show (do let (a, m1) ← truth q m1; _) = _
      rw [hq _ _ h1]; exact h2
  | logOr h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.trThen H IH h1 hg hL fun t m1 hg1 => ?_
    cases t with
    | true => exact Sim.pure rfl
    | false =>
      refine Sim.bind (IH.expr h2 hg1) (fun p q m1 hc hq => Sim.acts fun v m2 h => ?_) fun _ _ _ _ _ h _ => h
      unfold truthVal at h ⊢
      obtain ⟨t, m3, h1, h2⟩ := bind_ok h
      refine .inl ⟨v, ?_, rfl⟩
      show (do let (a, m1) ← truth q m1; _) = _
      rw [hq _ _ h1]; exact h2
  | cond hm h1 h2 h3 =>
    rcases hm with rfl | rfl | rfl <;>
    · apply Sim.succ
      simp only [evalRv]
      refine Sim.trThen H IH h1 hg hL fun t m1 hg1 => ?_
      cases t with
      | true => exact IH.expr h2 hg1
      | false => exact IH.expr h3 hg1
  | comma hm h1 h2 =>
    rcases hm with rfl | rfl | rfl <;>
    · apply Sim.succ
      simp only [evalRv]
      exact Sim.rvThen H IH h1 hg hL fun t m1 hg1 => IH.expr h2 hg1
  | assign h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.dlThen H IH h1 hg hL (fun p m1 hg1 => Sim.rvThen H IH h2 hg1 hL fun v m2 hg2 => Sim.prim)
      fun p m1 r hg1 hd => bindM_ne (fun v m2 r hc h => ?_) r
    have he := evalRv_ext H hc
    exact storeThen_ne H (hd.mono he) (he.paged hg1.paged) (act_ok.1 h)
  | assignOp h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.dlThen H IH h1 hg hL (fun p m1 hg1 => Sim.rvThen H IH h2 hg1 hL fun v m2 hg2 =>
      Sim.primThen (grows_loadVal _ _ _) hg2 fun _ _ _ _ => Sim.prim)
      fun p m1 r hg1 hd => bindM_ne (fun v m2 r hc => bindM_ne (fun _ _ _ h => ?_) r) r
    have he := evalRv_ext H hc
    exact ((hd.mono he).load H.space H.sizes (he.paged hg1.paged) (act_ok.1 h)).elim
  | @ptrAssignAdd t post _ _ _ _ _ h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.dlThen H IH h1 hg hL (fun p m1 hg1 => Sim.ixThen H IH h2 hg1 hL fun v w m2 hg2 hq =>
      Sim.primThen (grows_loadPtr _ _ _) hg2 fun x m3 _ _ => ?_)
      fun p m1 r hg1 hd => bindM_ne (fun v m2 r hc => bindM_ne (fun _ _ _ h => ?_) r) r
    · have : ptrAssignAddVal (withFuncs ctx F) t post p x w = ptrAssignAddVal ctx t post p x v := by
        unfold ptrAssignAddVal; rw [asInt_ix hq]; rfl
      rw [this]
      exact Sim.prim
    · have he := evalRv_ext H hc
      have h := act_ok.1 h
      unfold loadPtr at h
      obtain ⟨_, _, h, -⟩ := bind_ok h
      exact ((hd.mono he).load H.space H.sizes (he.paged hg1.paged) h).elim
  | vload hr =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.lvThen H IH hr hg hL fun p m1 hg1 => Sim.prim
  | vstore h1 h2 =>
    apply Sim.succ
    simp only [evalRv]
    exact Sim.lvThen H IH h1 hg hL fun p m1 hg1 => Sim.rvThen H IH h2 hg1 hL fun v m2 hg2 => Sim.prim
  | call h1 h2 h3 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.rvThen H IH h1 hg hL fun v m1 hg1 =>
      Sim.bind (IH.args h2 h3 hg1) (fun p q m2 hc hq => ?_) fun _ _ _ _ _ h _ => h
    cases hq
    have hg2 := hg1.mono ((postAll H.sane n).args _ _ _ _ _ hc).1
    exact IH.call ⟨hg2.globals, hg2.globals, hg2.paged, hg2.ownG, hg2.ownG⟩
  | callPtr hs h1 h2 h3 =>
    apply Sim.succ
    simp only [evalRv]
    refine Sim.bind (checkedPtr_sim H hs (IH.expr h1 hg)) (fun v w m1 hc hq => ?_) fun v m1 r m2 hc he hd => ?_
    · cases hq
      have hg1 := hg.mono (evalRv_ext H hc)
      refine Sim.bind (IH.args h2 h3 hg1) (fun p q m2 hc hq => ?_) fun _ _ _ _ _ h _ => h
      cases hq
      have hg2 := hg1.mono ((postAll H.sane n).args _ _ _ _ _ hc).1
      exact IH.call ⟨hg2.globals, hg2.globals, hg2.paged, hg2.ownG, hg2.ownG⟩
    · rcases he with h | ⟨p, rfl, hp⟩
      · exact h
      · exfalso
        obtain ⟨vs, m3, h4, h5⟩ := bindM_ok hd
        have hg1 := hg.mono (evalRv_ext H hc)
        have hg2 := hg1.mono ((postAll H.sane n).args _ _ _ _ _ h4).1
        exact callFun_null hp hg2.paged _ h5

theorem rel_args (H : Setup loose G ctx F) {n : Nat} (IH : SimAll loose G ctx F n) {Γ : Scope} {env : C.Env} {m : Mem}
    {as bs : List Expr} (hl : as.length = bs.length)
    (hr : ∀ p ∈ as.zip bs, Rel loose ctx.dm ctx.tenv Γ .rv p.1 p.2) (hg : Good ctx G Γ env m) :
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m (evalArgs ctx env (n + 1) bs)
      fun f => evalArgs (withFuncs ctx F) env f as := by
  apply Sim.succ
  match as, bs with
  | [], [] => simp only [evalArgs]; exact Sim.pure rfl
  | a :: as, b :: bs =>
    simp only [evalArgs]
    refine Sim.rvThen H IH (hr (a, b) (by simp)) hg (fun h _ _ => h) fun v m1 hg1 =>
      Sim.bind (IH.args (by simpa using hl) (fun p hp => hr p (by simp [hp])) hg1)
        (fun p q m2 hc hq => ?_) fun _ _ _ _ _ h _ => h
    cases hq
    exact Sim.pure rfl
  | [], _ :: _ | _ :: _, [] => simp at hl

/-! ## Statements -/

theorem RelS.hasLabel {loose : Bool} {dm : DataModel} {T : TypeEnv} {Γ : Scope} {s' s : Stmt}
    (h : RelS loose dm T Γ s' s) : ∀ l, s'.hasLabel l = s.hasLabel l := by
  induction h <;> intro l <;> simp_all [Stmt.hasLabel]

theorem RelS.caseLabels {loose : Bool} {dm : DataModel} {T : TypeEnv} {Γ : Scope} {s' s : Stmt}
    (h : RelS loose dm T Γ s' s) : s'.caseLabels = s.caseLabels := by
  induction h <;> simp_all [Stmt.caseLabels]

theorem RelS.catches {loose : Bool} {dm : DataModel} {T : TypeEnv} {Γ : Scope} {s' s : Stmt}
    (h : RelS loose dm T Γ s' s) (l : Ident) : s'.catches l = s.catches l := by
  have := h.hasLabel (.named l)
  cases h <;> simp_all [Stmt.catches]

theorem switchTarget_rel {loose : Bool} {dm : DataModel} {T : TypeEnv} {Γ : Scope} {s' s : Stmt}
    (h : RelS loose dm T Γ s' s) (dm' : DataModel) (v : Value) : switchTarget dm' s' v = switchTarget dm' s v := by
  unfold switchTarget
  simp only [h.caseLabels, h.hasLabel]

theorem alloc_place {m m' : Mem} {s a : Nat} {init : List MemByte} {id : AllocId} {base : Nat} (hs : 0 < s)
    (h : allocObject s a init m = .ok ((id, base), m')) : m'.places[id]? = some (base, s) := by
  unfold allocObject at h
  obtain ⟨m0, m1, h1, h2⟩ := bind_ok h
  cases h1
  cases h3 : m.alloc .object s a false init with
  | none => rw [h3] at h2; cases h2
  | some r =>
    obtain ⟨m2, id2⟩ := r
    rw [h3] at h2
    cases h2
    unfold Mem.alloc at h3
    dsimp only at h3
    split at h3
    · cases h3
      simp [Mem.places, Nat.max_eq_left hs]
    · cases h3

/-- The objects that a block declares are in scope with their types
(§6.2.1p4). -/
theorem allocObjects_env (H : Setup loose G ctx F) : ∀ (ds : List (Ident × CType)) {Γ : Scope} {env env' : C.Env}
    {ids ids' : List AllocId} {m m1 : Mem}, EnvOk ctx Γ env m →
    (ds.foldlM (init := (env, ids)) fun (env, ids) (x, t) => do
      let (s, a) ← sizeAlignOf ctx t
      let (id, base) ← allocObject s a (freshBytes t s)
      return ((x, ⟨.alloc id, base⟩) :: env, id :: ids) : Act (C.Env × List AllocId)) m = .ok ((env', ids'), m1) →
    EnvOk ctx (Γ.push ds) env' m1
  | [], Γ, env, env', ids, ids', m, m1, h, hr => by cases hr; exact h
  | (x, t) :: ds, Γ, env, env', ids, ids', m, m1, h, hr => by
    rw [List.foldlM_cons] at hr
    obtain ⟨⟨env2, ids2⟩, m2, h1, h2⟩ := bind_ok hr
    dsimp only at h1
    obtain ⟨⟨s, a⟩, m3, h3, h4⟩ := bind_ok h1
    obtain ⟨h5, rfl⟩ := sizeAlignOf_ok h3
    obtain ⟨⟨id, base⟩, m4, h6, h7⟩ := bind_ok h4
    cases h7
    have he : Mem.Extends m3 m2 := (grows_allocObject s a (freshBytes t s)).ext _ _ _ h6
    have hp := alloc_place (H.sizes _ _ _ h5) h6
    have h8 : EnvOk ctx ((x, t) :: Γ) ((x, ⟨.alloc id, base⟩) :: env) m2 := by
      intro y u p hy hp'
      simp only [List.lookup] at hy hp'
      split at hy
      · rename_i hyx
        rw [hyx] at hp'
        cases hy; cases hp'
        intro z al hz
        rw [h5] at hz; cases hz
        exact ⟨id, rfl, hp⟩
      · rename_i hyx
        rw [hyx] at hp'
        exact (h y u p hy hp').mono he
    have := allocObjects_env H ds h8 h2
    simpa [Scope.push] using this

/-- One more object is an allocation of its own (§6.2.4p6). -/
theorem Own.cons {env : C.Env} {m m1 : Mem} (h : Own ctx env m) {s a : Nat} {bs : List MemByte} {id : AllocId} {base : Nat}
    (hs : 0 < s) (ha : allocObject s a bs m = .ok ((id, base), m1)) (x : Ident) :
    Own ctx ((x, ⟨.alloc id, base⟩) :: env) m1 := by
  have he : Mem.Extends m m1 := (grows_allocObject s a bs).ext _ _ _ ha
  have hid : id = m.places.length := by
    unfold allocObject at ha
    obtain ⟨m0, m2, h1, h2⟩ := bind_ok ha
    cases h1
    cases h3 : m.alloc .object s a false bs with
    | none => rw [h3] at h2; cases h2
    | some r =>
      obtain ⟨m3, id3⟩ := r
      rw [h3] at h2
      cases h2
      unfold Mem.alloc at h3
      dsimp only at h3
      split at h3
      · cases h3; simp [Mem.places]
      · cases h3
  have hnew : id < m1.places.length := (List.getElem?_eq_some_iff.1 (alloc_place hs ha)).1
  have hold : ∀ y p, (env.lookup y <|> ctx.globals.lookup y) = some p → p.prov ≠ .alloc id := fun y p hy e => by
    obtain ⟨id', h1, h2⟩ := h.low y p hy
    rw [h1] at e; cases e
    exact absurd h2 (by rw [hid]; exact Nat.lt_irrefl _)
  refine ⟨fun y p hy => ?_, fun p q hp hq => ?_⟩
  · simp only [List.lookup] at hy
    split at hy
    · cases hy; exact ⟨id, rfl, hnew⟩
    · exact (h.mono he).low y p hy
  · simp only [List.lookup] at hp hq
    split at hp
    · rename_i hpx
      cases hp
      split at hq
      · rename_i hqx
        exact absurd ((beq_iff_eq.1 hpx).trans (beq_iff_eq.1 hqx).symm) (by decide)
      · exact (hold _ q hq).symm
    · split at hq
      · cases hq; exact hold _ p hp
      · exact h.sep p q hp hq

/-- The elaborator's objects among those of a block. -/
theorem allocObjects_own (H : Setup loose G ctx F) : ∀ (ds : List (Ident × CType)) {env env' : C.Env}
    {ids ids' : List AllocId} {m m1 : Mem}, Own ctx env m →
    (ds.foldlM (init := (env, ids)) fun (env, ids) (x, t) => do
      let (s, a) ← sizeAlignOf ctx t
      let (id, base) ← allocObject s a (freshBytes t s)
      return ((x, ⟨.alloc id, base⟩) :: env, id :: ids) : Act (C.Env × List AllocId)) m = .ok ((env', ids'), m1) →
    Own ctx env' m1
  | [], env, env', ids, ids', m, m1, h, hr => by cases hr; exact h
  | (x, t) :: ds, env, env', ids, ids', m, m1, h, hr => by
    rw [List.foldlM_cons] at hr
    obtain ⟨⟨env2, ids2⟩, m2, h1, h2⟩ := bind_ok hr
    dsimp only at h1
    obtain ⟨⟨s, a⟩, m3, h3, h4⟩ := bind_ok h1
    obtain ⟨h5, rfl⟩ := sizeAlignOf_ok h3
    obtain ⟨⟨id, base⟩, m4, h6, h7⟩ := bind_ok h4
    cases h7
    exact allocObjects_own H ds (h.cons (H.sizes _ _ _ h5) h6 x) h2

theorem Good.push (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {m m1 : Mem} (hg : Good ctx G Γ env m)
    {ds : List (Ident × CType)} {r : C.Env × List AllocId}
    (h : allocObjects ctx env ds m = .ok (r, m1)) :
    Good ctx G (Γ.push ds) r.1 m1 := by
  have he := (grows_allocObjects ctx env ds).ext _ _ _ h
  have := hg.mono he
  obtain ⟨env', ids⟩ := r
  exact ⟨allocObjects_env H ds hg.env h, this.globals, this.paged, allocObjects_own H ds hg.own h, this.ownG⟩

theorem lookupFun_eq {ctx : Ctx Stmt} {p : Pointer} {id : AllocId} {f : FunDef} {a : Allocation} {m : Mem}
    (h1 : p.prov = .alloc id) (h2 : ctx.funcs.lookup id = some f) (h3 : m.allocs[id]? = some a)
    (h4 : (a.base == p.addr) = true) : lookupFun ctx p m = (pushFrame ctx f >>= fun _ => pure f) m := by
  unfold lookupFun
  rw [h1]
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure, h2, h3, h4,
    ↓reduceIte]

/-- What the program with checks enters when the other calls a function. -/
theorem enterFun_rel (H : Setup loose G ctx F) {m m1 : Mem} (hg : Good ctx G G [] m) {t : CType} {fv : Value}
    {vs : List Value} {r : FunDef × C.Env × List AllocId} (h : enterFun ctx t fv vs m = .ok (r, m1)) :
    ∃ f, enterFun (withFuncs ctx F) t fv vs m = .ok ((f, r.2.1, r.2.2), m1) ∧
      RelF loose ctx.dm ctx.tenv ctx.mainName G f r.1 ∧ Good ctx G (G.push r.1.params) r.2.1 m1 := by
  unfold enterFun at h
  obtain ⟨p, m2, h1, h2⟩ := bind_ok h
  obtain ⟨g, m3, h3, h4⟩ := bind_ok h2
  obtain ⟨r2, m4, h5, h6⟩ := bind_ok h4
  cases h6
  have hm2 : m2 = m := by unfold asPtr at h1; split at h1 <;> cases h1; rfl
  subst hm2
  have hg3 := hg.mono ((grows_lookupFun ctx p).ext _ _ _ h3)
  -- the function
  obtain ⟨f, h7, h8⟩ : ∃ f, lookupFun (withFuncs ctx F) p m2 = .ok (f, m3) ∧
      RelF loose ctx.dm ctx.tenv ctx.mainName G f g := by
    unfold lookupFun at h3
    cases hp : p.prov with
    | empty => rw [hp] at h3; cases h3
    | alloc id =>
      rw [hp] at h3
      obtain ⟨m5, m6, h9, h10⟩ := bind_ok h3
      cases h9
      rcases H.funs id with ⟨h11, -⟩ | ⟨f, g', h11, h12, h13⟩
      · simp only [h11] at h10; cases h10
      · simp only [h12] at h10
        cases ha : m2.allocs[id]? with
        | none => simp only [ha] at h10; cases h10
        | some a =>
          simp only [ha] at h10
          split at h10
          · rename_i hb
            obtain ⟨u, m7, h14, h15⟩ := bind_ok h10
            cases h15
            refine ⟨f, ?_, h13⟩
            rw [lookupFun_eq hp h11 ha hb]
            have h16 : pushFrame (withFuncs ctx F) f m2 = .ok (u, m3) := by
              have : pushFrame (withFuncs ctx F) f = pushFrame ctx g := by unfold pushFrame; rw [h13.1]
              rw [this]; exact h14
            show (do let (a, m1) ← pushFrame (withFuncs ctx F) f m2; _) = _
            rw [h16]; rfl
          · cases h10
  obtain ⟨h9, h10, h11, h12, h13⟩ := h8
  have h14 : bindParams (withFuncs ctx F) t f.type f.params vs = bindParams ctx t g.type g.params vs := by
    unfold Fun.type; rw [h10, h11]; rfl
  refine ⟨f, ?_, ⟨h9, h10, h11, h12, h13⟩, ?_⟩
  · unfold enterFun
    show (do let (a, m1) ← asPtr fv m2; _) = _
    rw [h1]
    show (do let (a, m1) ← lookupFun (withFuncs ctx F) p m2; _) = _
    rw [h7]
    show (do let (a, m1) ← bindParams (withFuncs ctx F) t f.type f.params vs m3; _) = _
    rw [h14, h5]; rfl
  · -- its parameters
    unfold bindParams at h5
    dsimp only at h5
    split at h5
    · obtain ⟨_, _, h, _⟩ := bind_ok h5; cases h
    · obtain ⟨r3, m5, h15, h16⟩ := bind_ok h5
      have h17 := hg3.push H h15
      obtain ⟨env, ids⟩ := r3
      have : Grows (do
          for ((x, t), v) in g.params.zip vs do
            match env.lookup x with
            | some p => storeVal ctx t p v
            | none => stuck "parameter"
          return (env, ids) : Act (C.Env × List AllocId)) := by
        repeat' (first | apply grows_forIn | grows_step)
      have h18 := this.ext _ _ _ h16
      have h19 : r2 = (env, ids) := by
        obtain ⟨_, _, _, h⟩ := bind_ok h16; cases h; rfl
      subst h19
      exact h17.mono h18

theorem rel_call (H : Setup loose G ctx F) {n : Nat} (IH : SimAll loose G ctx F n) {m : Mem} (hg : Good ctx G G [] m)
    {t : CType} {fv : Value} {vs : List Value} :
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m (callFun ctx (n + 1) t fv vs)
      fun f => callFun (withFuncs ctx F) f t fv vs := by
  apply Sim.succ
  simp only [callFun]
  refine Sim.bind (E := fun _ _ => False)
    (Q := fun m1 r r' => r'.2 = r.2 ∧ RelF loose ctx.dm ctx.tenv ctx.mainName G r'.1 r.1 ∧
      Good ctx G (G.push r.1.params) r.2.1 m1)
    (Sim.acts fun r m1 h => ?_) (fun r r' m1 hc h => ?_) fun _ _ _ _ _ h => h.elim
  · obtain ⟨f, h1, h2, h3⟩ := enterFun_rel H hg h
    exact .inl ⟨_, h1, rfl, h2, h3⟩
  · obtain ⟨f, env, ids⟩ := r'
    obtain ⟨g, env', ids'⟩ := r
    obtain ⟨h1, ⟨h2, h3, h4, h5, h6⟩, h7⟩ := h
    cases h1
    refine Sim.bind (IH.stmt h6 h7) (fun o o' m2 _ e => ?_) fun _ _ _ _ _ h _ => h
    cases e
    dsimp only at h2 h3
    have : leaveFun (withFuncs ctx F) f ids o = leaveFun ctx g ids o := by
      unfold leaveFun popFrame; simp only [h2, h3]
    show Sim _ _ _ _ fun _ => C.act (leaveFun (withFuncs ctx F) f ids o)
    rw [this]
    exact Sim.prim

/-- What follows an outcome: a jump that the statement catches runs it
again (§6.8.6.1). -/
theorem rel_after {n : Nat} (IH : SimAll loose G ctx F n) {Γ : Scope} {s' s : Stmt}
    (hr : RelS loose ctx.dm ctx.tenv Γ s' s) {env : C.Env} {m : Mem} (hg : Good ctx G Γ env m) (o : Outcome) :
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m
      (match o with
        | .goto l => if s.catches l then execStmt ctx env n s (some (.named l)) else pure o
        | o => pure o)
      fun f => match o with
        | .goto l => if s'.catches l then execStmt (withFuncs ctx F) env f s' (some (.named l)) else pure o
        | o => pure o := by
  cases o with
  | goto l =>
    dsimp only
    rw [hr.catches l]
    split
    · exact IH.stmt hr hg
    · exact Sim.pure rfl
  | _ => exact Sim.pure rfl

/-- The simulation of the parts of a statement: the outcome is the same, and
what holds in its scope still holds. -/
abbrev SimS (loose : Bool) (G : Scope) (ctx : Ctx Stmt) (Γ : Scope) (env : C.Env) (m : Mem) (c : M Outcome)
    (K : Nat → M Outcome) : Prop :=
  Sim (fun _ _ => loose = true) (fun m1 p q => q = p ∧ Good ctx G Γ env m1) m c K

theorem SimS.st {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Stmt}
    {env : C.Env} {m : Mem} {tgt : Option Label} (hr : RelS loose ctx.dm ctx.tenv Γ a b) (hg : Good ctx G Γ env m) :
    SimS loose G ctx Γ env m (execStmt ctx env n b tgt) fun f => execStmt (withFuncs ctx F) env f a tgt :=
  (IH.stmt hr hg).mono (fun _ _ _ h => h) fun _ _ _ hc h =>
    ⟨h, hg.mono ((postAll H.sane n).stmt _ _ _ _ _ _ hc).1⟩

/-- A statement, and then the rest. -/
theorem SimS.stThen {n : Nat} (H : Setup loose G ctx F) (IH : SimAll loose G ctx F n) {Γ : Scope} {a b : Stmt}
    {env : C.Env} {m : Mem} {tgt : Option Label} (hr : RelS loose ctx.dm ctx.tenv Γ a b) (hg : Good ctx G Γ env m)
    {d : Outcome → M Outcome} {K : Nat → Outcome → M Outcome}
    (hd : ∀ o m1, Good ctx G Γ env m1 → SimS loose G ctx Γ env m1 (d o) fun f => K f o) :
    SimS loose G ctx Γ env m (execStmt ctx env n b tgt >>= d)
      fun f => execStmt (withFuncs ctx F) env f a tgt >>= K f :=
  Sim.bind (SimS.st H IH hr hg) (fun p q m1 _ hq => by obtain ⟨rfl, hg1⟩ := hq; exact hd _ m1 hg1)
    fun _ _ _ _ _ h _ => h

/-- A primitive action that fails. -/
theorem SimS.stuck {Γ : Scope} {env : C.Env} {m : Mem} {s : String} {K : Nat → M Outcome} :
    SimS loose G ctx Γ env m (C.act (Interp.stuck s)) K := by
  intro a m1 h; cases h

theorem rel_stmt (H : Setup loose G ctx F) {n : Nat} (IH : SimAll loose G ctx F n) {Γ : Scope} {s' s : Stmt}
    {tgt : Option Label} {env : C.Env} {m : Mem} (hr : RelS loose ctx.dm ctx.tenv Γ s' s) (hg : Good ctx G Γ env m) :
    Sim (fun _ _ => loose = true) (fun _ p q => q = p) m (execStmt ctx env (n + 1) s tgt)
      fun f => execStmt (withFuncs ctx F) env f s' tgt := by
  apply Sim.succ
  have hrs := hr
  have hE : loose = true → ∀ (_ : Mem) (_ : Outcome), loose = true := fun h _ _ => h
  simp only [execStmt.eq_def _ _ (_ + 1)]
  refine Sim.bind (E := fun _ _ => loose = true) (Q := fun m1 p q => q = p ∧ Good ctx G Γ env m1) ?_
    (fun o o' m1 hc e => by obtain ⟨rfl, hg1⟩ := e; exact rel_after IH hrs hg1 _) fun _ _ _ _ _ h _ => h
  cases hr with
  | skip => cases tgt <;> first | exact Sim.pure ⟨rfl, hg⟩ | exact SimS.stuck
  | brk => cases tgt <;> first | exact Sim.pure ⟨rfl, hg⟩ | exact SimS.stuck
  | cont => cases tgt <;> first | exact Sim.pure ⟨rfl, hg⟩ | exact SimS.stuck
  | goto => cases tgt <;> first | exact Sim.pure ⟨rfl, hg⟩ | exact SimS.stuck
  | expr he =>
    cases tgt with
    | some l => exact SimS.stuck
    | none => exact Sim.rvThen H IH he hg hE fun _ _ hg1 => Sim.pure ⟨rfl, hg1⟩
  | uninit =>
    cases tgt with
    | some l => exact SimS.stuck
    | none => exact Sim.primThen (grows_uninitVar _ _ _ _) hg fun _ _ _ hg1 => Sim.pure ⟨rfl, hg1⟩
  | @«return» _ e f he =>
    cases tgt with
    | some l => cases e <;> cases f <;> exact SimS.stuck
    | none =>
      match e, f, he with
      | none, none, _ => exact Sim.pure ⟨rfl, hg⟩
      | some e, some f, he => exact Sim.rvThen H IH he hg hE fun _ _ hg1 => Sim.pure ⟨rfl, hg1⟩
  | @seq _ a b c d h1 h2 =>
    cases tgt with
    | none =>
      refine SimS.stThen H IH h1 hg fun o m1 hg1 => ?_
      cases o <;> first | exact Sim.pure ⟨rfl, hg1⟩ | exact SimS.st H IH h2 hg1
    | some l =>
      dsimp only
      rw [h1.hasLabel l]
      split
      · refine SimS.stThen H IH h1 hg fun o m1 hg1 => ?_
        cases o <;> first | exact Sim.pure ⟨rfl, hg1⟩ | exact SimS.st H IH h2 hg1
      · exact SimS.st H IH h2 hg
  | ite he h1 h2 =>
    cases tgt with
    | none =>
      refine Sim.trThen H IH he hg hE fun t m1 hg1 => ?_
      cases t with
      | true => exact SimS.st H IH h1 hg1
      | false => exact SimS.st H IH h2 hg1
    | some l =>
      dsimp only
      rw [h1.hasLabel l]
      split
      · exact SimS.st H IH h1 hg
      · exact SimS.st H IH h2 hg
  | «while» he h1 =>
    cases tgt with
    | none =>
      refine Sim.trThen H IH he hg hE fun t m1 hg1 => ?_
      cases t with
      | false => exact Sim.pure ⟨rfl, hg1⟩
      | true =>
        refine SimS.stThen H IH h1 hg1 fun o m2 hg2 => ?_
        cases o <;> first | exact Sim.pure ⟨rfl, hg2⟩ | exact SimS.st H IH hrs hg2
    | some l =>
      refine SimS.stThen H IH h1 hg fun o m2 hg2 => ?_
      cases o <;> first | exact Sim.pure ⟨rfl, hg2⟩ | exact SimS.st H IH hrs hg2
  | doWhile he h1 =>
    have h3 : ∀ {m1}, Good ctx G Γ env m1 → SimS loose G ctx Γ env m1 _ _ := fun hg1 =>
      Sim.trThen H IH he hg1 hE (d := fun t => if t then execStmt ctx env n _ none else pure .normal)
        (K := fun f t => if t then execStmt (withFuncs ctx F) env f _ none else pure .normal) fun t m2 hg2 => by
          cases t with
          | true => exact SimS.st H IH hrs hg2
          | false => exact Sim.pure ⟨rfl, hg2⟩
    refine SimS.stThen H IH h1 hg fun o m1 hg1 => ?_
    cases o <;> first | exact Sim.pure ⟨rfl, hg1⟩ | exact h3 hg1
  | @«for» _ e f g' g a b he hs h1 =>
    -- the step, and the loop again
    have hb : ∀ {d : M Outcome} {K : Nat → M Outcome},
        (∀ {m1}, Good ctx G Γ env m1 → SimS loose G ctx Γ env m1 d K) → ∀ (o : Outcome) (m1 : Mem),
        Good ctx G Γ env m1 → SimS loose G ctx Γ env m1
          (match o with | .normal | .cont => d | .brk => pure .normal | o => pure o)
          fun k => match o with | .normal | .cont => K k | .brk => pure .normal | o => pure o := by
      intro d K h o m1 hg1
      cases o <;> first | exact Sim.pure ⟨rfl, hg1⟩ | exact h hg1
    have h0 : ∀ {m1}, Good ctx G Γ env m1 → SimS loose G ctx Γ env m1 (execStmt ctx env n (.for f g b) none)
        fun k => execStmt (withFuncs ctx F) env k (.for e g' a) none := fun hg1 => SimS.st H IH hrs hg1
    cases g' with
    | none =>
      cases g with
      | some _ => exact hs.elim
      | none =>
        match e, f, he with
        | none, none, _ => exact SimS.stThen H IH h1 hg fun o m1 hg1 => hb h0 o m1 hg1
        | some e, some f, he =>
          cases tgt with
          | some l => exact SimS.stThen H IH h1 hg fun o m1 hg1 => hb h0 o m1 hg1
          | none =>
            refine Sim.trThen H IH he hg hE fun t m1 hg1 => ?_
            cases t with
            | false => exact Sim.pure ⟨rfl, hg1⟩
            | true => exact SimS.stThen H IH h1 hg1 fun o m2 hg2 => hb h0 o m2 hg2
    | some st' =>
      cases g with
      | none => exact hs.elim
      | some st =>
        have h4 : ∀ {m1}, Good ctx G Γ env m1 → SimS loose G ctx Γ env m1
            (evalRv ctx env n st >>= fun _ => execStmt ctx env n (.for f (some st) b) none)
            fun k => evalRv (withFuncs ctx F) env k st' >>= fun _ =>
              execStmt (withFuncs ctx F) env k (.for e (some st') a) none := fun hg1 =>
          Sim.rvThen H IH hs hg1 hE fun _ _ hg2 => h0 hg2
        match e, f, he with
        | none, none, _ => exact SimS.stThen H IH h1 hg fun o m1 hg1 => hb h4 o m1 hg1
        | some e, some f, he =>
          cases tgt with
          | some l => exact SimS.stThen H IH h1 hg fun o m1 hg1 => hb h4 o m1 hg1
          | none =>
            refine Sim.trThen H IH he hg hE fun t m1 hg1 => ?_
            cases t with
            | false => exact Sim.pure ⟨rfl, hg1⟩
            | true => exact SimS.stThen H IH h1 hg1 fun o m2 hg2 => hb h4 o m2 hg2
  | @block _ ds a b h1 =>
    refine Sim.bind (E := fun _ _ => False) (Q := fun m1 r r' => r' = r ∧ allocObjects ctx env ds m = .ok (r, m1))
      (Sim.act fun r m1 h => ⟨rfl, h⟩) (fun r r' m1 _ h => ?_) fun _ _ _ _ _ h => h.elim
    obtain ⟨rfl, h⟩ := h
    have hg1 := hg.push H h
    have hg1' := hg.mono ((grows_allocObjects ctx env ds).ext _ _ _ h)
    refine Sim.bind (E := fun _ _ => loose = true) (Q := fun m2 p q => q = p ∧ Mem.Extends m1 m2)
      ((IH.stmt h1 hg1).mono (fun _ _ _ h => h) fun _ _ _ hc h =>
        ⟨h, ((postAll H.sane n).stmt _ _ _ _ _ _ hc).1⟩) (fun o o' m2 _ h => ?_) fun _ _ _ _ _ h _ => h
    obtain ⟨rfl, he⟩ := h
    exact Sim.primThen (grows_killAll _) (hg1'.mono he) fun _ m3 _ hg3 => Sim.pure ⟨rfl, hg3⟩
  | @labeled _ l a b h1 =>
    cases tgt with
    | none => exact SimS.st H IH h1 hg
    | some l' => exact SimS.st H IH h1 hg
  | @switch _ k e f a b he h1 =>
    have h3 : ∀ {m1} (o : Outcome), Good ctx G Γ env m1 → SimS loose G ctx Γ env m1
        (match o with | .brk => pure .normal | o => pure o) fun _ => match o with | .brk => pure .normal | o => pure o := by
      intro m1 o hg1; cases o <;> exact Sim.pure ⟨rfl, hg1⟩
    cases tgt with
    | some l => exact SimS.stThen H IH h1 hg fun o m1 hg1 => h3 o hg1
    | none =>
      refine Sim.rvThen H IH he hg hE fun v m1 hg1 => ?_
      rw [switchTarget_rel h1]
      refine Sim.primThen (grows_switchTarget _ _ _) hg1 fun t m2 _ hg2 => ?_
      cases t with
      | none => exact Sim.pure ⟨rfl, hg2⟩
      | some l => exact SimS.stThen H IH h1 hg2 fun o m3 hg3 => h3 o hg3

/-- **The program with checks does what the program without them does, or a
check fires** (§5.1.2.3). -/
theorem simAll (H : Setup loose G ctx F) : ∀ n, SimAll loose G ctx F n
  | 0 => by
    refine ⟨fun {Γ mode a b env m} _ _ => ?_, fun _ _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
    · cases mode <;> simp only [SimE, evalLv, evalRv] <;> exact Sim.void _
    · rw [evalArgs]; exact Sim.void _
    · rw [callFun]; exact Sim.void _
    · rw [execStmt]; exact Sim.void _
  | n + 1 =>
    have IH := simAll H n
    ⟨fun hr hg => rel_expr H IH hg hr, fun hl hr hg => rel_args H IH hl hr hg, fun hg => rel_call H IH hg,
      fun hr hg => rel_stmt H IH hr hg⟩

end

end safecc.Front.Guard
