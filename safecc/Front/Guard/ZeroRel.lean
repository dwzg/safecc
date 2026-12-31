-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.Front.Guard.Sim

/-!
# A run in which unassigned bytes are zero

Two runs of the same primitive actions, from memories that differ only in this: some
bytes that are unassigned in the first are 0 in the second. What the first run gives,
the second gives too, with the same number, pointer or event (`Ref`), since to compute with an
unassigned byte is undefined in the semantics (stricter than C17, where the value is
unspecified, §3.19.2, §6.2.6.1p5): it can only be copied, by a character type or as a part of a structure.
-/

namespace safecc.Front.Guard.Zero

open safecc.C safecc.C.Interp

/-! ## Lists of related things -/

inductive Rs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rs R [] []
  | cons {a b as bs} : R a b → Rs R as bs → Rs R (a :: as) (b :: bs)

section

variable {α β : Type} {R : α → β → Prop}

theorem Rs.length {as : List α} {bs : List β} (h : Rs R as bs) : bs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Rs.get {as : List α} {bs : List β} (h : Rs R as bs) : ∀ (i : Nat) a, as[i]? = some a →
    ∃ b, bs[i]? = some b ∧ R a b := by
  induction h with
  | nil => intro i a h; simp at h
  | cons h1 _ ih =>
    intro i a h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, h1⟩
    | succ i => exact ih i a (by simpa using h)

theorem Rs.gone {as : List α} {bs : List β} (h : Rs R as bs) {i : Nat} (hi : as[i]? = none) : bs[i]? = none := by
  rw [List.getElem?_eq_none_iff] at hi ⊢; rw [h.length]; exact hi

theorem Rs.append {as as' : List α} {bs bs' : List β} (h : Rs R as bs) (h' : Rs R as' bs') :
    Rs R (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem Rs.take {as : List α} {bs : List β} (h : Rs R as bs) : ∀ n, Rs R (as.take n) (bs.take n) := by
  induction h with
  | nil => intro n; simp; exact .nil
  | cons h1 _ ih => intro n; cases n with
    | zero => exact .nil
    | succ n => exact .cons h1 (ih n)

theorem Rs.drop {as : List α} {bs : List β} (h : Rs R as bs) : ∀ n, Rs R (as.drop n) (bs.drop n) := by
  induction h with
  | nil => intro n; simp; exact .nil
  | cons h1 h2 ih => intro n; cases n with
    | zero => exact .cons h1 h2
    | succ n => exact ih n

theorem Rs.refl {R : α → α → Prop} (hr : ∀ a, R a a) : ∀ as : List α, Rs R as as
  | [] => .nil
  | a :: as => .cons (hr a) (Rs.refl hr as)

theorem Rs.set {as : List α} {bs : List β} (h : Rs R as bs) {a : α} {b : β} (hab : R a b) :
    ∀ i, Rs R (as.set i a) (bs.set i b) := by
  induction h with
  | nil => intro i; exact .nil
  | cons h1 h2 ih => intro i; cases i with
    | zero => exact .cons hab h2
    | succ i => exact .cons h1 (ih i)

theorem Rs.modify {as : List α} {bs : List β} (h : Rs R as bs) {f : α → α} {g : β → β}
    (hf : ∀ a b, R a b → R (f a) (g b)) : ∀ i, Rs R (as.modify i f) (bs.modify i g) := by
  induction h with
  | nil => intro i; cases i <;> exact .nil
  | cons h1 h2 ih => intro i; cases i with
    | zero => exact .cons (hf _ _ h1) h2
    | succ i => exact .cons h1 (ih i)

theorem Rs.of_get : ∀ {as : List α} {bs : List β}, bs.length = as.length →
    (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → R a b) → Rs R as bs
  | [], [], _, _ => .nil
  | a :: as, b :: bs, hl, h => .cons (h 0 a b rfl rfl) (.of_get (by simpa using hl) fun i x y hx hy =>
      h (i + 1) x y (by simpa using hx) (by simpa using hy))
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

end

/-! ## Bytes, values and memories -/

/-- A byte of the first run and of the second: the same, or unassigned in the first and 0 in the
second. -/
def YR (b c : MemByte) : Prop := c = b ∨ (b = .uninit ∨ b = .indet) ∧ c = .byte 0 .empty

theorem YR.refl (b : MemByte) : YR b b := .inl rfl

abbrev BsR : List MemByte → List MemByte → Prop := Rs YR

/-- An allocation in the two runs: only the bytes differ. All of it lies below `X`. -/
structure AR (X : Nat) (a b : Allocation) : Prop where
  eq : b = { a with bytes := b.bytes }
  bytes : BsR a.bytes b.bytes
  wf : a.bytes.length = a.size
  lt : a.base + a.size < X

/-- The memories of the two runs. -/
structure MR (X : Nat) (m m' : Mem) : Prop where
  eq : m' = { m with allocs := m'.allocs }
  allocs : Rs (AR X) m.allocs m'.allocs
  limit : m.limit ≤ X

/-- A value in the two runs: the same; or a character read from an unassigned byte, and 0; or a
structure, byte by byte. -/
inductive VR : Value → Value → Prop
  | refl (v : Value) : VR v v
  | indet {k : IntKind} (x : Int) (hk : k.isChar = true) : VR (.byte k x .indet) (.int k 0)
  | agg {bs cs : List MemByte} : BsR bs cs → VR (.agg bs) (.agg cs)

/-- How a statement completes in the two runs. -/
inductive OR : Outcome → Outcome → Prop
  | refl (o : Outcome) : OR o o
  | ret {v w : Value} : VR v w → OR (.ret (some v)) (.ret (some w))

/-! ## Actions -/

/-- What `x` gives in the first run, `y` gives in the second, with values that `Q` relates. -/
structure Ref {α β : Type} (X : Nat) (Q : α → β → Prop) (x : Act α) (y : Act β) : Prop where
  run : ∀ m m' a m1, MR X m m' → x m = .ok (a, m1) → ∃ b m1', y m' = .ok (b, m1') ∧ MR X m1 m1' ∧ Q a b

section

variable {X : Nat} {α β γ δ : Type} {Q : α → β → Prop} {P : γ → δ → Prop}

theorem Ref.pure {a : α} {b : β} (h : Q a b) : Ref X Q (pure a) (pure b) :=
  ⟨fun _ m' _ _ hm hx => by cases hx; exact ⟨b, m', rfl, hm, h⟩⟩

theorem Ref.throw {y : Act β} (f : Fault) : Ref X Q (throw f : Act α) y := ⟨fun _ _ _ _ _ hx => by cases hx⟩

theorem Ref.stuck {y : Act β} (s : String) : Ref X Q (Interp.stuck s : Act α) y := .throw _

theorem Ref.bind {x : Act α} {y : Act β} {f : α → Act γ} {g : β → Act δ} (h : Ref X Q x y)
    (hf : ∀ a b, Q a b → Ref X P (f a) (g b)) : Ref X P (x >>= f) (y >>= g) := by
  constructor
  intro m m' c m2 hm hx
  obtain ⟨a, m1, h1, h2⟩ := bind_ok hx
  obtain ⟨b, m1', h3, h4, h5⟩ := h.run m m' a m1 hm h1
  obtain ⟨d, m2', h6, h7, h8⟩ := (hf a b h5).run m1 m1' c m2 h4 h2
  refine ⟨d, m2', ?_, h7, h8⟩
  show (do let (a, m1) ← y m'; g a m1) = _
  rw [h3]; exact h6

theorem Ref.throwBind {f : Fault} {g : α → Act γ} {y : Act δ} : Ref X P ((MonadExcept.throw f : Act α) >>= g) y :=
  ⟨fun _ _ _ _ _ hx => by cases hx⟩

theorem Ref.mono {Q' : α → β → Prop} {x : Act α} {y : Act β} (h : Ref X Q x y) (hq : ∀ a b, Q a b → Q' a b) :
    Ref X Q' x y := ⟨fun m m' a m1 hm hx => by
  obtain ⟨b, m1', h1, h2, h3⟩ := h.run m m' a m1 hm hx; exact ⟨b, m1', h1, h2, hq _ _ h3⟩⟩

theorem Ref.ite {c : Prop} [Decidable c] {x x' : Act α} {y y' : Act β} (h : c → Ref X Q x y) (h' : ¬c → Ref X Q x' y') :
    Ref X Q (if c then x else x') (if c then y else y') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact h' hc

theorem Ref.get : Ref X (MR X) (MonadState.get : Act Mem) MonadState.get :=
  ⟨fun _ m' _ _ hm hx => by cases hx; exact ⟨m', m', rfl, hm, hm⟩⟩

theorem Ref.set {m m' : Mem} (h : MR X m m') : Ref X (fun _ _ => True) (MonadState.set m : Act Unit) (MonadState.set m') :=
  ⟨fun _ _ _ _ _ hx => by cases hx; exact ⟨(), m', rfl, h, trivial⟩⟩

theorem Ref.modify {f g : Mem → Mem} (h : ∀ m m', MR X m m' → MR X (f m) (g m')) :
    Ref X (fun _ _ => True) (_root_.modify f : Act Unit) (_root_.modify g) :=
  ⟨fun _ m' _ _ hm hx => by cases hx; exact ⟨(), g m', rfl, h _ _ hm, trivial⟩⟩

theorem Ref.liftUB {x : Except UB α} {y : Except UB β} (h : ∀ a, x = .ok a → ∃ b, y = .ok b ∧ Q a b) :
    Ref X Q (Interp.liftUB x) (Interp.liftUB y) := by
  constructor
  intro m m' a m1 hm hx
  obtain ⟨h1, rfl⟩ := liftUB_ok hx
  obtain ⟨b, h2, h3⟩ := h a h1
  exact ⟨b, m', by rw [h2]; rfl, hm, h3⟩

theorem Ref.liftSame {x : Except UB α} : Ref X Eq (Interp.liftUB x) (Interp.liftUB x) :=
  .liftUB fun a h => ⟨a, h, rfl⟩

end

/-- An action that looks at no memory is the same in both runs. -/
macro "same" : tactic => `(tactic| repeat' (first
  | exact Ref.pure rfl | exact Ref.throw _ | exact Ref.stuck _ | exact Ref.liftSame | split))

/-! ## The memory -/

section

variable {X : Nat} {m m' : Mem}

theorem MR.get (h : MR X m m') {i : AllocId} {a : Allocation} (ha : m.allocs[i]? = some a) :
    ∃ cs, m'.allocs[i]? = some { a with bytes := cs } ∧ AR X a { a with bytes := cs } := by
  obtain ⟨b, h1, h2⟩ := h.allocs.get i a ha
  exact ⟨b.bytes, by rw [h1, ← h2.eq], by rw [← h2.eq]; exact h2⟩

theorem MR.gone (h : MR X m m') {i : AllocId} (ha : m.allocs[i]? = none) : m'.allocs[i]? = none := h.allocs.gone ha

theorem MR.events (h : MR X m m') : m'.events = m.events := by rw [h.eq]
theorem MR.frames (h : MR X m m') : m'.frames = m.frames := by rw [h.eq]
theorem MR.lim (h : MR X m m') : m'.limit = m.limit := by rw [h.eq]
theorem MR.place (h : MR X m m') : m'.place = m.place := by rw [h.eq]
theorem MR.floor (h : MR X m m') : m'.floor = m.floor := by rw [h.eq]

theorem slots_eq {as bs : List Allocation} (h : Rs (AR X) as bs) : bs.map Allocation.slot = as.map Allocation.slot := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp only [List.map_cons, ih]; rw [h1.eq]; rfl

theorem MR.slots (h : MR X m m') : m'.slots = m.slots := slots_eq h.allocs

theorem MR.check (h : MR X m m') (p : Pointer) (n al : Nat) : m'.check p n al = m.check p n al := by
  unfold Mem.check
  cases p.prov with
  | empty => rfl
  | alloc id =>
    cases ha : m.allocs[id]? with
    | none => simp only [h.gone ha, ha]
    | some a => obtain ⟨cs, h1, -⟩ := h.get ha; simp only [h1, ha]

theorem MR.objectOf (h : MR X m m') {p : Pointer} {i : AllocId} {a : Allocation} (ho : m.objectOf p = .ok (i, a)) :
    ∃ cs, m'.objectOf p = .ok (i, { a with bytes := cs }) := by
  unfold Mem.objectOf at ho ⊢
  cases hp : p.prov with
  | empty => rw [hp] at ho; cases ho
  | alloc id =>
    rw [hp] at ho
    dsimp only at ho ⊢
    cases ha : m.allocs[id]? with
    | none => rw [ha] at ho; cases ho
    | some b =>
      obtain ⟨cs, h1, -⟩ := h.get ha
      rw [ha] at ho; rw [h1]
      dsimp only at ho ⊢
      split at ho
      · cases ho
      · rename_i h2
        rw [ite_eq_right h2]
        split at ho
        · cases ho
        · rename_i h3; rw [ite_eq_right h3]; cases ho; exact ⟨cs, rfl⟩

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem MR.ptrAdd (h : MR X m m') {p r : Pointer} {n : Int} {s : Nat} (hp : m.ptrAdd p n s = .ok r) :
    m'.ptrAdd p n s = .ok r := by
  unfold Mem.ptrAdd at hp ⊢
  obtain ⟨⟨i, a⟩, h1, h2⟩ := ok_bind hp
  obtain ⟨cs, h3⟩ := h.objectOf h1
  rw [h3]; exact h2

theorem MR.ptrDiff (h : MR X m m') {p q : Pointer} {s : Nat} {d : Int} (hp : m.ptrDiff p q s = .ok d) :
    m'.ptrDiff p q s = .ok d := by
  unfold Mem.ptrDiff at hp ⊢
  obtain ⟨⟨i, a⟩, h1, h2⟩ := ok_bind hp
  obtain ⟨⟨j, b⟩, h3, h4⟩ := ok_bind h2
  obtain ⟨cs, h5⟩ := h.objectOf h1
  obtain ⟨ds, h6⟩ := h.objectOf h3
  rw [h5]; show (m'.objectOf q >>= _) = _
  rw [h6]; exact h4

theorem MR.ptrRel (h : MR X m m') {p q : Pointer} {d : Nat × Nat} (hp : m.ptrRel p q = .ok d) :
    m'.ptrRel p q = .ok d := by
  unfold Mem.ptrRel at hp ⊢
  obtain ⟨⟨i, a⟩, h1, h2⟩ := ok_bind hp
  obtain ⟨⟨j, b⟩, h3, h4⟩ := ok_bind h2
  obtain ⟨cs, h5⟩ := h.objectOf h1
  obtain ⟨ds, h6⟩ := h.objectOf h3
  rw [h5]; show (m'.objectOf q >>= _) = _
  rw [h6]; exact h4

theorem MR.regions (h : MR X m m') : m'.regions = m.regions := by
  have := congrArg Mem.regions h.eq
  exact this

theorem MR.move (h : MR X m m') {w : Nat} {p r : Pointer} {n : Int} {s : Nat} (hp : m.move w p n s = .ok r) :
    m'.move w p n s = .ok r := by
  unfold Mem.move at hp ⊢
  rw [h.regions]
  split
  · rename_i hb; rw [ite_eq_left hb] at hp; exact hp
  · rename_i hb; rw [ite_eq_right hb] at hp; exact h.ptrAdd hp

theorem MR.dist (h : MR X m m') {p q : Pointer} {s : Nat} {d : Int} (hp : m.dist p q s = .ok d) : m'.dist p q s = .ok d := by
  unfold Mem.dist at hp ⊢
  dsimp only at hp ⊢
  rw [h.regions]
  split
  · rename_i hb; rw [ite_eq_left hb] at hp; exact hp
  · rename_i hb; rw [ite_eq_right hb] at hp; exact h.ptrDiff hp

theorem MR.order (h : MR X m m') {p q : Pointer} {d : Nat × Nat} (hp : m.order p q = .ok d) : m'.order p q = .ok d := by
  unfold Mem.order at hp ⊢
  rw [h.regions]
  split
  · rename_i hb; rw [ite_eq_left hb] at hp; exact hp
  · rename_i hb; rw [ite_eq_right hb] at hp; exact h.ptrRel hp

theorem MR.ptrEq (h : MR X m m') (p q : Pointer) : m'.ptrEq p q = m.ptrEq p q := by
  have : ∀ r : Pointer, (match r.prov with
      | .empty => Except.ok ()
      | .alloc id => match m'.allocs[id]? with
        | some a => if a.live then .ok () else .error UB.deadObject
        | none => .ok ()) = (match r.prov with
      | .empty => Except.ok ()
      | .alloc id => match m.allocs[id]? with
        | some a => if a.live then .ok () else .error UB.deadObject
        | none => .ok ()) := by
    intro r
    cases r.prov with
    | empty => rfl
    | alloc id =>
      cases ha : m.allocs[id]? with
      | none => simp only [h.gone ha, ha]
      | some a => obtain ⟨cs, h1, -⟩ := h.get ha; simp only [h1, ha]
  have e : ∀ {a a' b b' : Except UB Unit} {x : Bool}, a = a' → b = b' →
      (do a; b; return x : Except UB Bool) = (do a'; b'; return x) := by rintro _ _ _ _ _ rfl rfl; rfl
  exact e (this p) (this q)

theorem recover_eq {as bs : List Allocation} (h : Rs (AR X) as bs) (v : Nat) : ∀ n,
    ((bs.zipIdx n).find? fun (a, _) => a.exposed && a.live && a.base ≤ v && v ≤ a.base + a.size).map (·.2) =
      ((as.zipIdx n).find? fun (a, _) => a.exposed && a.live && a.base ≤ v && v ≤ a.base + a.size).map (·.2) := by
  induction h with
  | nil => intro n; rfl
  | cons h1 _ ih =>
    intro n
    simp only [List.zipIdx_cons, List.find?_cons]
    rw [h1.eq]
    split <;> rename_i hc <;> simp only at hc ⊢ <;> simp only [hc]
    · rfl
    · exact ih (n + 1)

theorem MR.intToPtr (h : MR X m m') (v : Nat) : m'.intToPtr v = m.intToPtr v := by
  have he : m'.recoverProvenance v = m.recoverProvenance v := by
    have := recover_eq h.allocs v 0
    unfold Mem.recoverProvenance
    revert this
    generalize List.find? _ (m'.allocs.zipIdx) = x
    generalize List.find? _ (m.allocs.zipIdx) = y
    intro this
    cases x <;> cases y <;> simp_all
  unfold Mem.intToPtr
  rw [he]

theorem MR.modify (h : MR X m m') {f : Allocation → Allocation} (hf : ∀ a b, AR X a b → AR X (f a) (f b)) (i : AllocId) :
    MR X { m with allocs := m.allocs.modify i f } { m' with allocs := m'.allocs.modify i f } :=
  ⟨by rw [h.eq], h.allocs.modify hf i, h.limit⟩

theorem expose_map (l : List Allocation) (ids : List AllocId) : ∀ n,
    ((l.zipIdx n).map fun (a, i) => if ids.contains i then { a with exposed := true } else a).length = l.length := by
  intro n; simp

theorem Rs.expose {as bs : List Allocation} (h : Rs (AR X) as bs) (ids : List AllocId) : ∀ n,
    Rs (AR X) ((as.zipIdx n).map fun (a, i) => if ids.contains i then { a with exposed := true } else a)
      ((bs.zipIdx n).map fun (a, i) => if ids.contains i then { a with exposed := true } else a) := by
  induction h with
  | nil => intro n; exact .nil
  | cons h1 _ ih =>
    intro n
    simp only [List.zipIdx_cons, List.map_cons]
    refine .cons ?_ (ih _)
    split
    · exact ⟨by rw [h1.eq], h1.bytes, h1.wf, h1.lt⟩
    · exact h1

theorem MR.ptrToInt (h : MR X m m') (p : Pointer) : (m'.ptrToInt p).2 = (m.ptrToInt p).2 ∧ MR X (m.ptrToInt p).1 (m'.ptrToInt p).1 := by
  unfold Mem.ptrToInt
  cases p.prov with
  | empty => exact ⟨rfl, h⟩
  | alloc id => exact ⟨rfl, by unfold Mem.expose; rw [h.eq], h.allocs.expose _ _, h.limit⟩

theorem MR.loadBytes (h : MR X m m') {p : Pointer} {n al : Nat} {bs : List MemByte} (hl : m.loadBytes p n al = .ok bs) :
    ∃ cs, m'.loadBytes p n al = .ok cs ∧ BsR bs cs := by
  unfold Mem.loadBytes at hl ⊢
  rw [h.check]
  obtain ⟨⟨id, off⟩, h1, h2⟩ := ok_bind hl
  rw [h1]
  simp only [bind, Except.bind]
  cases ha : m.allocs[id]? with
  | none => simp only [ha] at h2; cases h2
  | some a =>
    obtain ⟨cs, h3, h4⟩ := h.get ha
    simp only [ha] at h2; cases h2
    simp only [h3]
    exact ⟨_, rfl, (h4.bytes.drop off).take n⟩

theorem writeAt_rel {as bs xs ys : List MemByte} (h : BsR as bs) (h' : BsR xs ys) (o : Nat) :
    BsR (Mem.writeAt as o xs) (Mem.writeAt bs o ys) := by
  unfold Mem.writeAt
  rw [h'.length]
  exact ((h.take _).append h').append (h.drop _)

theorem MR.storeBytes (h : MR X m m') {p : Pointer} {bs cs : List MemByte} (hb : BsR bs cs) {al : Nat} {m1 : Mem}
    (hs : m.storeBytes p bs al = .ok m1) : ∃ m1', m'.storeBytes p cs al = .ok m1' ∧ MR X m1 m1' := by
  unfold Mem.storeBytes at hs ⊢
  rw [hb.length, h.check]
  obtain ⟨⟨id, off⟩, h1, h2⟩ := ok_bind hs
  rw [h1]
  simp only [bind, Except.bind]
  obtain ⟨a, ha, -, -, -, h5, h6, -, rfl⟩ := Mem.check_some h1
  obtain ⟨cs, h3, h4⟩ := h.get ha
  simp only [ha] at h2; simp only [h3]
  split at h2
  · cases h2
  · rename_i hr
    cases h2
    rw [ite_eq_right hr]
    refine ⟨_, rfl, by rw [h.eq], h.allocs.set ?_ _, h.limit⟩
    refine ⟨rfl, writeAt_rel h4.bytes hb _, ?_, h4.lt⟩
    show (Mem.writeAt a.bytes _ bs).length = a.size
    rw [Mem.writeAt_length _ _ _ (by rw [h4.wf]; omega), h4.wf]

theorem MR.alloc (h : MR X m m') {k : AllocKind} {s al : Nat} {ro : Bool} {init : List MemByte} {m1 : Mem} {id : AllocId}
    (hs : m.alloc k s al ro init = some (m1, id)) : ∃ m1', m'.alloc k s al ro init = some (m1', id) ∧ MR X m1 m1' := by
  unfold Mem.alloc at hs ⊢
  have hf : ∀ b s a, m'.fits b s a = m.fits b s a := fun b s a => by
    unfold Mem.fits; rw [h.slots, h.floor, h.lim]
  simp only [hf, h.slots, h.place]
  dsimp only at hs
  split at hs
  · rename_i hc
    cases hs
    rw [ite_eq_left hc]
    refine ⟨_, by rw [h.allocs.length], by rw [h.eq], h.allocs.append (.cons ⟨rfl, .refl .refl _, ?_, ?_⟩ .nil), h.limit⟩
    · simp
    · unfold Mem.fits at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have := h.limit
      show m.place k m.slots (max s 1) (max al 1) + max s 1 < X
      omega
  · cases hs

theorem MR.kill (h : MR X m m') (id : AllocId) : MR X (m.kill id) (m'.kill id) :=
  h.modify (f := fun a => { a with live := false }) (fun _ _ hr => ⟨by rw [hr.eq], hr.bytes, hr.wf, hr.lt⟩) id

end

/-! ## Representations -/

theorem byteValues_rel {bs cs : List MemByte} (h : BsR bs cs) : ∀ {vs}, Mem.byteValues bs = .ok vs → cs = bs := by
  induction h with
  | nil => intro _ _; rfl
  | cons h1 _ ih =>
    intro vs hv
    rcases h1 with rfl | ⟨rfl | rfl, -⟩
    · rename_i b _ _ _
      cases b with
      | byte v p =>
        obtain ⟨ws, h2, -⟩ := ok_bind (show (Mem.byteValues _ >>= fun ws => _) = _ from hv)
        rw [ih h2]
      | _ => cases hv
    · cases hv
    · cases hv

theorem decodeInt_rel {dm : DataModel} {k : IntKind} {bs cs : List MemByte} (h : BsR bs cs) {x : Int}
    (hd : Mem.decodeInt dm k bs = .ok x) : Mem.decodeInt dm k cs = .ok x := by
  obtain ⟨vs, h1, -⟩ := ok_bind (show (Mem.byteValues bs >>= _) = _ from hd)
  rw [byteValues_rel h h1]; exact hd

theorem decodePtr_rel {m m' : Mem} {bs cs : List MemByte} (h : BsR bs cs) {p : Pointer}
    (hd : m.decodePtr bs = .ok p) : m'.decodePtr cs = .ok p := by
  obtain ⟨vs, h1, -⟩ := ok_bind (show (Mem.byteValues bs >>= _) = _ from hd)
  rw [byteValues_rel h h1]; exact hd

theorem convert_zero (dm : DataModel) (k : IntKind) : dm.convert k 0 = 0 := by
  unfold DataModel.convert
  split
  · rfl
  · split
    · simp
    · simp

theorem decodeIntVal_rel {dm : DataModel} {k : IntKind} {bs cs : List MemByte} (h : BsR bs cs) {v : Value}
    (hd : decodeIntVal dm k bs = .ok v) : ∃ w, decodeIntVal dm k cs = .ok w ∧ VR v w := by
  by_cases hbc : cs = bs
  · subst hbc; exact ⟨v, hd, .refl v⟩
  have hn : ∀ x, Mem.decodeInt dm k bs ≠ .ok x := fun x hx => by
    obtain ⟨vs, h1, -⟩ := ok_bind (show (Mem.byteValues bs >>= _) = _ from hx)
    exact hbc (byteValues_rel h h1)
  unfold decodeIntVal at hd
  split at hd
  · rename_i x t ht
    split at ht
    · rename_i hk
      cases hd
      unfold Mem.byteTag at ht
      split at ht
      · exfalso; cases h with | cons h1 h2 => cases h2; rcases h1 with rfl | ⟨h1 | h1, -⟩
                                              · exact hbc rfl
                                              · cases h1
                                              · cases h1
      · cases ht
        cases h with
        | cons h1 h2 =>
          cases h2
          rcases h1 with rfl | ⟨-, rfl⟩
          · exact absurd rfl hbc
          · refine ⟨.int k 0, ?_, .indet 0 hk⟩
            unfold decodeIntVal
            rw [ite_eq_left hk]
            have hb : k ≠ .bool := by rintro rfl; cases hk
            simp only [Mem.byteTag, Mem.decodeInt, Mem.byteValues, bind, Except.bind, pure, Except.pure, hb, ↓reduceIte,
              Mem.leValue]
            show Except.ok (Value.int k (dm.convert k 0)) = _
            rw [convert_zero]
      · cases ht
    · cases ht
  · cases hx : Mem.decodeInt dm k bs with
    | error e => rw [hx] at hd; cases hd
    | ok x => exact absurd hx (hn x)

theorem encodeInt_zero : Mem.encodeInt 1 0 = [.byte 0 .empty] := by decide

/-! ## The primitive actions of the interpreter -/

/-- The context of the second run: the functions are others. -/
abbrev other {B : Type} (ctx : Ctx B) (F : List (AllocId × Fun B)) : Ctx B := { ctx with funcs := F }

section

variable {B : Type} {X : Nat} {ctx : Ctx B} {F : List (AllocId × Fun B)}

theorem ref_sizeAlignOf {t : CType} :
    Ref X (fun a b => a = b ∧ sizeAlign ctx.dm ctx.tenv t = some a) (sizeAlignOf ctx t) (sizeAlignOf (other ctx F) t) := by
  unfold sizeAlignOf
  dsimp only
  split
  · rename_i h; exact .pure ⟨rfl, h⟩
  · exact .stuck _

theorem ref_asInt {v w : Value} (h : VR v w) : Ref X Eq (asInt v) (asInt w) := by
  cases h with
  | refl => unfold asInt tagInt; same
  | indet => exact .throw _
  | agg => exact .stuck _

theorem ref_asPromInt {v w : Value} (h : VR v w) : Ref X Eq (asPromInt v) (asPromInt w) := by
  cases h with
  | refl => unfold asPromInt; same
  | indet => exact .stuck _
  | agg => exact .stuck _

theorem ref_asIntOf {k : IntKind} {v w : Value} (h : VR v w) : Ref X Eq (asIntOf k v) (asIntOf k w) := by
  cases h with
  | refl => unfold asIntOf; same
  | indet => exact .stuck _
  | agg => exact .stuck _

theorem ref_asPtr {v w : Value} (h : VR v w) : Ref X Eq (asPtr v) (asPtr w) := by
  cases h with
  | refl => unfold asPtr; same
  | indet => exact .stuck _
  | agg => exact .stuck _

theorem ref_loadVal {t : CType} {p : Pointer} : Ref X VR (loadVal ctx t p) (loadVal (other ctx F) t p) := by
  unfold loadVal
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, hr⟩ := hr
  refine .bind .get fun m m' hm => ?_
  refine .bind (Q := BsR) (.liftUB fun bs h => hm.loadBytes h) fun bs cs hb => ?_
  split
  · exact .liftUB fun v h => decodeIntVal_rel hb h
  · refine .bind (Q := Eq) (.liftUB fun q h => ⟨q, decodePtr_rel hb h, rfl⟩) fun q q' h => ?_
    subst h; exact .pure (.refl _)
  · exact .pure (.agg hb)
  · refine .bind (Q := Eq) (.liftUB fun q h => ⟨q, decodeInt_rel hb h, rfl⟩) fun q q' h => ?_
    subst h; exact .pure (.refl _)
  · refine .bind (Q := Eq) (.liftUB fun q h => ⟨q, decodeInt_rel hb h, rfl⟩) fun q q' h => ?_
    subst h; exact .pure (.refl _)
  · exact .pure (.agg hb)
  · exact .stuck _

theorem storeVal_eq (ctx : Ctx B) (t : CType) (p : Pointer) (v : Value) :
    storeVal ctx t p v = (do
      let r ← sizeAlignOf ctx t
      let bs ← encodeVal ctx t r.1 v
      let m ← get
      set (← liftUB (m.storeBytes p bs r.2))) := by
  unfold storeVal encodeVal
  congr 1
  funext r
  dsimp only
  split <;> first | rfl | (split <;> rfl)

theorem ref_storeVal {t : CType} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X (fun _ _ => True) (storeVal ctx t p v) (storeVal (other ctx F) t p w) := by
  rw [storeVal_eq, storeVal_eq]
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, hr⟩ := hr
  refine .bind (Q := BsR) ?_ fun bs cs hb => ?_
  · unfold encodeVal
    cases h with
    | refl =>
      split
      · exact .pure (.refl .refl _)
      · split
        · exact .pure (.refl .refl _)
        · exact .stuck _
      · exact .pure (.refl .refl _)
      · split
        · exact .pure (.refl .refl _)
        · exact .stuck _
      · exact .pure (.refl .refl _)
      · exact .pure (.refl .refl _)
      · split
        · exact .pure (.refl .refl _)
        · exact .stuck _
      · exact .throw _
      · exact .stuck _
    | @indet k x hk =>
      cases t with
      | int k' =>
        dsimp only
        split
        · rename_i hk'
          have h1 : r.1 = 1 := by
            simp only [sizeAlign, Option.some.injEq] at hr
            rw [← hr]; cases k' <;> first | rfl | cases hk'
          rw [h1, convert_zero, encodeInt_zero]
          exact .pure (.cons (.inr ⟨.inr rfl, rfl⟩) .nil)
        · exact .stuck _
      | _ => first | exact .stuck _ | (rename_i k; cases k <;> exact .stuck _)
    | agg hb =>
      cases t with
      | composite k tag =>
        dsimp only
        rw [hb.length]
        split
        · exact .pure hb
        · exact .stuck _
      | float k =>
        cases k with
        | longDouble =>
          dsimp only
          rw [hb.length]
          split
          · exact .pure hb
          · exact .stuck _
        | _ => exact .stuck _
      | _ => exact .stuck _
  · refine .bind .get fun m m' hm => ?_
    refine .bind (Q := MR X) (.liftUB fun m1 h => hm.storeBytes hb h) fun m1 m1' h => ?_
    exact .set h

/-- What a value gives that is a number. -/
theorem ref_truth {v w : Value} (h : VR v w) : Ref X Eq (truth v) (truth w) := by
  cases h with
  | refl =>
    unfold truth
    split
    · exact .pure rfl
    · refine .bind (Q := Eq) (by unfold tagInt; same) fun a b h => ?_
      subst h; exact .pure rfl
    · refine .bind .get fun m m' hm => ?_
      rw [hm.ptrEq]
      refine .bind .liftSame fun a b h => ?_
      subst h; exact .pure rfl
    · exact .throw _
    · exact .stuck _
  | indet =>
    exact .throwBind
  | agg => exact .stuck _

theorem ref_exposeAddr {p : Pointer} : Ref X Eq (exposeAddr p) (exposeAddr p) := by
  unfold exposeAddr
  refine .bind .get fun m m' hm => ?_
  obtain ⟨h1, h2⟩ := hm.ptrToInt p
  dsimp only
  rw [h1]
  exact .bind (.set h2) fun _ _ _ => .pure rfl

theorem ref_castVal {t : CType} {v w : Value} (h : VR v w) : Ref X VR (castVal ctx t v) (castVal (other ctx F) t w) := by
  cases h with
  | refl =>
    unfold castVal
    split
    · exact .pure (.refl _)
    · exact .throw _
    · refine .bind (ref_truth (.refl _)) fun a b h => ?_
      subst h; exact .pure (.refl _)
    · exact .pure (.refl _)
    · split
      · exact .pure (.refl _)
      · refine .bind (Q := Eq) (by unfold tagInt; same) fun a b h => ?_
        subst h; exact .pure (.refl _)
    · refine .bind ref_exposeAddr fun a b h => ?_
      subst h; dsimp only; split
      · exact .pure (.refl _)
      · exact .throw _
    · refine .bind .get fun m m' hm => ?_
      rw [hm.intToPtr]; exact .pure (.refl _)
    · refine .bind (Q := Eq) (by unfold tagInt; same) fun a b h => ?_
      subst h
      refine .bind .get fun m m' hm => ?_
      rw [hm.intToPtr]; exact .pure (.refl _)
    · dsimp only
      split
      · split
        · exact .throw _
        · exact .pure (.refl _)
      · exact .pure (.refl _)
    · exact .stuck _
  | @indet k x hk =>
    cases t with
    | void => exact .pure (.refl _)
    | int k' =>
      unfold castVal
      dsimp only
      split
      · rename_i hk'
        rw [convert_zero]; exact .pure (.indet _ hk')
      · exact .throwBind
    | pointer q t => exact .throwBind
    | _ => exact .stuck _
  | agg hb =>
    cases t with
    | void => exact .pure (.refl _)
    | int k => cases k <;> exact .stuck _
    | _ => exact .stuck _

theorem ref_lookupVar {env : C.Env} {x : Ident} : Ref X Eq (lookupVar ctx env x) (lookupVar (other ctx F) env x) := by
  unfold lookupVar; dsimp only; same

theorem ref_memberPtr {p : Pointer} {k : CompositeKind} {tag f : String} :
    Ref X Eq (memberPtr ctx p k tag f) (memberPtr (other ctx F) p k tag f) := by
  unfold memberPtr; dsimp only; same

theorem ref_constVal {k : IntKind} {v : Int} : Ref X VR (Interp.constVal ctx k v) (Interp.constVal (other ctx F) k v) := by
  unfold Interp.constVal; dsimp only
  split
  · exact .pure (.refl _)
  · exact .stuck _

theorem ref_funcVal {f : Ident} : Ref X VR (funcVal ctx f) (funcVal (other ctx F) f) := by
  unfold funcVal; dsimp only
  split
  · exact .pure (.refl _)
  · exact .stuck _

theorem ref_unopVal {op : UnOp} {k : IntKind} {v w : Value} (h : VR v w) :
    Ref X VR (unopVal ctx op k v) (unopVal (other ctx F) op k w) := by
  unfold unopVal
  refine .bind (ref_asIntOf h) fun a b h => ?_
  subst h
  cases op with
  | neg => exact .bind .liftSame fun a b h => by subst h; exact .pure (.refl _)
  | bnot => exact .pure (.refl _)

theorem ref_lnotVal {v w : Value} (h : VR v w) : Ref X VR (lnotVal v) (lnotVal w) :=
  .bind (ref_truth h) fun a b h => by subst h; exact .pure (.refl _)

theorem ref_truthVal {v w : Value} (h : VR v w) : Ref X VR (truthVal v) (truthVal w) :=
  .bind (ref_truth h) fun a b h => by subst h; exact .pure (.refl _)

theorem ref_binopVal {op : DataModel.ArithOp} {k : IntKind} {a : Int} {v w : Value} (h : VR v w) :
    Ref X VR (binopVal ctx op k a v) (binopVal (other ctx F) op k a w) := by
  unfold binopVal
  refine .bind (Q := Eq) ?_ fun a b h => ?_
  · split
    · exact ref_asPromInt h
    · exact ref_asIntOf h
  · subst h
    exact .bind .liftSame fun a b h => by subst h; exact .pure (.refl _)

theorem ref_cmpVal {op : DataModel.CmpOp} {k : IntKind} {a : Int} {v w : Value} (h : VR v w) :
    Ref X VR (cmpVal op k a v) (cmpVal op k a w) :=
  .bind (ref_asIntOf h) fun a b h => by subst h; exact .pure (.refl _)

theorem ref_ptrCmpVal {op : DataModel.CmpOp} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (ptrCmpVal op p v) (ptrCmpVal op p w) := by
  unfold ptrCmpVal
  refine .bind (ref_asPtr h) fun a b h => ?_
  subst h
  refine .bind .get fun m m' hm => ?_
  have hr : Ref X VR (do let (x, y) ← Interp.liftUB (m.order p a); return .int .int (DataModel.cmp op x y) : Act Value)
      (do let (x, y) ← Interp.liftUB (m'.order p a); return .int .int (DataModel.cmp op x y)) :=
    .bind (Q := Eq) (.liftUB fun d h => ⟨d, hm.order h, rfl⟩) fun a b h => by subst h; exact .pure (.refl _)
  cases op with
  | eq => dsimp only; rw [hm.ptrEq]; exact .bind .liftSame fun a b h => by subst h; exact .pure (.refl _)
  | ne => dsimp only; rw [hm.ptrEq]; exact .bind .liftSame fun a b h => by subst h; exact .pure (.refl _)
  | _ => exact hr

theorem ref_ptrAddVal {t : CType} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (ptrAddVal ctx t p v) (ptrAddVal (other ctx F) t p w) := by
  unfold ptrAddVal
  refine .bind (ref_asInt h) fun a b h => ?_
  subst h
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  refine .bind .get fun m m' hm => ?_
  exact .bind (Q := Eq) (.liftUB fun d h => ⟨d, hm.move h, rfl⟩) fun a b h => by subst h; exact .pure (.refl _)

theorem ref_ptrDiffVal {t : CType} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (ptrDiffVal ctx t p v) (ptrDiffVal (other ctx F) t p w) := by
  unfold ptrDiffVal
  refine .bind (ref_asPtr h) fun a b h => ?_
  subst h
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  dsimp only
  split
  · exact .throwBind
  · refine .bind .get fun m m' hm => ?_
    refine .bind (Q := Eq) (.liftUB fun d h => ⟨d, hm.dist h, rfl⟩) fun a b h => ?_
    subst h; split
    · exact .pure (.refl _)
    · exact .throw _

theorem ref_assignVal {t : CType} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (assignVal ctx t p v) (assignVal (other ctx F) t p w) :=
  .bind (ref_storeVal h) fun _ _ _ => ref_loadVal

theorem ref_loadPtr {t : CType} {p : Pointer} : Ref X Eq (loadPtr ctx t p) (loadPtr (other ctx F) t p) :=
  .bind ref_loadVal fun _ _ h => ref_asPtr h

theorem ref_assignOpVal {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {o o' v w : Value}
    (ho : VR o o') (h : VR v w) :
    Ref X VR (assignOpVal ctx lk op ck post p o v) (assignOpVal (other ctx F) lk op ck post p o' w) := by
  unfold assignOpVal
  refine .bind (Q := Eq) ?_ fun a b h' => ?_
  · cases ho with
    | refl => unfold opLeft; dsimp only; same
    | indet => exact .throw _
    | agg => exact .stuck _
  subst h'
  refine .bind (Q := Eq) ?_ fun a b h => ?_
  · split
    · exact ref_asPromInt h
    · exact ref_asIntOf h
  subst h
  refine .bind .liftSame fun a b h => ?_
  subst h
  refine .bind (ref_storeVal (.refl _)) fun _ _ _ => ?_
  cases post with
  | true => exact .pure ho
  | false => exact .pure (.refl _)

theorem ref_ptrAssignAddVal {t : CType} {post : Bool} {p old : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (ptrAssignAddVal ctx t post p old v) (ptrAssignAddVal (other ctx F) t post p old w) := by
  unfold ptrAssignAddVal
  refine .bind (ref_asInt h) fun a b h => ?_
  subst h
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  refine .bind .get fun m m' hm => ?_
  refine .bind (Q := Eq) (.liftUB fun d h => ⟨d, hm.move h, rfl⟩) fun a b h => ?_
  subst h
  exact .bind (ref_storeVal (.refl _)) fun _ _ _ => .pure (.refl _)

theorem ref_allocObject {s al : Nat} {init : List MemByte} : Ref X Eq (allocObject s al init) (allocObject s al init) := by
  constructor
  intro m m' a m1 hm hx
  unfold allocObject at hx ⊢
  obtain ⟨m0, m2, h1, h2⟩ := bind_ok hx
  cases h1
  cases ha : m.alloc .object s al false init with
  | none => rw [ha] at h2; cases h2
  | some r =>
    obtain ⟨m3, id⟩ := r
    obtain ⟨m3', h3, h4⟩ := hm.alloc ha
    rw [ha] at h2
    cases h2
    refine ⟨_, m3', ?_, h4, rfl⟩
    have : m3'.allocs[id]!.base = m1.allocs[id]!.base := by
      cases hc : m1.allocs[id]? with
      | none => simp [h4.gone hc, hc, List.getElem!_eq_getElem?_getD]
      | some c => obtain ⟨cs, h5, -⟩ := h4.get hc; simp [h5, hc, List.getElem!_eq_getElem?_getD]
    have e : ∀ {o : Option (Mem × AllocId)}, o = some (m3', id) →
        ((match o with
          | some (m1, id) => do set m1; return (id, m1.allocs[id]!.base)
          | none => throw .outOfMemory : Act (AllocId × Nat)) m') = .ok ((id, m3'.allocs[id]!.base), m3') := by
      rintro _ rfl; rfl
    rw [← this]
    exact e h3

theorem ref_foldlM {α β : Type} {l : List α} {f g : β → α → Act β} (h : ∀ b a, Ref X Eq (f b a) (g b a)) :
    ∀ b, Ref X Eq (l.foldlM f b) (l.foldlM g b) := by
  induction l with
  | nil => intro b; exact .pure rfl
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons, List.foldlM_cons]
    exact .bind (h b a) fun x y hxy => by subst hxy; exact ih x

theorem ref_allocObjects {env : C.Env} {ds : List (Ident × CType)} :
    Ref X Eq (allocObjects ctx env ds) (allocObjects (other ctx F) env ds) := by
  unfold allocObjects
  refine ref_foldlM (fun b a => ?_) _
  dsimp only
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  exact .bind ref_allocObject fun a b h => by subst h; exact .pure rfl

theorem ref_killAll {ids : List AllocId} : Ref X (fun _ _ => True) (killAll ids) (killAll ids) := by
  unfold killAll
  refine .modify fun m m' hm => ?_
  induction ids generalizing m m' with
  | nil => exact hm
  | cons i ids ih => exact ih _ _ (hm.kill i)

theorem MR.setFrames {m m' : Mem} (h : MR X m m') (n : Nat) : MR X { m with frames := n } { m' with frames := n } :=
  ⟨by rw [h.eq], h.allocs, h.limit⟩

theorem MR.setEvents {m m' : Mem} (h : MR X m m') (n : List Event) : MR X { m with events := n } { m' with events := n } :=
  ⟨by rw [h.eq], h.allocs, h.limit⟩

theorem ref_emit {e : Event} : Ref X (fun _ _ => True) (emit e) (emit e) :=
  .modify fun m m' hm => by rw [hm.events]; exact hm.setEvents _

/-- The program and the other one have one data model, so one form of access. -/
theorem ref_emitAccess {ev : Nat → Nat → Int → Event} {a s : Nat} {x : Int} :
    Ref X (fun _ _ => True) (emitAccess ctx ev a s x) (emitAccess (other ctx F) ev a s x) :=
  .modify fun m m' hm => by rw [hm.events]; exact hm.setEvents _

theorem ref_uninitVar {env : C.Env} {x : Ident} {t : CType} :
    Ref X (fun _ _ => True) (uninitVar ctx env x t) (uninitVar (other ctx F) env x t) := by
  unfold uninitVar uninitAt
  refine .bind ref_lookupVar fun p q h => ?_
  subst h
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  refine .bind .get fun m m' hm => ?_
  exact .bind (Q := MR X) (.liftUB fun m1 h => hm.storeBytes (.refl .refl _) h) fun m1 m1' h => .set h

theorem ref_retCheck {t : CType} {v w : Value} (h : VR v w) : Ref X (fun _ _ => True) (retCheck t v) (retCheck t w) := by
  have hp : Ref X (fun _ _ => True) (pure () : Act Unit) (pure ()) := .pure trivial
  cases h with
  | refl => unfold retCheck; repeat' (first | exact hp | exact .throw _ | exact .stuck _ | split)
  | @indet k x hk =>
    cases t with
    | int k' =>
      unfold retCheck
      dsimp only
      split
      · rename_i h; rw [ite_eq_left h.1]; exact hp
      · exact .stuck _
    | pointer | composite => exact .stuck _
    | float k' => cases k' <;> exact .stuck _
    | _ => exact hp
  | agg hb =>
    cases t with
    | int | pointer => exact .stuck _
    | float k' => cases k' <;> first | exact hp | exact .stuck _
    | _ => exact hp

theorem ref_volatileLoad {k : IntKind} {p : Pointer} :
    Ref X VR (volatileLoad ctx k p) (volatileLoad (other ctx F) k p) := by
  unfold volatileLoad
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  dsimp only [isDeviceAccess]
  refine .ite (fun _ => .ite (fun _ => .throwBind) fun _ => ?_) fun _ => ?_
  · refine .bind .get fun m m' hm => ?_
    rw [hm.events]
    refine .ite (fun _ => ?_) fun _ => ?_
    · refine .bind (Q := Eq) (by same) fun a b h => ?_
      subst h
      exact .bind (P := VR) ref_emit fun _ _ _ => .pure (.refl _)
    · refine .bind (Q := Eq) (.pure rfl) fun a b h => ?_
      subst h
      exact .bind (P := VR) ref_emit fun _ _ _ => .pure (.refl _)
  · refine .bind ref_loadVal fun v w h => ?_
    refine .bind (ref_asInt h) fun a b h' => ?_
    subst h'
    exact .bind ref_emitAccess fun _ _ _ => .pure h

theorem ref_volatileStore {k : IntKind} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (volatileStore ctx k p v) (volatileStore (other ctx F) k p w) := by
  unfold volatileStore
  refine .bind ref_sizeAlignOf fun r r' hr => ?_
  obtain ⟨rfl, -⟩ := hr
  cases h with
  | refl =>
    refine .bind (Q := Eq) ?_ fun a b h => ?_
    · unfold asIntFor
      split
      · exact ref_asInt (.refl _)
      · exact ref_asPromInt (.refl _)
    · subst h
      dsimp only [isDeviceAccess]
      refine .ite (fun _ => .ite (fun _ => .throwBind) fun _ => ?_) fun _ => ?_
      · exact .bind (P := VR) ref_emitAccess fun _ _ _ => .pure (.refl _)
      · exact .bind (ref_storeVal (.refl _)) fun _ _ _ => .bind ref_emitAccess fun _ _ _ => .pure (.refl _)
  | indet =>
    refine .bind (P := VR) (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
    unfold asIntFor
    split
    · exact .throw _
    · exact .stuck _
  | agg =>
    refine .bind (P := VR) (Q := fun _ _ => False) ?_ fun _ _ h => h.elim
    unfold asIntFor
    split <;> exact .stuck _

theorem ref_volatileRead {t : CType} {p : Pointer} :
    Ref X VR (volatileRead ctx t p) (volatileRead (other ctx F) t p) := by
  unfold volatileRead
  split
  · exact ref_volatileLoad
  · unfold volatilePtrLoad
    refine .bind ref_sizeAlignOf fun r r' hr => ?_
    obtain ⟨rfl, -⟩ := hr
    refine .bind ref_loadVal fun v w h => ?_
    refine .bind (ref_asPtr h) fun a b h' => ?_
    subst h'
    exact .bind ref_emit fun _ _ _ => .pure (.refl _)
  · exact .stuck _

theorem ref_volatileWrite {t : CType} {p : Pointer} {v w : Value} (h : VR v w) :
    Ref X VR (volatileWrite ctx t p v) (volatileWrite (other ctx F) t p w) := by
  unfold volatileWrite
  split
  · exact ref_volatileStore h
  · unfold volatilePtrStore
    refine .bind ref_sizeAlignOf fun r r' hr => ?_
    obtain ⟨rfl, -⟩ := hr
    refine .bind (ref_asPtr h) fun a b h' => ?_
    subst h'
    exact .bind (ref_storeVal (.refl _)) fun _ _ _ => .bind ref_emit fun _ _ _ => .pure (.refl _)
  · exact .stuck _

/-- The arguments of a call. -/
theorem ref_forArgs {env : C.Env} : ∀ {ps : List (Ident × CType)} {vs ws : List Value}, Rs VR vs ws →
    Ref X (fun _ _ => True)
      (forIn (ps.zip vs) PUnit.unit fun r _ => do
        match env.lookup r.1.1 with
        | some p => do storeVal ctx r.1.2 p r.2; pure (.yield PUnit.unit)
        | none => do Interp.stuck "parameter"; pure (.yield PUnit.unit) : Act PUnit)
      (forIn (ps.zip ws) PUnit.unit fun r _ => do
        match env.lookup r.1.1 with
        | some p => do storeVal (other ctx F) r.1.2 p r.2; pure (.yield PUnit.unit)
        | none => do Interp.stuck "parameter"; pure (.yield PUnit.unit))
  | [], _, _, _ => .pure trivial
  | _ :: _, _, _, .nil => .pure trivial
  | p :: ps, _, _, .cons h hs => by
    simp only [List.zip_cons_cons, List.forIn_cons]
    refine .bind (Q := Eq) ?_ fun a b h => ?_
    · split
      · exact .bind (ref_storeVal h) fun _ _ _ => .pure rfl
      · exact .throwBind
    · subst h
      cases a with
      | done _ => exact .pure trivial
      | yield _ => exact ref_forArgs hs

theorem ref_bindParams {fty fdty : CType} {ps : List (Ident × CType)} {vs ws : List Value} (h : Rs VR vs ws) :
    Ref X Eq (bindParams ctx fty fdty ps vs) (bindParams (other ctx F) fty fdty ps ws) := by
  unfold bindParams
  rw [h.length]
  refine .ite (fun _ => .throwBind) fun _ => ?_
  refine .bind ref_allocObjects fun r r' h' => ?_
  subst h'
  exact .bind (ref_forArgs h) fun _ _ _ => .pure rfl

/-- The definitions of a function in the two programs, by the pointer to it. -/
structure FunsR (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) (T : FunDef → FunDef) : Prop where
  lookup : ∀ id f, ctx.funcs.lookup id = some f → F.lookup id = some (T f)
  same : ∀ f, { T f with body := f.body } = f

end

section

variable {X : Nat} {ctx : Ctx Stmt} {F : List (AllocId × FunDef)} {T : FunDef → FunDef}

theorem FunsR.name (hF : FunsR ctx F T) (f : FunDef) : (T f).name = f.name := by
  have := hF.same f; generalize T f = g at this; cases g; cases f; cases this; rfl

theorem FunsR.ret (hF : FunsR ctx F T) (f : FunDef) : (T f).ret = f.ret := by
  have := hF.same f; generalize T f = g at this; cases g; cases f; cases this; rfl

theorem FunsR.params (hF : FunsR ctx F T) (f : FunDef) : (T f).params = f.params := by
  have := hF.same f; generalize T f = g at this; cases g; cases f; cases this; rfl

theorem FunsR.type (hF : FunsR ctx F T) (f : FunDef) : (T f).type = f.type := by
  have := hF.same f; generalize T f = g at this; cases g; cases f; cases this; rfl

theorem ref_pushFrame (hF : FunsR ctx F T) (f : FunDef) :
    Ref X (fun _ _ => True) (pushFrame ctx f) (pushFrame (other ctx F) (T f)) := by
  unfold pushFrame
  refine .bind .get fun m m' hm => ?_
  rw [hm.frames, hF.name]
  exact .ite (fun _ => .throwBind) fun _ => .set (hm.setFrames _)

theorem ref_popFrame (hF : FunsR ctx F T) (f : FunDef) :
    Ref X (fun _ _ => True) (popFrame ctx f) (popFrame (other ctx F) (T f)) := by
  unfold popFrame
  refine .modify fun m m' hm => ?_
  rw [hm.frames, hF.name]
  exact hm.setFrames _

theorem ref_enterFun (hF : FunsR ctx F T) {fty : CType} {fv fw : Value} {vs ws : List Value} (h : VR fv fw)
    (hs : Rs VR vs ws) : Ref X (fun a b => b = (T a.1, a.2)) (enterFun ctx fty fv vs) (enterFun (other ctx F) fty fw ws) := by
  unfold enterFun
  refine .bind (ref_asPtr h) fun p q h => ?_
  subst h
  refine .bind (Q := fun a b => b = T a) ?_ fun a b h => ?_
  · unfold lookupFun
    cases p.prov with
    | empty => exact .throw _
    | alloc id =>
      dsimp only
      cases hf : ctx.funcs.lookup id with
      | none =>
        refine .bind .get fun m m' hm => ?_
        exact .throw _
      | some f =>
        rw [hF.lookup id f hf]
        refine .bind .get fun m m' hm => ?_
        cases ha : m.allocs[id]? with
        | none => exact .throw _
        | some a =>
          obtain ⟨cs, h1, -⟩ := hm.get ha
          rw [h1]
          exact .ite (fun _ => .bind (ref_pushFrame hF f) fun _ _ _ => .pure rfl) fun _ => .throw _
  · subst h
    rw [hF.type, hF.params]
    exact .bind (ref_bindParams hs) fun a b h => by subst h; exact .pure rfl

theorem ref_leaveFun (hF : FunsR ctx F T) {f : FunDef} {ids : List AllocId} {o o' : Outcome} (h : OR o o') :
    Ref X VR (leaveFun ctx f ids o) (leaveFun (other ctx F) (T f) ids o') := by
  unfold leaveFun
  refine .bind (ref_popFrame hF f) fun _ _ _ => ?_
  refine .bind ref_killAll fun _ _ _ => ?_
  have hr : ∀ {v w}, VR v w → Ref X VR (do retCheck f.ret v; pure v : Act Value) (do retCheck (T f).ret w; pure w) :=
    fun h => by rw [hF.ret]; exact .bind (ref_retCheck h) fun _ _ _ => .pure h
  cases h with
  | ret h => exact hr h
  | refl =>
    dsimp only
    split
    · exact hr (.refl _)
    · rw [hF.ret, hF.name]; exact .ite (fun _ => .pure (.refl _)) fun _ => .ite (fun _ => .pure (.refl _)) fun _ => .pure (.refl _)
    · rw [hF.ret, hF.name]; exact .ite (fun _ => .pure (.refl _)) fun _ => .ite (fun _ => .pure (.refl _)) fun _ => .pure (.refl _)
    · exact .stuck _
    · exact .stuck _
    · exact .stuck _

theorem ref_switchTarget {dm : DataModel} {b b' : Stmt} (hl : ∀ l, b'.hasLabel l = b.hasLabel l)
    (hc : b'.caseLabels = b.caseLabels) {v w : Value} (h : VR v w) :
    Ref X Eq (switchTarget dm b v) (switchTarget dm b' w) := by
  unfold switchTarget
  cases h with
  | refl =>
    refine .bind (ref_asPromInt (.refl _)) fun a b h => ?_
    subst h
    rw [hc, hl, hl]
    refine .bind (Q := Eq) (by unfold caseCheck; same) fun _ _ _ => ?_
    exact .ite (fun _ => .pure rfl) fun _ => .ite (fun _ => .pure rfl) fun _ => .pure rfl
  | indet => exact .throwBind
  | agg => exact .throwBind

end

end safecc.Front.Guard.Zero
