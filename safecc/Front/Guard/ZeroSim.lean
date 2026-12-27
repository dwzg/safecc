-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Zero
import safecc.Front.Guard.ZeroRel

/-!
# Setting objects to zero does not change what a program returns

If a program returns a value, so does the program with some automatic objects set to 0 where their
declarations are reached (`Front.Zero.put`), the same value, with the same events: `callFun_zero`. The
memories of the two runs differ only in bytes that are unassigned in the first (`MR`).
-/

namespace safecc.Front.Guard.Zero

open safecc.C safecc.C.Interp safecc.Front.Zero

/-- What `c` gives in the first run, `G` gives in the second with enough fuel, related by `Q`. -/
def RefM {α β : Type} (X : Nat) (Q : α → β → Prop) (c : M α) (G : Nat → M β) : Prop :=
  ∀ m m' a m1, MR X m m' → c m = .ok (a, m1) → ∃ b m1', Goes G m' (.ok (b, m1')) ∧ MR X m1 m1' ∧ Q a b

section

variable {X : Nat} {α β γ δ : Type} {Q : α → β → Prop} {P : γ → δ → Prop}

theorem RefM.succ {c : M α} {G : Nat → M β} (h : RefM X Q c fun f => G (f + 1)) : RefM X Q c G := by
  intro m m' a m1 hm hc
  obtain ⟨b, m1', h1, h2⟩ := h m m' a m1 hm hc
  exact ⟨b, m1', h1.succ, h2⟩

theorem RefM.pure {a : α} {b : β} (h : Q a b) : RefM X Q (pure a) fun _ => pure b := by
  intro m m' a' m1 hm hc; cases hc; exact ⟨b, m', .const rfl, hm, h⟩

theorem RefM.throw {e : Stop} {G : Nat → M β} : RefM X Q (throw e) G := by intro m m' a m1 hm hc; cases hc

theorem RefM.act {x : Act α} {y : Act β} (h : Ref X Q x y) : RefM X Q (act x) fun _ => act y := by
  intro m m' a m1 hm hc
  obtain ⟨b, m1', h1, h2⟩ := h.run m m' a m1 hm (act_ok.1 hc)
  exact ⟨b, m1', .const (act_ok.2 h1), h2⟩

theorem RefM.stuck {s : String} {G : Nat → M β} : RefM X Q (C.act (Interp.stuck s : Act α)) G := by
  intro m m' a m1 hm hc; cases hc

theorem RefM.bind {c : M α} {G : Nat → M β} {d : α → M γ} {H : Nat → β → M δ} (h : RefM X Q c G)
    (hd : ∀ a b, Q a b → RefM X P (d a) fun f => H f b) : RefM X P (c >>= d) fun f => G f >>= H f := by
  intro m m' g m2 hm hr
  have hr : (do let (a, m') ← c m; d a m') = .ok (g, m2) := hr
  cases hc : c m with
  | error e => rw [hc] at hr; cases hr
  | ok r =>
    obtain ⟨a, m1⟩ := r
    rw [hc] at hr
    obtain ⟨b, m1', h1, h2, h3⟩ := h m m' a m1 hm hc
    obtain ⟨b2, m2', h4, h5⟩ := hd a b h3 m1 m1' g m2 h2 hr
    exact ⟨b2, m2', h1.bind h4, h5⟩

theorem RefM.ite {c : Prop} [Decidable c] {x x' : M α} {y y' : Nat → M β} (h : c → RefM X Q x y) (h' : ¬c → RefM X Q x' y') :
    RefM X Q (if c then x else x') fun f => if c then y f else y' f := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h hc
  · simp only [hc, ↓reduceIte]; exact h' hc

end

/-! ## The labels stay -/

section

variable {dm : DataModel} {T : TypeEnv} {xs : List Ident}

theorem hasLabel_zeros (z : List Expr) (l : Label) :
    (z.foldr (fun e s => Stmt.seq (.expr e) s) .skip).hasLabel l = false := by
  induction z with
  | nil => rfl
  | cons e z ih => simp only [List.foldr_cons, Stmt.hasLabel, ih, Bool.or_self]

theorem caseLabels_zeros (z : List Expr) :
    (z.foldr (fun e s => Stmt.seq (.expr e) s) .skip).caseLabels = [] := by
  induction z with
  | nil => rfl
  | cons e z ih => simp only [List.foldr_cons, Stmt.caseLabels, ih, List.append_nil]

theorem hasLabel_put (s : Stmt) (l : Label) : (put dm T xs s).hasLabel l = s.hasLabel l := by
  induction s with
  | uninit x t =>
    unfold put
    split
    · simp only [Stmt.hasLabel, hasLabel_zeros, Bool.or_self]
    · rfl
  | switch k e b ih => cases l <;> simp only [put, Stmt.hasLabel, ih]
  | _ => simp only [put, Stmt.hasLabel, *]

theorem caseLabels_put (s : Stmt) : (put dm T xs s).caseLabels = s.caseLabels := by
  induction s with
  | uninit x t =>
    unfold put
    split
    · simp only [Stmt.caseLabels, caseLabels_zeros, List.append_nil]
    · rfl
  | _ => simp only [put, Stmt.caseLabels, *]

theorem catches_put (s : Stmt) (l : Ident) (hs : ∀ x t, s ≠ .uninit x t) : (put dm T xs s).catches l = s.catches l := by
  cases s with
  | uninit x t => exact absurd rfl (hs x t)
  | _ => simp only [put, Stmt.catches, Stmt.hasLabel, hasLabel_put]

end

/-! ## Storing the zeros -/

section

/-- A byte of an object that has no value. -/
def Blank (b : MemByte) : Prop := b = .uninit ∨ b = .indet

/-- In the first run the `S` bytes at `b` in the object `id` are unassigned, and the object can be written. -/
structure Fresh (X : Nat) (id : AllocId) (b S A : Nat) (m : Mem) : Prop where
  at_ : ∃ a, m.allocs[id]? = some a ∧ a.live = true ∧ a.kind = .object ∧ a.readOnly = false ∧ a.base ≤ b ∧
    b + S ≤ a.base + a.size ∧ ∀ j c, b - a.base ≤ j → j < b - a.base + S → a.bytes[j]? = some c → Blank c
  align : b % A = 0

theorem writeAt_get {l bs : List MemByte} {o : Nat} (h : o + bs.length ≤ l.length) (j : Nat) :
    (Mem.writeAt l o bs)[j]? = if o ≤ j ∧ j < o + bs.length then bs[j - o]? else l[j]? := by
  have h1 : (l.take o).length = o := by simp; omega
  unfold Mem.writeAt
  by_cases hj : j < o
  · rw [ite_eq_right (by omega), List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take,
      ite_eq_left hj]
  · by_cases hj2 : j < o + bs.length
    · rw [ite_eq_left (by omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by omega), h1]
    · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp only [List.length_append, h1]; omega

theorem Rs.setRight {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Rs R as bs) : ∀ {i : Nat} {a b},
    as[i]? = some a → R a b → Rs R as (bs.set i b) := by
  induction h with
  | nil => intro i a b h; simp at h
  | cons h1 h2 ih =>
    intro i a b h h'
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact .cons h' h2
    | succ i => exact .cons h1 (ih (by simpa using h) h')

/-- The bytes of 0 in an object of `s` bytes. -/
abbrev noughts (s : Nat) : List MemByte := List.replicate s (.byte 0 .empty)

variable {X : Nat} {id : AllocId} {b S A : Nat} {m m' : Mem}

theorem Fresh.check (h : Fresh X id b S A m) (hm : MR X m m') {o s : Nat} (hs : o + s ≤ S) (h1 : o % s = 0) (h2 : A % s = 0) :
    ∃ off, m'.check ⟨.alloc id, b + o⟩ s s = .ok (id, off) := by
  obtain ⟨a, ha, hl, hk, -, hb, he, -⟩ := h.at_
  rw [hm.check]
  unfold Mem.check
  simp only [ha, hl, hk]
  have h3 : (b + o) % s = 0 := by
    have hd : s ∣ b := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h.align)
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hd (Nat.dvd_of_mod_eq_zero h1))
  refine ⟨b + o - a.base, ?_⟩
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by simp [h3])]

/-- Zeros written over unassigned bytes, and read back. -/
theorem Fresh.store (h : Fresh X id b S A m) (hm : MR X m m') {o s : Nat} (hs : o + s ≤ S) (h1 : o % s = 0) (h2 : A % s = 0) :
    ∃ m1', m'.storeBytes ⟨.alloc id, b + o⟩ (noughts s) s = .ok m1' ∧ MR X m m1' ∧
      m1'.loadBytes ⟨.alloc id, b + o⟩ s s = .ok (noughts s) := by
  obtain ⟨off, hc⟩ := h.check hm hs h1 h2
  obtain ⟨a, ha, hl, hk, hr, hb, he, hz⟩ := h.at_
  obtain ⟨cs, h3, h4⟩ := hm.get ha
  obtain ⟨a2, ha2, -, -, -, -, h6, -, rfl⟩ := Mem.check_some hc
  rw [h3] at ha2; cases ha2
  dsimp only at h6 hc ⊢
  have hlen : cs.length = a.size := by rw [← h4.wf]; exact h4.bytes.length
  have hin : b + o - a.base + (noughts s).length ≤ cs.length := by simp [hlen]; omega
  have hbs : BsR a.bytes (Mem.writeAt cs (b + o - a.base) (noughts s)) := by
    refine .of_get (by rw [Mem.writeAt_length _ _ _ hin, h4.bytes.length]) fun j x y hx hy => ?_
    rw [writeAt_get hin] at hy
    split at hy
    · rename_i hj
      simp only [List.length_replicate] at hj
      rw [List.getElem?_replicate, ite_eq_left (by omega)] at hy
      cases hy
      exact .inr ⟨hz j x (by omega) (by omega) hx, rfl⟩
    · obtain ⟨z, h7, h8⟩ := h4.bytes.get j x hx
      rw [show cs[j]? = some z from h7] at hy; cases hy; exact h8
  have hm1 : MR X m { m' with allocs := m'.allocs.set id { a with bytes := Mem.writeAt cs (b + o - a.base) (noughts s) } } :=
    ⟨by rw [hm.eq], hm.allocs.setRight ha ⟨rfl, hbs, h4.wf, h4.lt⟩, hm.limit⟩
  refine ⟨_, ?_, hm1, ?_⟩
  · unfold Mem.storeBytes
    simp only [List.length_replicate, hc, bind, Except.bind, h3, hr]
    rfl
  · obtain ⟨off, hc'⟩ := h.check hm1 hs h1 h2
    obtain ⟨a2, ha2, -, -, -, -, -, -, rfl⟩ := Mem.check_some hc'
    have hlt := (List.getElem?_eq_some_iff.1 h3).1
    unfold Mem.loadBytes
    simp only [hc', bind, Except.bind]
    simp only [List.getElem?_set_self hlt] at ha2 ⊢
    cases ha2
    have := Mem.readAt_writeAt cs (noughts s) (b + o - a.base) hin
    rw [List.length_replicate] at this
    exact congrArg Except.ok this

theorem encodeInt_noughts (s : Nat) : Mem.encodeInt s 0 = noughts s := by
  have h : ∀ n, Mem.leBytes n 0 = List.replicate n 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Mem.leBytes, Nat.zero_div, ih]; rfl
  unfold Mem.encodeInt
  rw [Int.zero_emod, Int.toNat_zero, h, List.map_replicate]

theorem encodePtr_noughts (s : Nat) : Mem.encodePtr s .null = noughts s := by
  have h : ∀ n, Mem.leBytes n 0 = List.replicate n 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Mem.leBytes, Nat.zero_div, ih]; rfl
  unfold Mem.encodePtr
  show (Mem.leBytes s 0).map _ = _
  rw [h, List.map_replicate]; rfl

theorem byteValues_noughts : ∀ s, Mem.byteValues (noughts s) = .ok (List.replicate s 0)
  | 0 => rfl
  | s + 1 => by
    show (do return 0 :: (← Mem.byteValues (noughts s)) : Except UB (List UInt8)) = _
    rw [byteValues_noughts s]; rfl

theorem leValue_noughts : ∀ s, Mem.leValue (List.replicate s 0) = 0
  | 0 => rfl
  | s + 1 => by rw [List.replicate_succ, Mem.leValue, leValue_noughts s]; rfl

variable {ctx : Ctx Stmt} {F : List (AllocId × FunDef)}

/-- An lvalue designates the bytes from `b + o` on, whatever zeros have been stored. -/
def Points (X : Nat) (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) (env : C.Env) (id : AllocId) (b : Nat) (m : Mem) (lv : Expr) (o : Nat) : Prop :=
  ∀ m', MR X m m' → Goes (fun f => evalLv (other ctx F) env f lv) m' (.ok (⟨.alloc id, b + o⟩, m'))

/-- The expression stores zeros to unassigned bytes. -/
def Stores (X : Nat) (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) (env : C.Env) (m : Mem) (e : Expr) : Prop :=
  ∀ m', MR X m m' → ∃ v m1', Goes (fun f => evalRv (other ctx F) env f e) m' (.ok (v, m1')) ∧ MR X m m1'

theorem collect_mem {α β : Type} {f : α → Option (List β)} : ∀ {l : List α} {r : List β}, collect f l = some r →
    ∀ e ∈ r, ∃ a ∈ l, ∃ x, f a = some x ∧ e ∈ x
  | [], r, h, e, he => by cases h; cases he
  | a :: l, r, h, e, he => by
    unfold collect at h
    split at h
    · rename_i x y h1 h2
      cases h
      rcases List.mem_append.1 he with h3 | h3
      · exact ⟨a, by simp, x, h1, h3⟩
      · obtain ⟨c, h4, h5⟩ := collect_mem h2 e h3
        exact ⟨c, by simp [h4], h5⟩
    · cases h

theorem bind_run {α β : Type} {x : Act α} {f : α → Act β} {m m1 : Mem} {a : α} {r : Except Fault (β × Mem)}
    (h : x m = .ok (a, m1)) (h' : f a m1 = r) : (x >>= f) m = r := by
  show (do let (a, m1) ← x m; f a m1) = r
  rw [h]; exact h'

theorem stores_zero {env : C.Env} (hf : Fresh X id b S A m) {t : CType} {lv z : Expr} {v : Value} {o s : Nat}
    (hp : Points X ctx F env id b m lv o) (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) (h0 : o + s ≤ S) (h1 : o % s = 0) (h2 : A % s = 0)
    (hz : ∀ m', Goes (fun f => evalRv (other ctx F) env f z) m' (.ok (v, m')))
    (he : ∀ m', encodeVal (other ctx F) t s v m' = .ok (noughts s, m'))
    (hd : ∀ {m1' p}, m1'.loadBytes p s s = .ok (noughts s) → ∃ w, loadVal (other ctx F) t p m1' = .ok (w, m1')) :
    Stores X ctx F env m (.assign t lv z) := by
  intro m' hm
  obtain ⟨m1', h3, h4, h5⟩ := hf.store hm h0 h1 h2
  obtain ⟨w, h6⟩ := hd h5
  refine ⟨w, m1', Goes.succ ?_, h4⟩
  have hst : storeVal (other ctx F) t ⟨.alloc id, b + o⟩ v m' = .ok ((), m1') := by
    rw [storeVal_eq]
    refine bind_run (a := (s, s)) (m1 := m') (by unfold sizeAlignOf; simp only [hs]; rfl) ?_
    refine bind_run (he m') ?_
    refine bind_run (a := m') (m1 := m') rfl ?_
    exact bind_run (a := m1') (m1 := m') (by rw [h3]; rfl) rfl
  have hr : ∀ f, evalRv (other ctx F) env (f + 1) (.assign t lv z) = (do
      let p ← evalLv (other ctx F) env f lv
      let v ← evalRv (other ctx F) env f z
      act (assignVal (other ctx F) t p v)) := fun f => by rw [evalRv]
  simp only [hr]
  exact (hp m' hm).bind ((hz m').bind (.const (act_ok.2 (bind_run hst h6))))

theorem goes_const {env : C.Env} {k : IntKind} {x : Int} (hk : ctx.dm.inRange k x) (m' : Mem) :
    Goes (fun f => evalRv (other ctx F) env f (.intConst k x)) m' (.ok (.int k x, m')) := by
  refine Goes.succ ?_
  simp only [evalRv]
  refine .const (act_ok.2 ?_)
  unfold Interp.constVal
  simp only [hk, decide_true, ↓reduceIte]; rfl

theorem goes_null {env : C.Env} {t : CType} (m' : Mem) :
    Goes (fun f => evalRv (other ctx F) env f (.nullPtr t)) m' (.ok (.ptr .null, m')) := by
  refine Goes.succ ?_
  simp only [evalRv]
  exact .const rfl

theorem decodeInt_noughts (dm : DataModel) (k : IntKind) (s : Nat) : Mem.decodeInt dm k (noughts s) = .ok 0 := by
  unfold Mem.decodeInt
  rw [byteValues_noughts]
  simp only [bind, Except.bind, leValue_noughts]
  split
  · rfl
  · show Except.ok (dm.convert k 0) = _; rw [convert_zero]

theorem decodeIntVal_noughts (dm : DataModel) (k : IntKind) (s : Nat) : decodeIntVal dm k (noughts s) = .ok (.int k 0) := by
  have h : Mem.byteTag dm k (noughts s) = none := by
    match s with
    | 0 => rfl
    | 1 => rfl
    | s + 2 => rfl
  unfold decodeIntVal
  rw [h, ite_self]
  simp only [decodeInt_noughts]; rfl

theorem decodePtr_noughts (m : Mem) (s : Nat) : m.decodePtr (noughts s) = .ok .null := by
  unfold Mem.decodePtr
  rw [byteValues_noughts]
  simp only [bind, Except.bind, leValue_noughts]
  cases s with
  | zero => rfl
  | succ s =>
    rw [show noughts (s + 1) = .byte 0 .empty :: noughts s from rfl]
    dsimp only
    rw [ite_eq_left]
    · rfl
    · rw [List.all_eq_true]; intro x hx; rw [List.eq_of_mem_replicate hx]; rfl

theorem load_int {k : IntKind} {p : Pointer} {m' : Mem}
    (hl : m'.loadBytes p (ctx.dm.sizeOf k) (ctx.dm.sizeOf k) = .ok (noughts (ctx.dm.sizeOf k))) :
    loadVal (other ctx F) (.int k) p m' = .ok (.int k 0, m') := by
  unfold loadVal
  refine bind_run (a := (ctx.dm.sizeOf k, ctx.dm.sizeOf k)) (m1 := m') rfl ?_
  refine bind_run (a := m') (m1 := m') rfl ?_
  refine bind_run (a := noughts (ctx.dm.sizeOf k)) (m1 := m') (by rw [hl]; rfl) ?_
  dsimp only
  rw [decodeIntVal_noughts]; rfl

theorem load_ptr {q : Quals} {u : CType} {p : Pointer} {m' : Mem}
    (hl : m'.loadBytes p ctx.dm.sizeofPointer ctx.dm.sizeofPointer = .ok (noughts ctx.dm.sizeofPointer)) :
    loadVal (other ctx F) (.pointer q u) p m' = .ok (.ptr .null, m') := by
  unfold loadVal
  refine bind_run (a := (ctx.dm.sizeofPointer, ctx.dm.sizeofPointer)) (m1 := m') rfl ?_
  refine bind_run (a := m') (m1 := m') rfl ?_
  refine bind_run (a := noughts ctx.dm.sizeofPointer) (m1 := m') (by rw [hl]; rfl) ?_
  dsimp only
  exact bind_run (a := .null) (m1 := m') (by rw [decodePtr_noughts]; rfl) rfl

/-- The members of an aggregate designate its parts. -/
theorem Points.member {env : C.Env} {lv : Expr} {o mo : Nat} {k : CompositeKind} {tag f : String} {mt : CType}
    (hf : Fresh X id b S A m) (hX : X = 2 ^ (8 * ctx.dm.sizeofPointer))
    (hp : Points X ctx F env id b m lv o) (hm : memberOffset? ctx.tenv k tag f = some (mo, mt)) (hle : o + mo ≤ S) :
    Points X ctx F env id b m (.member lv k tag f) (o + mo) := by
  intro m' hr
  refine Goes.succ ?_
  simp only [evalLv]
  refine (hp m' hr).bind (.const (act_ok.2 ?_))
  obtain ⟨a, ha, -, -, -, hb, he, -⟩ := hf.at_
  obtain ⟨cs, -, h4⟩ := hr.get ha
  have := h4.lt
  unfold memberPtr
  simp only [hm]
  have e : (b + o + mo) % 2 ^ (8 * ctx.dm.sizeofPointer) = b + (o + mo) := by
    rw [Nat.mod_eq_of_lt (by rw [← hX]; omega)]; omega
  show Except.ok (({ prov := .alloc id, addr := (b + o + mo) % 2 ^ (8 * ctx.dm.sizeofPointer) } : Pointer), m') = _
  rw [e]

/-- The elements of an array designate its parts. -/
theorem Points.elem {env : C.Env} {lv : Expr} {o s a i : Nat} {e : CType} (hf : Fresh X id b S A m)
    (hp : Points X ctx F env id b m lv o) (hs : sizeAlign ctx.dm ctx.tenv e = some (s, a))
    (hi : ctx.dm.inRange (Elab.ptrdiffKind ctx.dm) i) (hle : o + i * s ≤ S) :
    Points X ctx F env id b m (Elab.elemLv ctx.dm e lv i) (o + i * s) := by
  intro m' hr
  unfold Elab.elemLv
  refine Goes.succ ?_
  simp only [evalLv]
  have h1 : Goes (fun f => evalRv (other ctx F) env f (.decay lv)) m' (.ok (.ptr ⟨.alloc id, b + o⟩, m')) := by
    refine Goes.succ ?_
    simp only [evalRv]
    exact (hp m' hr).bind (.const rfl)
  obtain ⟨c, ha, hl, hk, -, hb, he, -⟩ := hf.at_
  obtain ⟨cs, h3, -⟩ := hr.get ha
  have h2 : m'.ptrAdd ⟨.alloc id, b + o⟩ i s = .ok ⟨.alloc id, b + (o + i * s)⟩ := by
    unfold Mem.ptrAdd Mem.objectOf
    simp only [h3, hl, hk, bind, Except.bind]
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    dsimp only
    rw [ite_eq_right (by omega)]
    have : ((b + o : Nat) : Int) + (i : Int) * (s : Int) = ((b + (o + i * s) : Nat) : Int) := by push_cast; omega
    rw [this, ite_eq_right (by omega)]
    simp only [Int.toNat_natCast]; rfl
  have h4 : Goes (fun f => evalRv (other ctx F) env f (.ptrAdd e (.decay lv) (.intConst (Elab.ptrdiffKind ctx.dm) i))) m'
      (.ok (.ptr ⟨.alloc id, b + (o + i * s)⟩, m')) := by
    refine Goes.succ ?_
    simp only [evalRv]
    refine h1.bind (Goes.bind (b := ⟨.alloc id, b + o⟩) (m1 := m') (.const rfl) ((goes_const hi m').bind (.const (act_ok.2 ?_))))
    unfold ptrAddVal
    refine bind_run (a := (i : Int)) (m1 := m') rfl ?_
    refine bind_run (a := (s, a)) (m1 := m') (by unfold sizeAlignOf; simp only [hs]; rfl) ?_
    refine bind_run (a := m') (m1 := m') rfl ?_
    exact bind_run (a := ⟨.alloc id, b + (o + i * s)⟩) (m1 := m') (by rw [Mem.move_of h2]; rfl) rfl
  exact h4.bind (.const rfl)

/-- The assignments that `zeros` gives store zeros. -/
theorem zeros_stores {env : C.Env} (hf : Fresh X id b S A m) (hX : X = 2 ^ (8 * ctx.dm.sizeofPointer)) :
    ∀ (n : Nat) (t : CType) (lv : Expr) (o : Nat) (es : List Expr), zeros ctx.dm ctx.tenv S A n t lv o = some es →
      Points X ctx F env id b m lv o → ∀ e ∈ es, Stores X ctx F env m e
  | 0, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, t, lv, o, es, h, hp, e, he => by
    unfold zeros at h
    split at h
    · rename_i k
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3, h4⟩ := hc
        cases h; rw [List.mem_singleton] at he; subst he
        refine stores_zero hf hp rfl h1 h2 h3 (goes_const h4) (fun m' => ?_) fun {m1' p} hl => ⟨_, load_int hl⟩
        show (Except.ok (Mem.encodeInt (ctx.dm.sizeOf k) (ctx.dm.convert k 0), m') : Except Fault _) = _
        rw [convert_zero, encodeInt_noughts]
      · cases h
    · rename_i q u
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := hc
        cases h; rw [List.mem_singleton] at he; subst he
        refine stores_zero hf hp rfl h1 h2 h3 goes_null (fun m' => ?_) fun {m1' p} hl => ⟨_, load_ptr hl⟩
        show (Except.ok (Mem.encodePtr ctx.dm.sizeofPointer .null, m') : Except Fault _) = _
        rw [encodePtr_noughts]
      · cases h
    · rename_i u len
      split at h
      · rename_i s a hs
        split at h
        · rename_i hc
          obtain ⟨i, hi, x, h1, h2⟩ := collect_mem h e he
          split at h1
          · rename_i hr
            have hlt := List.mem_range.1 hi
            have hle : i * s + s ≤ len * s := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s hlt
            exact zeros_stores hf hX n u _ _ x h1 (hp.elem hf hs hr (by omega)) e h2
          · cases h1
        · cases h
      · cases h
    · rename_i k tag
      split at h
      · obtain ⟨mb, -, x, h1, h2⟩ := collect_mem h e he
        split at h1
        · rename_i mo mt hm
          split at h1
          · rename_i hle
            exact zeros_stores hf hX n mt _ _ x h1 (hp.member hf hX hm hle) e h2
          · cases h1
        · cases h1
      · cases h
    · cases h

/-! ## The declaration -/

/-- Where the declaration of `x` is reached, its object is unassigned after that. -/
theorem uninit_fresh {env : C.Env} {x : Ident} {t : CType} {m m1 : Mem} {u : Unit} {S A : Nat} (hs : sizeAlign ctx.dm ctx.tenv t = some (S, A))
    (hA : 0 < A) (hw : m.WF) (h : uninitVar ctx env x t m = .ok (u, m1)) :
    ∃ id b, (env.lookup x <|> ctx.globals.lookup x) = some ⟨.alloc id, b⟩ ∧ Fresh X id b S A m1 := by
  unfold uninitVar uninitAt at h
  obtain ⟨p, m2, h1, h2⟩ := bind_ok h
  have h3 : (env.lookup x <|> ctx.globals.lookup x) = some p ∧ m2 = m := by
    unfold lookupVar at h1
    cases hq : (env.lookup x <|> ctx.globals.lookup x) with
    | none => simp only [hq] at h1; cases h1
    | some q => simp only [hq] at h1; cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨h3, rfl⟩ := h3
  obtain ⟨r, m3, h4, h5⟩ := bind_ok h2
  obtain ⟨h12, rfl⟩ := sizeAlignOf_ok h4
  rw [hs] at h12; cases h12
  obtain ⟨m4, m5, h6, h7⟩ := bind_ok h5
  cases h6
  obtain ⟨m6, m7, h8, h9⟩ := bind_ok h7
  obtain ⟨h8, rfl⟩ := liftUB_ok h8
  cases h9
  obtain ⟨⟨id, off⟩, h10, h11⟩ := ok_bind h8
  obtain ⟨a, ha, hp, hl, hk, hb, he, hal, rfl⟩ := Mem.check_some h10
  dsimp only at h11
  rw [ha] at h11
  dsimp only at h11
  split at h11
  · cases h11
  rename_i hr
  cases h11
  have hst : (staleBytes t S).length = S := by simp [staleBytes]
  rw [hst] at he
  have hlen : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  refine ⟨id, p.addr, by rw [h3, ← hp], ⟨{ a with bytes := _ }, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, hl, hk,
    by simpa using hr, hb, he, fun j c h1 h2 h3 => ?_⟩, ?_⟩
  · dsimp only at h1 h2 h3
    rw [writeAt_get (by rw [hst, hlen]; omega), hst, ite_eq_left ⟨h1, h2⟩] at h3
    unfold staleBytes at h3
    rw [List.getElem?_replicate] at h3
    split at h3
    · cases h3; split
      · exact .inr rfl
      · exact .inl rfl
    · cases h3
  · rcases Nat.eq_zero_or_pos (p.addr % A) with h | h
    · exact h
    · exact absurd ⟨by omega, by omega⟩ hal

theorem MR.wf {m m' : Mem} (h : MR X m m') : m.WF := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨b, -, hb⟩ := h.allocs.get i _ (List.getElem?_eq_getElem hi)
  exact hb.wf

/-- The assignments of 0, one after the other. -/
theorem goes_zeros {env : C.Env} {es : List Expr} (h : ∀ e ∈ es, Stores X ctx F env m e) : ∀ m', MR X m m' →
    ∃ m1', Goes (fun f => execStmt (other ctx F) env f (es.foldr (fun e s => .seq (.expr e) s) .skip) none) m' (.ok (.normal, m1')) ∧
      MR X m m1' := by
  induction es with
  | nil =>
    intro m' hm
    refine ⟨m', Goes.succ ?_, hm⟩
    simp only [List.foldr_nil, execStmt]
    exact Goes.bind (b := .normal) (m1 := m') (.const rfl) (.const rfl)
  | cons e es ih =>
    intro m' hm
    obtain ⟨v, m2, h1, h2⟩ := h e (by simp) m' hm
    obtain ⟨m3, h3, h4⟩ := ih (fun e he => h e (by simp [he])) m2 h2
    refine ⟨m3, Goes.succ ?_, h4⟩
    have h5 : Goes (fun f => execStmt (other ctx F) env f (.expr e) none) m' (.ok (.normal, m2)) := by
      refine Goes.succ ?_
      simp only [execStmt]
      exact Goes.bind (h1.bind (b := v) (.const rfl)) (.const rfl)
    simp only [List.foldr_cons, execStmt]
    exact Goes.bind (Goes.bind h5 (by dsimp only; exact h3)) (.const rfl)

/-- The declaration of an object that is set to 0. -/
theorem ref_put_uninit {env : C.Env} {x : Ident} {t : CType} {es : List Expr} (hX : X = 2 ^ (8 * ctx.dm.sizeofPointer))
    (hz : zeroVar ctx.dm ctx.tenv x t = some es) :
    RefM X OR (do act (uninitVar ctx env x t); pure .normal) fun f =>
      execStmt (other ctx F) env f (.seq (.uninit x t) (es.foldr (fun e s => .seq (.expr e) s) .skip)) none := by
  intro m m' o m1 hm hc
  unfold zeroVar at hz
  split at hz
  · rename_i S A hs
    split at hz
    · rename_i z h0
      split at hz
      · rename_i hA
        cases hz
        have hc : (do let (u, m2) ← act (uninitVar ctx env x t) m; (pure .normal : M Outcome) m2) = .ok (o, m1) := hc
        cases h1 : act (uninitVar ctx env x t) m with
        | error e => rw [h1] at hc; cases hc
        | ok r =>
          obtain ⟨u, m2⟩ := r
          rw [h1] at hc; cases hc
          have h1 := act_ok.1 h1
          obtain ⟨u', m2', h2, h3, -⟩ := (ref_uninitVar (F := F)).run m m' u m1 hm h1
          have h5 : Goes (fun f => execStmt (other ctx F) env f (.uninit x t) none) m' (.ok (.normal, m2')) := by
            refine Goes.succ ?_
            simp only [execStmt]
            exact Goes.bind (Goes.bind (b := u') (.const (act_ok.2 h2)) (.const rfl)) (.const rfl)
          obtain ⟨id, b, h6, h7⟩ := uninit_fresh (X := X) hs hA.1 hm.wf h1
          have hp : Points X ctx F env id b m1 (.var x) 0 := by
            intro m3 h8
            refine Goes.succ ?_
            simp only [evalLv]
            refine .const (act_ok.2 ?_)
            unfold lookupVar
            dsimp only
            rw [h6]; rfl
          obtain ⟨m3', h8, h9⟩ := goes_zeros (zeros_stores h7 hX _ _ _ _ _ h0 hp) m2' h3
          refine ⟨.normal, m3', Goes.succ ?_, h9, .refl _⟩
          simp only [execStmt]
          exact Goes.bind (Goes.bind h5 (by dsimp only; exact h8)) (.const rfl)
      · cases hz
    · cases hz
  · cases hz

end

/-! ## The simulation -/

/-- The evaluation functions of the interpreter, with the fuel `n` for the first run. -/
structure ZAll (X : Nat) (ctx : Ctx Stmt) (F : List (AllocId × FunDef)) (n : Nat) : Prop where
  lv : ∀ env e, RefM X Eq (evalLv ctx env n e) fun f => evalLv (other ctx F) env f e
  rv : ∀ env e, RefM X VR (evalRv ctx env n e) fun f => evalRv (other ctx F) env f e
  args : ∀ env es, RefM X (Rs VR) (evalArgs ctx env n es) fun f => evalArgs (other ctx F) env f es
  call : ∀ t {v w vs ws}, VR v w → Rs VR vs ws → RefM X VR (callFun ctx n t v vs) fun f => callFun (other ctx F) f t w ws
  stmt : ∀ env s tgt xs, RefM X OR (execStmt ctx env n s tgt) fun f =>
    execStmt (other ctx F) env f (put ctx.dm ctx.tenv xs s) tgt

section

variable {X : Nat} {ctx : Ctx Stmt} {F : List (AllocId × FunDef)} {n : Nat}

theorem zAll_lv (ih : ZAll X ctx F n) (env : C.Env) (e : Expr) :
    RefM X Eq (evalLv ctx env (n + 1) e) fun f => evalLv (other ctx F) env f e := by
  refine .succ ?_
  cases e with
  | var x => simp only [evalLv]; exact .act ref_lookupVar
  | deref e => simp only [evalLv]; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_asPtr h)
  | member e k t f => simp only [evalLv]; exact .bind (ih.lv _ _) fun _ _ h => by subst h; exact .act ref_memberPtr
  | _ => simp only [evalLv]; exact .stuck

theorem zAll_rv (ih : ZAll X ctx F n) (env : C.Env) (e : Expr) :
    RefM X VR (evalRv ctx env (n + 1) e) fun f => evalRv (other ctx F) env f e := by
  refine .succ ?_
  cases e with
  | intConst => simp only [evalRv]; exact .act ref_constVal
  | nullPtr => simp only [evalRv]; exact .pure (.refl _)
  | load => simp only [evalRv]; exact .bind (ih.lv _ _) fun _ _ h => by subst h; exact .act ref_loadVal
  | addrOf => simp only [evalRv]; exact .bind (ih.lv _ _) fun _ _ h => by subst h; exact .pure (.refl _)
  | decay => simp only [evalRv]; exact .bind (ih.lv _ _) fun _ _ h => by subst h; exact .pure (.refl _)
  | funcAddr => simp only [evalRv]; exact .act ref_funcVal
  | unop => simp only [evalRv]; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_unopVal h)
  | lnot => simp only [evalRv]; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_lnotVal h)
  | binop =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_asIntOf h)) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_binopVal h)
  | cmp =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_asIntOf h)) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_cmpVal h)
  | ptrCmp =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_asPtr h)) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_ptrCmpVal h)
  | ptrAdd =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_asPtr h)) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_ptrAddVal h)
  | ptrDiff =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_asPtr h)) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_ptrDiffVal h)
  | cast => simp only [evalRv]; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_castVal h)
  | logAnd =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun _ _ h => ?_
    subst h; exact .ite (fun _ => .bind (ih.rv _ _) fun _ _ h => .act (ref_truthVal h)) fun _ => .pure (.refl _)
  | logOr =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun _ _ h => ?_
    subst h; exact .ite (fun _ => .pure (.refl _)) fun _ => .bind (ih.rv _ _) fun _ _ h => .act (ref_truthVal h)
  | cond =>
    simp only [evalRv]
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun _ _ h => ?_
    subst h; exact ih.rv _ _
  | assign =>
    simp only [evalRv]
    refine .bind (ih.lv _ _) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_assignVal h)
  | assignOp =>
    simp only [evalRv]
    refine .bind (ih.lv _ _) fun _ _ h => ?_
    subst h
    exact .bind (ih.rv _ _) fun _ _ h => .bind (.act ref_loadVal) fun _ _ h' => .act (ref_assignOpVal h' h)
  | ptrAssignAdd =>
    simp only [evalRv]
    refine .bind (ih.lv _ _) fun _ _ h => ?_
    subst h
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act ref_loadPtr) fun _ _ h' => ?_
    subst h'; exact .act (ref_ptrAssignAddVal h)
  | vload => simp only [evalRv]; exact .bind (ih.lv _ _) fun _ _ h => by subst h; exact .act ref_volatileRead
  | vstore =>
    simp only [evalRv]
    refine .bind (ih.lv _ _) fun _ _ h => ?_
    subst h; exact .bind (ih.rv _ _) fun _ _ h => .act (ref_volatileWrite h)
  | comma => simp only [evalRv]; exact .bind (ih.rv _ _) fun _ _ _ => ih.rv _ _
  | call =>
    simp only [evalRv]
    exact .bind (ih.rv _ _) fun _ _ h => .bind (ih.args _ _) fun _ _ h' => ih.call _ h h'
  | _ => simp only [evalRv]; exact .stuck

theorem zAll_args (ih : ZAll X ctx F n) (env : C.Env) (es : List Expr) :
    RefM X (Rs VR) (evalArgs ctx env (n + 1) es) fun f => evalArgs (other ctx F) env f es := by
  refine .succ ?_
  cases es with
  | nil => simp only [evalArgs]; exact .pure .nil
  | cons e es =>
    simp only [evalArgs]
    exact .bind (ih.rv _ _) fun _ _ h => .bind (ih.args _ _) fun _ _ h' => .pure (.cons h h')

theorem zAll_call {T : FunDef → FunDef} (hF : FunsR ctx F T)
    (hT : ∀ f, ∃ xs, (T f).body = put ctx.dm ctx.tenv xs f.body) (ih : ZAll X ctx F n) (t : CType)
    {v w : Value} {vs ws : List Value} (h : VR v w) (hs : Rs VR vs ws) :
    RefM X VR (callFun ctx (n + 1) t v vs) fun f => callFun (other ctx F) f t w ws := by
  refine .succ ?_
  simp only [callFun]
  refine .bind (.act (ref_enterFun hF h hs)) fun a b h => ?_
  subst h
  obtain ⟨xs, hx⟩ := hT a.1
  dsimp only
  rw [hx]
  exact .bind (ih.stmt _ _ _ _) fun _ _ h => .act (ref_leaveFun hF h)

/-- After the body of a loop: the next iteration, or the end of the loop. -/
theorem refM_loop {o o' : Outcome} (h : OR o o') {c : M Outcome} {G : Nat → M Outcome} (hc : RefM X OR c G) :
    RefM X OR (match (generalizing := false) o with | .normal | .cont => c | .brk => pure .normal | o => pure o)
      fun f => match (generalizing := false) o' with | .normal | .cont => G f | .brk => pure .normal | o => pure o := by
  cases h with
  | ret h => exact .pure (.ret h)
  | refl => cases o <;> first | exact hc | exact .pure (.refl _)

theorem zAll_stmt (hX : X = 2 ^ (8 * ctx.dm.sizeofPointer)) (ih : ZAll X ctx F n) (env : C.Env) (s : Stmt) (tgt : Option Label) (xs : List Ident) :
    RefM X OR (execStmt ctx env (n + 1) s tgt) fun f => execStmt (other ctx F) env f (put ctx.dm ctx.tenv xs s) tgt := by
  have hseq : ∀ {o o' : Outcome} {b : Stmt}, OR o o' → RefM X OR (match (generalizing := false) o with | .normal => execStmt ctx env n b none | o => pure o)
      fun f => match (generalizing := false) o' with | .normal => execStmt (other ctx F) env f (put ctx.dm ctx.tenv xs b) none | o => pure o := by
    intro o o' b h
    cases h with
    | ret h => exact .pure (.ret h)
    | refl => cases o <;> first | exact ih.stmt _ _ _ _ | exact .pure (.refl _)
  have hsw : ∀ {o o' : Outcome}, OR o o' → RefM X OR (match (generalizing := false) o with | .brk => pure .normal | o => pure o)
      fun _ => match (generalizing := false) o' with | .brk => pure .normal | o => pure o := by
    intro o o' h
    cases h with
    | ret h => exact .pure (.ret h)
    | refl => cases o <;> exact .pure (.refl _)
  by_cases hu : ∃ x t, s = .uninit x t
  · obtain ⟨x, t, rfl⟩ := hu
    cases tgt with
    | some l =>
      intro m m' a m1 hm hc
      simp only [execStmt] at hc
      cases hc
    | none =>
      have e : execStmt ctx env (n + 1) (.uninit x t) none = (do act (uninitVar ctx env x t); pure .normal) := by
        simp only [execStmt, bind_assoc, pure_bind]
      rw [e]
      unfold put
      split
      · rename_i z hz
        split at hz
        · exact ref_put_uninit hX hz
        · cases hz
      · refine .succ ?_
        have e' : ∀ f, execStmt (other ctx F) env (f + 1) (.uninit x t) none = (do act (uninitVar (other ctx F) env x t); pure .normal) := by
          intro f
          simp only [execStmt, bind_assoc, pure_bind]
        simp only [e']
        exact .bind (.act ref_uninitVar) fun _ _ _ => .pure (.refl _)
  have hu : ∀ x t, s ≠ .uninit x t := fun x t h => hu ⟨x, t, h⟩
  -- the `goto`s to a label in the statement
  have hgo : ∀ {o o' : Outcome}, OR o o' →
      RefM X OR (match (generalizing := false) o with | .goto l => if s.catches l then execStmt ctx env n s (some (.named l)) else pure o | o => pure o)
        fun f => match (generalizing := false) o' with
          | .goto l => if (put ctx.dm ctx.tenv xs s).catches l then
              execStmt (other ctx F) env f (put ctx.dm ctx.tenv xs s) (some (.named l)) else pure o'
          | o => pure o := by
    intro o o' h
    cases h with
    | ret h => exact .pure (.ret h)
    | refl =>
      cases o with
      | goto l =>
        dsimp only
        rw [catches_put _ _ hu]
        exact .ite (fun _ => ih.stmt _ _ _ _) fun _ => .pure (.refl _)
      | _ => exact .pure (.refl _)
  refine .succ ?_
  cases s with
  | uninit x t => exact absurd rfl (hu x t)
  | skip =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .pure (.refl _)
    · exact .stuck
  | expr e =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .bind (ih.rv _ _) fun _ _ _ => .pure (.refl _)
    · exact .stuck
  | seq a b =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .bind (ih.stmt _ _ _ _) fun _ _ h => hseq h
    · simp only [hasLabel_put]
      exact .ite (fun _ => .bind (ih.stmt _ _ _ _) fun _ _ h => hseq h) fun _ => ih.stmt _ _ _ _
  | ite c a b =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun x y h => ?_
      subst h
      cases x
      · exact ih.stmt _ _ _ _
      · exact ih.stmt _ _ _ _
    · simp only [hasLabel_put]
      split
      · exact ih.stmt _ _ _ _
      · exact ih.stmt _ _ _ _
  | «while» c b =>
    have hw := fun tgt => ih.stmt env (.while c b) tgt xs
    simp only [put] at hw
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun x y h => ?_
      subst h
      exact .ite (fun _ => .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h (hw _)) fun _ => .pure (.refl _)
    · exact .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h (hw _)
  | doWhile b c =>
    have hw := fun tgt => ih.stmt env (.doWhile b c) tgt xs
    simp only [put] at hw
    simp only [put, execStmt] at hgo ⊢
    refine .bind ?_ fun _ _ h => hgo h
    refine .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h ?_
    refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun x y h => ?_
    subst h
    exact .ite (fun _ => hw _) fun _ => .pure (.refl _)
  | «for» c st b =>
    have hw := fun tgt => ih.stmt env (.for c st b) tgt xs
    simp only [put] at hw
    have hst : RefM X OR
        (match (generalizing := false) st with
          | some e => do let _ ← evalRv ctx env n e; execStmt ctx env n (.for c st b) none
          | none => execStmt ctx env n (.for c st b) none)
        fun f => match (generalizing := false) st with
          | some e => do let _ ← evalRv (other ctx F) env f e; execStmt (other ctx F) env f (.for c st (put ctx.dm ctx.tenv xs b)) none
          | none => execStmt (other ctx F) env f (.for c st (put ctx.dm ctx.tenv xs b)) none := by
      cases st with
      | none => exact hw _
      | some e => exact .bind (ih.rv _ _) fun _ _ _ => hw _
    cases c with
    | none =>
      cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
      · exact .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h hst
      · exact .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h hst
    | some c =>
      cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
      · refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_truth h)) fun x y h => ?_
        subst h
        exact .ite (fun _ => .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h hst) fun _ => .pure (.refl _)
      · exact .bind (ih.stmt _ _ _ _) fun _ _ h => refM_loop h hst
  | «break» =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .pure (.refl _)
    · exact .stuck
  | «continue» =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .pure (.refl _)
    · exact .stuck
  | «return» e =>
    cases tgt <;> cases e <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .pure (.refl _)
    · exact .bind (ih.rv _ _) fun _ _ h => .pure (.ret h)
    · exact .stuck
    · exact .stuck
  | block ds b =>
    simp only [put, execStmt] at hgo ⊢
    refine .bind ?_ fun _ _ h => hgo h
    refine .bind (.act ref_allocObjects) fun _ _ h => ?_
    subst h
    exact .bind (ih.stmt _ _ _ _) fun _ _ h => .bind (.act ref_killAll) fun _ _ _ => .pure h
  | labeled l b =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact ih.stmt _ _ _ _
    · exact ih.stmt _ _ _ _
  | switch k e b =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · refine .bind (ih.rv _ _) fun _ _ h => .bind (.act (ref_switchTarget (fun l => hasLabel_put b l) (caseLabels_put b) h)) fun x y h => ?_
      subst h
      cases x with
      | none => exact .pure (.refl _)
      | some l => exact .bind (ih.stmt _ _ _ _) fun _ _ h => hsw h
    · exact .bind (ih.stmt _ _ _ _) fun _ _ h => hsw h
  | goto l =>
    cases tgt <;> simp only [put, execStmt] at hgo ⊢ <;> refine .bind ?_ fun _ _ h => hgo h
    · exact .pure (.refl _)
    · exact .stuck

theorem zAll {T : FunDef → FunDef} (hX : X = 2 ^ (8 * ctx.dm.sizeofPointer)) (hF : FunsR ctx F T)
    (hT : ∀ f, ∃ xs, (T f).body = put ctx.dm ctx.tenv xs f.body) : ∀ n, ZAll X ctx F n
  | 0 => by
    constructor <;> intros
    · rw [evalLv]; exact .throw
    · rw [evalRv]; exact .throw
    · rw [evalArgs]; exact .throw
    · rw [callFun]; exact .throw
    · rw [execStmt]; exact .throw
  | n + 1 =>
    have ih := zAll hX hF hT n
    ⟨zAll_lv ih, zAll_rv ih, zAll_args ih, fun t _ _ _ _ h hs => zAll_call hF hT ih t h hs, zAll_stmt hX ih⟩

end

/-- **A program that returns a value returns the same with some objects set to 0**, and has the same
events (§5.1.2.3p6): the call of a function, from the same memory. -/
theorem callFun_zero {ctx : Ctx Stmt} {xs : List (Ident × Ident)} {n : Nat} {t : CType} {v r : Value} {m m1 : Mem}
    (hw : m.WF) (hb : ∀ a ∈ m.allocs, a.base + a.size < 2 ^ (8 * ctx.dm.sizeofPointer)) (hl : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer))
    (h : callFun ctx n t v [] m = .ok (r, m1)) :
    ∃ k r' m1', callFun (other ctx (ctx.funcs.map fun f => (f.1, putFun ctx.dm ctx.tenv xs f.2))) k t v [] m = .ok (r', m1') ∧
      m1'.events = m1.events ∧ VR r r' := by
  have hF : FunsR ctx (ctx.funcs.map fun f => (f.1, putFun ctx.dm ctx.tenv xs f.2)) (putFun ctx.dm ctx.tenv xs) := by
    refine ⟨fun id f h => ?_, fun f => rfl⟩
    generalize ctx.funcs = l at h
    induction l with
    | nil => cases h
    | cons a l ih =>
      simp only [List.map_cons, List.lookup] at h ⊢
      split at h
      · cases h; rfl
      · exact ih h
  have hm : MR (2 ^ (8 * ctx.dm.sizeofPointer)) m m :=
    ⟨rfl, .of_get rfl fun i a b h1 h2 => by
      rw [h1] at h2; cases h2
      have ha := List.mem_of_getElem? h1
      exact ⟨rfl, .refl .refl _, hw a ha, hb a ha⟩, hl⟩
  obtain ⟨r', m1', ⟨N, h1⟩, h2, h3⟩ := (zAll rfl hF (fun f => ⟨_, rfl⟩) n).call t (.refl v) .nil m m r m1 hm h
  exact ⟨N, r', m1', h1 N (Nat.le_refl _), h2.events, h3⟩

end safecc.Front.Guard.Zero
