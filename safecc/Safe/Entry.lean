-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Still

/-!
# The safe profile: pointers that move, where they come into scope

A block and a function put new objects in scope (§6.2.1p4). Which of its pointers move,
and which of its integer objects these may be related to, the check decides there
(`moveVars`, `moveParams`), and the ghost typing gives their objects the types that say
that no pointer points to them (`Typing.tag`). Where the block is left, what the facts say of
its objects is gone (`Scope.prune`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp

variable [PtrInv] {ctx : Ctx Stmt} {funs : List FunDef} {Θ Θ' : Typing} {N : Nat}

/-! ## The typing -/

/-- The typing with the type `T` for the allocation `id`. -/
def Typing.tag (Θ : Typing) (id : AllocId) (T : CType) : Typing :=
  { Θ with ty := fun i => if i = id then T else Θ i }

omit [PtrInv] in
theorem Typing.tag_eq (Θ : Typing) (id : AllocId) (T : CType) : Θ.tag id T id = T := by
  show (if id = id then T else _) = T
  simp

omit [PtrInv] in
theorem Typing.tag_ne {Θ : Typing} {id i : AllocId} {T : CType} (h : i ≠ id) : Θ.tag id T i = Θ i := by
  show (if i = id then T else _) = _
  simp [h]

omit [PtrInv] in
/-- The ways an entry comes into scope (`Var.move`): as it was, as a pointer that
moves, as an integer object that no pointer points to and that is assigned, or as a cell. -/
theorem Var.move_cases (ms ns cs cl : List Ident) (kind : Ident → Option IntKind) (v : Var) :
    v.move ctx.dm ctx.tenv ms ns cs cl kind = v ∨
    (∃ q U fs, v.agg = some (.pointer q U) ∧ (isFn U = false ∧ isPtr U = false) ∧ v.out = false ∧ v.fn = false ∧
      v.move ctx.dm ctx.tenv ms ns cs cl kind = { v with cnt := some movName, mv := some fs } ∧
      (fs = [] ∨ (∃ c n, v.cnt = some c ∧ szOf c = some n ∧ fs = [.own n]) ∨
        ∃ c k, v.cnt = some c ∧ szOf c = none ∧ fs = [.lin c 0 none k 0 0])) ∨
    (v.agg = none ∧ v.move ctx.dm ctx.tenv ms ns cs cl kind = { v with fix := true, ro := false } ∧ (v.ro = false ∨ v.frozen = true)) ∨
    ∃ q U, v.agg = some (.pointer q U) ∧ cl.contains v.name = true ∧ v.out = false ∧ v.fn = false ∧
      v.cnt = none ∧ okType ctx.dm ctx.tenv depth (cellTy q U) = true ∧ smallTy ctx.dm ctx.tenv (cellTy q U) = true ∧
      v.move ctx.dm ctx.tenv ms ns cs cl kind = { v with agg := some (cellTy q U), ro := false } := by
  unfold Var.move
  split
  · rename_i q U hl
    split
    · rename_i hc
      exact .inr (.inr (.inr ⟨q, U, hl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, rfl⟩))
    split
    · rename_i hc
      refine .inr (.inl ⟨q, U, _, hl, ⟨hc.2.1, hc.2.2.1⟩, hc.2.2.2.1, hc.2.2.2.2, rfl, ?_⟩)
      split
      · rename_i n h
        obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        exact .inr (.inl ⟨c, n, h1, h2, rfl⟩)
      rename_i hnz
      split
      · rename_i c k h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨c', h1, h2⟩ := h
        rw [Option.map_eq_some_iff] at h2
        obtain ⟨k', -, h3⟩ := h2
        cases h3
        exact .inr (.inr ⟨c, k, h1, by simpa [h1] using hnz, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · rename_i hl
    split
    · rename_i hc
      exact .inr (.inr (.inl ⟨hl, rfl, hc.imp (·.2) (·.2)⟩))
    · exact .inl rfl
  · exact .inl rfl

omit [PtrInv] in
theorem Var.move_name (ms ns cs cl : List Ident) (kind : Ident → Option IntKind) (v : Var) :
    (v.move ctx.dm ctx.tenv ms ns cs cl kind).name = v.name := by
  rcases v.move_cases ms ns cs cl kind with e | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩ <;> rw [e]

/-- An object of pointer type as a cell (`cellTy`): room for a pointer is room for an array of one,
and if the object is assigned, the pointer it holds is as `PtrInv` says. -/
theorem CellP.cell {m : Mem} {id : AllocId} {p : Pointer} {q : Quals} {U : CType} {b : Nat → Bool}
    (h : CellP ctx.dm m id p) (h1 : ctx.dm.sizeofPointer ≠ 1) (hok : okType ctx.dm ctx.tenv depth (cellTy q U) = true)
    (hsm : smallTy ctx.dm ctx.tenv (cellTy q U) = true)
    (hb : b 0 = true → ∃ qv, HoldsP ctx.dm m id qv ∧ PtrInv.ok U q.const qv) :
    HoldsG ctx.dm ctx.tenv m (cellTy q U) b false id p := by
  obtain ⟨a, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
  have hw := okType_wf _ _ hok
  have hs : ∀ {o : Nat} {u : CType}, Scalar ctx.dm ctx.tenv (cellTy q U) o u → o = 0 ∧ u = .pointer q U := by
    intro o u h
    cases h with
    | elem hsz hi ht => cases ht; exact ⟨by rw [Nat.lt_one_iff.1 hi]; simp, rfl⟩
  have hu : ctx.dm.sizeOf .ulong = ctx.dm.sizeofPointer := by
    cases hw with
    | arr hw _ _ _ => cases hw with
      | ptr _ _ h => exact h
  have htk : (a.bytes.drop 0).take ctx.dm.sizeofPointer = a.bytes := by
    rw [List.drop_zero]; exact List.take_of_length_le (Nat.le_of_eq g7)
  have hfit : b 0 = true → Fits ctx.dm (.pointer q U) a.bytes := fun e => by
    obtain ⟨qv, ⟨a', ha', hby, hlt⟩, hi⟩ := hb e
    rw [g1] at ha'; cases ha'
    rw [hby]; exact Fits.ptr hu h1 hlt hi
  refine ⟨a, _, _, g1, g2, g3, g4, fun _ => g5, hok, by simp [cellTy, sizeAlign], g6, g7, g8, ⟨g9, hsm⟩,
    fun o k hl e => ?_, fun o q' U' hl e => ?_⟩
  · obtain ⟨u, hl', rfl⟩ := hl.toScalar
    obtain ⟨rfl, rfl⟩ := hs hl'
    simp only [scalarKind, hu, htk]
    exact (hfit e).2.1
  · obtain ⟨rfl, hu'⟩ := hs hl
    cases hu'
    rw [htk]
    exact (hfit e).2.2 _ _ rfl

/-- The object of an entry, with its new type. -/
theorem Slot.move {n : Nat} {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot ctx.dm ctx.tenv Θ n m v id p)
    (ms ns cs cl : List Ident) (kind : Ident → Option IntKind)
    (hty : Θ' id = (v.move ctx.dm ctx.tenv ms ns cs cl kind).gty) (hn : ∀ i, i < n → Θ' i = Θ i) (hc : Θ'.cnt = Θ.cnt) (hop : Θ'.op = Θ.op)
    (hfn : Θ'.fn = Θ.fn)
    (hw : v.agg = none → v.ro = true → ∀ a, m.allocs[id]? = some a → a.readOnly = false)
    (h1p : ctx.dm.sizeofPointer ≠ 1) (hdn : v.init = false → v.done = [])
    (hcl : v.init = true → cl.contains v.name = true → ∀ q U qv, v.agg = some (.pointer q U) →
      HoldsP ctx.dm m id qv → PtrInv.ok U q.const qv) :
    Slot ctx.dm ctx.tenv Θ' n m (v.move ctx.dm ctx.tenv ms ns cs cl kind) id p := by
  rcases v.move_cases ms ns cs cl kind with e | ⟨q, U, fs, hl, -, ho, hf, e, -⟩ | ⟨hl, e, -⟩ |
    ⟨q, U, hl, hm, -, -, hcn, hok, hsm, e⟩ <;> rw [e] at hty ⊢
  · refine h.retype ?_ hn (fun c => by rw [hc]) hop hfn
    rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
    · rw [hty, ((Slot.ptr_iffg hl).1 h).1.1]
    · rw [hty, ((Slot.obj_iffx hnp).1 h).1.1]
  · obtain ⟨⟨h1, h2, -⟩, h4⟩ := (Slot.ptr_iffg hl).1 h
    refine (Slot.ptr_iffg (v := { v with cnt := some movName, mv := some fs }) hl).2
      ⟨⟨hty, h2, fun e => by simp at e⟩, fun e => ?_, ?_, fun _ _ e => ?_, h4.2.2.2.1, fun _ _ e => ?_,
        fun _ _ _ _ => ⟨rfl, ho, hf⟩⟩
    · rw [Var.not_frozen_agg (v := { v with cnt := some movName, mv := some fs }) hl] at e; cases e
    · intro c q' U' e
      simp at e
    · rw [show ({ v with cnt := some movName, mv := some fs } : Var).out = false from ho] at e; cases e
    · rw [show ({ v with cnt := some movName, mv := some fs } : Var).fn = false from hf] at e; cases e
  · have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
    obtain ⟨⟨h1, h2⟩, -⟩ := (Slot.obj_iffx hnp).1 h
    refine (Slot.obj_iffx (v := { v with fix := true, ro := false }) hnp).2 ⟨⟨hty, ?_⟩,
      Extra.triv (v := { v with fix := true, ro := false }) (Var.not_frozen_ro (v := { v with fix := true, ro := false }) rfl) hnp⟩
    obtain ⟨a, S, A, g1, g2, g3, g4, g5, g6⟩ := h2
    refine ⟨a, S, A, g1, g2, g3, g4, fun _ => ?_, g6⟩
    cases hr : v.ro with
    | false => exact g5 hr
    | true => exact hw hl hr a g1
  · obtain ⟨⟨-, hs⟩, -⟩ := (Slot.ptr_iffg hl).1 h
    have hnp : ∀ q' U', ({ v with agg := some (cellTy q U), ro := false } : Var).agg ≠ some (.pointer q' U') :=
      fun q' U' e => by cases e
    refine (Slot.obj_iffx (v := { v with agg := some (cellTy q U), ro := false }) hnp).2 ⟨⟨hty, ?_⟩,
      Extra.triv (v := { v with agg := some (cellTy q U), ro := false }) (Var.not_frozen_ro rfl) hnp⟩
    exact hs.1.cell h1p hok hsm fun hb => by
      cases hi : v.init with
      | true =>
        obtain ⟨qv, g1, -⟩ := hs.2 (by simp [hi, hcn])
        exact ⟨qv, g1, hcl hi hm q U qv hl g1⟩
      | false => simp [Var.ini, Var.has, hi, hdn hi] at hb

/-- The new objects of a scope, with their new types. -/
theorem Vars.moveAll {n : Nat} {m : Mem} {Γ : Scope} {tl : Env} (ms ns cs cl : List Ident) (kind : Ident → Option IntKind) :
    ∀ {vs : Scope} {env : Env}, vs.length = env.length → Vars ctx.dm ctx.tenv Θ n m (vs ++ Γ) (env ++ tl) →
      (∀ v ∈ vs, v.mv = none ∧ v.adr = none ∧ v.tgt = none) → (∀ i ∈ ids env, n ≤ i) →
      (∀ v ∈ vs, v.agg = none → v.ro = true → ∀ i ∈ ids env, ∀ a, m.allocs[i]? = some a → a.readOnly = false) →
      ctx.dm.sizeofPointer ≠ 1 → (∀ v ∈ vs, v.init = false → v.done = []) →
      (∀ v ∈ vs, v.init = true → cl.contains v.name = true → ∀ q U qv p i, v.agg = some (.pointer q U) →
        (v.name, p) ∈ env → p.prov = .alloc i → HoldsP ctx.dm m i qv → PtrInv.ok U q.const qv) →
      ∃ Θ' : Typing, (∀ i, i ∉ ids env → Θ' i = Θ i) ∧ Θ'.cnt = Θ.cnt ∧ Θ'.op = Θ.op ∧ Θ'.fn = Θ.fn ∧ Θ'.adr = Θ.adr ∧
        Vars ctx.dm ctx.tenv Θ' n m (vs.map (Var.move ctx.dm ctx.tenv ms ns cs cl kind) ++ Γ) (env ++ tl)
  | [], [], _, h, _, _, _, _, _, _ => ⟨Θ, fun _ _ => rfl, rfl, rfl, rfl, rfl, h⟩
  | [], _ :: _, hl, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _, _, _ => by simp at hl
  | v :: vs, (x, p) :: env, hl, h, hp, hi, hw, h1p, hdn, hcl => by
    obtain ⟨hx, ⟨id, hh, hid, -⟩, ht⟩ := h
    have hpv := hh.prov
    have hmem : ∀ i ∈ ids env, i ∈ ids ((x, p) :: env) := fun i hm => by
      simp only [ids, hpv]; exact List.mem_cons_of_mem _ hm
    have hmem0 : id ∈ ids ((x, p) :: env) := by simp only [ids, hpv]; exact List.mem_cons_self
    obtain ⟨Θ1, h1, h2, h3, h4, h5, h6⟩ := Vars.moveAll ms ns cs cl kind (by simpa using hl) ht
      (fun w hw => hp w (List.mem_cons_of_mem _ hw)) (fun i hm => hi i (hmem i hm))
      (fun w hwm h1 h2 i hm => hw w (List.mem_cons_of_mem _ hwm) h1 h2 i (hmem i hm)) h1p
      (fun w hwm => hdn w (List.mem_cons_of_mem _ hwm))
      fun w hwm g1 g2 q U qv p' i g3 g4 => hcl w (List.mem_cons_of_mem _ hwm) g1 g2 q U qv p' i g3 (List.mem_cons_of_mem _ g4)
    obtain ⟨-, g2, g3⟩ := hp v List.mem_cons_self
    refine ⟨Θ1.tag id (v.move ctx.dm ctx.tenv ms ns cs cl kind).gty, fun i hni => ?_, h2, h3, h4, h5, ?_⟩
    · simp only [ids, hpv, List.mem_cons, not_or] at hni
      rw [Typing.tag_ne hni.1, h1 i hni.2]
    · have hlow : ∀ i, i < n → Θ1.tag id (v.move ctx.dm ctx.tenv ms ns cs cl kind).gty i = Θ1 i := fun i hlt =>
        Typing.tag_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (hi id hmem0)))
      refine ⟨(v.move_name ms ns cs cl kind).trans hx, ⟨id, .of_slot ?_ ?_, hid, AtOK.none (.inr ?_)⟩, ?_⟩
      · refine (hh.slot g2).move ms ns cs cl kind (Typing.tag_eq _ _ _) (fun i hlt => ?_) h2 h3 h4
          (fun a1 a2 => hw v List.mem_cons_self a1 a2 id hmem0) h1p (hdn v List.mem_cons_self)
          fun g1 g2 q U qv g3 g4 => hcl v List.mem_cons_self g1 g2 q U qv p id g3 (hx ▸ List.mem_cons_self) hpv g4
        rw [hlow i hlt]
        exact h1 i fun hm => absurd hlt (Nat.not_lt_of_le (hi i (hmem i hm)))
      · rcases v.move_cases ms ns cs cl kind with e | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩ <;> rw [e] <;> exact g2
      · rcases v.move_cases ms ns cs cl kind with e | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩ <;> rw [e] <;> exact g3
      · exact h6.retype (fun i hm => Typing.tag_ne fun e => hid (e ▸ hm)) hlow (fun _ => rfl) rfl rfl rfl

omit [PtrInv] in
/-- The ways an entry of a block is taken (`Var.hold`): as it was, or as the elaborator's object for an address. -/
theorem Var.hold_cases (v : Var) :
    v.hold = v ∨ v.agg = some (.pointer {} .void) ∧ v.init = false ∧ v.mv = none ∧ v.tgt = none ∧
      v.hold = { v with agg := none, adr := some .free } := by
  unfold Var.hold
  split
  · rename_i h; exact .inr ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩
  · exact .inl rfl

omit [PtrInv] in
theorem Var.hold_name (v : Var) : v.hold.name = v.name := by
  rcases v.hold_cases with e | ⟨-, -, -, -, e⟩ <;> rw [e]

/-- The new objects of a block, the elaborator's object for an address among them with a type in the ghost typing that
no object of the profile has (`adrTy`). -/
theorem Vars.holdAll {n : Nat} {m : Mem} {Γ : Scope} {tl : Env} :
    ∀ {vs : Scope} {env : Env}, vs.length = env.length → Vars ctx.dm ctx.tenv Θ n m (vs ++ Γ) (env ++ tl) →
      (∀ v ∈ vs, v.adr = none) → (∀ i ∈ ids env, n ≤ i) →
      ∃ Θ' : Typing, (∀ i, i ∉ ids env → Θ' i = Θ i) ∧ Θ'.cnt = Θ.cnt ∧ Θ'.op = Θ.op ∧ Θ'.fn = Θ.fn ∧ Θ'.adr = Θ.adr ∧
        Vars ctx.dm ctx.tenv Θ' n m (vs.map Var.hold ++ Γ) (env ++ tl)
  | [], [], _, h, _, _ => ⟨Θ, fun _ _ => rfl, rfl, rfl, rfl, rfl, h⟩
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | v :: vs, (x, p) :: env, hl, h, hp, hi => by
    obtain ⟨hx, ⟨id, hh, hid, hat⟩, ht⟩ := h
    have hpv := hh.prov
    have hmem : ∀ i ∈ ids env, i ∈ ids ((x, p) :: env) := fun i hm => by
      simp only [ids, hpv]; exact List.mem_cons_of_mem _ hm
    have hmem0 : id ∈ ids ((x, p) :: env) := by simp only [ids, hpv]; exact List.mem_cons_self
    obtain ⟨Θ1, h1, h2, h3, h4, h5, h6⟩ := Vars.holdAll (by simpa using hl) ht
      (fun w hw => hp w (List.mem_cons_of_mem _ hw)) (fun i hm => hi i (hmem i hm))
    have hid' : id ∉ ids env := fun hm => hid (by
      show id ∈ ids (env ++ tl)
      rw [ids_append]; exact List.mem_append_left _ hm)
    have hlow1 : ∀ i, i < n → Θ1 i = Θ i := fun i hlt => h1 i fun hm => absurd hlt (Nat.not_lt_of_le (hi i (hmem i hm)))
    have ha := hp v List.mem_cons_self
    rcases v.hold_cases with e | ⟨hl', hin, hm, htg, e⟩
    · refine ⟨Θ1, fun i hni => h1 i fun hm => hni (hmem i hm), h2, h3, h4, h5, (v.hold_name).trans hx, ⟨id, ?_, hid, ?_⟩, h6⟩
      · rw [e]; exact .of_slot ((hh.slot ha).retype (h1 id hid') hlow1 (fun c => by rw [h2]) h3 h4) ha
      · rw [e]; exact hat
    · obtain ⟨⟨-, hcell, -⟩, -⟩ := (Slot.ptr_iffg hl').1 (hh.slot ha)
      refine ⟨Θ1.tag id (adrTy ctx.dm), fun i hni => ?_, h2, h3, h4, h5, (v.hold_name).trans hx, ⟨id, ?_, hid, ?_⟩, ?_⟩
      · simp only [ids, hpv, List.mem_cons, not_or] at hni
        rw [Typing.tag_ne hni.1, h1 i hni.2]
      · rw [e]; exact .of_adr rfl ⟨hcell, Typing.tag_eq _ _ _⟩ rfl
      · rw [e]; exact AtOK.none (.inr htg)
      · exact h6.retype (fun i hm => Typing.tag_ne fun e => hid (e ▸ hm))
          (fun i hlt => Typing.tag_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (hi id hmem0)))) (fun _ => rfl) rfl rfl rfl

/-- The elaborator's object for an address in a scope that begins with the objects of the function. -/
theorem Vars.find_adr_in {n : Nat} {m : Mem} {tl : Env} {x : Ident} {r : Adr} : ∀ {Γ : Scope} {env : Env},
    Vars ctx.dm ctx.tenv Θ n m Γ (env ++ tl) → Scope.findAdr (Γ.take env.length) x = some r →
    ∃ id p, (env ++ tl).lookup x = some p ∧ AdrSlot ctx.dm Θ m r id p ∧ id ∈ ids env
  | _, [], _, hf => by simp [Scope.findAdr] at hf
  | [], _ :: _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, h, hf => by
    obtain ⟨hy, ⟨id, hh, -, -⟩, ht⟩ := h
    have hpv := hh.prov
    simp only [List.length_cons, List.take_succ_cons] at hf
    cases hwx : (w.name == x) with
    | true =>
      simp only [Scope.findAdr, hwx, ↓reduceIte] at hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      exact ⟨id, p, by simp only [List.cons_append, List.lookup, hxy], hh.adr hf, by simp only [ids, hpv]; exact List.mem_cons_self⟩
    | false =>
      simp only [Scope.findAdr, hwx, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨id', p', h1, h2, h3⟩ := Vars.find_adr_in ht hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx) e.symm
      exact ⟨id', p', by simp only [List.cons_append, List.lookup, hxy]; exact h1, h2, by
        simp only [ids, hpv]; exact List.mem_cons_of_mem _ h3⟩

/-- A change of the elaborator's object for an address, while the check knows nothing of what it holds, changes no other
object. -/
theorem Vars.upd_adr {n : Nat} (hptr : 0 < ctx.dm.sizeofPointer) {m m' : Mem} {id : AllocId} {p : Pointer} (hu : Upd id m m')
    (hc : CellP ctx.dm m id p) (ht : Θ id = adrTy ctx.dm) : ∀ {Γ : Scope} {env : Env},
    Vars ctx.dm ctx.tenv Θ n m Γ env → (∀ i, i < n → i ≠ id) → Vars ctx.dm ctx.tenv Θ n m' Γ env
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | v :: Γ, (x, q) :: env, h, hn => by
    obtain ⟨hx, ⟨j, hj, hjd, hjt⟩, hr⟩ := h
    have hself : adrTy ctx.dm ≠ heldTy := fun e => by simp [adrTy, heldTy] at e
    by_cases e : j = id
    · subst e
      -- it is the elaborator's object
      cases ha : v.adr with
      | none => exact absurd ht ((hj.slot ha).ne_adr hptr hc)
      | some a =>
        have hs := hj.adr ha
        have hl := hj.adr_agg ha
        refine ⟨hx, ⟨j, ?_, hjd, fun h1 h2 x k h3 => ?_⟩, Vars.upd_adr hptr hu hc ht hr hn⟩
        rotate_left
        · obtain ⟨⟨_, _, h⟩, -⟩ := hjt h1 h2 x k h3
          rw [hl] at h; cases h
        cases a with
        | free => exact .of_adr hl ⟨hu.cell ctx.dm _ _ hs.1, hs.2⟩ ha
        | held _ => exact absurd (ht.symm.trans hs.2.1) hself
        | far _ _ => exact absurd (ht.symm.trans hs.2.1) hself
        | lock => exact absurd (ht.symm.trans hs.2) hself
    · refine ⟨hx, ⟨j, hj.upd e hu.2 (.inl (Nat.le_of_not_lt fun h => hn id h rfl)), hjd, hjt.of_eq (hu.2 j e)⟩, Vars.upd_adr hptr hu hc ht hr hn⟩

/-! ## The facts in a longer and in a shorter environment -/

omit [PtrInv] in
theorem append_at {α : Type} {l1 l2 : List α} {k : Nat} {a : α} (h : l2.reverse[k]? = some a) :
    (l1 ++ l2).reverse[k]? = some a := by
  have := (List.getElem?_eq_some_iff.1 h).1
  rw [List.reverse_append, List.getElem?_append_left this]
  exact h

omit [PtrInv] in
theorem append_low {α : Type} {l1 l2 : List α} {k : Nat} {a : α} (h : (l1 ++ l2).reverse[k]? = some a)
    (hk : k < l2.length) : l2.reverse[k]? = some a := by
  rwa [List.reverse_append, List.getElem?_append_left (by simpa using hk)] at h

omit [PtrInv] in
theorem mem_ids_at {env : Env} {k : Nat} {x : Ident} {p : Pointer} {id : AllocId} (h : env.reverse[k]? = some (x, p))
    (hp : p.prov = .alloc id) : id ∈ ids env := by
  have hm := List.mem_reverse.1 (List.mem_of_getElem? h)
  clear h
  induction env with
  | nil => cases hm
  | cons e env ih =>
    obtain ⟨y, q⟩ := e
    rcases List.mem_cons.1 hm with e | hm
    · cases e; simp [ids, hp]
    · simp only [ids]; split
      · exact List.mem_cons_of_mem _ (ih hm)
      · exact ih hm

/-- What a pointer that moves is known by, in another environment that has the objects
the facts speak of at the same positions, with the same types. -/
theorem PtOK.env {m : Mem} {env env' : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {fs : List Fact}
    (h : PtOK ctx.dm ctx.tenv Θ N m env j U c s q fs) (hn : ∀ i, i < N → Θ' i = Θ i) (hc : Θ'.cnt = Θ.cnt) (hop : Θ'.op = Θ.op)
    {l : Nat} (hj : j ≤ l) (hb : ∀ f ∈ fs, f.below? l = true)
    (he : ∀ (k : Nat) (x : Ident) (p : Pointer) (id : AllocId), k < l → env.reverse[k]? = some (x, p) → p.prov = .alloc id →
      env'.reverse[k]? = some (x, p) ∧ Θ' id = Θ id) : PtOK ctx.dm ctx.tenv Θ' N m env' j U c s q fs := by
  have hag : Agree ctx.dm ctx.tenv Θ Θ' N m := .of_eq hn
  have hfwd : ∀ {U c s q K}, Fwd ctx.dm ctx.tenv Θ N m U c s q K → Fwd ctx.dm ctx.tenv Θ' N m U c s q K :=
    fun h i hi => (h i hi).agree hag
  have hint : ∀ {k x t v}, k < l → IntAt ctx.dm ctx.tenv Θ m env k x t v → IntAt ctx.dm ctx.tenv Θ' m env' k x t v :=
    fun hk ⟨p, id, h1, h2, h3, h4⟩ => by
      obtain ⟨g1, g2⟩ := he _ _ _ _ hk h1 h2
      exact ⟨p, id, g1, h2, by rw [g2]; exact h3, h4⟩
  have hin : InEnv ctx.dm ctx.tenv Θ env j q → InEnv ctx.dm ctx.tenv Θ' env' j q := by
    rintro ⟨k, x, id, base, S, A, g1, g2, g3, g4, g5, g6, g7⟩
    obtain ⟨a1, a2⟩ := he _ _ _ _ (Nat.lt_of_lt_of_le g1 hj) g2 rfl
    exact ⟨k, x, id, base, S, A, g1, a1, g3, by rw [a2]; exact g4, by rw [a2]; exact g5, by rw [a2]; exact g6, g7⟩
  refine ⟨h.size, h.lt, h.valid.imp_right fun h => h.imp (·.agree hag) hin, fun f hf => ?_⟩
  · have hfo := h.facts f hf
    have hbf := hb f hf
    cases f with
    | arr r k b e =>
      obtain ⟨id, base, o, n, i, g1, g2, g3, g4⟩ := hfo
      obtain ⟨a1, a2⟩ := he _ _ _ _ (Nat.lt_of_lt_of_le g1 hj) g2 rfl
      exact ⟨id, base, o, n, i, g1, a1, a2.trans g3, g4⟩
    | base x k cn b e =>
      obtain ⟨p, id, q0, i, g1, g2, ⟨qx, g3⟩, g4, g5, g6, g7, g8, g9⟩ := hfo
      obtain ⟨a1, a2⟩ := he _ _ _ _ (by simpa [Fact.below?] using hbf) g1 g2
      exact ⟨p, id, q0, i, a1, g2, ⟨qx, a2.trans g3⟩, g4, g5, g6, by rw [hc]; exact g7, by rw [hc]; exact hfwd g8,
        by rw [hop]; exact g9⟩
    | upto x k e z =>
      obtain ⟨p, id, qx, i, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hfo
      obtain ⟨a1, a2⟩ := he _ _ _ _ (by simpa [Fact.below?] using hbf) g1 g2
      exact ⟨p, id, qx, i, a1, g2, by rw [a2]; exact g3, g4, g5, g6, hfwd g7, g8⟩
    | own e => exact hfwd hfo
    | lin x k i t d e =>
      obtain ⟨g0, vn, vi, g1, g2, g3, g4⟩ := hfo
      simp only [Fact.below?, Bool.and_eq_true, decide_eq_true_eq] at hbf
      refine ⟨g0, vn, vi, hint hbf.1 g1, ?_, g3, hfwd g4⟩
      cases i with
      | none => exact g2
      | some i => exact hint (by simpa using hbf.2) g2

/-- The facts that hold speak of objects of the environment. -/
theorem FactOK.below {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {f : Fact}
    (h : FactOK ctx.dm ctx.tenv Θ N m env j U c s q f) : f.below? env.length = true := by
  have lt : ∀ {k : Nat} {a : Ident × Pointer}, env.reverse[k]? = some a → k < env.length := fun h => by
    simpa using (List.getElem?_eq_some_iff.1 h).1
  cases f with
  | arr r k b e => obtain ⟨id, base, o, n, i, -, g2, -⟩ := h; simpa [Fact.below?] using lt g2
  | base x k cn b e => obtain ⟨p, id, q0, i, g1, -⟩ := h; simpa [Fact.below?] using lt g1
  | upto x k e z => obtain ⟨p, id, qx, i, g1, -⟩ := h; simpa [Fact.below?] using lt g1
  | own e => rfl
  | lin x k i t d e =>
    obtain ⟨-, vn, vi, ⟨p, id, g1, -⟩, g2, -⟩ := h
    simp only [Fact.below?, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨lt g1, ?_⟩
    cases i with
    | none => rfl
    | some i =>
      obtain ⟨p', id', g3, -⟩ := g2
      simpa using lt g3

/-- With new objects in scope, none of which holds a pointer that moves yet. -/
theorem MvsOK.enter {m : Mem} {Γ vs : Scope} {env news : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m Γ env)
    (hlen : Γ.length = env.length) (hn : ∀ i, i < N → Θ' i = Θ i) (hc : Θ'.cnt = Θ.cnt)
    (hop : Θ'.op = Θ.op) (he : ∀ i ∈ ids env, Θ' i = Θ i) (hnew : ∀ i ∈ ids news, N ≤ i)
    (hvs : ∀ v ∈ vs, v.init = false ∧ (v.mv ≠ Option.none → ∃ q U, v.agg = some (.pointer q U))) :
    MvsOK ctx.dm ctx.tenv Θ' N m (vs ++ Γ) (news ++ env) := by
  have split : ∀ {j : Nat} {v : Var}, (vs ++ Γ).reverse[j]? = some v →
      (j < Γ.length ∧ Γ.reverse[j]? = some v) ∨ v ∈ vs := by
    intro j v hv
    by_cases hj : j < Γ.length
    · exact .inl ⟨hj, append_low hv hj⟩
    · rw [List.reverse_append, List.getElem?_append_right (by simpa using hj)] at hv
      exact .inr (List.mem_reverse.1 (List.mem_of_getElem? hv))
  refine ⟨fun j v x p id hv hp hh hpr => ?_, fun j v hv hm => ?_, fun j v x p fs hv hp hm hi => ?_⟩
  · by_cases hj : j < Γ.length
    · exact h.own j v x p id (append_low hv hj) (append_low hp (hlen ▸ hj)) hh hpr
    · rw [List.reverse_append, List.getElem?_append_right (by simpa [← hlen] using hj)] at hp
      exact hnew id (mem_ids_at hp hpr)
  · rcases split hv with ⟨hj, hv⟩ | hv
    · exact h.ptr j v hv hm
    · exact (hvs v hv).2 hm
  · rcases split hv with ⟨hj, hv⟩ | hv
    · obtain ⟨q, U, id, qv, s, h1, h2, h3, h4⟩ := h.pt j v x p fs hv (append_low hp (hlen ▸ hj)) hm hi
      refine ⟨q, U, id, qv, s, h1, h2, h3, h4.env hn hc hop (l := env.length) (by omega) (fun f hf => (h4.facts f hf).below)
        fun k y p' id' _ h5 h6 => ⟨append_at h5, he _ (mem_ids_at h5 h6)⟩⟩
    · rw [(hvs v hv).1] at hi; cases hi

/-! ## The counter of a loop that the check follows -/

/-- With another type for one object that none of the facts speaks of: for the counter of a loop
the check follows (`Typing.hide`). -/
theorem PtOK.swap {m : Mem} {env : Env} {j : Nat} {U : CType} {c : Bool} {s : Nat} {q : Pointer} {fs : List Fact}
    (h : PtOK ctx.dm ctx.tenv Θ N m env j U c s q fs) {id : AllocId} (hn : ∀ i, i ≠ id → Θ' i = Θ i) (hid : N ≤ id)
    (hc : Θ'.cnt = Θ.cnt) (hop : Θ'.op = Θ.op)
    (ht : (∃ k, Θ id = .int k) ∨ Θ id = .void ∧ ∀ f ∈ fs, ∀ k, f.uses k = true → ∀ x p, env.reverse[k]? = some (x, p) →
      p.prov ≠ .alloc id) : PtOK ctx.dm ctx.tenv Θ' N m env j U c s q fs := by
  have hag : Agree ctx.dm ctx.tenv Θ Θ' N m := .of_eq fun i hi => hn i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hid))
  have hfwd : ∀ {U c s q K}, Fwd ctx.dm ctx.tenv Θ N m U c s q K → Fwd ctx.dm ctx.tenv Θ' N m U c s q K :=
    fun h i hi => (h i hi).agree hag
  have hin : InEnv ctx.dm ctx.tenv Θ env j q → InEnv ctx.dm ctx.tenv Θ' env j q := by
    rintro ⟨k, x, i, base, S, A, g1, g2, g3, g4, g5, g6, g7⟩
    have e : Θ' i = Θ i := hn i fun e => by
      subst e
      rcases ht with ⟨k, ht⟩ | ⟨ht, -⟩
      · exact g5.2 k ht
      · rw [ht, okType_void] at g4; cases g4
    exact ⟨k, x, i, base, S, A, g1, g2, g3, by rw [e]; exact g4, by rw [e]; exact g5, by rw [e]; exact g6, g7⟩
  have hint : ∀ {f k x t v}, f ∈ fs → f.uses k = true → IntAt ctx.dm ctx.tenv Θ m env k x t v →
      IntAt ctx.dm ctx.tenv Θ' m env k x t v := fun {f k x t v} hf hu ⟨p, i, h1, h2, h3, h4⟩ => by
    have e : Θ' i = Θ i := hn i fun e => by
      subst e
      rcases ht with ⟨k, ht⟩ | ⟨ht, h5⟩
      · rw [ht, okType_int] at h3; cases h3.1
      · exact h5 f hf k hu x p h1 h2
    exact ⟨p, i, h1, h2, by rw [e]; exact h3, h4⟩
  have hne : ∀ {i}, (∀ k, Θ i ≠ .int k) → Θ i ≠ .void → Θ' i = Θ i := fun h1 h2 => hn _ fun e => by
    subst e
    exact ht.elim (fun ⟨k, h⟩ => h1 k h) fun h => h2 h.1
  refine ⟨h.size, h.lt, h.valid.imp_right fun h => h.imp (·.agree hag) hin, fun f hf => ?_⟩
  have hfo := h.facts f hf
  cases f with
  | arr r k b e =>
    obtain ⟨i, base, o, n, i', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hfo
    exact ⟨i, base, o, n, i', g1, g2, (hne (by rw [g3]; exact g8.arr_ne_int) (fun e => by
      rw [← g3, e, okType_void] at g4; cases g4)).trans g3, g4, g5, g6, g7, g8, g9⟩
  | base x k cn b e =>
    obtain ⟨p, i, q0, i', g1, g2, ⟨qx, g3⟩, g4, g5, g6, g7, g8, g9⟩ := hfo
    exact ⟨p, i, q0, i', g1, g2, ⟨qx, (hne (by rw [g3]; intro _ e; cases e) (by rw [g3]; intro e; cases e)).trans g3⟩, g4,
      g5, g6, by rw [hc]; exact g7, by rw [hc]; exact hfwd g8, by rw [hop]; exact g9⟩
  | upto x k e z =>
    obtain ⟨p, i, qx, i', g1, g2, g3, g4, g5, g6, g7, g8⟩ := hfo
    exact ⟨p, i, qx, i', g1, g2, by
      rw [hne (fun _ e => by rw [e] at g3; cases g3) (fun e => by rw [e] at g3; cases g3)]; exact g3, g4, g5, g6, hfwd g7, g8⟩
  | own e => exact hfwd hfo
  | lin x k i t d e =>
    obtain ⟨g0, vn, vi, g1, g2, g3, g4⟩ := hfo
    refine ⟨g0, vn, vi, hint hf (by simp [Fact.uses]) g1, ?_, g3, hfwd g4⟩
    cases i with
    | none => exact g2
    | some i => exact hint hf (by simp [Fact.uses]) g2

omit [PtrInv] in
/-- The entry at a position of a scope with another entry for a name. -/
theorem Scope.put_entry {x : Ident} {k : Nat} {w : Var} : ∀ {Γ : Scope} {j : Nat} {u : Var},
    Γ.pos x = some k → (Γ.put x w).reverse[j]? = some u → ∃ v, Γ.reverse[j]? = some v ∧
      (j ≠ k ∧ u = v ∨ j = k ∧ u = w)
  | [], j, u, h, _ => by simp [Scope.pos] at h
  | v :: Γ, j, u, hk, h => by
    have len : ∀ Γ : Scope, (Γ.put x w).length = Γ.length := by
      intro Γ
      induction Γ with
      | nil => rfl
      | cons v Γ ih => simp only [Scope.put]; split <;> simp [ih]
    have cons : ∀ {a : Var} {Δ : Scope} {j : Nat} {b : Var}, (a :: Δ).reverse[j]? = some b →
        (j < Δ.length ∧ Δ.reverse[j]? = some b) ∨ (j = Δ.length ∧ b = a) := by
      intro a Δ j b hu
      rw [List.reverse_cons] at hu
      by_cases hj : j < Δ.length
      · rw [List.getElem?_append_left (by simpa using hj)] at hu
        exact .inl ⟨hj, hu⟩
      · rw [List.getElem?_append_right (by simpa using hj)] at hu
        simp only [List.length_reverse] at hu
        cases e : j - Δ.length with
        | zero =>
          rw [e] at hu
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          exact .inr ⟨by omega, hu.symm⟩
        | succ k => rw [e] at hu; simp at hu
    have low : j < Γ.length → ∀ {b}, Γ.reverse[j]? = some b → (v :: Γ).reverse[j]? = some b := fun hj b hu => by
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]; exact hu
    have top : j = Γ.length → (v :: Γ).reverse[j]? = some v := fun hj => by
      rw [List.reverse_cons, List.getElem?_append_right (by simp [hj])]; simp [hj]
    simp only [Scope.put] at h
    simp only [Scope.pos] at hk
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte] at hk
      split at hk
      · cases hk
        rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
        · exact ⟨u, low hj hu, .inl ⟨by omega, rfl⟩⟩
        · exact ⟨v, top hj, .inr ⟨hj, rfl⟩⟩
      · cases hk
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hk
      have hlt := Scope.pos_lt hk
      rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
      · rw [len] at hj
        obtain ⟨b, h1, h2⟩ := Scope.put_entry hk hu
        exact ⟨b, low hj h1, h2⟩
      · rw [len] at hj
        exact ⟨u, top hj, .inl ⟨by omega, rfl⟩⟩

/-- With another entry for an integer object, of a type that says so. -/
theorem MvsOK.swap {m : Mem} {Γ : Scope} {env : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m Γ env) {x : Ident} {k : Nat}
    {w : Var} {id : AllocId} {p : Pointer} (hk : Γ.pos x = some k) (hp : env.reverse[k]? = some (x, p))
    (hpr : p.prov = .alloc id) (hw : w.mv = Option.none)
    (hn : ∀ i, i ≠ id → Θ' i = Θ i) (hid : N ≤ id) (hc : Θ'.cnt = Θ.cnt) (hop : Θ'.op = Θ.op)
    (ht : (∃ k, Θ id = .int k) ∨ Θ id = .void ∧ ∀ v ∈ Γ, ∀ f ∈ v.facts, ∀ k, f.uses k = true → ∀ x p,
      env.reverse[k]? = some (x, p) → p.prov ≠ .alloc id) :
    MvsOK ctx.dm ctx.tenv Θ' N m (Γ.put x w) env := by
  refine ⟨fun j u y q i hu hy hh hq => ?_, fun j u hu hm => ?_, fun j u y q fs hu hy hm hi => ?_⟩
  · obtain ⟨v, h1, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.put_entry hk hu
    · exact h.own j _ y q i h1 hy hh hq
    · rw [hp] at hy; cases hy
      rw [hpr] at hq; cases hq
      exact hid
  · obtain ⟨v, h1, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.put_entry hk hu
    · exact h.ptr j _ h1 hm
    · exact absurd hw hm
  · obtain ⟨v, h1, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scope.put_entry hk hu
    · obtain ⟨q', U, i, qv, s, h2, h3, h4, h5⟩ := h.pt j _ y q fs h1 hy hm hi
      refine ⟨q', U, i, qv, s, h2, h3, h4, h5.swap hn hid hc hop (ht.imp_right fun ht => ⟨ht.1, fun f hf => ?_⟩)⟩
      exact ht.2 _ (List.mem_reverse.1 (List.mem_of_getElem? h1)) f (by simpa [Var.facts, hm] using hf)
    · rw [hw] at hm; cases hm

omit [PtrInv] in
/-- The facts of a scope that has forgotten an object do not speak of it. -/
theorem Scope.forget_uses {Γ : Scope} {x : Ident} {k : Nat} (hk : Γ.pos x = some k) :
    ∀ v ∈ Γ.forget x, ∀ f ∈ v.facts, f.uses k = false := by
  intro v hv f hf
  unfold Scope.forget at hv
  simp only [hk, Scope.unrel, Scope.mapMv, List.mem_map] at hv
  obtain ⟨u, -, rfl⟩ := hv
  cases hm : u.mv with
  | none => simp [Var.facts, hm] at hf
  | some fs =>
    simp only [Var.facts, hm, Option.map_some, Option.getD_some, List.mem_filter] at hf
    simpa using hf.2

omit [PtrInv] in
theorem Scope.pos_forget (Γ : Scope) (x y : Ident) : (Γ.forget x).pos y = Γ.pos y := by
  unfold Scope.forget
  split
  · exact Scope.pos_unrel _ _ _
  · rfl

omit [PtrInv] in
theorem Scope.find_forget {Γ : Scope} {x y : Ident} {w : Var} (h : Γ.find y = some w) :
    ∃ g, (Γ.forget x).find y = some (w.fact g) := by
  unfold Scope.forget
  split
  · exact ⟨_, by rw [Scope.unrel, Scope.find_mapMv, h]; rfl⟩
  · refine ⟨id, ?_⟩
    rw [h]
    cases w with
    | mk n k i a r d f c v o fn t ad mv => cases mv <;> rfl

omit [PtrInv] in
theorem Var.fact_none {w : Var} (h : w.mv = none) (g : List Fact → List Fact) : w.fact g = w := by
  cases w
  simp only at h
  subst h
  rfl

/-- An integer object that no pointer points to, after a change of what it holds. -/
theorem Slot.setHiddenAs {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot ctx.dm ctx.tenv Θ N m v id p) (hl : v.agg = none) (hro : v.ro = false)
    (h' : Holds ctx.dm m' v.kind v.init id p) : Slot ctx.dm ctx.tenv Θ N m' v id p := by
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
  obtain ⟨⟨hs, h1⟩, -⟩ := (Slot.obj_iffx hnp).1 h
  simp only [Var.ty, Var.ini, hl] at h1
  refine (Slot.obj_iffx hnp).2 ⟨⟨hs, ?_⟩, Extra.triv (Var.not_frozen_ro hro) hnp⟩
  simp only [Var.ty, Var.ini, hl]
  refine HoldsG.ofHoldsR h1 h'.toR fun _ a ha => ?_
  obtain ⟨a', g1, -, -, -, g5, -⟩ := h'
  rw [g1] at ha
  cases ha
  exact g5

/-- After a store into an object of the function's own that is no pointer that moves, or whose
value nothing knows then, where the scope has forgotten it. -/
theorem MvsOK.other {x : Ident} {m m' : Mem} {Γ Δ : Scope} {env : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m (Γ.forget x) env)
    (hv : Vars ctx.dm ctx.tenv Θ N m (Γ.forget x) env) {id : AllocId} (hu : Upd id m m') (hn : N ≤ id) {k : Nat} {p : Pointer}
    (hk : Γ.pos x = some k) (hat : env.reverse[k]? = some (x, p)) (hp : p.prov = .alloc id)
    (hΔ : ∀ (j : Nat) (u : Var), Δ.reverse[j]? = some u → (j ≠ k ∧ (Γ.forget x).reverse[j]? = some u) ∨
      (j = k ∧ (u.mv = Option.none ∨ u.init = false ∧ ∃ q U, u.agg = some (.pointer q U)))) :
    MvsOK ctx.dm ctx.tenv Θ N m' Δ env := by
  refine h.store hv hu hn hat hp (fun j w hw hj => ?_) (fun w hw hm => ?_) (fun w fs hw hm hi => ?_)
  · rcases hΔ j w hw with ⟨-, h1⟩ | ⟨h1, -⟩
    · refine ⟨w, h1, rfl, rfl, fun h => h, ?_⟩
      cases hm : w.mv with
      | none => exact .inl ⟨rfl, rfl⟩
      | some fs =>
        refine .inr ⟨fs, fs, rfl, rfl, fun _ _ _ _ _ _ h2 g hg => (h2 g hg).upd hv hu hn hat hp ?_⟩
        exact Scope.forget_uses hk w (List.mem_reverse.1 (List.mem_of_getElem? h1)) g (by simpa [Var.facts, hm] using hg)
    · exact absurd h1 hj
  · rcases hΔ k w hw with ⟨h1, -⟩ | ⟨-, h1 | ⟨-, h1⟩⟩
    · exact absurd rfl h1
    · exact absurd h1 hm
    · exact h1
  · rcases hΔ k w hw with ⟨h1, -⟩ | ⟨-, h1 | ⟨h1, -⟩⟩
    · exact absurd rfl h1
    · rw [h1] at hm; cases hm
    · rw [h1] at hi; cases hi

omit [PtrInv] in
/-- The entry at a position of a scope in which a pointer is recorded to hold an address. -/
theorem Scope.point_entry {x : Ident} {k : Nat} {a : Ident × Nat} : ∀ {Γ : Scope} {j : Nat} {u : Var},
    Γ.pos x = some k → (Γ.point x a).reverse[j]? = some u → ∃ v, Γ.reverse[j]? = some v ∧
      (j ≠ k ∧ u = v ∨ j = k ∧ u = { v with init := false, tgt := some a }) := by
  intro Γ
  induction Γ with
  | nil => intro j u h; simp [Scope.pos] at h
  | cons v Γ ih =>
    intro j u hk h
    have len : ∀ Γ : Scope, (Γ.point x a).length = Γ.length := by
      intro Γ
      induction Γ with
      | nil => rfl
      | cons v Γ ih => simp only [Scope.point]; split <;> simp [ih]
    have cons : ∀ {a : Var} {Δ : Scope} {j : Nat} {b : Var}, (a :: Δ).reverse[j]? = some b →
        (j < Δ.length ∧ Δ.reverse[j]? = some b) ∨ (j = Δ.length ∧ b = a) := by
      intro a Δ j b hu
      rw [List.reverse_cons] at hu
      by_cases hj : j < Δ.length
      · rw [List.getElem?_append_left (by simpa using hj)] at hu
        exact .inl ⟨hj, hu⟩
      · rw [List.getElem?_append_right (by simpa using hj)] at hu
        simp only [List.length_reverse] at hu
        cases e : j - Δ.length with
        | zero =>
          rw [e] at hu
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
          exact .inr ⟨by omega, hu.symm⟩
        | succ k => rw [e] at hu; simp at hu
    have low : j < Γ.length → ∀ {b}, Γ.reverse[j]? = some b → (v :: Γ).reverse[j]? = some b := fun hj b hu => by
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]; exact hu
    have top : j = Γ.length → (v :: Γ).reverse[j]? = some v := fun hj => by
      rw [List.reverse_cons, List.getElem?_append_right (by simp [hj])]; simp [hj]
    simp only [Scope.point] at h
    simp only [Scope.pos] at hk
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte] at hk
      split at hk
      · cases hk
        rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
        · exact ⟨u, low hj hu, .inl ⟨by omega, rfl⟩⟩
        · exact ⟨v, top hj, .inr ⟨hj, rfl⟩⟩
      · cases hk
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hk
      have hlt := Scope.pos_lt hk
      rcases cons h with ⟨hj, hu⟩ | ⟨hj, rfl⟩
      · rw [len] at hj
        obtain ⟨b, h1, h2⟩ := ih hk hu
        exact ⟨b, low hj h1, h2⟩
      · rw [len] at hj
        exact ⟨u, top hj, .inl ⟨by omega, rfl⟩⟩

/-- Where the newest objects are gone, with the facts that do not speak of them. -/
theorem MvsOK.leave {m : Mem} {Δ : Scope} {env news : Env} (h : MvsOK ctx.dm ctx.tenv Θ N m Δ (news ++ env))
    (hlen : Δ.length = (news ++ env).length) (hn : ∀ i, i < N → Θ' i = Θ i) (hc : Θ'.cnt = Θ.cnt)
    (hop : Θ'.op = Θ.op) (he : ∀ i ∈ ids env, Θ' i = Θ i) :
    MvsOK ctx.dm ctx.tenv Θ' N m (Scope.prune (Δ.drop news.length) env.length) env := by
  have hdl : (Δ.drop news.length).length = env.length := by simp [hlen]
  have hat : ∀ {j : Nat} {w : Var}, (Scope.prune (Δ.drop news.length) env.length).reverse[j]? = some w → ∃ v, Δ.reverse[j]? = some v ∧
      j < env.length ∧ w = v.fact fun fs => fs.filter (Fact.below? env.length) := by
    intro j w hw
    obtain ⟨v, h1, h2⟩ := Scope.mapMv_at hw
    have hj : j < env.length := by have := (List.getElem?_eq_some_iff.1 h1).1; simpa [hdl] using this
    refine ⟨v, ?_, hj, h2⟩
    have := append_at (l1 := Δ.take news.length) h1
    rwa [List.take_append_drop] at this
  refine ⟨fun j w x p id hw hp hh hpr => ?_, fun j w hw hm => ?_, fun j w x p fs hw hp hm hi => ?_⟩
  · obtain ⟨v, h1, -, rfl⟩ := hat hw
    exact h.own j v x p id h1 (append_at hp) (hh.imp (fun e => e) fun e e' => e (by simp [Var.fact, e'])) hpr
  · obtain ⟨v, h1, -, rfl⟩ := hat hw
    exact h.ptr j v h1 fun e => hm (by simp [Var.fact, e])
  · obtain ⟨v, h1, hj, rfl⟩ := hat hw
    cases hv : v.mv with
    | none => simp [Var.fact, hv] at hm
    | some gs =>
      simp only [Var.fact, hv, Option.map_some, Option.some.injEq] at hm
      subst hm
      obtain ⟨q, U, id, qv, s, h2, h3, h4, h5⟩ := h.pt j v x p gs h1 (append_at hp) hv hi
      have h6 : PtOK ctx.dm ctx.tenv Θ N m (news ++ env) j U q.const s qv (gs.filter (Fact.below? env.length)) :=
        ⟨h5.size, h5.lt, h5.valid, fun f hf => h5.facts f (List.mem_filter.1 hf).1⟩
      refine ⟨q, U, id, qv, s, h2, h3, h4, h6.env hn hc hop (Nat.le_of_lt hj) (fun f hf => (List.mem_filter.1 hf).2)
        fun k y p' id' hk g1 g2 => ⟨append_low g1 hk, he _ (mem_ids_at (append_low g1 hk) g2)⟩⟩

/-! ## The parameters of a function -/

theorem Slot.held {n : Nat} {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {q : Quals} {U : CType}
    (h : Slot ctx.dm ctx.tenv Θ n m v id p) (hl : v.agg = some (.pointer q U)) (hmv : v.mv = none) (hi : v.init = true)
    {s al : Nat} (hU : sizeAlign ctx.dm ctx.tenv U = some (s, al)) :
    ∃ qv, HoldsP ctx.dm m id qv ∧ qv.addr % al = 0 ∧ (qv = Pointer.null ∨ InObj ctx.dm ctx.tenv Θ n m qv) ∧
      ∀ c, v.cnt = some c → Fwd ctx.dm ctx.tenv Θ n m U q.const s qv (Θ.cnt c) := by
  have hro := h.ro_ptr hl
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (Slot.ptr_iffg hl).1 h
  cases hc : v.cnt with
  | none =>
    obtain ⟨qv, h5, h6⟩ := h3 (by rw [hi, hc]; rfl)
    exact ⟨qv, h5, PointeeN.aligned h6 hU, h6.imp_right fun h => by simpa using h.inObj hU 0 (Nat.zero_le _), nofun⟩
  | some c =>
    obtain ⟨⟨qv, s', al', h5, h6, h7, h8, h9⟩, -⟩ := h4.2.1 c q U hmv hc hl hi
    rw [hU] at h6; cases h6
    exact ⟨qv, h5, h7, h8, fun c' e => by cases e; rw [← hro]; exact h9⟩

theorem Slot.gty {n : Nat} {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot ctx.dm ctx.tenv Θ n m v id p) :
    Θ id = v.gty := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · exact ((Slot.ptr_iffg hl).1 h).1.1
  · exact ((Slot.obj_iffx hnp).1 h).1.1

/-- The types of the objects of a scope, before and after its pointers that move are found. -/
theorem Vars.gty_ids {n : Nat} {m : Mem} {f : Var → Var} : ∀ {vs : Scope} {news : Env},
    Vars ctx.dm ctx.tenv Θ n m vs news → Vars ctx.dm ctx.tenv Θ' n m (vs.map f) news →
    (∀ v ∈ vs, v.mv = none ∧ v.adr = none ∧ v.tgt = none) → ∀ {i}, i ∈ ids news →
      ∃ v x p, v ∈ vs ∧ (x, p) ∈ news ∧ p.prov = .alloc i ∧ v.name = x ∧ Θ i = v.gty ∧ ((f v).adr = none → Θ' i = (f v).gty)
  | [], [], _, _, _, _, hi => by simp [ids] at hi
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim
  | v :: vs, (x, p) :: news, h, h', hp, i, hi => by
    obtain ⟨hx, ⟨id, hh, -, -⟩, ht⟩ := h
    obtain ⟨-, ⟨id', hh', -, -⟩, ht'⟩ := h'
    simp only [ids, hh.prov, List.mem_cons] at hi
    rcases hi with rfl | hi
    · obtain rfl : id' = i := by have := hh'.prov; rw [hh.prov] at this; cases this; rfl
      exact ⟨v, x, p, List.mem_cons_self, List.mem_cons_self, hh.prov, hx, (hh.slot (hp v List.mem_cons_self).2.1).gty,
        fun h => (hh'.slot h).gty⟩
    · obtain ⟨w, y, q, h1, h2, h3⟩ := Vars.gty_ids ht ht' (fun w hw => hp w (List.mem_cons_of_mem _ hw)) hi
      exact ⟨w, y, q, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

/-- A function starts with the pointers among its parameters that move where their facts say
(`moveParams`, `Scope.placeLin`): as many elements as their counts are left. -/
theorem params_enter (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {n : Nat} {m : Mem} {vs G : Scope} {news tl : Env}
    (ms ns cs cl : List Ident) (kind : Ident → Option IntKind)
    (hv : Vars ctx.dm ctx.tenv Θ n m vs news) (hGv : Vars ctx.dm ctx.tenv Θ n m G tl) (hG : NoCounts G)
    (hdis : ∀ i ∈ ids news, i ∉ ids tl)
    (hp : ∀ v ∈ vs, v.mv = none ∧ v.adr = none ∧ v.tgt = none)
    (hU : ∀ v ∈ vs, ∀ q U, v.agg = some (.pointer q U) → isFn U = false ∧ isPtr U = false → okType ctx.dm ctx.tenv depth U = true)
    (hi : ∀ i ∈ ids news, n ≤ i ∧ ∀ a, m.allocs[i]? = some a → a.readOnly = false)
    (h1p : ctx.dm.sizeofPointer ≠ 1) (hdn : ∀ v ∈ vs, v.init = false → v.done = [])
    (hcl : ∀ v ∈ vs, v.init = true → cl.contains v.name = true → ∀ q U qv p i, v.agg = some (.pointer q U) →
      (v.name, p) ∈ news → p.prov = .alloc i → HoldsP ctx.dm m i qv → PtrInv.ok U q.const qv)
    (hcf : ∀ v ∈ vs, ∀ c, v.cnt = some c → szOf c = none → ∀ w ∈ vs, w.name = c → w.frozen = true ∧ w.val = none ∧ w.init = true) :
    ∃ Θ' : Typing, (∀ i, i ∉ ids news → Θ' i = Θ i) ∧ Θ'.cnt = Θ.cnt ∧ Θ'.op = Θ.op ∧ Θ'.fn = Θ.fn ∧ Θ'.adr = Θ.adr ∧
      Vars ctx.dm ctx.tenv Θ' n m (Scope.placeLin (vs.map (Var.move ctx.dm ctx.tenv ms ns cs cl kind) ++ G)) (news ++ tl) ∧
      MvsOK ctx.dm ctx.tenv Θ' n m (Scope.placeLin (vs.map (Var.move ctx.dm ctx.tenv ms ns cs cl kind) ++ G)) (news ++ tl) ∧
      ∀ i ∈ ids news, ∃ v x p, v ∈ vs ∧ (x, p) ∈ news ∧ p.prov = .alloc i ∧ v.name = x ∧ Θ i = v.gty ∧
        Θ' i = (v.move ctx.dm ctx.tenv ms ns cs cl kind).gty := by
  obtain ⟨Θ', h1, h2, h3, h4, h5, h6⟩ := Vars.moveAll (Γ := []) (tl := []) ms ns cs cl kind (Vars.len hv)
    (by simpa using hv) hp (fun i hm => (hi i hm).1) (fun _ _ _ _ i hm => (hi i hm).2) h1p hdn hcl
  simp only [List.append_nil] at h6
  have hlow : ∀ i, i < n → Θ' i = Θ i := fun i hlt => h1 i fun hm => absurd hlt (Nat.not_lt_of_le (hi i hm).1)
  have hag : Agree ctx.dm ctx.tenv Θ Θ' n m := .of_eq hlow
  have hGv' : Vars ctx.dm ctx.tenv Θ' n m G tl := hGv.retype (fun i hm => h1 i fun hm' => hdis i hm' hm) hlow
    (fun _ => by rw [h2]) h3 h4 h5
  have hall : Vars ctx.dm ctx.tenv Θ' n m (vs.map (Var.move ctx.dm ctx.tenv ms ns cs cl kind) ++ G) (news ++ tl) :=
    h6.append hGv' hdis fun v hm => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      have := (hp w hw).2.2
      rcases w.move_cases ms ns cs cl kind with e | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩ <;> rw [e] <;> exact this
  have hlen : G.length = tl.length := Vars.len hGv
  have hGno : ∀ {w : Var}, w ∈ G → w.mv = none ∧ w.hidden = false := fun hw => by
    obtain ⟨a1, -, -, -, -, a6⟩ := hG _ hw
    exact ⟨a6, Var.not_hidden_fix a1⟩
  -- the entry at a position
  have hat : ∀ {j : Nat} {w : Var} {x : Ident} {p : Pointer}, (vs.map (Var.move ctx.dm ctx.tenv ms ns cs cl kind) ++ G).reverse[j]? = some w →
      (news ++ tl).reverse[j]? = some (x, p) → w ∈ G ∨ ∃ v id, v ∈ vs ∧ w = v.move ctx.dm ctx.tenv ms ns cs cl kind ∧
        Slot ctx.dm ctx.tenv Θ n m v id p ∧ p.prov = .alloc id ∧ v.name = x ∧ id ∈ ids news := by
    intro j w x p hw hx
    by_cases hj : j < G.length
    · exact .inl (List.mem_reverse.1 (List.mem_of_getElem? (append_low hw hj)))
    · rw [List.reverse_append, List.getElem?_append_right (by simpa using hj)] at hw
      rw [List.reverse_append, List.getElem?_append_right (by simpa [← hlen] using hj)] at hx
      simp only [List.length_reverse, ← hlen] at hw hx
      rw [← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at hw
      obtain ⟨v, hv1, rfl⟩ := hw
      obtain ⟨id, he⟩ := hv.ent_at hv1 hx
      have hm := List.mem_reverse.1 (List.mem_of_getElem? hv1)
      exact .inr ⟨v, id, hm, rfl, he.slot (hp v hm).2.1, he.prov, hv.name_at hv1 hx, mem_ids_at hx he.prov⟩
  refine ⟨Θ', h1, h2, h3, h4, h5, hall.mapMv _, ⟨fun j w x p id hw hx hh hpr => ?_, fun j w hw hm => ?_,
    fun j w x p fs hw hx hm hin => ?_⟩, fun i hm => by
      obtain ⟨v, x, p, a1, a2, a3, a4, a5, a6⟩ := Vars.gty_ids hv h6 hp hm
      refine ⟨v, x, p, a1, a2, a3, a4, a5, a6 ?_⟩
      rcases v.move_cases ms ns cs cl kind with e | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩ <;> rw [e] <;> exact (hp v a1).2.1⟩
  · obtain ⟨u, g1, rfl⟩ := Scope.mapMv_at hw
    rcases hat g1 hx with hu | ⟨v, id', -, -, -, g3, -, g4⟩
    · obtain ⟨a1, a2⟩ := hGno hu
      rcases hh with hh | hh
      · rw [show ((u.fact _).hidden) = u.hidden from rfl, a2] at hh; cases hh
      · exact absurd (by simp [Var.fact, a1]) hh
    · rw [hpr] at g3; cases g3
      exact (hi _ g4).1
  · obtain ⟨u, g1, rfl⟩ := Scope.mapMv_at hw
    have hum : u.mv ≠ none := fun e => hm (by simp [Var.fact, e])
    rcases List.mem_append.1 (List.mem_reverse.1 (List.mem_of_getElem? g1)) with hu | hu
    · obtain ⟨v, hvm, rfl⟩ := List.mem_map.1 hu
      rcases v.move_cases ms ns cs cl kind with e | ⟨q, U, _, hl, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩
      · rw [e] at hum; exact absurd (hp v hvm).1 hum
      · exact ⟨q, U, by rw [e]; exact hl⟩
      · rw [e] at hum; exact absurd (hp v hvm).1 hum
      · rw [e] at hum; exact absurd (hp v hvm).1 hum
    · exact absurd (hGno hu).1 hum
  · obtain ⟨u, g1, rfl⟩ := Scope.mapMv_at hw
    have hum : u.mv ≠ none := fun e => by simp [Var.fact, e] at hm
    rcases hat g1 hx with hu | ⟨v, id, hvm, rfl, hs, hpr, -, hidm⟩
    · exact absurd (hGno hu).1 hum
    rcases v.move_cases ms ns cs cl kind with e | ⟨q, U, fs0, hl, hnf, -, -, e, hfs⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩
    · rw [e] at hum; exact absurd (hp v hvm).1 hum
    · rw [e] at hm hin ⊢
      obtain ⟨s, al, hsz, hs0, hsal⟩ := okType_size hpos (okType_wf _ _ (hU v hvm q U hl hnf))
      obtain ⟨qv, a1, a2, a3, a4⟩ := hs.held hl (hp v hvm).1 hin hsz
      simp only [Var.fact, Option.map_some, Option.some.injEq] at hm
      refine ⟨q, U, id, qv, s, hl, hpr, a1, ⟨al, hsz, hs0, hsal, a2⟩, ?_, a3.imp_right fun h => .inl (h.agree hag),
        fun f hf => ?_⟩
      · obtain ⟨_, _, _, h⟩ := a1; exact h
      · rw [← hm] at hf
        rcases hfs with rfl | ⟨c, n', hc, hz, rfl⟩ | ⟨c, k, hc, hcz, rfl⟩
        · simp at hf
        · simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hf
          subst hf
          have hF := a4 c hc
          rw [show Θ.cnt c = n' by unfold Typing.cnt; rw [hz]] at hF
          exact fun i hi => (hF i hi).agree hag
        · simp only [List.filterMap_cons, List.filterMap_nil] at hf
          split at hf
          · cases hf
          · rename_i f' hf'
            simp only [List.mem_singleton] at hf
            subst hf
            split at hf'
            · rename_i wc kc hwc hkc
              split at hf' <;> cases hf'
              rename_i hcond
              obtain ⟨b1, rfl, b3⟩ := hcond
              obtain ⟨idc, pc, c1, c2, c3, c4⟩ := hall.at_name hwc hkc
              rcases hat c3 c2 with hu | ⟨vc, idc', d1, rfl, d3, d4, d5, -⟩
              · rw [(hGno hu).2] at b1; cases b1
              · have : idc' = idc := by have := c4.prov; rw [d4] at this; cases this; rfl
                subst this
                obtain ⟨e1, e2, e3⟩ := hcf v hvm c hc hcz vc d1 d5
                have hag0 := Var.frozen_agg e1
                have hR := d3.toR hag0
                rw [e3] at hR
                have hkk : (vc.move ctx.dm ctx.tenv ms ns cs cl kind).kind = vc.kind := by
                  rcases vc.move_cases ms ns cs cl kind with e | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨_, _, -, -, -, -, -, -, -, e⟩ <;> rw [e]
                have hfx := d3.extra.1 e1
                rw [e2, Option.getD_none, d5] at hfx
                have hnp : ∀ q U, (vc.move ctx.dm ctx.tenv ms ns cs cl kind).agg ≠ some (.pointer q U) := fun q U e => by
                  rw [Var.hidden_agg b1] at e; cases e
                have hint : IntAt ctx.dm ctx.tenv Θ' m (news ++ tl) kc c (vc.move ctx.dm ctx.tenv ms ns cs cl kind).kind (Θ.cnt c) :=
                  ⟨pc, idc', c2, d4, by
                    rw [((Slot.obj_iffx hnp).1 c4).1.1]; exact ⟨Var.gty_hidden b1, Var.gty_ne_held b1⟩,
                    by rw [hkk]; exact hfx, by rw [hkk]; exact hR⟩
                refine ⟨b3, _, 0, hint, rfl, .inl rfl, ?_⟩
                rw [Int.sub_zero, Int.add_zero, linVal_in (width_pos (hpos _)) (hint.inRange hpos)]
                exact fun i hi => (a4 c hc i hi).agree hag
            · cases hf'
    · rw [e] at hum; exact absurd (hp v hvm).1 hum
    · rw [e] at hum; exact absurd (hp v hvm).1 hum

end safecc.Safe
