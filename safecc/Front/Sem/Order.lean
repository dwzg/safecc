-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Effect

/-!
# The order of evaluation

The standard leaves the order in which the operands of an operator are
evaluated unspecified (§6.5p3); the semantics of `safecc.Front.Sem.Effect`
fixes one, from left to right, but for the object of a compound
assignment, which it reads after the right operand (`run`). Here every order is given: `runO`
evaluates as `run` does, except that an oracle chooses, at each operator
whose operands are unsequenced, which operand is evaluated first.

The theorem (`runO_order`): where one choice of orders gives a value,
every choice gives the same value, the same memory and the same
accesses. So for an expression without unsequenced accesses to an
object (§6.5p2) the order `run` and the compiler use is no choice of
meaning: an expression that `run` evaluates means what it means in every
order, and one whose evaluation fails in one order (with undefined
behaviour, or unsequenced accesses) gives a value in none.

The proof rests on footprints: an evaluation leaves every object it does
not modify as it was, and commutes with a store to an object it neither
reads nor modifies. That needs the objects of the identifiers in scope to
be separate where they are distinct (`Sep`): their bytes do not overlap.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Mem

/-! ## Separate stores and loads -/

/-- `n` bytes at `p` and `n'` bytes at `q` do not overlap: they are in
different allocations, or at disjoint addresses. -/
def Apart (p : Pointer) (n : Nat) (q : Pointer) (n' : Nat) : Prop :=
  p.prov ≠ q.prov ∨ p.addr + n ≤ q.addr ∨ q.addr + n' ≤ p.addr

theorem Apart.symm {p q : Pointer} {n n' : Nat} (h : Apart p n q n') : Apart q n' p n := by
  rcases h with h | h | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem storeBytes_ok {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') :
    ∃ id off a, m.check p bs.length al = .ok (id, off) ∧ m.allocs[id]? = some a ∧
      a.readOnly = false ∧
      m' = { m with allocs := m.allocs.set id { a with bytes := writeAt a.bytes off bs } } := by
  unfold storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hc
  obtain ⟨id, off⟩ := r
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  rename_i hro
  cases h
  exact ⟨id, off, a, hc, ha, by simpa using hro, rfl⟩

/-- A store leaves the allocations as they were, but for bytes: every
check gives what it gave. -/
theorem check_store {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') (q : Pointer) (n al' : Nat) :
    m'.check q n al' = m.check q n al' := by
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  unfold check
  split
  · rfl
  rename_i j _
  rw [List.getElem?_set]
  by_cases e : id = j
  · subst e
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 ha
    simp [hl, he]
  · simp [e]

theorem store_wf {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hw : m.WF) (h : m.storeBytes p bs al = .ok m') : m'.WF := by
  obtain ⟨id, off, a, hc, ha, -, rfl⟩ := storeBytes_ok h
  obtain ⟨a', ha', -, -, -, hb1, hb2, -, hoff⟩ := check_some hc
  rw [ha] at ha'
  cases ha'
  have hlen : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  intro b hb
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hb
  simp only [List.getElem_set] at e
  split at e
  · subst e
    simp only
    rw [writeAt_length _ _ _ (by omega)]
    exact hlen
  · exact hw b (by rw [← e]; exact List.getElem_mem _)

theorem writeAt_get (l bs : List MemByte) (o t : Nat) (h : o + bs.length ≤ l.length) :
    (writeAt l o bs)[t]? =
      if t < o then l[t]? else if t < o + bs.length then bs[t - o]? else l[t]? := by
  have h1 : (l.take o).length = o := by simp; omega
  unfold writeAt
  rw [List.append_assoc, List.getElem?_append]
  split
  · rename_i ht
    rw [h1] at ht
    simp [ht]
  · rename_i ht
    rw [h1] at ht
    simp only [ht, ite_false, h1, List.getElem?_append]
    split
    · rename_i ht2
      simp [show t < o + bs.length by omega]
    · rename_i ht2
      simp only [show ¬ t < o + bs.length by omega, ite_false, List.getElem?_drop]
      congr 1
      omega

/-- A write leaves the bytes of a range it does not overlap. -/
theorem read_writeAt_other (l bs : List MemByte) (off off' n : Nat)
    (h : off' + n ≤ off ∨ off + bs.length ≤ off') (hlen : off + bs.length ≤ l.length) :
    ((writeAt l off bs).drop off').take n = (l.drop off').take n := by
  apply List.ext_getElem?
  intro t
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rw [writeAt_get _ _ _ _ hlen]
    rcases h with h | h
    · simp [show off' + t < off by omega]
    · simp [show ¬ off' + t < off by omega, show ¬ off' + t < off + bs.length by omega]
  · rfl

/-- Two writes to disjoint ranges of a list commute. -/
theorem writeAt_comm (l b1 b2 : List MemByte) (o1 o2 : Nat)
    (h : o1 + b1.length ≤ o2 ∨ o2 + b2.length ≤ o1)
    (h1 : o1 + b1.length ≤ l.length) (h2 : o2 + b2.length ≤ l.length) :
    writeAt (writeAt l o1 b1) o2 b2 = writeAt (writeAt l o2 b2) o1 b1 := by
  apply List.ext_getElem?
  intro t
  rw [writeAt_get (writeAt l o1 b1) b2 o2 t (by rw [writeAt_length _ _ _ h1]; exact h2),
    writeAt_get (writeAt l o2 b2) b1 o1 t (by rw [writeAt_length _ _ _ h2]; exact h1),
    writeAt_get l b1 o1 t h1, writeAt_get l b2 o2 t h2]
  by_cases a1 : t < o1 <;> by_cases a2 : t < o2 <;>
    by_cases a3 : t < o1 + b1.length <;> by_cases a4 : t < o2 + b2.length <;>
    simp only [a1, a2, a3, a4, ite_true, ite_false] <;> omega

/-- Loads and stores of bytes that do not overlap. -/
theorem load_store_apart {m m' : Mem} {p q : Pointer} {bs : List MemByte} {al al' n : Nat}
    (hw : m.WF) (h : m.storeBytes q bs al = .ok m') (hap : Apart p n q bs.length) :
    m'.loadBytes p n al' = m.loadBytes p n al' := by
  unfold loadBytes
  rw [check_store h]
  obtain ⟨id, off, a, hc, ha, -, rfl⟩ := storeBytes_ok h
  obtain ⟨a', ha', hq, -, -, hb1, hb2, -, hoff⟩ := check_some hc
  rw [ha] at ha'
  cases ha'
  have hlen : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  simp only [bind, Except.bind]
  split
  · rfl
  rename_i r hc'
  obtain ⟨j, off'⟩ := r
  obtain ⟨a2, ha2, hp, -, -, hc1, hc2, -, hoff'⟩ := check_some hc'
  rw [List.getElem?_set]
  by_cases e : id = j
  · subst e
    rw [ha] at ha2
    cases ha2
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 ha
    simp only [ite_true, hl, ha]
    rcases hap with hap | hap | hap
    · exact absurd (hp.trans hq.symm) hap
    · congr 1
      refine read_writeAt_other _ _ _ _ _ (.inl ?_) ?_ <;> omega
    · congr 1
      refine read_writeAt_other _ _ _ _ _ (.inr ?_) ?_ <;> omega
  · simp only [e, ite_false]

theorem storeBytes_of {m : Mem} {p : Pointer} {bs : List MemByte} {al : Nat} {id off : Nat}
    {a : Allocation} (hc : m.check p bs.length al = .ok (id, off)) (ha : m.allocs[id]? = some a)
    (hro : a.readOnly = false) :
    m.storeBytes p bs al =
      .ok { m with allocs := m.allocs.set id { a with bytes := writeAt a.bytes off bs } } := by
  unfold storeBytes
  simp [bind, Except.bind, hc, ha, hro]

/-- Two stores of bytes that do not overlap commute. -/
theorem store_store_apart {m mq r : Mem} {p q : Pointer} {bp bq : List MemByte} {ap aq : Nat}
    (hw : m.WF) (hq : m.storeBytes q bq aq = .ok mq) (hr : mq.storeBytes p bp ap = .ok r)
    (hap : Apart p bp.length q bq.length) :
    ∃ mp, m.storeBytes p bp ap = .ok mp ∧ mp.storeBytes q bq aq = .ok r := by
  obtain ⟨i, oq, a, hcq, ha, hroq, rfl⟩ := storeBytes_ok hq
  obtain ⟨j, op, b, hcp, hb, hrop, rfl⟩ := storeBytes_ok hr
  rw [check_store hq] at hcp
  obtain ⟨a', ha', hpq, -, -, hq1, hq2, -, hoq⟩ := check_some hcq
  obtain ⟨b', hb', hpp, -, -, hp1, hp2, -, hop⟩ := check_some hcp
  rw [ha] at ha'
  cases ha'
  have hla : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  obtain ⟨hil, -⟩ := List.getElem?_eq_some_iff.1 ha
  by_cases e : j = i
  · subst e
    rw [List.getElem?_set_self hil] at hb
    rw [ha] at hb'
    cases hb'
    simp only [Option.some.injEq] at hb
    subst hb
    have h1 := storeBytes_of hcp ha hrop
    refine ⟨_, h1, ?_⟩
    rw [storeBytes_of (a := { a with bytes := writeAt a.bytes op bp })
      (by rw [check_store h1]; exact hcq) (by rw [List.getElem?_set_self hil]) hroq]
    simp only [List.set_set]
    have hd : oq + bq.length ≤ op ∨ op + bp.length ≤ oq := by
      rcases hap with hap | hap | hap
      · exact absurd (hpp.trans hpq.symm) hap
      · right; omega
      · left; omega
    rw [writeAt_comm _ _ _ _ _ hd (by omega) (by omega)]
  · rw [List.getElem?_set_ne (Ne.symm e)] at hb
    have h1 := storeBytes_of hcp hb hrop
    refine ⟨_, h1, ?_⟩
    rw [storeBytes_of (by rw [check_store h1]; exact hcq)
      (by rw [List.getElem?_set_ne e]; exact ha) hroq]
    simp only
    rw [List.set_comm _ _ (Ne.symm e)]

/-! ## Integer objects -/

variable (dm : DataModel) (σ : Denv)

/-- The objects of distinct identifiers are the same object, or their
bytes do not overlap. -/
def Sep : Prop :=
  ∀ x y k k' p q, σ x = some (.obj k p) → σ y = some (.obj k' q) → p ≠ q →
    Apart p (dm.sizeOf k) q (dm.sizeOf k')

variable {dm σ}

theorem encodeInt_length (n : Nat) (v : Int) : (encodeInt n v).length = n := by
  simp [encodeInt, leBytes_length]

theorem writeInt_wf {m m' : Mem} {k : IntKind} {p : Pointer} {z : Int} (hw : m.WF)
    (h : writeInt dm m k p z = .ok m') : m'.WF := store_wf hw h

theorem read_write_apart {m m' : Mem} {kp kq : IntKind} {p q : Pointer} {z : Int} (hw : m.WF)
    (h : writeInt dm m kq q z = .ok m') (hap : Apart p (dm.sizeOf kp) q (dm.sizeOf kq)) :
    readInt dm m' kp p = readInt dm m kp p := by
  unfold readInt
  rw [load_store_apart hw h (by rw [encodeInt_length]; exact hap)]

theorem write_write_apart {m mq r : Mem} {kp kq : IntKind} {p q : Pointer} {w z : Int}
    (hw : m.WF) (hq : writeInt dm m kq q z = .ok mq) (hr : writeInt dm mq kp p w = .ok r)
    (hap : Apart p (dm.sizeOf kp) q (dm.sizeOf kq)) :
    ∃ mp, writeInt dm m kp p w = .ok mp ∧ writeInt dm mp kq q z = .ok r :=
  store_store_apart hw hq hr (by rw [encodeInt_length, encodeInt_length]; exact hap)

/-! ## Every order of evaluation -/

/-- An oracle: at each node of an expression, named by the path from the
root (the operand numbers, innermost first), whether the right operand
is evaluated first. -/
abbrev Oracle := List Nat → Bool

/-- The oracle of operand `i`. -/
def Oracle.sub (o : Oracle) (i : Nat) : Oracle := fun q => o (q ++ [i])

/-- Fail with unsequenced accesses where `c` holds. -/
def chk (c : Bool) : Except Err Unit := if c then .error .unseq else .ok ()

variable (dm σ)

/-- The value of a unary operator of the fragment on an operand of type
`k` with value `x` (§6.5.3.3). -/
def unopv (k : IntKind) (op : String) (x : Int) : Except UB Int :=
  let k := dm.promote k
  if op = "-" then dm.neg k (dm.convert k x)
  else if op = "~" then pure (dm.bnot k (dm.convert k x))
  else if op = "!" then pure (bit (x == 0))
  else pure (dm.convert k x)

/-- The value of a binary operator of the fragment, other than `&&` and
`||`, on operands of types `ka`, `kb` with values `x`, `y` (§6.5.5 to
§6.5.12). -/
def binv (op : Ast.BinOp) (ka kb : IntKind) (x y : Int) : Except UB Int :=
  let k := dm.commonKind ka kb
  match arithOf op, cmpOf op with
  | some aop, _ => arithE dm aop ka kb x y
  | none, some cop => pure (DataModel.cmp cop (dm.convert k x) (dm.convert k y))
  | none, none => pure 0

/-- `run` in the order the oracle chooses: at a binary operator whose
operands are unsequenced (§6.5p3), and between the value computation of
the left operand of a compound assignment and the evaluation of its
right operand (§6.5.16p3), the oracle says which comes first (`false`:
the left operand of a binary operator, and the right operand of a
compound assignment). Elsewhere
the order is the one the standard fixes, by sequence points (§6.5.13p4,
§6.5.14p4, §6.5.15p4, §6.5.17p2) or the dependence of a value on its
operands. -/
def runO (o : Oracle) (m : Mem) : Ast.Expr → Except Err (Int × Mem × Foot)
  | .const (.int v _) => pure (v, m, {})
  | .const (.char v _) => pure (v, m, {})
  | .ident x =>
    match σ x with
    | some (.obj k p) => lift (readInt dm m k p) >>= fun v => pure (v, m, { rd := [p] })
    | some (.enumC v) => pure (v, m, {})
    | none => pure (0, m, {})
  | .paren e => runO o m e
  | .unary op e =>
    runO (o.sub 0) m e >>= fun (x, m1, fe) =>
    lift (unopv dm ((tyE dm σ e).getD .int) op x) >>= fun v => pure (v, m1, fe)
  | .binary op a b =>
    match op with
    | .land =>
      runO (o.sub 0) m a >>= fun (x, m1, fa) =>
      if x == 0 then pure (0, m1, fa.settle) else
        runO (o.sub 1) m1 b >>= fun (y, m2, fb) => pure (bit (y != 0), m2, fa.seq fb)
    | .lor =>
      runO (o.sub 0) m a >>= fun (x, m1, fa) =>
      if x == 0 then
        runO (o.sub 1) m1 b >>= fun (y, m2, fb) => pure (bit (y != 0), m2, fa.seq fb)
      else pure (1, m1, fa.settle)
    | op =>
      (if o [] then
        runO (o.sub 1) m b >>= fun (y, m1, fb) =>
        runO (o.sub 0) m1 a >>= fun (x, m2, fa) => pure (x, y, m2, fa, fb)
      else
        runO (o.sub 0) m a >>= fun (x, m1, fa) =>
        runO (o.sub 1) m1 b >>= fun (y, m2, fb) => pure (x, y, m2, fa, fb)) >>=
      fun (x, y, m2, fa, fb) =>
      chk (fa.clash fb) >>= fun _ =>
      lift (binv dm op ((tyE dm σ a).getD .int) ((tyE dm σ b).getD .int) x y) >>= fun v =>
      pure (v, m2, fa.union fb)
  | .cond c a b =>
    let k := dm.commonKind ((tyE dm σ a).getD .int) ((tyE dm σ b).getD .int)
    runO (o.sub 0) m c >>= fun (x, m1, fc) =>
    if x != 0 then
      runO (o.sub 1) m1 a >>= fun (y, m2, fa) => pure (dm.convert k y, m2, fc.seq fa)
    else
      runO (o.sub 2) m1 b >>= fun (y, m2, fb) => pure (dm.convert k y, m2, fc.seq fb)
  | .comma a b =>
    runO (o.sub 0) m a >>= fun (_, m1, fa) =>
    runO (o.sub 1) m1 b >>= fun (y, m2, fb) => pure (y, m2, fa.seq fb)
  | .assign op l r =>
    match target σ l with
    | some (k, p) =>
      if op = "=" then
        runO (o.sub 0) m r >>= fun (y, m1, fr) =>
        chk (fr.pend.contains p) >>= fun _ =>
        lift (writeInt dm m1 k p (dm.convert k y)) >>= fun m' =>
        lift (readInt dm m' k p) >>= fun z =>
        pure (z, m', ⟨fr.rd, p :: fr.wr, p :: fr.pend⟩)
      else
        match compoundOf op with
        | some aop =>
          (if o [] then
            lift (readInt dm m k p) >>= fun old =>
            runO (o.sub 0) m r >>= fun (y, m1, fr) =>
            chk (fr.wr.contains p) >>= fun _ => pure (old, y, m1, fr)
          else
            runO (o.sub 0) m r >>= fun (y, m1, fr) =>
            chk (fr.wr.contains p) >>= fun _ =>
            lift (readInt dm m1 k p) >>= fun old => pure (old, y, m1, fr)) >>=
          fun (old, y, m1, fr) =>
          lift (arithE dm aop k ((tyE dm σ r).getD .int) old y) >>= fun res =>
          lift (writeInt dm m1 k p (dm.convert k res)) >>= fun m' =>
          pure (dm.convert k res, m', ⟨p :: fr.rd, p :: fr.wr, p :: fr.pend⟩)
        | none => pure (0, m, {})
    | none => pure (0, m, {})
  | .prefix dec l =>
    match target σ l with
    | some (k, p) =>
      lift (readInt dm m k p) >>= fun old =>
      lift (arithE dm (if dec then .sub else .add) k .int old 1) >>= fun res =>
      lift (writeInt dm m k p (dm.convert k res)) >>= fun m' =>
      pure (dm.convert k res, m', ⟨[p], [p], [p]⟩)
    | none => pure (0, m, {})
  | .postfix dec l =>
    match target σ l with
    | some (k, p) =>
      lift (readInt dm m k p) >>= fun old =>
      lift (arithE dm (if dec then .sub else .add) k .int old 1) >>= fun res =>
      lift (writeInt dm m k p (dm.convert k res)) >>= fun m' =>
      pure (old, m', ⟨[p], [p], [p]⟩)
    | none => pure (0, m, {})
  | _ => pure (0, m, {})

variable {dm σ}

@[simp] theorem Oracle.sub_const (b : Bool) (i : Nat) : Oracle.sub (fun _ => b) i = fun _ => b :=
  rfl

/-- Where the oracle always answers `false`, `runO` is `run`. -/
theorem runO_left : ∀ (e : Ast.Expr) (m : Mem), runO dm σ (fun _ => false) m e = run dm σ m e
  | .const t, m => by cases t <;> rfl
  | .ident x, m => rfl
  | .paren e, m => by simp only [runO, run]; exact runO_left e m
  | .unary op e, m => by
    simp only [runO, run, Oracle.sub_const, runO_left e, unopv]
  | .binary op a b, m => by
    simp only [runO, run, Oracle.sub_const, runO_left a, runO_left b]
    simp only [bind, Except.bind]
    rcases run dm σ m a with _ | ⟨x, m1, fa⟩
    · cases op <;> rfl
    · cases op <;> try rfl
      all_goals
        dsimp only [Bool.false_eq_true, ↓reduceIte]
        rcases run dm σ m1 b with _ | ⟨y, m2, fb⟩
        · rfl
        · dsimp only [chk, pure, Except.pure]
          by_cases hc : fa.clash fb = true <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, binv] <;>
            rfl
  | .cond c a b, m => by
    simp only [runO, run, Oracle.sub_const, runO_left c, runO_left a, runO_left b]
  | .comma a b, m => by
    simp only [runO, run, Oracle.sub_const, runO_left a, runO_left b]
  | .assign op l r, m => by
    simp only [runO, run, Oracle.sub_const, runO_left r]
    rcases target σ l with _ | ⟨k, p⟩
    · rfl
    · dsimp only
      split
      · simp only [bind, Except.bind]
        rcases run dm σ m r with _ | ⟨y, m1, fr⟩
        · rfl
        · dsimp only [chk]
          cases fr.pend.contains p <;> rfl
      · rcases compoundOf op with _ | aop
        · rfl
        · simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
          rcases run dm σ m r with _ | ⟨y, m1, fr⟩
          · rfl
          · dsimp only [chk]
            cases fr.wr.contains p
            · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
              rcases lift (readInt dm m1 k p) with _ | old <;> rfl
            · rfl
  | .prefix dec l, m => rfl
  | .postfix dec l, m => rfl
  | .string _, m => rfl
  | .generic .., m => rfl
  | .index .., m => rfl
  | .call .., m => rfl
  | .member .., m => rfl
  | .trailing .., m | .compound .., m => rfl
  | .sizeofE .., m => rfl
  | .sizeofT .., m => rfl
  | .alignofT .., m => rfl
  | .cast .., m => rfl

/-! ## Taking a successful evaluation apart -/

theorem ebind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem lift_eq_ok {α : Type} {x : Except UB α} {a : α} : lift x = .ok a ↔ x = .ok a := by
  cases x <;> simp [lift, Except.mapError]

theorem pure_eq_ok {α : Type} {a b : α} : (pure a : Except Err α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem throw_ne_ok {α : Type} {e : Err} {b : α} : ¬ (throw e : Except Err α) = .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem ite_throw_ok {α : Type} {c : Prop} [Decidable c] {e : Err} {x : Except Err α} {b : α} :
    (if c then throw e else x) = .ok b ↔ ¬ c ∧ x = .ok b := by
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw]

theorem when_throw_ok {c : Prop} [Decidable c] {e : Err} {b : Unit} :
    (if c then (throw e : Except Err Unit) else pure ()) = .ok b ↔ ¬ c := by
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem chk_ok {c : Bool} {u : Unit} : chk c = .ok u ↔ c = false := by
  cases c <;> simp [chk]

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {x y : Except Err α} {b : α} :
    (if c then x else y) = .ok b ↔ (c ∧ x = .ok b) ∨ (¬ c ∧ y = .ok b) := by
  split <;> simp_all

/-- The simp set that takes a successful evaluation apart. -/
macro "ro_simp" " at " h:ident : tactic =>
  `(tactic| simp only [runO, ebind_ok, lift_eq_ok, pure_eq_ok, chk_ok, Prod.mk.injEq, ite_ok,
    Prod.exists, exists_and_left, exists_eq_left, Except.ok.injEq, exists_const] at $h:ident)

/-! ## What an evaluation leaves -/

/-- From `m` to `m'` memory stays well-formed, and the objects of the
identifiers in scope not in `W` keep their values. -/
def Kp (dm : DataModel) (σ : Denv) (m m' : Mem) (W : List Pointer) : Prop :=
  m'.WF ∧ ∀ y kq q, σ y = some (.obj kq q) → q ∉ W → readInt dm m' kq q = readInt dm m kq q

theorem Kp.refl {m : Mem} (hw : m.WF) (W : List Pointer) : Kp dm σ m m W :=
  ⟨hw, fun _ _ _ _ _ => rfl⟩

theorem Kp.mono {m m' : Mem} {W W' : List Pointer} (h : Kp dm σ m m' W) (hs : ∀ q ∈ W, q ∈ W') :
    Kp dm σ m m' W' :=
  ⟨h.1, fun y kq q hy hq => h.2 y kq q hy (fun h' => hq (hs q h'))⟩

theorem Kp.trans {m m1 m2 : Mem} {W1 W2 W : List Pointer} (h1 : Kp dm σ m m1 W1)
    (h2 : Kp dm σ m1 m2 W2) (s1 : ∀ q ∈ W1, q ∈ W) (s2 : ∀ q ∈ W2, q ∈ W) : Kp dm σ m m2 W :=
  ⟨h2.1, fun y kq q hy hq => by
    rw [h2.2 y kq q hy (fun h' => hq (s2 q h')), h1.2 y kq q hy (fun h' => hq (s1 q h'))]⟩

theorem Kp.write (hs : Sep dm σ) {m m' : Mem} {x : String} {k : IntKind} {p : Pointer} {z : Int}
    (hx : σ x = some (.obj k p)) (hw : m.WF) (h : writeInt dm m k p z = .ok m') :
    Kp dm σ m m' [p] :=
  ⟨writeInt_wf hw h, fun y kq q hy hq =>
    read_write_apart hw h (hs y x kq k q p hy hx (fun e => hq (by simp [e])))⟩

theorem target_obj {l : Ast.Expr} {k : IntKind} {p : Pointer} (h : target σ l = some (k, p)) :
    ∃ x, σ x = some (.obj k p) := by
  unfold target at h
  split at h
  · rename_i x
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨x, by assumption⟩
      · cases h
  · cases h

/-- An evaluation keeps memory well-formed and leaves the objects it
does not modify as they were. -/
theorem runO_keep (hs : Sep dm σ) : ∀ (o : Oracle) (e : Ast.Expr) (m : Mem) {v : Int} {m' : Mem}
    {f : Foot}, runO dm σ o m e = .ok (v, m', f) → m.WF → Kp dm σ m m' f.wr
  | o, .const t, m, v, m', f, h, hw => by
    cases t <;> (simp only [runO, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h) <;>
      (obtain ⟨-, rfl, rfl⟩ := h) <;> exact Kp.refl hw _
  | o, .ident x, m, v, m', f, h, hw => by
    simp only [runO] at h
    split at h <;> ro_simp at h
    · obtain ⟨_, -, -, rfl, rfl⟩ := h; exact Kp.refl hw _
    · obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
    · obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
  | o, .paren e, m, v, m', f, h, hw => by
    simp only [runO] at h; exact runO_keep hs o e m h hw
  | o, .unary op e, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨x, m1, fe, h1, _, -, -, rfl, rfl⟩ := h
    exact runO_keep hs _ e m h1 hw
  | o, .binary op a b, m, v, m', f, h, hw => by
    simp only [runO] at h
    split at h <;> ro_simp at h
    · obtain ⟨x, m1, fa, h1, ⟨-, -, rfl, rfl⟩ | ⟨-, y, m2, fb, h2, -, rfl, rfl⟩⟩ := h
      · exact (runO_keep hs _ a m h1 hw).mono (by intro q hq; exact hq)
      · have k1 := runO_keep hs _ a m h1 hw
        exact k1.trans (runO_keep hs _ b m1 h2 k1.1) (by simp [Foot.seq]; intro q hq; simp [hq])
          (by simp [Foot.seq]; intro q hq; simp [hq])
    · obtain ⟨x, m1, fa, h1, ⟨-, y, m2, fb, h2, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩⟩ := h
      · have k1 := runO_keep hs _ a m h1 hw
        exact k1.trans (runO_keep hs _ b m1 h2 k1.1) (by simp [Foot.seq]; intro q hq; simp [hq])
          (by simp [Foot.seq]; intro q hq; simp [hq])
      · exact (runO_keep hs _ a m h1 hw).mono (by intro q hq; exact hq)
    · obtain ⟨x, y, m2, fa, fb, hr, -, w, -, rfl, rfl, rfl⟩ := h
      rcases hr with ⟨-, y', m1, fb', h1, x', m2', fa', h2, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨-, x', m1, fa', h1, y', m2', fb', h2, rfl, rfl, rfl, rfl, rfl⟩
      · have k1 := runO_keep hs _ b m h1 hw
        exact k1.trans (runO_keep hs _ a m1 h2 k1.1) (by simp [Foot.union]; intro q hq; simp [hq])
          (by simp [Foot.union]; intro q hq; simp [hq])
      · have k1 := runO_keep hs _ a m h1 hw
        exact k1.trans (runO_keep hs _ b m1 h2 k1.1) (by simp [Foot.union]; intro q hq; simp [hq])
          (by simp [Foot.union]; intro q hq; simp [hq])
  | o, .cond c a b, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨x, m1, fc, h1, ⟨-, y, m2, fa, h2, -, rfl, rfl⟩ | ⟨-, y, m2, fb, h2, -, rfl, rfl⟩⟩ := h
    all_goals
      have k1 := runO_keep hs _ c m h1 hw
      exact k1.trans (runO_keep hs _ _ m1 h2 k1.1) (by simp [Foot.seq]; intro q hq; simp [hq])
        (by simp [Foot.seq]; intro q hq; simp [hq])
  | o, .comma a b, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨x, m1, fa, h1, y, m2, fb, h2, rfl, rfl, rfl⟩ := h
    have k1 := runO_keep hs _ a m h1 hw
    exact k1.trans (runO_keep hs _ b m1 h2 k1.1) (by simp [Foot.seq]; intro q hq; simp [hq])
      (by simp [Foot.seq]; intro q hq; simp [hq])
  | o, .assign op l r, m, v, m', f, h, hw => by
    simp only [runO] at h
    split at h
    · rename_i k p ht
      obtain ⟨x, hx⟩ := target_obj ht
      split at h
      · ro_simp at h
        obtain ⟨y, m1, fr, h1, -, m2, hw2, z, -, rfl, rfl, rfl⟩ := h
        have k1 := runO_keep hs _ r m h1 hw
        exact k1.trans (Kp.write hs hx k1.1 hw2) (by intro q hq; simp [hq])
          (by intro q hq; simp_all)
      · split at h
        · ro_simp at h
          obtain ⟨old, y, m1, fr, hr, res, -, m2, hw2, -, rfl, rfl⟩ := h
          rcases hr with ⟨-, old', -, y', m1', fr', h1, -, rfl, rfl, rfl, rfl⟩ |
            ⟨-, y', m1', fr', h1, -, old', -, rfl, rfl, rfl, rfl⟩
          all_goals
            have k1 := runO_keep hs _ r m h1 hw
            exact k1.trans (Kp.write hs hx k1.1 hw2) (by intro q hq; simp [hq])
              (by intro q hq; simp_all)
        · ro_simp at h
          obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
    · ro_simp at h
      obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
  | o, .prefix dec l, m, v, m', f, h, hw => by
    simp only [runO] at h
    split at h
    · rename_i k p ht
      obtain ⟨x, hx⟩ := target_obj ht
      ro_simp at h
      obtain ⟨old, -, res, -, m2, hw2, -, rfl, rfl⟩ := h
      exact (Kp.write hs hx hw hw2).mono (by intro q hq; simpa using hq)
    · ro_simp at h
      obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
  | o, .postfix dec l, m, v, m', f, h, hw => by
    simp only [runO] at h
    split at h
    · rename_i k p ht
      obtain ⟨x, hx⟩ := target_obj ht
      ro_simp at h
      obtain ⟨old, -, res, -, m2, hw2, -, rfl, rfl⟩ := h
      exact (Kp.write hs hx hw hw2).mono (by intro q hq; simpa using hq)
    · ro_simp at h
      obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
  | o, .string t, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _
  | o, .generic .., m, v, m', f, h, hw
  | o, .index .., m, v, m', f, h, hw
  | o, .call .., m, v, m', f, h, hw
  | o, .member .., m, v, m', f, h, hw
  | o, .trailing .., m, v, m', f, h, hw | o, .compound .., m, v, m', f, h, hw
  | o, .sizeofE .., m, v, m', f, h, hw
  | o, .sizeofT .., m, v, m', f, h, hw
  | o, .alignofT .., m, v, m', f, h, hw
  | o, .cast .., m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨-, rfl, rfl⟩ := h; exact Kp.refl hw _

/-! ## Moving an evaluation before a store -/

@[simp] theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a :=
  rfl

@[simp] theorem lift_ok' {α : Type} (a : α) : lift (.ok a : Except UB α) = .ok a := rfl

theorem chk_false : chk false = .ok () := rfl

theorem nmem_l {q : Pointer} {l1 l2 : List Pointer} (h : q ∉ l1 ++ l2) : q ∉ l1 :=
  fun h' => h (List.mem_append_left _ h')

theorem nmem_r {q : Pointer} {l1 l2 : List Pointer} (h : q ∉ l1 ++ l2) : q ∉ l2 :=
  fun h' => h (List.mem_append_right _ h')

theorem nmem_t {q p : Pointer} {l : List Pointer} (h : q ∉ p :: l) : q ∉ l :=
  fun h' => h (List.mem_cons_of_mem _ h')

theorem nmem_h {q p : Pointer} {l : List Pointer} (h : q ∉ p :: l) : p ≠ q :=
  fun e => h (by simp [e])

theorem apart_of (hs : Sep dm σ) {x y : String} {k kq : IntKind} {p q : Pointer}
    (hx : σ x = some (.obj k p)) (hy : σ y = some (.obj kq q)) (hne : p ≠ q) :
    Apart p (dm.sizeOf k) q (dm.sizeOf kq) := hs x y k kq p q hx hy hne

/-- An evaluation that neither reads nor modifies the object at `q`,
run after a store to it, gives what it gives before the store, which
then follows. -/
theorem runO_past (hs : Sep dm σ) {y : String} {kq : IntKind} {q : Pointer} {z : Int}
    (hy : σ y = some (.obj kq q)) :
    ∀ (o : Oracle) (e : Ast.Expr) (m mq : Mem) {v : Int} {m'' : Mem} {f : Foot},
      runO dm σ o mq e = .ok (v, m'', f) → m.WF → writeInt dm m kq q z = .ok mq →
      q ∉ f.rd → q ∉ f.wr →
      ∃ m', runO dm σ o m e = .ok (v, m', f) ∧ writeInt dm m' kq q z = .ok m''
  | o, .const t, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    cases t <;> (simp only [runO, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h) <;>
      (obtain ⟨rfl, rfl, rfl⟩ := h) <;> exact ⟨m, rfl, hq⟩
  | o, .ident x, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    simp only [runO] at h ⊢
    rcases hx : σ x with _ | (⟨k, p⟩ | c) <;> simp only [hx] at h ⊢ <;> ro_simp at h
    · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
    · obtain ⟨w, hv, rfl, rfl, rfl⟩ := h
      have hne : p ≠ q := fun e => hr (by simp [e])
      rw [read_write_apart hw hq (apart_of hs hx hy hne)] at hv
      exact ⟨m, by simp [hv, pure, Except.pure], hq⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .paren e, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    simp only [runO] at h ⊢; exact runO_past hs hy o e m mq h hw hq hr hwr
  | o, .unary op e, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨x, m1, fe, h1, w, hu, rfl, rfl, rfl⟩ := h
    obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ e m mq h1 hw hq hr hwr
    exact ⟨m1', by simp only [runO, e1, ok_bind, hu, lift_ok']; rfl, w1⟩
  | o, .binary op a b, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    simp only [runO] at h ⊢
    split at h <;> ro_simp at h
    · obtain ⟨x, m1, fa, h1, ⟨hx0, rfl, rfl, rfl⟩ | ⟨hx0, y', m2, fb, h2, rfl, rfl, rfl⟩⟩ := h
      · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ a m mq h1 hw hq hr hwr
        exact ⟨m1', by simp only [e1, ok_bind, hx0, ↓reduceIte]; rfl, w1⟩
      · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ a m mq h1 hw hq (nmem_l hr) (nmem_l hwr)
        obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ b m1' m1 h2 (runO_keep hs _ a m e1 hw).1 w1
          (nmem_r hr) (nmem_r hwr)
        exact ⟨m2', by simp only [e1, ok_bind, hx0, ↓reduceIte, e2, Bool.false_eq_true]; rfl, w2⟩
    · obtain ⟨x, m1, fa, h1, ⟨hx0, y', m2, fb, h2, rfl, rfl, rfl⟩ | ⟨hx0, rfl, rfl, rfl⟩⟩ := h
      · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ a m mq h1 hw hq (nmem_l hr) (nmem_l hwr)
        obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ b m1' m1 h2 (runO_keep hs _ a m e1 hw).1 w1
          (nmem_r hr) (nmem_r hwr)
        exact ⟨m2', by simp only [e1, ok_bind, hx0, ↓reduceIte, e2]; rfl, w2⟩
      · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ a m mq h1 hw hq hr hwr
        exact ⟨m1', by simp only [e1, ok_bind, hx0, ↓reduceIte, Bool.false_eq_true]; rfl, w1⟩
    · rename_i hl hr'
      obtain ⟨x, y, m2, fa, fb, hor, hc, w, hb, rfl, rfl, rfl⟩ := h
      rcases hor with ⟨ho, y', m1, fb', h1, x', m2x, fa', h2, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨ho, x', m1, fa', h1, y', m2x, fb', h2, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ b m mq h1 hw hq (nmem_r hr) (nmem_r hwr)
        obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ a m1' m1 h2 (runO_keep hs _ b m e1 hw).1 w1
          (nmem_l hr) (nmem_l hwr)
        refine ⟨m2', ?_, w2⟩
        simp only [ho, ↓reduceIte, e1, ok_bind, pure_bind, e2, hc, chk_false, hb, lift_ok']; rfl
      · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ a m mq h1 hw hq (nmem_l hr) (nmem_l hwr)
        obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ b m1' m1 h2 (runO_keep hs _ a m e1 hw).1 w1
          (nmem_r hr) (nmem_r hwr)
        refine ⟨m2', ?_, w2⟩
        simp only [ho, Bool.false_eq_true, ↓reduceIte, e1, ok_bind, pure_bind, e2, hc, chk_false, hb, lift_ok']
        rfl
  | o, .cond c a b, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨x, m1, fc, h1, ⟨hx0, y', m2, fa, h2, rfl, rfl, rfl⟩ | ⟨hx0, y', m2, fb, h2, rfl, rfl, rfl⟩⟩ := h
    · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ c m mq h1 hw hq (nmem_l hr) (nmem_l hwr)
      obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ a m1' m1 h2 (runO_keep hs _ c m e1 hw).1 w1
        (nmem_r hr) (nmem_r hwr)
      exact ⟨m2', by simp only [runO, e1, ok_bind, hx0, ↓reduceIte, e2]; rfl, w2⟩
    · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ c m mq h1 hw hq (nmem_l hr) (nmem_l hwr)
      obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ b m1' m1 h2 (runO_keep hs _ c m e1 hw).1 w1
        (nmem_r hr) (nmem_r hwr)
      exact ⟨m2', by simp only [runO, e1, ok_bind, hx0, Bool.false_eq_true, ↓reduceIte, e2]; rfl, w2⟩
  | o, .comma a b, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨x, m1, fa, h1, y', m2, fb, h2, rfl, rfl, rfl⟩ := h
    obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ a m mq h1 hw hq (nmem_l hr) (nmem_l hwr)
    obtain ⟨m2', e2, w2⟩ := runO_past hs hy _ b m1' m1 h2 (runO_keep hs _ a m e1 hw).1 w1
      (nmem_r hr) (nmem_r hwr)
    exact ⟨m2', by simp only [runO, e1, ok_bind, e2]; rfl, w2⟩
  | o, .assign op l r, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · ro_simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
    obtain ⟨x, hx⟩ := target_obj ht
    split at h
    · rename_i hop
      ro_simp at h
      obtain ⟨y', m1, fr, h1, hc, m2, hw2, z', hz, rfl, rfl, rfl⟩ := h
      have hpq : p ≠ q := nmem_h hwr
      obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ r m mq h1 hw hq hr (nmem_t hwr)
      have hw1 := (runO_keep hs _ r m e1 hw).1
      obtain ⟨mp, ep, wp⟩ := write_write_apart hw1 w1 hw2 (apart_of hs hx hy hpq)
      rw [read_write_apart (writeInt_wf hw1 ep) wp (apart_of hs hx hy hpq)] at hz
      exact ⟨mp, by simp only [hop, ↓reduceIte, e1, ok_bind, hc, chk_false, ep, lift_ok', hz]; rfl,
        wp⟩
    · rename_i hop
      split at h
      · rename_i aop hco
        simp only [hop, ↓reduceIte]
        ro_simp at h
        obtain ⟨old, y', m1, fr, hor, res, hres, m2, hw2, rfl, rfl, rfl⟩ := h
        have hpq : p ≠ q := nmem_h hwr
        rcases hor with ⟨ho, old', hold, y'', m1x, fr', h1, hc, rfl, rfl, rfl, rfl⟩ |
          ⟨ho, y'', m1x, fr', h1, hc, old', hold, rfl, rfl, rfl, rfl⟩
        · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ r m mq h1 hw hq (nmem_t hr) (nmem_t hwr)
          have hw1 := (runO_keep hs _ r m e1 hw).1
          rw [read_write_apart hw hq (apart_of hs hx hy hpq)] at hold
          obtain ⟨mp, ep, wp⟩ := write_write_apart hw1 w1 hw2 (apart_of hs hx hy hpq)
          exact ⟨mp, by simp only [ho, ↓reduceIte, e1, ok_bind, hc, chk_false,
            hold, lift_ok', pure_bind, hres, ep]; rfl, wp⟩
        · obtain ⟨m1', e1, w1⟩ := runO_past hs hy _ r m mq h1 hw hq (nmem_t hr) (nmem_t hwr)
          have hw1 := (runO_keep hs _ r m e1 hw).1
          rw [read_write_apart hw1 w1 (apart_of hs hx hy hpq)] at hold
          obtain ⟨mp, ep, wp⟩ := write_write_apart hw1 w1 hw2 (apart_of hs hx hy hpq)
          exact ⟨mp, by simp only [ho, Bool.false_eq_true, ↓reduceIte, e1, ok_bind, hc, chk_false, hold, lift_ok',
            pure_bind, hres, ep]; rfl, wp⟩
      · rename_i hco
        simp only [hop, ↓reduceIte]
        ro_simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .prefix dec l, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · ro_simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
    obtain ⟨x, hx⟩ := target_obj ht
    ro_simp at h
    obtain ⟨old, hold, res, hres, m2, hw2, rfl, rfl, rfl⟩ := h
    have hpq : p ≠ q := nmem_h hwr
    rw [read_write_apart hw hq (apart_of hs hx hy hpq)] at hold
    obtain ⟨mp, ep, wp⟩ := write_write_apart hw hq hw2 (apart_of hs hx hy hpq)
    exact ⟨mp, by simp only [hold, lift_ok', ok_bind, hres, ep]; rfl, wp⟩
  | o, .postfix dec l, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · ro_simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
    obtain ⟨x, hx⟩ := target_obj ht
    ro_simp at h
    obtain ⟨old, hold, res, hres, m2, hw2, rfl, rfl, rfl⟩ := h
    have hpq : p ≠ q := nmem_h hwr
    rw [read_write_apart hw hq (apart_of hs hx hy hpq)] at hold
    obtain ⟨mp, ep, wp⟩ := write_write_apart hw hq hw2 (apart_of hs hx hy hpq)
    exact ⟨mp, by simp only [hold, lift_ok', ok_bind, hres, ep]; rfl, wp⟩
  | o, .string _, m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .generic .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .index .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .call .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .member .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .trailing .., m, mq, v, m'', f, h, hw, hq, hr, hwr | o, .compound .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .sizeofE .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .sizeofT .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .alignofT .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩
  | o, .cast .., m, mq, v, m'', f, h, hw, hq, hr, hwr => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m, rfl, hq⟩


/-! ## Two evaluations without conflict commute -/

/-- Neither of two evaluations modifies an object the other reads or
modifies. -/
def Disj (fa fb : Foot) : Prop :=
  (∀ p ∈ fa.wr, p ∉ fb.rd ∧ p ∉ fb.wr) ∧ (∀ p ∈ fb.wr, p ∉ fa.rd)

theorem Disj.mono {fa fa' fb : Foot} (h : Disj fa fb) (hr : ∀ p ∈ fa'.rd, p ∈ fa.rd)
    (hw : ∀ p ∈ fa'.wr, p ∈ fa.wr) : Disj fa' fb :=
  ⟨fun p hp => h.1 p (hw p hp), fun p hp h' => h.2 p hp (hr p h')⟩

theorem disj_of_clash {fa fb : Foot} (h : fa.clash fb = false) : Disj fa fb ∧ Disj fb fa := by
  simp only [Foot.clash, Bool.or_eq_false_iff, List.any_eq_false, Bool.or_eq_true,
    List.contains_iff_mem, not_or] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨fun p hp => h1 p hp, fun p hp h' => h2 p hp h'⟩,
    ⟨fun p hp => ⟨h2 p hp, fun h' => (h1 p h').2 hp⟩, fun p hp h' => (h1 p hp).1 h'⟩⟩

theorem sub_l {l1 l2 : List Pointer} : ∀ p ∈ l1, p ∈ l1 ++ l2 := fun _ h => List.mem_append_left _ h

theorem sub_r {l1 l2 : List Pointer} : ∀ p ∈ l2, p ∈ l1 ++ l2 := fun _ h => List.mem_append_right _ h

theorem sub_t {q : Pointer} {l : List Pointer} : ∀ p ∈ l, p ∈ q :: l := fun _ h => List.mem_cons_of_mem _ h

theorem sub_rfl {l : List Pointer} : ∀ p ∈ l, p ∈ l := fun _ h => h

/-- An evaluation `a` then an evaluation `b`, neither of which modifies
what the other reads or modifies, give the same results and the same
memory in the other order. -/
theorem runO_comm (hs : Sep dm σ) {ob : Oracle} {b : Ast.Expr} :
    ∀ (oa : Oracle) (a : Ast.Expr) (m : Mem) {x : Int} {m1 : Mem} {fa : Foot} {y : Int} {m2 : Mem}
      {fb : Foot}, runO dm σ oa m a = .ok (x, m1, fa) → runO dm σ ob m1 b = .ok (y, m2, fb) →
      m.WF → Disj fa fb →
      ∃ mb, runO dm σ ob m b = .ok (y, mb, fb) ∧ runO dm σ oa mb a = .ok (x, m2, fa)
  | o, .const t, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    cases t <;> (simp only [runO, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h) <;>
      (obtain ⟨rfl, rfl, rfl⟩ := h) <;> exact ⟨m2, hb, rfl⟩
  | o, .ident v, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    simp only [runO] at h ⊢
    rcases hx : σ v with _ | (⟨k, p⟩ | c) <;> simp only [hx] at h ⊢ <;> ro_simp at h
    · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
    · obtain ⟨w, hv, rfl, rfl, rfl⟩ := h
      have hp : p ∉ fb.wr := fun h' => hd.2 p h' (by simp)
      rw [← (runO_keep hs ob b m hb hw).2 v k p hx hp] at hv
      exact ⟨m2, hb, by simp only [hv, lift_ok', ok_bind]; rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .paren e, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    simp only [runO] at h ⊢; exact runO_comm hs o e m h hb hw hd
  | o, .unary op e, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨x0, m0, fe, h1, w, hu, rfl, rfl, rfl⟩ := h
    obtain ⟨mb, eb, ea⟩ := runO_comm hs _ e m h1 hb hw hd
    exact ⟨mb, eb, by simp only [runO, ea, ok_bind, hu, lift_ok']; rfl⟩
  | o, .binary op a c, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    simp only [runO] at h ⊢
    split at h <;> ro_simp at h
    · obtain ⟨x0, m0, fa0, h1, ⟨hx0, rfl, rfl, rfl⟩ | ⟨hx0, y', m3, fc, h2, rfl, rfl, rfl⟩⟩ := h
      · obtain ⟨mb, eb, ea⟩ := runO_comm hs _ a m h1 hb hw (hd.mono sub_rfl sub_rfl)
        exact ⟨mb, eb, by simp only [ea, ok_bind, hx0, ↓reduceIte]; rfl⟩
      · have hw0 := (runO_keep hs _ a m h1 hw).1
        obtain ⟨mb1, eb1, ec⟩ := runO_comm hs _ c m0 h2 hb hw0 (hd.mono sub_r sub_r)
        obtain ⟨mb, eb, ea⟩ := runO_comm hs _ a m h1 eb1 hw (hd.mono sub_l sub_l)
        exact ⟨mb, eb, by simp only [ea, ok_bind, hx0, Bool.false_eq_true, ↓reduceIte, ec]; rfl⟩
    · obtain ⟨x0, m0, fa0, h1, ⟨hx0, y', m3, fc, h2, rfl, rfl, rfl⟩ | ⟨hx0, rfl, rfl, rfl⟩⟩ := h
      · have hw0 := (runO_keep hs _ a m h1 hw).1
        obtain ⟨mb1, eb1, ec⟩ := runO_comm hs _ c m0 h2 hb hw0 (hd.mono sub_r sub_r)
        obtain ⟨mb, eb, ea⟩ := runO_comm hs _ a m h1 eb1 hw (hd.mono sub_l sub_l)
        exact ⟨mb, eb, by simp only [ea, ok_bind, hx0, ↓reduceIte, ec]; rfl⟩
      · obtain ⟨mb, eb, ea⟩ := runO_comm hs _ a m h1 hb hw (hd.mono sub_rfl sub_rfl)
        exact ⟨mb, eb, by simp only [ea, ok_bind, hx0, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    · obtain ⟨x0, y0, m3, fa0, fc, hor, hc, w, hbin, rfl, rfl, rfl⟩ := h
      rcases hor with ⟨ho, y', m0, fc', h1, x', m3', fa', h2, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨ho, x', m0, fa', h1, y', m3', fc', h2, rfl, rfl, rfl, rfl, rfl⟩
      · have hw0 := (runO_keep hs _ c m h1 hw).1
        obtain ⟨mb1, eb1, ea⟩ := runO_comm hs _ a m0 h2 hb hw0 (hd.mono sub_l sub_l)
        obtain ⟨mb, eb, ec⟩ := runO_comm hs _ c m h1 eb1 hw (hd.mono sub_r sub_r)
        exact ⟨mb, eb, by simp only [ho, ↓reduceIte, ec, ok_bind, ea, pure_bind, hc, chk_false,
          hbin, lift_ok']; rfl⟩
      · have hw0 := (runO_keep hs _ a m h1 hw).1
        obtain ⟨mb1, eb1, ec⟩ := runO_comm hs _ c m0 h2 hb hw0 (hd.mono sub_r sub_r)
        obtain ⟨mb, eb, ea⟩ := runO_comm hs _ a m h1 eb1 hw (hd.mono sub_l sub_l)
        exact ⟨mb, eb, by simp only [ho, Bool.false_eq_true, ↓reduceIte, ea, ok_bind, ec, pure_bind,
          hc, chk_false, hbin, lift_ok']; rfl⟩
  | o, .cond c a e, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨x0, m0, fc, h1, ⟨hx0, y', m3, fa', h2, rfl, rfl, rfl⟩ | ⟨hx0, y', m3, fe, h2, rfl, rfl, rfl⟩⟩ := h
    · have hw0 := (runO_keep hs _ c m h1 hw).1
      obtain ⟨mb1, eb1, ea⟩ := runO_comm hs _ a m0 h2 hb hw0 (hd.mono sub_r sub_r)
      obtain ⟨mb, eb, ec⟩ := runO_comm hs _ c m h1 eb1 hw (hd.mono sub_l sub_l)
      exact ⟨mb, eb, by simp only [runO, ec, ok_bind, hx0, ↓reduceIte, ea]; rfl⟩
    · have hw0 := (runO_keep hs _ c m h1 hw).1
      obtain ⟨mb1, eb1, ea⟩ := runO_comm hs _ e m0 h2 hb hw0 (hd.mono sub_r sub_r)
      obtain ⟨mb, eb, ec⟩ := runO_comm hs _ c m h1 eb1 hw (hd.mono sub_l sub_l)
      exact ⟨mb, eb, by simp only [runO, ec, ok_bind, hx0, Bool.false_eq_true, ↓reduceIte, ea]; rfl⟩
  | o, .comma a c, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨x0, m0, fa', h1, y', m3, fc, h2, rfl, rfl, rfl⟩ := h
    have hw0 := (runO_keep hs _ a m h1 hw).1
    obtain ⟨mb1, eb1, ec⟩ := runO_comm hs _ c m0 h2 hb hw0 (hd.mono sub_r sub_r)
    obtain ⟨mb, eb, ea⟩ := runO_comm hs _ a m h1 eb1 hw (hd.mono sub_l sub_l)
    exact ⟨mb, eb, by simp only [runO, ea, ok_bind, ec]; rfl⟩
  | o, .assign op l r, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · ro_simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
    obtain ⟨v, hx⟩ := target_obj ht
    split at h
    · rename_i hop
      ro_simp at h
      obtain ⟨y', m0, fr, h1, hc, mw, hw2, z', hz, rfl, rfl, rfl⟩ := h
      have hpr : p ∉ fb.rd := (hd.1 p (by simp)).1
      have hpw : p ∉ fb.wr := (hd.1 p (by simp)).2
      have hw0 := (runO_keep hs _ r m h1 hw).1
      obtain ⟨m0', e0, w0⟩ := runO_past hs hx ob b m0 mw hb hw0 hw2 hpr hpw
      rw [← (runO_keep hs ob b mw hb (writeInt_wf hw0 hw2)).2 v k p hx hpw] at hz
      obtain ⟨mb, eb, er⟩ := runO_comm hs _ r m h1 e0 hw (hd.mono sub_rfl sub_t)
      exact ⟨mb, eb, by simp only [hop, ↓reduceIte, er, ok_bind, hc, chk_false, w0, lift_ok', hz]; rfl⟩
    · rename_i hop
      split at h
      · rename_i aop hco
        simp only [hop, ↓reduceIte]
        ro_simp at h
        obtain ⟨old, y', m0, fr, hor, res, hres, mw, hw2, rfl, rfl, rfl⟩ := h
        have hpr : p ∉ fb.rd := (hd.1 p (by simp)).1
        have hpw : p ∉ fb.wr := (hd.1 p (by simp)).2
        rcases hor with ⟨ho, old', hold, y'', m0x, fr', h1, hc, rfl, rfl, rfl, rfl⟩ |
          ⟨ho, y'', m0x, fr', h1, hc, old', hold, rfl, rfl, rfl, rfl⟩
        · have hw0 := (runO_keep hs _ r m h1 hw).1
          obtain ⟨m0', e0, w0⟩ := runO_past hs hx ob b _ mw hb hw0 hw2 hpr hpw
          obtain ⟨mb, eb, er⟩ := runO_comm hs _ r m h1 e0 hw (hd.mono sub_t sub_t)
          rw [← (runO_keep hs ob b m eb hw).2 v k p hx hpw] at hold
          exact ⟨mb, eb, by simp only [ho, ↓reduceIte, hold, lift_ok', ok_bind,
            er, hc, chk_false, pure_bind, hres, w0]; rfl⟩
        · have hw0 := (runO_keep hs _ r m h1 hw).1
          obtain ⟨m0', e0, w0⟩ := runO_past hs hx ob b _ mw hb hw0 hw2 hpr hpw
          rw [← (runO_keep hs ob b _ e0 hw0).2 v k p hx hpw] at hold
          obtain ⟨mb, eb, er⟩ := runO_comm hs _ r m h1 e0 hw (hd.mono sub_t sub_t)
          exact ⟨mb, eb, by simp only [ho, Bool.false_eq_true, ↓reduceIte, er, ok_bind, hc, chk_false, hold, lift_ok',
            pure_bind, hres, w0]; rfl⟩
      · ro_simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, by simp only [hop, ↓reduceIte]; rfl⟩
  | o, .prefix dec l, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · ro_simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
    obtain ⟨v, hx⟩ := target_obj ht
    ro_simp at h
    obtain ⟨old, hold, res, hres, mw, hw2, rfl, rfl, rfl⟩ := h
    have hpr : p ∉ fb.rd := (hd.1 p (by simp)).1
    have hpw : p ∉ fb.wr := (hd.1 p (by simp)).2
    obtain ⟨m0', e0, w0⟩ := runO_past hs hx ob b m mw hb hw hw2 hpr hpw
    rw [← (runO_keep hs ob b m e0 hw).2 v k p hx hpw] at hold
    exact ⟨m0', e0, by simp only [hold, lift_ok', ok_bind, hres, w0]; rfl⟩
  | o, .postfix dec l, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · ro_simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
    obtain ⟨v, hx⟩ := target_obj ht
    ro_simp at h
    obtain ⟨old, hold, res, hres, mw, hw2, rfl, rfl, rfl⟩ := h
    have hpr : p ∉ fb.rd := (hd.1 p (by simp)).1
    have hpw : p ∉ fb.wr := (hd.1 p (by simp)).2
    obtain ⟨m0', e0, w0⟩ := runO_past hs hx ob b m mw hb hw hw2 hpr hpw
    rw [← (runO_keep hs ob b m e0 hw).2 v k p hx hpw] at hold
    exact ⟨m0', e0, by simp only [hold, lift_ok', ok_bind, hres, w0]; rfl⟩
  | o, .string _, m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .generic .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .index .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .call .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .member .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .trailing .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd | o, .compound .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .sizeofE .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .sizeofT .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .alignofT .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩
  | o, .cast .., m, x, m1, fa, y, m2, fb, h, hb, hw, hd => by
    ro_simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨m2, hb, rfl⟩

/-! ## The order of evaluation is no choice of meaning -/

/-- Where one choice of orders evaluates an expression to a value, every
choice does, to the same value, memory and accesses. -/
theorem runO_order (hs : Sep dm σ) :
    ∀ (o o' : Oracle) (e : Ast.Expr) (m : Mem) {v : Int} {m' : Mem} {f : Foot},
      runO dm σ o m e = .ok (v, m', f) → m.WF → runO dm σ o' m e = .ok (v, m', f)
  | o, o', .const t, m, v, m', f, h, hw => by cases t <;> exact h
  | o, o', .ident x, m, v, m', f, h, hw => h
  | o, o', .paren e, m, v, m', f, h, hw => by
    simp only [runO] at h ⊢; exact runO_order hs o o' e m h hw
  | o, o', .unary op e, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨x0, m0, fe, h1, w, hu, rfl, rfl, rfl⟩ := h
    simp only [runO, runO_order hs _ (o'.sub 0) e m h1 hw, ok_bind, hu, lift_ok']; rfl
  | o, o', .binary op a c, m, v, m', f, h, hw => by
    simp only [runO] at h ⊢
    split at h <;> ro_simp at h
    · obtain ⟨x0, m0, fa, h1, ⟨hx0, rfl, rfl, rfl⟩ | ⟨hx0, y', m3, fc, h2, rfl, rfl, rfl⟩⟩ := h
      · simp only [runO_order hs _ (o'.sub 0) a m h1 hw, ok_bind, hx0, ↓reduceIte]; rfl
      · have hw0 := (runO_keep hs _ a m h1 hw).1
        simp only [runO_order hs _ (o'.sub 0) a m h1 hw, ok_bind, hx0, Bool.false_eq_true,
          ↓reduceIte, runO_order hs _ (o'.sub 1) c m0 h2 hw0]; rfl
    · obtain ⟨x0, m0, fa, h1, ⟨hx0, y', m3, fc, h2, rfl, rfl, rfl⟩ | ⟨hx0, rfl, rfl, rfl⟩⟩ := h
      · have hw0 := (runO_keep hs _ a m h1 hw).1
        simp only [runO_order hs _ (o'.sub 0) a m h1 hw, ok_bind, hx0, ↓reduceIte,
          runO_order hs _ (o'.sub 1) c m0 h2 hw0]; rfl
      · simp only [runO_order hs _ (o'.sub 0) a m h1 hw, ok_bind, hx0, Bool.false_eq_true,
          ↓reduceIte]; rfl
    · obtain ⟨x0, y0, m3, fa, fc, hor, hc, w, hbin, rfl, rfl, rfl⟩ := h
      obtain ⟨d1, d2⟩ := disj_of_clash hc
      -- both operands, as `o'` evaluates them
      have hpair : (if o' [] = true then
            runO dm σ (o'.sub 1) m c >>= fun (y, m1, fb) =>
            runO dm σ (o'.sub 0) m1 a >>= fun (x, m2, fa) => pure (x, y, m2, fa, fb)
          else
            runO dm σ (o'.sub 0) m a >>= fun (x, m1, fa) =>
            runO dm σ (o'.sub 1) m1 c >>= fun (y, m2, fb) => pure (x, y, m2, fa, fb)) =
          .ok (x0, y0, m3, fa, fc) := by
        rcases hor with ⟨-, y', m0, fc', h1, x', m3', fa', h2, rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨-, x', m0, fa', h1, y', m3', fc', h2, rfl, rfl, rfl, rfl, rfl⟩
        · have hw0 := (runO_keep hs _ c m h1 hw).1
          have h1' := runO_order hs _ (o'.sub 1) c m h1 hw
          have h2' := runO_order hs _ (o'.sub 0) a m0 h2 hw0
          by_cases ho : o' [] = true
          · simp only [ho, ↓reduceIte, h1', ok_bind, h2']; rfl
          · obtain ⟨mb, eb, ea⟩ := runO_comm hs (ob := o'.sub 0) (b := a) _ c m h1' h2' hw d2
            simp only [ho, Bool.false_eq_true, ↓reduceIte, eb, ok_bind, ea]; rfl
        · have hw0 := (runO_keep hs _ a m h1 hw).1
          have h1' := runO_order hs _ (o'.sub 0) a m h1 hw
          have h2' := runO_order hs _ (o'.sub 1) c m0 h2 hw0
          by_cases ho : o' [] = true
          · obtain ⟨mb, eb, ea⟩ := runO_comm hs (ob := o'.sub 1) (b := c) _ a m h1' h2' hw d1
            simp only [ho, ↓reduceIte, eb, ok_bind, ea]; rfl
          · simp only [ho, Bool.false_eq_true, ↓reduceIte, h1', ok_bind, h2']; rfl
      simp only [hpair, ok_bind, hc, chk_false, hbin, lift_ok']; rfl
  | o, o', .cond c a e, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨x0, m0, fc, h1, ⟨hx0, y', m3, fa', h2, rfl, rfl, rfl⟩ | ⟨hx0, y', m3, fe, h2, rfl, rfl, rfl⟩⟩ := h
    · have hw0 := (runO_keep hs _ c m h1 hw).1
      simp only [runO, runO_order hs _ (o'.sub 0) c m h1 hw, ok_bind, hx0, ↓reduceIte,
        runO_order hs _ (o'.sub 1) a m0 h2 hw0]; rfl
    · have hw0 := (runO_keep hs _ c m h1 hw).1
      simp only [runO, runO_order hs _ (o'.sub 0) c m h1 hw, ok_bind, hx0, Bool.false_eq_true,
        ↓reduceIte, runO_order hs _ (o'.sub 2) e m0 h2 hw0]; rfl
  | o, o', .comma a c, m, v, m', f, h, hw => by
    ro_simp at h
    obtain ⟨x0, m0, fa', h1, y', m3, fc, h2, rfl, rfl, rfl⟩ := h
    have hw0 := (runO_keep hs _ a m h1 hw).1
    simp only [runO, runO_order hs _ (o'.sub 0) a m h1 hw, ok_bind,
      runO_order hs _ (o'.sub 1) c m0 h2 hw0]; rfl
  | o, o', .assign op l r, m, v, m', f, h, hw => by
    simp only [runO] at h ⊢
    rcases ht : target σ l with _ | ⟨k, p⟩ <;> simp only [ht] at h ⊢
    · exact h
    obtain ⟨x, hx⟩ := target_obj ht
    split at h
    · rename_i hop
      ro_simp at h
      obtain ⟨y', m0, fr, h1, hc, mw, hw2, z', hz, rfl, rfl, rfl⟩ := h
      simp only [hop, ↓reduceIte, runO_order hs _ (o'.sub 0) r m h1 hw, ok_bind, hc, chk_false,
        hw2, lift_ok', hz]; rfl
    · rename_i hop
      split at h
      · rename_i aop hco
        simp only [hop, ↓reduceIte]
        ro_simp at h
        obtain ⟨old, y', m0, fr, hor, res, hres, mw, hw2, rfl, rfl, rfl⟩ := h
        have hpair : (if o' [] = true then
              lift (readInt dm m k p) >>= fun old =>
              runO dm σ (o'.sub 0) m r >>= fun (y, m1, fr) =>
              chk (fr.wr.contains p) >>= fun _ => pure (old, y, m1, fr)
            else
              runO dm σ (o'.sub 0) m r >>= fun (y, m1, fr) =>
              chk (fr.wr.contains p) >>= fun _ =>
              lift (readInt dm m1 k p) >>= fun old => pure (old, y, m1, fr)) =
            .ok (old, y', m0, fr) := by
          have h1'' : ∀ {y'' m0x fr'}, runO dm σ (o.sub 0) m r = .ok (y'', m0x, fr') → _ :=
            fun h1 => runO_order hs _ (o'.sub 0) r m h1 hw
          rcases hor with ⟨-, old', hold, y'', m0x, fr', h1, hc, rfl, rfl, rfl, rfl⟩ |
            ⟨-, y'', m0x, fr', h1, hc, old', hold, rfl, rfl, rfl, rfl⟩
          · have h1' := h1'' h1
            by_cases ho : o' [] = true
            · simp only [ho, ↓reduceIte, hold, lift_ok', ok_bind, h1', hc, chk_false]; rfl
            · have hp : p ∉ fr'.wr := by simpa using hc
              rw [← (runO_keep hs _ r m h1 hw).2 x k p hx hp] at hold
              simp only [ho, Bool.false_eq_true, ↓reduceIte, h1', ok_bind, hc, chk_false, hold,
                lift_ok']; rfl
          · have h1' := h1'' h1
            by_cases ho : o' [] = true
            · have hp : p ∉ fr'.wr := by simpa using hc
              rw [(runO_keep hs _ r m h1 hw).2 x k p hx hp] at hold
              simp only [ho, ↓reduceIte, hold, lift_ok', ok_bind, h1', hc, chk_false]; rfl
            · simp only [ho, Bool.false_eq_true, ↓reduceIte, h1', ok_bind, hc, chk_false, hold,
                lift_ok']; rfl
        simp only [hpair, ok_bind, hres, lift_ok', hw2]; rfl
      · simp only [hop, ↓reduceIte]
        exact h
  | o, o', .prefix dec l, m, v, m', f, h, hw => h
  | o, o', .postfix dec l, m, v, m', f, h, hw => h
  | o, o', .string _, m, v, m', f, h, hw => h
  | o, o', .generic .., m, v, m', f, h, hw => h
  | o, o', .index .., m, v, m', f, h, hw => h
  | o, o', .call .., m, v, m', f, h, hw => h
  | o, o', .member .., m, v, m', f, h, hw => h
  | o, o', .trailing .., m, v, m', f, h, hw | o, o', .compound .., m, v, m', f, h, hw => h
  | o, o', .sizeofE .., m, v, m', f, h, hw => h
  | o, o', .sizeofT .., m, v, m', f, h, hw => h
  | o, o', .alignofT .., m, v, m', f, h, hw => h
  | o, o', .cast .., m, v, m', f, h, hw => h

/-- The order `run` and the compiler use is no choice of meaning: where
`run` evaluates an expression of the fragment to a value, every order of
evaluation the standard allows at its operators (§6.5p3) gives the same
value, memory and accesses; and where one order gives a value, `run`
gives it too. So an expression whose evaluation `run` finds undefined
(by undefined behaviour, or by unsequenced accesses to an object,
§6.5p2) gives a value in no order. -/
theorem run_order (hs : Sep dm σ) {m : Mem} (hw : m.WF) (e : Ast.Expr) (o : Oracle)
    {v : Int} {m' : Mem} {f : Foot} :
    run dm σ m e = .ok (v, m', f) ↔ runO dm σ o m e = .ok (v, m', f) := by
  rw [← runO_left]
  exact ⟨fun h => runO_order hs _ o e m h hw, fun h => runO_order hs o _ e m h hw⟩

end safecc.Front.Sem
