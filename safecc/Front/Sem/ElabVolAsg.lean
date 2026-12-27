-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabVolBit
import safecc.Front.Sem.ElabBitFlt

/-!
# The elaborator on expressions with volatile bit-fields

The unit that the elaborator takes for a volatile bit-field is the one of the semantics
(`bfUnit_elab`), and what it gives for a read of one, for `=`, `op=`, `++` and `--` evaluates as the
surface semantics says (`qvbGet`, `qvbStore`, `qvbUpd`, `qvbPost`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

theorem findSome_filter {α β : Type} (p : α → Bool) (f : α → Option β) :
    ∀ l : List α, (l.filter p).findSome? f = l.findSome? fun x => if p x then f x else none
  | [] => rfl
  | x :: l => by
    cases h : p x <;> simp [h, List.findSome?_cons, findSome_filter p f l]

/-- The rule of the semantics for the unit of a volatile bit-field is that of the elaborator. -/
theorem bfUnit_elab (len : Nat) (b : BitF) :
    Elab.bitUnit dm b.off len b.bit b.width b.kind = (bfUnit dm len b).map fun u => (u.kind, u.off, u.sh) := by
  have h : ∀ l : List IntKind, (l.findSome? fun uk =>
      let s := dm.sizeOf uk
      let o := (b.off + b.bit / 8) / s * s
      if s ≤ dm.sizeOf b.kind ∧ b.off ≤ o ∧ o + s ≤ b.off + len ∧ 8 * b.off + b.bit + b.width ≤ 8 * (o + s) then
        some (uk, o - b.off, 8 * b.off + b.bit - 8 * o) else none) =
      (l.findSome? fun uk => if decide (dm.sizeOf uk ≤ dm.sizeOf b.kind) = true then unitIn dm len b uk else none).map
        fun u => (u.kind, u.off, u.sh) := by
    intro l
    induction l with
    | nil => rfl
    | cons uk l ih =>
      have e : (8 * b.off + b.bit) / (8 * dm.sizeOf uk) = (b.off + b.bit / 8) / dm.sizeOf uk := by
        rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide)]
      simp only [List.findSome?_cons, unitIn, e, decide_eq_true_eq]
      by_cases h1 : dm.sizeOf uk ≤ dm.sizeOf b.kind
      · simp only [h1, true_and, ↓reduceIte]
        by_cases h3 : b.off ≤ (b.off + b.bit / 8) / dm.sizeOf uk * dm.sizeOf uk ∧
            (b.off + b.bit / 8) / dm.sizeOf uk * dm.sizeOf uk + dm.sizeOf uk ≤ b.off + len ∧
              8 * b.off + b.bit + b.width ≤ 8 * ((b.off + b.bit / 8) / dm.sizeOf uk * dm.sizeOf uk + dm.sizeOf uk)
        · rw [ite_eq_left h3, ite_eq_left h3]; rfl
        · rw [ite_eq_right h3, ite_eq_right h3]
          simpa only [unitIn, decide_eq_true_eq] using ih
      · simp only [h1, false_and, ↓reduceIte]
        simpa only [unitIn, decide_eq_true_eq] using ih
  unfold Elab.bitUnit bfUnit
  rw [findSome_filter]
  exact h _

theorem bfUnit_some {len : Nat} {b : BitF} {u : BUnit} (h : bfUnit dm len b = some u) :
    (u.kind = .ullong ∨ u.kind = .uint ∨ u.kind = .ushort ∨ u.kind = .uchar) ∧ u.sh + b.width ≤ 8 * dm.sizeOf u.kind ∧
      u.off + dm.sizeOf u.kind ≤ len := by
  unfold bfUnit at h
  obtain ⟨uk, hm, h⟩ := List.exists_of_findSome?_eq_some h
  replace hm := (List.mem_filter.1 hm).1
  unfold unitIn at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    have h8 := Nat.div_mul_le_self (8 * b.off + b.bit) (8 * dm.sizeOf uk)
    have e : (8 * b.off + b.bit) / (8 * dm.sizeOf uk) * (8 * dm.sizeOf uk) =
        8 * ((8 * b.off + b.bit) / (8 * dm.sizeOf uk) * dm.sizeOf uk) := by rw [Nat.mul_left_comm]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine ⟨hm, ?_, ?_⟩ <;> dsimp only <;> omega
  · cases h
/-- `bitEV` for a volatile bit-field with the unit `u`. -/
def bitEVV (v : EV) (k : CompositeKind) (tag rn : String) (c : Bool) (b : BitF) (u : BUnit) (o : Option Ast.Expr := none) : EV :=
  { bitEV v k tag rn c b o with volatile := true, unit := some (u.kind, u.off, u.sh) }

theorem selectMarked_bitsV {e : Ast.Expr} {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String} {q : Qual} {b : BitF}
    {u : BUnit} {x : EV × Elab.St} (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag) (hvv : v.volatile = q.volatile)
    (hb : bfOfV dm σ k tag f q = some (b, u))
    (h : (selectMember v f >>= fun m => markSrc e v.e m) s = .ok x) :
    ∃ rn tr, memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      x = (bitEVV v k tag rn (σ.cq k tag f).const b u (if pureE e && effectFree v.e then none else some e), s) := by
  obtain ⟨bf, t, len, hvol, hf, hl, hr, hrun, e1, e2, e3, -, -, -, hu⟩ := bfOfV_some hb
  refine ⟨bf.run, _, hr, ?_⟩
  have hun := bfUnit_elab (dm := dm) len b
  rw [hu, e1, e2, e3] at hun
  obtain ⟨⟨m, s1⟩, h1, h⟩ := bind_ok.1 h
  rw [selectMember_bitsG ha hv hf hl hr hrun] at h1
  simp only [hvv, hvol, ↓reduceIte, hun, Option.map_some, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only [markSrc, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, ha.guard, Bool.false_and, Bool.or_false, Except.ok.injEq] at h
  rw [← h]
  cases hp : pureE e && effectFree v.e <;> simp [bitEVV, bitEV, hp, e1, e2, e3]

/-- The value of a volatile bit-field (`Elab.rval`): one load of its unit. -/
theorem rval_bitEVV {s : Elab.St} {v : EV} {k : CompositeKind} {tag rn : String} {c : Bool} {b : BitF} {u : BUnit}
    {o : Option Ast.Expr} (hd : s.dm = dm) :
    rval (bitEVV v k tag rn c b u o) s =
      .ok ({ e := bitValue dm (unitWork u.kind) (unitField dm u.kind (unitLoad dm u.kind u.off (.member v.e k tag rn)) u.sh
               b.width) b.width b.kind, t := .int (bitKind dm b.kind b.width) }, s) := by
  unfold rval
  simp [bitEVV, bitEV, hd, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind]

/-- The bounds of the unit of a bit-field of the fragment. -/
theorem bfOfV_bounds {k : CompositeKind} {tag f : String} {q : Qual} {b : BitF} {u : BUnit}
    (h : bfOfV dm σ k tag f q = some (b, u)) :
    UnitK u.kind ∧ 0 < b.width ∧ b.width ≤ dm.width b.kind ∧ u.sh + b.width ≤ 8 * dm.sizeOf u.kind ∧
      ((u.off : Nat) : Int) ≤ dm.maxValue (pdKind dm) := by
  obtain ⟨_, _, len, -, -, -, -, -, -, -, -, h1, h2, h3, hu⟩ := bfOfV_some h
  obtain ⟨h4, h5, h6⟩ := bfUnit_some hu
  exact ⟨h4, h1, h2, h5, by omega⟩

/-! ### What the elaborator gives for an assignment -/

/-- The value that the bit-field has in the unit that a compound assignment keeps in `cu`. -/
def curVEV (dm : DataModel) (cu : Ident) (b : BitF) (u : BUnit) : EV :=
  { e := unitCur dm cu u.kind u.sh b, t := .int (bitKind dm b.kind b.width) }

/-- The expression that stores `ve` in the volatile bit-field `b`, at the lvalue `lv` of its bytes. -/
def unitSimpleE (dm : DataModel) (lv : Expr) (core : Ident) (b : BitF) (u : BUnit) (ve : Expr) : Expr :=
  unitThen dm lv (unitLoad dm u.kind u.off lv) core u.kind u.off u.sh b ve
    (bitValue dm (unitWork u.kind) (unitBits dm core u.kind 0 b) b.width b.kind)

/-- The elaborator on a simple assignment to a volatile bit-field (`Elab.unitAssign`). -/
theorem unitAssign_simple {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool} {b : BitF} {u : BUnit}
    {ve : Expr} {core : Ident} {qt : QType} {st : Bool} {o : Option Ast.Expr} {pl : Option Ident} {st0 : Expr} {first : Bool}
    (hd : s.dm = dm) (hfix : pl = none → fixedLv vb.e = true)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st)) :
    bitAssign (bitEVV vb k tag rn c b u o) (fun _ => pure ve) false true pl (some st0) first s =
      .ok ({ e := stashOrd first st0 (placeExpr pl (.member vb.e k tag rn))
               (unitSimpleE dm (bfVia pl (.member vb.e k tag rn)) core b u ve),
             t := .int (bitKind dm b.kind b.width) }, s) := by
  unfold bitAssign unitAssign
  cases pl with
  | none =>
    have hcond : fixedLv (.member vb.e k tag rn) = true := by simpa only [fixedLv] using hfix rfl
    cases first <;>
    simp [bitEVV, bitEV, hcond, hd, afterPre, scratchVar, lookupId, hsc, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, unitSimpleE, unitThen, unitPutE,
      unitBits, bfScratch, stashExpr, placeExpr, bfVia, stashOrd]
  | some c =>
    cases first <;>
    simp [bitEVV, bitEV, hd, afterPre, scratchVar, lookupId, hsc, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, unitSimpleE, unitThen, unitPutE,
      unitBits, bfScratch, stashExpr, placeExpr, bfVia, stashOrd]

/-- The elaborator on a compound assignment to a volatile bit-field, `++` and `--` (`Elab.unitAssign`): `new`
gives the value to store from that of the bit-field. -/
theorem unitAssign_upd {s s2 : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool} {b : BitF} {u : BUnit}
    {new : EV → Elab.E Expr} {ve : Expr} {core cu : Ident} {qt qu : QType} {st su post : Bool} {o : Option Ast.Expr}
    {pl : Option Ident} {st0 : Option Expr} {first : Bool} (hd : s.dm = dm) (hfix : pl = none → fixedLv vb.e = true)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hcu : s.ids.findSome? (·.lookup unitName) = some (.var cu qu su))
    (hnew : new (curVEV dm cu b u) s = .ok (ve, s2)) :
    bitAssign (bitEVV vb k tag rn c b u o) new post false pl st0 first s =
      .ok ({ e := (match st0 with
               | some st0 => stashOrd first st0 (placeExpr pl (.member vb.e k tag rn))
               | none => afterPre (placeExpr pl (.member vb.e k tag rn)))
               (unitUpdE dm (bfVia pl (.member vb.e k tag rn)) core cu u.kind u.off u.sh b post ve),
             t := .int (bitKind dm b.kind b.width) }, s2) := by
  have hraw : (if (IntKind.ullong == unitWork u.kind) = true then Expr.load (.int .ullong) (.var cu)
      else .cast (.int .ullong) (.int (unitWork u.kind)) (.load (.int .ullong) (.var cu))) = (stashedEV cu (unitWork u.kind)).e := by
    unfold stashedEV unitWork
    split <;> rfl
  have hnew' := hnew
  unfold curVEV unitCur at hnew'
  rw [← hraw] at hnew'
  simp only [beq_iff_eq] at hnew' hraw
  unfold bitAssign unitAssign
  cases pl with
  | none =>
    have hcond : fixedLv (.member vb.e k tag rn) = true := by simpa only [fixedLv] using hfix rfl
    cases st0 <;> cases first <;> cases post <;>
    simp [bitEVV, bitEV, hcond, hd, afterPre, scratchVar, lookupId, hsc, hcu, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, unitUpdE, unitThen, unitPutE, unitCur,
      unitBits, bfScratch, stashExpr, placeExpr, bfVia, stashOrd, hnew', ← hraw]
  | some c =>
    cases st0 <;> cases first <;> cases post <;>
    simp [bitEVV, bitEV, hd, afterPre, scratchVar, lookupId, hsc, hcu, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, unitUpdE, unitThen, unitPutE, unitCur,
      unitBits, bfScratch, stashExpr, placeExpr, bfVia, stashOrd, hnew', ← hraw]

/-! ### The evaluation of an assignment -/

/-- What `updOf` gives, the update does. -/
theorem updOf_ok {b : BitF} {r E : Mem → Except Err (SV × Mem × BFoot)} {fr : BFoot} {m : Mem} {x : SV × Mem × BFoot}
    (h : updOf dm b r fr E m = .ok x) : E m = .ok x := by
  unfold updOf at h
  obtain ⟨⟨q, m1, f1⟩, -, h⟩ := qbind_ok.1 h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · exact h

/-- An assignment to a volatile bit-field, by its way (`qvbBy`): the right operand kept by `st`, the address of the
bit-field's bytes in the object `pl`, if there is one, and then `E`, which accesses the unit at the lvalue it is given. -/
theorem QR.vbBy (hs : PSane dm) (hc : ctx.dm = dm) {w : LvWay} {p : Option Pointer} {pl : Option Ident} {b : BitF} {u : BUnit}
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {kr : IntKind} {re : Expr}
    {r1 R2 : Mem → Except Err (SV × Mem × BFoot)} {lv : Expr} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hr : QN dm ctx env re kr R2) {t : CType} {E : Expr → Expr}
    {K : (Mem → Except Err (SV × Mem × BFoot)) → SV → BFoot → Mem → Except Err (SV × Mem × BFoot)}
    (hE : ∀ lv' o r, QL dm ctx env lv' (qoff dm o r) → ∀ y fr, QR dm ctx env (E lv') t (K (qoff dm o r) y fr))
    (hw : (w = .twice ∧ pl = none) ∨ (w = .after ∨ w = .before) ∧ ∃ c pp, pl = some c ∧ p = some pp ∧
      (env.lookup c <|> ctx.globals.lookup c) = some pp) :
    QR dm ctx env (stashOrd (w == .before) (stashExpr core kr re) (placeExpr pl lv) (E (bfVia pl lv))) t
      (qvbBy dm w p b u r1 R2 (keepAt dm ps) K) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl | rfl, c, pp, rfl, rfl, hp⟩
  · -- the lvalue names the object
    refine (QR.stash hs hc hsc hr (F := fun y fr => K (qoff dm b.off r1) y fr) fun y fr => hE lv b.off r1 hl y fr).mono
      fun m _ v m' fp h => ?_
    simp only [qvbBy, keepAt] at h
    obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := qbind_ok.1 h
    obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
    obtain ⟨⟨q, m3, fl⟩, h3, h⟩ := qbind_ok.1 h
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    obtain ⟨⟨w, m4, f4⟩, h4, h⟩ := qbind_ok.1 h
    cases h
    exact ⟨f4, qbind_ok.2 ⟨_, h1, qbind_ok.2 ⟨_, h2, h4⟩⟩⟩
  · exact QR.stash hs hc hsc hr (F := fun y fr => qbfPlaced dm b pp r1 fr fun r => K (qoff dm 0 r) y fr) fun y fr =>
      QR.place (b := b) hc hp hl (fun q hq => hE _ 0 _ (QL.via hc hp hq) y fr) fr
  · refine QR.placeL (b := b) (keep := keepAt dm ps) (K := fun y fr r => K (qoff dm 0 r) y fr) hc hp hl fun q hq => ?_
    exact (QR.stash hs hc hsc hr (F := fun y fr => K (qoff dm 0 (placed dm pp q)) y fr) fun y fr =>
      hE _ 0 _ (QL.via hc hp hq) y fr).mono fun m _ v m' fp h => ⟨fp, h⟩

/-- `E1 = E2` for a volatile bit-field (`qvbStore`). -/
theorem QR.vbStore (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {w : LvWay} {p : Option Pointer} {pl : Option Ident} {b : BitF} {u : BUnit}
    (hu : UnitK u.kind) (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind) (hsw : u.sh + b.width ≤ 8 * dm.sizeOf u.kind)
    (ho : dm.inRange (pdKind dm) (u.off : Int)) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {ve : Expr}
    {r1 R : Mem → Except Err (SV × Mem × BFoot)} {lv : Expr} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt))))
    (hw : (w = .twice ∧ pl = none) ∨ (w = .after ∨ w = .before) ∧ ∃ c pp, pl = some c ∧ p = some pp ∧
      (env.lookup c <|> ctx.globals.lookup c) = some pp) :
    QR dm ctx env (stashOrd (w == .before) (stashExpr core b.kind ve) (placeExpr pl lv)
        (unitSimpleE dm (bfVia pl lv) core b u (stashedEV core b.kind).e))
      (.int (bitKind dm b.kind b.width)) (qvbStore dm σ w p b u ps r1 R) := by
  refine QR.vbBy hs hc hsc hl hv (E := fun lv => unitSimpleE dm lv core b u (stashedEV core b.kind).e) (fun lv' o r hl' y _ => ?_) hw
  obtain ⟨hg, hgr⟩ := QR.unitLoad (σ := σ) hs hc hdv hu ho hl'
  exact QR.unitStore hs hc hdv hu ho hw0 hwk hsw hl' hg hgr hsc (QN.stashed hs hc hsc b.kind y)

/-- `E1 op= E2`, `++E1` and `--E1` (`qvbUpd`). -/
theorem QR.vbUpd (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {w : LvWay} {p : Option Pointer} {pl : Option Ident} {b : BitF} {u : BUnit}
    (hu : UnitK u.kind) (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind) (hsw : u.sh + b.width ≤ 8 * dm.sizeOf u.kind)
    (ho : dm.inRange (pdKind dm) (u.off : Int)) {core cu : Ident} {ps pu : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) (hcu : (env.lookup cu <|> ctx.globals.lookup cu) = some pu)
    {aop : DataModel.ArithOp} {kr : IntKind} {re : Expr} {r1 R2 : Mem → Except Err (SV × Mem × BFoot)} {lv : Expr}
    (hl : QL dm ctx env lv (qoff dm b.off r1)) (hr : QN dm ctx env re kr R2)
    (hw : (w = .twice ∧ pl = none) ∨ (w = .after ∨ w = .before) ∧ ∃ c pp, pl = some c ∧ p = some pp ∧
      (env.lookup c <|> ctx.globals.lookup c) = some pp) :
    QR dm ctx env (stashOrd (w == .before) (stashExpr core kr re) (placeExpr pl lv)
        (unitUpdE dm (bfVia pl lv) core cu u.kind u.off u.sh b false
          (Elab.toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) (stashedEV core kr) (bitKind dm b.kind b.width) kr))))
      (.int (bitKind dm b.kind b.width)) (qvbUpd dm σ w p b u ps pu aop kr r1 R2) := by
  refine QR.vbBy hs hc hsc hl hr (E := fun lv => unitUpdE dm lv core cu u.kind u.off u.sh b false
    (Elab.toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) (stashedEV core kr) (bitKind dm b.kind b.width) kr)))
    (fun lv' o r hl' y fr => ?_) hw
  refine QR.mono (r := Sem.unitUpd dm σ u.kind u.off u.sh b ps pu false
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) kr cur (qstashed dm ps kr y {})) (qoff dm o r)) ?_
    fun m _ v m' f h => ⟨f, updOf_ok h⟩
  refine QR.unitUpd (σ := σ) hs hc hdv hu ho hw0 hwk hsw hl' hsc hcu (post := false) fun cur hcur hn => ?_
  rw [← bitKind_bfKind dm b.kind b.width]
  refine (QR.toKindN hs.sane hc (k := b.kind) (v := bfOpEV dm aop (curVEV dm cu b u) (stashedEV core kr)
    (bitKind dm b.kind b.width) kr) bfOpEV_t
    (QR.bfOp hs.sane hc rfl rfl hcur (QR.stashed hs.sane hc hsc kr y {}) (fun m v m' f h => (hn m v m' f h).2)
      fun _ _ _ _ h => qstashed_int h)).mono fun m _ w m' f hw => ⟨f, ?_⟩
  obtain ⟨v, hv, hw⟩ := qmap_ok hw
  obtain ⟨z, rfl⟩ := qbfUpd_int hv
  exact qmap_of (qnum_of hv rfl) hw

/-- `E++` and `E--` (`qvbPost`). -/
theorem QR.vbPost (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {w : LvWay} {p : Option Pointer} {pl : Option Ident} {b : BitF} {u : BUnit}
    (hu : UnitK u.kind) (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind) (hsw : u.sh + b.width ≤ 8 * dm.sizeOf u.kind)
    (ho : dm.inRange (pdKind dm) (u.off : Int)) {core cu : Ident} {ps pu : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) (hcu : (env.lookup cu <|> ctx.globals.lookup cu) = some pu)
    {aop : DataModel.ArithOp} {r1 : Mem → Except Err (SV × Mem × BFoot)} {lv : Expr}
    (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw : (w = .twice ∧ pl = none) ∨ (w = .after ∨ w = .before) ∧ ∃ c pp, pl = some c ∧ p = some pp ∧
      (env.lookup c <|> ctx.globals.lookup c) = some pp) :
    QR dm ctx env (afterPre (placeExpr pl lv)
        (unitUpdE dm (bfVia pl lv) core cu u.kind u.off u.sh b true
          (Elab.toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) oneEV (bitKind dm b.kind b.width) .int))))
      (.int (bitKind dm b.kind b.width)) (qvbPost dm σ w p b u ps pu aop r1) := by
  have hE : ∀ lv' o r, QL dm ctx env lv' (qoff dm o r) → QR dm ctx env (unitUpdE dm lv' core cu u.kind u.off u.sh b true
      (Elab.toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) oneEV (bitKind dm b.kind b.width) .int)))
      (.int (bitKind dm b.kind b.width)) (Sem.unitUpd dm σ u.kind u.off u.sh b ps pu true
        (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) .int cur fun m => pure (.int 1, m, {})) (qoff dm o r)) := by
    intro lv' o r hl'
    refine QR.unitUpd (σ := σ) hs hc hdv hu ho hw0 hwk hsw hl' hsc hcu (post := true) fun cur hcur hn => ?_
    rw [← bitKind_bfKind dm b.kind b.width]
    refine (QR.toKindN hs.sane hc (k := b.kind) (v := bfOpEV dm aop (curVEV dm cu b u) oneEV
      (bitKind dm b.kind b.width) .int) bfOpEV_t
      (QR.bfOp hs.sane hc rfl rfl hcur (R2 := fun m => .ok (.int 1, m, {})) (QR.const hc (by simpa [bit] using inRange_bit hs.sane true))
        (fun m v m' f h => (hn m v m' f h).2) fun _ _ _ _ h => by cases h; exact ⟨_, rfl⟩)).mono fun m _ w m' f hw => ⟨f, ?_⟩
    obtain ⟨v, hv, hw⟩ := qmap_ok hw
    obtain ⟨z, rfl⟩ := qbfUpd_int hv
    exact qmap_of (qnum_of hv rfl) hw
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl | rfl, c, pp, rfl, rfl, hp⟩
  · refine (hE lv b.off r1 hl).mono fun m _ v m' fp h => ?_
    simp only [qvbPost, qvbBy] at h
    obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := qbind_ok.1 h
    cases h1
    obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
    cases h2
    obtain ⟨⟨q, m3, fl⟩, h3, h⟩ := qbind_ok.1 h
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    obtain ⟨⟨w, m4, f4⟩, h4, h⟩ := qbind_ok.1 h
    cases h
    exact ⟨f4, h4⟩
  · refine (QR.place (b := b) (K := fun r => Sem.unitUpd dm σ u.kind u.off u.sh b ps pu true
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) .int cur fun m => pure (.int 1, m, {})) (qoff dm 0 r))
      hc hp hl (fun q hq => hE _ 0 _ (QL.via hc hp hq)) {}).mono fun m _ v m' fp h => ⟨fp, ?_⟩
    simp only [qvbPost, qvbBy] at h
    obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := qbind_ok.1 h
    cases h1
    obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
    cases h2
    exact h
  · refine QR.placeL (b := b) (keep := fun m _ => .ok m) (R2 := fun m => pure (.int 1, m, {}))
      (K := fun _ _ r => Sem.unitUpd dm σ u.kind u.off u.sh b ps pu true
      (fun cur => qbfUpd dm aop (bfKind dm b.kind b.width) .int cur fun m => pure (.int 1, m, {})) (qoff dm 0 r))
      hc hp hl fun q hq => (hE _ 0 _ (QL.via hc hp hq)).mono fun m _ v m' fp h => ⟨fp, ?_⟩
    obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := qbind_ok.1 h
    cases h1
    obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
    cases h2
    exact h

/-! ### The expressions -/

/-- A number up to the greatest one of `ptrdiff_t` is of that type. -/
theorem inRange_pd (_ : PSane dm) {o : Nat} (h : (o : Int) ≤ dm.maxValue (pdKind dm)) : dm.inRange (pdKind dm) (o : Int) := by
  refine ⟨Int.le_trans ?_ (Int.natCast_nonneg o), h⟩
  unfold DataModel.minValue
  split
  · exact Int.neg_nonpos_of_nonneg (Int.pow_nonneg (by decide))
  · exact Int.le_refl 0

/-- **Reading a volatile bit-field** (§6.3.2.1p2, §6.7.3p7): the elaborator's value of it (`Elab.rval`) is the one
the surface semantics gives, by the same access. -/
theorem elab_vbRead (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {e : Ast.Expr} {arrow : Bool} {f : String} {s s1 : Elab.St} {v : EV} {ce : Cl} {k : CompositeKind}
    {tag : String} {q : Qual} {b : BitF} {u : BUnit} (ha : PAgrees dm σ s ctx env) (hq : qty dm σ e = some ce)
    (hbase : ce.base arrow = some (.composite k tag, q)) (hbf : bfOfV dm σ k tag f q = some (b, u))
    (he : elabExpr (n + 1) (.member e arrow f) s = .ok (v, s1)) :
    BfRes dm σ ctx env (.member e arrow f) s v s1 (.rv (.int (bfKind dm b.kind b.width))) := by
  obtain ⟨hu, hw0, hwk, hsw, ho⟩ := bfOfV_bounds hbf
  have hor : dm.inRange (pdKind dm) (u.off : Int) := inRange_pd hs ho
  obtain ⟨vb, s2, k1, t1, -, v1, evb, -, -, h⟩ := elab_bfStruct hs hc ha hq
    (fun v0 s0 h => ih e n (by omega) ha hq h) hbase
    (fun _ hp hv => elab_free hs hc ih (by omega) hp ha hq hv) he
  obtain ⟨rn, tr, hrn, hx⟩ := selectMarked_bitsV (ha.keep k1) t1 v1 hbf h
  cases hx
  have hbm : bfMemV dm σ e arrow f = some (b, u) := by simp [bfMemV, hq, hbase, hbf]
  have hl := QL.member hc (memberOffset_ext ha.ctenv hrn) evb
  obtain ⟨hg, hgr⟩ := QR.unitLoad (σ := σ) hs hc ha.dev hu hor hl
  obtain ⟨-, -, u3⟩ := hu.spec hs
  obtain ⟨u1, u2, -⟩ := hu.spec hs
  have hW : dm.width u.kind = 8 * dm.sizeOf u.kind := by simp [DataModel.width, u2]; rfl
  refine ⟨rfl, _, rfl, k1, _, rval_bitEVV (ha.keep k1).dm, rfl, rfl, rfl, by rw [bitKind_bfKind], ?_⟩
  have h2 := QR.unitValue (k := b.kind) (sh := u.sh) (w := b.width) hs hc hg (fun m hm v m' f h => by
    obtain ⟨h3, h4⟩ := hgr m hm v m' f h
    have := ipow_le (a := dm.width u.kind) (b := dm.width (unitWork u.kind)) u3
    exact ⟨h3, by omega⟩) hw0 hwk (by omega)
  rw [bitKind_bfKind] at h2
  refine h2.mono fun m _ w m' fp hw => ?_
  simp only [qrun, hbm] at hw
  have hw' : qvbGet dm σ b u (fun m => qbase dm σ m (.member e arrow f)) m = .ok (w, m', fp) := by
    cases arrow <;> simpa only [qbase, Bool.false_eq_true, ↓reduceIte] using hw
  unfold qvbGet at hw'
  obtain ⟨⟨x, m1, f1⟩, h3, hw'⟩ := qbind_ok.1 hw'
  dsimp only at hw'
  split at hw'
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hw'
  cases hw'
  exact ⟨f1, qmap_of h3 rfl⟩

/-- What `bfLV` gives. -/
theorem bfLV_some {l : Ast.Expr} {b : BitF} {u : BUnit} (h : bfLV dm σ l = some (b, u)) :
    ∃ e arrow f ce k tag q, l = .member e arrow f ∧ qty dm σ e = some ce ∧
      ce.base arrow = some (.composite k tag, q) ∧ bfOfV dm σ k tag f q = some (b, u) ∧
      (bfBase l = true ∨ (placePtr σ).isSome = true) := by
  cases l with
  | member e arrow f =>
    simp only [bfLV] at h
    split at h
    rotate_left
    · cases h
    rename_i hp
    split at h
    rotate_left
    · cases h
    rename_i k tag q hb
    split at h
    · cases h
    obtain ⟨ce, hq, hb⟩ := Option.bind_eq_some_iff.1 hb
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hp
    exact ⟨e, arrow, f, ce, k, tag, q, rfl, hq, hb, h, hp.1⟩
  | _ => simp [bfLV] at h

/-- **What the elaborator gives for a volatile bit-field that is assigned to** (`bfLV`), as `elab_bfL`. -/
theorem elab_bfLV (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {l : Ast.Expr} {b : BitF} {u : BUnit} {s s1 : Elab.St} {v : EV} (ha : PAgrees dm σ s ctx env)
    (hb : bfLV dm σ l = some (b, u)) (he : elabExpr n l s = .ok (v, s1)) :
    ∃ vb k tag rn c o, PKeeps s s1 ∧ v = bitEVV vb k tag rn c b u o ∧
      QL dm ctx env (.member vb.e k tag rn) (qoff dm b.off fun m => qbase dm σ m l) ∧
      (bfBase l = true → fixedLv vb.e = true) ∧ (bfBase l = true ∨ (placePtr σ).isSome = true) ∧
      (∀ t q, qty dm σ l ≠ some (.lv t q)) ∧
      UnitK u.kind ∧ 0 < b.width ∧ b.width ≤ dm.width b.kind ∧ u.sh + b.width ≤ 8 * dm.sizeOf u.kind ∧
      dm.inRange (pdKind dm) (u.off : Int) := by
  obtain ⟨e, arrow, f, ce, k, tag, q, rfl, hq, hbase, hbf, hpl⟩ := bfLV_some hb
  obtain ⟨hu, hw0, hwk, hsw, ho⟩ := bfOfV_bounds hbf
  cases n with
  | zero => rw [elabExpr] at he; exact absurd he err_ok
  | succ n =>
  obtain ⟨vb, s2, k1, t1, -, v1, evb, -, h5, h⟩ := elab_bfStruct hs hc ha hq
    (fun v0 s0 h => ih e n (by omega) ha hq h) hbase
    (fun _ hp hv => elab_free hs hc ih (by omega) hp ha hq hv) he
  obtain ⟨rn, tr, hrn, hx⟩ := selectMarked_bitsV (ha.keep k1) t1 v1 hbf h
  cases hx
  have hqty : ∀ t q, qty dm σ (.member e arrow f) ≠ some (.lv t q) := by
    have hm : σ.member? k tag f = none := bfOfV_member hbf
    intro t q'
    simp only [qty, hq, hbase, hm, hbf]
    simp
  refine ⟨vb, k, tag, rn, _, _, k1, rfl, QL.member hc (memberOffset_ext ha.ctenv hrn) evb, fun hb => ?_, hpl, hqty,
    hu, hw0, hwk, hsw, inRange_pd hs ho⟩
  cases arrow with
  | true => simp [bfBase] at hb
  | false =>
    obtain ⟨v0, s0, h0, e0⟩ := h5 rfl
    cases ce with
    | rv => simp [Cl.base] at hbase
    | lv t q0 =>
      simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
      obtain ⟨rfl, rfl⟩ := hbase
      simp only [bfBase] at hb
      rw [e0]
      exact fixedLv_simple (elab_simpleQ (N := n + 1 + 1) ih e n (by omega) hb ha rfl hq h0)

/-- The elaborator's state has the implementation's objects that the semantics has. -/
theorem unitPtr_ids {ps : Pointer} (h : unitPtr σ = some ps) : σ.ids unitName = some (.obj (.int .ullong) {} ps) := by
  unfold unitPtr at h
  split at h
  · rename_i p hp; cases h; exact hp
  · cases h

/-- Where the address of a volatile bit-field is kept (`Elab.bitPlace`), by the way of the semantics. -/
theorem bitPlace_vol {s : Elab.St} (ha : PAgrees dm σ s ctx env) {pn : String} {vb : EV} {k : CompositeKind} {tag rn : String}
    {c : Bool} {b : BitF} {u : BUnit} {o : Option Ast.Expr} {l r : Ast.Expr} (hway : bfWay (nfId σ) l r ≠ .none)
    (hpl : bfBase l = true ∨ (placeAt σ pn).isSome = true) :
    ∃ pl, bitPlace (bitEVV vb k tag rn c b u o) (bfWay (nfId σ) l r) pn s = .ok (pl, s) ∧ (pl = none → bfBase l = true) ∧
      ((bfWay (nfId σ) l r = .twice ∧ pl = none) ∨ (bfWay (nfId σ) l r = .after ∨ bfWay (nfId σ) l r = .before) ∧
        ∃ c pp, pl = some c ∧ placeAt σ pn = some pp ∧ (env.lookup c <|> ctx.globals.lookup c) = some pp) := by
  rcases bfWay_cases hway with ⟨hbb, hW⟩ | ⟨hbb, hW⟩
  · refine ⟨none, ?_, fun _ => hbb, .inl ⟨hW, rfl⟩⟩
    rw [hW]; rfl
  · obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 (hpl.resolve_left (by simp [hbb]))
    obtain ⟨c1, qt, st, hfind, -, -, -, hc⟩ := ha.obj _ _ _ _ (placeAt_ids hpp)
    refine ⟨some c1, ?_, nofun, .inr ⟨hW, c1, pp, rfl, hpp, hc⟩⟩
    unfold bitPlace
    rcases hW with hW | hW <;> rw [hW] <;>
      simp [bitEVV, bitEV, lookupId, hfind, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        StateT.pure, Except.pure, Except.bind]

/-- The elaborator on `=` for a volatile bit-field (`Elab.assignEV`). -/
theorem assignEV_vb {pn : String} {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool} {b : BitF} {u : BUnit}
    {o : Option Ast.Expr} {way : LvWay} {core : Ident} {qt : QType} {st : Bool} {pl : Option Ident} (hd : s.dm = dm)
    (hfix : pl = none → fixedLv vb.e = true) (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hpl : bitPlace (bitEVV vb k tag rn c b u o) way pn s = .ok (pl, s)) (x : Expr) :
    assignEV (bitEVV vb k tag rn c b u o) x way pn s =
      .ok ({ e := stashOrd (way == .before) (stashExpr core b.kind x) (placeExpr pl (.member vb.e k tag rn))
               (unitSimpleE dm (bfVia pl (.member vb.e k tag rn)) core b u (stashedEV core b.kind).e),
             t := .int (bitKind dm b.kind b.width) }, s) := by
  unfold assignEV
  simp only [show (bitEVV vb k tag rn c b u o).bits.isSome = true from rfl, ↓reduceIte, bind, StateT.bind, hpl,
    Except.bind, show (bitEVV vb k tag rn c b u o).t = .int b.kind from rfl,
    show (bitEVV vb k tag rn c b u o).unit.isSome = true from rfl, scratchVar, lookupId, hsc, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
  exact unitAssign_simple hd hfix hsc

/-- The elaborator on `op=`, `++` and `--` for a volatile bit-field, of an operand of integer type
(`Elab.assignOpEV`); `post` for the postfix ones, whose operand is 1. -/
theorem assignOpEV_vb {post : Bool} {step bway : LvWay} {pn : String} {o : Option Ast.Expr} {s s' : Elab.St} {vb : EV}
    {k : CompositeKind} {tag rn : String} {b : BitF} {u : BUnit} {aop : DataModel.ArithOp} {r v : EV} {kr : IntKind}
    {core cu : Ident} {qt qu : QType} {st su : Bool} {pl : Option Ident} (hd : s.dm = dm)
    (hfix : pl = none → fixedLv vb.e = true) (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hcu : s.ids.findSome? (·.lookup unitName) = some (.var cu qu su)) (ht : r.t = .int kr) {c : Bool}
    (hpo : post = true → r = oneEV)
    (hpl : bitPlace (bitEVV vb k tag rn c b u o) bway pn s = .ok (pl, s))
    (he : assignOpEV aop post (bitEVV vb k tag rn c b u o) r step bway pn s = .ok (v, s')) :
    s' = s ∧ v = ⟨(if post then
          afterPre (placeExpr pl (.member vb.e k tag rn)) (unitUpdE dm (bfVia pl (.member vb.e k tag rn)) core cu u.kind u.off
            u.sh b true (toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) oneEV (bitKind dm b.kind b.width) .int)))
        else stashOrd (bway == .before) (stashExpr core kr r.e) (placeExpr pl (.member vb.e k tag rn))
          (unitUpdE dm (bfVia pl (.member vb.e k tag rn)) core cu u.kind u.off u.sh b false
            (toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) (stashedEV core kr) (bitKind dm b.kind b.width) kr)))),
        .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none, none⟩ := by
  have e1 : (bitEVV vb k tag rn c b u o).t = .int b.kind := rfl
  have e2 : (bitEVV vb k tag rn c b u o).bits = some (b.bit, b.width) := rfl
  unfold assignOpEV at he
  simp only [e1, e2, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    isFloat, isInt, ht, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_some, kindOf, pure, StateT.pure, Except.pure] at he
  obtain ⟨⟨u1, s1⟩, h1, he⟩ := bind_ok.1 he
  have e3 := requireModifiable_st h1
  subst e3
  cases hrm : requireModifiable (bitEVV vb k tag rn c b u o) s1 with
  | error => simp [hrm] at he
  | ok p =>
  obtain ⟨u3, s3⟩ := p
  have e4 := requireModifiable_st hrm
  subst e4
  simp only [hrm, hpl] at he
  cases post with
  | true =>
    obtain rfl := hpo rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind, bind, Except.bind, pure, StateT.pure, Except.pure] at he
    rw [unitAssign_upd (s2 := s3) (ve := toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) oneEV (bitKind dm b.kind b.width) .int))
      hd hfix hsc hcu] at he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl⟩
    · obtain rfl : kr = .int := by cases ht; rfl
      simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure, hd]
      unfold bfOpEV curVEV oneEV
      cases aop.isShift <;> rfl
  | false =>
    simp only [Bool.not_false, ↓reduceIte,
      StateT.bind, bind, Except.bind, scratchVar, lookupId, hsc, get, getThe, MonadStateOf.get,
      StateT.get, pure, StateT.pure, Except.pure] at he
    rw [unitAssign_upd (s2 := s3) (ve := toKind b.kind (bfOpEV dm aop (curVEV dm cu b u) (stashedEV core kr)
      (bitKind dm b.kind b.width) kr)) hd hfix hsc hcu] at he
    · simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl⟩
    · simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure, hd]
      unfold bfOpEV curVEV stashedEV
      cases aop.isShift <;> rfl

/-- What `qrun` does for `l = r` on a volatile bit-field. -/
theorem qrun_vbAsg {l r : Ast.Expr} {b : BitF} {u : BUnit} {ps : Pointer} (hq : ∀ t q, qty dm σ l ≠ some (.lv t q))
    (hb : bfLV dm σ l = some (b, u)) (hp : scratchPtr σ = some ps) (m : Mem) :
    qrun dm σ m (.assign "=" l r) = qvbStore dm σ (bfWay (nfId σ) l r) (placeFor σ l r) b u ps (fun m => qbase dm σ m l)
      (bfRhs dm σ b r (qty dm σ r) fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) m := by
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, hp, ↓reduceIte]

theorem qrun_vbUpd {op : String} {l r : Ast.Expr} {b : BitF} {u : BUnit} {ps pu : Pointer} {aop : DataModel.ArithOp}
    (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfLV dm σ l = some (b, u)) (hp : scratchPtr σ = some ps)
    (hu : unitPtr σ = some pu) (hop : ¬ op = "=") (ho : compoundOf op = some aop) (m : Mem) :
    qrun dm σ m (.assign op l r) = qvbUpd dm σ (bfWay (nfId σ) l r) (placeFor σ l r) b u ps pu aop (kindOfCl (qty dm σ r))
      (fun m => qbase dm σ m l) (fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) m := by
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, hp, hu, hop, ho, ↓reduceIte]

theorem qrun_vbPre {dec : Bool} {l : Ast.Expr} {b : BitF} {u : BUnit} {ps pu : Pointer}
    (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfLV dm σ l = some (b, u)) (hp : scratchPtr σ = some ps)
    (hu : unitPtr σ = some pu) (m : Mem) :
    qrun dm σ m (.prefix dec l) = qvbUpd dm σ (bfWay (nfId σ) l oneE) (placePtr σ) b u ps pu (if dec then .sub else .add) .int
      (fun m => qbase dm σ m l) (fun m => pure (.int 1, m, {})) m := by
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, hp, hu]

theorem qrun_vbPost {dec : Bool} {l : Ast.Expr} {b : BitF} {u : BUnit} {ps pu : Pointer}
    (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfLV dm σ l = some (b, u)) (hp : scratchPtr σ = some ps)
    (hu : unitPtr σ = some pu) (m : Mem) :
    qrun dm σ m (.postfix dec l) = qvbPost dm σ (bfWay (nfId σ) l oneE) (placePtr σ) b u ps pu (if dec then .sub else .add)
      (fun m => qbase dm σ m l) m := by
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, hp, hu]

/-- What the type of an assignment to a volatile bit-field asks. -/
theorem bfTo_vol {l r : Ast.Expr} {b : BitF} (h : bfTo σ l r ((bfLV dm σ l).map (·.1)) = some b) :
    ∃ u, bfLV dm σ l = some (b, u) ∧ bfWay (nfId σ) l r ≠ .none ∧ (bfBase l = true ∨ (placeFor σ l r).isSome = true) := by
  obtain ⟨h1, h2, h3⟩ := bfTo_some h
  obtain ⟨⟨b', u⟩, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨u, h4, h2, h3⟩

set_option maxHeartbeats 800000 in
/-- **`E1 = E2` where `E1` is a volatile bit-field** (§6.5.16.1p2, §6.7.3p7), if the elaborator is right for the
operands. -/
theorem elab_vbSet (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {l r : Ast.Expr} {kq : IntKind} {v : EV} {s s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    (hq : bfAsgA dm σ (bfTo σ l r ((bfLV dm σ l).map (·.1))) (qty dm σ r) none = some kq)
    (he : elabExpr (n + 1) (.assign "=" l r) s = .ok (v, s')) :
    QRes dm σ ctx env (.assign "=" l r) s v s' (.rv (.int kq)) := by
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨u2, s2⟩, h2, he⟩ := bind_ok.1 he
  obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
  obtain ⟨⟨x5, s5⟩, h5, he⟩ := bind_ok.1 he
  dsimp only at h2 h3 h4 h5 he
  have e2 := requireModifiableE_st h2
  subst e2
  obtain ⟨b, cr, ps, hbt, hpr, hcr, hpsσ, rfl⟩ : ∃ b cr ps, bfTo σ l r ((bfLV dm σ l).map (·.1)) = some b ∧
      qty dm σ r = some cr ∧ ((∃ kr, cr.vt = .int kr) ∨ ∃ k, cr.vt = .float k) ∧ scratchPtr σ = some ps ∧
      kq = bfKind dm b.kind b.width := by
    rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
    · obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
      obtain ⟨cr, hpr, hcr⟩ : ∃ cr, qty dm σ r = some cr ∧ cr.vt = .int kr := by
        cases h : qty dm σ r <;> simp only [h, Option.map_none, Option.map_some,
          reduceCtorEq, Option.some.injEq] at hvr
        exact ⟨_, rfl, hvr⟩
      exact ⟨b, cr, ps, hbt, hpr, .inl ⟨kr, hcr⟩, by simp [scratchPtr, hσs], rfl⟩
    · obtain ⟨b, k, cr, ps, hbt, hpr, hcr, hpsσ, rfl, -⟩ := bfAsgF_some hq
      exact ⟨b, cr, ps, hbt, hpr, .inr ⟨k, hcr⟩, hpsσ, rfl⟩
  obtain ⟨u, hbl, hway, hpl'⟩ := bfTo_vol hbt
  obtain ⟨vb, k, tag, rn, c0, o0, k1, rfl, evb, hfix, -, hqty, hu, hw0, hwk, hsw, ho⟩ := elab_bfLV hs hc ih ha hbl h1
  have ha1 := ha.keep k1
  obtain ⟨k2, -, -, t2, ev2⟩ := (ih r n (by omega) ha1 hpr h3).rval hs hc ha1 hpr h4
  have ha2 := ha1.keep k2
  have e : (fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) = qnum fun m => qval dm σ m r := by
    funext m; rw [qrun_qconvN]; rfl
  -- the value, converted to the declared type
  obtain ⟨k3, hv⟩ : PKeeps s4 s5 ∧ QN dm ctx env x5 b.kind
      (qmap (bfRhs dm σ b r (qty dm σ r) fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r))
        fun _ w => .ok (.int (dm.convert b.kind w.toInt))) := by
    rcases hcr with ⟨kr, hcr⟩ | ⟨kf, hcr⟩
    · rw [hcr] at t2 ev2
      rw [convertTo_src (by rw [t2]; rfl)] at h5
      simp only [bitEVV, bitEV, convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ⟨PKeeps.refl _, (QR.toKindN (k := b.kind) hs.sane hc t2 ev2).mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
      rw [e] at hx
      simpa only [bfRhs, show fltOf (qty dm σ r) = none from hpr ▸ fltOf_int hcr] using hx
    · have hft : fltConv (.int b.kind) cr.vt = true := by rw [hcr]; rfl
      obtain ⟨k5, q5⟩ := convertTo_fp hs hc ha2 hpr hft (show objTy σ.tags (.int b.kind) = true from rfl) t2 ev2 h5
      have hvt : (qty dm σ r).map Cl.vt = some (.float kf) := by rw [hpr]; exact congrArg some hcr
      rw [ptrConvRun_flt _ hvt rfl] at q5
      refine ⟨k5, (QR.fltN hs.sane q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
      rw [e] at hx
      simp only [bfRhs, show fltOf (qty dm σ r) = some kf from hpr ▸ fltOf_vt hcr] at hx
      rwa [ptrConvRun_fltN _ hvt rfl, ptrConvRun_flt _ hvt rfl] at hx
  have ha3 := ha2.keep k3
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha3.obj _ _ _ _ (scratchPtr_ids hpsσ)
  have hae : assignEV (bitEVV vb k tag rn c0 b u o0) x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 =
    .ok (v, s') := by assumption
  rw [placeNm_of ha3 (formWay_of_bfWay hway), bfWay_mono (nfVar_of ha3) hway] at hae
  obtain ⟨pl, hp1, hp2, hp3⟩ := bitPlace_vol (vb := vb) (k := k) (tag := tag) (rn := rn) (c := c0) (b := b) (u := u) (o := o0)
    ha3 hway hpl'
  rw [assignEV_vb ha3.dm (fun h => hfix (hp2 h)) hfind hp1] at hae
  cases hae
  refine ⟨(k1.trans k2).trans k3, rfl, rfl, rfl, by rw [bitKind_bfKind], ?_⟩
  rw [← bitKind_bfKind]
  refine (QR.vbStore (σ := σ) hs hc ha.dev hu hw0 hwk hsw ho hcore evb hv hp3).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  rwa [qrun_vbAsg hqty hbl hpsσ] at hx

set_option maxHeartbeats 800000 in
/-- **`E1 op= E2` where `E1` is a volatile bit-field and `E2` an integer** (§6.5.16.2p3, §6.7.3p7). -/
theorem elab_vbOp (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {op : String} {l r : Ast.Expr} {aop : DataModel.ArithOp} {kq : IntKind} {pu : Pointer} {v : EV} {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (hop : ¬ op = "=") (haop : compoundOf op = some aop)
    (hq : bfAsg dm σ (bfTo σ l r ((bfLV dm σ l).map (·.1))) (qty dm σ r) = some kq) (hpu : unitPtr σ = some pu)
    (he : elabExpr (n + 1) (.assign op l r) s = .ok (v, s')) :
    QRes dm σ ctx env (.assign op l r) s v s' (.rv (.int kq)) := by
  obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
  obtain ⟨u, hbl, hway, hpl'⟩ := bfTo_vol hbt
  rw [elabExpr] at he
  split at he <;> try contradiction
  all_goals (rename_i hx; cases hx)
  all_goals try exact absurd rfl hop
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
  simp only [assignArith_eq, haop] at he
  obtain ⟨vb, k, tag, rn, c0, o0, k1, rfl, evb, hfix, -, hqty, hu, hw0, hwk, hsw, ho⟩ := elab_bfLV hs hc ih ha hbl h1
  have ha1 := ha.keep k1
  obtain ⟨cr, hpr, hcr⟩ : ∃ cr, qty dm σ r = some cr ∧ cr.vt = .int kr := by
    cases h : qty dm σ r <;> simp only [h, Option.map_none, Option.map_some,
      reduceCtorEq, Option.some.injEq] at hvr
    exact ⟨_, rfl, hvr⟩
  obtain ⟨k2, -, -, t2, ev2⟩ := (ih r n (by omega) ha1 hpr h3).rval hs hc ha1 hpr h4
  rw [hcr] at t2 ev2
  have ha2 := ha1.keep k2
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha2.obj _ _ _ _ hσs
  obtain ⟨cu, qu, su, hfu, -, -, -, hcu⟩ := ha2.obj _ _ _ _ (unitPtr_ids hpu)
  obtain ⟨r2, hr2, t2, ev2⟩ := QR.src (some r) t2 ev2
  rw [← hr2] at he
  have hpsσ : scratchPtr σ = some ps := by simp [scratchPtr, hσs]
  replace he : assignOpEV aop false (bitEVV vb k tag rn c0 b u o0) r2 (formWay (nfVar s4) l r)
    (bfWay (nfVar s4) l r) (placeNm (formWay (nfVar s4) l r) r) s4 = .ok (v, s') := by
    rw [placeNm_nv (b := true && false) rfl]; exact he
  rw [bfWay_mono (nfVar_of ha2) hway, placeNm_of ha2 (formWay_of_bfWay hway)] at he
  obtain ⟨pl, hp1, hp2, hp3⟩ := bitPlace_vol (vb := vb) (k := k) (tag := tag) (rn := rn) (c := c0) (b := b) (u := u) (o := o0)
    ha2 hway hpl'
  obtain ⟨rfl, rfl⟩ := assignOpEV_vb (post := false) ha2.dm (fun h => hfix (hp2 h)) hfind hfu t2 (fun h => by cases h) hp1 he
  refine ⟨k1.trans k2, rfl, rfl, rfl, by rw [bitKind_bfKind], ?_⟩
  rw [← bitKind_bfKind]
  refine (QR.vbUpd (σ := σ) hs hc ha.dev hu hw0 hwk hsw ho hcore hcu evb ev2.toQN hp3).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  rw [qrun_vbUpd hqty hbl hpsσ hpu hop haop] at hx
  simpa [placeFor, hpr, hcr, kindOfCl, qval, qrun_qconvN] using hx

set_option maxHeartbeats 800000 in
/-- **`++E` and `--E` where `E` is a volatile bit-field** (§6.5.3.1p2, §6.7.3p7). -/
theorem elab_vbPre (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {dec : Bool} {l : Ast.Expr} {kq : IntKind} {pu : Pointer} {v : EV} {s s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    (hq : bfAsg dm σ (bfTo σ l oneE ((bfLV dm σ l).map (·.1))) (some (.rv (.int .int))) = some kq) (hpu : unitPtr σ = some pu)
    (he : elabExpr (n + 1) (.prefix dec l) s = .ok (v, s')) :
    QRes dm σ ctx env (.prefix dec l) s v s' (.rv (.int kq)) := by
  obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
  obtain ⟨u, hbl, hway, hpl'⟩ := bfTo_vol hbt
  simp only [Option.map_some, Cl.vt, Option.some.injEq, CType.int.injEq] at hvr
  subst hvr
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨vb, k, tag, rn, c0, o0, k1, rfl, evb, hfix, hplc, hqty, hu, hw0, hwk, hsw, ho⟩ := elab_bfLV hs hc ih ha hbl h1
  have ha1 := ha.keep k1
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha1.obj _ _ _ _ hσs
  obtain ⟨cu, qu, su, hfu, -, -, -, hcu⟩ := ha1.obj _ _ _ _ (unitPtr_ids hpu)
  have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
  have evc := QR.const (env := env) hc h1i
  have hpsσ : scratchPtr σ = some ps := by simp [scratchPtr, hσs]
  rw [show bfWay (nfVar s1) l (.const (.int 1 .int)) = _ from bfWay_mono (nfVar_of ha1) hway] at he
  obtain ⟨pl, hp1, hp2, hp3⟩ := bitPlace_vol (pn := placeName) (vb := vb) (k := k) (tag := tag) (rn := rn) (c := c0) (b := b)
    (u := u) (o := o0) ha1 hway hplc
  obtain ⟨rfl, rfl⟩ := assignOpEV_vb (post := false) (r := { e := .intConst .int 1, t := tInt }) (kr := .int) ha1.dm
    (fun h => hfix (hp2 h)) hfind hfu rfl (fun h => by cases h) hp1 he
  refine ⟨k1, rfl, rfl, rfl, by rw [bitKind_bfKind], ?_⟩
  rw [← bitKind_bfKind]
  refine (QR.vbUpd (σ := σ) hs hc ha.dev hu hw0 hwk hsw ho hcore hcu evb evc.toQN hp3).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  rw [qrun_vbPre hqty hbl hpsσ hpu] at hx
  exact hx

set_option maxHeartbeats 800000 in
/-- **`E++` and `E--` where `E` is a volatile bit-field** (§6.5.2.4p2, §6.7.3p7). -/
theorem elab_vbPost (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {dec : Bool} {l : Ast.Expr} {kq : IntKind} {pu : Pointer} {v : EV} {s s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    (hq : bfAsg dm σ (bfTo σ l oneE ((bfLV dm σ l).map (·.1))) (some (.rv (.int .int))) = some kq) (hpu : unitPtr σ = some pu)
    (he : elabExpr (n + 1) (.postfix dec l) s = .ok (v, s')) :
    QRes dm σ ctx env (.postfix dec l) s v s' (.rv (.int kq)) := by
  obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
  obtain ⟨u, hbl, hway, hpl'⟩ := bfTo_vol hbt
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨vb, k, tag, rn, c0, o0, k1, rfl, evb, hfix, hplc, hqty, hu, hw0, hwk, hsw, ho⟩ := elab_bfLV hs hc ih ha hbl h1
  have ha1 := ha.keep k1
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha1.obj _ _ _ _ hσs
  obtain ⟨cu, qu, su, hfu, -, -, -, hcu⟩ := ha1.obj _ _ _ _ (unitPtr_ids hpu)
  have hpsσ : scratchPtr σ = some ps := by simp [scratchPtr, hσs]
  rw [show bfWay (nfVar s1) l (.const (.int 1 .int)) = _ from bfWay_mono (nfVar_of ha1) hway] at he
  obtain ⟨pl, hp1, hp2, hp3⟩ := bitPlace_vol (pn := placeName) (vb := vb) (k := k) (tag := tag) (rn := rn) (c := c0) (b := b)
    (u := u) (o := o0) ha1 hway hplc
  obtain ⟨rfl, rfl⟩ := assignOpEV_vb (post := true) (r := oneEV) (kr := .int) ha1.dm (fun h => hfix (hp2 h)) hfind hfu rfl (fun _ => rfl) hp1 he
  refine ⟨k1, rfl, rfl, rfl, by rw [bitKind_bfKind], ?_⟩
  rw [← bitKind_bfKind]
  refine (QR.vbPost (σ := σ) hs hc ha.dev hu hw0 hwk hsw ho hcore hcu (aop := if dec then .sub else .add) evb hp3).mono
    fun m _ x m' fp hx => ⟨fp, ?_⟩
  rw [qrun_vbPost hqty hbl hpsσ hpu] at hx
  exact hx

end safecc.Front.Sem
