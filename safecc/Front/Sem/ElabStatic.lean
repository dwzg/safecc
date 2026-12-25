-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabStart
import safecc.Front.Sem.ConstVal
import safecc.Front.Sem.ElabLStmt
import safecc.Front.Sem.ElabFunDef

/-!
# The constant initializers of objects with static storage duration

An object with static storage duration is initialized before the program
starts (§5.1.2p1), with constant expressions (§6.7.9p4). The surface
semantics initializes an object of the fragment as a block initializes an
automatic one (`linitI`, `linitObjs`): a list zeroes the elements or
members it leaves out (§6.7.9p10, p21), then stores the others in order
(§6.7.9p17), each as by simple assignment (§6.7.9p11, §6.5.16.1p2). The
elaborator folds the leaves of the initializer to constants (`staticInit`,
`staticItems`, `Elab.constVal`), and the core start-up stores their items
in the object, which is all zero bytes (`storeItems`, `startProgram_globals`).

`staticInit_stores`: from an object whose bytes are zero, the start-up's
stores make the memory that `linitI` makes. Storing a zero in zero bytes
changes nothing (`Static.lstore_zero`), and each leaf stores the bytes of
its constant (`Static.store_leaf`): the value of its expression is what the
core evaluates its elaborated expression to (`elab_peff`), which is the
constant the elaborator folds it to (`constVal_eval`), whose bytes are
those of its item (`CValIs.encodePtr_some`, `CValIs.encodePtr_none`).
`staticInit_keeps`: what the elaboration of the initializer does to the
elaborator's state.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- No allocation of the memory has had its address exposed (TS 6010,
§6.3.2.3p5, p6): before the program starts, nothing has converted a
pointer to an integer. Then a pointer that the core makes from an integer
has no provenance. -/
def NoExposed (m : Mem) : Prop :=
  ∀ (id : AllocId) (a : Allocation), m.allocs[id]? = some a → a.exposed = false

/-- A store exposes no address. -/
theorem NoExposed.store {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hx : NoExposed m) (h : m.storeBytes p bs al = .ok m') : NoExposed m' := by
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  intro i b hb
  by_cases e : id = i
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
    cases hb
    exact hx id a ha
  · rw [List.getElem?_set_ne e] at hb
    exact hx i b hb

/-! ## Constants computed before the program starts -/

section
variable {dm : DataModel}

theorem qnumFor_of {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {sv : SV}
    (h : r m = .ok (sv, m, {})) (hn : sv.num = .ok sv) : qnumFor k r m = .ok (sv, m, {}) := by
  unfold qnumFor
  split
  · exact h
  · exact qnum_of h hn

theorem CstAt.atStart (σ : PEnv) : CstAt σ.atStart true σ.ecs where
  enum x v h := by
    show σ.ids x = _
    unfold PEnv.ecs enumOf at h
    split at h
    · rename_i hi; cases h; exact hi
    · cases h
  start _ _ _ := rfl
  run h := by cases h

/-- **The elaborator and the semantics compute the same initializers at
translation**: an enumeration constant in scope in the elaborator that is none
of the semantics is in no expression of the fragment. -/
theorem fcValG_ecs {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env} (ha : PAgrees dm σ s ctx env) {ld : Bool} :
    ∀ (e : Ast.Expr) {c : Cl}, qty dm σ e = some c → fcValG dm ld s.ecs e = fcValG dm ld σ.ecs e
  | .ident x, c, h => by
    simp only [fcValG]
    split
    · rfl
    rename_i hres
    have hx : s.ecs x = σ.ecs x := by
      simp only [qty, hres, Bool.false_eq_true, ↓reduceIte] at h
      unfold Elab.St.ecs PEnv.ecs
      cases hi : σ.ids x with
      | none => rw [hi] at h; cases h
      | some d =>
        cases d with
        | obj t q p =>
          obtain ⟨core, q', st, hf, -⟩ := ha.obj x t q p hi
          rw [hf]; rfl
        | enumC v => rw [ha.enum x v hi]; rfl
        | fn g r ps =>
          obtain ⟨p, hf, -⟩ := ha.fn x g r ps hi
          rw [hf]; rfl
        | _ => rw [hi] at h; cases h
    rw [hx]
  | .paren e, c, h => by
    simp only [qty] at h
    simp only [fcValG, fcValG_ecs ha e h]
  | .unary op e, c, h => by
    simp only [qty] at h
    rcases hq : qty dm σ e with _ | c0 <;> rw [hq] at h
    · cases h
    simp only [fcValG, fcValG_ecs ha e hq]
  | .binary op a b, c, h => by
    simp only [qty] at h
    rcases hq : qty dm σ a with _ | c1 <;> rcases hq' : qty dm σ b with _ | c2 <;> rw [hq, hq'] at h <;>
      first | (cases h; done) | skip
    simp only [fcValG, fcValG_ecs ha a hq, fcValG_ecs ha b hq']
  | .cond c0 a b, c, h => by
    simp only [qty] at h
    rcases hq0 : qty dm σ c0 with _ | c3 <;> rcases hq : qty dm σ a with _ | c1 <;>
      rcases hq' : qty dm σ b with _ | c2 <;> rw [hq0, hq, hq'] at h <;> first | (cases h; done) | skip
    simp only [fcValG, fcValG_ecs ha c0 hq0, fcValG_ecs ha a hq, fcValG_ecs ha b hq']
  | .cast tn e, c, h => by
    rw [qty_cast] at h
    rcases hq : qty dm σ e with _ | c0
    · rw [hq] at h
      unfold castCl at h
      split at h <;> simp_all
    simp only [fcValG, fcValG_ecs ha e hq]
  | .const _, _, _ | .string _, _, _ | .sizeofE _, _, _ | .sizeofT _, _, _ | .alignofT _, _, _
  | .index .., _, _ | .call .., _, _ | .member .., _, _ | .postfix .., _, _ | .prefix .., _, _
  | .assign .., _, _ | .comma .., _, _ | .trailing .., _, _ | .compound .., _, _ | .generic .., _, _ => by
    first | (simp only [fcValG]; done) | (rename_i t _ _; cases t <;> simp only [fcValG])

theorem trCst_ecs {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env} (ha : PAgrees dm σ s ctx env) (t : CType)
    {e : Ast.Expr} {c : Cl} (hq : qty dm σ e = some c) : trCst dm s.ecs t e = trCst dm σ.ecs t e := by
  unfold trCst; rw [fcValG_ecs ha e hq]

theorem qty_atStart (σ : PEnv) (e : Ast.Expr) : qty dm σ.atStart e = qty dm σ e := qty_call σ σ.call σ.sigs _ e

/-- The two scopes an expression of an initializer is evaluated in
(`PEnv.trAt`). -/
theorem trAt_cases (dm : DataModel) (σ : PEnv) (t : CType) (e : Ast.Expr) :
    (trCst dm σ.ecs t e = none ∧ σ.trAt dm t e = σ) ∨ ∃ c, trCst dm σ.ecs t e = some c ∧ σ.trAt dm t e = σ.atStart := by
  unfold PEnv.trAt
  cases h : trCst dm σ.ecs t e with
  | none => exact .inl ⟨rfl, rfl⟩
  | some c => exact .inr ⟨c, rfl, rfl⟩

theorem qty_trAt (σ : PEnv) (t : CType) (e e' : Ast.Expr) : qty dm (σ.trAt dm t e) e' = qty dm σ e' := by
  rcases trAt_cases dm σ t e with ⟨-, h⟩ | ⟨c, -, h⟩ <;> rw [h]
  exact qty_atStart σ e'

theorem trAt_tags (σ : PEnv) (t : CType) (e : Ast.Expr) : (σ.trAt dm t e).tags = σ.tags := by
  rcases trAt_cases dm σ t e with ⟨-, h⟩ | ⟨c, -, h⟩ <;> rw [h] <;> rfl

/-- The conversion of a constant to a type is a constant of the type. -/
theorem conv_ty (hs : PSane dm) {t : CType} {c c' : CstV} (hok : c.ok dm) (h : c.conv dm t = some c') :
    c'.ty = t ∧ c'.ok dm ∧ (fltConv t c.ty = false → ∃ k k0 x, t = .int k ∧ c = .int k0 x ∧ c' = .int k (dm.convert k x)) := by
  by_cases ht : c.ty = t
  · simp only [CstV.conv, ht, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨ht, hok, fun hf => ?_⟩
    cases c with
    | flt k b => subst ht; cases hf
    | int k x => exact ⟨k, k, x, ht.symm, rfl, by rw [inRange_convert hs hok]⟩
  · have h' := h
    simp only [CstV.conv, ht, ↓reduceIte] at h
    split at h
    · rename_i o ho
      obtain ⟨x, hx, hxc⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c2, k1, k2, k3, -⟩ := convOp_val hs ho hx
      rw [hxc] at k1
      cases k1
      refine ⟨k2, k3, fun hf => ?_⟩
      exfalso
      cases c <;> cases t <;> simp_all [convOp, fltConv, CstV.ty]
    · split at h
      · rename_i k k' x
        cases h
        exact ⟨rfl, dm.convert_inRange _ _ (hs.sane.width _), fun _ => ⟨_, _, _, rfl, rfl, rfl⟩⟩
      · cases h

/-- **The value that an expression built from constants gives a scalar of the
type `t`** that it initializes (§6.6p2, §6.7.9p4, p11): the constant converted
to the type, where one of the two types is a floating one; another is converted
by the store. -/
theorem trCst_run (hs : PSane dm) (σ : PEnv) {e : Ast.Expr} {c c' : CstV} {t : CType} (h : fcValG dm true σ.ecs e = some c)
    (hc : c.conv dm t = some c') (m : Mem) :
    ptrConvRun dm ((σ.trAt dm t e).fpAt dm e) t (qty dm σ e) (fun m => qval dm (σ.trAt dm t e) m e) m =
      .ok (if fltConv t c.ty then c'.sv else c.sv, m, {}) := by
  have hσ := CstAt.atStart σ
  have ht : σ.trAt dm t e = σ.atStart := by simp [PEnv.trAt, trCst, h, hc]
  obtain ⟨h1, h2, -, h4, -⟩ := fcValG_run (σ := σ.atStart) hs hσ e h
  rw [ht, ← qty_atStart σ e]
  cases hft : fltConv t c.ty with
  | true =>
    rw [ptrConvRun_flt _ (vt := c.ty) (by rw [h1]; rfl) hft]
    exact (fpConv_const hs (noStore_fpAt hσ h) (fun h => by cases h) hft
      (qnum_of (qval_rv h1 (h4 m)) c.sv_num) hc).1
  | false =>
    obtain ⟨k, k0, x, rfl, rfl, -⟩ := (conv_ty hs h2 hc).2.2 hft
    rw [ptrConvRun_int _ (k' := k0) (by rw [h1]; rfl)]
    exact qnumFor_of (qval_rv h1 (h4 m)) rfl

end

namespace Static

/-! ## The items of `staticItems` -/


/-- The item that the start-up stores for a leaf of integer, floating
(but `long double`) or pointer type whose value is the constant `c`
(`staticItems`, §6.7.9p4, §6.6p8, p9), where its expression is not built from
constants (`Leaf.cst`): of a floating value, the integer of its encoding
(`Elab.Fp.repr`). -/
def leafItem (dm : DataModel) (l : Leaf) : CVal → Option InitItem
  | .int k' v => match l.ty with
    | .int k => some (.int l.off k v)
    | .float _ => some (.int l.off k' v)
    | _ => none
  | .addr (some x) d => match l.ty with
    | .pointer .. => if d < 0 then none else some (.addr l.off x d.toNat)
    | _ => none
  | .addr none v => match l.ty with
    | .pointer .. => some (.int l.off (sizeKind dm) v)
    | _ => none
  | .quad _ => none

/-- The items `its` of the leaf `l` in the elaborator's state `s`: those of its
constant, where its expression is built from constants (`Leaf.cst`); otherwise
the item of the constant that it folds to (§6.6), or any if it is a `long
double`, to which the semantics gives no value (`trNone`). -/
def LeafItems (s : Elab.St) (l : Leaf) (its : List InitItem) : Prop :=
  match l.cst s.dm s.ecs with
  | some c => its = cstItems l.off c
  | none => l.ty = .float .longDouble ∨
    ∃ c it, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) l.val = some c ∧
      leafItem s.dm l c = some it ∧ its = [it]

/-- `LeafItems` after the items `pre`, for a leaf of a bit-field too. -/
def LeafAdds (s : Elab.St) (pre : List InitItem) (l : Leaf) (its : List InitItem) : Prop :=
  match l.bits with
  | some (bit, w) => ∃ k x, l.ty = .int k ∧
      bitCst s.dm s.ecs l (Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) l.val) = some x ∧
      bitLeaf s.dm l bit w x pre.reverse = some (pre ++ its).reverse
  | none => LeafItems s l its

/-- The leaves `ls` have the items `its`, in order, after the items `pre`. -/
def AllItems (s : Elab.St) : List InitItem → List Leaf → List InitItem → Prop
  | _, [], its => its = []
  | pre, l :: ls, its => ∃ i1 i2, its = i1 ++ i2 ∧ LeafAdds s pre l i1 ∧ AllItems s (pre ++ i1) ls i2

theorem AllItems.snoc {s : Elab.St} {l : Leaf} {i : List InitItem} :
    ∀ {ls : List Leaf} {pre its : List InitItem}, AllItems s pre ls its → LeafAdds s (pre ++ its) l i →
    AllItems s pre (ls ++ [l]) (its ++ i)
  | [], pre, its, h, h' => by cases h; exact ⟨i, [], by simp, by simpa using h', rfl⟩
  | _ :: ls, pre, its, ⟨i1, i2, e, h1, h2⟩, h' => ⟨i1, i2 ++ i, by rw [e, List.append_assoc], h1,
      AllItems.snoc h2 (by rw [List.append_assoc, ← e]; exact h')⟩

/-- Items that a bit-field adds are more than there were. -/
theorem bitItems_ext {dm : DataModel} {off bit w u : Nat} : ∀ {n : Nat} {its its' : List InitItem},
    bitItems dm off bit w u n its = some its' → ∃ new, its' = new ++ its
  | 0, _, _, h => by cases h; exact ⟨[], rfl⟩
  | n + 1, _, _, h => by
    simp only [bitItems, bind, Option.bind_eq_some_iff] at h
    obtain ⟨i1, h1, old, -, h3⟩ := h
    cases h3
    obtain ⟨new, rfl⟩ := bitItems_ext h1
    exact ⟨_ :: new, rfl⟩

/-- `staticItems` on leaves, values and marks that a union is initialized through
one member, the same for each union (§6.7.9p17): the completed type,
the names whose address the constants take noted in `refs` (`noteRef`),
and the items of each value, in order (§6.7.9p4). -/
theorem staticItems_scalar {t : QType} {leaves : List Leaf} {used : Nat} {s s' : Elab.St}
    {items : List InitItem} {ty : CType}
    (hcons : ∀ l ∈ leaves, ∀ l' ∈ leaves, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j')
    (h : staticItems t leaves used s = .ok ((items, ty), s')) :
    ty = completeArray t.ty used ∧ (∃ rs, s' = { s with refs := rs ++ s.refs }) ∧
      AllItems s [] (leaves.filter (·.pick.isNone)) items := by
  replace h := staticItems_C h
  unfold staticItemsC at h
  obtain ⟨⟨⟨lv1, pk⟩, s0⟩, h0, -⟩ := bind_ok.1 h
  obtain ⟨e0, hs0, -⟩ := resolveUnions_ok hcons h0
  simp only at e0
  subst e0 hs0
  rw [bind_of h0] at h
  dsimp only at h
  clear hcons h0
  generalize leaves.filter (·.pick.isNone) = leaves at h ⊢
  rw [bind_of (show (get : E Elab.St) s0 = .ok (s0, s0) from rfl)] at h
  rw [bind_of (show (get : E Elab.St) s0 = .ok (s0, s0) from rfl)] at h
  obtain ⟨⟨its, s2⟩, h1, h⟩ := bind_ok.1 h
  have hR := forIn_rel (fun done (b : List InitItem) st =>
      (∃ rs, st = { s0 with refs := rs ++ s0.refs }) ∧ AllItems s0 [] done b)
      leaves [] [] s0 s2 its ?_ ⟨⟨[], by simp⟩, rfl⟩ h1
  · obtain ⟨⟨rs, rfl⟩, hA⟩ := hR
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, ⟨rs, rfl⟩, by simpa using hA⟩
  · intro a ha pre b1 st y st2 hR hf
    obtain ⟨⟨rs, rfl⟩, hA⟩ := hR
    have hcv : Elab.cval a.val { s0 with refs := rs ++ s0.refs } =
        .ok (Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val,
          { s0 with refs := rs ++ s0.refs }) := rfl
    rw [bind_of hcv] at hf
    rcases hbits : a.bits with _ | ⟨bit, w⟩
    rotate_left
    · -- a bit-field
      rcases hty : a.ty with _ | k | _ | _ | _ | _ | _ <;>
        rcases hc : bitCst s0.dm s0.ecs a (Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val) with _ | x <;>
        simp only [hbits, hty, hc] at hf
      all_goals try exact absurd hf err_bind_ok
      rcases hbl : bitLeaf s0.dm a bit w x b1.reverse with _ | its1 <;> simp only [hbl] at hf
      · exact absurd hf err_bind_ok
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨new, hnew⟩ := bitItems_ext (show bitItems _ _ _ _ _ _ _ = some its1 from hbl)
        subst hnew
        refine ⟨_, rfl, ⟨rs, rfl⟩, ?_⟩
        rw [List.reverse_append, List.reverse_reverse]
        refine AllItems.snoc hA ?_
        simp only [LeafAdds, hbits]
        exact ⟨k, x, hty, hc, by simp [hbl]⟩
    simp only [hbits] at hf
    cases hcst : a.cst s0.dm s0.ecs with
    | some c =>
      simp only [hcst] at hf
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, rfl, ⟨rs, rfl⟩, AllItems.snoc hA (by simp only [LeafAdds, hbits, LeafItems, hcst])⟩
    | none =>
    simp only [hcst] at hf
    have key : ∀ {c it}, Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val = some c →
        leafItem s0.dm a c = some it → LeafAdds s0 ([] ++ b1) a [it] := by
      intro c it h1 h2
      simp only [LeafAdds, hbits, LeafItems, hcst]
      exact .inr ⟨c, it, h1, h2, rfl⟩
    have keyl : ∀ its, a.ty = .float .longDouble → LeafAdds s0 ([] ++ b1) a its := by
      intro its h
      simp only [LeafAdds, hbits, LeafItems, hcst]
      exact .inl h
    rw [bind_of hcv] at hf
    generalize hc : Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val = oc at hf
    obtain ⟨off, aty, alv, aval, apick, abits, asrc⟩ := a
    cases aty <;> dsimp only at hf hc ⊢
    all_goals rcases oc with _ | ⟨k', v⟩ | ⟨_ | x, d⟩ | b
    all_goals first
      | exact absurd hf err_ok
      | (rename_i fk; cases fk <;> first
          | exact absurd hf err_ok
          | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
             obtain ⟨rfl, rfl⟩ := hf
             first
               | exact ⟨_, rfl, ⟨rs, rfl⟩, AllItems.snoc hA (keyl _ rfl)⟩
               | exact ⟨_, rfl, ⟨rs, rfl⟩, AllItems.snoc hA (key hc rfl)⟩))
      | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
         obtain ⟨rfl, rfl⟩ := hf
         exact ⟨_, rfl, ⟨rs, rfl⟩, AllItems.snoc hA (key hc rfl)⟩)
      | skip
    · by_cases hd : d < 0
      · simp only [hd, ↓reduceIte, bind, StateT.bind] at hf
        obtain ⟨_, h2, -⟩ := bind_ok.1 hf
        exact absurd h2 err_ok
      · simp only [hd, ↓reduceIte, noteRef, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        refine ⟨_, rfl, ⟨x :: rs, rfl⟩, AllItems.snoc hA (key hc ?_)⟩
        simp [leafItem, hd]


/-- A store that may be done with an alignment may be done without. -/
theorem storeBytes_one {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m.storeBytes p bs 1 = .ok m' := by
  obtain ⟨id, off, a, hc, ha, hro, rfl⟩ := storeBytes_ok h
  obtain ⟨a', ha', hp, hl, hk, hb1, hb2, -, hoff⟩ := Mem.check_some hc
  rw [ha] at ha'
  cases ha'
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.mp ha).1
  have n1 : ¬ p.addr < a.base := by omega
  have n2 : ¬ a.base + a.size < p.addr + bs.length := by omega
  have hc1 : m.check p bs.length 1 = .ok (id, off) := by
    simp [Mem.check, hp, hid, hl, hk, n1, n2, hoff, List.getElem?_eq_getElem hid ▸ ha, Nat.mod_one]
  simp [Mem.storeBytes, hc1, bind, Except.bind, ha, hro]

/-- The bytes of zero are zero (§6.2.6.2). -/
theorem leBytes_zero : ∀ n, Mem.leBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Mem.leBytes, leBytes_zero n, List.replicate_succ]

/-- The representation of the integer zero is zero bytes (§6.2.6.2). -/
theorem encodeInt_zero (n : Nat) : Mem.encodeInt n 0 = List.replicate n (.byte 0 .empty) := by
  simp [Mem.encodeInt, leBytes_zero]

/-- The representation of the null pointer is zero bytes (the target's). -/
theorem encodePtr_null (n : Nat) : Mem.encodePtr n .null = List.replicate n (.byte 0 .empty) := by
  simp [Mem.encodePtr, Pointer.null, leBytes_zero]

/-- Writing a run of a byte into a run of the same byte changes nothing. -/
theorem writeAt_replicate {z : MemByte} {n off k : Nat} (h : off + k ≤ n) :
    Mem.writeAt (List.replicate n z) off (List.replicate k z) = List.replicate n z := by
  simp only [Mem.writeAt, List.take_replicate, List.drop_replicate, List.length_replicate,
    List.replicate_append_replicate]
  congr 1
  omega

/-- Storing zero bytes in an allocation whose bytes are zero changes
nothing (§6.7.9p10: the object is already zero). -/
theorem storeBytes_zero {m m' : Mem} {q : Pointer} {k al : Nat} {id : AllocId} {a : Allocation}
    {z : MemByte} (hq : q.prov = .alloc id) (ha : m.allocs[id]? = some a)
    (hz : a.bytes = List.replicate a.size z)
    (h : m.storeBytes q (List.replicate k z) al = .ok m') : m' = m := by
  obtain ⟨id', off, a', hc, ha', -, rfl⟩ := storeBytes_ok h
  obtain ⟨a'', ha'', hp, -, -, hb1, hb2, -, hoff⟩ := Mem.check_some hc
  rw [hq] at hp
  cases hp
  rw [ha] at ha' ha''
  cases ha'
  cases ha''
  simp only [List.length_replicate] at hb2
  rw [hz, writeAt_replicate (by omega), ← hz]
  have : m.allocs.set id a = m.allocs := by
    apply List.ext_getElem?
    intro i
    by_cases e : id = i
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, ha]
    · rw [List.getElem?_set_ne e]
  cases a
  simp only at this ⊢
  rw [this]

/-! ## Stores of the surface semantics and of the start-up -/

section
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt}

/-- The value a store as by assignment stores in an object of type `t`:
an integer converted to the type of the object (§6.5.16.1p2, §6.3.1.3);
a pointer, or the null pointer for a null pointer constant (§6.3.2.3p3). -/
def storeV (dm : DataModel) (t : CType) (v : SV) : SV :=
  match t with
  | .int k => v.conv dm k
  | .pointer .. => .ptr v.toPtr
  | _ => v

/-- What a store as by assignment (`lstore`) does: the lvalue, the value,
then the store of the value, converted to the type of the object. -/
theorem lstore_ok {m m' : Mem} {t : CType} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h : lstore dm σ m t r1 r2 = .ok m') :
    ∃ pv m1 f1 v m2 f2, r1 m = .ok (pv, m1, f1) ∧ r2 m1 = .ok (v, m2, f2) ∧
      pstore dm σ m2 t pv.toPtr (storeV dm t v) = .ok m' := by
  unfold lstore at h
  obtain ⟨⟨w, m3, fp⟩, hq, rfl⟩ := map_ok h
  obtain ⟨pv, m1, f1, v, m2, f2, h1, h2, hg, -⟩ := qstore_ok hq
  obtain ⟨m4, hm4, hg⟩ := mbind_ok.1 hg
  obtain ⟨w1, -, hg⟩ := mbind_ok.1 hg
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨-, rfl⟩ := hg
  refine ⟨pv, m1, f1, v, m2, f2, h1, h2, ?_⟩
  cases t <;> exact hm4

/-- The zero of a scalar type, evaluated without storage. -/
theorem lzeroRun_none {st : FpStore} (hst : ∀ o m, st o m = some []) {t : CType} {m : Mem} :
    lzeroRun dm st t m = .ok (lzero t, m, {}) := by
  by_cases hl : t = .float .longDouble
  · subst hl
    exact qbind_ok.2 ⟨(.flt .longDouble 0, m), runOp_ok.2 ⟨.flt .longDouble 0, by
      simp only [fpRun, FOp.val, hst, leave_nil], rfl⟩, rfl⟩
  · rw [lzeroRun_nld dm hl]

/-- The store of zero (`lzero`) in a scalar of an allocation whose bytes
are zero changes nothing (§6.7.9p10). -/
theorem lstore_zero {m m' : Mem} {t : CType} {r1 : Mem → Except Err (SV × Mem × BFoot)}
    {id : AllocId} {a : Allocation} (hsc : scalarTy t = true)
    (hr1 : ∀ x, r1 m = .ok x → x.2.1 = m ∧ x.1.toPtr.prov = .alloc id)
    (ha : m.allocs[id]? = some a) (hz : a.bytes = List.replicate a.size (.byte 0 .empty))
    {st : FpStore} (hst : ∀ o m, st o m = some []) (h : lstore dm σ m t r1 (lzeroRun dm st t) = .ok m') :
    m' = m := by
  obtain ⟨pv, m1, f1, v, m2, f2, h1, h2, h⟩ := lstore_ok h
  obtain ⟨rfl, hp⟩ := hr1 _ h1
  rw [lzeroRun_none hst] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  cases t with
  | int k =>
    have h : m1.storeBytes pv.toPtr (Mem.encodeInt (dm.sizeOf k) (dm.convert k (dm.convert k 0))) (dm.sizeOf k) =
      .ok m' := h
    rw [convert_zero, convert_zero, encodeInt_zero] at h
    exact storeBytes_zero hp ha hz h
  | pointer q u =>
    simp only [pstore, storeV, lzero, SV.toPtr, encodePtr_null] at h
    exact storeBytes_zero hp ha hz h
  | float k =>
    simp only [pstore, storeV, lzero, SV.toBits] at h
    rw [show ((0 : Nat) : Int) = 0 from rfl, encodeInt_zero] at h
    exact storeBytes_zero hp ha hz h
  | _ => simp [scalarTy] at hsc

/-- What the elaborator gives for an expression of the fragment that
initializes an object of type `t` (§6.7.9p11): the state kept, and for a
scalar a core expression whose value is the value of the expression,
converted as for simple assignment (§6.5.16.1p2). -/
theorem elab_leaf {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm)
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr} {e : Ast.Expr} {t : CType} {n : Nat}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ t e = true) (hot : objTy σ.tags t = true)
    (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo t { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ (scalarTy t = true →
      QR dm ctx env val t (qmap (ptrConvRun dm (σ.fpAt dm e) t (qty dm σ e) fun m => qval dm σ m e)
        fun _ w => .ok (storeV dm t w))) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := elab_peff hs hc e n ha hq h1
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have nv := ev.rval_nv hs hc ha hq h2
  have hmap : (some cl).map Cl.vt = some cl.vt := rfl
  by_cases hfl : fltConv t cl.vt = true
  · -- a conversion between arithmetic types, one of them a floating type
    obtain ⟨k5, q5⟩ := convertTo_fp hs hc (ha.keep k2) hq hfl hot t2 ev2 h3
    rw [hq] at q5
    exact ⟨k2.trans k5, fun _ => q5.argConv hs⟩
  replace hfl : fltConv t cl.vt = false := by simpa using hfl
  rw [convertTo_src (by rw [t2]; exact hfl)] at h3
  cases t <;> rcases hvt : cl.vt <;> simp only [hvt] at hok hfl <;> (try cases hok) <;> (try cases hfl)
  · rename_i k k'
    rw [hvt] at t2 ev2 hmap
    rw [ptrConvRun_int _ hmap]
    simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨k2, fun _ => QR.toKindC (k := k) hs.sane hc t2 ev2⟩
  · -- a null pointer constant (§6.3.2.3p3)
    rw [hvt] at t2 ev2 hmap
    rw [ptrConvRun_nullc _ hmap]
    obtain ⟨rfl, ev3⟩ := QR.nullConvert hs hc (ha.keep k2) t2 l2 f2 (NVOk.int nv t2) ev2 h3
    exact ⟨k2, fun _ => ev3⟩
  · -- a pointer, converted as if by assignment (§6.5.16.1p1)
    rw [hvt] at t2 ev2
    obtain ⟨rfl, ev3⟩ := QR.ptrConvert hc hq (ha.keep k2) nv hvt t2 ev2 hok
      (fun h => nv_voidNull hs.sane ha.ice h1 h2 nv (by simpa using h)) (objTy_ptee' hot) h3
    rw [hq] at ev3
    refine ⟨k2, fun _ m hm w m' fp hw => ?_⟩
    obtain ⟨w0, hw0, hw⟩ := qmap_ok hw
    have hy := ev3 m hm _ _ _ hw0
    obtain ⟨p, rfl⟩ := hy.1.ptr
    simp only [storeV, SV.toPtr_ptr, Except.ok.injEq] at hw
    subst hw
    exact hy
  · rename_i k tag k' tag'
    simp only [beq_iff_eq] at hok
    rw [hok] at hvt
    rw [hvt] at t2
    simp only [convertTo, t2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨k2, fun h => by simp [scalarTy] at h⟩

/-- A store of a scalar is in an allocation, at or after its start. -/
theorem pstore_base {t : CType} {m m' : Mem} {q : Pointer} {v : SV} (hsc : scalarTy t = true)
    (h : pstore dm σ m t q v = .ok m') :
    ∃ id a, q.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base ≤ q.addr ∧
      q.addr ≤ a.base + a.size := by
  have : ∃ bs al, m.storeBytes q bs al = .ok m' := by
    cases t <;> simp only [scalarTy, Bool.false_eq_true] at hsc <;> first
      | exact ⟨_, _, h⟩
      | (cases v <;> exact ⟨_, _, h⟩)
  obtain ⟨bs, al, h⟩ := this
  obtain ⟨id, off, a, hc, -, -, -⟩ := storeBytes_ok h
  obtain ⟨a', ha', hp, -, -, hb1, hb2, -⟩ := Mem.check_some hc
  exact ⟨id, a', hp, ha', hb1, by omega⟩

/-- A store of an item is a store of bytes. -/
theorem storeItem_bytes {gl fp : List (Ident × Pointer)} {p : Pointer} {m m' : Mem}
    {it : InitItem} (h : storeItem dm gl fp p m it = .ok m') :
    ∃ q bs, m.storeBytes q bs 1 = .ok m' := by
  cases it with
  | int => exact ⟨_, _, h⟩
  | addr off x delta =>
    simp only [storeItem] at h
    split at h
    · exact ⟨_, _, h⟩
    · cases h

/-- A store keeps each allocation where it is. -/
theorem storeBytes_base {m m' : Mem} {q : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes q bs al = .ok m') {id : AllocId} {a : Allocation}
    (ha : m'.allocs[id]? = some a) : ∃ a0, m.allocs[id]? = some a0 ∧ a0.base = a.base := by
  obtain ⟨id', off, a', -, ha', -, rfl⟩ := storeBytes_ok h
  by_cases e : id' = id
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1] at ha
    cases ha
    exact ⟨a', ha', rfl⟩
  · rw [List.getElem?_set_ne e] at ha
    exact ⟨a, ha, rfl⟩

/-- What a memory keeps of the object at `p` while its items are stored:
its allocation starts at `p` (§6.2.4p2: an object has a constant address). -/
def BaseAt (p : Pointer) (m : Mem) : Prop :=
  ∀ id a, p.prov = .alloc id → m.allocs[id]? = some a → a.base = p.addr

/-- A store keeps the object where it is. -/
theorem BaseAt.store {p q : Pointer} {m m' : Mem} {bs : List MemByte} {al : Nat}
    (hb : BaseAt p m) (h : m.storeBytes q bs al = .ok m') : BaseAt p m' := by
  intro id a hp ha
  obtain ⟨a0, ha0, e⟩ := storeBytes_base h ha
  rw [← e]
  exact hb id a0 hp ha0

/-- The size of a type, as the surface semantics and the elaborator have it. -/
theorem szOf_elim (E : TypeEnv) (t : CType) :
    szOf dm E t = (sizeAlign dm E t).elim 0 (·.1) := by
  unfold szOf
  cases sizeAlign dm E t <;> rfl

open safecc.C.Interp in
/-- **A leaf of a constant initializer.** A scalar object of type `t` at
`q` is initialized as `lstore` does (§6.7.9p11, §6.5.16.1p2) with the
value of a core expression `val` (`elab_leaf`) that folds to the constant
`c` (§6.6, §6.7.9p4); the start-up stores the item `it` of the constant
(`storeItem`): the same bytes, at the same place. -/
theorem store_leaf (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : NoHelper ctx)
    {val : Expr} {r2 : Mem → Except Err (SV × Mem × BFoot)} {t : CType} (hsc : scalarTy t = true)
    {env : C.Env}
    (hQ : QR dm ctx env val t (qmap r2 fun _ w => .ok (storeV dm t w)))
    {static : Ident → Bool} (hse : ∀ y, static y = true → env.lookup y = none) {c : CVal} (hcv : Elab.constVal dm σ.tags static val = some c)
    (hte : TExt σ.tags ctx.tenv)
    {l : Leaf} {it : InitItem} (hlt : l.ty = t) (hit : leafItem dm l c = some it)
    {m m' : Mem} {p q : Pointer} (hm : Small dm ctx m) (hx : NoExposed m)
    (hqp : q.prov = p.prov)
    (hqa : (∃ id a, q.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base ≤ q.addr ∧
      q.addr ≤ a.base + a.size) →
      q.addr = p.addr + l.off)
    {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hr1 : ∀ x, r1 m = .ok x → x.1.toPtr = q ∧ x.2.1 = m)
    (hl : lstore dm σ m t r1 r2 = .ok m') :
    storeItem dm ctx.globals ctx.funPtrs p m it = .ok m' := by
  obtain ⟨pv, m1, f1, w, m2, f2, e1, e2, e3⟩ := lstore_ok hl
  obtain ⟨hpv, hm1⟩ := hr1 _ e1
  simp only at hpv hm1
  rw [hm1] at e2
  obtain ⟨hfit, -, N, hN⟩ := hQ m hm _ _ _ (qmap_of e2 rfl)
  obtain ⟨hm2, hci, hce⟩ := (const_ok hc hte hsz hse hgf hfp N).1 _ _ _ _ _
    hcv (hN N (Nat.le_refl _))
  subst hm2
  have hqe : ({ p with addr := p.addr + l.off } : Pointer) = q := by
    have hqa' := hqa (by rw [← hpv]; exact pstore_base hsc e3)
    obtain ⟨qp, qa⟩ := q
    simp only at hqp hqa'
    subst hqp hqa'
    rfl
  cases t with
  | int k =>
    -- a constant carries no byte
    obtain ⟨z, hz⟩ : ∃ z, storeV dm (.int k) w = .int z := by
      cases w with
      | byte z tg =>
        exfalso
        cases c with
        | int k' x => simp [CValIs, toVal, storeV, SV.conv] at hci
        | addr b d => cases b <;> simp [CValIs, toVal, storeV, SV.conv] at hci
        | quad _ => simp [leafItem] at hit
      | _ => exact ⟨_, rfl⟩
    rw [hz] at hci hce e3
    cases c with
    | int k' x =>
      simp only [CValIs, toVal, SV.toInt_int, Value.int.injEq] at hci
      obtain ⟨rfl, rfl⟩ := hci
      simp only [leafItem, hlt, Option.some.injEq] at hit
      subst hit
      rw [hpv] at e3
      simp only [storeItem, hqe]
      exact storeBytes_one e3
    | addr b d => cases b <;> simp [CValIs, toVal] at hci
    | quad _ => simp [leafItem] at hit
  | pointer qq u =>
    simp only [toVal, storeV] at hci hce
    simp only [pstore, storeV, hpv] at e3
    cases c with
    | int k' x => simp [CValIs] at hci
    | addr b d =>
      cases b with
      | some y =>
        simp only [leafItem, hlt] at hit
        by_cases hd : d < 0
        · simp [hd] at hit
        simp only [hd, ↓reduceIte, Option.some.injEq] at hit
        subst hit
        have ⟨p0, _, hl0, _⟩ := hci
        have henc := CValIs.encodePtr_some hci hl0 (by omega)
        rw [hc] at henc
        simp only [storeItem, hl0, hqe]
        rw [← henc]
        exact storeBytes_one e3
      | none =>
        simp only [leafItem, hlt, Option.some.injEq] at hit
        subst hit
        have hpr : w.toPtr.prov = .empty := by
          cases hpr : w.toPtr.prov with
          | empty => rfl
          | alloc id =>
            obtain ⟨a, ha', hex⟩ := hce id hpr
            rw [hx id a ha'] at hex
            cases hex
        have henc := CValIs.encodePtr_none hci hpr dm
        rw [hszp] at henc
        simp only [storeItem, hqe]
        rw [hszp, ← henc]
        exact storeBytes_one e3
    | quad _ => simp [leafItem] at hit
  | float k =>
    obtain ⟨b, hb, hlt'⟩ := hfit.flt
    simp only [storeV] at hb
    subst hb
    obtain ⟨c1, c2⟩ := convert_enc hs hlt'
    cases c with
    | int k' x =>
      simp only [leafItem, hlt, Option.some.injEq] at hit
      subst hit
      cases k with
      | longDouble => simp [CValIs, toVal, storeV, fltVal] at hci
      | float =>
        simp only [CValIs, toVal, storeV, SV.toBits, fltVal, Value.int.injEq] at hci
        obtain ⟨rfl, rfl⟩ := hci
        simp only [pstore, storeV, hpv, SV.toBits, fltSize] at e3
        simp only [storeItem, hqe, c1 rfl, DataModel.sizeOf, hs.i32]
        exact storeBytes_one e3
      | double =>
        simp only [CValIs, toVal, storeV, SV.toBits, fltVal, Value.int.injEq] at hci
        obtain ⟨rfl, rfl⟩ := hci
        simp only [pstore, storeV, hpv, SV.toBits, fltSize] at e3
        simp only [storeItem, hqe, c2 rfl, DataModel.sizeOf, hs.i64]
        exact storeBytes_one e3
    | addr b d =>
      cases b <;> simp [leafItem, hlt] at hit
    | quad _ => simp [leafItem] at hit
  | _ => simp [scalarTy] at hsc

/-- Writing two runs of bytes one after the other. -/
theorem writeAt_two {l as bs : List MemByte} {o : Nat} (h : o + as.length ≤ l.length) :
    Mem.writeAt (Mem.writeAt l o as) (o + as.length) bs = Mem.writeAt l o (as ++ bs) := by
  have h1 : (l.take o ++ as).length = o + as.length := by simp; omega
  unfold Mem.writeAt
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (Nat.le_of_eq h1),
    List.drop_append, List.drop_eq_nil_of_le (by omega), h1, List.drop_drop, List.length_append]
  simp only [List.nil_append, List.append_assoc]
  congr 4
  omega

/-- A store of bytes is a store of the first of them, then one of the others. -/
theorem storeBytes_split {m m2 : Mem} (hw : ∀ a ∈ m.allocs, a.bytes.length = a.size) {p : Pointer}
    {as bs : List MemByte} (h : m.storeBytes p (as ++ bs) 1 = .ok m2) :
    ∃ m1, m.storeBytes p as 1 = .ok m1 ∧ m1.storeBytes { p with addr := p.addr + as.length } bs 1 = .ok m2 := by
  obtain ⟨id, off, a, hc, ha, hro, rfl⟩ := storeBytes_ok h
  obtain ⟨a', ha', hp, hl, hk, hb1, hb2, -, hoff⟩ := Mem.check_some hc
  rw [ha] at ha'
  cases ha'
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.mp ha).1
  have hlen := hw a (List.mem_of_getElem? ha)
  rw [List.length_append] at hb2
  have n1 : ¬ p.addr < a.base := by omega
  have n2 : ¬ a.base + a.size < p.addr + as.length := by omega
  have n3 : ¬ p.addr + as.length < a.base := by omega
  have n4 : ¬ a.base + a.size < p.addr + as.length + bs.length := by omega
  have hc1 : m.check p as.length 1 = .ok (id, off) := by
    simp [Mem.check, hp, hid, hl, hk, n1, n2, hoff, List.getElem?_eq_getElem hid ▸ ha, Nat.mod_one]
  refine ⟨{ m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off as } }, by
    simp [Mem.storeBytes, hc1, bind, Except.bind, ha, hro], ?_⟩
  have ha2 : (m.allocs.set id { a with bytes := Mem.writeAt a.bytes off as })[id]? =
      some { a with bytes := Mem.writeAt a.bytes off as } := List.getElem?_set_self hid
  have hc2 : ({ m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off as } } : Mem).check
      { p with addr := p.addr + as.length } bs.length 1 = .ok (id, off + as.length) := by
    have e : p.addr + as.length - a.base = off + as.length := by omega
    simp only [Mem.check, hp]
    rw [ha2]
    simp only [hl, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, n3, n4,
      or_self, Nat.mod_one, ne_eq, not_true_eq_false, and_false, e]
  unfold Mem.storeBytes
  rw [hc2]
  simp only [bind, Except.bind, ha2]
  rw [if_neg (by rw [hro]; decide)]
  simp only [List.set_set, writeAt_two (show off + as.length ≤ a.bytes.length by omega)]

/-- The bytes of a `long double` are those of its two halves, the low one first
(§6.2.6.1p4). -/
theorem encodeInt_ld {b : Nat} (hb : b < 2 ^ 128) : Mem.encodeInt 16 b =
    Mem.encodeInt 8 ((b % 2 ^ 64 : Nat) : Int) ++ Mem.encodeInt 8 ((b / 2 ^ 64 : Nat) : Int) := by
  have add : ∀ (a c v : Nat), Mem.leBytes (a + c) v = Mem.leBytes a v ++ Mem.leBytes c (v / 256 ^ a) := by
    intro a c
    induction a with
    | zero => intro v; simp [Mem.leBytes]
    | succ a ih =>
      intro v
      rw [show a + 1 + c = a + c + 1 by omega]
      simp only [Mem.leBytes, ih, List.cons_append]
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
  have low : ∀ (a v : Nat), Mem.leBytes a (v % 256 ^ a) = Mem.leBytes a v := by
    intro a
    induction a with
    | zero => intro v; rfl
    | succ a ih =>
      intro v
      simp only [Mem.leBytes]
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ a) 256, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]
  have h1 : ((b : Int) % 2 ^ (8 * 16)).toNat = b := by omega
  have h2 : (((b % 2 ^ 64 : Nat) : Int) % 2 ^ (8 * 8)).toNat = b % 256 ^ 8 := by omega
  have h3 : (((b / 2 ^ 64 : Nat) : Int) % 2 ^ (8 * 8)).toNat = b / 256 ^ 8 := by omega
  have h4 := add 8 8 b
  unfold Mem.encodeInt
  rw [h1, h2, h3, low 8 b, ← List.map_append, ← h4]

/-- **The items of a constant** (`cstItems`): the start-up stores the bytes that
the initialization by a value of its type does (`pstore`, §6.7.9p11). -/
theorem store_cst (hs : PSane dm) {gl fp : List (Ident × Pointer)} {c : CstV} (hok : c.ok dm) {m m' : Mem}
    (hw : ∀ a ∈ m.allocs, a.bytes.length = a.size) {p : Pointer} {off : Nat}
    (h : pstore dm σ m c.ty { p with addr := p.addr + off } c.sv = .ok m') :
    storeItems dm gl fp p (cstItems off c) m = .ok m' := by
  cases c with
  | int k x =>
    have h : m.storeBytes { p with addr := p.addr + off } (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)) (dm.sizeOf k) =
      .ok m' := h
    simp only [cstItems, storeItems, storeItem, storeBytes_one h]
  | flt k b =>
    obtain ⟨c1, c2⟩ := convert_enc hs (show b < 2 ^ (8 * fltSize k) from hok)
    cases k with
    | float =>
      have h : m.storeBytes { p with addr := p.addr + off } (Mem.encodeInt 4 b) 4 = .ok m' := h
      simp only [cstItems, storeItems, storeItem, c1 rfl, DataModel.sizeOf, hs.i32, storeBytes_one h]
    | double =>
      have h : m.storeBytes { p with addr := p.addr + off } (Mem.encodeInt 8 b) 8 = .ok m' := h
      simp only [cstItems, storeItems, storeItem, c2 rfl, DataModel.sizeOf, hs.i64, storeBytes_one h]
    | longDouble =>
      have hb : b < 2 ^ 128 := hok
      have h : m.storeBytes { p with addr := p.addr + off } (Mem.encodeInt 16 b) 16 = .ok m' := h
      rw [encodeInt_ld hb] at h
      obtain ⟨m1, h1, h2⟩ := storeBytes_split hw (storeBytes_one h)
      have hl : (Mem.encodeInt 8 ((b % 2 ^ 64 : Nat) : Int)).length = 8 := by
        simp [Mem.encodeInt, Mem.leBytes_length]
      rw [hl] at h2
      have e : ∀ {n : Nat}, n < 2 ^ 64 → dm.convert .ullong (n : Int) = n := fun {n} hn =>
        (convert_enc (dm := dm) (k := .double) (b := n) hs hn).2 rfl
      have h2' : m1.storeBytes { p with addr := p.addr + (off + 8) } (Mem.encodeInt 8 ((b / 2 ^ 64 : Nat) : Int)) 1 =
        .ok m' := by rw [← Nat.add_assoc]; exact h2
      simp only [cstItems, storeItems, storeItem, e (show b % 2 ^ 64 < 2 ^ 64 from Nat.mod_lt _ (by decide)),
        e (show b / 2 ^ 64 < 2 ^ 64 by omega), DataModel.sizeOf, hs.i64, h1, h2']

theorem storeItems_append {gl fp : List (Ident × Pointer)} {p : Pointer} : ∀ {a b : List InitItem} {m m1 : Mem},
    storeItems dm gl fp p a m = .ok m1 → storeItems dm gl fp p (a ++ b) m = storeItems dm gl fp p b m1
  | [], b, m, m1, h => by cases h; rfl
  | i :: a, b, m, m1, h => by
    simp only [storeItems, List.cons_append] at h ⊢
    split at h
    · rename_i m2 h2
      exact storeItems_append h
    · cases h

/-- The store of a leaf whose expression is built from constants, in the
object at `p` (`trCst_run`). -/
theorem store_trCst (hs : PSane dm) {σ' : PEnv} {gl fp : List (Ident × Pointer)} {t : CType} {e : Ast.Expr} {c' : CstV}
    (h : trCst dm σ.ecs t e = some c') {m m' : Mem} (hw : ∀ a ∈ m.allocs, a.bytes.length = a.size) {p q : Pointer} {off : Nat}
    (hsc : scalarTy t = true) (hqp : q.prov = p.prov)
    (hqa : (∃ id a, q.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base ≤ q.addr ∧
      q.addr ≤ a.base + a.size) → q.addr = p.addr + off)
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (hr1 : ∀ x, r1 m = .ok x → x.1.toPtr = q ∧ x.2.1 = m)
    (hr2 : r2 m = ptrConvRun dm ((σ.trAt dm t e).fpAt dm e) t (qty dm σ e)
      (fun m => qval dm (σ.trAt dm t e) m e) m)
    (hl : lstore dm σ' m t r1 r2 = .ok m') :
    storeItems dm gl fp p (cstItems off c') m = .ok m' := by
  obtain ⟨c, hc, hcv⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨pv, m1, f1, w, m2, f2, e1, e2, e3⟩ := lstore_ok hl
  obtain ⟨hpv, hm1⟩ := hr1 _ e1
  simp only at hpv hm1
  rw [hm1, hr2, trCst_run hs σ hc hcv m] at e2
  simp only [Except.ok.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl, -⟩ := e2
  have hok := (fcValG_run (σ := σ.atStart) hs (CstAt.atStart σ) e hc).2.1
  obtain ⟨hty, hok', hint⟩ := conv_ty hs hok hcv
  have hqe : ({ p with addr := p.addr + off } : Pointer) = q := by
    have hqa' := hqa (by rw [← hpv]; exact pstore_base hsc e3)
    obtain ⟨qp, qa⟩ := q
    simp only at hqp hqa'
    subst hqp hqa'
    rfl
  refine store_cst (σ := σ') hs hok' hw ?_
  rw [hqe, hty, ← hpv]
  have : storeV dm t (if fltConv t c.ty = true then c'.sv else c.sv) = c'.sv := by
    cases hf : fltConv t c.ty with
    | false =>
      obtain ⟨k, k0, x, rfl, rfl, rfl⟩ := hint hf
      rfl
    | true =>
      simp only [↓reduceIte]
      cases c' with
      | flt k b => subst hty; rfl
      | int k x =>
        subst hty
        show SV.int (dm.convert k x) = .int x
        rw [inRange_convert hs hok']
  rw [← this]
  exact e3

/-! ## Where the steps of a list lead -/

/-- A property of the subobjects of an object that each step to a
subobject keeps (`lsub`) holds of each leaf of an initializer of it. -/
theorem mem_lmark {t : CType} {off j : Nat} {path : List LStep} {l : LLeaf}
    (h : l ∈ lmark t off path j) : l.off = off ∧ l.path = path := by
  unfold lmark at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, rfl⟩
  · cases h

theorem lobj_inv {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} (I : Nat → List LStep → Prop)
    (hI : ∀ t off path i r, lfsub dm E B t off path i = some r → I off path → I r.1 r.2.2.1) :
    ∀ n : Nat,
    (∀ t off path i ls, I off path → lobj dm ec E B ok n t off path i = some ls →
      ∀ l ∈ ls, I l.off l.path) ∧
    (∀ t off path items b f r, I off path → llist dm ec E B ok n t off path items b f = some r →
      ∀ l ∈ r.1, I l.off l.path) ∧
    (∀ t off path items b f idx count r, I off path →
      litems dm ec E B ok n t off path items b f idx count = some r → ∀ l ∈ r.1, I l.off l.path)
  | 0 => ⟨fun _ _ _ _ _ _ h => by simp [lobj] at h, fun _ _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lobj_inv I hI n
    refine ⟨fun t off path i ls hi h => ?_, fun t off path items b f r hi h => ?_,
      fun t off path items b f idx count r hi h => ?_⟩
    · rcases hso : lstrOf t i with _ | ⟨k, len, x, k', vs⟩
      case some =>
        -- the characters of a string literal (§6.7.9p14)
        obtain ⟨rfl, -, -⟩ := lstrOf_some hso
        simp only [lobj, hso] at h
        split at h
        · simp only [lchars] at h
          split at h
          · cases h
          simp only [Option.some.injEq] at h
          subst h
          intro l hl
          obtain ⟨⟨j, v⟩, -, rfl⟩ := List.mem_map.1 hl
          exact hI (.array (.int k) len) off path j _ rfl hi
        · cases h
      cases i with
      | expr x =>
        obtain ⟨rfl, -, -⟩ := lobj_expr hso h
        intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hi
      | list items b2 =>
        have hA : ∀ (hl : llist dm ec E B ok n t off path items true true = some (ls, [])), ∀ l ∈ ls,
            I l.off l.path := fun hl => ihL _ _ _ _ _ _ _ hi hl
        cases t
        case array | composite =>
          simp only [lobj, hso] at h
          split at h
          · cases h
          · split at h
            · rename_i heq; cases h; exact hA heq
            · cases h
        all_goals
          rcases items with _ | ⟨⟨_ | ⟨d, ds⟩, i'⟩, _ | ⟨it2, rest⟩⟩ <;> simp only [lobj, hso] at h <;>
            first | cases h | exact ihO _ _ _ _ _ hi h
    · simp only [llist] at h
      split at h
      · exact ihI _ _ _ _ _ _ _ _ _ hi h
      · cases h
    · cases items with
      | nil =>
        simp only [litems, Option.some.injEq] at h; subst h; simp
      | cons it rest =>
        obtain ⟨desig, i⟩ := it
        simp only [litems] at h
        split at h
        · cases h; simp
        split at h
        · cases h
        rename_i idx' d' _
        split at h
        · split at h
          · cases h
          · cases h; simp
        split at h
        · cases h
        rename_i soff sty spath bf jj hsub
        have hi' := hI _ _ _ _ _ hsub hi
        split at h
        · split at h
          · rename_i ls r1 h1
            obtain ⟨⟨ls2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
            subst he
            intro l hl
            rcases List.mem_append.1 hl with hl | hl
            · rcases List.mem_append.1 hl with hl | hl
              · obtain ⟨e1, e2⟩ := mem_lmark hl; rw [e1, e2]; exact hi
              · obtain ⟨l', hl', e1, e2, -⟩ := mem_lbits hl
                rw [e1, e2]; exact ihL _ _ _ _ _ _ _ hi' h1 l' hl'
            · exact ihI _ _ _ _ _ _ _ _ _ hi h2 l hl
          · cases h
        · split at h
          · split at h
            · rename_i ls r1 h1
              split at h
              · cases h
              obtain ⟨⟨ls2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
              subst he
              intro l hl
              rcases List.mem_append.1 hl with hl | hl
              · rcases List.mem_append.1 hl with hl | hl
                · obtain ⟨e1, e2⟩ := mem_lmark hl; rw [e1, e2]; exact hi
                · obtain ⟨l', hl', e1, e2, -⟩ := mem_lbits hl
                  rw [e1, e2]; exact ihL _ _ _ _ _ _ _ hi' h1 l' hl'
              · exact ihI _ _ _ _ _ _ _ _ _ hi h2 l hl
            · cases h
          · split at h
            · rename_i ls h1
              obtain ⟨⟨ls2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
              subst he
              intro l hl
              rcases List.mem_append.1 hl with hl | hl
              · rcases List.mem_append.1 hl with hl | hl
                · obtain ⟨e1, e2⟩ := mem_lmark hl; rw [e1, e2]; exact hi
                · obtain ⟨l', hl', e1, e2, -⟩ := mem_lbits hl
                  rw [e1, e2]; exact ihO _ _ _ _ _ hi' h1 l' hl'
              · exact ihI _ _ _ _ _ _ _ _ _ hi h2 l hl
            · cases h

/-- The offset that the steps `path` lead to from the start of an object:
`i` elements of type `t` (§6.5.2.1p2, §6.5.6p8) or the offset of a
member (§6.7.2.1p15). -/
def poff (E : TypeEnv) : List LStep → Nat
  | [] => 0
  | .elem t i :: ps => i * szOf dm E t + poff E ps
  | .mem o :: ps => o + poff E ps

theorem poff_append (E : TypeEnv) : ∀ (p q : List LStep), poff (dm := dm) E (p ++ q) = poff (dm := dm) E p + poff (dm := dm) E q
  | [], q => by simp [poff]
  | .elem t i :: ps, q => by simp only [List.cons_append, poff, poff_append E ps q]; omega
  | .mem o :: ps, q => by simp only [List.cons_append, poff, poff_append E ps q]; omega

theorem lfsub_poff {E : TypeEnv} {B : LBits} {t : CType} {off : Nat} {path : List LStep} {i : Nat}
    {r : Nat × CType × List LStep × Option (Nat × Nat) × Nat} (h : lfsub dm E B t off path i = some r)
    (hp : off = poff (dm := dm) E path) : r.1 = poff (dm := dm) E r.2.2.1 := by
  unfold lfsub at h
  split at h
  · cases h; simp only [poff_append, poff, hp]; omega
  · split at h
    · split at h
      · cases h; simp only [poff_append, poff, hp]; omega
      · split at h
        · cases h; simp only [poff_append, poff, hp]; omega
        · cases h
      · cases h
    · cases h
  · cases h

theorem lsub_poff {E : TypeEnv} {t : CType} {off : Nat} {path : List LStep} {i : Nat}
    {r : Nat × CType × List LStep} (h : lsub dm E t off path i = some r)
    (hp : off = poff (dm := dm) E path) : r.1 = poff (dm := dm) E r.2.2 := by
  unfold lsub at h
  split at h
  · cases h; simp only [poff_append, poff, hp]; omega
  · split at h
    · split at h
      · cases h; simp only [poff_append, poff, hp]; omega
      · cases h
    · cases h
  · cases h

/-- Each leaf of a list is at the offset its steps lead to. -/
theorem lobj_poff {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {n : Nat} {t : CType}
    {i : Ast.Init} {ls : List LLeaf} (h : lobj dm ec E B ok n t 0 [] i = some ls) :
    ∀ l ∈ ls, l.off = poff (dm := dm) E l.path :=
  (lobj_inv (fun o p => o = poff (dm := dm) E p) (fun _ _ _ _ _ h hp => lfsub_poff h hp) n).1
    t 0 [] i ls rfl h

/-- The scalars of an object of the fragment are integers and pointers. -/
theorem lscalars_scalar {E : TypeEnv} {pk : Nat → CType → Nat} :
    ∀ (n N : Nat) (t : CType) (off : Nat) (path : List LStep),
    laggOk dm E N t = true → ∀ z ∈ lscalars dm E pk n t off path, scalarTy z.2.1 = true
  | 0, _, _, _, _, _ => by simp [lscalars]
  | n + 1, N, t, off, path, ha => by
    have hsub : ∀ i, ∀ z ∈ (match lsub dm E t off path i with
        | some (o, t', p') => lscalars dm E pk n t' o p'
        | none => []), scalarTy z.2.1 = true := by
      intro i z hz
      split at hz
      · rename_i o t' p' hs
        cases N with
        | zero => simp [laggOk] at ha
        | succ N =>
          refine lscalars_scalar n N t' o p' ?_ z hz
          unfold lsub at hs
          split at hs
          · cases hs
            simp only [laggOk, Bool.and_eq_true] at ha
            exact ha.2
          · split at hs
            · rename_i ci hci
              split at hs
              · rename_i m o' hm _
                cases hs
                exact (laggOk_mem ha hci).2 _ (List.mem_of_getElem? hm)
              · cases hs
            · cases hs
          · cases hs
      · cases hz
    simp only [lscalars] at ⊢
    intro z hz
    split at hz
    · exact hsub _ z hz
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.1 hz; exact hsub i z hz
    · split at hz
      · obtain ⟨i, -, hz⟩ := List.mem_flatMap.1 hz; exact hsub i z hz
      · cases hz
    · simp only [List.mem_singleton] at hz
      subst hz
      cases N with
      | zero => simp [laggOk] at ha
      | succ N =>
        cases t <;> simp_all [laggOk, scalarTy]

theorem lstep_elem {r : Mem → Except Err (SV × Mem × BFoot)} {t : CType} {i : Nat} {m : Mem}
    {x : SV × Mem × BFoot} (h : lstep dm σ r (.elem t i) m = .ok x) :
    ∃ y, r m = .ok y ∧ x.2.1 = y.2.1 ∧
      x.1.toPtr = { y.1.toPtr with addr := y.1.toPtr.addr + i * szOf dm σ.tags t } := by
  simp only [lstep, qbin, bind, Except.bind] at h
  rcases hr : r m with _ | ⟨v1, m1, f1⟩ <;> simp only [hr] at h
  · cases h
  refine ⟨_, rfl, ?_⟩
  split at h
  · cases h
  simp only [SV.toInt_int, padd] at h
  cases hpa : m1.ptrAdd v1.toPtr (i : Int) (szOf dm σ.tags t) with
  | error u => simp [hpa, lift, Except.mapError, Functor.map, Except.map] at h
  | ok q =>
    simp only [hpa, lift, Except.mapError, Functor.map, Except.map, pure, Except.pure,
      Except.ok.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    unfold Mem.ptrAdd at hpa
    simp only [bind, Except.bind] at hpa
    split at hpa
    · cases hpa
    · rename_i v _
      obtain ⟨_, a⟩ := v
      dsimp only at hpa
      split at hpa
      · cases hpa
      split at hpa
      · cases hpa
      simp only [pure, Except.pure, Except.ok.injEq] at hpa
      subst hpa
      simp only [SV.toPtr, Pointer.mk.injEq, true_and]
      omega

theorem lstep_mem {r : Mem → Except Err (SV × Mem × BFoot)} {o : Nat} {m : Mem}
    {x : SV × Mem × BFoot} (h : lstep dm σ r (.mem o) m = .ok x) :
    ∃ y, r m = .ok y ∧ x.2.1 = y.2.1 ∧
      x.1.toPtr = { y.1.toPtr with addr := (y.1.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) } := by
  simp only [lstep, qmap, bind, Except.bind] at h
  rcases hr : r m with _ | ⟨v1, m1, f1⟩ <;> simp only [hr] at h
  · cases h
  simp only [lift, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨_, rfl, rfl, rfl⟩

/-- The subobject that `path` leads to from the object at `p`
(`lat`): finding it changes no memory, and it is in the same object, at
the offset of `path` (`poff`), modulo the size of the address space
(§6.5.2.1p2, §6.5.2.3p3, §6.5.6p8). -/
theorem lat_ok {p : Pointer} : ∀ (path : List LStep) (r : Mem → Except Err (SV × Mem × BFoot))
    (o0 : Nat), (∀ m x, r m = .ok x → x.2.1 = m ∧ x.1.toPtr.prov = p.prov ∧
      x.1.toPtr.addr % 2 ^ (8 * dm.sizeofPointer) = (p.addr + o0) % 2 ^ (8 * dm.sizeofPointer)) →
    ∀ m x, path.foldl (lstep dm σ) r m = .ok x → x.2.1 = m ∧ x.1.toPtr.prov = p.prov ∧
      x.1.toPtr.addr % 2 ^ (8 * dm.sizeofPointer) =
        (p.addr + o0 + poff (dm := dm) σ.tags path) % 2 ^ (8 * dm.sizeofPointer)
  | [], r, o0, hr, m, x, h => by simpa [poff] using hr m x h
  | .elem t i :: ps, r, o0, hr, m, x, h => by
    have := lat_ok ps _ (o0 + i * szOf dm σ.tags t) (fun m x h => by
      obtain ⟨y, hy, e1, e2⟩ := lstep_elem h
      obtain ⟨f1, f2, f3⟩ := hr m y hy
      refine ⟨e1.trans f1, by rw [e2]; exact f2, ?_⟩
      rw [e2]
      simp only
      rw [Nat.add_mod, f3, ← Nat.add_mod, Nat.add_assoc]) m x h
    simpa only [poff, Nat.add_assoc] using this
  | .mem o :: ps, r, o0, hr, m, x, h => by
    have := lat_ok ps _ (o0 + o) (fun m x h => by
      obtain ⟨y, hy, e1, e2⟩ := lstep_mem h
      obtain ⟨f1, f2, f3⟩ := hr m y hy
      refine ⟨e1.trans f1, by rw [e2]; exact f2, ?_⟩
      rw [e2]
      simp only [Nat.mod_mod]
      rw [Nat.add_mod, f3, ← Nat.add_mod, Nat.add_assoc]) m x h
    simpa only [poff, Nat.add_assoc] using this

/-- The values of `ptrdiff_t` that are not negative are addresses. -/
theorem maxValue_pd_lt (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer) :
    dm.maxValue (pdKind dm) < (2 : Int) ^ (8 * dm.sizeofPointer) := by
  have hk : pdKind dm = .int ∨ pdKind dm = .long ∨ pdKind dm = .llong := by
    simp only [pdKind, ptrKind, kindOfSize]
    rcases hf : List.find? (fun k => dm.sizeOf k == dm.sizeofPointer)
      [IntKind.int, IntKind.long, IntKind.llong] with _ | k
    · simp
    · have := List.mem_of_find?_eq_some hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      simpa using this
  have e : ∀ n : Nat, (2 : Int) ^ (n - 1) - 1 < 2 ^ n := by
    intro n
    have : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : ((2 ^ (n - 1) : Nat) : Int) ≤ ((2 ^ n : Nat) : Int) := by exact_mod_cast this
    push_cast at h2
    omega
  simp only [sizeKind, show ptrKind dm = pdKind dm from rfl] at hszp
  rcases hk with hk | hk | hk <;> rw [hk] at hszp ⊢ <;>
    simp only [IntKind.toUnsigned, DataModel.sizeOf] at hszp <;>
    simp only [DataModel.maxValue, DataModel.isSigned, DataModel.width, DataModel.sizeOf,
      DataModel.charBit, hszp, ↓reduceIte] <;> exact e _

theorem mod_cancel {a d o M : Nat} (h : (a + d) % M = (a + o) % M) (hd : d < M) (ho : o < M) :
    d = o := by
  rcases Nat.lt_trichotomy d o with hlt | rfl | hlt
  · have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [show a + o - (a + d) = o - d by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rfl
  · have := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show a + d - (a + o) = d - o by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- The address of a scalar of the object at `p` that the steps to it
lead to: in the allocation of the object, at its offset. -/
theorem addr_at (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer) {p q : Pointer} {m : Mem}
    {off : Nat} (hm : Small dm ctx m) (hb : BaseAt p m) (hqp : q.prov = p.prov)
    (hmod : q.addr % 2 ^ (8 * dm.sizeofPointer) = (p.addr + off) % 2 ^ (8 * dm.sizeofPointer))
    (hoff : off < 2 ^ (8 * dm.sizeofPointer))
    (h : ∃ id a, q.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base ≤ q.addr ∧
      q.addr ≤ a.base + a.size) : q.addr = p.addr + off := by
  obtain ⟨id, a, hq, ha, h1, h2⟩ := h
  have hbase := hb id a (by rw [← hqp]; exact hq) ha
  have hsz : (a.size : Int) ≤ dm.maxValue (pdKind dm) := hm.1 a (List.mem_of_getElem? ha)
  have hlt := maxValue_pd_lt hszp
  have hsz' : a.size < 2 ^ (8 * dm.sizeofPointer) := by
    have : (a.size : Int) < ((2 ^ (8 * dm.sizeofPointer) : Nat) : Int) := by push_cast; omega
    exact_mod_cast this
  have e : q.addr = p.addr + (q.addr - p.addr) := by omega
  rw [e] at hmod ⊢
  rw [mod_cancel hmod (by omega) hoff]

/-- The bytes of the bit-fields (`lruns`) are scalars. -/
theorem lruns_scalar {E : TypeEnv} : ∀ (n : Nat) (t : CType) (off : Nat) (path : List LStep),
    ∀ z ∈ lruns dm E n t off path, scalarTy z.2.1 = true
  | 0, _, _, _ => by simp [lruns]
  | n + 1, t, off, path => by
    intro z hz
    cases t with
    | array e len =>
      simp only [lruns] at hz
      obtain ⟨i, -, hz⟩ := List.mem_flatMap.1 hz
      exact lruns_scalar n _ _ _ z hz
    | composite k tag =>
      simp only [lruns] at hz
      rcases hf : E.find? k tag with _ | ci <;> simp only [hf] at hz
      · cases hz
      obtain ⟨m, -, hz⟩ := List.mem_flatMap.1 hz
      rcases ho : memberOffset? E k tag m.name with _ | ⟨o, _⟩ <;> simp only [ho] at hz
      · cases hz
      generalize m.ty = T at hz
      rcases hr : Elab.isRunMember m.name <;> simp only [hr] at hz
      · exact lruns_scalar n _ _ _ z hz
      · cases T
        case array =>
          simp only at hz
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; rfl
        all_goals exact lruns_scalar n _ _ _ z hz
    | _ => simp [lruns] at hz

/-- The zeros of the scalars a list leaves out (`lzeros`) change nothing
in an object whose bytes are zero (§6.7.9p10, p21). -/
theorem lzeros_same (hst : ∀ o m, σ.fst o m = some []) {p : Pointer} {m : Mem} {id : AllocId} {a : Allocation}
    (hp : p.prov = .alloc id) (ha : m.allocs[id]? = some a)
    (hz : a.bytes = List.replicate a.size (.byte 0 .empty)) :
    ∀ (zs : List (Nat × CType × List LStep)) (m1 : Mem), (∀ z ∈ zs, scalarTy z.2.1 = true) →
    lzeros dm σ p zs m = .ok m1 → m1 = m
  | [], m1, _, h => by simp only [lzeros, Except.ok.injEq] at h; exact h.symm
  | (o, t, path) :: zs, m1, hsc, h => by
    simp only [lzeros] at h
    obtain ⟨m2, e2, h2⟩ := bind_ok.1 h
    have := lstore_zero (hsc _ (List.mem_cons_self ..)) (fun x hx => by
        obtain ⟨f1, f2, -⟩ := lat_ok (σ := σ) (p := p) path _ 0
          (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m x hx
        exact ⟨f1, by rw [f2]; exact hp⟩) ha hz hst e2
    rw [this] at h2
    exact lzeros_same hst hp ha hz zs m1 (fun z hz => hsc z (List.mem_cons_of_mem _ hz)) h2

/-- The start-up's stores expose no address. -/
theorem _root_.safecc.Front.Sem.NoExposed.storeItems {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ {its : List InitItem} {m m' : Mem}, NoExposed m →
    storeItems dm gl fp p its m = .ok m' → NoExposed m'
  | [], m, m', hx, h => by cases h; exact hx
  | it :: its, m, m', hx, h => by
    simp only [Front.Sem.storeItems] at h
    split at h
    · rename_i m1 h1
      obtain ⟨q, bs, hq⟩ := storeItem_bytes h1
      exact NoExposed.storeItems (hx.store hq) h
    · cases h

/-- The stores of items keep the object where it is (`BaseAt.store`). -/
theorem BaseAt.storeItems {gl fp : List (Ident × Pointer)} {p0 p : Pointer} :
    ∀ {its : List InitItem} {m m' : Mem}, BaseAt p0 m → storeItems dm gl fp p its m = .ok m' → BaseAt p0 m'
  | [], m, m', hb, h => by cases h; exact hb
  | i :: is, m, m', hb, h => by
    simp only [Sem.storeItems] at h
    split at h
    · rename_i m1 h1
      obtain ⟨q, bs, hq⟩ := storeItem_bytes h1
      exact BaseAt.storeItems (hb.store hq) h
    · cases h

/-- An initializer of the fragment is classified. -/
theorem linitOk_qty {t : CType} {e : Ast.Expr} (h : linitOk dm σ t e = true) : ∃ c, qty dm σ e = some c := by
  cases hq : qty dm σ e with
  | some c => exact ⟨c, rfl⟩
  | none =>
    simp [linitOk, hq] at h

/-! ## The bytes of an object while its items are stored -/

theorem leBytes_get : ∀ (n v j : Nat), j < n →
    (Mem.leBytes n v)[j]? = some (UInt8.ofNat (v / 2 ^ (8 * j) % 256))
  | 0, _, _, h => by omega
  | n + 1, v, 0, _ => by simp [Mem.leBytes]
  | n + 1, v, j + 1, h => by
    have e : 2 ^ (8 * (j + 1)) = 256 * 2 ^ (8 * j) := by
      rw [show 8 * (j + 1) = 8 + 8 * j by omega, Nat.pow_add]
    simp only [Mem.leBytes, List.getElem?_cons_succ, leBytes_get n (v / 256) j (by omega), Nat.div_div_eq_div_mul, e]

/-- The bytes `bs` are those that the items `its`, the last first, leave in an
object whose bytes were zero (`itemByte`), but for those of an address. -/
def ItemBytes (dm : DataModel) (its : List InitItem) (bs : List MemByte) : Prop :=
  ∀ o b, o < bs.length → itemByte dm o its = some b → bs[o]? = some (.byte (UInt8.ofNat b) .empty)

theorem ItemBytes.zero (dm : DataModel) (n : Nat) : ItemBytes dm [] (List.replicate n (.byte 0 .empty)) := by
  intro o b ho h
  simp only [itemByte, Option.some.injEq] at h
  subst h
  rw [List.length_replicate] at ho
  simp [List.getElem?_replicate, ho]

/-- An integer more. -/
theorem ItemBytes.int {dm : DataModel} {its : List InitItem} {bs : List MemByte} (h : ItemBytes dm its bs)
    {off : Nat} {k : IntKind} {v : Int} (hl : off + dm.sizeOf k ≤ bs.length) :
    ItemBytes dm (.int off k v :: its) (Mem.writeAt bs off (Mem.encodeInt (dm.sizeOf k) (dm.convert k v))) := by
  have hn : (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)).length = dm.sizeOf k := by
    simp [Mem.encodeInt, Mem.leBytes_length]
  intro o b ho hb
  have hlen : (Mem.writeAt bs off (Mem.encodeInt (dm.sizeOf k) (dm.convert k v))).length = bs.length := by
    simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop, hn]; omega
  rw [hlen] at ho
  rw [writeAt_get _ _ _ _ (by rw [hn]; exact hl), hn]
  simp only [itemByte] at hb
  by_cases h1 : off ≤ o ∧ o < off + dm.sizeOf k
  · rw [ite_eq_left h1] at hb
    rw [ite_eq_right (by omega), ite_eq_left h1.2]
    cases hb
    simp only [Mem.encodeInt, List.getElem?_map, leBytes_get (dm.sizeOf k) _ (o - off) (show o - off < dm.sizeOf k by omega),
      Option.map_some]
  · rw [ite_eq_right h1] at hb
    by_cases h2 : o < off
    · rw [ite_eq_left h2]; exact h o b ho hb
    · rw [ite_eq_right h2, ite_eq_right (by omega)]; exact h o b ho hb

/-- An address more. -/
theorem ItemBytes.addr {dm : DataModel} {its : List InitItem} {bs : List MemByte} (h : ItemBytes dm its bs)
    {off : Nat} {x : Ident} {d : Nat} {q : Pointer} (hl : off + dm.sizeofPointer ≤ bs.length) :
    ItemBytes dm (.addr off x d :: its) (Mem.writeAt bs off (Mem.encodePtr dm.sizeofPointer q)) := by
  have hn : (Mem.encodePtr dm.sizeofPointer q).length = dm.sizeofPointer := by
    simp [Mem.encodePtr, Mem.leBytes_length]
  intro o b ho hb
  have hlen : (Mem.writeAt bs off (Mem.encodePtr dm.sizeofPointer q)).length = bs.length := by
    simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop, hn]; omega
  rw [hlen] at ho
  rw [writeAt_get _ _ _ _ (by rw [hn]; exact hl), hn]
  simp only [itemByte] at hb
  by_cases h1 : off ≤ o ∧ o < off + dm.sizeofPointer
  · rw [ite_eq_left h1] at hb; cases hb
  · rw [ite_eq_right h1] at hb
    by_cases h2 : o < off
    · rw [ite_eq_left h2]; exact h o b ho hb
    · rw [ite_eq_right h2, ite_eq_right (by omega)]; exact h o b ho hb


theorem itemByte_lt {dm : DataModel} {o : Nat} : ∀ {its : List InitItem} {b : Nat}, itemByte dm o its = some b → b < 256
  | [], b, h => by cases h; decide
  | .int .. :: its, b, h => by
    simp only [itemByte] at h
    split at h
    · cases h; exact Nat.mod_lt _ (by decide)
    · exact itemByte_lt h
  | .addr .. :: its, b, h => by
    simp only [itemByte] at h
    split at h
    · cases h
    · exact itemByte_lt h


/-- The object at `p`, whose bytes are those that the items `its` leave. -/
def HoldsItems (dm : DataModel) (p : Pointer) (its : List InitItem) (m : Mem) : Prop :=
  ∃ id a, p.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.bytes.length = a.size ∧ ItemBytes dm its a.bytes

/-- The bytes that hold a bit-field, stored one after the other as `lbitS` does,
are the items of the elaborator (`bitItems`). -/
theorem lbitS_items (hs : PSane dm) (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    {gl fp : List (Ident × Pointer)} {p : Pointer} {path : List LStep} {off bit w U : Nat}
    (hoff : off = poff (dm := dm) σ.tags path) :
    ∀ (n : Nat) {its its' : List InitItem} {m m' : Mem}, off + (bit / 8 + n) < 2 ^ (8 * dm.sizeofPointer) →
      Small dm ctx m → BaseAt p m → HoldsItems dm p its m →
      bitItems dm off bit w U n its = some its' → lbitS dm σ p path bit w U n m = .ok m' →
      ∃ new, its' = new.reverse ++ its ∧ storeItems dm gl fp p new m = .ok m' ∧ HoldsItems dm p its' m'
  | 0, its, its', m, m', _, _, _, hI, h1, h2 => by
    cases h1; cases h2
    exact ⟨[], rfl, rfl, hI⟩
  | n + 1, its, its', m, m', hlt, hm, hb, hI, h1, h2 => by
    simp only [bitItems, bind, Option.bind_eq_some_iff] at h1
    obtain ⟨its1, h1, old, hold, h3⟩ := h1
    cases h3
    simp only [lbitS] at h2
    obtain ⟨m1, h4, h2⟩ := bind_ok.1 h2
    obtain ⟨new, rfl, hst, hI1⟩ := lbitS_items (gl := gl) (fp := fp) hs hszp hoff n (by omega) hm hb hI h1 h4
    obtain ⟨⟨q, mq, fq⟩, hq, h2⟩ := bind_ok.1 h2
    have hm1 := storeItems_small hm hst
    have hb1 := hb.storeItems hst
    obtain ⟨pv, m2, f1, v, m3, f2, e1, e2, e3⟩ := lstore_ok h2
    rw [hq] at e1
    cases e1
    cases e2
    have hq' := hq
    unfold lat at hq'
    obtain ⟨g1, g2, g3⟩ := lat_ok (dm := dm) (σ := σ) (p := p) (path ++ [.elem (.int .uchar) (bit / 8 + n)])
      (fun m => .ok (.ptr p, m, {})) 0 (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m1 _ hq'
    simp only at g1 g2 g3
    subst g1
    have hsu : szOf dm σ.tags (.int .uchar) = 1 := by simp [szOf, sizeAlign, DataModel.sizeOf]
    rw [poff_append, Nat.add_zero] at g3
    simp only [poff, hsu, Nat.mul_one, Nat.add_zero, ← hoff] at g3
    have hqa := addr_at (off := off + (bit / 8 + n)) hszp hm1 hb1 g2 g3 (by omega) (pstore_base rfl e3)
    have hqe : q.toPtr = { p with addr := p.addr + (off + (bit / 8 + n)) } := by
      rcases hqq : q.toPtr with ⟨a, b⟩
      rw [hqq] at g2 hqa
      simp only at g2 hqa
      rw [g2, hqa]
    -- the byte as it was
    obtain ⟨id, a, hp, ha, hla, hib⟩ := hI1
    have h1u : dm.sizeOf .uchar = 1 := rfl
    have hsb : mq.storeBytes q.toPtr (Mem.encodeInt 1 (dm.convert .uchar (dm.convert .uchar
        ((bfByte bit w n U (byteAt mq q.toPtr) : Nat) : Int)))) 1 = .ok m' := e3
    have hln : ∀ x, (Mem.encodeInt 1 x).length = 1 := fun x => by simp [Mem.encodeInt, Mem.leBytes_length]
    obtain ⟨id', o', a', hc, ha', -, hm'⟩ := storeBytes_ok hsb
    rw [hln] at hc
    obtain ⟨a2, ha2, hp2, -, -, hb1', hb2', -, ho'⟩ := Mem.check_some hc
    have hid : id' = id := by
      rw [g2, hp] at hp2; cases hp2; rfl
    subst hid
    rw [ha] at ha' ha2
    cases ha'; cases ha2
    have hbase := hb1 _ a hp ha
    have hao : o' = off + (bit / 8 + n) := by rw [ho', hqa, hbase]; omega
    have hol : off + (bit / 8 + n) < a.bytes.length := by rw [hla]; omega
    have hby := hib _ _ hol hold
    have hold' : byteAt mq q.toPtr = old := by
      have hlb : mq.loadBytes q.toPtr 1 1 = .ok [.byte (UInt8.ofNat old) .empty] := by
        simp only [Mem.loadBytes, hc, bind, Except.bind, ha, hao]
        congr 1
        rw [List.take_one, List.head?_drop, hby]
        rfl
      unfold byteAt
      rw [hlb]
      have := itemByte_lt hold
      simp only [UInt8.toNat_ofNat']
      omega
    rw [hold'] at hsb hm'
    have hcc : dm.convert .uchar (dm.convert .uchar ((bfByte bit w n U old : Nat) : Int)) =
        dm.convert .uchar ((bfByte bit w n U old : Nat) : Int) := convert_convert hs.sane _ _
    rw [hcc] at hsb hm'
    refine ⟨new ++ [.int (off + (bit / 8 + n)) .uchar ((bfByte bit w n U old : Nat) : Int)], ?_, ?_, ?_⟩
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rfl
    · rw [storeItems_append hst]
      simp only [storeItems, storeItem, h1u, ← hqe, hsb]
    · refine ⟨id', { a with bytes := Mem.writeAt a.bytes o' (Mem.encodeInt 1 (dm.convert .uchar
        ((bfByte bit w n U old : Nat) : Int))) }, hp, ?_, ?_, ?_⟩
      · rw [hm', List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1]
      · show (Mem.writeAt a.bytes o' _).length = a.size
        rw [← hla, hao]
        simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop, hln]; omega
      · show ItemBytes dm _ (Mem.writeAt a.bytes o' _)
        rw [hao]
        exact ItemBytes.int (k := .uchar) hib (by rw [h1u]; omega)

theorem HoldsItems.store {ctx : Ctx Stmt} {dm : DataModel} {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ {is its : List InitItem} {m m' : Mem}, BaseAt p m → HoldsItems dm p its m →
      storeItems dm gl fp p is m = .ok m' → HoldsItems dm p (is.reverse ++ its) m'
  | [], its, m, m', _, hI, h => by cases h; exact hI
  | i :: is, its, m, m', hb, hI, h => by
    simp only [storeItems] at h
    split at h
    · rename_i m1 h1
      have hs1 : storeItems dm gl fp p [i] m = .ok m1 := by simp only [storeItems, h1]
      have hb1 : BaseAt p m1 := hb.storeItems hs1
      rw [List.reverse_cons, List.append_assoc]
      refine HoldsItems.store (ctx := ctx) hb1 ?_ h
      obtain ⟨id, a, hp, ha, hla, hib⟩ := hI
      have key : ∀ {off : Nat} {bs : List MemByte}, m.storeBytes { p with addr := p.addr + off } bs 1 = .ok m1 →
          (off + bs.length ≤ a.bytes.length → ItemBytes dm (i :: its) (Mem.writeAt a.bytes off bs)) →
          HoldsItems dm p ([i] ++ its) m1 := by
        intro off bs hs hw
        obtain ⟨id', o', a', hc, ha', -, rfl⟩ := storeBytes_ok hs
        obtain ⟨a2, ha2, hp2, -, -, hb1', hb2', -, ho'⟩ := Mem.check_some hc
        have hid : id' = id := by
          simp only [hp] at hp2; cases hp2; rfl
        subst hid
        rw [ha] at ha' ha2
        cases ha'; cases ha2
        have hbase := hb _ a hp ha
        simp only at hb1' hb2' ho'
        have hao : o' = off := by omega
        subst hao
        have hle : o' + bs.length ≤ a.bytes.length := by omega
        refine ⟨id', { a with bytes := Mem.writeAt a.bytes o' bs }, hp,
          List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, ?_, hw hle⟩
        show (Mem.writeAt a.bytes o' bs).length = a.size
        rw [← hla]
        simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop]; omega
      cases i with
      | int off k v =>
        exact key h1 fun hle => hib.int (by
          simpa [Mem.encodeInt, Mem.leBytes_length] using hle)
      | addr off x d =>
        simp only [storeItem] at h1
        split at h1
        · exact key h1 fun hle => hib.addr (by simpa [Mem.encodePtr, Mem.leBytes_length] using hle)
        · cases h1
    · cases h

open safecc.C.Interp in
/-- The integer constant that the elaborator folds a leaf of an integer type to
is the value of its expression, converted to that type (§6.7.9p11). -/
theorem leaf_int (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none) (hfp : NoHelper ctx)
    {val : Expr} {r2 : Mem → Except Err (SV × Mem × BFoot)} {k : IntKind} {env : C.Env}
    (hQ : QR dm ctx env val (.int k) (qmap r2 fun _ w => .ok (storeV dm (.int k) w)))
    {static : Ident → Bool} (hse : ∀ y, static y = true → env.lookup y = none) {k' : IntKind} {x : Int}
    (hcv : Elab.constVal dm σ.tags static val = some (.int k' x)) (hte : TExt σ.tags ctx.tenv)
    {m m2 : Mem} {w : SV} {f2 : BFoot} (hm : Small dm ctx m) (h2 : r2 m = .ok (w, m2, f2)) :
    m2 = m ∧ x = dm.convert k w.toInt := by
  obtain ⟨-, -, N, hN⟩ := hQ m hm _ _ _ (qmap_of h2 rfl)
  obtain ⟨hm2, hci, -⟩ := (const_ok hc hte hsz hse hgf hfp N).1 _ _ _ _ _ hcv (hN N (Nat.le_refl _))
  refine ⟨hm2, ?_⟩
  cases w with
  | byte z tg => simp [CValIs, toVal, storeV, SV.conv] at hci
  | _ =>
    simp only [storeV, SV.conv, CValIs, toVal, SV.toInt_int, Value.int.injEq] at hci
    exact hci.2.symm

theorem lleavesS_ok {p : Pointer} {l : LLeaf} {ls : List LLeaf} {m m1 : Mem} (hb : l.pk = none → l.bf = none)
    (h : lleavesS dm σ p (l :: ls) m = .ok m1) :
    ¬ (l.pk.isNone && l.cv.isNone && trNone dm σ l.ty l.e) = true ∧
      ∃ m2, lleaves dm (σ.trAt dm l.ty l.e) p [l] m = .ok m2 ∧ lleavesS dm σ p ls m2 = .ok m1 := by
  simp only [lleavesS] at h
  split at h
  · cases h
  · rename_i hn
    obtain ⟨m2, h1, h⟩ := bind_ok.1 h
    refine ⟨hn, m2, ?_, h⟩
    unfold lleafS at h1
    rcases hp : l.pk with _ | j
    · simpa only [hp, hb hp] using h1
    · simpa only [hp] using h1

theorem lleavesS_bit {p : Pointer} {l : LLeaf} {ls : List LLeaf} {m m1 : Mem} {bit w : Nat} {k : IntKind}
    (hp : l.pk = none) (hb : l.bf = some (bit, w)) (ht : l.ty = .int k)
    (h : lleavesS dm σ p (l :: ls) m = .ok m1) :
    ∃ v m0 f m2, qnum (lleafRun dm (σ.trAt dm l.ty l.e) (qty dm (σ.trAt dm l.ty l.e) l.e) l
        (lval dm (σ.trAt dm l.ty l.e) l)) m = .ok (v, m0, f) ∧
      lbitS dm σ p l.path bit w ((bfBits w (dm.convert k v.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w) m0 = .ok m2 ∧
      lleavesS dm σ p ls m2 = .ok m1 := by
  simp only [lleavesS] at h
  split at h
  · cases h
  · obtain ⟨m2, h1, h⟩ := bind_ok.1 h
    unfold lleafS at h1
    simp only [hp, hb, ht] at h1
    obtain ⟨⟨v, m0, f⟩, h2, h1⟩ := bind_ok.1 h1
    exact ⟨v, m0, f, m2, by simpa only [ht] using h2, h1, h⟩

/-- The value of an expression built from constants, stored in an integer. -/
theorem trCst_int (hs : PSane dm) {e : Ast.Expr} {k k' : IntKind} {x : Int} (h : trCst dm σ.ecs (.int k) e = some (.int k' x))
    (m : Mem) : ∃ w, ptrConvRun dm ((σ.trAt dm (.int k) e).fpAt dm e) (.int k) (qty dm σ e)
      (fun m => qval dm (σ.trAt dm (.int k) e) m e) m = .ok (w, m, {}) ∧ w.num = .ok w ∧ x = dm.convert k w.toInt := by
  obtain ⟨c, hc, hcv⟩ := Option.bind_eq_some_iff.1 h
  have hok := (fcValG_run (σ := σ.atStart) hs (CstAt.atStart σ) e hc).2.1
  obtain ⟨hty, hok', hint⟩ := conv_ty hs hok hcv
  refine ⟨_, trCst_run hs σ hc hcv m, ?_⟩
  cases hf : fltConv (.int k) c.ty with
  | false =>
    obtain ⟨k1, k0, y, h1, rfl, h2⟩ := hint hf
    cases h1; cases h2
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte]
    cases hty
    exact ⟨rfl, (inRange_convert hs hok').symm⟩

/-- The leaves of a list, stored one after the other as `lleavesS` says
(§6.7.9p17), get the bytes the start-up stores for their items. -/
theorem leaves_items {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : NoHelper ctx)
    {s0 : Elab.St} (hs0d : s0.dm = dm) (hs0t : s0.tenv = σ.tags)
    (hs0c : ∀ t {e c}, qty dm σ e = some c → trCst dm s0.ecs t e = trCst dm σ.ecs t e) {lv0 : Expr} {p : Pointer}
    {S S' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    {env : C.Env} (hse : ∀ y, s0.isGlobalName y = true → env.lookup y = none)
    (hL : Leaves dm σ ctx env K lv0 S ls sls S') :
    ∀ (pre its : List InitItem) (m m1 : Mem), PAgrees dm σ S ctx env →
    (∀ sl ∈ sls, sl.off = poff (dm := dm) σ.tags sl.path ∧ sl.off < 2 ^ (8 * dm.sizeofPointer) ∧
      ∀ bit w, sl.bf = some (bit, w) → sl.off + (bit / 8 + bfCount bit w) < 2 ^ (8 * dm.sizeofPointer)) →
    AllItems s0 pre (ls.filter (·.pick.isNone)) its →
    Small dm ctx m → NoExposed m → BaseAt p m → HoldsItems dm p pre.reverse m → lleavesS dm σ p sls m = .ok m1 →
    storeItems dm ctx.globals ctx.funPtrs p its m = .ok m1 := by
  induction hL with
  | nil =>
    intro pre its m m1 _ _ hA _ _ _ _ h
    cases hA
    simp only [lleavesS, Except.ok.injEq] at h; subst h; rfl
  | skip k _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    exact ih pre its m m1 (ha.keep k) hof hA hm hx hb hI h
  | pick hp e2 _ _ _ _ _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    replace h := lleavesS_ok (fun h0 => by rw [e2] at h0; cases h0) h
    simp only [List.filter_cons, hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hA
    obtain ⟨-, m2, h1, h⟩ := h
    simp only [lleaves, e2, Except.ok.injEq] at h1
    subst h1
    exact ih pre its m m1 ha (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA hm hx hb hI h
  | @leaf S1 S2 S3 S4 S5 l ls sl sls n v0 v hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    obtain ⟨ho1, ho2, hbn⟩ := hof sl (List.mem_cons_self ..)
    simp only [List.filter_cons, e6, Option.isNone_none, ↓reduceIte] at hA
    obtain ⟨i1, its', rfl, hi1, hA'⟩ := hA
    simp only [lok, Bool.and_eq_true] at e9
    obtain ⟨k1, hQ⟩ := elab_leaf hs hc ha e9.2 e10 e1 e2 e3
    have hv : ∀ σ', lval dm σ' sl = fun m => qval dm σ' m sl.e := by
      intro σ'; funext m; simp [lval, e11]
    rcases hsb : sl.bf with _ | ⟨bit, w⟩
    rotate_left
    · -- a bit-field: its bits in the bytes that hold it
      obtain ⟨k0, hty0, -⟩ := e13 bit w hsb
      simp only [LeafAdds, e7, hsb, hs0d] at hi1
      obtain ⟨k', x, hty, hbv, hbl⟩ := hi1
      obtain ⟨v1, m0, f, m2, hq, hbs, hrest⟩ := lleavesS_bit e12 hsb hty0 h
      have hval : m0 = m ∧ x = dm.convert k0 v1.toInt := by
        obtain ⟨w1, hq, hnum⟩ := qnum_ok hq
        simp only [lleafRun, e11, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hv, qty_trAt] at hq
        rw [hty0] at hq
        have hte : l.cst dm s0.ecs = trCst dm σ.ecs (.int k0) sl.e := by
          obtain ⟨cq, hcq⟩ := linitOk_qty e9.2
          simp only [Leaf.cst, e14, Option.bind_some, e5, hty0]
          exact hs0c _ hcq
        unfold bitCst at hbv
        rw [hte] at hbv
        rcases hcst : trCst dm σ.ecs (.int k0) sl.e with _ | c' <;> rw [hcst] at hbv
        · -- not built from constants
          have hcv : ∃ kx, Elab.constVal dm s0.tenv (fun x => s0.isGlobalName x) l.val = some (.int kx x) := by
            split at hbv <;> first | (cases hbv; done) | skip
            all_goals simp_all
          obtain ⟨kx, hcv⟩ := hcv
          rw [hs0t] at hcv
          have hq0 := hQ (by rw [hty0]; rfl)
          rw [hty0] at hq0
          rw [show σ.trAt dm (.int k0) sl.e = σ by simp [PEnv.trAt, hcst]] at hq
          obtain ⟨g1, g2⟩ := leaf_int hc hsz hgf hfp hq0 hse hcv ha.ctenv hm hq
          refine ⟨g1, ?_⟩
          rw [g2]
          cases w1 with
          | byte z tg => cases tg <;> cases hnum; rfl
          | _ => cases hnum; rfl
        · cases c' with
          | flt => cases hbv
          | int kx y =>
            cases hbv
            obtain ⟨w2, g1, g2, g3⟩ := trCst_int hs hcst m
            rw [g1] at hq
            cases hq
            rw [g2] at hnum
            cases hnum
            exact ⟨rfl, g3⟩
      obtain ⟨rfl, hx0⟩ := hval
      have hoU : sl.off + (bit / 8 + bfCount bit w) < 2 ^ (8 * dm.sizeofPointer) := hbn bit w hsb
      have hbl' : bitItems dm sl.off bit w ((bfBits w (dm.convert k0 v1.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w)
          pre.reverse = some (pre ++ i1).reverse := by
        rw [← hx0, ← e4]; exact hbl
      obtain ⟨new, hnew, hst, hI2⟩ := lbitS_items (gl := ctx.globals) (fp := ctx.funPtrs) hs hszp ho1 _ hoU hm hb hI hbl' hbs
      have hni : new = i1 := by
        rw [List.reverse_append] at hnew
        exact (List.reverse_inj.1 (List.append_cancel_right hnew)).symm
      subst hni
      rw [storeItems_append hst]
      exact ih (pre ++ new) its' m2 m1 (ha.keep k1) (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA'
        (storeItems_small hm hst) (hx.storeItems hst) (hb.storeItems hst) hI2 hrest
    replace hbn := hsb
    simp only [LeafAdds, e7, hsb] at hi1
    obtain ⟨hno, m2, h1, h⟩ := lleavesS_ok (fun _ => hsb) h
    simp only [lleaves, hv, e12, hbn, lleafRun, e11, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, qty_trAt] at h1
    obtain ⟨m2', s2', h1⟩ := bind_ok.1 h1
    cases h1
    obtain ⟨pv, m1', f1, -, -, -, el, -, -⟩ := lstore_ok s2'
    obtain ⟨g1, g2, g3⟩ := lat_ok (σ := σ.trAt dm sl.ty sl.e) (p := p) sl.path _ 0
      (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m _ el
    rw [trAt_tags] at g3
    simp only at g1 g2 g3
    subst m1'
    have hqa := fun hq => addr_at (off := sl.off) hszp hm hb g2 (by rw [g3, Nat.add_zero, ← ho1]) ho2 hq
    have hr1 : ∀ x, lat dm (σ.trAt dm sl.ty sl.e) p sl.path m = .ok x → x.1.toPtr = pv.toPtr ∧ x.2.1 = m :=
      fun x hx => by rw [el] at hx; cases hx; exact ⟨rfl, rfl⟩
    -- the rest of the leaves, once those of this one are stored
    have rest : storeItems dm ctx.globals ctx.funPtrs p i1 m = .ok m2 →
        storeItems dm ctx.globals ctx.funPtrs p (i1 ++ its') m = .ok m1 := fun hst => by
      rw [storeItems_append hst]
      exact ih (pre ++ i1) its' m2 m1 (ha.keep k1) (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA'
        (storeItems_small hm hst) (hx.storeItems hst) (hb.storeItems hst)
        (by rw [List.reverse_append]; exact hI.store (ctx := ctx) hb hst) h
    obtain ⟨cq, hcq⟩ := linitOk_qty e9.2
    have hcst0 := hs0c sl.ty hcq
    rcases hcst : trCst dm σ.ecs sl.ty sl.e with _ | c' <;> rw [hcst] at hcst0
    · -- not built from constants
      have hl0 : l.cst s0.dm s0.ecs = none := by simp [Leaf.cst, e14, e5, hs0d, hcst0]
      simp only [LeafItems, hl0] at hi1
      rcases hi1 with hld | ⟨c, it, hcv, hit, rfl⟩
      · have hsl : sl.ty = .float .longDouble := e5 ▸ hld
        rw [hsl] at hcst
        exact absurd hno (by simp [e11, e12, trNone, hsl, hcst])
      rw [hs0d, hs0t] at hcv
      rw [hs0d] at hit
      -- a structure or union has no item: its value is no constant (§6.6p7)
      have hscl : scalarTy sl.ty = true := by
        have h1 := e9.1
        cases ht : sl.ty with
        | composite k tag =>
          exfalso
          rw [← e5] at ht
          cases c with
          | addr b d => cases b <;> simp [leafItem, ht] at hit
          | _ => simp [leafItem, ht] at hit
        | _ => simpa [ht, scalarTy, compTy] using h1
      rw [show σ.trAt dm sl.ty sl.e = σ by simp [PEnv.trAt, hcst]] at s2' hr1
      have hst := store_leaf (σ := σ) hs hc hsz hszp hgf hfp hscl (hQ hscl) hse hcv ha.ctenv e5 hit hm hx
        (p := p) (q := pv.toPtr) g2 (fun hq => by rw [e4]; exact hqa hq) hr1 s2'
      exact rest (by simp only [storeItems, hst])
    · have hl0 : l.cst s0.dm s0.ecs = some c' := by simp [Leaf.cst, e14, e5, hs0d, hcst0]
      simp only [LeafItems, hl0] at hi1
      subst hi1
      have hscl : scalarTy sl.ty = true := by
        obtain ⟨c0, h0, h1⟩ := Option.bind_eq_some_iff.1 hcst
        have hok := (fcValG_run (σ := σ.atStart) hs (CstAt.atStart σ) sl.e h0).2.1
        have := (conv_ty hs hok h1).1
        rw [← this]; cases c' <;> rfl
      refine rest ?_
      rw [e4]
      exact store_trCst (σ := σ) hs hcst hm.2.2.1 hscl g2 hqa hr1 rfl s2'
  | @chr S1 S2 l ls sl sls k v e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    simp only [List.filter_cons, e6, Option.isNone_none, ↓reduceIte] at hA
    obtain ⟨i1, its', rfl, hi1, hA'⟩ := hA
    have hl0 : l.cst s0.dm s0.ecs = none := by simp [Leaf.cst, e11]
    simp only [LeafAdds, e7, LeafItems, hl0] at hi1
    obtain ⟨-, m2, h1, h⟩ := lleavesS_ok (fun _ => e10) h
    rcases hi1 with hld | ⟨c, it, hcv, hit, rfl⟩
    · rw [e5, e2] at hld; cases hld
    rw [hs0d, hs0t] at hcv
    rw [hs0d] at hit
    have hv : ∀ σ', lval dm σ' sl = fun m => .ok (.int v, m, {}) := by
      intro σ'; funext m; simp [lval, e1]
    simp only [lleaves, hv, e9, e10, lleafRun, e1, Option.isSome_some, ↓reduceIte] at h1
    obtain ⟨m2', s2', h1⟩ := bind_ok.1 h1
    cases h1
    obtain ⟨pv, m1', f1, -, -, -, el, -, -⟩ := lstore_ok s2'
    obtain ⟨g1, g2, g3⟩ := lat_ok (σ := σ.trAt dm sl.ty sl.e) (p := p) sl.path _ 0
      (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m _ el
    rw [trAt_tags] at g3
    simp only at g1 g2 g3
    subst m1'
    obtain ⟨ho1, ho2, -⟩ := hof sl (List.mem_cons_self ..)
    have hQ : QR dm ctx env l.val sl.ty (qmap (fun m => .ok (.int v, m, {}))
        fun _ w => .ok (storeV dm sl.ty w)) := by
      rw [e3, e2]
      have e : qmap (fun m => (.ok (.int v, m, {}) : Except Err (SV × Mem × BFoot)))
          (fun _ w => .ok (storeV dm (.int k) w)) =
          fun m => .ok (.int (dm.convert k v), m, {}) := by
        funext m; simp [qmap, storeV, SV.toInt_int]; rfl
      rw [e]
      exact QR.const hc (dm.convert_inRange _ _ (hs.sane.width k))
    have hst := store_leaf (σ := σ.trAt dm sl.ty sl.e) hs hc hsz hszp hgf hfp (by rw [e2]; rfl) hQ hse
      (by rw [trAt_tags]; exact hcv) (by rw [trAt_tags]; exact ha.ctenv) e5
      hit hm hx (p := p) (q := pv.toPtr) g2
      (fun hq => by rw [e4]; exact addr_at hszp hm hb g2 (by rw [g3, Nat.add_zero, ← ho1]) ho2 hq)
      (fun x hx => by rw [el] at hx; cases hx; exact ⟨rfl, rfl⟩) s2'
    have hst : storeItems dm ctx.globals ctx.funPtrs p [it] m = .ok m2 := by simp only [storeItems, hst]
    rw [storeItems_append hst]
    exact ih (pre ++ [it]) its' m2 m1 ha (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA'
      (storeItems_small hm hst) (hx.storeItems hst) (hb.storeItems hst)
      (by rw [List.reverse_append]; exact hI.store (ctx := ctx) hb hst) h


/-- An initializer list of the fragment (`linitSOk`): for an array, a
structure or a union of the fragment, with leaves, each in the object
(§6.7.9p16, p17). -/
theorem linitSOk_list {t : CType} {items : List Ast.InitItem} {b : Bool}
    (h : linitSOk dm σ t (.list items b) = true) : ∃ sls,
    laggOk dm σ.tags lfuel t = true ∧
    ((∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag)) ∧
    lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) = some sls ∧
    lpkOk (lover dm σ.tags sls) = true ∧
    lwholeOk t sls = true ∧ ∀ l ∈ lover dm σ.tags sls, l.off ≤ szOf dm σ.tags t ∧
      ∀ bit w, l.bf = some (bit, w) → l.off + (bit / 8 + bfCount bit w) ≤ szOf dm σ.tags t := by
  simp only [linitSOk, Bool.and_eq_true] at h
  obtain ⟨⟨hag, hagg⟩, hls⟩ := h
  rcases hsl : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with _ | sls <;>
    rw [hsl] at hls
  · cases hls
  simp only [Bool.and_eq_true, List.all_eq_true] at hls
  refine ⟨sls, hag, ?_, rfl, hls.1.1.1.2, hls.1.2, fun l hl => ?_⟩
  · revert hagg; cases t <;> simp
  · have := hls.1.1.2 l hl
    rcases hb : l.bf with _ | ⟨bit, w⟩ <;> simp only [hb, decide_eq_true_eq] at this
    · exact ⟨by omega, fun _ _ h => by cases h⟩
    · exact ⟨by omega, fun _ _ h => by cases h; omega⟩

/-- An array of the fragment has a length: completing it changes nothing. -/
theorem completeArray_agg {t : CType} {u : Nat} (hag : laggOk dm σ.tags lfuel t = true) :
    completeArray t u = t := by
  simp only [completeArray]
  split
  · simp [lfuel, laggOk] at hag
  · rfl

/-- The leaf of an expression that initializes a structure or union. -/
theorem initObject_comp {k : CompositeKind} {tag : String} {off n : Nat} {lv : Expr}
    {x : Ast.Expr} {s s' : Elab.St} {r : List Leaf × Nat}
    (h : initObject (n + 1) (.composite k tag) off lv (.expr x) s = .ok (r, s')) :
    ∃ val x, r.1 = [{ off := off, ty := .composite k tag, lv := lv, val := val, src := some x }] := by
  rw [initObject] at h
  obtain ⟨⟨v0, s1⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨v, s2⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨val, s3⟩, -, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨val, x, by rw [← h.1]⟩

/-- The items of one leaf. -/
theorem AllItems.one {s : Elab.St} {l : Leaf} {its : List InitItem} (hb : l.bits = none) (h : AllItems s [] [l] its) :
    LeafItems s l its := by
  obtain ⟨i1, i2, rfl, h1, rfl⟩ := h
  simpa only [LeafAdds, hb, List.append_nil] using h1

end

end Static

section
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt}

open Static

/-- **The constant initializer of an object with static storage duration
of the fragment** (§6.7.9p4, p10, p11, p17–p21). Where the object at `p`
is an allocation of its own whose bytes are all zero, as it is at program
start-up (`ZeroObjs`, §6.7.9p10), the start-up's stores of the items that
the elaborator makes of its initializer (`staticInit`, `storeItems`) give
the memory that the initialization of the surface semantics gives
(`linitS`): a list, nested, with elided braces and designators, zeroes
the scalars it leaves out, which are zero already, and stores its leaves,
in order, as the start-up stores their items; a later leaf for a scalar
overrides an earlier one in both (§6.7.9p19). The initializer of the source is `i0`; `ldecl` gives it as
`i`, without the braces of a scalar.

The hypotheses: the elaborator agrees with the identifiers of the surface
semantics where the initializer is, at file scope or in a block, where
the core environment `env` has the objects of the function; `size_t` has the size of `unsigned long` and of
a pointer (both targets); no function is also an object, and the
floating operations the elaborator folds are not functions of the
program (`constVal_eval`); the memory is small, and nothing in it has had its
address exposed (TS 6010), so that a pointer constant without an object
has no provenance.

The type `T` is the type of the object, the declared type `t` completed by
the initializer (`ldim`, §6.7.9p22), and the elaborator's state is what
the elaboration of the expressions of the initializer keeps (`PKeeps`),
with the names of the objects and functions the initializer takes the
address of noted in `refs` (`noteRef`). -/
theorem staticInit_stores (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : NoHelper ctx)
    {s s' : Elab.St} {x : String} {qt : QType} {t T : CType} {i0 i : Ast.Init}
    {items : List InitItem} {ty : CType}
    {env : C.Env} (ha : PAgrees dm σ s ctx env) (hqt : qt.ty = t) (hi : unbraceAt t i0 = i)
    (hT : ldim dm σ.ecs σ.tags σ.bits t (some i) = T)
    (hok : ldeclOk dm σ x T = true) (hio : linitSOk dm σ T i = true)
    (hst : lstaticOk σ.tags T i = true)
    {p : Pointer} {id : AllocId} {a : Allocation} {m m1 : Mem}
    (hm : Small dm ctx m) (hx : NoExposed m)
    (hp : p.prov = .alloc id) (hal : m.allocs[id]? = some a) (hb : a.base = p.addr)
    (hzero : a.bytes = List.replicate a.size (.byte 0 .empty))
    (he : staticInit qt i0 s = .ok ((items, ty), s'))
    (hr : linitS dm σ m T p i = .ok m1) :
    ty = T ∧ storeItems dm ctx.globals ctx.funPtrs p items m = .ok m1 ∧
      ∃ s0 rs, PKeeps s s0 ∧ s' = { s0 with refs := rs ++ s0.refs } := by
  have hot : objTy σ.tags T = true := by
    simp only [ldeclOk, Bool.and_eq_true] at hok
    exact hok.1.2
  have hbase : BaseAt p m := fun id' a' hp' ha' => by
    rw [hp] at hp'
    cases hp'
    rw [hal] at ha'
    cases ha'
    exact hb
  unfold staticInit at he
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, hio0, hsi⟩ := bind_ok.1 he
  rw [hqt] at hio0
  cases i with
  | expr e =>
    have hio' : linitOk dm σ T e = true := (Bool.and_eq_true_iff.1 hio).1
    obtain rfl : t = T := (ldim_expr hT hio').symm
    rw [show fuel = 99998 + 1 + 1 from rfl] at hio0
    by_cases hsc : scalarTy t = true
    · -- a scalar
      have hu : unbrace i0 = .expr e := by rw [← unbraceAt_scalar hsc, hi]
      obtain ⟨n', v0, s1, v, s2, val, h1, h2, h3, hr0⟩ := initObject_scalar _ hsc hu hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      obtain ⟨k1, hQ⟩ := elab_leaf hs hc ha hio' hot h1 h2 h3
      have ha0 := ha.keep k1
      obtain ⟨hty, ⟨rs, rfl⟩, hA⟩ := staticItems_scalar (by simp) hsi
      have hit := AllItems.one (s := s0) (its := items) rfl (by simpa using hA)
      simp only [linitS] at hr
      split at hr
      · cases hr
      rename_i hno
      have hstore : storeItems dm ctx.globals ctx.funPtrs p items m = .ok m1 := by
        obtain ⟨cq, hcq⟩ := linitOk_qty hio'
        have hcst0 := trCst_ecs ha0 t hcq
        rcases hcst : trCst dm σ.ecs t e with _ | c' <;> rw [hcst] at hcst0
        · simp only [LeafItems, Leaf.cst, Option.bind_some, ha0.dm, hcst0] at hit
          rcases hit with hld | ⟨c, it, hcv, hit, rfl⟩
          · have hld : t = .float .longDouble := hld
            rw [hld] at hcst
            exact absurd (by simp [trNone, hld, hcst]) hno
          rw [ha0.tenv] at hcv
          rw [show σ.trAt dm t e = σ by simp [PEnv.trAt, hcst]] at hr
          have hst := store_leaf hs hc hsz hszp hgf hfp hsc ((hQ hsc).sameMap Same.settled) ha0.envg hcv ha.ctenv rfl hit hm hx
            (p := p) (q := p) rfl (fun _ => by simp)
            (r1 := fun m => .ok (.ptr p, m, {})) (fun x hx => by cases hx; exact ⟨rfl, rfl⟩) hr
          simp only [storeItems, hst]
        · simp only [LeafItems, Leaf.cst, Option.bind_some, ha0.dm, hcst0] at hit
          subst hit
          obtain ⟨m2, hset, hl⟩ : ∃ r2, r2 = settled (ptrConvRun dm ((σ.trAt dm t e).fpAt dm e) t (qty dm σ e)
              fun m => qval dm (σ.trAt dm t e) m e) ∧ lstore dm (σ.trAt dm t e) m t (fun m => .ok (.ptr p, m, {})) r2 = .ok m1 :=
            ⟨_, rfl, by simpa only [linit, qty_trAt] using hr⟩
          refine store_trCst (σ := σ) (q := p) hs hcst hm.2.2.1 hsc rfl (fun _ => by simp)
            (r1 := fun m => .ok (.ptr p, m, {})) (fun x hx => by cases hx; exact ⟨rfl, rfl⟩) ?_ hl
          rw [hset]
          obtain ⟨c0, h0, h1⟩ := Option.bind_eq_some_iff.1 hcst
          simp only [settled, trCst_run hs σ h0 h1 m]
          rfl
      refine ⟨?_, hstore, s0, rs, k1, rfl⟩
      rw [hty, hqt]
      cases t <;> simp_all [scalarTy, completeArray]
    · -- a structure or union: no constant of the fragment
      obtain ⟨k, tag, rfl⟩ : ∃ k tag, t = .composite k tag := by
        cases t <;> simp only [scalarTy, objTy, Bool.false_eq_true, not_true_eq_false] at hsc hot
        · exact absurd hot hsc
        · simp [linitOk] at hio'
          split at hio' <;> simp_all
        · exact ⟨_, _, rfl⟩
      have hi0 : i0 = .expr e := by simpa [unbraceAt] using hi
      subst hi0
      obtain ⟨val, x0, hl⟩ := initObject_comp hio0
      simp only at hl
      subst hl
      obtain ⟨-, -, hA⟩ := staticItems_scalar (by simp) hsi
      have hit := AllItems.one (s := s0) (its := items) rfl (by simpa using hA)
      exfalso
      have hnc : (Sem.trCst s0.dm s0.ecs (.composite k tag) x0) = none := by
        rcases h : Sem.trCst s0.dm s0.ecs (.composite k tag) x0 with _ | c'
        · rfl
        · exfalso
          obtain ⟨c0, -, h1⟩ := Option.bind_eq_some_iff.1 h
          cases c0 <;> simp [CstV.conv, CstV.ty, convOp] at h1
      simp only [LeafItems, Leaf.cst, Option.bind_some, hnc, reduceCtorEq, false_or] at hit
      obtain ⟨c, it, -, hit, -⟩ := hit
      cases c with
      | addr b d => cases b <;> simp [leafItem] at hit
      | _ => simp [leafItem] at hit
  | list its0 b =>
    obtain ⟨sls, hag, hagg, hsl, hne, hwh, hin⟩ := linitSOk_list hio
    obtain ⟨hL0, hcT⟩ := initObject_ldim (env := env) hs hc ha hT hag hagg hsl hwh hi hio0
    have k1 := hL0.keeps hs hc (elabBelow hs hc _) ha
    have hL := hL0.over hs hc (elabBelow hs hc _) ha σ.tags
    replace hsi := staticItems_eover hsi
    rw [(ha.keep k1).dm, (ha.keep k1).tenv] at hsi
    obtain ⟨hty, ⟨rs, rfl⟩, hA⟩ :=
      staticItems_scalar (hL.pickOk hne).1 hsi
    have ha0 := ha.keep k1
    simp only [linitS, hsl] at hr
    obtain ⟨m3, e3, hr⟩ := bind_ok.1 hr
    rw [lzeros_same (σ := σ.atStart) (fun _ _ => rfl) hp hal hzero _ _ (lruns_scalar _ _ _ _) e3] at hr
    obtain ⟨m2, e2, hr⟩ := bind_ok.1 hr
    rw [lzeros_same (σ := σ.atStart) (fun _ _ => rfl) hp hal hzero _ _
      (fun z hz => lscalars_scalar _ _ _ _ _ hag z (List.mem_filter.1 hz).1) e2] at hr
    refine ⟨by rw [hty, hqt]; exact hcT, ?_, s0, rs, k1, rfl⟩
    have hszt : szOf dm σ.tags T < 2 ^ (8 * dm.sizeofPointer) := by
      simp only [ldeclOk, Bool.and_eq_true] at hok
      have h2 := hok.2
      have hlt := maxValue_pd_lt hszp
      rw [szOf_elim]
      revert h2
      cases sizeAlign dm σ.tags T with
      | none => intro _; exact Nat.two_pow_pos _
      | some pa =>
        intro h2
        simp only [Option.any_some, decide_eq_true_eq] at h2
        simp only [Option.elim]
        have : (pa.1 : Int) < ((2 ^ (8 * dm.sizeofPointer) : Nat) : Int) := by push_cast; omega
        exact_mod_cast this
    exact leaves_items hs hc hsz hszp hgf hfp ha0.dm ha0.tenv (fun t => trCst_ecs ha0 t) ha0.envg hL [] items m m1 ha
      (fun sl h' => ⟨lobj_poff hsl sl (lover_sub h'), by have := (hin sl h').1; omega,
        fun bit w hb => by have := (hin sl h').2 bit w hb; omega⟩)
      hA hm hx hbase ⟨id, a, hp, hal, by rw [hzero, List.length_replicate], by
        rw [hzero]; exact ItemBytes.zero dm a.size⟩ hr

/-- What the elaboration of the constant initializer of an object with
static storage duration of the fragment does to the elaborator's state
(`staticInit`): it keeps what the elaboration of its expressions keeps
(`PKeeps`: the scopes, the types, the program, …), and notes in `refs`
the names of the objects and functions whose address it takes
(`noteRef`, §6.6p9); the type is that of the object, which the
initializer completes if it is an array of unknown size (`ldim`,
§6.7.9p22). -/
theorem staticInit_keeps {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm)
    {s s' : Elab.St} {x : String} {qt : QType} {t T : CType} {i0 i : Ast.Init}
    {items : List InitItem} {ty : CType}
    (ha : PAgrees dm σ s ctx env) (hqt : qt.ty = t) (hi : unbraceAt t i0 = i)
    (hT : ldim dm σ.ecs σ.tags σ.bits t (some i) = T)
    (hok : ldeclOk dm σ x T = true) (hio : linitSOk dm σ T i = true)
    (hst : lstaticOk σ.tags T i = true)
    (he : staticInit qt i0 s = .ok ((items, ty), s')) :
    ty = T ∧ ∃ s0 rs, PKeeps s s0 ∧ s' = { s0 with refs := rs ++ s0.refs } := by
  have hot : objTy σ.tags T = true := by
    simp only [ldeclOk, Bool.and_eq_true] at hok
    exact hok.1.2
  unfold staticInit at he
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, hio0, hsi⟩ := bind_ok.1 he
  rw [hqt] at hio0
  cases i with
  | expr e =>
    have hio' : linitOk dm σ T e = true := (Bool.and_eq_true_iff.1 hio).1
    obtain rfl : t = T := (ldim_expr hT hio').symm
    rw [show fuel = 99998 + 1 + 1 from rfl] at hio0
    by_cases hsc : scalarTy t = true
    · have hu : unbrace i0 = .expr e := by rw [← unbraceAt_scalar hsc, hi]
      obtain ⟨n', v0, s1, v, s2, val, h1, h2, h3, hr0⟩ := initObject_scalar _ hsc hu hio0
      simp only [Prod.mk.injEq] at hr0
      obtain ⟨rfl, rfl⟩ := hr0
      obtain ⟨k1, -⟩ := elab_leaf hs hc ha hio' hot h1 h2 h3
      obtain ⟨hty, ⟨rs, rfl⟩, -⟩ := staticItems_scalar (by simp) hsi
      refine ⟨?_, s0, rs, k1, rfl⟩
      rw [hty, hqt]
      cases t <;> simp_all [scalarTy, completeArray]
    · obtain ⟨k, tag, rfl⟩ : ∃ k tag, t = .composite k tag := by
        cases t <;> simp only [scalarTy, objTy, Bool.false_eq_true, not_true_eq_false] at hsc hot
        · exact absurd hot hsc
        · simp [linitOk] at hio'
          split at hio' <;> simp_all
        · exact ⟨_, _, rfl⟩
      have hi0 : i0 = .expr e := by simpa [unbraceAt] using hi
      subst hi0
      obtain ⟨val, x0, hl⟩ := initObject_comp hio0
      simp only at hl
      subst hl
      obtain ⟨-, -, hA⟩ := staticItems_scalar (by simp) hsi
      have hit := AllItems.one (s := s0) (its := items) rfl (by simpa using hA)
      exfalso
      have hnc : (Sem.trCst s0.dm s0.ecs (.composite k tag) x0) = none := by
        rcases h : Sem.trCst s0.dm s0.ecs (.composite k tag) x0 with _ | c'
        · rfl
        · exfalso
          obtain ⟨c0, -, h1⟩ := Option.bind_eq_some_iff.1 h
          cases c0 <;> simp [CstV.conv, CstV.ty, convOp] at h1
      simp only [LeafItems, Leaf.cst, Option.bind_some, hnc, reduceCtorEq, false_or] at hit
      obtain ⟨c, it, -, hit, -⟩ := hit
      cases c with
      | addr b d => cases b <;> simp [leafItem] at hit
      | _ => simp [leafItem] at hit
  | list its0 b =>
    obtain ⟨sls, hag, hagg, hsl, hne, hwh, hin⟩ := linitSOk_list hio
    obtain ⟨hL0, hcT⟩ := initObject_ldim hs hc ha hT hag hagg hsl hwh hi hio0
    have k1 := hL0.keeps hs hc (elabBelow hs hc _) ha
    have hL := hL0.over hs hc (elabBelow hs hc _) ha σ.tags
    replace hsi := staticItems_eover hsi
    rw [(ha.keep k1).dm, (ha.keep k1).tenv] at hsi
    obtain ⟨hty, ⟨rs, rfl⟩, hA⟩ :=
      staticItems_scalar (hL.pickOk hne).1 hsi
    exact ⟨by rw [hty, hqt]; exact hcT, s0, rs, k1, rfl⟩

/-- A new allocation is not exposed (TS 6010). -/
theorem NoExposed.alloc {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (hx : NoExposed m)
    (h : m.alloc k sz al ro init = some (m', id)) : NoExposed m' := by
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

end

end safecc.Front.Sem
