-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabClaim
import safecc.Front.Sem.Fun
import safecc.Front.Sem.ElabDeclr

/-!
# The elaborator proved on function definitions

A function definition of the fragment (§6.9.1: a declarator with a
prototype, parameters of scalar types, a body of the statement
fragment) is elaborated to a core function whose body computes what the
body of the definition does (`elabFun_ok`): with its parameters at any
pointers `qs`, the core body agrees with the compound statement in the
environment of the function (`LFun.env`), wherever calls mean what the
core calls compute.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel} {ec : String → Option Int}

/-! ## The fragment does not depend on what calls mean -/

section
variable (σ : PEnv) (cl : String → List SV → Mem → Except Err (Option SV × Mem))
  (sg : String → Option (CType × List CType)) (fst : FpStore) (pf : Platform)

theorem constFree_call {n : Nat} {t : CType} : constFree { σ with call := cl, sigs := sg, fst := fst, pf := pf } n t = constFree σ n t := by
  induction n generalizing t <;> simp [constFree, *]

theorem castCl_call : castCl { σ with call := cl, sigs := sg, fst := fst, pf := pf } = castCl σ := rfl

theorem callCl_call : callCl { σ with call := cl, sigs := sg, fst := fst, pf := pf } = callCl σ := rfl

theorem vcallB_call : vcallB { σ with call := cl, sigs := sg, fst := fst, pf := pf } = vcallB σ := rfl

theorem nullConst_call (e : Ast.Expr) : nullConst dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = nullConst dm σ e :=
  nullConst_congr dm σ (σ' := { σ with call := cl, sigs := sg, fst := fst, pf := pf }) (fun _ => rfl) rfl e

theorem voidNull_call (e : Ast.Expr) : voidNull dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = voidNull dm σ e :=
  voidNull_congr dm σ (σ' := { σ with call := cl, sigs := sg, fst := fst, pf := pf }) (fun _ => rfl) rfl e

theorem bfOf_call : bfOf dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = bfOf dm σ := rfl
theorem fnDes_call' : ∀ e, fnDes { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = fnDes σ e
  | .ident _ => rfl
  | .paren e => by simp only [fnDes, fnDes_call' e]
  | .member .. | .const _ | .string _ | .unary .. | .binary .. | .cond .. | .assign ..
  | .comma .. | .call .. | .index .. | .postfix .. | .prefix .. | .cast .. | .sizeofE _
  | .sizeofT _ | .alignofT _ | .generic .. | .trailing .. | .compound .. => rfl
theorem fnDes_call : fnDes { σ with call := cl, sigs := sg, fst := fst, pf := pf } = fnDes σ := funext (fnDes_call' σ cl sg fst pf)
theorem member_call : ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).member? = σ.member? := member_congr rfl rfl rfl rfl
theorem flexOf_call : ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).flexOf? = σ.flexOf? := rfl
theorem rvMem_call : rvMem dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = rvMem dm σ :=
  rvMem_congr dm (member_call σ cl sg fst pf) rfl
theorem rvCl_call : rvCl dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = rvCl dm σ :=
  rvCl_congr dm (member_call σ cl sg fst pf) rfl (bfOf_congr rfl rfl rfl)
theorem trailOk_call : trailOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = trailOk dm σ := trailOk_congr rfl
theorem tds_call : PEnv.tds { σ with call := cl, sigs := sg, fst := fst, pf := pf } = σ.tds := rfl
theorem lvWay_call : lvWay { σ with call := cl, sigs := sg, fst := fst, pf := pf } = lvWay σ := lvWay_congr rfl
theorem bfTo_call : bfTo { σ with call := cl, sigs := sg, fst := fst, pf := pf } = bfTo σ := bfTo_congr rfl fun _ => rfl
theorem placeFor_call : placeFor { σ with call := cl, sigs := sg, fst := fst, pf := pf } = placeFor σ := rfl

theorem volPlace_call : volPlace { σ with call := cl, sigs := sg, fst := fst, pf := pf } = volPlace σ := rfl
theorem fasgOk_call : fasgOk { σ with call := cl, sigs := sg, fst := fst, pf := pf } = fasgOk σ := fasgOk_congr rfl
theorem widePtr_call : widePtr { σ with call := cl, sigs := sg, fst := fst, pf := pf } = widePtr σ := rfl
theorem placePtr_call : placePtr { σ with call := cl, sigs := sg, fst := fst, pf := pf } = placePtr σ := rfl
theorem stashPtr_call : stashPtr { σ with call := cl, sigs := sg, fst := fst, pf := pf } = stashPtr σ := rfl
theorem scratchPtr_call : scratchPtr { σ with call := cl, sigs := sg, fst := fst, pf := pf } = scratchPtr σ := rfl

theorem bfAsg_call : bfAsg dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = bfAsg dm σ := bfAsg_congr rfl
theorem bfAsgA_call : bfAsgA dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = bfAsgA dm σ := rfl
theorem unitPtr_call : unitPtr { σ with call := cl, sigs := sg, fst := fst, pf := pf } = unitPtr σ := rfl
theorem bfOfV_call : bfOfV dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = bfOfV dm σ := bfOfV_congr rfl rfl rfl
theorem bfLhs_call : bfLhs dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = bfLhs dm σ := bfLhs_congr rfl rfl rfl

theorem qty_lit_call {specs : List Ast.Spec} {d : Ast.Declarator} {items : List Ast.InitItem}
    {b : Bool} (ih : (∃ t c p, d.name?.bind σ.ids = some (.obj t c p)) →
      qtyTab dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } items = qtyTab dm σ items) :
    qty dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } (.compound (.mk specs d) items b) =
      qty dm σ (.compound (.mk specs d) items b) :=
  qty_lit_congr (σ := σ) (σ' := { σ with call := cl, sigs := sg, fst := fst, pf := pf }) (fun _ => rfl) rfl rfl rfl
    (fun e => nullConst_call σ cl sg fst pf e) (fun e => voidNull_call σ cl sg fst pf e) ih

theorem genOk_call : genOk { σ with call := cl, sigs := sg, fst := fst, pf := pf } = genOk σ := rfl
theorem genIx_call : genIx { σ with call := cl, sigs := sg, fst := fst, pf := pf } = genIx σ := rfl

set_option maxHeartbeats 1000000 in
theorem qty_call (e : Ast.Expr) : qty dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = qty dm σ e := by
  induction e using qty.induct (dm := dm) (σ := σ)
    (motive_2 := fun as => qtyGen dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } as = qtyGen dm σ as)
    (motive_3 := fun as => qtyTrail dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } as = qtyTrail dm σ as)
    (motive_4 := fun items => qtyTab dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } items = qtyTab dm σ items)
    (motive_5 := fun e => bfLV dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = bfLV dm σ e)
    (motive_6 := fun e => volIn dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = volIn dm σ e)
    (motive_7 := fun e => bfL dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = bfL dm σ e)
    (motive_8 := fun o as ts => qtyArgs dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } o as ts = qtyArgs dm σ o as ts) <;>
    first
    | (rw [bfL, bfL]; simp_all [bfLhs_call, placePtr_call]; done)
    | (rw [bfL.eq_def, bfL.eq_def]; split <;> simp_all; done)
    | (rw [bfLV, bfLV]; simp_all [bfOfV_call, placePtr_call]; done)
    | (rw [bfLV.eq_def, bfLV.eq_def]; split <;> simp_all; done)
    | (rw [qtyTrail, qtyTrail]; done)
    | (rw [qtyTrail, qtyTrail]; simp_all [trailOk_call]; done)
    | (rw [volIn, volIn]; simp_all [tds_call, bfOfV_call]; done)
    | (rename_i ih; simp only [volIn, ih]; rename_i h0 h1 h2; simp only [h0, h1, h2, ↓reduceIte]; done)
    | (rename_i h ih1 ih2; simp only [volIn, ih1, ih2]; simp [h]; done)
    | (rw [volIn.eq_def, volIn.eq_def]; split <;> simp_all; done)
    -- a generic selection
    | (simp only [qty, genOk_call, genIx_call, *]; done)
    -- a compound literal
    | (apply qty_lit_call; first | exact fun _ => by assumption | exact fun ⟨t, c, p, h⟩ => by simp_all)
    | (rw [qtyGen, qtyGen]; simp_all; done)
    | (rw [qtyTab, qtyTab]; simp_all; done)
    | (rw [qty, qty]; simp_all [castCl_call, constFree_call, nullConst_call, callCl_call,
        voidNull_call, bfOf_call, bfOfV_call, unitPtr_call, bfAsg_call, bfAsgA_call, scratchPtr_call, placePtr_call, placeFor_call, volPlace_call, stashPtr_call, widePtr_call, member_call, flexOf_call, rvMem_call, rvCl_call, fnDes_call,
        tds_call, lvWay_call, fasgOk_call, bfTo_call]; done)
    -- an assignment to a bit-field, one of two kinds (`bfL`, `bfLV`)
    | (simp only [qty, bfAsgA_call, bfAsg_call, bfTo_call, unitPtr_call, ↓reduceIte, *]; done)
    | (rename_i hop _ _ hX hC i3 i2 i1
       simp only [qty, bfAsgA_call, bfAsg_call, bfTo_call, unitPtr_call, hop, i1, i2, i3, hX, ↓reduceIte]
       simp only [hC]; done)
    -- the comma operator, whose left operand is a void expression
    | (rw [qty_comma, qty_comma]; (try simp only [discOk_voidArg_cast]); simp_all [discOk,
        vcallOk_callId, vcallOk_not, voidArg_not, qty_callId, castCl_call, callCl_call,
        vcallB_call]; done)
    -- not by `rfl`, which would have to unfold `qty` in both environments: an
    -- independent checker (scripts/check-independent.sh) runs over its limits
    | (rw [qty, qty]; done)
    | (rw [volIn, volIn]; done)
    | (rw [qtyGen, qtyGen]; done)
    | (rw [qtyTab, qtyTab]; done)
    | (rw [qtyArgs, qtyArgs]; done)
    | (simp only [qtyArgs]; simp_all [nullConst_call, voidNull_call]; done)
    | (rw [qtyArgs.eq_def, qtyArgs.eq_def]; split <;> simp_all [nullConst_call, voidNull_call]; done)
    | (rename_i as ts _ _; cases as <;> cases ts <;> simp_all [qtyArgs]; done)
    | (rw [qty.eq_def, qty.eq_def]; try (split <;> simp_all [fnDes_call])
       -- the catch-all case, against a comma whose left operand is a cast of a call
       all_goals try (rename_i h; exact (h _ _ _ _ rfl rfl rfl rfl).elim)
       -- and against a compound literal
       all_goals try (rename_i h; exact absurd (((h _ _ _).1 rfl rfl rfl).symm.trans
         ((h _ _ _).2 rfl rfl rfl)) (by decide)))

theorem qtyArgs_call (o : Bool) : ∀ (as : List Ast.Expr) (ts : List CType),
    qtyArgs dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } o as ts = qtyArgs dm σ o as ts
  | [], [] => rfl
  | a :: as, t :: ts => by simp only [qtyArgs, qty_call, nullConst_call, voidNull_call, qtyArgs_call o as ts]
  | [], _ :: _ | _ :: _, [] => rfl

theorem vcallOk_call' (e : Ast.Expr) : vcallOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = vcallOk dm σ e := by
  cases e with
  | call f args => simp only [vcallOk, qty_call, qtyArgs_call, vcallB_call]
  | _ => rfl

theorem pcondOk_call : pcondOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = pcondOk dm σ := by
  funext e; simp [pcondOk, qty_call]

theorem voidE_call (e : Ast.Expr) : voidE dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } e = voidE dm σ e := by
  induction e using voidE.induct <;> simp_all [voidE, vcallOk_call']

theorem peffOk_call : peffOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = peffOk dm σ := by
  funext e
  induction e using peffOk.induct <;>
    simp_all [peffOk, discOk, voidE_call, pcondOk_call, qty_call, vcallOk_call']

theorem linitOk_call {t : CType} {e : Ast.Expr} :
    linitOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } t e = linitOk dm σ t e := by
  simp [linitOk, qty_call, nullConst_call, voidNull_call]

theorem linitIOk_call {t : CType} {i : Ast.Init} :
    linitIOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } t i = linitIOk dm σ t i := by
  cases i with
  | expr e => simp only [linitIOk, linitOk_call σ cl sg fst pf, qty_call σ cl sg fst pf]
  | list items b =>
    have e : lok dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = lok dm σ := by
      funext t e; simp only [lok, linitOk_call σ cl sg fst pf]
    simp only [linitIOk, e, qty_call σ cl sg fst pf]
    rfl

theorem linitSOk_call {t : CType} {i : Ast.Init} :
    linitSOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } t i = linitSOk dm σ t i := by
  cases i with
  | expr e => simp only [linitSOk, linitOk_call σ cl sg fst pf, qty_call σ cl sg fst pf]
  | list items b =>
    have e : lok dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = lok dm σ := by
      funext t e; simp only [lok, linitOk_call σ cl sg fst pf]
    simp only [linitSOk, e, qty_call σ cl sg fst pf]
    rfl

theorem linitVOk_call {t : CType} {i : Ast.Init} :
    linitVOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } t i = linitVOk dm σ t i := by
  cases i with
  | expr e => rfl
  | list items b =>
    have e : lok dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } = lok dm σ := by
      funext t e; simp only [lok, linitOk_call σ cl sg fst pf]
    simp only [linitVOk, e]
    rfl

theorem linitDOk_call {x : String} {t : CType} {i : Ast.Init} :
    linitDOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } x t i = linitDOk dm σ x t i := by
  simp only [linitDOk, linitIOk_call σ cl sg fst pf, linitVOk_call σ cl sg fst pf]
  rfl
end

theorem bind_call (σ : PEnv) (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (x : String)
    (d : PDen) : ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).bind x d = { σ.bind x d with call := cl, sigs := sg, fst := fst, pf := pf } := rfl

theorem call_sim (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv) :
    ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).Sim σ := ⟨fun _ => rfl, rfl⟩

theorem tagsS_withCall (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (st : Ast.Stmt) : tagsS dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } st = { tagsS dm σ st with call := cl, sigs := sg, fst := fst, pf := pf } := by
  rw [tagsS_eq dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } st, (tagsS_sim (call_sim cl σ) st).withTy_eq,
    tagsS_eq dm σ st]
  rfl

theorem ltagItem_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (d : Ast.Decl) : ltagItem dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d =
      (ltagItem dm σ d).map fun r => ({ r.1 with call := cl, sigs := sg, fst := fst, pf := pf }, r.2) := by
  rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv) = ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).withTy σ from rfl,
    ltagItem_withTy dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } σ d (call_sim cl σ).ids]
  rcases h : ltagItem dm σ d with _ | ⟨σ1, o⟩
  · rfl
  · simp only [Option.map_some]
    rw [ltagItem_eq h]
    rfl

/-- The enumeration constants an enumeration declares do not depend on
what calls mean. -/
theorem lenumerators_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} :
    ∀ (σ : PEnv) (items : List Ast.Enumerator) (n : Int),
      lenumerators dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } items n =
        (lenumerators dm σ items n).map fun r => { r with call := cl, sigs := sg, fst := fst, pf := pf }
  | σ, [], n => rfl
  | σ, .mk x v :: rest, n => by
    simp only [lenumerators, iceT_sim (call_sim cl σ)]
    split
    · split
      · exact lenumerators_call cl (σ.bind x (.enumC _)) rest _
      · rfl
    · rfl

theorem ltdefDecl_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (d : Ast.Decl) : ltdefDecl dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d =
      (ltdefDecl dm σ d).map fun r => { r with call := cl, sigs := sg, fst := fst, pf := pf } := by
  unfold ltdefDecl
  rw [show ltdef dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d = ltdef dm σ d from ltdef_sim (call_sim cl σ) d]
  rcases ltdef dm σ d with _ | ⟨x, t, c⟩ <;> rfl

theorem lstatItem_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (d : Ast.Decl) : lstatItem dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d =
      (lstatItem dm σ d).map fun r => { r with call := cl, sigs := sg, fst := fst, pf := pf } := by
  unfold lstatItem
  rw [show lstatAl dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d = lstatAl dm σ d from
    lstatAl_sim (call_sim cl σ) d]
  rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv) = ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).withTy σ from rfl,
    lstatDecl_withTy dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } σ d (call_sim cl σ).ids]
  rcases h : lstatDecl dm σ d with _ | ⟨σ1, x, t, c, i⟩
  · rfl
  · obtain ⟨d', h1, -⟩ := lstatDecl_some h
    have e1 : ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).withTy σ1 = { σ1 with call := cl, sigs := sg, fst := fst, pf := pf } := by
      rw [lstatTy_eq h1]; rfl
    simp only [Option.map_some, e1]
    show (match σ1.stats (Elab.statName x σ1.ntag) with | some p => _ | none => none) = _
    cases σ1.stats (Elab.statName x σ1.ntag) with
    | none => rfl
    | some p =>
      have hli : linitSOk dm (({ σ1 with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).nextStat.bind x (.obj t c p))
          (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) =
          linitSOk dm (σ1.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) :=
        funext fun a => linitSOk_call (σ1.nextStat.bind x (.obj t c p)) cl sg fst pf
      show (if ldeclOk dm σ1 x (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) &&
          i.all (linitSOk dm (({ σ1 with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).nextStat.bind x (.obj t c p))
            (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) &&
          i.all (lstaticOk σ1.tags (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) &&
          alOk dm σ1.tags (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) (lstatAl dm σ d) then _ else none) = _
      rw [hli]
      dsimp only
      split <;> rfl

theorem lextItem_call' (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (d : Ast.Decl) : lextItem dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d =
      (lextItem dm σ d).map fun r => { r with call := cl, sigs := sg, fst := fst, pf := pf } := by
  unfold lextItem
  rw [lextDecl_sim (call_sim cl σ) d]
  rcases lextDecl dm σ d with _ | ⟨x, t, c⟩
  · rfl
  · rcases hf : σ.file x with _ | ⟨t', c', p⟩ <;> simp only [hf]
    · rfl
    · show (if (t' == t && c' == c && ldeclOk dm σ x t && !Elab.dotted x) = true then _ else none) = _
      split <;> rfl

theorem lenumDecl_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (d : Ast.Decl) : lenumDecl dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } d =
      (lenumDecl dm σ d).map fun r => { r with call := cl, sigs := sg, fst := fst, pf := pf } := by
  unfold lenumDecl
  split
  · rename_i o _ _
    rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).enumTag o = { σ.enumTag o with call := cl, sigs := sg, fst := fst, pf := pf } by
      cases o <;> rfl]
    exact lenumerators_call cl _ _ 0
  · rfl

theorem lswOk_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} (σ : PEnv)
    (c : Ast.Expr) (b : Ast.Stmt) : lswOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } c b = lswOk dm σ c b := by
  have hl : ∀ k, swLabels dm k { σ with call := cl, sigs := sg, fst := fst, pf := pf } b = swLabels dm k σ b :=
    fun k => swLabels_sim dm k (call_sim cl σ) b
  simp only [lswOk, swKind, qty_call, hl]

mutual
/-- Whether a statement is of the fragment does not depend on what
calls mean. -/
theorem lstmtOk_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} :
    ∀ (σ : PEnv) (st : Ast.Stmt), lstmtOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } st = lstmtOk dm σ st
  | σ, .expr none | σ, .break | σ, .continue | σ, .goto _ | σ, .return none => by simp [lstmtOk]
  | σ, .expr (some e) => by simp only [lstmtOk]; exact congrFun (peffOk_call σ cl sg fst pf) e
  | σ, .return (some e) => by simp [lstmtOk, retOk, qty_call, nullConst_call, voidNull_call]
  | σ, .ifThen c t => by simp [lstmtOk, pcondOk, qty_call, lstmtOk_call cl σ t]
  | σ, .ifElse c t e => by
    simp only [lstmtOk]
    rw [tagsS_withCall, lstmtOk_call cl (tagsS dm σ t) e, lstmtOk_call cl σ t]
    simp [pcondOk, qty_call]
  | σ, .while c b => by simp [lstmtOk, pcondOk, qty_call, lstmtOk_call cl σ b]
  | σ, .doWhile b c => by
    simp only [lstmtOk]
    rw [tagsS_withCall, lstmtOk_call cl σ b, pcondOk_call]
  | σ, .for i c st b => by
    simp [lstmtOk, pcondOk_call, peffOk_call, lstmtOk_call cl σ b]
  | σ, .compound items => by
    simp only [lstmtOk]
    rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).enter = { σ.enter with call := cl, sigs := sg, fst := fst, pf := pf } from rfl,
      litemsOk_call cl σ.enter items]
  | σ, .labeled _ b => by simp [lstmtOk, lstmtOk_call cl σ b]
  | σ, .default b => by simp [lstmtOk, lstmtOk_call cl σ b]
  | σ, .case e b => by simp [lstmtOk, lstmtOk_call cl σ b]; rfl
  | σ, .switch c b => by simp [lstmtOk, swKind, qty_call, lstmtOk_call cl σ b, lswOk_call]
  | σ, .forDecl d c st b => by
    simp only [lstmtOk]
    rw [show lsizeT dm ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv) = lsizeT dm σ from lsizeT_sim (call_sim cl σ),
      show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).tds = σ.tds from rfl]
    rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).enter = { σ.enter with call := cl, sigs := sg, fst := fst, pf := pf } from rfl]
    split
    · rename_i x t k h
      rw [bind_call, pcondOk_call, peffOk_call, lstmtOk_call cl _ b]
      rfl
    · rename_i x t k e h
      rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).ecsIn x = σ.ecsIn x from rfl,
        bind_call σ.enter cl x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) k default),
        bind_call σ.enter cl x (.obj t k default),
        pcondOk_call, peffOk_call, linitDOk_call, lstmtOk_call cl _ b]
      rfl
    · rfl

/-- Whether block items are of the fragment does not depend on what
calls mean. -/
theorem litemsOk_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} :
    ∀ (σ : PEnv) (items : List Ast.BlockItem), litemsOk dm { σ with call := cl, sigs := sg, fst := fst, pf := pf } items = litemsOk dm σ items
  | σ, [] => rfl
  | σ, .stmt _ s :: rest => by
    simp only [litemsOk]
    rw [tagsS_withCall, lstmtOk_call cl σ s, litemsOk_call cl (tagsS dm σ s) rest]
  | σ, .decl _ d :: rest => by
    simp only [litemsOk]
    rw [show lsizeT dm ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv) = lsizeT dm σ from lsizeT_sim (call_sim cl σ),
      show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).tds = σ.tds from rfl]
    split
    · rename_i x t c h
      rw [bind_call, litemsOk_call cl _ rest]
      rfl
    · rename_i x t c e h
      rw [show ({ σ with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).ecsIn x = σ.ecsIn x from rfl,
        bind_call σ cl x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) c default), bind_call σ cl x (.obj t c default),
        litemsOk_call cl _ rest, linitDOk_call]
      rfl
    · rename_i hn
      rw [ltagItem_call]
      rcases ltagItem dm σ d with _ | ⟨σ1, _ | ⟨x, t, c, _ | e⟩⟩
      · simp only [Option.map_none]
        rw [lenumDecl_call]
        rcases lenumDecl dm σ d with _ | σ1
        · simp only [Option.map_none]
          rw [ltdefDecl_call]
          rcases ltdefDecl dm σ d with _ | σ2
          · simp only [Option.map_none]
            rw [lstatItem_call]
            rcases lstatItem dm σ d with _ | σ3
            · simp only [Option.map_none]
              rw [lextItem_call']
              rcases lextItem dm σ d with _ | σ4
              · simp only [Option.map_none]
                rw [lassertOk_sim (call_sim cl σ), litemsOk_call cl σ rest]
              · exact litemsOk_call cl σ4 rest
            · exact litemsOk_call cl σ3 rest
          · exact litemsOk_call cl σ2 rest
        · exact litemsOk_call cl σ1 rest
      · exact litemsOk_call cl σ1 rest
      · simp only [Option.map_some]
        rw [bind_call, litemsOk_call cl _ rest]
        rfl
      · simp only [Option.map_some]
        rw [show ({ σ1 with call := cl, sigs := sg, fst := fst, pf := pf } : PEnv).ecsIn x = σ1.ecsIn x from rfl,
          bind_call σ1 cl x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some e)) c default),
          bind_call σ1 cl x (.obj t c default), litemsOk_call cl _ rest, linitDOk_call]
        rfl
end

/-! ## Declarators of function definitions -/

/-- The parameter declarations of the fragment (`lparam1`): an identifier
with pointer declarators, or array declarators of one, adjusted to a
pointer (§6.7.6.3p7); or a pointer to a function (§6.7.6.3p8). -/
theorem lparam1_cases {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {p : Ast.Param}
    {xt : String × CType × Qual} (h : lparam1 dm ec st td p = some xt) :
    (∃ specs ptrs t0 c0, lbaseP st td (lnoReg specs) ptrs = some (t0, c0) ∧
      ptrs.all pquOk = true ∧
      ((∃ ptrs0, p = .mk specs (.mk ptrs0 (.ident xt.1)) ∧ uncount ptrs0 = ptrs ∧
          ladjust (ptrDecl (t0, c0) ptrs) = some xt.2.1 ∧
          lqual (ptrDecl (t0, c0) ptrs) = xt.2.2) ∨
        ∃ d q sz e len, p = .mk specs (.mk ptrs (.array d q sz)) ∧
          parElTy (ptrDecl (t0, c0) ptrs).1 = true ∧
          ldirect (lsize dm ec) (ptrDecl (t0, c0) ptrs).1 (pstatic (.array d q sz)) =
            some (xt.1, .array e len) ∧
          xt.2.1 = .pointer (ptrDecl (t0, c0) ptrs).2.quals e ∧
          xt.2.2 = ⟨(pquals (.array d q sz)).contains "const", (pquals (.array d q sz)).contains "volatile"⟩)) ∨
    ∃ specs ptrs pps r tys,
      p = .mk specs (.mk ptrs (.func (.paren (.mk [[]] (.ident xt.1))) pps false)) ∧
      lprotoDecl st td (lnoReg specs) (.mk ptrs (.func (.ident xt.1) pps false)) = some (xt.1, r, tys) ∧
      xt.2 = (.pointer {} (.function r tys false), {}) := by
  rcases p with ⟨specs, ⟨ptrs, dd⟩⟩
  cases dd with
  | ident x =>
    refine .inl ?_
    simp only [lparam1] at h
    rcases hb : lbaseP st td (lnoReg specs) (uncount ptrs) with _ | ⟨t0, c0⟩ <;> rw [hb] at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hc
        split at h
        · rename_i t ht
          split at h
          · cases h
          · cases h
            exact ⟨specs, uncount ptrs, t0, c0, hb, hc, .inl ⟨ptrs, rfl, rfl, ht, rfl⟩⟩
        · cases h
      · cases h
  | array d q sz =>
    refine .inl ?_
    simp only [lparam1] at h
    rcases hb : lbaseP st td (lnoReg specs) ptrs with _ | ⟨t0, c0⟩ <;> rw [hb] at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        split at h
        · rename_i x e len hd
          cases h
          exact ⟨specs, ptrs, t0, c0, hb, hc.1, .inr ⟨d, q, sz, e, len, rfl, hc.2, hd, rfl, rfl⟩⟩
        · cases h
      · cases h
  | func d pps v =>
    refine .inr ?_
    unfold lparam1 at h
    split at h
    all_goals first
      | (rename_i specs' ptrs' x pps' he
         obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
         obtain ⟨⟨y, r, tys⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 h
         have he' := lprotoDecl_name hl
         subst he'
         exact ⟨specs, ptrs, pps, r, tys, rfl, hl, rfl⟩)
      | simp_all
  | _ => simp [lparam1] at h

/-- The parameter declarations of the fragment (`lparam`): those of `lparam1_cases`, a function, or a pointer to an
array. -/
theorem lparam_cases {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {p : Ast.Param}
    {xt : String × CType × Qual} (h : lparam dm ec st td p = some xt) :
    lparam1 dm ec st td p = some xt ∨
    (∃ specs ptrs pps r tys,
      p = .mk specs (.mk ptrs (.func (.ident xt.1) pps false)) ∧
      lprotoDecl st td (lnoReg specs) (.mk ptrs (.func (.ident xt.1) pps false)) = some (xt.1, r, tys) ∧
      xt.2 = (.pointer {} (.function r tys false), {})) ∨
    ∃ specs ptrs dd q t c, p = .mk specs (.mk ptrs dd) ∧ arrPtr dd = true ∧
      ldeclr (lsize dm ec) st td (lnoReg specs) (.mk ptrs dd) = some (xt.1, .pointer q t, c) ∧
      xt.2 = (.pointer q t, c) := by
  unfold lparam at h
  split at h
  · rename_i r hr
    cases h
    exact .inl hr
  refine .inr ?_
  split at h
  · rename_i specs ptrs x pps _
    obtain ⟨⟨y, r, tys⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have he := lprotoDecl_name hl
    subst he
    exact .inl ⟨specs, ptrs, pps, r, tys, rfl, hl, rfl⟩
  · rename_i specs ptrs dd _ _
    split at h
    · rename_i ha
      split at h
      · rename_i x q t c hd
        cases h
        exact .inr ⟨specs, ptrs, dd, q, t, c, rfl, ha, hd, rfl⟩
      · cases h
    · cases h

/-- The elaborator takes nothing from the declarator of a pointer to an array. -/
theorem stripDirectQuals_arrPtr : ∀ {dd : Ast.DirectDecl}, arrPtr dd = true →
    stripDirectQuals dd = (dd, []) ∧ bareDecl dd = false
  | .paren (.mk (_ :: _) (.ident _)), _ => by simp [stripDirectQuals, stripArrayQuals, bareDecl]
  | .paren (.mk (_ :: _) (.paren d)), h => by
    have := (stripDirectQuals_arrPtr (dd := .paren d) (by simpa [arrPtr] using h)).1
    refine ⟨?_, by simp [bareDecl]⟩
    rw [stripDirectQuals, stripArrayQuals, this]
  | .paren (.mk (_ :: _) (.array d q sz)), h => by
    have := (stripDirectQuals_arrPtr (dd := .array d q sz) (by simpa [arrPtr] using h)).1
    refine ⟨?_, by simp [bareDecl]⟩
    rw [stripDirectQuals, stripArrayQuals, this]
  | .paren (.mk (_ :: _) (.func d p v)), h => by
    have := (stripDirectQuals_arrPtr (dd := .func d p v) (by simpa [arrPtr] using h)).1
    refine ⟨?_, by simp [bareDecl]⟩
    rw [stripDirectQuals, stripArrayQuals, this]
  | .func d p v, h => by
    have := (stripDirectQuals_arrPtr (dd := d) (by simpa [arrPtr] using h)).1
    refine ⟨?_, by simp [bareDecl]⟩
    rw [stripDirectQuals, this]
  | .array d [] _, h => by
    obtain ⟨h1, h2⟩ := stripDirectQuals_arrPtr (dd := d) (by simpa [arrPtr] using h)
    simp [stripDirectQuals, h1, h2, bareDecl]
  | .ident _, h | .none, h | .paren (.mk [] _), h | .array _ (_ :: _) _, h
  | .paren (.mk (_ :: _) .none), h => by simp [arrPtr] at h

/-- The elaborator takes from a parameter's declarator of the fragment
the keywords `static`, `const`, `volatile` and `restrict` that `pstatic` takes (§6.7.6.3p7), and
nothing else (`pquals`). -/
theorem stripDirectQuals_pstatic {sz : Ast.Expr → Option Int} :
    ∀ (dd : Ast.DirectDecl) {t : CType} {x : String} {T : CType},
      ldirect sz t (pstatic dd) = some (x, T) →
      stripDirectQuals dd = (pstatic dd, pquals dd) ∧
        (pquals dd).all (fun k => k == "static" || k == "const" || k == "volatile" || k == "restrict") = true
  | .ident _, _, _, _, _ => by simp [pstatic, stripDirectQuals, pquals]
  | .array d q so, t, x, T, h => by
    cases d with
    | ident y =>
      by_cases hc : (q.all (fun k => k == "static" || k == "const" || k == "volatile" || k == "restrict") &&
          (so.isSome || !q.contains "static")) = true
      · have hp : pstatic (.array (.ident y) q so) = .array (.ident y) [] so := by
          rw [pstatic.eq_1, ite_eq_left (by simpa [isIdent, Bool.and_assoc] using hc)]
        rw [hp]
        exact ⟨by simp [stripDirectQuals, bareDecl, pquals, isIdent],
          by simpa [pquals, isIdent] using (Bool.and_eq_true_iff.1 hc).1⟩
      · have hp : pstatic (.array (.ident y) q so) = .array (.ident y) q so := by
          rw [pstatic.eq_1, ite_eq_right (by simpa [isIdent, Bool.and_assoc] using hc)]
          rfl
        rw [hp] at h
        rcases ldirect_array h with ⟨_, _, rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hc
    | array d' q' so' =>
      have hp : pstatic (.array (.array d' q' so') q so) = .array (pstatic (.array d' q' so')) q so := by
        rw [pstatic.eq_1, ite_eq_right (by simp [isIdent])]
      have hpq : pquals (.array (.array d' q' so') q so) = pquals (.array d' q' so') := by
        rw [pquals]; simp [isIdent]
      rw [hp] at h ⊢
      rw [hpq]
      rcases ldirect_array h with ⟨_, _, rfl, -, -, -, h'⟩ | ⟨-, -, hd, -⟩
      · obtain ⟨h1, h2⟩ := stripDirectQuals_pstatic _ h'
        refine ⟨?_, h2⟩
        rw [stripDirectQuals]
        simp [bareDecl, h1]
      · rw [pstatic.eq_1] at hd
        split at hd <;> cases hd
    | none =>
      rw [pstatic.eq_1, ite_eq_right (by simp [isIdent])] at h
      rcases ldirect_array h with ⟨_, _, -, -, -, -, h'⟩ | ⟨-, -, hd, -⟩
      · rw [pstatic.eq_2 _ (fun _ _ _ h => by cases h)] at h'
        simp [ldirect] at h'
      · cases hd
    | paren _ =>
      rw [pstatic.eq_1, ite_eq_right (by simp [isIdent])] at h
      rcases ldirect_array h with ⟨_, _, -, -, -, -, h'⟩ | ⟨-, -, hd, -⟩
      · rw [pstatic.eq_2 _ (fun _ _ _ h => by cases h)] at h'
        simp [ldirect] at h'
      · cases hd
    | func _ _ _ =>
      rw [pstatic.eq_1, ite_eq_right (by simp [isIdent])] at h
      rcases ldirect_array h with ⟨_, _, -, -, -, -, h'⟩ | ⟨-, -, hd, -⟩
      · rw [pstatic.eq_2 _ (fun _ _ _ h => by cases h)] at h'
        simp [ldirect] at h'
      · cases hd
  | .none, _, _, _, h | .paren _, _, _, _, h | .func .., _, _, _, h => by
    simp [pstatic, ldirect] at h

theorem pstatic_array (d : Ast.DirectDecl) (q : List String) (so : Option Ast.Expr) :
    ∃ d' q' so', pstatic (.array d q so) = .array d' q' so' := by
  rw [pstatic.eq_1]
  split
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-- The elaborator on a parameter declaration of a pointer to a function,
`T (*x)(params)`, of the fragment (`lprotoDecl`, §6.7.6.1, §6.7.6.3p8):
the identifier, which is then in scope, and the pointer to the function type.
It is proved after the function declarations (`fnPtrElab_ok`, in
`safecc.Front.Sem.ElabProto`), on which it rests. -/
def FnPtrElab : Prop :=
  ∀ (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (ptrs : List (List String)) (x : String) (pps : List Ast.Param)
    (r : CType) (tys : List CType) (rest : List Ast.Param) (n : Nat) (s s' : Elab.St)
    (res : List (Option String × QType)), TdShape td → TagsOk st s → TdOk td s.ids →
    lprotoDecl st td (lnoReg specs) (.mk ptrs (.func (.ident x) pps false)) = some (x, r, tys) →
    elabParams (n + 1) (.mk specs (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) :: rest) s =
      .ok (res, s') →
    ∃ s1 res', bindParam (some x) { ty := .pointer {} (.function r tys false) } s = .ok ((), s1) ∧
      elabParams n rest s1 = .ok (res', s') ∧
      res = (some x, { ty := .pointer {} (.function r tys false) }) :: res'

/-- The elaborator on the declaration specifiers of a parameter of the
fragment, `register` first or not (`lnoReg`, §6.7.6.3p2): the type they name,
and a storage-class specifier that a parameter may have. -/
theorem elabSpecs_reg {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Qual} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : ∃ ps, lbaseP st td (lnoReg specs) ps = some (t0, c0)) (ht : TagsOk st s)
    (htd : TdOk td s.ids) (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ ∃ sg, info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := sg } ∧
      (sg = none ∨ sg = some "register") := by
  obtain ⟨ps, hb⟩ := hb
  by_cases e : ∃ ss, specs = .storage "register" :: ss
  · obtain ⟨ss, rfl⟩ := e
    obtain ⟨h1, h2⟩ := elabSpecs_stor (k := "register") (by decide) hb ht htd h
    exact ⟨h1, _, h2, .inr rfl⟩
  · have e' : lnoReg specs = specs := by
      unfold lnoReg
      split
      · rename_i ss; exact absurd ⟨ss, rfl⟩ e
      · rfl
    rw [e'] at hb
    obtain ⟨h1, h2⟩ := elabSpecs_lbaseP hb ht htd h
    exact ⟨h1, _, h2, .inl rfl⟩

/-- A parameter may have no storage-class specifier or `register`
(§6.7.6.3p2). -/
theorem regMatch {α : Type} {sg : Option String} (hsg : sg = none ∨ sg = some "register") {A : E α}
    {B : String → E α} {s : Elab.St} {r : Except String (α × Elab.St)}
    (h : (match sg with
      | none => A
      | some "register" => A
      | some k => B k) s = r) : A s = r := by
  rcases hsg with rfl | rfl <;> exact h

/-- What the elaborator has of a parameter of the fragment (`lparam`): the
identifier and the type of the object (§6.9.1p7, §6.7.3p6). -/
def paramQ (p : String × CType × Qual) : Option String × QType :=
  (some p.1, { ty := p.2.1, const := p.2.2.const, volatile := p.2.2.volatile })

/-- The elaborator on the parameter declaration of a function
definition of the fragment (§6.7.6.3p7): the identifiers, which are in
scope after it, and their types. -/
theorem elabParams_ok {st : String → Option (CompositeKind × String)}
    (hs : Sane dm) (hfp : FnPtrElab) :
    ∀ (ps : List Ast.Param) (ec : String → Option Int) (td : String → Option (CType × Qual))
      (L : List (String × CType × Qual)) (n : Nat) (s s' : Elab.St)
      (r : List (Option String × QType)), TdShape td → IceAgrees dm (PEnv.ofEcs ec) s →
    lparamL dm st ec td ps = some L → TagsOk st s → TdOk td s.ids → s.ids ≠ [] → elabParams n ps s = .ok (r, s') →
    ParamsIn s s' ∧ r = L.map paramQ
  | [], _, _, L, n, s, s', r, _, _, hm, _, _, hne, h => by
    simp only [lparamL, Option.some.injEq] at hm
    subst hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
      simp only [elabParams, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2 ▸ .refl hne, by simp [h.1]⟩
  | p :: ps, ec, td, L, n, s, s', r, hsh, hdm, hm, ht, htd, hne, h => by
    simp only [lparamL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨⟨x, t, cq⟩, hp, L', hL', rfl⟩ := hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
    -- a function, or a pointer to an array: the declarator gives the type, which is adjusted
    have more : ∀ (specs : List Ast.Spec) (d : Ast.Declarator) (t0 : CType) (c0 : Qual) (T : QType),
        p = .mk specs d → (∃ ps, lbaseP st td (lnoReg specs) ps = some (t0, c0)) →
        stripArrayQuals d = (d, []) → stripCount d = d →
        (∀ (n : Nat) (di : DeclInfo) (s' : Elab.St),
          elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s = .ok (di, s') →
          s' = s ∧ di.name = some x ∧ di.ty = T) →
        adjustParam T = { ty := t, const := cq.const, volatile := cq.volatile } →
        ParamsIn s s' ∧ r = ((x, t, cq) :: L').map paramQ := by
      intro specs d t0 c0 T hpe hb hsq hsc hdi hadj
      subst hpe
      rw [elabParams] at h
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
      obtain ⟨rfl, sg, rfl, hsg⟩ := elabSpecs_reg hb ht htd h1
      simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
      replace h := regMatch hsg h
      simp only [hsq, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
        List.findSome?_nil, Option.isSome_none, hsc, List.isEmpty_nil] at h
      obtain ⟨di, s2, h2, h4⟩ := stbind_ok h
      clear h
      obtain ⟨rfl, hn, hty⟩ := hdi _ _ _ h2
      obtain ⟨_, sb, hbp, h⟩ := stbind_ok h4
      clear h4
      rw [hn, hty, hadj] at hbp
      obtain ⟨kb, tb, db, ib⟩ := bindParam_ok hne hbp
      obtain ⟨r', s3, h3, h⟩ := stbind_ok h
      obtain ⟨k3, rfl⟩ := elabParams_ok hs hfp ps _ _ L' n _ s3 r' (hsh.hide _) (ib _ _ hdm) hL' (tb _ ht) (db _ htd)
        kb.ne h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨kb.trans k3, by simp only [List.map_cons, paramQ, hn, hty, hadj]⟩
    rcases lparam_cases hp with hp | ⟨specs, ptrs, pps, rt, tys, rfl, hl, he⟩ |
      ⟨specs, ptrs, dd, q, u, c, rfl, harr, hl, he⟩
    rotate_left
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨t0, c0, -, hb, hpt, hps, rfl⟩ := lprotoDecl_fixed hl
      refine more specs _ t0 c0 { ty := .function (ptrDecl (t0, c0) ptrs).1 tys false } rfl hb.lbaseP (by simp [stripArrayQuals, stripDirectQuals])
        (by simp [stripCount, bareDecl]) (fun n di s' h1 => ?_) rfl
      have hva : (false && tys.isEmpty) = false := rfl
      obtain ⟨h1, h2, h3, -⟩ := elabDeclarator_proto hsh (hb.baseTy hsh) hpt hps hva ht htd h1
      exact ⟨h1, h2, h3⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨qs, t0, c0, hb, hd⟩ := ldeclr_elab hl
      obtain ⟨h1, h2⟩ := stripDirectQuals_arrPtr harr
      refine more specs _ t0 c0 { ty := .pointer q u, const := cq.const, volatile := cq.volatile } rfl ⟨qs, hb⟩
        (by simp [stripArrayQuals, h1]) (by simp [stripCount, h2]) (fun n di s' h1 => ?_) (by simp [adjustParam])
      obtain ⟨hs1, rfl⟩ := hd s (sizeOk_lsize hs hdm) ht htd _ _ _ h1
      exact ⟨hs1, rfl, rfl⟩
    rcases lparam1_cases hp with hp' | ⟨specs, ptrs, pps, rt, tys, rfl, hl, he⟩
    rotate_left
    · obtain ⟨sb, res', hb, h1, rfl⟩ := hfp st td specs ptrs x pps rt tys ps n s s' r hsh ht htd hl h
      obtain ⟨kb, tb, db, ib⟩ := bindParam_ok hne hb
      obtain ⟨k3, rfl⟩ := elabParams_ok hs hfp ps _ _ L' n _ s' res' (hsh.hide _) (ib _ _ hdm) hL' (tb _ ht) (db _ htd)
        kb.ne h1
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨kb.trans k3, rfl⟩
    obtain ⟨specs, ptrs, t0, c0, hb, hq, hcase⟩ := hp'
    dsimp only at hcase
    rcases hcase with ⟨ptrs0, rfl, rfl, hc, hlq⟩ | ⟨d, q, sz, e, len, rfl, hsc, hd, rfl, rfl⟩
    · rw [elabParams] at h
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
      obtain ⟨rfl, sg, rfl, hsg⟩ := elabSpecs_reg ⟨_, hb⟩ ht htd h1
      simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
      replace h := regMatch hsg h
      have hsq : stripArrayQuals (.mk ptrs0 (.ident x)) = (.mk ptrs0 (.ident x), []) := by
        simp [stripArrayQuals, stripDirectQuals]
      simp only [hsq, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
        List.findSome?_nil, Option.isSome_none, stripCount_uncount, List.isEmpty_nil] at h
      generalize uncount ptrs0 = ptrs at h hq hb hc hlq
      obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabDeclarator_ptrs hq h2
      dsimp only at h
      obtain ⟨_, sb, hbp, h⟩ := stbind_ok h
      obtain ⟨kb, tb, db, ib⟩ := bindParam_ok hne hbp
      obtain ⟨r', s3, h3, h⟩ := stbind_ok h
      obtain ⟨k3, rfl⟩ := elabParams_ok hs hfp ps _ _ L' n _ s3 r' (hsh.hide _) (ib _ _ hdm) hL' (tb _ ht) (db _ htd)
        kb.ne h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨kb.trans k3, ?_⟩
      rw [ptrQ_fold _ _ _ hq]
      simp only [List.map_cons, List.cons.injEq, and_true, paramQ]
      rw [ladjust_adjust hc (lbaseP_shape hsh hb), hlq]
    · rw [elabParams] at h
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
      obtain ⟨rfl, sg, rfl, hsg⟩ := elabSpecs_reg ⟨_, hb⟩ ht htd h1
      simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
      replace h := regMatch hsg h
      obtain ⟨hs1, hs2⟩ := stripDirectQuals_pstatic _ hd
      obtain ⟨d', q', so', hda⟩ := pstatic_array d q sz
      have hsq : stripArrayQuals (.mk ptrs (.array d q sz)) =
          (.mk ptrs (pstatic (.array d q sz)), pquals (.array d q sz)) := by
        simp only [stripArrayQuals, hs1]
      have hsc' : stripCount (.mk ptrs (pstatic (.array d q sz))) =
          .mk ptrs (pstatic (.array d q sz)) := by
        rw [hda]; simp [stripCount, bareDecl]
      generalize pquals (.array d q sz) = qq at hsq hs2 ⊢
      have hqq : qq.contains "_Atomic" = false ∧ Ast.countOf qq = none := by
        have hk : ∀ k ∈ qq, k = "static" ∨ k = "const" ∨ k = "volatile" ∨ k = "restrict" := by
          simpa [List.all_eq_true, or_assoc] using hs2
        refine ⟨?_, ?_⟩
        · simp only [List.contains_eq_mem, decide_eq_false_iff_not]
          intro hm
          rcases hk _ hm with e | e | e | e <;> exact absurd e (by decide)
        · unfold Ast.countOf
          rw [List.findSome?_eq_none_iff]
          intro k hm
          rcases hk k hm with rfl | rfl | rfl | rfl <;> decide
      simp only [hsq, hqq, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hsc'] at h
      obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
      have hd' : ldirect (lsize dm ec) ((ptrs.foldl ptrQ { ty := t0, const := c0.const, volatile := c0.volatile }).ty)
          (pstatic (.array d q sz)) = some (x, .array e len) := by
        rw [ptrQ_fold _ _ _ hq]; exact hd
      obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect (sizeOk_lsize hs hdm) hq hd' h2
      dsimp only at h
      obtain ⟨_, sb, hbp, h⟩ := stbind_ok h
      obtain ⟨kb, tb, db, ib⟩ := bindParam_ok hne hbp
      obtain ⟨r', s3, h3, h⟩ := stbind_ok h
      obtain ⟨k3, rfl⟩ := elabParams_ok hs hfp ps _ _ L' n _ s3 r' (hsh.hide _) (ib _ _ hdm) hL' (tb _ ht) (db _ htd)
        kb.ne h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨kb.trans k3, ?_⟩
      rw [ptrQ_fold _ _ _ hq]
      cases qq with
      | nil => simp [adjustParam, paramQ]
      | cons k qq =>
        simp only [adjustParam, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, paramQ]

/-- The storage-class specifier of a function definition of the fragment:
`static`, where it comes first (`lnoStatic`, §6.7.1, §6.2.2p3), or none. -/
def lstg : List Ast.Spec → Option String
  | .storage "static" :: _ => some "static"
  | _ => none

theorem lnoStatic_cases (specs : List Ast.Spec) :
    (specs = .storage "static" :: lnoStatic specs ∧ lstg specs = some "static") ∨
      (lnoStatic specs = specs ∧ lstg specs = none) := by
  unfold lnoStatic lstg
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i h
    refine .inr ⟨rfl, ?_⟩
    split
    · rename_i ss
      exact absurd rfl (h ss)
    · rfl

/-- The declaration specifiers of a function definition of the fragment,
`static` first or not (`lnoStatic`), give the return type, with the
storage-class specifier `lstg`, and nothing else (§6.7.1, §6.9.1p2). -/
theorem elabSpecs_retS {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Qual} {ptrs : List (List String)} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : lbaseP st td (lnoStatic specs) ptrs = some (t0, c0)) (ht : TagsOk st s)
    (htd : TdOk td s.ids) (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := lstg specs } ∧
      (lstg specs = none ∨ lstg specs = some "static") := by
  rcases lnoStatic_cases specs with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2]
    rw [e1] at h
    obtain ⟨h1, h2⟩ := elabSpecs_stor (k := "static") (by decide) hb ht htd h
    exact ⟨h1, h2, .inr rfl⟩
  · rw [e1] at hb
    rw [e2]
    obtain ⟨h1, h2⟩ := elabSpecs_lbaseP hb ht htd h
    exact ⟨h1, h2, .inl rfl⟩

theorem lfunDecl_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {ret : CType} {params : List (String × CType)}
    {cs : List (String × Qual)} (h : lfunDecl dm ec st td specs d = some (x, ret, params, cs)) :
    ∃ L, lpsplit L = (params, cs) ∧ ((∃ ptrs pps va t0 c0, d = .mk ptrs (.func (.ident x) pps va) ∧ RetSpecs st td specs t0 c0 ptrs ∧
      ptrs.all pquOk = true ∧ lparamsV dm ec st td va pps = some L ∧
      ret = (ptrDecl (t0, c0) ptrs).1) ∨
    ∃ ptrs q qs pps pps' ft,
      d = .mk ptrs (.func (.paren (.mk (q :: qs) (.func (.ident x) pps false))) pps' false) ∧
      lfnTy st td specs ptrs pps' = some ft ∧ (q :: qs).all pquOk = true ∧
      lparamsV dm ec st td false pps = some L ∧ ret = (ptrDecl (ft, {}) (q :: qs)).1) := by
  unfold lfunDecl at h
  split at h
  · rename_i ptrs x' pps va
    rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, c0⟩ <;> rw [hb] at h <;> dsimp only at h
    · split at h
      · rename_i hp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
        obtain ⟨hv, rfl⟩ := hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        exact ⟨ps, he, .inl ⟨[], pps, va, .void, {}, rfl, .inr ⟨hv, rfl, rfl, rfl⟩, rfl, hps, rfl⟩⟩
      · cases h
    · split at h
      · rename_i hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        simp only [Bool.and_eq_true] at hp
        exact ⟨ps, he, .inl ⟨ptrs, pps, va, t0, c0, rfl, .inl ⟨hb, hp.2⟩, hp.1, hps, rfl⟩⟩
      · cases h
  · split at h
    · rename_i hf
      split at h
      · rename_i hq
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        exact ⟨ps, he, .inr ⟨_, _, _, _, _, _, rfl, hf, (Bool.and_eq_true_iff.1 hq).1, by rw [lparamsV, hps]; rfl, rfl⟩⟩
      · cases h
    · cases h
  · cases h

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => by cases ha
  | x :: l, L, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, L', hL', -⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hb⟩
    · exact mapM_mem hL' a ha

theorem lparam_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {p : Ast.Param}
    {xt : String × CType × Qual} (h : lparam dm ec st td p = some xt) :
    ∃ specs d, p = .mk specs d ∧ specs ≠ [] ∧ baseTy xt.2.1 = true := by
  have hproto : ∀ {ptrs : List (List String)} {x : String} {pps : List Ast.Param} {r : String × CType × List CType},
      lprotoDecl st td [] (.mk ptrs (.func (.ident x) pps false)) = some r → False := by
    intro ptrs x pps r hl
    unfold lprotoDecl at hl
    rcases hb : lbaseP st td [] ptrs with _ | tc
    · simp [hb, voidSpecs] at hl
    · exact lbaseP_ne_nil hb
  rcases lparam_cases h with h | ⟨specs, ptrs, pps, r, tys, rfl, hl, he⟩ | ⟨specs, ptrs, dd, q, t, c, rfl, -, hl, he⟩
  rotate_left
  · exact ⟨_, _, rfl, fun e => by subst e; exact hproto hl, by rw [he]; rfl⟩
  · refine ⟨_, _, rfl, fun e => ?_, by rw [he]; rfl⟩
    subst e
    obtain ⟨_, _, _, hb, -⟩ := ldeclr_elab hl
    exact lbaseP_ne_nil hb
  rcases lparam1_cases h with h' | ⟨specs, ptrs, pps, r, tys, rfl, hl, he⟩
  rotate_left
  · refine ⟨_, _, rfl, ?_, by rw [he]; rfl⟩
    rintro rfl
    change lprotoDecl st td [] _ = _ at hl
    unfold lprotoDecl at hl
    rcases hb : lbaseP st td [] ptrs with _ | tc
    · simp [hb, voidSpecs] at hl
    · exact lbaseP_ne_nil hb
  obtain ⟨specs, ptrs, t0, c0, hb, -, hcase⟩ := h'
  have hne : specs ≠ [] := by
    rintro rfl
    exact lbaseP_ne_nil hb
  rcases hcase with ⟨_, rfl, -, he, -⟩ | ⟨_, _, _, _, _, rfl, -, -, he, -⟩
  · exact ⟨_, _, rfl, hne, ladjust_baseTy he (lbaseP_shape hsh hb)⟩
  · exact ⟨_, _, rfl, hne, by rw [he]; rfl⟩

theorem lparamL_props {st : String → Option (CompositeKind × String)}
    :
    ∀ {pps : List Ast.Param} {ec : String → Option Int} {td : String → Option (CType × Qual)}
      {params : List (String × CType × Qual)}, TdShape td →
    lparamL dm st ec td pps = some params → pps.length = params.length ∧
      (∀ xt ∈ params, baseTy xt.2.1 = true) ∧ ∀ p ∈ pps, ∃ specs d, p = .mk specs d ∧ specs ≠ []
  | [], _, _, params, _, h => by
    simp only [lparamL, Option.some.injEq] at h
    subst h; simp
  | p :: pps, _, _, params, hsh, h => by
    simp only [lparamL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨xt, hp, L', hL', rfl⟩ := h
    obtain ⟨hl, ht, hs⟩ := lparamL_props (hsh.hide _) hL'
    obtain ⟨specs, d, rfl, hne, hb⟩ := lparam_some hsh hp
    refine ⟨by simp [hl], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb
      · exact ht a ha
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, _, rfl, hne⟩
      · exact hs a ha

/-- A parameter type list of the fragment is not an identifier list. -/
theorem lparams_identList {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {pps : List Ast.Param}
    {params : List (String × CType × Qual)} (h : lparams dm ec st td pps = some params) :
    Ast.identList? pps = none ∧ pps.isEmpty = false := by
  unfold lparams at h
  split at h
  · cases h
  · exact ⟨rfl, rfl⟩
  · rename_i hne _
    obtain ⟨-, -, hs⟩ := lparamL_props hsh h
    cases pps with
    | nil => exact absurd rfl hne
    | cons p pps =>
      refine ⟨?_, rfl⟩
      obtain ⟨specs, d, rfl, hsp⟩ := hs _ (List.mem_cons_self ..)
      simp only [Ast.identList?, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.mapM_cons, Option.bind_eq_bind]
      cases specs with
      | nil => exact absurd rfl hsp
      | cons _ _ => rfl

theorem lparamsV_identList {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {va : Bool} {pps : List Ast.Param}
    {params : List (String × CType × Qual)} (h : lparamsV dm ec st td va pps = some params) :
    Ast.identList? pps = none ∧ pps.isEmpty = false := by
  obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
  exact lparams_identList hsh h

/-- A new scope declares no enumeration constant. -/
theorem IceAgrees.push {s : Elab.St} (h : IceAgrees dm (PEnv.ofEcs ec) s) :
    IceAgrees dm (PEnv.ofEcs ec) { s with ids := [] :: s.ids, tags := [] :: s.tags } :=
  ⟨h.dm, fun x v hx => by simpa [List.findSome?_cons] using h.enum x v hx,
    fun _ _ _ h => by simp [PEnv.ofEcs] at h⟩

/-- The elaborator on the parameter type list of a function definition
of the fragment, in its scope (§6.2.1p4): the state after it is the one
before. -/
theorem inScope_params {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {pps : List Ast.Param}
    {L : List (String × CType × Qual)} {n : Nat} {s s' : Elab.St}
    {r : List (Option String × QType)} (hs : Sane dm) (hfp : FnPtrElab)
    (hdm : IceAgrees dm (PEnv.ofEcs ec) s) (hsh : TdShape td)
    (hps : lparams dm ec st td pps = some L) (ht : TagsOk st s) (htd : TdOk td s.ids)
    {sc : Scope} (h : paramList (elabParams n pps) s = .ok ((r, sc), s')) :
    s' = s ∧ sc = {} ∧ ((r = [(none, { ty := .void })] ∧ L = []) ∨
      r = L.map paramQ) := by
  obtain ⟨s1, h1, rfl, rfl⟩ := paramList_ok h
  have ht' : TagsOk st { s with ids := [] :: s.ids, tags := [] :: s.tags } :=
    fun tg k c h' => ht tg k c h'
  have key : ParamsIn { s with ids := [] :: s.ids, tags := [] :: s.tags } s1 ∧
      ((r = [(none, { ty := .void })] ∧ L = []) ∨
        r = L.map paramQ) := by
    unfold lparams at hps
    split at hps
    · cases hps
    · cases hps
      obtain ⟨e1, e2⟩ := elabParams_void h1
      exact ⟨by rw [e1]; exact .refl (by simp), .inl ⟨e2, rfl⟩⟩
    · obtain ⟨e1, e2⟩ := elabParams_ok hs hfp _ _ _ _ _ { s with ids := [] :: s.ids, tags := [] :: s.tags }
        _ _ hsh hdm.push hps ht' htd.push (by simp) h1
      exact ⟨e1, .inr e2⟩
  exact ⟨key.1.leave.1, key.1.leave.2, key.2⟩

/-- The elaborator on the declarator of a function definition of the
fragment (§6.7.6.3, §6.9.1p2): the identifier, the function type with
a prototype, and the parameters, with no `__counted_by`. -/
theorem elabDeclarator_fun {st : String → Option (CompositeKind × String)}
    {ptrs : List (List String)} {x : String} {pps : List Ast.Param} {t0 : CType} {c0 : Qual}
    {L : List (String × CType × Qual)} {va : Bool} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Qual)} (hsh : TdShape td)
    (hbt : (baseTy (ptrDecl (t0, c0) ptrs).1 || (ptrDecl (t0, c0) ptrs).1 == .void) = true)
    (hpt : ptrs.all pquOk = true)
    (hs : Sane dm) (hfp : FnPtrElab) (hdm : IceAgrees dm (PEnv.ofEcs ec) s)
    (hps : lparamsV dm ec st td va pps = some L) (ht : TagsOk st s)
    (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs (.func (.ident x) pps va)) s =
      .ok (di, s')) :
    s' = s ∧ ∃ cs, di = {
      name := some x
      ty := { ty := .function (ptrDecl (t0, c0) ptrs).1 (L.map (·.2.1)) false }
      params := some (L.map paramQ)
      counts := cs } := by
  have hq := hpt
  obtain ⟨L0, hps0, hva⟩ := Option.bind_eq_some_iff.1 hps
  clear hps
  have hne' := lellipsis_ne hva
  obtain rfl := lellipsis_some hva
  have hps := hps0
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc (ptrDecl (t0, c0) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, c0) ptrs).1 <;> simp [baseTy, isFunc]
  obtain ⟨hid, hne⟩ := lparams_identList hsh hps
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  generalize (ptrDecl (t0, c0) ptrs).1 = r at h hbt ⊢
  cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq] at hbt <;> dsimp only at h <;>
  · rcases h1 : paramList (elabParams n pps) s with _ | ⟨⟨r, sc⟩, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, rfl, hr⟩ := inScope_params hs hfp hdm hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : ∀ L : List (String × CType × Qual), (∀ xt ∈ L, baseTy xt.2.1 = true) →
        ((L.map paramQ).any fun x => x.snd.ty == CType.void) = false := by
      intro L hL
      rw [List.any_eq_false]
      intro a ha
      obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ha
      have := hL xt hxt
      revert this; unfold paramQ; cases xt.2.1 <;> simp [baseTy]
    have hbase : ∀ xt ∈ L0, baseTy xt.2.1 = true := by
      unfold lparams at hps
      split at hps
      · cases hps
      · cases hps; simp
      · exact (lparamL_props hsh hps).2.1
    split at h
    · have hp0 : L0 = [] := by
        rcases hr with ⟨-, h⟩ | h
        · exact h
        · rcases L0 with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp [paramQ] at h
      subst hp0
      cases n with
      | zero =>
        obtain ⟨_, h1, -⟩ := paramList_ok h1
        rw [elabParams] at h1; exact absurd h1 err_ok
      | succ n =>
        simp only [List.any_nil, show (va && ([] : List (Option String × QType)).isEmpty) = false from hne', Bool.false_eq_true, ↓reduceIte, elabDirect,
          Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨cs, s2⟩, h2, h⟩ := bind_ok.1 h
        cases paramCounts_keep h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, cs, by cases va <;> simp [paramQ, Function.comp_def]⟩
    · rename_i hn'
      obtain rfl : r = L0.map paramQ := by
        rcases hr with ⟨rfl, -⟩ | h
        · exact (hn' rfl).elim
        · exact h
      cases n with
      | zero =>
        obtain ⟨_, h1, -⟩ := paramList_ok h1
        rw [elabParams] at h1; exact absurd h1 err_ok
      | succ n =>
        simp only [List.isEmpty_map, hne', Bool.false_eq_true, ↓reduceIte, hv _ hbase, elabDirect,
          Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨cs, s2⟩, h2, h⟩ := bind_ok.1 h
        cases paramCounts_keep h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, cs, by cases va <;> simp [paramQ, Function.comp_def]⟩

/-! ## The function definition -/

theorem stripIdents_fun {ptrs : List (List String)} {x : String} {pps : List Ast.Param} {va : Bool}
    (h : Ast.identList? pps = none) :
    stripIdents (.mk ptrs (.func (.ident x) pps va)) = (.mk ptrs (.func (.ident x) pps va), none) := by
  simp [stripIdents, stripDirectIdents, Parse.isJustName, h]

theorem nodup_map_eq {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, hn, a, b, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd e.symm (hn.1 b hb')
    · exact absurd e (hn.1 a ha')
    · exact nodup_map_eq hn.2 ha' hb' e

/-- A member of a list of distinct names is what its name finds. -/
theorem lookup_map_mem {β : Type} : ∀ {L : List (String × CType × β)} {p : String × CType × β},
    (L.map (·.1)).Nodup → p ∈ L → (L.map fun p => (p.1, p.2.2)).lookup p.1 = some p.2.2
  | [], _, _, h => by cases h
  | a :: L, p, hn, hp => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · rename_i he
      have : a = p := nodup_map_eq hn (List.mem_cons_self ..) hp (by simpa using (beq_iff_eq.1 he).symm)
      rw [this]
    · rename_i he
      rcases List.mem_cons.1 hp with rfl | hp
      · simp at he
      · exact lookup_map_mem (List.nodup_cons.1 hn).2 hp

/-- The elaborator on the declarator of a function definition of the
fragment (`lfunDecl`, §6.9.1p2): it has no identifier list (§6.9.1p6), and,
from the type the specifiers name, it gives the identifier, the function
type and the parameters. -/
theorem lfunDecl_elab {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) (hs : Sane dm) (hfp : FnPtrElab)
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType}
    {params : List (String × CType)} {cs : List (String × Qual)}
    (h : lfunDecl dm ec st td specs d = some (x, ret, params, cs)) (hnd : (params.map (·.1)).Nodup) :
    stripIdents d = (d, none) ∧ ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      ∀ n s di s', IceAgrees dm (PEnv.ofEcs ec) s → TagsOk st s → TdOk td s.ids →
        elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s = .ok (di, s') →
        s' = s ∧ ∃ cn, di = {
          name := some x
          ty := { ty := .function ret (params.map (·.2)) false }
          params := some (params.map fun xt => (some xt.1, { ty := xt.2, const := (pqual cs xt.1).const, volatile := (pqual cs xt.1).volatile }))
          counts := cn } := by
  obtain ⟨L, hL, hcase⟩ := lfunDecl_some h
  simp only [lpsplit, Prod.mk.injEq] at hL
  obtain ⟨rfl, rfl⟩ := hL
  have e1 : ((L.map fun p => (p.1, p.2.1)).map (·.2)) = L.map (·.2.1) := by simp [Function.comp_def]
  have e2 : ((L.map fun p => (p.1, p.2.1)).map fun xt => ((some xt.1 : Option String),
      ({ ty := xt.2, const := (pqual (L.map fun p => (p.1, p.2.2)) xt.1).const
         volatile := (pqual (L.map fun p => (p.1, p.2.2)) xt.1).volatile } : QType))) = L.map paramQ := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have : pqual (L.map fun p => (p.1, p.2.2)) p.1 = p.2.2 := by
      have hn : (L.map (·.1)).Nodup := by simpa [Function.comp_def] using hnd
      rw [pqual, lookup_map_mem hn hp]; rfl
    show (some p.1, ({ ty := p.2.1, const := _, volatile := _ } : QType)) = _
    rw [this]
    rfl
  rw [e1, e2]
  rcases hcase with ⟨ptrs, pps, va, t0, c0, rfl, hb, hpt, hps, rfl⟩ |
    ⟨ptrs, q, qs, pps, pps', ft, rfl, hf, hqs, hps, rfl⟩
  · obtain ⟨hid, -⟩ := lparamsV_identList hsh hps
    obtain ⟨ps, hb'⟩ := hb.lbaseP
    exact ⟨stripIdents_fun hid, ps, t0, c0, hb', fun n s di s' hic ht htd h1 =>
      elabDeclarator_fun hsh (hb.baseTy hsh) hpt hs hfp hic hps ht htd h1⟩
  · obtain ⟨hid, -⟩ := lparamsV_identList hsh hps
    obtain ⟨ps, t0, c0, hb, hD, hbt⟩ := elabDeclarator_retFn (q := q) (qs := qs)
      (dd := .func (.ident x) pps false) hf
    refine ⟨?_, ps, t0, c0, hb, fun n s di s' hic ht htd h1 => ?_⟩
    · simp [stripIdents, stripDirectIdents, Parse.isJustName, hid]
    · obtain ⟨n', h2⟩ := hD n s di s' ht htd h1
      exact elabDeclarator_fun hsh hbt hqs hs hfp hic hps ht htd h2

/-- The elaborator on the declarator of a function with an empty list (§6.7.6.3p14): the function type has no prototype,
and a definition has no parameters. -/
theorem elabDeclarator_fun0 {ptrs : List (List String)} {x : String} {t0 : CType} {c0 : Qual} {n : Nat}
    {s s' : Elab.St} {di : DeclInfo}
    (hbt : (baseTy (ptrDecl (t0, c0) ptrs).1 || (ptrDecl (t0, c0) ptrs).1 == .void) = true)
    (hq : ptrs.all pquOk = true)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs (.func (.ident x) [] false)) s =
      .ok (di, s')) :
    s' = s ∧ di = {
      name := some x
      ty := { ty := .function (ptrDecl (t0, c0) ptrs).1 [] true }
      params := some [] } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc (ptrDecl (t0, c0) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, c0) ptrs).1 <;> simp [baseTy, isFunc]
  have hid : (Ast.identList? []).isSome = false := rfl
  simp only [hf, hid, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
  generalize (ptrDecl (t0, c0) ptrs).1 = r at h hbt ⊢
  cases n with
  | zero =>
    cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at hbt <;>
    · dsimp only at h
      simp only [elabDirect, bind, StateT.bind, Except.bind] at h
      exact absurd h (by intro h; cases h)
  | succ n =>
    cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at hbt <;>
    · dsimp only at h
      simp only [elabDirect, Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

/-- The declarators that `lvoidPars` changes. -/
theorem lvoidPars_cases (d : Ast.Declarator) :
    (lnoProto d = false ∧ lvoidPars d = d) ∨
      (lnoProto d = true ∧ ∃ ptrs x, d = .mk ptrs (.func (.ident x) [] false)) ∨
      (lnoProto d = true ∧ ∃ ptrs qs x pps va,
        d = .mk ptrs (.func (.paren (.mk qs (.func (.ident x) [] false))) pps va)) := by
  unfold lvoidPars
  split
  · exact .inr (.inl ⟨rfl, _, _, rfl⟩)
  · exact .inr (.inr ⟨rfl, _, _, _, _, _, rfl⟩)
  · rename_i h1 h2
    refine .inl ⟨?_, rfl⟩
    unfold lnoProto
    split
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _ _ _ _ _)
    · rfl

/-- `lfunDecl_elab` for the declarator as it is written, with an empty list or not (`lvoidPars`): the function type has
a prototype, or none and there are no parameters (`lnoProto`). -/
theorem lfunDecl_elabV {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) (hs : Sane dm) (hfp : FnPtrElab)
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType}
    {params : List (String × CType)} {cs : List (String × Qual)}
    (h : lfunDecl dm ec st td specs (lvoidPars d) = some (x, ret, params, cs)) (hnd : (params.map (·.1)).Nodup) :
    (lnoProto d = true → params = []) ∧
    stripIdents d = (d, none) ∧ ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      ∀ n s di s', IceAgrees dm (PEnv.ofEcs ec) s → TagsOk st s → TdOk td s.ids →
        elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s = .ok (di, s') →
        s' = s ∧ ∃ cn, di = {
          name := some x
          ty := { ty := .function ret (params.map (·.2)) (lnoProto d) }
          params := some (params.map fun xt => (some xt.1, { ty := xt.2, const := (pqual cs xt.1).const, volatile := (pqual cs xt.1).volatile }))
          counts := cn } := by
  rcases lvoidPars_cases d with ⟨e1, e2⟩ | ⟨e1, ptrs, x', rfl⟩ | ⟨e1, ptrs, qs, x', pps, va, rfl⟩
  · rw [e2] at h
    rw [e1]
    exact ⟨fun h => (by cases h), lfunDecl_elab hsh hs hfp h hnd⟩
  · obtain ⟨L, hL, hcase⟩ := lfunDecl_some h
    rcases hcase with ⟨ptrs, pps, va, t0, c0, he, hb, hpt, hps, rfl⟩ | ⟨ptrs, q, qs, pps, pps', ft, he, -⟩
    · simp only [lvoidPars, Ast.Declarator.mk.injEq, Ast.DirectDecl.func.injEq, Ast.DirectDecl.ident.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      obtain rfl : L = [] := by simpa [lparamsV, lparams] using hps.symm
      simp only [lpsplit, List.map_nil, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      obtain ⟨ps, hb'⟩ := hb.lbaseP
      refine ⟨fun _ => rfl, stripIdents_fun rfl, ps, t0, c0, hb', fun n s di s' _ _ _ h1 => ?_⟩
      obtain ⟨rfl, rfl⟩ := elabDeclarator_fun0 (hb.baseTy hsh) hpt h1
      exact ⟨rfl, _, rfl⟩
    · simp [lvoidPars] at he
  · obtain ⟨L, hL, hcase⟩ := lfunDecl_some h
    rcases hcase with ⟨ptrs, pps, va, t0, c0, he, -⟩ | ⟨ptrs, q, qs, pps, pps', ft, he, hf, hqs, hps, rfl⟩
    · simp [lvoidPars] at he
    · simp only [lvoidPars, Ast.Declarator.mk.injEq, Ast.DirectDecl.func.injEq, Ast.DirectDecl.paren.injEq,
        Ast.DirectDecl.ident.injEq] at he
      obtain ⟨rfl, ⟨rfl, rfl, rfl, -⟩, rfl, rfl⟩ := he
      obtain rfl : L = [] := by simpa [lparamsV, lparams] using hps.symm
      simp only [lpsplit, List.map_nil, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      obtain ⟨ps, t0, c0, hb, hD, hbt⟩ := elabDeclarator_retFn (q := q) (qs := qs)
        (dd := .func (.ident _) [] false) hf
      refine ⟨fun _ => rfl, ?_, ps, t0, c0, hb, fun n s di s' _ ht htd h1 => ?_⟩
      · simp [stripIdents, stripDirectIdents, Parse.isJustName, Ast.identList?]
      · obtain ⟨n', h2⟩ := hD n s di s' ht htd h1
        obtain ⟨rfl, rfl⟩ := elabDeclarator_fun0 hbt hqs h2
        exact ⟨rfl, _, rfl⟩

theorem iteS_ok' {α : Type} {c : Prop} [Decidable c] {A B : E α} {s : Elab.St}
    {x : α × Elab.St} (h : (if c then A else B) s = .ok x) :
    (c ∧ A s = .ok x) ∨ (¬c ∧ B s = .ok x) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact .inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact .inr ⟨hc, h⟩

/-- The linkage of a function: its name in the core program; only the
identifiers with linkage change (§6.2.2). -/
theorem linkName_ok {x : String} {st : Option String} {isFun : Bool} {s s' : Elab.St} {c : Ident}
    (h : linkName x st isFun s = .ok (c, s')) :
    s' = s ∨ ∃ l, s' = { s with links := l } ∧ ∀ y, y ≠ x → l.lookup y = s.links.lookup y := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure] at h
  rcases hp : s.links.lookup x with _ | ⟨c', i⟩ <;> simp only [hp] at h
  · esimp h
    exact .inr ⟨_, h.2.symm, fun y hy => by
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 hy]⟩
  · esimp h
    rcases iteS_ok h with h | h
    · esimp h
      exact .inl h.2.symm
    · esimp h

theorem any_setIfInBounds {α : Type} (p : α → Bool) (a : Array α) (i : Nat) (v : α)
    (hv : ∀ h : i < a.size, p v = p a[i]) :
    (a.setIfInBounds i v).any p = a.any p := by
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
  constructor
  · rintro ⟨j, hj, hpj⟩
    have hj' : j < a.size := by rw [Array.size_setIfInBounds] at hj; exact hj
    refine ⟨j, hj', ?_⟩
    rw [Array.getElem_setIfInBounds] at hpj
    split at hpj
    · subst_vars; rw [← hv hj']; simpa using hpj
    · exact hpj
  · rintro ⟨j, hj, hpj⟩
    refine ⟨j, by rw [Array.size_setIfInBounds]; exact hj, ?_⟩
    rw [Array.getElem_setIfInBounds]
    split
    · subst_vars; rw [hv hj]; exact hpj
    · exact hpj

/-- The declaration of a function with a prototype: only the declarations
of functions change, and the names of the functions stay. -/
theorem declareFun_ok {x : String} {c : Ident} {ty : CType} {old : Option (List CType)} {s s' : Elab.St}
    {t : CType} {cs : List (Nat × Nat)}
    (h : declareFun x c ty true old true false false cs s =
      .ok (t, s')) :
    ∃ fs, s' = { s with funSigs := fs } ∧
      ∀ n, s.funSigs.any (·.name == n) = true → fs.any (·.name == n) = true := by
  unfold declareFun at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure] at h
  split at h
  · exact absurd h err_bind_ok
  rcases hf : s.funIdx c with _ | i <;> simp only [hf] at h
  · simp only [set, MonadStateOf.set
      ] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, rfl, fun n hn => ?_⟩
    simp only [Array.any_push, hn, Bool.true_or]
  · have hi : i < s.funSigs.size := by
      unfold Elab.St.funIdx at hf
      exact (Array.findIdx?_eq_some_iff_findIdx_eq.1 hf).1
    rcases iteS_ok' h with ⟨-, h⟩ | ⟨hc, h⟩
    · exact absurd h err_bind_ok
    rcases iteS_ok h with h | h
    · exact absurd h err_bind_ok
    rcases iteS_ok h with h | h
    · exact absurd h err_bind_ok
    esimp h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.not_eq_true'] at hc
    refine ⟨_, rfl, fun n hn => ?_⟩
    · rw [any_setIfInBounds _ _ _ _ (fun _ => ?_)]
      · exact hn
      · simp [hi]

/-- An object type of the fragment is complete for the elaborator, whose
types are those of the fragment (§6.2.5p1). -/
theorem isComplete_objTy (hs : PSane dm) {E : TypeEnv} (hpos : ∀ ci ∈ E, 0 < ci.size) {t : CType}
    (ht : objTy E t = true) {s : Elab.St} (hd : s.dm = dm) (hte : s.tenv = E) :
    isComplete t s = .ok (true, s) := by
  obtain ⟨a, h, -⟩ := objTy_size hs E hpos t ht
  rw [isComplete_eq, hd, hte, h]; rfl

/-- The elaborator's state after the parameters `l` are declared from
the state `s`: each gets a core name `c` that no object of the function
or of the program has (`localName`), and denotes its object
(§6.2.1p4, §6.9.1p9), with the qualifiers `cs` has for it (`pqual`, §6.7.3p6, p7);
`ps` are the core parameters. -/
def ParamsRun (cs : List (String × Qual)) : List (String × CType) → Elab.St → List (Ident × CType) → Elab.St → Prop
  | [], s, [], s' => s' = s
  | (x, t) :: l, s, (c, t') :: ps, s' => t' = t ∧ c ∉ s.used ∧ s.isGlobalName c = false ∧
      ∃ rg, ParamsRun cs l { s with
        used := c :: s.used
        ids := bindIds s.ids x (.var c { ty := t, const := (pqual cs x).const, volatile := (pqual cs x).volatile } false)
        registers := rg } ps s'
  | _, _, _, _ => False

theorem ParamsRun.frame {cs : List (String × Qual)} : ∀ {l : List (String × CType)} {s : Elab.St} {ps : List (Ident × CType)}
    {s' : Elab.St}, ParamsRun cs l s ps s' →
    ∃ u i r, s' = { s with used := u, ids := i, registers := r }
  | [], s, [], s', h => ⟨s.used, s.ids, s.registers, by rw [h]⟩
  | (x, t) :: l, s, (c, t') :: ps, s', h => by
    obtain ⟨-, -, -, rg, h⟩ := h
    obtain ⟨u, i, r, rfl⟩ := ParamsRun.frame h
    exact ⟨u, i, r, rfl⟩
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => h.elim

/-- The loop of `elabFun` on the parameters. -/
theorem forIn_params {γ : Type} {cs : List (String × Qual)} {k : Nat} {D : DataModel} {T : TypeEnv}
    {f : String × CType → List (Ident × CType) × List (Ident × CType) × List γ →
      E (ForInStep (List (Ident × CType) × List (Ident × CType) × List γ))} :
    ∀ (l : List (String × CType)), (∀ a ∈ l, ∀ (acc : List (Ident × CType)) s r s', acc.length < k →
      s.dm = D → s.tenv = T →
      f a (acc, [], []) s = .ok (r, s') → ∃ c rg, r = .yield (acc ++ [(c, a.2)], [], []) ∧
        c ∉ s.used ∧ s.isGlobalName c = false ∧
        s' = { s with
          used := c :: s.used
          ids := bindIds s.ids a.1 (.var c { ty := a.2, const := (pqual cs a.1).const, volatile := (pqual cs a.1).volatile } false)
          registers := rg }) →
    ∀ (acc : List (Ident × CType)) s res s', acc.length + l.length ≤ k → s.dm = D → s.tenv = T →
      forIn l (acc, [], []) f s = .ok (res, s') →
      ∃ ps, res = (acc ++ ps, [], []) ∧ ParamsRun cs l s ps s'
  | [], _, acc, s, res, s', _, _, _, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl⟩
  | a :: l, hf, acc, s, res, s', hk, hD, hT, h => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    obtain ⟨⟨r, s2⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨c, rg, rfl, hu, hg, rfl⟩ := hf a (List.mem_cons_self ..) acc s r s2
      (by simp at hk; omega) (by exact hD) (by exact hT) h1
    obtain ⟨ps, rfl, hp⟩ := forIn_params l (fun a ha => hf a (List.mem_cons_of_mem _ ha))
      (acc ++ [(c, a.2)]) _ res s' (by simp at hk ⊢; omega) (by exact hD) (by exact hT) h
    obtain ⟨x, t⟩ := a
    exact ⟨(c, t) :: ps, by simp, rfl, hu, hg, rg, hp⟩

theorem bindId_eq (x : String) (b : Binding) (s : Elab.St) :
    bindId x b s = .ok ((), { s with ids := bindIds s.ids x b }) := by
  unfold bindId
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  cases s.ids <;> rfl

@[simp] theorem isNoProto_proto (r : CType) (ps : List CType) :
    isNoProto (.function r ps false) = false := by
  cases ps <;> rfl

/-- The core parameters: their types are those of the parameters, and
their core names are distinct and taken by no object of the function or
of the program before. -/
theorem ParamsRun.props {cs : List (String × Qual)} : ∀ {l : List (String × CType)} {s : Elab.St} {ps : List (Ident × CType)}
    {s' : Elab.St}, ParamsRun cs l s ps s' → s.ids ≠ [] →
    ps.map (·.2) = l.map (·.2) ∧ (ps.map (·.1)).Nodup ∧
      (∀ c ∈ ps.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false) ∧
      s'.ids.tail = s.ids.tail ∧ s'.ids.length = s.ids.length
  | [], s, [], s', h, _ => by subst h; simp
  | (x, t) :: l, s, (c, t') :: ps, s', h, hne => by
    obtain ⟨rfl, hu, hg, rg, h⟩ := h
    have hne' : bindIds s.ids x (.var c { ty := t', const := (pqual cs x).const, volatile := (pqual cs x).volatile } false) ≠ [] := by
      cases hs : s.ids <;> simp [bindIds]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ParamsRun.props h hne'
    refine ⟨by simp [h1], ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => (h3 c hm).1 (List.mem_cons_self ..), h2⟩
    · intro c' hc'
      simp only [List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact ⟨hu, hg⟩
      · obtain ⟨a, b⟩ := h3 c' hc'
        exact ⟨fun hm => a (List.mem_cons_of_mem _ hm), b⟩
    · rw [h4]; cases hs : s.ids with
      | nil => exact absurd hs hne
      | cons _ _ => simp [bindIds]
    · rw [h5]; cases hs : s.ids with
      | nil => exact absurd hs hne
      | cons _ _ => simp [bindIds]
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

/-- The identifiers in the body of a function: the parameters, of the
types `l`, denote the objects at `qs` (§6.2.1p4, §6.9.1p9), with the qualifiers
`cs` (`pqual`, §6.7.3p6, p7). -/
def bindParams (cs : List (String × Qual)) (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) : PEnv :=
  (l.zip qs).foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) p)) σ

/-- The agreement of scopes after the parameters are declared: each
denotes its object, which its core parameter is in the core
environment. -/
theorem ParamsRun.pagrees {cs : List (String × Qual)} {ctx : Ctx Stmt} {env : C.Env} : ∀ {l : List (String × CType)}
    {s : Elab.St} {ps : List (Ident × CType)} {s' : Elab.St} {σ : PEnv} {qs : List Pointer},
    ParamsRun cs l s ps s' → PAgrees dm σ s ctx env → Pend env ps qs →
    PAgrees dm (bindParams cs σ l qs) s' ctx env
  | [], s, [], s', σ, qs, h, ha, hp => by
    subst h
    cases qs with
    | nil => exact ha
    | cons _ _ => cases hp
  | (x, t) :: l, s, (c, t') :: ps, s', σ, q :: qs, h, ha, hp => by
    obtain ⟨rfl, hu, hg, rg, h⟩ := h
    obtain ⟨hq, hp⟩ := hp
    have h1 := ha.bindObj (x := x) (t := t') (c := (pqual cs x)) (core := c) (p := q) s.blocks
      (fun _ _ => rfl) (by rw [hq]; rfl) ha.envg
    have h2 : PAgrees dm (σ.bind x (.obj t' (pqual cs x) q)) { s with
        used := c :: s.used
        ids := bindIds s.ids x (.var c { ty := t', const := (pqual cs x).const, volatile := (pqual cs x).volatile } false)
        registers := rg } ctx env :=
      h1.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl
    show PAgrees dm (bindParams cs (σ.bind x (.obj t' (pqual cs x) q)) l qs) s' ctx env
    exact ParamsRun.pagrees h h2 hp
  | (_, _) :: _, _, (_, _) :: _, _, _, [], h, _, hp => hp.elim
  | [], _, _ :: _, _, _, _, h, _, _ | _ :: _, _, [], _, _, _, h, _, _ => h.elim

theorem bindParams_call {cs : List (String × Qual)} (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform} :
    ∀ (σ : PEnv) (l : List (String × CType)) (qs : List Pointer),
    bindParams cs { σ with call := cl, sigs := sg, fst := fst, pf := pf } l qs = { bindParams cs σ l qs with call := cl, sigs := sg, fst := fst, pf := pf }
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | σ, (x, t) :: l, q :: qs => bindParams_call cl (σ.bind x (.obj t (pqual cs x) q)) l qs

theorem bindParams_withTy {cs : List (String × Qual)} : ∀ (σ τ : PEnv) (l : List (String × CType)) (qs : List Pointer),
    bindParams cs (σ.withTy τ) l qs = (bindParams cs σ l qs).withTy τ
  | _, _, [], _ => rfl
  | _, _, _ :: _, [] => rfl
  | σ, τ, (x, t) :: l, q :: qs => bindParams_withTy (σ.bind x (.obj t (pqual cs x) q)) τ l qs

/-- The parameters as a block is entered: no tag is declared in it yet. -/
theorem bindParams_enter {cs : List (String × Qual)} (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) :
    (bindParams cs σ l qs).enter = (bindParams cs σ l qs).withTy σ.enter := by
  conv => lhs; rw [← PEnv.withTy_self σ, bindParams_withTy]
  rfl

theorem bindParams_tags {cs : List (String × Qual)} (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) :
    (bindParams cs σ l qs).tags = σ.tags := by
  rw [← PEnv.withTy_self σ, bindParams_withTy]; rfl

theorem bindParams_bits {cs : List (String × Qual)} : ∀ (σ : PEnv) (l : List (String × CType)) (qs : List Pointer),
    (bindParams cs σ l qs).bits = σ.bits
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | σ, (x, t) :: l, q :: qs => bindParams_bits (σ.bind x (.obj t (pqual cs x) q)) l qs

theorem bindParams_cq {cs : List (String × Qual)} (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) :
    (bindParams cs σ l qs).cq = σ.cq := by
  rw [← PEnv.withTy_self σ, bindParams_withTy]; rfl

/-- The parameters in scope, wherever they are. -/
theorem bindParams_sim {cs : List (String × Qual)} : ∀ {σ1 σ2 : PEnv} (l : List (String × CType)) (qs : List Pointer),
    σ1.Sim σ2 → qs.length = l.length → (bindParams cs σ1 l qs).Sim
      (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) σ2)
  | _, _, [], [], h, _ => h
  | σ1, σ2, (x, t) :: l, q :: qs, h, hl =>
    bindParams_sim (σ1 := σ1.bind x (.obj t (pqual cs x) q))
      (σ2 := σ2.bind x (.obj t (pqual cs x) default)) l qs (h.bind x rfl) (by simpa using hl)
  | _, _, [], _ :: _, _, hl | _, _, _ :: _, [], _, hl => by simp at hl

/-- The structure and union types the body of a function declares, with
its parameters in scope wherever they are, are those `tagsF` says. -/
theorem tagsI_params {cs : List (String × Qual)} (σ : PEnv) (r : CType) (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform}
    {fl : String → Option (CType × Qual × Pointer)}
    (l : List (String × CType)) (qs : List Pointer) (items : List Ast.BlockItem)
    (hl : qs.length = l.length) :
    (tagsI dm (bindParams cs { σ with ret := r, call := cl, sigs := sg, fst := fst, pf := pf, file := fl } l qs).enter items).Sim
      (tagsI dm (lfunIn σ .void l cs) items) := by
  refine tagsI_sim ?_ items
  rw [bindParams_enter, ← bindParams_withTy]
  exact bindParams_sim l qs ⟨fun _ => rfl, rfl⟩ hl

/-- The types after a function definition in the same scope. -/
theorem tagsF_sim {σ τ : PEnv} (h : σ.Sim τ) (ps : List (String × CType)) (cs : List (String × Qual))
    (body : List Ast.BlockItem) : tagsF dm σ ps cs body = σ.withTy (tagsF dm τ ps cs body) :=
  (h.adopt (tagsI_sim (lfunIn_sim h .void .void ps cs) body)).withTy_eq σ

theorem lfunIn_tags (σ : PEnv) (r : CType) (ps : List (String × CType)) (cs : List (String × Qual)) :
    (lfunIn σ r ps cs).tags = σ.tags := by
  have key : ∀ (l : List (String × CType)) (σ : PEnv),
      (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) σ).tags = σ.tags := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun σ => ih _
  exact key ps _

theorem tagsF_ext (σ : PEnv) (ps : List (String × CType)) (cs : List (String × Qual))
    (body : List Ast.BlockItem) : TExt σ.tags (tagsF dm σ ps cs body).tags := by
  have := tagsI_ext (dm := dm) (lfunIn σ .void ps cs) body
  rwa [lfunIn_tags] at this

theorem PEnv.erase_bind' (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).erase = σ.erase.bind x d.erase := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem bindParams_erase {cs : List (String × Qual)} : ∀ (σ1 σ2 : PEnv) (l : List (String × CType)) (qs : List Pointer),
    σ1.erase = σ2.erase → qs.length = l.length →
    (bindParams cs σ1 l qs).erase = (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) σ2).erase
  | _, _, [], [], h, _ => h
  | σ1, σ2, (x, t) :: l, q :: qs, h, hl => by
    refine bindParams_erase (σ1.bind x (.obj t (pqual cs x) q)) (σ2.bind x (.obj t (pqual cs x) default)) l qs
      ?_ (by simpa using hl)
    rw [PEnv.erase_bind', PEnv.erase_bind', h]
    rfl
  | _, _, [], _ :: _, _, hl | _, _, _ :: _, [], _, hl => by simp at hl

/-- The body of a function definition of the fragment is of the
fragment wherever its parameters are and whatever the calls in it mean. -/
theorem litemsOk_params {cs : List (String × Qual)} {σ : PEnv} {l : List (String × CType)} {qs : List Pointer}
    {body : List Ast.BlockItem} (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform}
    (hl : qs.length = l.length)
    (h : litemsOk dm (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) σ) body = true) :
    litemsOk dm (bindParams cs { σ with call := cl, sigs := sg, fst := fst, pf := pf } l qs) body = true := by
  rw [bindParams_call, litemsOk_call, ← litemsOk_erase, bindParams_erase σ σ l qs rfl hl,
    litemsOk_erase]
  exact h

/-- The agreement does not depend on the parameters the elaborator knows
to be declared with `__counted_by`, which only the safe profile reads. -/
theorem PAgrees.counts {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env}
    (h : PAgrees dm σ s ctx env) (cn : List (Ident × Ident × IntKind)) :
    PAgrees dm σ { s with counts := cn } ctx env := { h with }

/-- The elaborator's state as it declares the parameters of the
function `x` of core name `c` and type `ret (tys)`, without a prototype when `v`: in a scope of its own
(§6.2.1p4), with `x` bound to the function, the core names of `body`'s
`extern` declarations taken, and no block objects yet. -/
def FunSt (s : Elab.St) (x : String) (c : Ident) (lk : List (String × Ident × Bool))
    (fs : Array FunSig) (ret : CType) (tys : List CType) (v : Bool) (body : List Ast.BlockItem) : Elab.St :=
  { s with links := lk, funSigs := fs, ids := [] :: bindIds s.ids x (.func c (.function ret tys v)),
           tags := [] :: s.tags, fname := x, ret := ret, used := itemsExterns body, blocks := [[]],
           labels := [], gotos := [], loops := 0, switches := [], va := none, registers := [],
           inlBad := none, counts := [] }

/-- The objects in scope at file scope are objects of the program: their
core names are their own, those of objects with static storage duration
(§6.2.4p3), they have linkage (§6.2.2), and the type is the one that their
declarations give (`fileTy`). -/
def FileObjs (σ : PEnv) (s : Elab.St) : Prop :=
  ∀ y t c p, σ.ids y = some (.obj t c p) →
    s.ids.findSome? (·.lookup y) = some (.var y { ty := t, const := c.const, volatile := c.volatile } true) ∧
      s.isGlobalName y = true ∧ (∃ b, s.links.lookup y = some (y, b)) ∧
      (dotted y = false → fileTy s y = some { ty := t, const := c.const, volatile := c.volatile })

theorem funSt_ids {s : Elab.St} (hne : s.ids ≠ []) (x : String) (c : Ident)
    (lk : List (String × Ident × Bool)) (fs : Array FunSig) (ret : CType) (tys : List CType)
    (v : Bool) (body : List Ast.BlockItem) (y : String) :
    (FunSt s x c lk fs ret tys v body).ids.findSome? (·.lookup y) =
      if y = x then some (.func c (.function ret tys v)) else s.ids.findSome? (·.lookup y) :=
  findSome_bindIds hne x y _

/-- The parameters of a function definition of the fragment are of
object types of the fragment (§6.9.1p7, `ldeclOk`). -/
theorem lfunOk_objTy {σ : PEnv} {ret : CType} {params : List (String × CType)}
    {cs : List (String × Qual)} {body : List Ast.BlockItem} (h : lfunOk dm σ ret params cs body = true) :
    ∀ t ∈ params.map (·.2), objTy σ.tags t = true := by
  simp only [lfunOk, Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  obtain ⟨⟨x, t'⟩, hm, rfl⟩ := List.mem_map.1 ht
  have h1 := h.1.2 _ hm
  simp only [Bool.and_eq_true, ldeclOk] at h1
  exact h1.2.1.2

/-- The agreement of scopes as the elaborator declares the parameters of
a function definition: the identifiers at file scope denote what they
denote there, and the function's identifier denotes the function, in
its body too (§6.2.1p4: its scope begins after its declarator). -/
theorem funSt_pagrees {ctx : Ctx Stmt} {σ0 : PEnv} {s0 : Elab.St} {x g : String} {c : Ident}
    {ret : CType} {tys : List CType} {v : Bool} {lk : List (String × Ident × Bool)} {fs : Array FunSig}
    {body : List Ast.BlockItem} {call' : String → List SV → Mem → Except Err (Option SV × Mem)}
    {sg : String → Option (CType × List CType)} {fst : FpStore} {pf : Platform}
    {p : Pointer} (ha : PAgrees dm { σ0 with call := call', sigs := sg, fst := fst, pf := pf } s0 ctx []) (hfo : FileObjs σ0 s0)
    (hfs : ∀ n, s0.funSigs.any (·.name == n) = true → fs.any (·.name == n) = true)
    (hlk : ∀ y, y ≠ x → lk.lookup y = s0.links.lookup y) (hlen : tys.length ≤ 8) (hv : v = true → tys = [])
    (hp : ctx.funPtrs.lookup c = some p) (hcg : c = g)
    (hcall : CallOk s0.dm ctx (coreFunType ret tys false) p ret tys (call' g)) :
    PAgrees dm { σ0.bind x (.fn g ret tys v) with ret := ret, call := call', sigs := sg, fst := fst, pf := pf,
                                                   file := (σ0.bind x (.fn g ret tys v)).fileObjs }
      (FunSt s0 x c lk fs ret tys v body) ctx [] := by
  have hid := funSt_ids ha.scope x c lk fs ret tys v body
  have hb : ∀ y, ({ σ0.bind x (.fn g ret tys v) with ret := ret, call := call', sigs := sg, fst := fst, pf := pf, file := (σ0.bind x (.fn g ret tys v)).fileObjs } : PEnv).ids y =
      if y = x then some (.fn g ret tys v) else σ0.ids y := fun _ => rfl
  refine ⟨ha.dm, ha.guard, fun y t c' p' hy => ?_, fun y v hy => ?_, ha.tenv, ha.ctenv, ha.dev, ha.pos,
    ha.bits, ha.bitsOk, ha.bitsIn, ha.flex, ha.quals, rfl, fun y t c' p' hy => ?_, List.cons_ne_nil _ _,
    fun tg k c' h' => ha.stag tg k c' h', ha.lay, fun y g' r ps w hy => ?_,
    ha.cnt, ha.comps, ha.impl, ha.complete, ha.qdef, fun y t c' hy => ?_, ha.sigs,
    fun _ _ => rfl, ha.stat, ha.fst, fun y t c' p' hy => ?_⟩
  rotate_right
  · -- the objects of file scope, but for one that the function's identifier hides
    have hyx : y ≠ x := by
      rintro rfl
      simp [PEnv.fileObjs, PEnv.bind] at hy
    have hy' : σ0.ids y = some (.obj t c' p') := by
      simp only [PEnv.fileObjs, PEnv.bind, hyx, ↓reduceIte] at hy
      split at hy
      · rename_i h0; cases hy; exact h0
      · cases hy
    obtain ⟨h1, h2, h3, h4⟩ := hfo y t c' p' hy'
    refine ⟨by show ∃ b, lk.lookup y = some (y, b); rw [hlk y hyx]; exact h3, ?_, h4, ?_⟩
    · simp only [Elab.St.isGlobalName, Bool.or_eq_true] at h2 ⊢
      rcases h2 with (h2 | h2) | h2
      · exact .inl (.inl h2)
      · exact .inl (.inr (hfs y h2))
      · exact .inr h2
    · obtain ⟨core, q, st, e1, -, -, -, e2⟩ := ha.obj y t c' p' hy'
      rw [h1] at e1
      cases e1
      simpa using e2
  rotate_right
  · by_cases hyx : y = x
    · subst hyx; simp [PEnv.tds, PEnv.bind] at hy
    · have e : ({ σ0.bind x (.fn g ret tys v) with ret := ret, call := call', sigs := sg, fst := fst, pf := pf, file := (σ0.bind x (.fn g ret tys v)).fileObjs } : PEnv).tds y =
          σ0.tds y := by simp [PEnv.tds, PEnv.bind, hyx]
      rw [e] at hy
      rw [hid]; simp only [hyx, ↓reduceIte]
      exact ha.tdef y t c' hy
  · rw [hb] at hy
    split at hy
    · cases hy
    rename_i hyx
    rw [hid]; simp only [hyx, ↓reduceIte]
    exact ha.obj y t c' p' hy
  · rw [hb] at hy
    split at hy
    · cases hy
    rename_i hyx
    rw [hid]; simp only [hyx, ↓reduceIte]
    exact ha.enum y v hy
  · rw [hb] at hy
    split at hy
    · cases hy
    rename_i hyx
    rw [hid]; simp only [hyx, ↓reduceIte]
    obtain ⟨h1, h2, -⟩ := hfo y t c' p' hy
    refine ⟨y, _, _, h1, .inr ?_⟩
    simp only [Elab.St.isGlobalName, Bool.or_eq_true] at h2 ⊢
    rcases h2 with (h2 | h2) | h2
    · exact .inl (.inl h2)
    · exact .inl (.inr (hfs y h2))
    · exact .inr h2
  · rw [hb] at hy
    split at hy
    · rename_i hyx
      cases hy
      subst hyx
      rw [hid]; simp only [↓reduceIte]
      subst hcg
      exact ⟨p, rfl, ⟨hlen, hv⟩, hp, hcall⟩
    · rename_i hyx
      rw [hid]; simp only [hyx, ↓reduceIte]
      exact ha.fn y g' r ps w hy

set_option maxHeartbeats 1600000 in
/-- The elaborator on a function definition of the fragment (§6.9.1):
it adds a core function `fd` of the definition's return and parameter
types, with distinct core parameters, and binds the identifier to it
(§6.2.1p4, §6.9.1p7); if the identifiers in scope agree, the function's
identifier `x` denoting its core function, whose calls compute `call' g`
(§6.5.2.2), then wherever its parameters are (§6.9.1p9) the core body
agrees with the body in the environment of the function (`LFun.env`),
the calls in it meaning `call'`. -/
theorem elabFun_ok (hs : PSane dm) (hfp : FnPtrElab) {specs : List Ast.Spec} {d : Ast.Declarator}
    {body : List Ast.BlockItem} {s0 s1 : Elab.St} {σ0 : PEnv} {x : String} {ret : CType}
    {params : List (String × CType)} {cs : List (String × Qual)} (g : String) (frame : Nat) {v : Bool}
    (hv0 : v = true → lnoProto d = true)
    (hd : lfunDecl dm σ0.ecs σ0.stags σ0.tds (lnoStatic specs) (lvoidPars d) = some (x, ret, params, cs))
    (hok : lfunOk dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) ret params cs body = true)
    (ht : TagsOk σ0.stags s0) (htd : TdOk σ0.tds s0.ids) (hsh : TdShape σ0.tds) (hdm : s0.dm = dm)
    (hic : IceAgrees dm (PEnv.ofEcs σ0.ecs) s0) (hte : s0.tenv = σ0.tags)
    (hpos : ∀ ci ∈ σ0.tags, 0 < ci.size)
    (hft : ∀ c s' cn T s'', linkName x (lstg specs) true s0 = .ok (c, s') →
      declareFun x c (.function ret (params.map (·.2)) (lnoProto d)) true (if lnoProto d then some [] else none) true
        false false cn s' = .ok (T, s'') →
      T = .function ret (params.map (·.2)) v)
    (he : elabFun specs d [] body s0 = .ok ((), s1)) :
    ∃ c fd, s1.funs.back? = some fd ∧ fd.name = c ∧ fd.ret = ret ∧
      fd.params.map (·.2) = params.map (·.2) ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem))
        (sg : String → Option (CType × List CType)) (fst : FpStore) (pf : Platform) (p : Pointer),
        ctx.dm = dm → PAgrees dm { σ0 with call := call', sigs := sg, fst := fst, pf := pf } s0 ctx [] → FileObjs σ0 s0 →
        TExt (tagsF dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) params cs body).tags ctx.tenv →
        ctx.funPtrs.lookup c = some p → c = g →
        CallOk s0.dm ctx (coreFunType ret (params.map (·.2)) false) p ret (params.map (·.2))
          (call' g) →
        s1.ids.findSome? (·.lookup x) = some (.func c (.function ret (params.map (·.2)) v)) ∧
        ∀ qs : List Pointer, qs.length = params.length →
          AgreeL dm (LFun.env {
              σ := σ0.bind x (.fn g ret (params.map (·.2)) v)
              ret := ret
              params := params
              body := body
              frame := frame
              quals := cs } sg call' qs fst pf)
            .int ctx (benv fd.params qs []) fd.body (.compound body) := by
  have hndp : (params.map (·.1)).Nodup := by
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1.2
  obtain ⟨hnp0, hid, ps0, t0, c0, hb0, hD⟩ := lfunDecl_elabV hsh hs.sane hfp hd hndp
  generalize lnoProto d = v0 at hv0 hnp0 hD hft
  unfold elabFun at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨info, sa⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨rfl, rfl, hstg⟩ := elabSpecs_retS hb0 ht htd h1
  generalize lstg specs = stg at hstg he hft
  rcases hstg with rfl | rfl
  all_goals
    simp only [hid] at he
    esimp he
    obtain ⟨⟨di, sb⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨rfl, cnt, rfl⟩ := hD _ _ _ _ hic ht htd h2
    have hsc : lretTy σ0.tags ret = true := by
      simp only [lfunOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
    have key : ∃ (c : Ident) (lk : List (String × Ident × Bool)) (fs : Array FunSig)
        (ps : List (Ident × CType)) (u9 : List Ident) (i9 : List (List (String × Binding)))
        (r9 : List Ident) (cn : List (Ident × Ident × IntKind)) (css : List Stmt) (sQ : Elab.St),
        (∀ n, sb.funSigs.any (·.name == n) = true → fs.any (·.name == n) = true) ∧
        (∀ y, y ≠ x → lk.lookup y = sb.links.lookup y) ∧
        ParamsRun cs params (FunSt sb x c lk fs ret (params.map (·.2)) v body) ps
          { FunSt sb x c lk fs ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9 } ∧
        elabItems fuel body { FunSt sb x c lk fs ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9, counts := cn } = .ok (css, sQ) ∧
        s1.ids = sQ.ids.tail ∧ ∃ fd : FunDef, s1.funs.back? = some fd ∧ fd.name = c ∧
          fd.ret = ret ∧ fd.params = ps ∧
          fd.body = .block (sQ.blocks.head?.getD []) (seqs css) := by
      clear hD hd
      cases ret <;> simp only [lretTy, reduceCtorEq] at hsc <;> esimp he <;>
      · try rw [isComplete_scalar rfl] at he
        try rw [isComplete_scalar (show scalarTy (.float _) = true from hsc)] at he
        try rw [isComplete_objTy hs hpos hsc hdm hte] at he
        try esimp he
        cases v0 with
        | true =>
          obtain rfl := hnp0 rfl
          simp only [List.map_nil, show ∀ r, isNoProto (.function r [] true) = true from fun _ => rfl, ↓reduceIte] at he
          esimp he
          obtain ⟨⟨u, sc⟩, h3, he⟩ := bind_ok.1 he
          cases checkFree_ok h3
          obtain ⟨⟨c, sd⟩, h4, he⟩ := bind_ok.1 he
          have hl := linkName_ok h4
          rcases iteS_ok he with he | he
          rotate_left
          · simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at he
          simp only [show hasBlock [] false = false from rfl, Bool.false_eq_true, ↓reduceIte] at he
          esimp he
          obtain ⟨⟨T, se⟩, h5, he⟩ := bind_ok.1 he
          cases hft _ _ _ _ _ h4 h5
          obtain ⟨fs, rfl, hfs⟩ := declareFun_ok h5
          simp only [bindId_eq] at he
          obtain ⟨⟨⟨r6, sc6⟩, sF⟩, h6, he⟩ := bind_ok.1 he
          obtain ⟨⟨u8, sG⟩, -, he⟩ := bind_ok.1 he
          simp only [Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          replace h6 := withScope_in h6
          unfold inScope at h6
          esimp h6
          obtain ⟨⟨r7, sQ⟩, h7, h6⟩ := bind_ok.1 h6
          obtain ⟨⟨css, sQ'⟩, h9, h7⟩ := bind_ok.1 h7
          simp only [Except.ok.injEq, Prod.mk.injEq] at h7
          obtain ⟨rfl, rfl⟩ := h7
          esimp h6
          obtain ⟨rfl, rfl⟩ := h6
          dsimp only at hl hfs
          rcases hl with rfl | ⟨l, rfl, hlk⟩
          · exact ⟨c, _, fs, [], itemsExterns body, [] :: bindIds sb.ids x (.func c (.function _ [] v)), [], _, css, sQ', hfs, fun _ _ => rfl, rfl, h9, rfl, _, Array.back?_push .., rfl, rfl, rfl, by simp⟩
          · exact ⟨c, _, fs, [], itemsExterns body, [] :: bindIds sb.ids x (.func c (.function _ [] v)), [], _, css, sQ', hfs, hlk, rfl, h9, rfl, _, Array.back?_push .., rfl, rfl, rfl, by simp⟩
        | false =>
        simp only [show ∀ r, isNoProto (.function r (params.map (·.2)) false) = false from fun r => by simp [isNoProto],
          Bool.false_eq_true, ↓reduceIte] at he
        try esimp he
        obtain ⟨⟨u, sc⟩, h3, he⟩ := bind_ok.1 he
        cases checkFree_ok h3
        obtain ⟨⟨c, sd⟩, h4, he⟩ := bind_ok.1 he
        have hl := linkName_ok h4
        have hhb0 : hasBlock (params.map (·.2)) false = false := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          simp [hasBlock]; omega
        have hnp : ∀ r, isNoProto (.function r (params.map (·.2)) false) = false := fun r => by simp [isNoProto]
        have h8n : ¬ 8 < params.length := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          omega
        simp only [hnp, List.length_map, h8n, hhb0, Bool.false_eq_true, and_false, decide_false, Bool.and_false, false_or,
          ↓reduceIte] at he
        -- no `__counted_by` where the function has an ellipsis
        rcases iteS_ok he with he | he
        · simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at he
        esimp he
        obtain ⟨⟨T, se⟩, h5, he⟩ := bind_ok.1 he
        cases hft _ _ _ _ _ h4 h5
        obtain ⟨fs, rfl, hfs⟩ := declareFun_ok h5
        simp only [bindId_eq] at he
        obtain ⟨⟨⟨r6, sc6⟩, sF⟩, h6, he⟩ := bind_ok.1 he
        obtain ⟨⟨u8, sG⟩, -, he⟩ := bind_ok.1 he
        simp only [Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        replace h6 := withScope_in h6
        unfold inScope at h6
        simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet] at h6
        obtain ⟨⟨r7, sQ⟩, h7, h6⟩ := bind_ok.1 h6
        obtain ⟨⟨r8, sP⟩, h8, h7⟩ := bind_ok.1 h7
        have hsc' : ∀ a ∈ params, objTy σ0.tags a.2 = true := fun a ha =>
          lfunOk_objTy hok a.2 (List.mem_map_of_mem ha)
        have hlen : params.length ≤ 8 := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          exact hok.1.1.1.2
        obtain ⟨ps, rfl, hpr⟩ := forIn_params (cs := cs) (k := params.length) (D := dm) (T := σ0.tags) params
            (fun a ha acc s r s' hk hsd hst h => by
          simp only [StateT.bind, isComplete_objTy hs hpos (hsc' a ha) hsd hst] at h
          esimp h
          obtain ⟨⟨u, s2⟩, h2, h⟩ := bind_ok.1 h
          cases checkFree_ok h2
          obtain ⟨⟨c, s3⟩, h3, h⟩ := bind_ok.1 h
          obtain ⟨rfl, hfr⟩ := localName_ok h3
          simp only [bindId_eq] at h
          have hrp : regParams (params.map (·.2)) false = params.length := by
            simp [regParams, hlen]
          simp only [hrp, hk, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff] at hfr
          have hu : c ∉ s.used := by simpa using hfr.1
          rcases iteS_ok h with h | h <;> esimp h <;> obtain ⟨rfl, rfl⟩ := h <;>
            exact ⟨c, _, rfl, hu, hfr.2, rfl⟩) [] _ _ _ (by simp)
            (by rcases hl with rfl | ⟨l, rfl, -⟩ <;> exact hdm)
            (by rcases hl with rfl | ⟨l, rfl, -⟩ <;> exact hte) h8
        obtain ⟨u9, i9, r9, rfl⟩ := hpr.frame
        esimp h7
        obtain ⟨⟨css, sQ'⟩, h9, h7⟩ := bind_ok.1 h7
        simp only [Except.ok.injEq, Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        esimp h6
        obtain ⟨rfl, rfl⟩ := h6
        dsimp only at hl hfs
        rcases hl with rfl | ⟨l, rfl, hlk⟩
        · exact ⟨c, _, fs, ps, u9, i9, r9, _, css, sQ', hfs, fun _ _ => rfl, hpr, h9, rfl, _, Array.back?_push .., rfl, rfl, rfl, by simp⟩
        · exact ⟨c, _, fs, ps, u9, i9, r9, _, css, sQ', hfs, hlk, hpr, h9, rfl, _, Array.back?_push .., rfl, rfl, rfl, by simp⟩
    obtain ⟨c, lk, fs, ps, u9, i9, r9, cn, css, sQ, hfs, hlk, hpr, h9, hids, fd, hfd, hn, hr, hp, hbody⟩ := key
    obtain ⟨hty, hnd, hfr, htl, hlen'⟩ := hpr.props (List.cons_ne_nil _ _)
    refine ⟨c, fd, hfd, hn, hr, by rw [hp, hty], by rw [hp]; exact hnd,
      fun ctx call' sg fst pf p hc ha hfo htb hcp hcg hcall => ?_⟩
    have hok0' := hok
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, hokb⟩ := hok
    have ha0 := funSt_pagrees (x := x) (lk := lk) (fs := fs) (body := body) ha hfo hfs hlk (by simpa using hlen)
      (fun h => by rw [hnp0 (hv0 h)]; rfl) hcp hcg hcall
    have hl2 : 2 ≤ i9.length := by
      rw [hlen']
      show 2 ≤ (bindIds sb.ids x _).length + 1
      cases sb.ids <;> simp [bindIds]
    have main : ∀ qs : List Pointer, qs.length = params.length →
        litemsOk dm (bindParams cs { σ0.bind x (.fn g ret (params.map (·.2)) v) with
          ret := ret, file := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs
          call := call', sigs := sg, fst := fst, pf := pf } params qs).enter body = true ∧
        PAgrees dm (bindParams cs { σ0.bind x (.fn g ret (params.map (·.2)) v) with
          ret := ret, file := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs
          call := call', sigs := sg, fst := fst, pf := pf } params qs).enter
          { FunSt sb x c lk fs ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9, counts := cn } ctx (benv ps qs []) ∧
        TExt (tagsI dm (bindParams cs { σ0.bind x (.fn g ret (params.map (·.2)) v) with
          ret := ret, file := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs
          call := call', sigs := sg, fst := fst, pf := pf } params qs).enter body).tags ctx.tenv := by
      intro qs hl
      refine ⟨?_, ((hpr.pagrees (ha0.fresh hfr qs) ?_).enter).counts cn, ?_⟩
      · rw [bindParams_enter, ← bindParams_withTy]
        exact litemsOk_params call' hl hokb
      · apply benv_new ps qs [] hnd
        rw [hl, ← List.length_map (f := (·.2)), ← hty, List.length_map]
      · rw [(tagsI_params _ ret call' params qs body hl).tags]
        exact htb
    have hh : ∀ (σ' : PEnv), σ'.here = [] → HereAg σ'
        { FunSt sb x c lk fs ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9, counts := cn } := fun σ' he =>
      ⟨fun tg => by simp [FunSt, he], fun tg h => (by rw [he] at h; cases h), by simp [FunSt]⟩
    obtain ⟨hok0, ha1, ht1⟩ := main (params.map fun _ => default) (by simp)
    obtain ⟨k, -⟩ := (lstmtClaim hs hc fuel _ _).2 body _ css sQ [] [] hok0 ha1 (hh _ rfl) ht1 rfl hl2 h9
    refine ⟨?_, fun qs hl => ?_⟩
    · rw [hids, ← List.drop_one, k.ids]
      dsimp only
      rw [List.drop_one, htl]
      show (bindIds sb.ids x _).findSome? _ = _
      rw [findSome_bindIds ha.scope]
      simp
    · obtain ⟨hokq, haq, htq⟩ := main qs hl
      obtain ⟨kq, -, D, hbD, hD, hnD, hfD, -, hag⟩ :=
        (lstmtClaim hs hc fuel _ _).2 body _ css sQ [] [] hokq haq (hh _ rfl) htq rfl hl2 h9
      rw [hbody, hbD, hp]
      simp only [List.nil_append, List.head?_cons, Option.getD_some]
      exact agreeL_blockD hc htq hD (litemsOk_sizes hs (TExt.refl _) kq.ty.pos hokq)
        (fun qs' hl' => hag _ qs' (haq.fresh hfD qs') (benv_new D qs' _ hnD hl'))

end safecc.Front.Sem
