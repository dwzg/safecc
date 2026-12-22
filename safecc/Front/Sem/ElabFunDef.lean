-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabLStmt
import safecc.Front.Sem.Fun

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
  (sg : String → Option (CType × List CType))

theorem constFree_call {n : Nat} {t : CType} : constFree { σ with call := cl, sigs := sg } n t = constFree σ n t := by
  induction n generalizing t <;> cases t <;> simp [constFree, *]

theorem castCl_call : castCl { σ with call := cl, sigs := sg } = castCl σ := rfl

theorem callCl_call : callCl { σ with call := cl, sigs := sg } = callCl σ := rfl

theorem vcallB_call : vcallB { σ with call := cl, sigs := sg } = vcallB σ := rfl

theorem nullConst_call (e : Ast.Expr) : nullConst dm { σ with call := cl, sigs := sg } e = nullConst dm σ e :=
  nullConst_congr dm σ (σ' := { σ with call := cl, sigs := sg }) (fun _ => rfl) rfl e

theorem voidNull_call (e : Ast.Expr) : voidNull dm { σ with call := cl, sigs := sg } e = voidNull dm σ e :=
  voidNull_congr dm σ (σ' := { σ with call := cl, sigs := sg }) (fun _ => rfl) rfl e

theorem bfOf_call : bfOf dm { σ with call := cl, sigs := sg } = bfOf dm σ := rfl
theorem fnDes_call' : ∀ e, fnDes { σ with call := cl, sigs := sg } e = fnDes σ e
  | .ident _ => rfl
  | .paren e => by simp only [fnDes, fnDes_call' e]
  | .member .. | .const _ | .string _ | .unary .. | .binary .. | .cond .. | .assign ..
  | .comma .. | .call .. | .index .. | .postfix .. | .prefix .. | .cast .. | .sizeofE _
  | .sizeofT _ | .alignofT _ | .generic .. | .compound .. => rfl
theorem fnDes_call : fnDes { σ with call := cl, sigs := sg } = fnDes σ := funext (fnDes_call' σ cl sg)
theorem member_call : ({ σ with call := cl, sigs := sg } : PEnv).member? = σ.member? := member_congr rfl rfl rfl rfl
theorem qbfAsg_call : qbfAsg dm { σ with call := cl, sigs := sg } = qbfAsg dm σ := qbfAsg_congr rfl rfl rfl rfl rfl

theorem qty_lit_call {tn : Ast.TypeName} {x : Ast.Expr} {cm : Bool}
    (ih : qty dm { σ with call := cl, sigs := sg } x = qty dm σ x) :
    qty dm { σ with call := cl, sigs := sg } (.compound tn [.mk [] (.expr x)] cm) =
      qty dm σ (.compound tn [.mk [] (.expr x)] cm) := by
  simp only [qty, ih, nullConst_call]
  rfl

theorem qty_call (e : Ast.Expr) : qty dm { σ with call := cl, sigs := sg } e = qty dm σ e := by
  induction e using qty.induct (dm := dm) (σ := σ)
    (motive_2 := fun as ts => qtyArgs dm { σ with call := cl, sigs := sg } as ts = qtyArgs dm σ as ts) <;>
    first
    -- a compound literal
    | (apply qty_lit_call; assumption)
    | (rw [qty, qty]; simp_all [castCl_call, constFree_call, nullConst_call, callCl_call,
        voidNull_call, bfOf_call, qbfAsg_call, member_call, fnDes_call]; done)
    -- the comma operator, whose left operand is a void expression
    | (rw [qty_comma, qty_comma]; (try simp only [discOk_voidArg_cast]); simp_all [discOk,
        vcallOk_callId, vcallOk_not, voidArg_not, qty_callId, castCl_call, callCl_call,
        vcallB_call]; done)
    | rfl
    | (simp only [qtyArgs]; simp_all [nullConst_call]; done)
    | (rw [qtyArgs.eq_def, qtyArgs.eq_def]; split <;> simp_all [nullConst_call]; done)
    | (rename_i as ts _ _; cases as <;> cases ts <;> simp_all [qtyArgs]; done)
    | (rw [qty.eq_def, qty.eq_def]; try (split <;> simp_all [fnDes_call])
       -- the catch-all case, against a comma whose left operand is a cast of a call
       all_goals try (rename_i h; exact (h _ _ _ _ rfl rfl rfl rfl).elim))

theorem qtyArgs_call : ∀ (as : List Ast.Expr) (ts : List CType),
    qtyArgs dm { σ with call := cl, sigs := sg } as ts = qtyArgs dm σ as ts
  | [], [] => rfl
  | a :: as, t :: ts => by simp only [qtyArgs, qty_call, nullConst_call, qtyArgs_call as ts]
  | [], _ :: _ | _ :: _, [] => rfl

theorem vcallOk_call' (e : Ast.Expr) : vcallOk dm { σ with call := cl, sigs := sg } e = vcallOk dm σ e := by
  cases e with
  | call f args =>
    cases f with
    | ident f => simp only [vcallOk, qtyArgs_call, vcallB_call]
    | _ => rfl
  | _ => rfl

theorem peffOk_call : peffOk dm { σ with call := cl, sigs := sg } = peffOk dm σ := by
  funext e; simp [peffOk, discOk, qty_call, vcallOk_call']

theorem pcondOk_call : pcondOk dm { σ with call := cl, sigs := sg } = pcondOk dm σ := by
  funext e; simp [pcondOk, qty_call]

theorem linitOk_call {t : CType} {e : Ast.Expr} :
    linitOk dm { σ with call := cl, sigs := sg } t e = linitOk dm σ t e := by
  simp [linitOk, qty_call, nullConst_call]

theorem linitIOk_call {t : CType} {i : Ast.Init} :
    linitIOk dm { σ with call := cl, sigs := sg } t i = linitIOk dm σ t i := by
  cases i with
  | expr e => exact linitOk_call σ cl sg
  | list items b =>
    have e : lok dm { σ with call := cl, sigs := sg } = lok dm σ := by
      funext t e; simp only [lok, linitOk_call σ cl sg]
    simp only [linitIOk, e]
    rfl
end

theorem bind_call (σ : PEnv) (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (x : String)
    (d : PDen) : ({ σ with call := cl, sigs := sg } : PEnv).bind x d = { σ.bind x d with call := cl, sigs := sg } := rfl

theorem tagsS_withCall (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (σ : PEnv)
    (st : Ast.Stmt) : tagsS dm { σ with call := cl, sigs := sg } st = { tagsS dm σ st with call := cl, sigs := sg } := by
  rw [show ({ σ with call := cl, sigs := sg } : PEnv) = ({ σ with call := cl, sigs := sg } : PEnv).withTy σ from rfl,
    tagsS_withTy, tagsS_eq dm σ st]
  rfl

theorem ltagItem_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (σ : PEnv)
    (d : Ast.Decl) : ltagItem dm { σ with call := cl, sigs := sg } d =
      (ltagItem dm σ d).map fun r => ({ r.1 with call := cl, sigs := sg }, r.2) := by
  rw [show ({ σ with call := cl, sigs := sg } : PEnv) = ({ σ with call := cl, sigs := sg } : PEnv).withTy σ from rfl,
    ltagItem_withTy dm { σ with call := cl, sigs := sg } σ d rfl]
  rcases h : ltagItem dm σ d with _ | ⟨σ1, o⟩
  · rfl
  · simp only [Option.map_some]
    rw [ltagItem_eq h]
    rfl

/-- The enumeration constants an enumeration declares do not depend on
what calls mean. -/
theorem lenumerators_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} :
    ∀ (σ : PEnv) (items : List Ast.Enumerator) (n : Int),
      lenumerators dm { σ with call := cl, sigs := sg } items n =
        (lenumerators dm σ items n).map fun r => { r with call := cl, sigs := sg }
  | σ, [], n => rfl
  | σ, .mk x v :: rest, n => by
    have hi : ∀ e, iceVal dm { σ with call := cl, sigs := sg } e = iceVal dm σ e := fun e =>
      iceVal_congr dm σ (σ' := { σ with call := cl, sigs := sg }) (fun _ => rfl) rfl e
    simp only [lenumerators, hi]
    split
    · split
      · exact lenumerators_call cl (σ.bind x (.enumC _)) rest _
      · rfl
    · rfl

theorem ltdefDecl_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (σ : PEnv)
    (d : Ast.Decl) : ltdefDecl dm { σ with call := cl, sigs := sg } d =
      (ltdefDecl dm σ d).map fun r => { r with call := cl, sigs := sg } := by
  unfold ltdefDecl
  rw [show ltdef dm { σ with call := cl, sigs := sg } d = ltdef dm σ d by unfold ltdef; rfl]
  rcases ltdef dm σ d with _ | ⟨x, t, c⟩ <;> rfl

theorem lenumDecl_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (σ : PEnv)
    (d : Ast.Decl) : lenumDecl dm { σ with call := cl, sigs := sg } d =
      (lenumDecl dm σ d).map fun r => { r with call := cl, sigs := sg } := by
  unfold lenumDecl
  split
  · rename_i o _ _
    rw [show ({ σ with call := cl, sigs := sg } : PEnv).enumTag o = { σ.enumTag o with call := cl, sigs := sg } by
      cases o <;> rfl]
    exact lenumerators_call cl _ _ 0
  · rfl

theorem lswOk_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (σ : PEnv)
    (c : Ast.Expr) (b : Ast.Stmt) : lswOk dm { σ with call := cl, sigs := sg } c b = lswOk dm σ c b := by
  simp only [lswOk, swKind, qty_call]; rfl

mutual
/-- Whether a statement is of the fragment does not depend on what
calls mean. -/
theorem lstmtOk_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} :
    ∀ (σ : PEnv) (st : Ast.Stmt), lstmtOk dm { σ with call := cl, sigs := sg } st = lstmtOk dm σ st
  | σ, .expr none | σ, .break | σ, .continue | σ, .goto _ | σ, .return none => by simp [lstmtOk]
  | σ, .expr (some e) => by simp [lstmtOk, peffOk, discOk, qty_call, vcallOk_call']
  | σ, .return (some e) => by simp [lstmtOk, retOk, qty_call, nullConst_call]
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
    rw [show ({ σ with call := cl, sigs := sg } : PEnv).enter = { σ.enter with call := cl, sigs := sg } from rfl,
      litemsOk_call cl σ.enter items]
  | σ, .labeled _ b => by simp [lstmtOk, lstmtOk_call cl σ b]
  | σ, .default b => by simp [lstmtOk, lstmtOk_call cl σ b]
  | σ, .case e b => by simp [lstmtOk, lstmtOk_call cl σ b]; rfl
  | σ, .switch c b => by simp [lstmtOk, swKind, qty_call, lstmtOk_call cl σ b, lswOk_call]
  | σ, .forDecl d c st b => by
    simp only [lstmtOk]
    rw [show ({ σ with call := cl, sigs := sg } : PEnv).ecs = σ.ecs from rfl,
      show ({ σ with call := cl, sigs := sg } : PEnv).tds = σ.tds from rfl]
    rw [show ({ σ with call := cl, sigs := sg } : PEnv).enter = { σ.enter with call := cl, sigs := sg } from rfl]
    split
    · rename_i x t k h
      rw [bind_call, pcondOk_call, peffOk_call, lstmtOk_call cl _ b]
      rfl
    · rename_i x t k e h
      rw [show ({ σ with call := cl, sigs := sg } : PEnv).ecsIn x = σ.ecsIn x from rfl,
        bind_call σ.enter cl x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) k default),
        bind_call σ.enter cl x (.obj t k default),
        pcondOk_call, peffOk_call, linitIOk_call, lstmtOk_call cl _ b]
      rfl
    · rfl

/-- Whether block items are of the fragment does not depend on what
calls mean. -/
theorem litemsOk_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} :
    ∀ (σ : PEnv) (items : List Ast.BlockItem), litemsOk dm { σ with call := cl, sigs := sg } items = litemsOk dm σ items
  | σ, [] => rfl
  | σ, .stmt _ s :: rest => by
    simp only [litemsOk]
    rw [tagsS_withCall, lstmtOk_call cl σ s, litemsOk_call cl (tagsS dm σ s) rest]
  | σ, .decl _ d :: rest => by
    simp only [litemsOk]
    rw [show ({ σ with call := cl, sigs := sg } : PEnv).ecs = σ.ecs from rfl,
      show ({ σ with call := cl, sigs := sg } : PEnv).tds = σ.tds from rfl]
    congr 1
    split
    · rename_i x t c h
      rw [bind_call, litemsOk_call cl _ rest]
      rfl
    · rename_i x t c e h
      rw [show ({ σ with call := cl, sigs := sg } : PEnv).ecsIn x = σ.ecsIn x from rfl,
        bind_call σ cl x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some e)) c default), bind_call σ cl x (.obj t c default),
        litemsOk_call cl _ rest, linitIOk_call]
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
          · rfl
          · exact litemsOk_call cl σ2 rest
        · exact litemsOk_call cl σ1 rest
      · exact litemsOk_call cl σ1 rest
      · simp only [Option.map_some]
        rw [bind_call, litemsOk_call cl _ rest]
        rfl
      · simp only [Option.map_some]
        rw [show ({ σ1 with call := cl, sigs := sg } : PEnv).ecsIn x = σ1.ecsIn x from rfl,
          bind_call σ1 cl x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some e)) c default),
          bind_call σ1 cl x (.obj t c default), litemsOk_call cl _ rest, linitIOk_call]
        rfl
end

/-! ## Declarators of function definitions -/

/-- The types the declarators of the fragment give: integer, structure,
union and pointer types. -/
def baseTy : CType → Bool
  | .int _ | .composite .. | .pointer .. => true
  | _ => false

theorem baseTy_ptrDecl : ∀ (ptrs : List (List String)) (t : CType) (c : Bool),
    baseTy t = true → baseTy (ptrDecl (t, c) ptrs).1 = true
  | [], _, _, h => h
  | _ :: qs, _, _, _ => baseTy_ptrDecl qs _ _ rfl

/-- The types typedef names name in declarations of functions: integer,
structure, union, pointer and array types (§6.7.8p3: object types of the
fragment). -/
def TdShape (td : String → Option (CType × Bool)) : Prop :=
  ∀ x t c, td x = some (t, c) → baseTy t = true ∨ ∃ e n, t = .array e n

theorem TdShape.none : TdShape (fun _ => none) := fun _ _ _ h => by cases h

/-- A new scope, empty, hides no typedef name (§6.2.1p4). -/
theorem TdOk.push {td : String → Option (CType × Bool)} {ids : List (List (String × Binding))}
    (h : TdOk td ids) : TdOk td ([] :: ids) := by
  intro x t c hx
  obtain ⟨h1, h2⟩ := h x t c hx
  exact ⟨by simpa [List.findSome?] using h1, h2⟩

/-- The object types of the fragment have the shape `TdShape` asks. -/
theorem objTy_shape {E : TypeEnv} {t : CType} (h : objTy E t = true) :
    baseTy t = true ∨ ∃ e n, t = .array e n := by
  cases t with
  | array e n => exact .inr ⟨e, n, rfl⟩
  | _ => first | exact .inl rfl | simp [objTy] at h

/-- The types `lbase` gives are integer, structure, union types, or those
typedef names name. -/
theorem lbase_ty {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (htd : TdShape td) {specs : List Ast.Spec}
    {t0 : CType} {c0 : Bool} (hb : lbase st td specs = some (t0, c0)) :
    baseTy t0 = true ∨ ∃ e n, t0 = .array e n := by
  rcases lbase_cases hb with ⟨ks, k, -, -, rfl⟩ | ⟨u, tag, k, core, -, -, -, rfl⟩ |
    ⟨y, c, c', -, -, -, h, -⟩ | ⟨tag, -, -, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact htd _ _ _ h
  · exact .inl rfl

/-- The declaration specifiers of the return type of a function of the
fragment, with the pointer declarators `ptrs` (`lfunDecl`): specifiers
that name the type `t0` (`lbase`), with which the pointer declarators
give no array type (§6.7.6.3p1), or `void` without pointer declarators
(§6.9.1p3). -/
def RetSpecs (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) (t0 : CType) (ptrs : List (List String)) : Prop :=
  lbaseP st td specs ptrs = some (t0, false) ∧ retTy (ptrDecl (t0, false) ptrs).1 = true ∨
    voidSpecs specs = true ∧ t0 = .void ∧ ptrs = []

theorem voidSpecs_eq {specs : List Ast.Spec} (h : voidSpecs specs = true) :
    specs = [.prim "void"] := by
  unfold voidSpecs at h
  split at h
  · rfl
  · cases h

/-- The types the declarators of the fragment give, without an array
declarator: those of `baseTy`, or an array type a typedef name names,
without pointer declarators. -/
theorem lbaseP_shape {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (htd : TdShape td) {specs : List Ast.Spec}
    {ptrs : List (List String)} {t0 : CType} {c0 : Bool} (hb : lbaseP st td specs ptrs = some (t0, c0)) :
    baseTy (ptrDecl (t0, c0) ptrs).1 = true ∨ ∃ e n, (ptrDecl (t0, c0) ptrs).1 = .array e n := by
  rcases lbaseP_cases hb with hb' | ⟨-, -, hp, rfl⟩
  · cases ptrs with
    | nil => exact lbase_ty htd hb'
    | cons _ qs => exact .inl (baseTy_ptrDecl qs _ _ rfl)
  · cases ptrs with
    | nil => exact absurd rfl hp
    | cons _ qs => exact .inl (baseTy_ptrDecl qs _ _ rfl)

/-- The type of a parameter (`ladjust`) is of `baseTy`. -/
theorem ladjust_baseTy {tc : CType × Bool} {t : CType} (h : ladjust tc = some t)
    (hs : baseTy tc.1 = true ∨ ∃ e n, tc.1 = .array e n) : baseTy t = true := by
  obtain ⟨t0, c⟩ := tc
  rcases hs with hs | ⟨e, n, rfl⟩
  · cases t0 <;> simp [baseTy] at hs <;> simp only [ladjust] at h <;> split at h <;> cases h <;> rfl
  · simp only [ladjust] at h
    split at h
    · cases h; rfl
    · cases h

/-- The type of a parameter (`ladjust`) is the type the elaborator
adjusts to (`adjustParam`, §6.7.6.3p7). -/
theorem ladjust_adjust {tc : CType × Bool} {t : CType} (h : ladjust tc = some t)
    (hs : baseTy tc.1 = true ∨ ∃ e n, tc.1 = .array e n) :
    adjustParam { ty := tc.1, const := tc.2 } = { ty := t } := by
  obtain ⟨t0, c⟩ := tc
  rcases hs with hs | ⟨e, n, rfl⟩
  · cases t0 <;> simp [baseTy] at hs <;> simp only [ladjust] at h <;> split at h <;> cases h <;>
      simp_all [adjustParam]
  · simp only [ladjust] at h
    split at h
    · cases h; rfl
    · cases h

theorem lbaseP_ne_nil {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {ptrs : List (List String)}
    {tc : CType × Bool} (hb : lbaseP st td [] ptrs = some tc) : False := by
  have hk : primKind [] = none := rfl
  simp [lbaseP, lbase, primSpecs, hk] at hb

theorem stripCount_const {ptrs : List (List String)} {x : String}
    (hq : ptrs.all (·.all (· == "const")) = true) :
    stripCount (.mk ptrs (.ident x)) = .mk ptrs (.ident x) := by
  unfold stripCount
  simp only [bareDecl]
  split
  · rename_i q rest _ heq
    have hq' : q.all (· == "const") = true :=
      List.all_eq_true.1 hq q (List.mem_reverse.1 (by rw [heq]; exact List.mem_cons_self ..))
    have hf : q.filter (fun k => (Ast.countedBy? k).isNone) = q := by
      rw [List.filter_eq_self]
      intro a ha
      have : a = "const" := by simpa using List.all_eq_true.1 hq' a ha
      subst this; decide
    rw [hf, ← heq, List.reverse_reverse]
  · rfl

/-- The elaborator takes from the declarator of a parameter that is an
identifier the `__counted_by` that `uncount` takes. -/
theorem stripCount_uncount (ptrs : List (List String)) (x : String) :
    stripCount (.mk ptrs (.ident x)) = .mk (uncount ptrs) (.ident x) := by
  unfold stripCount uncount
  simp only [bareDecl]
  rcases h : ptrs.reverse with _ | ⟨q, rest⟩
  · simp only [List.reverse_eq_nil_iff] at h
    simp [h]
  · rfl

/-- The identifier `lprotoDecl` gives is that of the declarator. -/
theorem lprotoDecl_name {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {x y : String} {pps : List Ast.Param} {r : CType} {tys : List CType}
    (h : lprotoDecl st td specs (.mk ptrs (.func (.ident x) pps false)) = some (y, r, tys)) :
    y = x := by
  simp only [lprotoDecl] at h
  have key : ∀ (o : Option (List CType)) (f : List CType → CType), (o.map fun ts => (x, f ts, ts)) =
      some (y, r, tys) → y = x := by
    intro o f ho
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 ho
    simp only [Prod.mk.injEq] at he
    exact he.1.symm
  revert h
  split
  · split
    · exact key _ (fun _ => _)
    · intro h; cases h
  · intro h; cases h
  · split
    · exact key _ (fun _ => _)
    · intro h; cases h

/-- The parameter declarations of the fragment (`lparam`): an identifier
with pointer declarators, or array declarators of one, adjusted to a
pointer (§6.7.6.3p7); or a pointer to a function (§6.7.6.3p8). -/
theorem lparam_cases {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {p : Ast.Param}
    {xt : String × CType} (h : lparam dm ec st td p = some xt) :
    (∃ specs ptrs t0 c0, lbaseP st td specs ptrs = some (t0, c0) ∧ ptrs.all (·.all (· == "const")) = true ∧
      ((∃ ptrs0, p = .mk specs (.mk ptrs0 (.ident xt.1)) ∧ uncount ptrs0 = ptrs ∧
          ladjust (ptrDecl (t0, c0) ptrs) = some xt.2) ∨
        ∃ d q sz e len, p = .mk specs (.mk ptrs (.array d q sz)) ∧
          scalarTy (ptrDecl (t0, c0) ptrs).1 = true ∧
          ldirect (lsize dm ec) (ptrDecl (t0, c0) ptrs).1 (pstatic (.array d q sz)) =
            some (xt.1, .array e len) ∧
          xt.2 = .pointer { const := (ptrDecl (t0, c0) ptrs).2 } e)) ∨
    ∃ specs ptrs pps r tys,
      p = .mk specs (.mk ptrs (.func (.paren (.mk [[]] (.ident xt.1))) pps false)) ∧
      lprotoDecl st td specs (.mk ptrs (.func (.ident xt.1) pps false)) = some (xt.1, r, tys) ∧
      xt.2 = .pointer {} (.function r tys false) := by
  rcases p with ⟨specs, ⟨ptrs, dd⟩⟩
  cases dd with
  | ident x =>
    refine .inl ?_
    simp only [lparam] at h
    rcases hb : lbaseP st td specs (uncount ptrs) with _ | ⟨t0, c0⟩ <;> rw [hb] at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨specs, uncount ptrs, t0, c0, hb, hc, .inl ⟨ptrs, rfl, rfl, ht⟩⟩
      · cases h
  | array d q sz =>
    refine .inl ?_
    simp only [lparam] at h
    rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, c0⟩ <;> rw [hb] at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        split at h
        · rename_i x e len hd
          cases h
          exact ⟨specs, ptrs, t0, c0, hb, hc.1, .inr ⟨d, q, sz, e, len, rfl, hc.2, hd, rfl⟩⟩
        · cases h
      · cases h
  | func d pps v =>
    refine .inr ?_
    unfold lparam at h
    split at h
    all_goals first
      | (rename_i specs' ptrs' x pps' he
         obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
         obtain ⟨⟨y, r, tys⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 h
         have he' := lprotoDecl_name hl
         subst he'
         exact ⟨specs, ptrs, pps, r, tys, rfl, hl, rfl⟩)
      | simp_all
  | _ => simp [lparam] at h

/-- The elaborator takes from a parameter's declarator of the fragment
the keyword `static` that `pstatic` takes (§6.7.6.3p7), and nothing
else. -/
theorem stripDirectQuals_pstatic {sz : Ast.Expr → Option Int} :
    ∀ (dd : Ast.DirectDecl) {t : CType} {x : String} {T : CType},
      ldirect sz t (pstatic dd) = some (x, T) →
      (stripDirectQuals dd).1 = pstatic dd ∧
        ((stripDirectQuals dd).2 = [] ∨ (stripDirectQuals dd).2 = ["static"])
  | .ident _, _, _, _, _ => by simp [pstatic, stripDirectQuals]
  | .array d q so, t, x, T, h => by
    cases d with
    | ident y =>
      by_cases hc : q = ["static"] ∧ so.isSome = true
      · obtain ⟨rfl, hs⟩ := hc
        simp [pstatic.eq_1, isIdent, stripDirectQuals, bareDecl, hs]
      · have hp : pstatic (.array (.ident y) q so) = .array (.ident y) q so := by
          rw [pstatic.eq_1, ite_eq_right (by simpa [isIdent] using hc)]
          rfl
        rw [hp] at h ⊢
        rcases ldirect_array h with ⟨_, _, rfl, -⟩ | ⟨rfl, -⟩ <;>
          simp [stripDirectQuals, bareDecl]
    | array d' q' so' =>
      have hp : pstatic (.array (.array d' q' so') q so) = .array (pstatic (.array d' q' so')) q so := by
        rw [pstatic.eq_1, ite_eq_right (by simp [isIdent])]
      rw [hp] at h ⊢
      rcases ldirect_array h with ⟨_, _, rfl, -, -, -, h'⟩ | ⟨-, -, hd, -⟩
      · obtain ⟨h1, h2⟩ := stripDirectQuals_pstatic _ h'
        have hs : stripDirectQuals (.array (.array d' q' so') [] so) =
            (.array (stripDirectQuals (.array d' q' so')).1 [] so,
              (stripDirectQuals (.array d' q' so')).2) := by
          rw [stripDirectQuals]; simp [bareDecl]
        rw [hs, h1]
        exact ⟨rfl, h2⟩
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
the identifier and the pointer to the function type, and the state kept.
It is proved after the function declarations (`fnPtrElab_ok`, in
`safecc.Front.Sem.ElabProto`), on which it rests. -/
def FnPtrElab : Prop :=
  ∀ (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) (ptrs : List (List String)) (x : String) (pps : List Ast.Param)
    (r : CType) (tys : List CType) (rest : List Ast.Param) (n : Nat) (s s' : Elab.St)
    (res : List (Option String × QType)), TdShape td → TagsOk st s → TdOk td s.ids →
    lprotoDecl st td specs (.mk ptrs (.func (.ident x) pps false)) = some (x, r, tys) →
    elabParams (n + 1) (.mk specs (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) :: rest) s =
      .ok (res, s') →
    ∃ res', elabParams n rest s = .ok (res', s') ∧
      res = (some x, { ty := .pointer {} (.function r tys false) }) :: res'

/-- The elaborator on the parameter declaration of a function
definition of the fragment (§6.7.6.3p7): the identifier and its type. -/
theorem elabParams_ok {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (hs : Sane dm) (hsh : TdShape td) (hfp : FnPtrElab) :
    ∀ (ps : List Ast.Param) (L : List (String × CType)) (n : Nat) (s s' : Elab.St)
      (r : List (Option String × QType)), IceAgrees dm (PEnv.ofEcs ec) s →
    ps.mapM (lparam dm ec st td) = some L → TagsOk st s → TdOk td s.ids → elabParams n ps s = .ok (r, s') →
    s' = s ∧ r = L.map fun xt => (some xt.1, { ty := xt.2 })
  | [], L, n, s, s', r, _, hm, _, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
      simp only [elabParams, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.symm, by simp [h.1]⟩
  | p :: ps, L, n, s, s', r, hdm, hm, ht, htd, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨⟨x, t⟩, hp, L', hL', rfl⟩ := hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
    rcases lparam_cases hp with hp' | ⟨specs, ptrs, pps, rt, tys, rfl, hl, he⟩
    rotate_left
    · obtain ⟨res', h1, rfl⟩ := hfp st td specs ptrs x pps rt tys ps n s s' r hsh ht htd hl h
      obtain ⟨rfl, rfl⟩ := elabParams_ok hs hsh hfp ps L' n _ s' res' hdm hL' ht htd h1
      dsimp only at he
      subst he
      exact ⟨rfl, rfl⟩
    obtain ⟨specs, ptrs, t0, c0, hb, hq, hcase⟩ := hp'
    dsimp only at hcase
    rcases hcase with ⟨ptrs0, rfl, rfl, hc⟩ | ⟨d, q, sz, e, len, rfl, hsc, hd, rfl⟩
    · rw [elabParams] at h
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb ht htd h1
      simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
      have hsq : stripArrayQuals (.mk ptrs0 (.ident x)) = (.mk ptrs0 (.ident x), []) := by
        simp [stripArrayQuals, stripDirectQuals]
      simp only [hsq, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
        List.findSome?_nil, Option.isSome_none, stripCount_uncount, List.isEmpty_nil] at h
      generalize uncount ptrs0 = ptrs at h hq hb hc
      obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabDeclarator_ptrs hq h2
      obtain ⟨⟨r', s3⟩, h3, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabParams_ok hs hsh hfp ps L' n _ s3 r' hdm hL' ht htd h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      rw [ptrQ_fold _ _ _ hq]
      simp only [List.map_cons, List.cons.injEq, and_true]
      first
      | exact ⟨rfl, ladjust_adjust hc (lbaseP_shape hsh hb)⟩
      | exact ladjust_adjust hc (lbaseP_shape hsh hb)
      | rw [ladjust_adjust hc (lbaseP_shape hsh hb)]
    · rw [elabParams] at h
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb ht htd h1
      simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
      obtain ⟨hs1, hs2⟩ := stripDirectQuals_pstatic _ hd
      obtain ⟨d', q', so', hda⟩ := pstatic_array d q sz
      have hsq : stripArrayQuals (.mk ptrs (.array d q sz)) =
          (.mk ptrs (pstatic (.array d q sz)), (stripDirectQuals (.array d q sz)).2) := by
        simp only [stripArrayQuals, ← hs1]
      have hsc' : stripCount (.mk ptrs (pstatic (.array d q sz))) =
          .mk ptrs (pstatic (.array d q sz)) := by
        rw [hda]; simp [stripCount, bareDecl]
      generalize (stripDirectQuals (.array d q sz)).2 = qq at hsq hs2
      have hqq : qq.contains "_Atomic" = false ∧ Ast.countOf qq = none := by
        rcases hs2 with rfl | rfl <;> decide
      simp only [hsq, hqq, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hsc'] at h
      obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
      have hd' : ldirect (lsize dm ec) ((ptrs.foldl ptrQ { ty := t0, const := c0 }).ty)
          (pstatic (.array d q sz)) = some (x, .array e len) := by
        rw [ptrQ_fold _ _ _ hq]; exact hd
      obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect (sizeOk_lsize hs hdm) hq hd' h2
      obtain ⟨⟨r', s3⟩, h3, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabParams_ok hs hsh hfp ps L' n _ s3 r' hdm hL' ht htd h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      rw [ptrQ_fold _ _ _ hq]
      rcases hs2 with rfl | rfl <;> simp [adjustParam]

/-- Parameters whose pointer declarators have no `__counted_by`. -/
def NoCounts (ps : List Ast.Param) : Prop :=
  ∀ p ∈ ps, ∃ ss ptrs d, p = .mk ss (.mk ptrs d) ∧ ptrs.all (·.all (· == "const")) = true

theorem getLast_countOf {ptrs : List (List String)} (hq : ptrs.all (·.all (· == "const")) = true) :
    ptrs.getLast?.bind Ast.countOf = none := by
  rcases h : ptrs.getLast? with _ | q
  · rfl
  · exact allConst_countOf (List.all_eq_true.1 hq q (List.mem_of_getLast? h))

/-- Without `__counted_by`, no parameter is counted. -/
theorem paramCounts_none {ps : List Ast.Param} (hn : NoCounts ps)
    (params : List (Option String × QType)) (s : Elab.St) :
    paramCounts ps params s = .ok ([], s) := by
  unfold paramCounts
  simp only [bind, StateT.bind, Except.bind]
  rw [forIn_eq _ _ (fun _ b => b)]
  · have e : ∀ l : List (Ast.Param × Nat), l.foldl (fun b _ => b) ([] : List (Nat × Nat)) = [] := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [e]; rfl
  · intro a ha b
    obtain ⟨ss, ptrs, d, he, hq⟩ := hn a.1 (List.fst_mem_of_mem_zipIdx ha)
    obtain ⟨p, i⟩ := a
    dsimp only at he
    subst he
    simp only [getLast_countOf hq]
    rfl

/-- A loop of the elaborator whose body leaves the state alone leaves it
alone. -/
theorem forIn_keepS {α β : Type} {f : α → β → E (ForInStep β)}
    (hf : ∀ a b s r s', f a b s = .ok (r, s') → s' = s) :
    ∀ (l : List α) (b : β) (s s' : Elab.St) (r : β), forIn l b f s = .ok (r, s') → s' = s
  | [], b, s, s', r, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | a :: l, b, s, s', r, h => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    rcases h1 : f a b s with _ | ⟨y, s2⟩ <;> rw [h1] at h
    · cases h
    · cases hf a b s _ _ h1
      cases y with
      | done => simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      | yield b2 => exact forIn_keepS hf l b2 s s' r h

/-- The elaborator reads which parameters are declared with
`__counted_by`, and changes nothing. -/
theorem paramCounts_keep {ps : List Ast.Param} {params : List (Option String × QType)}
    {s s' : Elab.St} {r : List (Nat × Nat)} (h : paramCounts ps params s = .ok (r, s')) : s' = s := by
  unfold paramCounts at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  rename_i v h1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine forIn_keepS (fun a b s r s' h => ?_) _ _ _ _ _ h1
  obtain ⟨⟨ss, ⟨ptrs, d⟩⟩, i⟩ := a
  dsimp only at h
  rcases hc : ptrs.getLast?.bind Ast.countOf with _ | x <;> simp only [hc] at h
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  rcases hj : List.findIdx? (fun x_1 => x_1.fst == some x) params with _ | j <;> simp only [hj] at h
  · exact absurd h err_bind_ok
  rcases hpi : params[i]? with _ | ⟨_, ⟨ti, _, _⟩⟩ <;>
    rcases hpj : params[j]? with _ | ⟨_, ⟨tj, _, _⟩⟩ <;>
    try (simp only [hpi, hpj] at h; exact absurd h err_bind_ok)
  rw [hpi, hpj] at h
  cases ti <;> cases tj <;> (try exact absurd h err_bind_ok)
  dsimp only at h
  split at h
  · exact absurd h err_bind_ok
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem elabSpecs_void {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (h : elabSpecs n [.prim "void"] s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .void } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ specStep] at h
  · simp [specStep, PrimCount.add, PrimCount.total, PrimCount.type, pure, StateT.pure,
      Except.pure] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro x hx b s
    simp only [List.mem_singleton] at hx
    subst hx; rfl

/-- `void` as the parameter type list: no parameters (§6.7.6.3p10). -/
theorem elabParams_void {n : Nat} {s s' : Elab.St} {r : List (Option String × QType)}
    (h : elabParams n [.mk [.prim "void"] (.mk [] .none)] s = .ok (r, s')) :
    s' = s ∧ r = [(none, { ty := .void })] := by
  cases n with
  | zero => rw [elabParams] at h; exact absurd h err_ok
  | succ n =>
  rw [elabParams] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := elabSpecs_void h1
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
  have hsq : stripArrayQuals (.mk [] .none) = (.mk [] .none, []) := by
    simp [stripArrayQuals, stripDirectQuals]
  simp only [hsq, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
    List.findSome?_nil, Option.isSome_none, List.isEmpty_nil] at h
  have hsc : stripCount (.mk [] .none) = .mk [] .none := rfl
  rw [hsc] at h
  obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
  cases n with
  | zero => rw [elabDeclarator] at h2; exact absurd h2 err_ok
  | succ n =>
  rw [elabDeclarator] at h2
  simp only [bind, StateT.bind, Except.bind, List.forIn_nil, pure, StateT.pure, Except.pure] at h2
  cases n with
  | zero => rw [elabDirect] at h2; exact absurd h2 err_ok
  | succ n =>
  simp only [elabDirect, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨⟨r', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [elabParams, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem elabSpecs_ret {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec}
    {t0 : CType} {ptrs : List (List String)} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : RetSpecs st td specs t0 ptrs) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := false } } := by
  rcases hb with ⟨hb, -⟩ | ⟨hv, rfl, -⟩
  · exact elabSpecs_lbaseP hb ht htd h
  · rw [voidSpecs_eq hv] at h
    exact elabSpecs_void h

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

theorem elabSpecs_voidS {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (h : elabSpecs n [.storage "static", .prim "void"] s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .void }, storage := some "static" } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [List.forIn_cons] at h
  simp only [bind, StateT.bind, Except.bind] at h
  simp only [Option.isSome_none, Bool.false_and, Bool.or_false, pure] at h
  esimp h
  simp [PrimCount.add, PrimCount.total, PrimCount.type, pure, StateT.pure,
    Except.pure] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-- The declaration specifiers of a function definition of the fragment,
`static` first or not (`lnoStatic`), give the return type, with the
storage-class specifier `lstg`, and nothing else (§6.7.1, §6.9.1p2). -/
theorem elabSpecs_retS {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec}
    {t0 : CType} {ptrs : List (List String)} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : RetSpecs st td (lnoStatic specs) t0 ptrs) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := false }, storage := lstg specs } ∧
      (lstg specs = none ∨ lstg specs = some "static") := by
  rcases lnoStatic_cases specs with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2]
    rw [e1] at h
    refine ⟨?_, ?_, .inr rfl⟩ <;>
    rcases hb with ⟨hb, -⟩ | ⟨hv, rfl, -⟩
    · exact (elabSpecs_stor (k := "static") (by decide) hb ht htd h).1
    · rw [voidSpecs_eq hv] at h; exact (elabSpecs_voidS h).1
    · exact (elabSpecs_stor (k := "static") (by decide) hb ht htd h).2
    · rw [voidSpecs_eq hv] at h; exact (elabSpecs_voidS h).2
  · rw [e1] at hb
    rw [e2]
    obtain ⟨h1, h2⟩ := elabSpecs_ret hb ht htd h
    exact ⟨h1, h2, .inl rfl⟩

theorem lfunDecl_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {ret : CType} {params : List (String × CType)}
    (h : lfunDecl dm ec st td specs d = some (x, ret, params)) :
    ∃ ptrs pps t0, d = .mk ptrs (.func (.ident x) pps false) ∧ RetSpecs st td specs t0 ptrs ∧
      ptrs.all (·.isEmpty) = true ∧ lparams dm ec st td pps = some params ∧
      ret = (ptrDecl (t0, false) ptrs).1 := by
  unfold lfunDecl at h
  split at h
  · rename_i ptrs x' pps
    rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, _ | _⟩ <;> rw [hb] at h <;> dsimp only at h
    · split at h
      · rename_i hp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
        obtain ⟨hv, rfl⟩ := hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨[], pps, .void, rfl, .inr ⟨hv, rfl, rfl⟩, rfl, hps, rfl⟩
      · cases h
    · split at h
      · rename_i hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        simp only [Bool.and_eq_true] at hp
        exact ⟨ptrs, pps, t0, rfl, .inl ⟨hb, hp.2⟩, hp.1, hps, rfl⟩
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

theorem allEmpty_const {ptrs : List (List String)} (h : ptrs.all (·.isEmpty) = true) :
    ptrs.all (·.all (· == "const")) = true := by
  rw [List.all_eq_true] at h ⊢
  intro q hq
  have := h q hq
  simp only [List.isEmpty_iff] at this
  subst this; rfl

theorem lparam_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (hsh : TdShape td) {p : Ast.Param}
    {xt : String × CType} (h : lparam dm ec st td p = some xt) :
    ∃ specs d, p = .mk specs d ∧ specs ≠ [] ∧ baseTy xt.2 = true := by
  rcases lparam_cases h with h' | ⟨specs, ptrs, pps, r, tys, rfl, hl, he⟩
  rotate_left
  · refine ⟨_, _, rfl, ?_, by rw [he]; rfl⟩
    rintro rfl
    unfold lprotoDecl at hl
    rcases hb : lbaseP st td [] ptrs with _ | tc
    · simp [hb, voidSpecs] at hl
    · exact lbaseP_ne_nil hb
  obtain ⟨specs, ptrs, t0, c0, hb, -, hcase⟩ := h'
  have hne : specs ≠ [] := by
    rintro rfl
    exact lbaseP_ne_nil hb
  rcases hcase with ⟨_, rfl, -, he⟩ | ⟨_, _, _, _, _, rfl, -, -, he⟩
  · exact ⟨_, _, rfl, hne, ladjust_baseTy he (lbaseP_shape hsh hb)⟩
  · exact ⟨_, _, rfl, hne, by rw [he]; rfl⟩

theorem mapM_lparam {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (hsh : TdShape td) :
    ∀ {pps : List Ast.Param} {params : List (String × CType)},
    pps.mapM (lparam dm ec st td) = some params → pps.length = params.length ∧
      (∀ xt ∈ params, baseTy xt.2 = true) ∧ ∀ p ∈ pps, ∃ specs d, p = .mk specs d ∧ specs ≠ []
  | [], params, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | p :: pps, params, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xt, hp, L', hL', rfl⟩ := h
    obtain ⟨hl, ht, hs⟩ := mapM_lparam hsh hL'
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
    {td : String → Option (CType × Bool)} (hsh : TdShape td) {pps : List Ast.Param}
    {params : List (String × CType)} (h : lparams dm ec st td pps = some params) :
    Ast.identList? pps = none ∧ pps.isEmpty = false := by
  unfold lparams at h
  split at h
  · cases h
  · exact ⟨rfl, rfl⟩
  · rename_i hne _
    obtain ⟨-, -, hs⟩ := mapM_lparam hsh h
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

/-- A new scope declares no enumeration constant. -/
theorem IceAgrees.push {s : Elab.St} (h : IceAgrees dm (PEnv.ofEcs ec) s) :
    IceAgrees dm (PEnv.ofEcs ec) { s with ids := [] :: s.ids, tags := [] :: s.tags } :=
  ⟨h.dm, fun x v hx => by simpa [List.findSome?_cons] using h.enum x v hx,
    fun _ _ _ h => by simp [PEnv.ofEcs] at h⟩

/-- The elaborator on the parameter type list of a function definition
of the fragment, in its scope (§6.2.1p4): the state after it is the one
before. -/
theorem inScope_params {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {pps : List Ast.Param}
    {params : List (String × CType)} {n : Nat} {s s' : Elab.St}
    {r : List (Option String × QType)} (hs : Sane dm) (hfp : FnPtrElab)
    (hdm : IceAgrees dm (PEnv.ofEcs ec) s) (hsh : TdShape td)
    (hps : lparams dm ec st td pps = some params) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : inScope (elabParams n pps) s = .ok (r, s')) :
    s' = s ∧ ((r = [(none, { ty := .void })] ∧ params = []) ∨
      r = params.map fun xt => (some xt.1, { ty := xt.2 })) := by
  unfold inScope at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, StateT.pure, Except.pure] at h
  obtain ⟨⟨r1, s1⟩, h1, h⟩ := bind_ok.1 h
  have ht' : TagsOk st { s with ids := [] :: s.ids, tags := [] :: s.tags } :=
    fun tg k c h' => ht tg k c h'
  have key : s1 = { s with ids := [] :: s.ids, tags := [] :: s.tags } ∧
      ((r1 = [(none, { ty := .void })] ∧ params = []) ∨
        r1 = params.map fun xt => (some xt.1, { ty := xt.2 })) := by
    unfold lparams at hps
    split at hps
    · cases hps
    · cases hps
      obtain ⟨e1, e2⟩ := elabParams_void h1
      exact ⟨e1, .inl ⟨e2, rfl⟩⟩
    · obtain ⟨e1, e2⟩ := elabParams_ok hs hsh hfp _ _ _ { s with ids := [] :: s.ids, tags := [] :: s.tags }
        _ _ hdm.push hps ht' htd.push h1
      exact ⟨e1, .inr e2⟩
  obtain ⟨rfl, hr⟩ := key
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, hr⟩

/-- The elaborator on the declarator of a function definition of the
fragment (§6.7.6.3, §6.9.1p2): the identifier, the function type with
a prototype, and the parameters, with no `__counted_by`. -/
theorem elabDeclarator_fun {st : String → Option (CompositeKind × String)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {x : String} {pps : List Ast.Param} {t0 : CType}
    {params : List (String × CType)} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Bool)} (hsh : TdShape td)
    (hb : RetSpecs st td specs t0 ptrs) (hpt : ptrs.all (·.isEmpty) = true)
    (hs : Sane dm) (hfp : FnPtrElab) (hdm : IceAgrees dm (PEnv.ofEcs ec) s)
    (hps : lparams dm ec st td pps = some params) (ht : TagsOk st s)
    (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := false } (.mk ptrs (.func (.ident x) pps false)) s =
      .ok (di, s')) :
    s' = s ∧ ∃ cs, di = {
      name := some x
      ty := { ty := .function (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) false }
      params := some (params.map fun xt => (some xt.1, { ty := xt.2 }))
      counts := cs } := by
  have hq := allEmpty_const hpt
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hbt : (baseTy (ptrDecl (t0, false) ptrs).1 || (ptrDecl (t0, false) ptrs).1 == .void) = true := by
    rcases hb with ⟨hb, hr⟩ | ⟨-, rfl, rfl⟩
    · rcases lbaseP_shape hsh hb with h | ⟨e, n, h⟩
      · simp [h]
      · rw [h] at hr; cases hr
    · simp [ptrDecl]
  have hf : isFunc (ptrDecl (t0, false) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, false) ptrs).1 <;> simp [baseTy, isFunc]
  obtain ⟨hid, hne⟩ := lparams_identList hsh hps
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  generalize (ptrDecl (t0, false) ptrs).1 = r at h hbt ⊢
  cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq] at hbt <;> dsimp only at h <;>
  · rcases h1 : inScope (elabParams n pps) s with _ | ⟨r, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, hr⟩ := inScope_params hs hfp hdm hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : ∀ L : List (String × CType), (∀ xt ∈ L, baseTy xt.2 = true) →
        ((L.map fun xt => ((some xt.1 : Option String), ({ ty := xt.2 } : QType))).any
          fun x => x.snd.ty == CType.void) = false := by
      intro L hL
      rw [List.any_eq_false]
      intro a ha
      obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ha
      have := hL xt hxt
      revert this; cases xt.2 <;> simp [baseTy]
    have hbase : ∀ xt ∈ params, baseTy xt.2 = true := by
      unfold lparams at hps
      split at hps
      · cases hps
      · cases hps; simp
      · exact (mapM_lparam hsh hps).2.1
    split at h
    · have hp0 : params = [] := by
        rcases hr with ⟨-, h⟩ | h
        · exact h
        · rcases params with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at h
      subst hp0
      cases n with
      | zero =>
        unfold inScope at h1
        simp [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, elabParams, err, throw, throwThe, MonadExceptOf.throw, StateT.lift,
          get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h1
      | succ n =>
        simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, elabDirect,
          Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨cs, s2⟩, h2, h⟩ := bind_ok.1 h
        cases paramCounts_keep h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, cs, by simp⟩
    · rename_i hn'
      obtain rfl : r = params.map fun xt => (some xt.1, { ty := xt.2 }) := by
        rcases hr with ⟨rfl, -⟩ | h
        · exact (hn' rfl).elim
        · exact h
      cases n with
      | zero =>
        unfold inScope at h1
        simp [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, elabParams, err, throw, throwThe, MonadExceptOf.throw, StateT.lift,
          get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h1
      | succ n =>
        simp only [Bool.false_eq_true, ↓reduceIte, hv _ hbase, elabDirect,
          Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        obtain ⟨⟨cs, s2⟩, h2, h⟩ := bind_ok.1 h
        cases paramCounts_keep h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, cs, by simp⟩

/-! ## The function definition -/

theorem stripIdents_fun {ptrs : List (List String)} {x : String} {pps : List Ast.Param}
    (h : Ast.identList? pps = none) :
    stripIdents (.mk ptrs (.func (.ident x) pps false)) = (.mk ptrs (.func (.ident x) pps false), none) := by
  simp [stripIdents, stripDirectIdents, Parse.isJustName, h]

theorem iteS_ok' {α : Type} {c : Prop} [Decidable c] {A B : E α} {s : Elab.St}
    {x : α × Elab.St} (h : (if c then A else B) s = .ok x) :
    (c ∧ A s = .ok x) ∨ (¬c ∧ B s = .ok x) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact .inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact .inr ⟨hc, h⟩

/-- The linkage of a function: its name in the core program; only the
identifiers with linkage change (§6.2.2). -/
theorem linkName_ok {x : String} {st : Option String} {isFun : Bool} {s s' : Elab.St} {c : Ident}
    (h : linkName x st isFun s = .ok (c, s')) : s' = s ∨ ∃ l, s' = { s with links := l } := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure] at h
  rcases hp : s.links.lookup x with _ | ⟨c', i⟩ <;> simp only [hp] at h
  · esimp h
    exact .inr ⟨_, h.2.symm⟩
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

/-- The declaration of a function with a prototype: the type is the one
the declarator gives, which is the composite type with that of an
earlier compatible declaration with a prototype (§6.2.7p3, p4,
§6.7.6.3p15); only the declarations of functions change, and the names
of the functions stay. -/
theorem declareFun_ok {x : String} {c : Ident} {ret : CType} {tys : List CType} {s s' : Elab.St}
    {t : CType} {cs : List (Nat × Nat)}
    (h : declareFun x c (.function ret tys false) true none true false false cs s =
      .ok (t, s')) :
    t = .function ret tys false ∧ ∃ fs, s' = { s with funSigs := fs } ∧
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
    refine ⟨rfl, _, rfl, fun n hn => ?_⟩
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
    refine ⟨?_, _, rfl, fun n hn => ?_⟩
    · split
      · rfl
      · rename_i hn
        unfold funCompatible at hc
        have hn' : isNoProto s.funSigs[i]!.ty = false := by simpa using hn
        have hp : isNoProto (CType.function ret tys false) = false := by cases tys <;> rfl
        simp only [hn', hp] at hc
        split at hc <;> simp at hc <;> exact hc.2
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
(§6.2.1p4, §6.9.1p9); `ps` are the core parameters. -/
def ParamsRun : List (String × CType) → Elab.St → List (Ident × CType) → Elab.St → Prop
  | [], s, [], s' => s' = s
  | (x, t) :: l, s, (c, t') :: ps, s' => t' = t ∧ c ∉ s.used ∧ s.isGlobalName c = false ∧
      ∃ rg, ParamsRun l { s with
        used := c :: s.used
        ids := bindIds s.ids x (.var c { ty := t } false)
        registers := rg } ps s'
  | _, _, _, _ => False

theorem ParamsRun.frame : ∀ {l : List (String × CType)} {s : Elab.St} {ps : List (Ident × CType)}
    {s' : Elab.St}, ParamsRun l s ps s' →
    ∃ u i r, s' = { s with used := u, ids := i, registers := r }
  | [], s, [], s', h => ⟨s.used, s.ids, s.registers, by rw [h]⟩
  | (x, t) :: l, s, (c, t') :: ps, s', h => by
    obtain ⟨-, -, -, rg, h⟩ := h
    obtain ⟨u, i, r, rfl⟩ := ParamsRun.frame h
    exact ⟨u, i, r, rfl⟩
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => h.elim

/-- The loop of `elabFun` on the parameters. -/
theorem forIn_params {γ : Type} {k : Nat} {D : DataModel} {T : TypeEnv}
    {f : String × CType → List (Ident × CType) × List (Ident × CType) × List γ →
      E (ForInStep (List (Ident × CType) × List (Ident × CType) × List γ))} :
    ∀ (l : List (String × CType)), (∀ a ∈ l, ∀ (acc : List (Ident × CType)) s r s', acc.length < k →
      s.dm = D → s.tenv = T →
      f a (acc, [], []) s = .ok (r, s') → ∃ c rg, r = .yield (acc ++ [(c, a.2)], [], []) ∧
        c ∉ s.used ∧ s.isGlobalName c = false ∧
        s' = { s with
          used := c :: s.used
          ids := bindIds s.ids a.1 (.var c { ty := a.2 } false)
          registers := rg }) →
    ∀ (acc : List (Ident × CType)) s res s', acc.length + l.length ≤ k → s.dm = D → s.tenv = T →
      forIn l (acc, [], []) f s = .ok (res, s') →
      ∃ ps, res = (acc ++ ps, [], []) ∧ ParamsRun l s ps s'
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
theorem ParamsRun.props : ∀ {l : List (String × CType)} {s : Elab.St} {ps : List (Ident × CType)}
    {s' : Elab.St}, ParamsRun l s ps s' → s.ids ≠ [] →
    ps.map (·.2) = l.map (·.2) ∧ (ps.map (·.1)).Nodup ∧
      (∀ c ∈ ps.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false) ∧
      s'.ids.tail = s.ids.tail ∧ s'.ids.length = s.ids.length
  | [], s, [], s', h, _ => by subst h; simp
  | (x, t) :: l, s, (c, t') :: ps, s', h, hne => by
    obtain ⟨rfl, hu, hg, rg, h⟩ := h
    have hne' : bindIds s.ids x (.var c { ty := t' } false) ≠ [] := by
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
types `l`, denote the objects at `qs` (§6.2.1p4, §6.9.1p9). -/
def bindParams (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) : PEnv :=
  (l.zip qs).foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 false p)) σ

/-- The agreement of scopes after the parameters are declared: each
denotes its object, which its core parameter is in the core
environment. -/
theorem ParamsRun.pagrees {ctx : Ctx Stmt} {env : C.Env} : ∀ {l : List (String × CType)}
    {s : Elab.St} {ps : List (Ident × CType)} {s' : Elab.St} {σ : PEnv} {qs : List Pointer},
    ParamsRun l s ps s' → PAgrees dm σ s ctx env → Pend env ps qs →
    PAgrees dm (bindParams σ l qs) s' ctx env
  | [], s, [], s', σ, qs, h, ha, hp => by
    subst h
    cases qs with
    | nil => exact ha
    | cons _ _ => cases hp
  | (x, t) :: l, s, (c, t') :: ps, s', σ, q :: qs, h, ha, hp => by
    obtain ⟨rfl, hu, hg, rg, h⟩ := h
    obtain ⟨hq, hp⟩ := hp
    have h1 := ha.bindObj (x := x) (t := t') (c := false) (core := c) (p := q) s.blocks
      (fun _ _ => rfl) (by rw [hq]; rfl)
    have h2 : PAgrees dm (σ.bind x (.obj t' false q)) { s with
        used := c :: s.used
        ids := bindIds s.ids x (.var c { ty := t' } false)
        registers := rg } ctx env :=
      h1.same rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl
    show PAgrees dm (bindParams (σ.bind x (.obj t' false q)) l qs) s' ctx env
    exact ParamsRun.pagrees h h2 hp
  | (_, _) :: _, _, (_, _) :: _, _, _, [], h, _, hp => hp.elim
  | [], _, _ :: _, _, _, _, h, _, _ | _ :: _, _, [], _, _, _, h, _, _ => h.elim

theorem bindParams_call (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} :
    ∀ (σ : PEnv) (l : List (String × CType)) (qs : List Pointer),
    bindParams { σ with call := cl, sigs := sg } l qs = { bindParams σ l qs with call := cl, sigs := sg }
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | σ, (x, t) :: l, q :: qs => bindParams_call cl (σ.bind x (.obj t false q)) l qs

theorem bindParams_withTy : ∀ (σ τ : PEnv) (l : List (String × CType)) (qs : List Pointer),
    bindParams (σ.withTy τ) l qs = (bindParams σ l qs).withTy τ
  | _, _, [], _ => rfl
  | _, _, _ :: _, [] => rfl
  | σ, τ, (x, t) :: l, q :: qs => bindParams_withTy (σ.bind x (.obj t false q)) τ l qs

theorem tagsI_enter_ret_call (σ : PEnv) (r : CType)
    (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)} (items : List Ast.BlockItem) :
    (tagsI dm ({ σ with ret := r, call := cl, sigs := sg } : PEnv).enter items).tags =
      (tagsI dm σ.enter items).tags := by
  rw [show ({ σ with ret := r, call := cl, sigs := sg } : PEnv).enter =
    ({ σ with ret := r, call := cl, sigs := sg } : PEnv).enter.withTy σ.enter from rfl, tagsI_withTy]
  rfl

/-- The parameters as a block is entered: no tag is declared in it yet. -/
theorem bindParams_enter (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) :
    (bindParams σ l qs).enter = (bindParams σ l qs).withTy σ.enter := by
  conv => lhs; rw [← PEnv.withTy_self σ, bindParams_withTy]
  rfl

theorem bindParams_tags (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) :
    (bindParams σ l qs).tags = σ.tags := by
  rw [← PEnv.withTy_self σ, bindParams_withTy]; rfl

theorem bindParams_bits : ∀ (σ : PEnv) (l : List (String × CType)) (qs : List Pointer),
    (bindParams σ l qs).bits = σ.bits
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | σ, (x, t) :: l, q :: qs => bindParams_bits (σ.bind x (.obj t false q)) l qs

theorem bindParams_cq (σ : PEnv) (l : List (String × CType)) (qs : List Pointer) :
    (bindParams σ l qs).cq = σ.cq := by
  rw [← PEnv.withTy_self σ, bindParams_withTy]; rfl

/-- The structure and union types the body of a function declares, with
its parameters in scope, are those it declares without them. -/
theorem tagsI_params (σ : PEnv) (r : CType) (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)}
    (l : List (String × CType)) (qs : List Pointer) (items : List Ast.BlockItem) :
    tagsI dm (bindParams { σ with ret := r, call := cl, sigs := sg } l qs).enter items =
      (bindParams { σ with ret := r, call := cl, sigs := sg } l qs).enter.withTy (tagsI dm σ.enter items) := by
  rw [bindParams_enter, tagsI_withTy,
    show ({ σ with ret := r, call := cl, sigs := sg } : PEnv).enter =
      ({ σ with ret := r, call := cl, sigs := sg } : PEnv).enter.withTy σ.enter from rfl, tagsI_withTy]
  rfl

theorem PEnv.erase_bind' (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).erase = σ.erase.bind x d.erase := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem bindParams_erase : ∀ (σ1 σ2 : PEnv) (l : List (String × CType)) (qs : List Pointer),
    σ1.erase = σ2.erase → qs.length = l.length →
    (bindParams σ1 l qs).erase = (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 false default)) σ2).erase
  | _, _, [], [], h, _ => h
  | σ1, σ2, (x, t) :: l, q :: qs, h, hl => by
    refine bindParams_erase (σ1.bind x (.obj t false q)) (σ2.bind x (.obj t false default)) l qs
      ?_ (by simpa using hl)
    rw [PEnv.erase_bind', PEnv.erase_bind', h]
    rfl
  | _, _, [], _ :: _, _, hl | _, _, _ :: _, [], _, hl => by simp at hl

/-- The body of a function definition of the fragment is of the
fragment wherever its parameters are and whatever the calls in it mean. -/
theorem litemsOk_params {σ : PEnv} {l : List (String × CType)} {qs : List Pointer}
    {body : List Ast.BlockItem} (cl : String → List SV → Mem → Except Err (Option SV × Mem))
    {sg : String → Option (CType × List CType)}
    (hl : qs.length = l.length)
    (h : litemsOk dm (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 false default)) σ) body = true) :
    litemsOk dm (bindParams { σ with call := cl, sigs := sg } l qs) body = true := by
  rw [bindParams_call, litemsOk_call, ← litemsOk_erase, bindParams_erase σ σ l qs rfl hl,
    litemsOk_erase]
  exact h

/-- The agreement does not depend on the parameters the elaborator knows
to be declared with `__counted_by`, which only the safe profile reads. -/
theorem PAgrees.counts {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env}
    (h : PAgrees dm σ s ctx env) (cn : List (Ident × Ident × IntKind)) :
    PAgrees dm σ { s with counts := cn } ctx env := { h with }

/-- The elaborator's state as it declares the parameters of the
function `x` of core name `c` and type `ret (tys)`: in a scope of its own
(§6.2.1p4), with `x` bound to the function, the core names of `body`'s
`extern` declarations taken, and no block objects yet. -/
def FunSt (s : Elab.St) (x : String) (c : Ident) (lk : List (String × Ident × Bool))
    (fs : Array FunSig) (ret : CType) (tys : List CType) (body : List Ast.BlockItem) : Elab.St :=
  { s with links := lk, funSigs := fs, ids := [] :: bindIds s.ids x (.func c (.function ret tys false)),
           tags := [] :: s.tags, fname := x, ret := ret, used := itemsExterns body, blocks := [[]],
           labels := [], gotos := [], loops := 0, switches := [], va := none, registers := [],
           inlBad := none, counts := [] }

/-- The objects in scope at file scope are objects of the program: their
core names are those of objects with static storage duration (§6.2.4p3). -/
def FileObjs (σ : PEnv) (s : Elab.St) : Prop :=
  ∀ y t c p, σ.ids y = some (.obj t c p) → ∃ core q st,
    s.ids.findSome? (·.lookup y) = some (.var core q st) ∧ s.isGlobalName core = true

theorem funSt_ids {s : Elab.St} (hne : s.ids ≠ []) (x : String) (c : Ident)
    (lk : List (String × Ident × Bool)) (fs : Array FunSig) (ret : CType) (tys : List CType)
    (body : List Ast.BlockItem) (y : String) :
    (FunSt s x c lk fs ret tys body).ids.findSome? (·.lookup y) =
      if y = x then some (.func c (.function ret tys false)) else s.ids.findSome? (·.lookup y) :=
  findSome_bindIds hne x y _

/-- The parameters of a function definition of the fragment are of
object types of the fragment (§6.9.1p7, `ldeclOk`). -/
theorem lfunOk_objTy {σ : PEnv} {ret : CType} {params : List (String × CType)}
    {body : List Ast.BlockItem} (h : lfunOk dm σ ret params body = true) :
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
    {ret : CType} {tys : List CType} {lk : List (String × Ident × Bool)} {fs : Array FunSig}
    {body : List Ast.BlockItem} {call' : String → List SV → Mem → Except Err (Option SV × Mem)}
    {sg : String → Option (CType × List CType)}
    {p : Pointer} (ha : PAgrees dm { σ0 with call := call', sigs := sg } s0 ctx []) (hfo : FileObjs σ0 s0)
    (hfs : ∀ n, s0.funSigs.any (·.name == n) = true → fs.any (·.name == n) = true)
    (hlen : tys.length ≤ 8) (htys : ∀ t ∈ tys, objTy σ0.tags t = true)
    (hp : ctx.funPtrs.lookup c = some p) (hcg : c = g)
    (hcall : CallOk s0.dm ctx (coreFunType ret tys false) p ret tys (call' g)) :
    PAgrees dm { σ0.bind x (.fn g ret tys) with ret := ret, call := call', sigs := sg }
      (FunSt s0 x c lk fs ret tys body) ctx [] := by
  have hid := funSt_ids ha.scope x c lk fs ret tys body
  have hb : ∀ y, ({ σ0.bind x (.fn g ret tys) with ret := ret, call := call', sigs := sg } : PEnv).ids y =
      if y = x then some (.fn g ret tys) else σ0.ids y := fun _ => rfl
  refine ⟨ha.dm, ha.guard, fun y t c' p' hy => ?_, fun y v hy => ?_, ha.tenv, ha.ctenv, ha.pos,
    ha.bits, ha.bitsOk, ha.bitsIn, ha.flex, ha.quals, rfl, fun y t c' p' hy => ?_, List.cons_ne_nil _ _,
    fun tg k c' h' => ha.stag tg k c' h', ha.lay, fun y g' r ps hy => ?_, fun y g' r ps hy => ?_,
    ha.cnt, ha.comps, ha.impl, ha.complete, ha.qdef, fun y t c' hy => ?_, ha.sigs⟩
  rotate_right
  · by_cases hyx : y = x
    · subst hyx; simp [PEnv.tds, PEnv.bind] at hy
    · have e : ({ σ0.bind x (.fn g ret tys) with ret := ret, call := call', sigs := sg } : PEnv).tds y =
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
    obtain ⟨core, q, st, h1, h2⟩ := hfo y t c' p' hy
    refine ⟨core, q, st, h1, .inr ?_⟩
    simp only [Elab.St.isGlobalName, Bool.or_eq_true] at h2 ⊢
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (hfs core h2)
  · rw [hb] at hy
    split at hy
    · rename_i hyx
      cases hy
      subst hyx
      rw [hid]; simp only [↓reduceIte]
      subst hcg
      exact ⟨p, rfl, hlen, hp, hcall⟩
    · rename_i hyx
      rw [hid]; simp only [hyx, ↓reduceIte]
      exact ha.fn y g' r ps hy
  · rw [hb] at hy
    split at hy
    · cases hy
      exact htys
    · exact ha.fnps y g' r ps hy

set_option maxHeartbeats 600000 in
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
    {params : List (String × CType)} (g : String) (frame : Nat)
    (hd : lfunDecl dm σ0.ecs σ0.stags σ0.tds (lnoStatic specs) d = some (x, ret, params))
    (hok : lfunOk dm (σ0.bind x (.fn g ret (params.map (·.2)))) ret params body = true)
    (ht : TagsOk σ0.stags s0) (htd : TdOk σ0.tds s0.ids) (hsh : TdShape σ0.tds) (hdm : s0.dm = dm)
    (hic : IceAgrees dm (PEnv.ofEcs σ0.ecs) s0) (hte : s0.tenv = σ0.tags)
    (hpos : ∀ ci ∈ σ0.tags, 0 < ci.size)
    (he : elabFun specs d [] body s0 = .ok ((), s1)) :
    ∃ c fd, s1.funs.back? = some fd ∧ fd.name = c ∧ fd.ret = ret ∧
      fd.params.map (·.2) = params.map (·.2) ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem))
        (sg : String → Option (CType × List CType)) (p : Pointer),
        ctx.dm = dm → PAgrees dm { σ0 with call := call', sigs := sg } s0 ctx [] → FileObjs σ0 s0 →
        TExt (tagsS dm (σ0.bind x (.fn g ret (params.map (·.2)))) (.compound body)).tags ctx.tenv →
        ctx.funPtrs.lookup c = some p → c = g →
        CallOk s0.dm ctx (coreFunType ret (params.map (·.2)) false) p ret (params.map (·.2))
          (call' g) →
        s1.ids.findSome? (·.lookup x) = some (.func c (.function ret (params.map (·.2)) false)) ∧
        ∀ qs : List Pointer, qs.length = params.length →
          AgreeL dm (LFun.env {
              σ := σ0.bind x (.fn g ret (params.map (·.2)))
              ret := ret
              params := params
              body := body
              frame := frame } sg call' qs)
            .int ctx (benv fd.params qs []) fd.body (.compound body) := by
  obtain ⟨ptrs, pps, t0, rfl, hb, hpt, hps, rfl⟩ := lfunDecl_some hd
  obtain ⟨hid, -⟩ := lparams_identList hsh hps
  unfold elabFun at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨info, sa⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨rfl, rfl, hstg⟩ := elabSpecs_retS hb ht htd h1
  generalize lstg specs = stg at hstg he
  rcases hstg with rfl | rfl
  all_goals
    simp only [stripIdents_fun hid] at he
    esimp he
    obtain ⟨⟨di, sb⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨rfl, cs, rfl⟩ := elabDeclarator_fun hsh hb hpt hs.sane hfp hic hps ht htd h2
    have hsc : lretTy σ0.tags (ptrDecl (t0, false) ptrs).1 = true := by
      simp only [lfunOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
    have key : ∃ (c : Ident) (lk : List (String × Ident × Bool)) (fs : Array FunSig)
        (ps : List (Ident × CType)) (u9 : List Ident) (i9 : List (List (String × Binding)))
        (r9 : List Ident) (cn : List (Ident × Ident × IntKind)) (css : List Stmt) (sQ : Elab.St),
        (∀ n, sb.funSigs.any (·.name == n) = true → fs.any (·.name == n) = true) ∧
        ParamsRun params (FunSt sb x c lk fs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body) ps
          { FunSt sb x c lk fs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body with
            used := u9, ids := i9, registers := r9 } ∧
        elabItems fuel body { FunSt sb x c lk fs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body with
            used := u9, ids := i9, registers := r9, counts := cn } = .ok (css, sQ) ∧
        s1.ids = sQ.ids.tail ∧ ∃ fd : FunDef, s1.funs.back? = some fd ∧ fd.name = c ∧
          fd.ret = (ptrDecl (t0, false) ptrs).1 ∧ fd.params = ps ∧
          fd.body = .block (sQ.blocks.head?.getD []) (seqs css) := by
      generalize (ptrDecl (t0, false) ptrs).1 = ret at he hsc hok ⊢
      cases ret <;> simp only [lretTy, reduceCtorEq] at hsc <;> esimp he <;>
      · try rw [isComplete_scalar rfl] at he
        try rw [isComplete_objTy hs hpos hsc hdm hte] at he
        try esimp he
        obtain ⟨⟨u, sc⟩, h3, he⟩ := bind_ok.1 he
        cases checkFree_ok h3
        obtain ⟨⟨c, sd⟩, h4, he⟩ := bind_ok.1 he
        have hl := linkName_ok h4
        have hhb0 : hasBlock (params.map (·.2)) false = false := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          simp [hasBlock]; omega
        simp only [hhb0, Bool.false_eq_true, and_false, ↓reduceIte] at he
        esimp he
        obtain ⟨⟨T, se⟩, h5, he⟩ := bind_ok.1 he
        obtain ⟨rfl, fs, rfl, hfs⟩ := declareFun_ok h5
        simp only [bindId_eq] at he
        obtain ⟨⟨r6, sF⟩, h6, he⟩ := bind_ok.1 he
        obtain ⟨⟨u8, sG⟩, -, he⟩ := bind_ok.1 he
        simp only [Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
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
        obtain ⟨ps, rfl, hpr⟩ := forIn_params (k := params.length) (D := dm) (T := σ0.tags) params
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
            (by rcases hl with rfl | ⟨l, rfl⟩ <;> exact hdm)
            (by rcases hl with rfl | ⟨l, rfl⟩ <;> exact hte) h8
        obtain ⟨u9, i9, r9, rfl⟩ := hpr.frame
        esimp h7
        obtain ⟨⟨css, sQ'⟩, h9, h7⟩ := bind_ok.1 h7
        simp only [Except.ok.injEq, Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        esimp h6
        obtain ⟨rfl, rfl⟩ := h6
        dsimp only at hl hfs
        rcases hl with rfl | ⟨l, rfl⟩
        · exact ⟨c, _, fs, ps, u9, i9, r9, _, css, sQ', hfs, hpr, h9, rfl, _, Array.back?_push .., rfl, rfl, rfl, by simp⟩
        · exact ⟨c, _, fs, ps, u9, i9, r9, _, css, sQ', hfs, hpr, h9, rfl, _, Array.back?_push .., rfl, rfl, rfl, by simp⟩
    obtain ⟨c, lk, fs, ps, u9, i9, r9, cn, css, sQ, hfs, hpr, h9, hids, fd, hfd, hn, hr, hp, hbody⟩ := key
    obtain ⟨hty, hnd, hfr, htl, hlen'⟩ := hpr.props (List.cons_ne_nil _ _)
    refine ⟨c, fd, hfd, hn, hr, by rw [hp, hty], by rw [hp]; exact hnd,
      fun ctx call' sg p hc ha hfo htb hcp hcg hcall => ?_⟩
    have hok0' := hok
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, hokb⟩ := hok
    have ha0 := funSt_pagrees (x := x) (lk := lk) (fs := fs) (body := body) ha hfo hfs (by simpa using hlen)
      (lfunOk_objTy (σ := σ0.bind _ _) hok0') hcp hcg hcall
    have hl2 : 2 ≤ i9.length := by
      rw [hlen']
      show 2 ≤ (bindIds sb.ids x _).length + 1
      cases sb.ids <;> simp [bindIds]
    have main : ∀ qs : List Pointer, qs.length = params.length →
        litemsOk dm (bindParams { σ0.bind x (.fn g (ptrDecl (t0, false) ptrs).1 (params.map (·.2))) with
          ret := (ptrDecl (t0, false) ptrs).1
          call := call', sigs := sg } params qs).enter body = true ∧
        PAgrees dm (bindParams { σ0.bind x (.fn g (ptrDecl (t0, false) ptrs).1 (params.map (·.2))) with
          ret := (ptrDecl (t0, false) ptrs).1
          call := call', sigs := sg } params qs).enter
          { FunSt sb x c lk fs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body with
            used := u9, ids := i9, registers := r9, counts := cn } ctx (benv ps qs []) ∧
        TExt (tagsI dm (bindParams { σ0.bind x (.fn g (ptrDecl (t0, false) ptrs).1 (params.map (·.2))) with
          ret := (ptrDecl (t0, false) ptrs).1
          call := call', sigs := sg } params qs).enter body).tags ctx.tenv := by
      intro qs hl
      refine ⟨?_, ((hpr.pagrees (ha0.fresh hfr qs) ?_).enter).counts cn, ?_⟩
      · rw [bindParams_enter, ← bindParams_withTy]
        exact litemsOk_params call' hl hokb
      · apply benv_new ps qs [] hnd
        rw [hl, ← List.length_map (f := (·.2)), ← hty, List.length_map]
      · rw [bindParams_enter, tagsI_withTy, PEnv.withTy_tags, tagsI_enter_ret_call]
        rw [tagsS_compound] at htb
        exact htb
    have hh : ∀ (σ' : PEnv), σ'.here = [] → HereAg σ'
        { FunSt sb x c lk fs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body with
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
      obtain ⟨kq, D, hbD, hD, hnD, hfD, -, hag⟩ :=
        (lstmtClaim hs hc fuel _ _).2 body _ css sQ [] [] hokq haq (hh _ rfl) htq rfl hl2 h9
      rw [hbody, hbD, hp]
      simp only [List.nil_append, List.head?_cons, Option.getD_some]
      exact agreeL_blockD hc htq hD (litemsOk_sizes hs (TExt.refl _) kq.ty.pos hokq)
        (fun qs' hl' => hag _ qs' (haq.fresh hfD qs') (benv_new D qs' _ hnD hl'))

end safecc.Front.Sem
