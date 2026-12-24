-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Expr

/-!
# Initializer lists, for the compiled compiler

`initItems` puts the leaves of each initializer at the end of those so far,
which takes time quadratic in the number of leaves: seconds for a table of
some ten thousand numbers. `initItemsR` keeps them in reverse order and
reverses them at the end. `initObjectR` is `initObject` with it, and is
proved equal (`initObject_eq_R`), so the compiled code of the declarations of
objects takes it. An initializer inside an expression, of a compound literal,
is still that of `initObject`.
-/

namespace safecc.Front.Elab

open safecc.C

mutual

/-- `initObject` with `initListR`. -/
def initObjectR : Nat → CType → Nat → Expr → Ast.Init → E (List Leaf × Nat)
  | 0, _, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv, i => do
    match t, i with
    | .array (.int e) len, .expr x =>
      match asString x with
      | some (k, vs) =>
        if !stringFits (← get).dm k e then err "a string literal of the wrong kind for the array"
        stringLeaves e len off lv vs
      | none => err "an array is initialized with an expression (C17 6.7.9p16)"
    | .array (.int e) len, .list [.mk [] (.expr x)] _ =>
      -- a string literal in braces (§6.7.9p14), or a list of one element
      match asString x with
      | some (k, vs) =>
        if stringFits (← get).dm k e then stringLeaves e len off lv vs
        else err "a string literal of the wrong kind for the array"
      | none =>
        let (ls, _, used) ← initListR n t off lv [.mk [] (.expr x)] true true
        return (ls, used)
    | .array .., .expr _ => err "an array is initialized with an expression (C17 6.7.9p16)"
    | .composite .., .expr x =>
      let v ← rval (← elabExpr n x)
      let val ← convertTo t { v with src := some x } "initialization"
      return ([{ off := off, ty := t, lv := lv, val := val, src := some x }], 0)
    | .array .., .list items _ | .composite .., .list items _ =>
      let (ls, rest, used) ← initListR n t off lv items true true
      if !rest.isEmpty then err "too many initializers (C17 6.7.9p2)"
      return (ls, used)
    | _, .expr x =>
      let v ← rval (← elabExpr n x)
      let val ← convertTo t { v with src := some x } "initialization"
      return ([{ off := off, ty := t, lv := lv, val := val, src := some x }], 0)
    | _, .list [.mk [] i'] _ => initObjectR n t off lv i'   -- a scalar in braces (§6.7.9p11)
    | _, .list .. => err "a scalar is initialized with a list of several initializers (C17 6.7.9p11)"

/-- `initList` with `initItemsR`. -/
def initListR : Nat → CType → Nat → Expr → List Ast.InitItem → Bool → Bool →
    E (List Leaf × List Ast.InitItem × Nat)
  | 0, _, _, _, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv, items, braced, first => do
    let count ← fieldCount t
    let unbounded := isIncompleteArray t
    initItemsR n t off lv items braced first 0 0 count unbounded []

/-- `initItems` with the leaves so far in reverse order. -/
def initItemsR : Nat → CType → Nat → Expr → List Ast.InitItem → Bool → Bool → Nat → Nat → Nat →
    Bool → List Leaf → E (List Leaf × List Ast.InitItem × Nat)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => err "elaboration: out of fuel"
  | _, _, _, _, [], _, _, _, used, _, _, acc => return (acc.reverse, [], used)
  | n + 1, t, off, lv, .mk desig i :: rest, braced, first, idx, used, count, unbounded, acc => do
    -- a designator belongs to the innermost list with braces
    if !desig.isEmpty && !(braced || first) then return (acc.reverse, .mk desig i :: rest, used)
    let (idx, desig') ← (match desig with
      | [] => pure (idx, [])
      | .index e :: ds => do
        match t with
        | .array .. =>
          let (_, v) ← elabICE n e "an array designator"
          if v < 0 then err "a negative array designator (C17 6.7.9p6)"
          pure (v.toNat, ds)
        | _ => err "an array designator for an object that is not an array (C17 6.7.9p6)"
      | .field f :: ds => do
        match t with
        | .composite k tag =>
          match (← get).fields k tag with
          | some fs =>
            -- a member of an anonymous structure or union is designated
            -- through it (§6.7.2.1p13); a flexible array member is not
            -- initialized (§6.7.2.1p18)
            match memberPath { (← get) with flex := [] } fuel k tag f with
            | some (g :: path) =>
              match fs.findIdx? (·.name == g) with
              | some j => pure (j, path.map Ast.Designator.field ++ ds)
              | none => err "elaboration: no such member"
            | _ => err s!"a designator for '{f}', which is no member of {t} (C17 6.7.9p7)"
          | none => err s!"an initializer for the incomplete type {t}"
        | _ => err "a member designator for an object that is not a structure or union (C17 6.7.9p7)"
      : E (Nat × List Ast.Designator))
    -- a union takes one initializer, for its first member or a designated one
    let isUnion := match t with
      | .composite .union _ => true
      | _ => false
    let full := if isUnion then desig.isEmpty && idx ≥ 1 else !unbounded && idx ≥ count
    if full then
      if !desig.isEmpty then err "a designator for no subobject of the object (C17 6.7.9p6)"
      else if braced then err "too many initializers (C17 6.7.9p2)"
      else return (acc.reverse, .mk desig i :: rest, used)
    let (soff, sty, slv, bits, member) ← fieldObject t off lv idx
    let acc := if isUnion then { off := off, ty := t, lv := lv, val := lv, pick := some member } :: acc
      else acc
    -- the leaf of a bit-field says where its bits are
    let mark (ls : List Leaf) : List Leaf := match bits with
      | some b => ls.map fun l => { l with bits := some b }
      | none => ls
    let scalarOrWhole (x : Ast.Expr) : E Bool := do
      -- whether the expression initializes the subobject as a whole
      match sty with
      | .array (.int _) _ => return (asString x).isSome
      | .array .. => return false
      | .composite .. =>
        let s0 ← get
        let v ← rval (← elabExpr n x)
        set s0
        return v.t == sty
      | _ => return true
    if !desig'.isEmpty then
      -- the rest of the designator list is for the subobject (§6.7.9p18)
      let (ls, rest', _) ← initListR n sty soff slv (.mk desig' i :: rest) false true
      initItemsR n t off lv rest' braced false (idx + 1) (max used (idx + 1)) count unbounded
        ((mark ls).reverseAux acc)
    else
      match i with
      | .list .. =>
        let (ls, _) ← initObjectR n sty soff slv i
        initItemsR n t off lv rest braced false (idx + 1) (max used (idx + 1)) count unbounded
          ((mark ls).reverseAux acc)
      | .expr x =>
        if ← scalarOrWhole x then
          let (ls, _) ← initObjectR n sty soff slv i
          initItemsR n t off lv rest braced false (idx + 1) (max used (idx + 1)) count unbounded
            ((mark ls).reverseAux acc)
        else
          -- braces are elided: the subobject takes the initializers it needs (§6.7.9p20)
          let (ls, rest', _) ← initListR n sty soff slv (.mk [] i :: rest) false false
          if rest'.length ≥ (rest.length + 1) then
            err s!"an initializer of the wrong type for a subobject of type {sty}"
          initItemsR n t off lv rest' braced false (idx + 1) (max used (idx + 1)) count unbounded
            ((mark ls).reverseAux acc)

end

theorem ite_same {α : Type} {c : Prop} [Decidable c] {a a' b b' : α} (h1 : a = a') (h2 : b = b') :
    (if c then a else b) = if c then a' else b' := by rw [h1, h2]

/-- The three functions with fuel `n` do as the originals. -/
theorem initR_eq (n : Nat) :
    (∀ t off lv i, initObjectR n t off lv i = initObject n t off lv i) ∧
    (∀ t off lv items braced first,
      initListR n t off lv items braced first = initList n t off lv items braced first) ∧
    ∀ t off lv items braced first idx used count unbounded acc,
      initItemsR n t off lv items braced first idx used count unbounded acc =
        initItems n t off lv items braced first idx used count unbounded acc.reverse := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    · rw [initObjectR.eq_def, initObject.eq_def]
    · rw [initListR.eq_def, initList.eq_def]
    · rw [initItemsR.eq_def, initItems.eq_def]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun t off lv i => ?_, fun t off lv items braced first => ?_,
      fun t off lv items braced first idx used count unbounded acc => ?_⟩
    · rw [initObjectR.eq_def, initObject.eq_def]
      simp only [h1, h2]
      rfl
    · rw [initListR.eq_def, initList.eq_def]
      simp only [h3, List.reverse_nil]
    · rw [initItemsR.eq_def, initItems.eq_def]
      cases items with
      | nil => rfl
      | cons d rest =>
        obtain ⟨desig, i⟩ := d
        have hrev : ∀ (ls acc : List Leaf), (ls.reverseAux acc).reverse = acc.reverse ++ ls := by
          intro ls acc
          rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse]
        refine ite_same rfl ?_
        refine bind_congr fun q => ?_
        obtain ⟨idx', desig'⟩ := q
        refine ite_same rfl ?_
        refine bind_congr fun q => ?_
        obtain ⟨soff, sty, slv, bits, member⟩ := q
        dsimp only
        have hite : ∀ (c : Prop) [Decidable c] (x : Leaf),
            (if c then x :: acc else acc).reverse = if c then acc.reverse ++ [x] else acc.reverse := by
          intro c _ x
          split
          · exact List.reverse_cons
          · rfl
        simp only [h1, h2, h3, hrev, hite]
        rfl

@[csimp] theorem initObject_eq_R : @initObject = @initObjectR := by
  funext n t off lv i
  exact ((initR_eq n).1 t off lv i).symm

end safecc.Front.Elab
