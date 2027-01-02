-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.NameLits
import safecc.Front.Elab.Conv
import Std.Data.String.ToNat

/-!
# The names of the objects of compound literals

The names `Ast.nameUnit` gives the objects of compound literals
(`Elab.litName`, §6.5.2.5p4: they have none in the source) are names of
nothing else: not of an identifier of the source (`litName_ne_ident`,
§6.4.2.1p1), nor of any other object the implementation names
(`strName_ne_litName`, `statName_ne_litName`, `litName_ne_impl`). Two
compound literals of a function have two objects (§6.5.2.5p5): the names
of the objects a function's blocks declare for them are distinct
(`nameB_nodup`).
-/

namespace safecc.Front.Sem

open safecc.Front.Ast

theorem litName_toList (n : Nat) :
    (Elab.litName n).toList = ['.', 'u', 'n', 'n', 'a', 'm', 'e', 'd', '.'] ++ (toString n).toList := by
  rw [Elab.litName, String.toList_append]
  congr 1

/-- The object of a compound literal has a name that says so. -/
theorem isLitName_litName (n : Nat) : Elab.isLitName (Elab.litName n) = true := by
  unfold Elab.isLitName Elab.litName
  simp

/-- Two literals of a function have different names (§6.5.2.5p5). -/
theorem litName_inj {n k : Nat} (h : Elab.litName n = Elab.litName k) : n = k := by
  have h := congrArg String.toList h
  rw [litName_toList, litName_toList, List.append_cancel_left_eq] at h
  have h := String.toList_inj.1 h
  have := congrArg String.toNat? h
  simpa using this

/-- No identifier of the source, which starts with a nondigit
(§6.4.2.1p1), is the name of the object of a compound literal. -/
theorem litName_ne_ident {x : String} (h : x.toList.head? ≠ some '.') (n : Nat) :
    x ≠ Elab.litName n := by
  rintro rfl
  rw [litName_toList] at h
  exact h rfl

/-- The declaration of an identifier of the source is not taken for that
of a compound literal's object. -/
theorem isLitName_ident {x : String} (h : x.toList.head? ≠ some '.') : Elab.isLitName x = false := by
  rw [Bool.eq_false_iff]
  intro hp
  unfold Elab.isLitName at hp
  rw [String.startsWith_string_iff] at hp
  obtain ⟨t, ht⟩ := hp
  rw [← ht] at h
  exact h rfl

/-- No array of a string literal (§6.4.5p6) has the name of the object of
a compound literal: else a literal would designate the array. -/
theorem strName_ne_litName (k : safecc.C.IntKind) (vs : List Nat) (n : Nat) : Elab.strName k vs ≠ Elab.litName n := by
  intro h
  have h := congrArg String.toList h
  rw [Elab.strName, String.toList_append, String.toList_append, litName_toList] at h
  have e1 : ".lit".toList = ['.', 'l', 'i', 't'] := by decide
  rw [e1] at h
  simp at h

/-- Nor has an object of a block with static storage duration
(`Elab.statName`), whose name starts with its identifier. -/
theorem statName_ne_litName {x : String} (hx : x.toList ≠ []) (h : x.toList.head? ≠ some '.')
    (k n : Nat) : Elab.statName x k ≠ Elab.litName n := by
  refine litName_ne_ident ?_ n
  unfold Elab.statName
  rw [String.toList_append, String.toList_append]
  cases hl : x.toList with
  | nil => exact absurd hl hx
  | cons c cs => rw [hl] at h; simpa using h

/-- Nor has an object the implementation adds to the program. -/
theorem litName_ne_impl (n : Nat) :
    Elab.litName n ≠ Elab.scratchName ∧ Elab.litName n ≠ ".start" ∧ Elab.litName n ≠ ".argv" := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have h := congrArg String.toList h <;> rw [litName_toList] at h <;>
    simp [Elab.scratchName] at h

/-! ## Each literal has an object of its own -/

/-- The names of compound literals' objects a declaration declares. -/
def dlits : Decl → List String
  | .decl _ ds => (ds.filterMap (·.d.name?)).filter Elab.isLitName
  | .assert .. => []

mutual
/-- The names of compound literals' objects that the blocks of a
statement declare. -/
def slits : Stmt → List String
  | .labeled _ s | .case _ s | .default s | .ifThen _ s | .switch _ s | .while _ s
  | .doWhile s _ | .for _ _ _ s => slits s
  | .ifElse _ t e => slits t ++ slits e
  | .forDecl d _ _ s => dlits d ++ slits s
  | .compound items => blits items
  | .expr _ | .goto _ | .continue | .break | .return _ => []

/-- `slits` for block items. -/
def blits : List BlockItem → List String
  | [] => []
  | .decl _ d :: rest => dlits d ++ blits rest
  | .stmt _ s :: rest => slits s ++ blits rest
end

theorem blits_append : ∀ a b : List BlockItem, blits (a ++ b) = blits a ++ blits b
  | [], b => by simp [blits]
  | .decl _ d :: a, b => by simp [blits, blits_append a b]
  | .stmt _ s :: a, b => by simp [blits, blits_append a b]

/-- The names of the literals from number `n` on, `k` of them. -/
def lnames (n k : Nat) : List String := (List.range' n k).map Elab.litName

theorem lnames_add (n k l : Nat) : lnames n (k + l) = lnames n k ++ lnames (n + k) l := by
  unfold lnames
  rw [← List.map_append]
  have := List.range'_append (s := n) (m := k) (n := l) (step := 1)
  rw [Nat.one_mul] at this
  rw [this]

theorem lnames_nodup (n k : Nat) : (lnames n k).Nodup := by
  unfold lnames
  exact List.Pairwise.map _ (fun a b hab h => hab (litName_inj h)) (List.nodup_range' (step := 1))

/-- The naming `f` numbers its literals from the next number on and
declares each once: those of the declarations it adds and those in its
result (`w`) are the names `L` that were there and the new ones. -/
def Named {α : Type} (L : List String) (w : α → List String) (f : NameM α) : Prop :=
  ∀ s, ∃ k new, (f s).2 = (s.1 + k, s.2 ++ new) ∧
    (blits new ++ w (f s).1).Perm (L ++ lnames s.1 k)

theorem Named.pure {α : Type} {w : α → List String} (a : α) : Named (w a) w (Pure.pure a : NameM α) :=
  fun s => ⟨0, [], by simp [Pure.pure, StateT.pure], by simp [blits, lnames, Pure.pure, StateT.pure]⟩

theorem Named.pure' {α : Type} {L : List String} {w : α → List String} {a : α} (h : w a = L) :
    Named L w (Pure.pure a : NameM α) := h ▸ Named.pure a

theorem Named.bind {α β : Type} {L : List String} {w1 : α → List String} {w : β → List String}
    {f : NameM α} {g : α → NameM β} (hf : Named L w1 f) (hg : ∀ a, Named (w1 a) w (g a)) :
    Named L w (f >>= g) := by
  intro s
  obtain ⟨k, new, h1, h2⟩ := hf s
  obtain ⟨l, new', h3, h4⟩ := hg (f s).1 (f s).2
  refine ⟨k + l, new ++ new', ?_, ?_⟩
  · show (g (f s).1 (f s).2).2 = _
    rw [h3, h1]; simp [Nat.add_assoc]
  · show (blits (new ++ new') ++ w (g (f s).1 (f s).2).1).Perm _
    rw [h1] at h4
    rw [h1, blits_append, List.append_assoc, lnames_add, ← List.append_assoc L]
    refine (List.Perm.append_left _ h4).trans ?_
    rw [← List.append_assoc]
    exact h2.append_right _

/-- No name in the result: that of an expression. -/
def noW {α : Type} : α → List String := fun _ => []

mutual
theorem Declarator.fill_name (x : String) : ∀ d : Declarator, (d.fill x).name? = some x
  | .mk _ d => by simp only [Declarator.fill, Declarator.name?, DirectDecl.fill_name x d]

theorem DirectDecl.fill_name (x : String) : ∀ d : DirectDecl, (d.fill x).name? = some x
  | .none | .ident _ => rfl
  | .paren d => by simp only [DirectDecl.fill, DirectDecl.name?, Declarator.fill_name x d]
  | .array d _ _ | .func d _ _ => by
    simp only [DirectDecl.fill, DirectDecl.name?, DirectDecl.fill_name x d]
end

theorem blits_litDecl (l n : Nat) (specs : List Spec) (d : Declarator) (items : List InitItem)
    (c : Bool) : blits [litDecl l (Elab.litName n) specs d items c] = [Elab.litName n] := by
  simp [litDecl, blits, dlits, Declarator.fill_name, isLitName_litName]

variable (rets : Rets)

/-- The naming of the literal itself, once its list is done. -/
theorem Named.lit (l : Nat) (specs : List Spec) (d : Declarator) (items : List InitItem) (c : Bool) :
    Named [] noW (do
      let (n, ds) ← get
      let x := Elab.litName n
      set (n + 1, ds ++ [litDecl l x specs d items c])
      return .compound (.mk specs (d.fill x)) items c : NameM Expr) := by
  intro s
  refine ⟨1, [litDecl l (Elab.litName s.1) specs d items c], rfl, ?_⟩
  rw [blits_litDecl]
  simp [noW, lnames]

theorem Named.map {α β : Type} {f : NameM α} (g : α → β) (h : Named [] noW f) :
    Named [] noW (do return g (← f) : NameM β) :=
  h.bind fun _ => Named.pure' rfl

theorem Named.map2 {α β γ : Type} {f : NameM α} {f' : NameM β} (g : α → β → γ)
    (h : Named [] noW f) (h' : Named [] noW f') :
    Named [] noW (do return g (← f) (← f') : NameM γ) :=
  h.bind fun _ => h'.bind fun _ => Named.pure' rfl

theorem blits_callDecl (l n : Nat) (s : Spec) (e : Expr) :
    blits [callDecl l (Elab.litName n) s e] = [Elab.litName n] := by
  simp [callDecl, blits, dlits, Declarator.name?, DirectDecl.name?, isLitName_litName]

theorem keepCall_named (l : Nat) : ∀ e, Named [] noW (keepCall rets l e)
  | .paren e => by rw [keepCall]; exact Named.map _ (keepCall_named l e)
  | .cond c a b => by
    rw [keepCall]; exact Named.map2 _ (keepCall_named l a) (keepCall_named l b)
  | .comma a b => by rw [keepCall]; exact Named.map _ (keepCall_named l b)
  | .call f as => by
    rw [keepCall]
    · split
      · intro s
        refine ⟨1, [callDecl l (Elab.litName s.1) _ _], rfl, ?_⟩
        rw [blits_callDecl]
        simp [noW, lnames]
      · exact Named.pure' rfl
    all_goals intros; contradiction
  | .ident _ | .const _ | .string _ | .sizeofT _ | .alignofT _ | .trailing .. | .compound .. | .member ..
  | .postfix .. | .prefix .. | .unary .. | .sizeofE _ | .cast .. | .index .. | .binary ..
  | .assign .. | .generic .. => by
    rw [keepCall]
    · simp only [callRet]; exact Named.pure' rfl
    all_goals intros; contradiction

theorem blits_argsDecl (l n k : Nat) (ws : List Expr) :
    blits [argsDecl l (Elab.litName n) k ws] = [Elab.litName n] := by
  unfold argsDecl
  dsimp only
  split <;> simp [blits, dlits, Declarator.name?, DirectDecl.name?, isLitName_litName]

theorem nameTrailing_named (l : Nat) (f : Expr) (as0 as : List Expr) :
    Named [] noW (nameTrailing rets l f as0 as) := by
  unfold nameTrailing
  split
  · split
    · exact Named.pure' rfl
    · split
      · exact Named.pure' rfl
      · intro s
        refine ⟨1, [argsDecl l (Elab.litName s.1) _ _], rfl, ?_⟩
        rw [blits_argsDecl]
        simp [noW, lnames]
  · exact Named.pure' rfl

mutual
theorem nameE_named (l : Nat) : ∀ e c, Named [] noW (nameE rets l c e)
  | .compound (.mk specs d) items cm, _ => by
    rw [nameE]; exact (nameItems_named l items).bind fun items => Named.lit l specs d items cm
  | .ident _, _ | .const _, _ | .string _, _ | .sizeofT _, _ | .alignofT _, _ => by
    rw [nameE]; exact Named.pure' rfl
  | .member e true f, _ => by rw [nameE]; exact Named.map _ (nameE_named l e _)
  | .member e false f, _ => by
    rw [nameE]
    exact (nameE_named l e _).bind fun _ => Named.map _ (keepCall_named rets l _)
  | .paren e, _ | .postfix _ e, _ | .prefix _ e, _ | .unary _ e, _ | .sizeofE e, _
  | .cast _ e, _ => by rw [nameE]; exact Named.map _ (nameE_named l e _)
  | .index a b, _ | .binary _ a b, _ | .assign _ a b, _ | .comma a b, _ => by
    rw [nameE]; exact Named.map2 _ (nameE_named l a _) (nameE_named l b _)
  | .cond c a b, _ => by
    rw [nameE]
    exact (nameE_named l c _).bind fun _ => (nameE_named l a _).bind fun _ =>
      (nameE_named l b _).bind fun _ => Named.pure' rfl
  | .call f as, _ => by
    rw [nameE]
    exact (nameE_named l f _).bind fun _ => (nameL_named l as).bind fun _ =>
      Named.map _ (nameTrailing_named rets l _ _ _)
  | .trailing x as, _ => by rw [nameE]; exact Named.map _ (nameL_named l as)
  | .generic c as, _ => by rw [nameE]; exact Named.map2 _ (nameE_named l c _) (nameAssocs_named l as)

theorem nameL_named (l : Nat) : ∀ es, Named [] noW (nameL rets l es)
  | [] => by rw [nameL]; exact Named.pure' rfl
  | e :: es => by rw [nameL]; exact Named.map2 _ (nameE_named l e _) (nameL_named l es)

theorem nameAssocs_named (l : Nat) : ∀ as, Named [] noW (nameAssocs rets l as)
  | [] => by rw [nameAssocs]; exact Named.pure' rfl
  | .mk t e :: as => by
    rw [nameAssocs]; exact Named.map2 (fun e as => .mk t e :: as) (nameE_named l e _) (nameAssocs_named l as)

theorem nameI_named (l : Nat) : ∀ i, Named [] noW (nameI rets l i)
  | .expr e => by rw [nameI]; exact Named.map _ (nameE_named l e _)
  | .list items _ => by rw [nameI]; exact Named.map _ (nameItems_named l items)

theorem nameItems_named (l : Nat) : ∀ items, Named [] noW (nameItems rets l items)
  | [] => by rw [nameItems]; exact Named.pure' rfl
  | .mk ds i :: rest => by
    rw [nameItems]
    exact Named.map2 (fun i rest => .mk ds i :: rest) (nameI_named l i) (nameItems_named l rest)
end

theorem nameX_named (l : Nat) (e : Expr) : Named [] noW (nameX rets l e) := by
  intro s
  unfold nameX
  dsimp only
  split
  · obtain ⟨k, new, h1, h2⟩ := nameE_named rets l e _ (s.1, [])
    refine ⟨k, new, ?_, by simpa [noW] using h2⟩
    rw [h1]; simp
  · exact ⟨0, [], by simp, by simp [blits, lnames, noW]⟩

theorem nameO_named (l : Nat) : ∀ e, Named [] noW (nameO rets l e)
  | some e => Named.map _ (nameX_named rets l e)
  | none => Named.pure' rfl

theorem nameD_named (l : Nat) (d : Decl) : Named (dlits d) dlits (nameD rets l d) := by
  intro s
  have none' : ∃ k new, ((d, s) : Decl × (Nat × List BlockItem)).2 = (s.1 + k, s.2 ++ new) ∧
      (blits new ++ dlits d).Perm (dlits d ++ lnames s.1 k) :=
    ⟨0, [], by simp, by simp [blits, lnames]⟩
  unfold nameD
  split
  · rename_i specs dr i
    dsimp only
    split
    · split
      · obtain ⟨k, new, h1, h2⟩ := nameI_named rets l i (s.1, [])
        refine ⟨k, new, ?_, ?_⟩
        · show ((nameI rets l i (s.1, [])).2.1, s.2 ++ (nameI rets l i (s.1, [])).2.2) = _
          rw [h1]; simp
        · simp only [noW, List.append_nil, List.nil_append] at h2
          exact (h2.append_right _).trans List.perm_append_comm
      · exact none'
    · exact none'
  · exact none'

theorem inOwnBlock_named (l : Nat) {L : List String} {p : NameM Stmt} (h : Named L slits p) :
    Named L slits (inOwnBlock l p) := by
  intro s
  obtain ⟨k, new, h1, h2⟩ := h (s.1, [])
  refine ⟨k, [], ?_, ?_⟩
  · show ((p (s.1, [])).2.1, s.2) = _
    rw [h1]; simp
  · show (slits (if (p (s.1, [])).2.2.isEmpty then (p (s.1, [])).1
      else .compound ((p (s.1, [])).2.2 ++ [.stmt l (p (s.1, [])).1]))).Perm _
    rw [h1]
    simp only [List.nil_append]
    split
    · rename_i he
      rw [List.isEmpty_iff.1 he] at h2
      simpa [blits] using h2
    · simpa [slits, blits, blits_append] using h2

theorem Named.frameR {α : Type} {L : List String} {w : α → List String} {f : NameM α}
    (h : Named L w f) (R : List String) : Named (L ++ R) (fun a => w a ++ R) f := by
  intro s
  obtain ⟨k, new, h1, h2⟩ := h s
  refine ⟨k, new, h1, ?_⟩
  rw [← List.append_assoc]
  refine (h2.append_right R).trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem Named.frameL {α : Type} {L : List String} {w : α → List String} {f : NameM α}
    (h : Named L w f) (A : List String) : Named (A ++ L) (fun a => A ++ w a) f := by
  intro s
  obtain ⟨k, new, h1, h2⟩ := h s
  refine ⟨k, new, h1, ?_⟩
  rw [List.append_assoc, ← List.append_assoc]
  refine (List.perm_append_comm.append_right _).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left _ h2

/-- An expression named next to a statement with the names `L`. -/
theorem Named.expr {α : Type} {f : NameM α} (h : Named [] noW f) (L : List String) :
    Named L (fun _ => L) f := by
  simpa [noW] using h.frameR L

theorem nameFor_named (l : Nat) (d : Decl) (c st : Option Expr) {L : List String} {p : NameM Stmt}
    (h : Named L slits p) (hp : ∀ s, (p s).2.2 = s.2) :
    Named (dlits d ++ L) slits (nameFor rets l d c st p) := by
  intro s0
  have hcs : Named [] noW (nameClauses rets l d c st) := by
    unfold nameClauses
    split
    · split
      · exact Named.map2 Prod.mk (nameO_named rets l c) (nameO_named rets l st)
      · exact Named.pure' rfl
    · exact Named.pure' rfl
  unfold nameFor
  dsimp only
  obtain ⟨k1, new1, a1, b1⟩ := nameD_named rets l d s0
  generalize nameD rets l d s0 = r1 at a1 b1 ⊢
  obtain ⟨d', n1, ds1⟩ := r1
  dsimp only at a1 b1 ⊢
  obtain ⟨k2, new2, a2, b2⟩ := hcs (n1, [])
  generalize nameClauses rets l d c st (n1, []) = r2 at a2 b2 ⊢
  obtain ⟨⟨c', st'⟩, n2, ds2⟩ := r2
  dsimp only at a2 b2 ⊢
  have h3 := hp (n2, [])
  obtain ⟨k3, new3, a3, b3⟩ := h (n2, [])
  generalize p (n2, []) = r3 at a3 b3 h3 ⊢
  obtain ⟨t', n3, ds3⟩ := r3
  simp only [Prod.mk.injEq, List.nil_append] at a1 a2 a3 b1 b2 b3 h3 ⊢
  obtain ⟨rfl, rfl⟩ := a1
  obtain ⟨rfl, rfl⟩ := a2
  obtain ⟨rfl, rfl⟩ := a3
  subst h3
  simp only [blits, List.nil_append, noW, List.append_nil] at b2 b3
  have key : ∀ x : Stmt, (dlits d' ++ (blits ds2 ++ slits t')).Perm (slits x) →
      ∃ k new, (s0.1 + k1 + k2 + k3 = s0.1 + k ∧ s0.2 ++ new1 = s0.2 ++ new) ∧
        (blits new ++ slits x).Perm (dlits d ++ L ++ lnames s0.1 k) := by
    intro x hx
    refine ⟨k1 + k2 + k3, new1, ⟨by omega, rfl⟩, ?_⟩
    rw [lnames_add, lnames_add]
    refine List.perm_iff_count.2 fun a => ?_
    have e1 := b1.count_eq a
    have e2 := b2.count_eq a
    have e3 := b3.count_eq a
    have e4 := hx.count_eq a
    simp only [List.count_append, Nat.add_assoc] at e1 e2 e3 e4 ⊢
    omega
  apply key
  split
  · rename_i he
    rw [List.isEmpty_iff.1 he]
    simp [slits, blits]
  · simp [slits, blits, blits_append]

mutual
theorem nameS_named (rets : Rets) (l : Nat) : ∀ s, Named (slits s) slits (nameS rets l s)
  | .labeled _ s | .case _ s | .default s => by
    rw [nameS]; exact (nameS_named rets l s).bind fun _ => Named.pure' rfl
  | .expr e | .return e => by
    rw [nameS]; exact (nameO_named rets l e).bind fun _ => Named.pure' rfl
  | .goto _ | .continue | .break => by rw [nameS]; exact Named.pure' rfl
  | .compound items => by
    rw [nameS]
    refine Named.bind (w1 := blits) (fun s => ?_) fun _ => Named.pure' rfl
    obtain ⟨k, h1, h2⟩ := nameB_named rets items s
    exact ⟨k, [], by rw [h1]; simp, by simpa [blits, slits] using h2⟩
  | .ifThen c t | .switch c t | .while c t => by
    rw [nameS]
    refine inOwnBlock_named l ?_
    exact ((nameX_named rets l c).expr (slits t)).bind fun _ =>
      (inOwnBlock_named l (nameS_named rets l t)).bind fun _ => Named.pure' rfl
  | .doWhile t c => by
    rw [nameS]
    refine inOwnBlock_named l ?_
    exact (inOwnBlock_named l (nameS_named rets l t)).bind fun t' =>
      ((nameX_named rets l c).expr (slits t')).bind fun _ => Named.pure' rfl
  | .for i c st t => by
    rw [nameS]
    refine inOwnBlock_named l ?_
    exact ((nameO_named rets l i).expr (slits t)).bind fun _ =>
      ((nameO_named rets l c).expr (slits t)).bind fun _ =>
      ((nameO_named rets l st).expr (slits t)).bind fun _ =>
      (inOwnBlock_named l (nameS_named rets l t)).bind fun _ => Named.pure' rfl
  | .ifElse c t e => by
    rw [nameS]
    refine inOwnBlock_named l ?_
    exact ((nameX_named rets l c).expr (slits t ++ slits e)).bind fun _ =>
      ((inOwnBlock_named l (nameS_named rets l t)).frameR (slits e)).bind fun t' =>
      ((inOwnBlock_named l (nameS_named rets l e)).frameL (slits t')).bind fun _ => Named.pure' rfl
  | .forDecl d c st t => by
    rw [nameS]
    exact inOwnBlock_named l (nameFor_named (rets.enter d) l d c st
      (inOwnBlock_named l (nameS_named (rets.enter d) l t))
      fun _ => rfl)

/-- `nameB` declares the objects of the literals of an item among the
items: it leaves the declarations of the block around as they are. -/
theorem nameB_named (rets : Rets) : ∀ items s, ∃ k, (nameB rets items s).2 = (s.1 + k, s.2) ∧
    (blits (nameB rets items s).1).Perm (blits items ++ lnames s.1 k)
  | [], s => ⟨0, by rw [nameB]; rfl, by rw [nameB]; simp [Pure.pure, StateT.pure, blits, lnames]⟩
  | .decl l d :: rest, s => by
    rw [nameB]
    dsimp only
    generalize rets.enter d = rets
    obtain ⟨k1, new1, a1, b1⟩ := nameD_named rets l d (s.1, [])
    obtain ⟨k2, a2, b2⟩ := nameB_named rets rest ((nameD rets l d (s.1, [])).2.1, [])
    refine ⟨k1 + k2, ?_, ?_⟩
    · show ((nameB rets rest ((nameD rets l d (s.1, [])).2.1, [])).2.1, s.2) = _
      rw [a2, a1]; simp [Nat.add_assoc]
    · show (blits ((nameD rets l d (s.1, [])).2.2 ++ .decl l (nameD rets l d (s.1, [])).1 ::
        (nameB rets rest ((nameD rets l d (s.1, [])).2.1, [])).1)).Perm _
      rw [a1] at b2 ⊢
      simp only [List.nil_append, blits_append, blits] at b2 ⊢
      rw [lnames_add]
      refine List.perm_iff_count.2 fun a => ?_
      have e1 := b1.count_eq a
      have e2 := b2.count_eq a
      simp only [List.count_append] at e1 e2 ⊢
      omega
  | .stmt l st :: rest, s => by
    rw [nameB]
    obtain ⟨k1, new1, a1, b1⟩ := nameS_named rets l st (s.1, [])
    obtain ⟨k2, a2, b2⟩ := nameB_named rets rest ((nameS rets l st (s.1, [])).2.1, [])
    refine ⟨k1 + k2, ?_, ?_⟩
    · show ((nameB rets rest ((nameS rets l st (s.1, [])).2.1, [])).2.1, s.2) = _
      rw [a2, a1]; simp [Nat.add_assoc]
    · show (blits ((nameS rets l st (s.1, [])).2.2 ++ .stmt l (nameS rets l st (s.1, [])).1 ::
        (nameB rets rest ((nameS rets l st (s.1, [])).2.1, [])).1)).Perm _
      rw [a1] at b2 ⊢
      simp only [List.nil_append, blits_append, blits] at b2 ⊢
      rw [lnames_add]
      refine List.perm_iff_count.2 fun a => ?_
      have e1 := b1.count_eq a
      have e2 := b2.count_eq a
      simp only [List.count_append] at e1 e2 ⊢
      omega
end

/-- **Each compound literal of a function has an object of its own**
(§6.5.2.5p5): the names under which the blocks of its body declare the
objects of its literals are distinct, where no declaration of the source
declares such a name (`isLitName_ident`). -/
theorem nameB_nodup (rets : Rets) {body : List BlockItem} (h : blits body = []) :
    (blits ((nameB rets body).run (0, [])).1).Nodup := by
  obtain ⟨k, -, h2⟩ := nameB_named rets body (0, [])
  rw [h, List.nil_append] at h2
  exact h2.nodup_iff.2 (lnames_nodup 0 k)

end safecc.Front.Sem
