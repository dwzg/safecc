-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.CfgGen

/-!
# What pass 2 produces

A relational specification of the translation `CfgGen.trStmt`, and the
proof that the translator meets it.

`TrS g tc s nxt n ks` says that the graph `g` contains a translation of
the flat statement `s` under the translation context `tc`: execution
entering at `n` runs `s` and continues at `nxt` when `s` completes
normally; `break`, `continue`, `goto` and `return` leave through the
targets of `tc`, closing one scope per node; and for each label `l` in `s`
the seek points `ks` hold a node that enters the blocks on the way to `l`
and continues as the statement labelled `l`.

The specification only says what certain nodes hold. The translator fills
reserved nodes in after it has emitted others; a reserved node holds the
placeholder `unreachable` until then, and the specification never speaks
about `unreachable` nodes, so every fact established half-way stays true
in the final graph (`Le`, `TrS.le`).
-/

namespace safecc.Compiler.CfgSpec

open safecc.C (Ident Label CType)
open Cfg (Node Instr)
open CfgGen
open Flat (Code Temp)

/-- The nodes of a graph. -/
abbrev Nodes := Array Instr

/-! ## The specification -/

/-- `k` scope-closing jumps lead from `n` to `t`. -/
inductive Exit (g : Nodes) : Node → Nat → Node → Prop
  | zero {n : Node} : Exit g n 0 n
  | succ {n n' t : Node} {k : Nat} : g[n]? = some (.jump 1 n') → Exit g n' k t →
      Exit g n (k + 1) t

/-- `JumpTo g tc t n`: from `n`, the scopes opened since target `t` (or
`tc.stop`) are closed one by one, and execution continues there. -/
def JumpTo (g : Nodes) (tc : TCtx) (t : Option CfgGen.Target) (n : Node) : Prop :=
  Exit g n (tc.depth - (tc.target t).2) (tc.target t).1

/-- `TrC g c nxt n`: entering at `n` runs the code `c`, then continues at
`nxt`. -/
inductive TrC (g : Nodes) : Code → Node → Node → Prop
  | skip {nxt : Node} : TrC g .skip nxt nxt
  | instr {i : Flat.Instr} {nxt n : Node} : g[n]? = some (.op i nxt) → TrC g (.instr i) nxt n
  | seq {c1 c2 : Code} {nxt n1 n2 : Node} : TrC g c2 nxt n2 → TrC g c1 n2 n1 →
      TrC g (.seq c1 c2) nxt n1
  | ite {t : Temp} {c1 c2 : Code} {nxt n1 n2 n : Node} : TrC g c1 nxt n1 → TrC g c2 nxt n2 →
      g[n]? = some (.cond t n1 n2) → TrC g (.ite t c1 c2) nxt n
  | exit {t : Temp} {nxt n : Node} : g[n]? = some (.exit t) → TrC g (.exit t) nxt n

/-- The `goto` targets of a statement catching the labels `ls`: one per
label, each a jump to the seek point of its label. -/
structure CatchTs (g : Nodes) (ls : List Ident) (ts : List (Ident × Node))
    (ks : List (Label × Node)) : Prop where
  labels : ts.map (·.1) = ls
  filled : ∀ l r, (l, r) ∈ ts → ∃ m, ks.lookup (.named l) = some m ∧ g[r]? = some (.jump 0 m)

/-- The seek points of a block: those of its body behind an `enter`. -/
inductive EnterSeeks (g : Nodes) (decls : List (Ident × CType)) :
    List (Label × Node) → List (Label × Node) → Prop
  | nil : EnterSeeks g decls [] []
  | cons {l : Label} {n e : Node} {kb ks : List (Label × Node)} :
      g[e]? = some (.enter decls n) → EnterSeeks g decls kb ks →
      EnterSeeks g decls ((l, n) :: kb) ((l, e) :: ks)

/-- The step code of a `for` loop, continuing at `back`, entered at `se`. -/
def TrStep (g : Nodes) : Option Code → Node → Node → Prop
  | none, back, se => se = back
  | some c, back, se => TrC g c back se

/-- The test of a `for` loop, entered at `e`. -/
def TrCond (g : Nodes) : Option (Code × Temp) → Node → Node → Node → Prop
  | none, nb, _, e => e = nb
  | some (c, t), nb, nxt, e => ∃ nc, g[nc]? = some (.cond t nb nxt) ∧ TrC g c nc e

/-- `TrS g tc s nxt n ks`: `g` contains a translation of `s` entered at
`n`, continuing at `nxt`, with seek points `ks`. -/
inductive TrS (g : Nodes) : TCtx → Flat.Stmt → Node → Node → List (Label × Node) → Prop
  | skip {tc : TCtx} {nxt : Node} : TrS g tc .skip nxt nxt []
  | code {tc : TCtx} {c : Code} {nxt n : Node} : TrC g c nxt n → TrS g tc (.code c) nxt n []
  | seq {tc : TCtx} {s1 s2 : Flat.Stmt} {nxt n1 n2 : Node} {ts : List (Ident × Node)}
      {k1 k2 : List (Label × Node)} :
      CatchTs g (namedLabels (.seq s1 s2)) ts (k1 ++ k2) →
      TrS g (tc.push ts) s2 nxt n2 k2 → TrS g (tc.push ts) s1 n2 n1 k1 →
      TrS g tc (.seq s1 s2) nxt n1 (k1 ++ k2)
  | ite {tc : TCtx} {c : Code} {t : Temp} {s1 s2 : Flat.Stmt} {nxt n1 n2 nc e : Node}
      {ts : List (Ident × Node)} {k1 k2 : List (Label × Node)} :
      CatchTs g (namedLabels (.ite c t s1 s2)) ts (k1 ++ k2) →
      TrS g (tc.push ts) s1 nxt n1 k1 → TrS g (tc.push ts) s2 nxt n2 k2 →
      g[nc]? = some (.cond t n1 n2) → TrC g c nc e →
      TrS g tc (.ite c t s1 s2) nxt e (k1 ++ k2)
  | «while» {tc : TCtx} {c : Code} {t : Temp} {body : Flat.Stmt} {nxt back nb nc e : Node}
      {kb : List (Label × Node)} :
      g[back]? = some (.jump 0 e) → TrC g c nc e → g[nc]? = some (.cond t nb nxt) →
      TrS g (tc.loop nxt back) body back nb kb →
      TrS g tc (.while c t body) nxt e kb
  | doWhile {tc : TCtx} {body : Flat.Stmt} {c : Code} {t : Temp} {nxt test ce nb : Node}
      {kb : List (Label × Node)} :
      g[test]? = some (.cond t nb nxt) → TrC g c test ce →
      TrS g (tc.loop nxt ce) body ce nb kb →
      TrS g tc (.doWhile body c t) nxt nb kb
  | «for» {tc : TCtx} {cond : Option (Code × Temp)} {st : Option Code} {body : Flat.Stmt}
      {nxt back se nb e : Node} {kb : List (Label × Node)} :
      g[back]? = some (.jump 0 e) → TrStep g st back se →
      TrS g (tc.loop nxt se) body se nb kb → TrCond g cond nb nxt e →
      TrS g tc (.for cond st body) nxt e kb
  | brk {tc : TCtx} {nxt n : Node} : JumpTo g tc tc.brk n → TrS g tc .break nxt n []
  | cont {tc : TCtx} {nxt n : Node} : JumpTo g tc tc.cont n → TrS g tc .continue nxt n []
  | retNone {tc : TCtx} {nxt r n : Node} : g[r]? = some (.ret none) → Exit g n tc.depth r →
      TrS g tc (.return none) nxt n []
  | retSome {tc : TCtx} {c : Code} {t : Temp} {nxt r j n : Node} :
      g[r]? = some (.ret (some t)) → Exit g j tc.depth r → TrC g c j n →
      TrS g tc (.return (some (c, t))) nxt n []
  | block {tc : TCtx} {decls : List (Ident × CType)} {body : Flat.Stmt} {nxt out nb e : Node}
      {kb ks : List (Label × Node)} :
      g[out]? = some (.jump 1 nxt) → TrS g tc.deeper body out nb kb →
      g[e]? = some (.enter decls nb) → EnterSeeks g decls kb ks →
      TrS g tc (.block decls body) nxt e ks
  | labeled {tc : TCtx} {l : Label} {s : Flat.Stmt} {nxt n : Node} {ts : List (Ident × Node)}
      {k : List (Label × Node)} :
      CatchTs g (labelCatch l) ts ((l, n) :: k) → TrS g (tc.push ts) s nxt n k →
      TrS g tc (.labeled l s) nxt n ((l, n) :: k)
  | switch {tc : TCtx} {ik : safecc.C.IntKind} {c : Code} {t : Temp} {body : Flat.Stmt}
      {nxt nb j e : Node} {kb : List (Label × Node)} :
      TrS g (tc.withBrk nxt) body nxt nb kb →
      g[j]? = some (.jumpTable t (caseTable kb) ((kb.lookup .defaultCase).getD nxt)) →
      TrC g c j e → TrS g tc (.switch ik c t body) nxt e (namedSeeks kb)
  | goto {tc : TCtx} {l : Ident} {nxt n : Node} :
      JumpTo g tc (tc.gotos.lookup l) n → TrS g tc (.goto l) nxt n []
  | uninit {tc : TCtx} {x : Ident} {ty : CType} {nxt n : Node} :
      g[n]? = some (.uninit x ty nxt) → TrS g tc (.uninit x ty) nxt n []

/-! ## Seek points and labels -/

theorem lookup_cons' {α β : Type} [DecidableEq α] (l l' : α) (n : β)
    (k : List (α × β)) : ((l', n) :: k).lookup l = if l = l' then some n else k.lookup l := by
  simp only [List.lookup_cons]
  split <;> simp_all

theorem EnterSeeks.lookup_isSome {g : Nodes} {decls : List (Ident × CType)}
    {kb ks : List (Label × Node)} (h : EnterSeeks g decls kb ks) (l : Label) :
    (ks.lookup l).isSome = (kb.lookup l).isSome := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [lookup_cons']; split <;> simp_all

theorem namedSeeks_lookup (kb : List (Label × Node)) (l : Ident) :
    (namedSeeks kb).lookup (.named l) = kb.lookup (.named l) := by
  induction kb with
  | nil => rfl
  | cons p kb ih =>
    obtain ⟨l', n⟩ := p
    cases l' <;> simp [namedSeeks, lookup_cons', ih]

theorem namedSeeks_lookup_none (kb : List (Label × Node)) (l : Label)
    (hl : ∀ x, l ≠ .named x) : (namedSeeks kb).lookup l = none := by
  induction kb with
  | nil => rfl
  | cons p kb ih =>
    obtain ⟨l', n⟩ := p
    cases l' with
    | named x =>
      simp only [namedSeeks, lookup_cons', ih, hl x, ite_false]
    | _ => simpa [namedSeeks] using ih

theorem caseTable_lookup (kb : List (Label × Node)) (x : Int) :
    (caseTable kb).lookup x = kb.lookup (.caseOf x) := by
  induction kb with
  | nil => rfl
  | cons p kb ih =>
    obtain ⟨l', n⟩ := p
    cases l' <;> simp [caseTable, lookup_cons', ih]

/-- The constants of a `switch` table are `case` seek points. -/
theorem caseTable_keys (kb : List (Label × Node)) (c : Int)
    (h : c ∈ (caseTable kb).map (·.1)) : (kb.lookup (.caseOf c)).isSome := by
  induction kb with
  | nil => simp [caseTable] at h
  | cons p kb ih =>
    obtain ⟨l', n⟩ := p
    rw [lookup_cons']
    by_cases e : Label.caseOf c = l'
    · simp [e]
    · simp only [e, ↓reduceIte]
      cases l' with
      | caseOf v =>
        simp only [caseTable, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd (by rw [h]) e
        · exact ih h
      | named _ | defaultCase => exact ih h

/-- A statement's seek points are exactly its labels. -/
theorem TrS.lookup_isSome {g : Nodes} {tc : TCtx} {s : Flat.Stmt} {nxt n : Node}
    {ks : List (Label × Node)} (h : TrS g tc s nxt n ks) (l : Label) :
    (ks.lookup l).isSome = s.hasLabel l := by
  induction h with
  | seq _ _ _ ih2 ih1 | ite _ _ _ _ _ ih1 ih2 =>
    simp [List.lookup_append, Flat.Stmt.hasLabel, ih1, ih2, Option.isSome_or]
  | «while» _ _ _ _ ih | doWhile _ _ _ ih | «for» _ _ _ _ ih =>
    simp [Flat.Stmt.hasLabel, ih]
  | block _ _ _ he ih => simp [Flat.Stmt.hasLabel, he.lookup_isSome, ih]
  | @labeled _ l' _ _ _ _ _ _ _ ih =>
    simp only [lookup_cons', Flat.Stmt.hasLabel, ← ih]
    by_cases e : l = l'
    · subst e; simp
    · simp [e, Ne.symm e]
  | switch _ _ _ ih =>
    cases l with
    | named x => simp [Flat.Stmt.hasLabel, namedSeeks_lookup, ih]
    | caseOf v => simp [Flat.Stmt.hasLabel, namedSeeks_lookup_none _ (.caseOf v) (by simp)]
    | defaultCase => simp [Flat.Stmt.hasLabel, namedSeeks_lookup_none _ .defaultCase (by simp)]
  | _ => rfl

theorem EnterSeeks.lookup {g : Nodes} {decls : List (Ident × CType)} {kb ks : List (Label × Node)}
    (h : EnterSeeks g decls kb ks) {l : Label} {m : Node} (hl : ks.lookup l = some m) :
    ∃ m0, kb.lookup l = some m0 ∧ g[m]? = some (.enter decls m0) := by
  induction h with
  | nil => cases hl
  | @cons l' n e kb ks he _ ih =>
    rw [lookup_cons'] at hl ⊢
    by_cases e' : l = l'
    · simp only [e', ite_true] at hl ⊢; cases hl; exact ⟨n, rfl, he⟩
    · simp only [e', ite_false] at hl ⊢; exact ih hl

theorem lookup_append_of_some {l : Label} {k1 k2 : List (Label × Node)} {m : Node}
    (h : k1.lookup l = some m) : (k1 ++ k2).lookup l = some m := by
  simp [List.lookup_append, h]

theorem lookup_append_of_none {l : Label} {k1 k2 : List (Label × Node)}
    (h : k1.lookup l = none) : (k1 ++ k2).lookup l = k2.lookup l := by
  simp [List.lookup_append, h]

/-- The seek point of a label in a statement that has it. -/
theorem TrS.seek_of_hasLabel {g : Nodes} {tc : TCtx} {s : Flat.Stmt} {nxt n : Node}
    {ks : List (Label × Node)} (h : TrS g tc s nxt n ks) {l : Label} (hl : s.hasLabel l = true) :
    ∃ m, ks.lookup l = some m :=
  Option.isSome_iff_exists.mp (by rw [h.lookup_isSome]; exact hl)

theorem TrS.seek_none {g : Nodes} {tc : TCtx} {s : Flat.Stmt} {nxt n : Node}
    {ks : List (Label × Node)} (h : TrS g tc s nxt n ks) {l : Label} (hl : ¬ s.hasLabel l = true) :
    ks.lookup l = none :=
  Option.not_isSome_iff_eq_none.mp (by rw [h.lookup_isSome]; exact hl)

theorem mem_namedLabels (s : Flat.Stmt) (l : Ident) :
    l ∈ namedLabels s ↔ s.hasLabel (.named l) = true := by
  induction s with
  | labeled l' s ih =>
    cases l' with
    | named x =>
      by_cases h : l = x
      · subst h; simp [namedLabels, Flat.Stmt.hasLabel]
      · simp [namedLabels, Flat.Stmt.hasLabel, ih, h, Ne.symm h]
    | _ => simp [namedLabels, Flat.Stmt.hasLabel, ih]
  | seq s1 s2 ih1 ih2 | ite _ _ s1 s2 ih1 ih2 =>
    simp [namedLabels, Flat.Stmt.hasLabel, ih1, ih2]
  | «while» _ _ b ih | doWhile b _ _ ih | «for» _ _ b ih | block _ b ih | switch _ _ _ b ih =>
    simp [namedLabels, Flat.Stmt.hasLabel, ih]
  | _ => simp [namedLabels, Flat.Stmt.hasLabel]

/-! ## Facts survive filling in placeholders -/

/-- `a'` keeps every instruction of `a` other than the placeholder
`unreachable`. -/
def Le (a a' : Nodes) : Prop :=
  ∀ (i : Node) (x : Instr), a[i]? = some x → x ≠ .unreachable → a'[i]? = some x

theorem Le.refl (a : Nodes) : Le a a := fun _ _ h _ => h

theorem Le.trans {a b c : Nodes} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  fun i x h hx => h2 i x (h1 i x h hx) hx

theorem Le.get {a a' : Nodes} (h : Le a a') {i : Node} {x : Instr} (hx : a[i]? = some x)
    (hne : x ≠ .unreachable := by intro h; cases h) : a'[i]? = some x :=
  h i x hx hne

theorem Exit.le {g g' : Nodes} (hg : Le g g') {n k t : Node} (h : Exit g n k t) :
    Exit g' n k t := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ (hg.get h1) ih

theorem TrC.le {g g' : Nodes} (hg : Le g g') {c : Code} {nxt n : Node} (h : TrC g c nxt n) :
    TrC g' c nxt n := by
  induction h with
  | skip => exact .skip
  | instr h => exact .instr (hg.get h)
  | seq _ _ ih2 ih1 => exact .seq ih2 ih1
  | ite _ _ h ih1 ih2 => exact .ite ih1 ih2 (hg.get h)
  | exit h => exact .exit (hg.get h)

theorem CatchTs.le {g g' : Nodes} (hg : Le g g') {ls : List Ident} {ts : List (Ident × Node)}
    {ks : List (Label × Node)} (h : CatchTs g ls ts ks) : CatchTs g' ls ts ks where
  labels := h.labels
  filled l r hm := by
    obtain ⟨m, h1, h2⟩ := h.filled l r hm
    exact ⟨m, h1, hg.get h2⟩

theorem EnterSeeks.le {g g' : Nodes} (hg : Le g g') {decls : List (Ident × CType)}
    {kb ks : List (Label × Node)} (h : EnterSeeks g decls kb ks) : EnterSeeks g' decls kb ks := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hg.get h) ih

theorem TrStep.le {g g' : Nodes} (hg : Le g g') {st : Option Code} {back se : Node}
    (h : TrStep g st back se) : TrStep g' st back se := by
  cases st with
  | none => exact h
  | some c => exact TrC.le hg h

theorem TrCond.le {g g' : Nodes} (hg : Le g g') {cond : Option (Code × Temp)} {nb nxt e : Node}
    (h : TrCond g cond nb nxt e) : TrCond g' cond nb nxt e := by
  match cond, h with
  | none, h => exact h
  | some _, ⟨nc, h5, h6⟩ => exact ⟨nc, hg.get h5, h6.le hg⟩

theorem TrS.le {g g' : Nodes} (hg : Le g g') {tc : TCtx} {s : Flat.Stmt} {nxt n : Node}
    {ks : List (Label × Node)} (h : TrS g tc s nxt n ks) : TrS g' tc s nxt n ks := by
  induction h with
  | skip => exact .skip
  | code h => exact .code (h.le hg)
  | seq h0 _ _ ih2 ih1 => exact .seq (h0.le hg) ih2 ih1
  | ite h0 _ _ h3 h4 ih1 ih2 => exact .ite (h0.le hg) ih1 ih2 (hg.get h3) (h4.le hg)
  | «while» h1 h2 h3 _ ih => exact .while (hg.get h1) (h2.le hg) (hg.get h3) ih
  | doWhile h1 h2 _ ih => exact .doWhile (hg.get h1) (h2.le hg) ih
  | «for» h1 h2 _ h4 ih => exact .for (hg.get h1) (h2.le hg) ih (h4.le hg)
  | brk h => exact .brk (Exit.le hg h)
  | cont h => exact .cont (Exit.le hg h)
  | retNone h1 h2 => exact .retNone (hg.get h1) (h2.le hg)
  | retSome h1 h2 h3 => exact .retSome (hg.get h1) (h2.le hg) (h3.le hg)
  | block h1 _ h3 h4 ih => exact .block (hg.get h1) ih (hg.get h3) (h4.le hg)
  | labeled h0 _ ih => exact .labeled (h0.le hg) ih
  | switch _ h2 h3 ih => exact .switch ih (hg.get h2) (h3.le hg)
  | goto h => exact .goto (Exit.le hg h)
  | uninit h => exact .uninit (hg.get h)

/-! ## The translator meets the specification -/

/-- `a'` extends `a` and keeps all its nodes. -/
structure Ext (a a' : Nodes) : Prop where
  size : a.size ≤ a'.size
  same : ∀ i, i < a.size → a'[i]? = a[i]?

theorem lt_size_of_get {a : Nodes} {i : Nat} {x : Instr} (h : a[i]? = some x) : i < a.size := by
  rcases Nat.lt_or_ge i a.size with hi | hi
  · exact hi
  · rw [Array.getElem?_eq_none hi] at h; cases h

theorem Ext.refl (a : Nodes) : Ext a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {a b c : Nodes} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h1.size h2.size, fun i hi =>
    (h2.same i (Nat.lt_of_lt_of_le hi h1.size)).trans (h1.same i hi)⟩

theorem Ext.le {a a' : Nodes} (h : Ext a a') : Le a a' := fun i x hx _ => by
  rw [h.same i (lt_size_of_get hx), hx]

theorem Ext.push (a : Nodes) (x : Instr) : Ext a (a.push x) :=
  ⟨by simp, fun i hi => by
    have : i ≠ a.size := by omega
    simp [Array.getElem?_push, this]⟩

theorem get_push_size (a : Nodes) (x : Instr) : (a.push x)[a.size]? = some x :=
  Array.getElem?_push_size

/-- Filling in a placeholder. -/
theorem Le.set {a : Nodes} {r : Node} (x : Instr) (hr : a[r]? = some .unreachable) :
    Le a (a.setIfInBounds r x) := fun i y hy hne => by
  rw [Array.getElem?_setIfInBounds]
  split
  · subst_vars; rw [hr] at hy; cases hy; exact absurd rfl hne
  · exact hy

theorem get_set_self {a : Nodes} {r : Node} (x : Instr) (hr : r < a.size) :
    (a.setIfInBounds r x)[r]? = some x := by
  simp [hr]

theorem Ext.set {a0 a : Nodes} {r : Node} (x : Instr) (h : Ext a0 a) (hr : a0.size ≤ r) :
    Ext a0 (a.setIfInBounds r x) :=
  ⟨by simp [h.size], fun i hi => by
    have : r ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hr)
    simp only [Array.getElem?_setIfInBounds, this, ite_false]
    exact h.same i hi⟩

/-! ### Running the translation monad -/

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (a : Nodes) :
    (x >>= f).run a = (f (x.run a).1).run (x.run a).2 := rfl

theorem run_pure {α : Type} (v : α) (a : Nodes) : (pure v : M α).run a = (v, a) := rfl

theorem run_emit (i : Instr) (a : Nodes) : (emit i).run a = (a.size, a.push i) := rfl

theorem run_reserve (a : Nodes) : reserve.run a = (a.size, a.push .unreachable) := rfl

theorem run_patch (n : Node) (i : Instr) (a : Nodes) :
    (patch n i).run a = ((), a.setIfInBounds n i) := rfl

/-! ### The pieces -/

theorem chain_spec (k : Nat) (n : Node) (a : Nodes) :
    Ext a ((chain k n).run a).2 ∧ Exit ((chain k n).run a).2 ((chain k n).run a).1 k n := by
  induction k generalizing a with
  | zero => exact ⟨.refl a, .zero⟩
  | succ k ih =>
    simp only [chain, run_bind, run_emit]
    obtain ⟨e1, x1⟩ := ih a
    generalize (chain k n).run a = p at e1 x1 ⊢
    obtain ⟨m, a1⟩ := p
    exact ⟨e1.trans (.push _ _), .succ (get_push_size _ _) (x1.le (Ext.push _ _).le)⟩

theorem trCode_spec (c : Code) (nxt : Node) (a : Nodes) :
    Ext a ((trCode c nxt).run a).2 ∧ TrC ((trCode c nxt).run a).2 c nxt ((trCode c nxt).run a).1 := by
  induction c generalizing nxt a with
  | skip => exact ⟨.refl a, .skip⟩
  | instr i => exact ⟨.push _ _, .instr (get_push_size _ _)⟩
  | seq c1 c2 ih1 ih2 =>
    simp only [trCode, run_bind]
    obtain ⟨e2, t2⟩ := ih2 nxt a
    generalize (trCode c2 nxt).run a = p2 at e2 t2 ⊢
    obtain ⟨n2, a2⟩ := p2
    obtain ⟨e1, t1⟩ := ih1 n2 a2
    generalize (trCode c1 n2).run a2 = p1 at e1 t1 ⊢
    obtain ⟨n1, a3⟩ := p1
    exact ⟨e2.trans e1, .seq (t2.le e1.le) t1⟩
  | ite t c1 c2 ih1 ih2 =>
    simp only [trCode, run_bind, run_emit]
    obtain ⟨e1, t1⟩ := ih1 nxt a
    generalize (trCode c1 nxt).run a = p1 at e1 t1 ⊢
    obtain ⟨n1, a1⟩ := p1
    obtain ⟨e2, t2⟩ := ih2 nxt a1
    generalize (trCode c2 nxt).run a1 = p2 at e2 t2 ⊢
    obtain ⟨n2, a2⟩ := p2
    have e3 := Ext.push a2 (.cond t n1 n2)
    exact ⟨(e1.trans e2).trans e3,
      .ite (t1.le (e2.trans e3).le) (t2.le e3.le) (get_push_size _ _)⟩
  | exit t => exact ⟨.push _ _, .exit (get_push_size _ _)⟩

theorem trCond_spec (c : Code) (t : Temp) (s1 s2 : Node) (a : Nodes) :
    Ext a ((trCond c t s1 s2).run a).2 ∧
    ∃ nc, ((trCond c t s1 s2).run a).2[nc]? = some (.cond t s1 s2) ∧
      TrC ((trCond c t s1 s2).run a).2 c nc ((trCond c t s1 s2).run a).1 := by
  simp only [trCond, run_bind, run_emit]
  obtain ⟨e1, t1⟩ := trCode_spec c a.size (a.push (.cond t s1 s2))
  generalize (trCode c a.size).run (a.push (.cond t s1 s2)) = p at e1 t1 ⊢
  obtain ⟨e, a2⟩ := p
  exact ⟨(Ext.push _ _).trans e1, a.size, e1.le.get (get_push_size _ _), t1⟩

theorem trOptCode_spec (st : Option Code) (back : Node) (a : Nodes) :
    Ext a ((trOptCode st back).run a).2 ∧
    TrStep ((trOptCode st back).run a).2 st back ((trOptCode st back).run a).1 := by
  cases st with
  | none => exact ⟨.refl a, rfl⟩
  | some c => exact trCode_spec c back a

theorem trTest_spec (cond : Option (Code × Temp)) (nb nxt : Node) (a : Nodes) :
    Ext a ((trTest cond nb nxt).run a).2 ∧
    TrCond ((trTest cond nb nxt).run a).2 cond nb nxt ((trTest cond nb nxt).run a).1 := by
  match cond with
  | none => exact ⟨.refl a, rfl⟩
  | some (c, t) => exact trCond_spec c t nb nxt a

theorem catchTargets_spec (ls : List Ident) (a : Nodes) :
    Ext a ((catchTargets ls).run a).2 ∧
    ((catchTargets ls).run a).1.map (·.1) = ls ∧
    ((catchTargets ls).run a).1.map (·.2) = List.range' a.size ls.length ∧
    ((catchTargets ls).run a).2.size = a.size + ls.length ∧
    ∀ i, a.size ≤ i → i < ((catchTargets ls).run a).2.size →
      ((catchTargets ls).run a).2[i]? = some .unreachable := by
  induction ls generalizing a with
  | nil =>
    refine ⟨.refl a, rfl, rfl, rfl, fun i h1 h2 => ?_⟩
    exact absurd h2 (by change ¬ i < a.size + 0; omega)
  | cons l ls ih =>
    simp only [catchTargets, run_bind, run_reserve, run_pure]
    obtain ⟨e1, h1, h2, h3, h4⟩ := ih (a.push .unreachable)
    generalize (catchTargets ls).run (a.push .unreachable) = p at e1 h1 h2 h3 h4 ⊢
    obtain ⟨ts, a1⟩ := p
    simp only [Array.size_push] at h2 h3 h4
    refine ⟨(Ext.push _ _).trans e1, by simp [h1], by simp [h2, List.range'_succ], by simp [h3]; omega,
      fun i hi1 hi2 => ?_⟩
    rcases Nat.lt_or_ge i (a.size + 1) with hi | hi
    · have : i = a.size := by omega
      subst this
      rw [e1.same _ (by simp)]
      exact get_push_size _ _
    · exact h4 i hi hi2

theorem fillTargets_spec (ks : List (Label × Node)) (ts : List (Ident × Node)) (a : Nodes) :
    ((fillTargets ks ts).run a).2.size = a.size ∧
    (∀ i, i ∉ ts.map (·.2) → ((fillTargets ks ts).run a).2[i]? = a[i]?) ∧
    ((ts.map (·.2)).Nodup → ∀ l r, (l, r) ∈ ts → r < a.size → ∀ m,
      ks.lookup (.named l) = some m → ((fillTargets ks ts).run a).2[r]? = some (.jump 0 m)) := by
  induction ts generalizing a with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ _ _ h => by cases h⟩
  | cons p ts ih =>
    obtain ⟨l, n⟩ := p
    have step : ∃ a1, (fillTargets ks ((l, n) :: ts)).run a = (fillTargets ks ts).run a1 ∧
        a1.size = a.size ∧ (∀ i, i ≠ n → a1[i]? = a[i]?) ∧
        (n < a.size → ∀ m, ks.lookup (.named l) = some m → a1[n]? = some (.jump 0 m)) := by
      cases hk : ks.lookup (.named l) with
      | none =>
        refine ⟨a, ?_, rfl, fun _ _ => rfl, fun _ _ h => by cases h⟩
        simp only [fillTargets, hk]
      | some s =>
        refine ⟨a.setIfInBounds n (.jump 0 s), ?_, by simp, fun i hi => ?_, fun hn m hm => ?_⟩
        · simp only [fillTargets, hk, run_bind, run_patch]
        · simp only [Array.getElem?_setIfInBounds, Ne.symm hi, ite_false]
        · cases hm; exact get_set_self _ hn
    obtain ⟨a1, ha1, s1, n1, f1⟩ := step
    rw [ha1]
    obtain ⟨s2, n2, f2⟩ := ih a1
    refine ⟨by rw [s2, s1], fun i hi => ?_, fun hnd l' r hm hr m hl => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [n2 i hi.2, n1 i hi.1]
    · simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        rw [n2 _ hnd.1]
        exact f1 hr m hl
      · exact f2 hnd.2 l' r hm (by rw [s1]; exact hr) m hl

theorem enterSeeks_spec (decls : List (Ident × CType)) (kb : List (Label × Node)) (a : Nodes) :
    Ext a ((enterSeeks decls kb).run a).2 ∧
    EnterSeeks ((enterSeeks decls kb).run a).2 decls kb ((enterSeeks decls kb).run a).1 := by
  induction kb generalizing a with
  | nil => exact ⟨.refl a, .nil⟩
  | cons p kb ih =>
    obtain ⟨l, n⟩ := p
    simp only [enterSeeks, run_bind, run_emit, run_pure]
    obtain ⟨e1, h1⟩ := ih (a.push (.enter decls n))
    generalize (enterSeeks decls kb).run (a.push (.enter decls n)) = p at e1 h1 ⊢
    obtain ⟨ks, a1⟩ := p
    exact ⟨(Ext.push _ _).trans e1, .cons (e1.le.get (get_push_size _ _)) h1⟩

theorem lookup_append_isSome (k1 k2 : List (Label × Node)) (l : Label) :
    ((k1 ++ k2).lookup l).isSome = ((k1.lookup l).isSome || (k2.lookup l).isSome) := by
  simp [List.lookup_append, Option.isSome_or]

/-- A label of a statement has a seek point. -/
theorem seek_found {g : Nodes} {tc : TCtx} {s : Flat.Stmt} {nxt n : Node}
    {ks : List (Label × Node)} (h : TrS g tc s nxt n ks) {l : Ident} (hl : l ∈ namedLabels s) :
    ∃ m, ks.lookup (.named l) = some m :=
  Option.isSome_iff_exists.mp (by rw [h.lookup_isSome]; exact (mem_namedLabels _ _).mp hl)

/-- Filling in `goto` targets: the nodes of `ts` lie in `[lo, hi)`, all
placeholders in `a`, and are distinct. -/
theorem fill_facts {ks : List (Label × Node)} {ts : List (Ident × Node)} {a0 a : Nodes} {lo : Nat}
    (hr : ∀ r ∈ ts.map (·.2), lo ≤ r ∧ r < a.size ∧ a[r]? = some .unreachable)
    (hnd : (ts.map (·.2)).Nodup) (e0 : Ext a0 a) (hlo : a0.size ≤ lo) :
    Ext a0 ((fillTargets ks ts).run a).2 ∧ Le a ((fillTargets ks ts).run a).2 ∧
    ∀ l r, (l, r) ∈ ts → ∀ m, ks.lookup (.named l) = some m →
      ((fillTargets ks ts).run a).2[r]? = some (.jump 0 m) := by
  obtain ⟨hs, hsame, hfill⟩ := fillTargets_spec ks ts a
  refine ⟨⟨by rw [hs]; exact e0.size, fun i hi => ?_⟩, fun i x hx hne => ?_, fun l r hm m hl => ?_⟩
  · have : i ∉ ts.map (·.2) := fun h => by have := (hr i h).1; omega
    rw [hsame i this, e0.same i hi]
  · have : i ∉ ts.map (·.2) := fun h => by rw [(hr i h).2.2] at hx; cases hx; exact hne rfl
    rw [hsame i this, hx]
  · exact hfill hnd l r hm (hr r (List.mem_map_of_mem (f := (·.2)) hm)).2.1 m hl

/-- **The translator meets the specification.** -/
theorem trStmt_spec (s : Flat.Stmt) : ∀ (tc : TCtx) (nxt : Node) (a : Nodes),
    Ext a ((trStmt tc s nxt).run a).2 ∧
    TrS ((trStmt tc s nxt).run a).2 tc s nxt ((trStmt tc s nxt).run a).1.1
      ((trStmt tc s nxt).run a).1.2 := by
  induction s with
  | skip => intro tc nxt a; exact ⟨.refl a, .skip⟩
  | code c =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure]
    obtain ⟨e1, h1⟩ := trCode_spec c nxt a
    exact ⟨e1, .code h1⟩
  | seq s1 s2 ih1 ih2 =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure]
    obtain ⟨e1, l1, r1, z1, u1⟩ := catchTargets_spec (namedLabels (.seq s1 s2)) a
    generalize (catchTargets (namedLabels (.seq s1 s2))).run a = p at e1 l1 r1 z1 u1 ⊢
    obtain ⟨ts, a1⟩ := p
    obtain ⟨e2, h2⟩ := ih2 (tc.push ts) nxt a1
    generalize (trStmt (tc.push ts) s2 nxt).run a1 = p at e2 h2 ⊢
    obtain ⟨⟨n2, k2⟩, a2⟩ := p
    obtain ⟨e3, h3⟩ := ih1 (tc.push ts) n2 a2
    generalize (trStmt (tc.push ts) s1 n2).run a2 = p at e3 h3 ⊢
    obtain ⟨⟨n1, k1⟩, a3⟩ := p
    dsimp only at *
    have e23 := e2.trans e3
    obtain ⟨e4, le4, f4⟩ := fill_facts (ks := k1 ++ k2) (ts := ts) (lo := a.size)
      (fun r hr => by
        rw [r1, List.mem_range'_1] at hr
        refine ⟨hr.1, by have := e23.size; omega, ?_⟩
        rw [e23.same r (by omega)]; exact u1 r hr.1 (by omega))
      (by rw [r1]; exact List.nodup_range' ..) (e1.trans e23) (Nat.le_refl _)
    generalize (fillTargets (k1 ++ k2) ts).run a3 = p at e4 le4 f4 ⊢
    obtain ⟨⟨⟩, a4⟩ := p
    refine ⟨e4, .seq ⟨l1, fun l r hm => ?_⟩ (h2.le (e3.le.trans le4)) (h3.le le4)⟩
    have hl : l ∈ namedLabels (.seq s1 s2) := by rw [← l1]; exact List.mem_map_of_mem hm
    obtain ⟨m, hm'⟩ : ∃ m, (k1 ++ k2).lookup (.named l) = some m := by
      refine Option.isSome_iff_exists.mp ?_
      rw [lookup_append_isSome, h3.lookup_isSome, h2.lookup_isSome]
      simpa [Flat.Stmt.hasLabel] using (mem_namedLabels _ _).mp hl
    exact ⟨m, hm', f4 l r hm m hm'⟩
  | ite c t s1 s2 ih1 ih2 =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure]
    obtain ⟨e1, l1, r1, z1, u1⟩ := catchTargets_spec (namedLabels (.ite c t s1 s2)) a
    generalize (catchTargets (namedLabels (.ite c t s1 s2))).run a = p at e1 l1 r1 z1 u1 ⊢
    obtain ⟨ts, a1⟩ := p
    obtain ⟨e2, h2⟩ := ih1 (tc.push ts) nxt a1
    generalize (trStmt (tc.push ts) s1 nxt).run a1 = p at e2 h2 ⊢
    obtain ⟨⟨n1, k1⟩, a2⟩ := p
    obtain ⟨e3, h3⟩ := ih2 (tc.push ts) nxt a2
    generalize (trStmt (tc.push ts) s2 nxt).run a2 = p at e3 h3 ⊢
    obtain ⟨⟨n2, k2⟩, a3⟩ := p
    obtain ⟨e4, nc, hc4, t4⟩ := trCond_spec c t n1 n2 a3
    generalize (trCond c t n1 n2).run a3 = p at e4 hc4 t4 ⊢
    obtain ⟨e, a4⟩ := p
    dsimp only at *
    have e24 := (e2.trans e3).trans e4
    obtain ⟨e5, le5, f5⟩ := fill_facts (ks := k1 ++ k2) (ts := ts) (lo := a.size)
      (fun r hr => by
        rw [r1, List.mem_range'_1] at hr
        refine ⟨hr.1, by have := e24.size; omega, ?_⟩
        rw [e24.same r (by omega)]; exact u1 r hr.1 (by omega))
      (by rw [r1]; exact List.nodup_range' ..) (e1.trans e24) (Nat.le_refl _)
    generalize (fillTargets (k1 ++ k2) ts).run a4 = p at e5 le5 f5 ⊢
    obtain ⟨⟨⟩, a5⟩ := p
    refine ⟨e5, .ite ⟨l1, fun l r hm => ?_⟩ (h2.le ((e3.trans e4).le.trans le5))
      (h3.le (e4.le.trans le5)) (le5.get hc4) (t4.le le5)⟩
    have hl : l ∈ namedLabels (.ite c t s1 s2) := by rw [← l1]; exact List.mem_map_of_mem hm
    obtain ⟨m, hm'⟩ : ∃ m, (k1 ++ k2).lookup (.named l) = some m := by
      refine Option.isSome_iff_exists.mp ?_
      rw [lookup_append_isSome, h2.lookup_isSome, h3.lookup_isSome]
      simpa [Flat.Stmt.hasLabel] using (mem_namedLabels _ _).mp hl
    exact ⟨m, hm', f5 l r hm m hm'⟩
  | «while» c t body ih =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure, run_reserve, run_patch]
    obtain ⟨e2, h2⟩ := ih (tc.loop nxt a.size) a.size (a.push .unreachable)
    generalize (trStmt (tc.loop nxt a.size) body a.size).run (a.push .unreachable) = p at e2 h2 ⊢
    obtain ⟨⟨nb, kb⟩, a2⟩ := p
    obtain ⟨e3, nc, hc3, t3⟩ := trCond_spec c t nb nxt a2
    generalize (trCond c t nb nxt).run a2 = p at e3 hc3 t3 ⊢
    obtain ⟨e, a3⟩ := p
    dsimp only at *
    have e23 := e2.trans e3
    have hu : a3[a.size]? = some .unreachable := by
      rw [e23.same _ (by simp)]; exact get_push_size _ _
    have le4 := Le.set (Instr.jump 0 e) hu
    have hlt : a.size < a3.size := Nat.lt_of_lt_of_le (by simp) e23.size
    exact ⟨((Ext.push a _).trans e23).set _ (Nat.le_refl _),
      .while (get_set_self _ hlt) (t3.le le4) (le4.get hc3) (h2.le (e3.le.trans le4))⟩
  | doWhile body c t ih =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure, run_reserve, run_patch]
    obtain ⟨e2, t2⟩ := trCode_spec c a.size (a.push .unreachable)
    generalize (trCode c a.size).run (a.push .unreachable) = p at e2 t2 ⊢
    obtain ⟨ce, a2⟩ := p
    obtain ⟨e3, h3⟩ := ih (tc.loop nxt ce) ce a2
    generalize (trStmt (tc.loop nxt ce) body ce).run a2 = p at e3 h3 ⊢
    obtain ⟨⟨nb, kb⟩, a3⟩ := p
    dsimp only at *
    have e23 := e2.trans e3
    have hu : a3[a.size]? = some .unreachable := by
      rw [e23.same _ (by simp)]; exact get_push_size _ _
    have le4 := Le.set (Instr.cond t nb nxt) hu
    have hlt : a.size < a3.size := Nat.lt_of_lt_of_le (by simp) e23.size
    exact ⟨((Ext.push a _).trans e23).set _ (Nat.le_refl _),
      .doWhile (get_set_self _ hlt) (t2.le (e3.le.trans le4)) (h3.le le4)⟩
  | «for» cond st body ih =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure, run_reserve, run_patch]
    obtain ⟨e2, t2⟩ := trOptCode_spec st a.size (a.push .unreachable)
    generalize (trOptCode st a.size).run (a.push .unreachable) = p at e2 t2 ⊢
    obtain ⟨se, a2⟩ := p
    obtain ⟨e3, h3⟩ := ih (tc.loop nxt se) se a2
    generalize (trStmt (tc.loop nxt se) body se).run a2 = p at e3 h3 ⊢
    obtain ⟨⟨nb, kb⟩, a3⟩ := p
    obtain ⟨e4, t4⟩ := trTest_spec cond nb nxt a3
    generalize (trTest cond nb nxt).run a3 = p at e4 t4 ⊢
    obtain ⟨e, a4⟩ := p
    dsimp only at *
    have e24 := (e2.trans e3).trans e4
    have hu : a4[a.size]? = some .unreachable := by
      rw [e24.same _ (by simp)]; exact get_push_size _ _
    have le5 := Le.set (Instr.jump 0 e) hu
    have hlt : a.size < a4.size := Nat.lt_of_lt_of_le (by simp) e24.size
    exact ⟨((Ext.push a _).trans e24).set _ (Nat.le_refl _),
      .for (get_set_self _ hlt) (t2.le ((e3.trans e4).le.trans le5)) (h3.le (e4.le.trans le5))
        (t4.le le5)⟩
  | «break» =>
    intro tc nxt a
    simp only [trStmt, jumpTo, run_bind, run_pure]
    obtain ⟨e1, x1⟩ := chain_spec (tc.depth - (tc.target tc.brk).2) (tc.target tc.brk).1 a
    exact ⟨e1, .brk x1⟩
  | «continue» =>
    intro tc nxt a
    simp only [trStmt, jumpTo, run_bind, run_pure]
    obtain ⟨e1, x1⟩ := chain_spec (tc.depth - (tc.target tc.cont).2) (tc.target tc.cont).1 a
    exact ⟨e1, .cont x1⟩
  | goto l =>
    intro tc nxt a
    simp only [trStmt, jumpTo, run_bind, run_pure]
    obtain ⟨e1, x1⟩ := chain_spec (tc.depth - (tc.target (tc.gotos.lookup l)).2)
      (tc.target (tc.gotos.lookup l)).1 a
    exact ⟨e1, .goto x1⟩
  | «return» e =>
    intro tc nxt a
    rcases e with _ | ⟨c, t⟩
    · simp only [trStmt, run_bind, run_pure, run_emit]
      obtain ⟨e1, x1⟩ := chain_spec tc.depth a.size (a.push (.ret none))
      exact ⟨(Ext.push _ _).trans e1, .retNone (e1.le.get (get_push_size _ _)) x1⟩
    · simp only [trStmt, run_bind, run_pure, run_emit]
      obtain ⟨e2, x2⟩ := chain_spec tc.depth a.size (a.push (.ret (some t)))
      generalize (chain tc.depth a.size).run (a.push (.ret (some t))) = p at e2 x2 ⊢
      obtain ⟨j, a2⟩ := p
      obtain ⟨e3, t3⟩ := trCode_spec c j a2
      exact ⟨((Ext.push _ _).trans e2).trans e3,
        .retSome ((e2.trans e3).le.get (get_push_size _ _)) (x2.le e3.le) t3⟩
  | block decls body ih =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure, run_emit]
    obtain ⟨e2, h2⟩ := ih tc.deeper a.size (a.push (.jump 1 nxt))
    generalize (trStmt tc.deeper body a.size).run (a.push (.jump 1 nxt)) = p at e2 h2 ⊢
    obtain ⟨⟨nb, kb⟩, a2⟩ := p
    obtain ⟨e4, h4⟩ := enterSeeks_spec decls kb (a2.push (.enter decls nb))
    generalize (enterSeeks decls kb).run (a2.push (.enter decls nb)) = p at e4 h4 ⊢
    obtain ⟨ks, a4⟩ := p
    dsimp only at *
    have e34 := (Ext.push a2 (.enter decls nb)).trans e4
    exact ⟨((Ext.push _ _).trans e2).trans e34,
      .block ((e2.trans e34).le.get (get_push_size _ _)) (h2.le e34.le)
        (e4.le.get (get_push_size _ _)) h4⟩
  | labeled l s1 ih =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure]
    obtain ⟨e1, l1, r1, z1, u1⟩ := catchTargets_spec (labelCatch l) a
    generalize (catchTargets (labelCatch l)).run a = p at e1 l1 r1 z1 u1 ⊢
    obtain ⟨ts, a1⟩ := p
    obtain ⟨e2, h2⟩ := ih (tc.push ts) nxt a1
    generalize (trStmt (tc.push ts) s1 nxt).run a1 = p at e2 h2 ⊢
    obtain ⟨⟨n, k⟩, a2⟩ := p
    dsimp only at *
    obtain ⟨e3, le3, f3⟩ := fill_facts (ks := (l, n) :: k) (ts := ts) (lo := a.size)
      (fun r hr => by
        rw [r1, List.mem_range'_1] at hr
        refine ⟨hr.1, by have := e2.size; omega, ?_⟩
        rw [e2.same r (by omega)]; exact u1 r hr.1 (by omega))
      (by rw [r1]; exact List.nodup_range' ..) (e1.trans e2) (Nat.le_refl _)
    generalize (fillTargets ((l, n) :: k) ts).run a2 = p at e3 le3 f3 ⊢
    obtain ⟨⟨⟩, a3⟩ := p
    refine ⟨e3, .labeled ⟨l1, fun x r hm => ?_⟩ (h2.le le3)⟩
    have hx : x ∈ labelCatch l := by rw [← l1]; exact List.mem_map_of_mem hm
    cases l with
    | named y =>
      simp only [labelCatch, List.mem_singleton] at hx
      subst hx
      have hn : ((Label.named x, n) :: k).lookup (.named x) = some n := by simp
      exact ⟨n, hn, f3 x r hm n hn⟩
    | _ => simp [labelCatch] at hx
  | switch ik c t body ih =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure, run_emit]
    obtain ⟨e1, h1⟩ := ih (tc.withBrk nxt) nxt a
    generalize (trStmt (tc.withBrk nxt) body nxt).run a = p at e1 h1 ⊢
    obtain ⟨⟨nb, kb⟩, a1⟩ := p
    dsimp only at *
    obtain ⟨e3, t3⟩ := trCode_spec c a1.size
      (a1.push (.jumpTable t (caseTable kb) ((kb.lookup .defaultCase).getD nxt)))
    have e23 := (Ext.push a1 (.jumpTable t (caseTable kb) ((kb.lookup .defaultCase).getD nxt))).trans e3
    exact ⟨e1.trans e23, .switch (h1.le e23.le) (e3.le.get (get_push_size _ _)) t3⟩
  | uninit x ty =>
    intro tc nxt a
    simp only [trStmt, run_bind, run_pure, run_emit]
    exact ⟨.push _ _, .uninit (get_push_size _ _)⟩

/-- The graph of a function body: node 0 returns, node 1 is the `stop`
node, and the body is translated from the top-level context, continuing at
node 0. -/
theorem trBody_spec (s : Flat.Stmt) :
    (trBody s).code[0]? = some (.ret none) ∧
    ∃ ks, TrS (trBody s).code { stop := 1 } s 0 (trBody s).entry ks := by
  have e : trBody s =
      { code := ((trStmt { stop := 1 } s 0).run #[.ret none, .unreachable]).2,
        entry := ((trStmt { stop := 1 } s 0).run #[.ret none, .unreachable]).1.1 } := rfl
  have h := trStmt_spec s { stop := 1 } 0 #[.ret none, .unreachable]
  rw [e]
  exact ⟨by rw [h.1.same 0 (by simp)]; rfl, _, h.2⟩

end safecc.Compiler.CfgSpec
