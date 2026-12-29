-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AggProof
import safecc.Compiler.Back

/-!
# Pass 8, struct values: a program without them always passes

`Agg.trProg` refuses a function whose kinds fail their check. In a program
that puts no struct value in a location (`Agg.plain`) every location holds
a word all the time, the kinds say so (`Agg.dkOf`, `Agg.kinds`), and the
check passes (`check_plain`): whatever the function reads before it writes
it, and on whatever paths. `agg_total` says it for the control-flow graphs
the back end starts from: where the passes before accept such a program,
this one does.

For a program with struct values in locations no theorem says that the
check passes. It needs the kind of every location that a path still reads:
the temporaries of the graphs have one kind at each use, the allocator
keeps what is live apart (`Allocate.nodeOk`), and the entry gives a word to
a register that is read before it is written (`CallConv.unset`).
`tests/Random/gen_paths.py` tests it.
-/

namespace safecc.Compiler.AggProof

open safecc.C (Ident CType)
open Sel (Op)
open Agg (Kind KMap)
open Cfg (Node)

/-! ## The kinds of words -/

section Words

variable (sz : CType → Nat)

/-- The kinds of `N` locations that all hold words. -/
def wordsK (N : Nat) : KMap := List.replicate N .word

theorem wordsK_get {N l : Nat} (h : l < N) : (wordsK N).get l = .word := by
  rw [KMap.get_of_lt _ (by simpa [wordsK] using h)]
  simp [wordsK]

theorem wordsK_set (N d : Nat) : (wordsK N).set d .word = wordsK N := by
  simp [wordsK, KMap.set, List.set_replicate_self]

theorem KMap.le_refl (K : KMap) : K.le K = true := by
  unfold KMap.le
  simp only [BEq.rfl, Bool.true_and, List.all_eq_true]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  simp only [List.getElem_zipWith, id]
  exact Kind.le_refl _

theorem entryKinds_plain {N : Nat} {ps : List CType} (h : ps.all (!Agg.isComposite ·) = true) :
    Agg.entryKinds sz .word N ps = wordsK N := by
  refine List.ext_getElem (by simp [Agg.entryKinds, wordsK]) fun l h1 h2 => ?_
  simp only [Agg.entryKinds, List.getElem_map, List.getElem_range, wordsK, List.getElem_replicate]
  split
  · rfl
  · split
    · split
      · rename_i t ht
        have := List.all_eq_true.1 h t (List.mem_of_getElem? ht)
        simp only [Bool.not_eq_true'] at this
        simp [this]
      · rfl
    · rfl

theorem kindOf_plain {t : CType} (h : Agg.isComposite t = false) : Agg.kindOf sz t = .word := by
  cases t <;> first | rfl | cases h

theorem afterCall_plain {N : Nat} {r : CType} {ps : List CType} {va : Bool}
    (h : Agg.isComposite r = false) :
    Agg.afterCall sz .word (wordsK N) (.function r ps va) = wordsK N := by
  refine List.ext_getElem (by simp [Agg.afterCall, wordsK]) fun l h1 h2 => ?_
  have hl : l < N := by simpa [wordsK] using h2
  simp only [Agg.afterCall, List.getElem_map, List.getElem_range, kindOf_plain sz h,
    wordsK_get hl, ite_self]
  simp [wordsK]

theorem clobOk_plain {N : Nat} (h : 32 ≤ N) (ls : List Nat) :
    Agg.clobOk .word (wordsK N) ls = true := by
  unfold Agg.clobOk
  rw [Bool.or_eq_true]
  right
  refine List.all_eq_true.2 fun l hl => ?_
  rw [wordsK_get (Nat.lt_of_lt_of_le (List.mem_range.1 hl) h)]
  simp [Kind.le]

/-- An instruction that puts no struct value in a location meets its
conditions where every location holds a word, and every location still
does. -/
theorem succKinds_plain {N : Nat} (hN : 32 ≤ N) {ret : CType} (hr : Agg.isComposite ret = false)
    {i : Stk.Instr} (hp : Agg.plainInstr i = true) (ht : ∀ t ∈ Agg.Instr.temps i, t < N) :
    ∃ ss, Agg.succKinds sz .word ret (wordsK N) i = some ss ∧
      ∀ p ∈ ss, p.2 = wordsK N ∧ p.1 ∈ Emit.succs i := by
  have h10 : (wordsK N).get (Abi.argReg 0) = .word :=
    wordsK_get (Nat.lt_of_lt_of_le (by decide) hN)
  cases i with
  | jump | alloc | unreachable => simp [Agg.succKinds, Emit.succs]
  | cond t s1 s2 =>
    refine ⟨_, rfl, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [Emit.succs]
  | jumpTable t cs d =>
    refine ⟨_, rfl, fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨c, hc, rfl⟩
    · simp [Emit.succs]
    · exact ⟨rfl, List.mem_cons_of_mem _ (List.mem_map_of_mem hc)⟩
  | copy | ldf | stf => cases hp
  | exit => simp [Agg.succKinds, h10, clobOk_plain hN]
  | ret n t =>
    have : Agg.retOk sz ret (wordsK N) t = true := by
      cases t with
      | none => rfl
      | some x =>
        simp only [Agg.retOk, hr, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        exact wordsK_get (ht x (by simp [Agg.Instr.temps]))
    simp [Agg.succKinds, this, clobOk_plain hN]
  | op o s =>
    suffices h : Agg.opKinds sz .word (wordsK N) o = some (wordsK N) by
      simp [Agg.succKinds, h, Emit.succs]
    cases o with
    | mv d a =>
      have : (wordsK N).get a = .word :=
        wordsK_get (ht a (by simp [Agg.Instr.temps, Allocate.Op.uses]))
      simp [Agg.opKinds, Agg.moveOk, this, wordsK_set]
    | load d t a off =>
      have hc : Agg.isComposite t = false := by simpa [Agg.plainInstr, Agg.plainOp] using hp
      simp [Agg.opKinds, hc, wordsK_set]
    | store t a off b =>
      have hc : Agg.isComposite t = false := by simpa [Agg.plainInstr, Agg.plainOp] using hp
      simp [Agg.opKinds, hc]
    | call d fty f args =>
      cases fty with
      | function r ps va =>
        simp only [Agg.plainInstr, Agg.plainOp, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hp
        have ha : Agg.argsOk sz .word (wordsK N) (.function r ps va) = true := by
          simp only [Agg.argsOk, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hp.2, List.all_eq_true.2 fun x hx => ?_⟩, clobOk_plain hN _⟩
          have := List.all_eq_true.1 hp.1.2 x.1
            (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))
          simp only [Bool.not_eq_true'] at this
          simp [this]
        simp only [Agg.opKinds, ha, ↓reduceIte, afterCall_plain sz hp.1.1]
      | _ => cases hp
    | _ => simp [Agg.opKinds, Sel.Op.dest, wordsK_set]

end Words

/-- **The check passes for a function that puts no struct value in a
location**, whose instructions do not name `gp` and continue at nodes of
the function. -/
theorem check_plain (sz : CType → Nat) (Z : Nat) {f : Stk.FunDef} (hp : Agg.plain f = true)
    (hgp : Agg.noGp f.body = true) (he : f.body.entry < f.body.code.size)
    (hs : ∀ (n : Nat) (i : Stk.Instr), f.body.code[n]? = some i → ∀ s ∈ Emit.succs i, s < f.body.code.size) :
    Agg.check sz .word Z f (Agg.kinds sz .word f) = true := by
  simp only [Agg.plain, Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨hr, hps⟩, hcode⟩ := hp
  have hN := le_width f.body
  have hks : Agg.kinds sz .word f =
      Array.replicate f.body.code.size (some (wordsK (Agg.width f.body))) := by
    simp [Agg.kinds, wordsK]
  have hget : ∀ n, n < f.body.code.size →
      (Agg.kinds sz .word f)[n]?.join = some (wordsK (Agg.width f.body)) := fun n hn => by
    rw [hks]; simp [hn]
  have hfit : (wordsK (Agg.width f.body)).all (Agg.Kind.fits Z) = true := by
    simp [wordsK, Agg.Kind.fits]
  unfold Agg.check
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hgp, by simp [hks]⟩, ?_⟩, ?_⟩
  · rw [hget _ he, entryKinds_plain sz (by simpa [List.all_map, Function.comp_def] using hps)]
    exact KMap.le_refl _
  · refine List.all_eq_true.2 fun n hn => ?_
    have hn := List.mem_range.1 hn
    have hi : f.body.code[n]? = some f.body.code[n] := Array.getElem?_eq_getElem hn
    rw [hget n hn, hi]
    obtain ⟨ss, h1, h2⟩ := succKinds_plain sz hN hr (Array.all_eq_true.1 hcode n hn)
      (fun t ht => lt_width hi ht)
    simp only [h1, Bool.and_eq_true]
    refine ⟨⟨⟨by simp [wordsK], hfit⟩, List.all_eq_true.2 fun l hl => ?_⟩,
      List.all_eq_true.2 fun p hp => ?_⟩
    · rw [wordsK_get (Nat.lt_of_lt_of_le (List.mem_range.1 hl) hN)]
      simp
    · obtain ⟨h3, h4⟩ := h2 p hp
      obtain ⟨s, K'⟩ := p
      have h3 : K' = wordsK (Agg.width f.body) := h3
      subst h3
      simp only [hget s (hs n _ hi s h4)]
      rw [KMap.le_refl, hfit]
      rfl

/-! ## The passes before -/

/-- An instruction puts no struct value in a location and does not name
`gp`. -/
def PlainS (i : Sel.Instr) : Prop :=
  (∀ o s, i = .op o s → Agg.plainOp o = true) ∧ Stk.gp ∉ Allocate.Instr.temps i

/-- An operation puts no struct value in a location and does not name
`gp`. -/
def PlainO (o : Op) : Prop := Agg.plainOp o = true ∧ Stk.gp ∉ Allocate.Op.uses o ++ o.dest.toList

theorem PlainO.instr {o : Op} (h : PlainO o) (s : Node) : PlainS (.op o s) :=
  ⟨fun _ _ e => by cases e; exact h.1, h.2⟩

/-! ### The stack -/

theorem search_size (sz : CType → Nat) (g : Sel.Graph) : ∀ (fuel : Nat) (work : List Node)
    (lay : Array (Option Stack.Lay)), (Stack.search sz g fuel work lay).size = lay.size
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, n :: work, lay => by
    unfold Stack.search
    split
    · rename_i L i _ _
      dsimp only
      rw [search_size]
      generalize Stack.succs sz L i = es
      suffices ∀ (es : List (Node × Stack.Lay)) (acc : Array (Option Stack.Lay) × List Node),
          (es.foldl (fun acc e => match acc.1[e.1]? with
            | some none => (acc.1.set! e.1 (some e.2), e.1 :: acc.2)
            | _ => acc) acc).1.size = acc.1.size from this es (lay, work)
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e es ih =>
        intro acc
        rw [List.foldl_cons, ih]
        split <;> simp
    · exact search_size sz g fuel work lay

theorem layouts_size (sz : CType → Nat) (g : Sel.Graph) (ps : List (Ident × CType)) :
    (Stack.layouts sz g ps).size = g.code.size := by
  simp [Stack.layouts, search_size]

theorem lay_lt {sz : CType → Nat} {g : Sel.Graph} {ps : List (Ident × CType)} {n : Nat}
    {L : Stack.Lay} (h : (Stack.layouts sz g ps)[n]?.join = some L) : n < g.code.size := by
  rw [← layouts_size sz g ps]
  cases e : (Stack.layouts sz g ps)[n]? with
  | none => rw [e] at h; cases h
  | some _ => exact (Array.getElem?_eq_some_iff.1 e).1

/-- What `check_plain` asks of an instruction of a function with `n`
nodes. -/
def NodeOk (n : Nat) (i : Stk.Instr) : Prop :=
  Agg.plainInstr i = true ∧ Stk.gp ∉ Agg.Instr.temps i ∧ ∀ s : Nat, s ∈ Emit.succs i → s < n

theorem nodeOk_tr {sz : CType → Nat} {L : Stack.Lay} {n : Nat} {i : Sel.Instr} (h : PlainS i)
    (hs : ∀ (s : Nat) (L' : Stack.Lay), (s, L') ∈ Stack.succs sz L i → s < n) : NodeOk n (Stack.trInstr sz L i) := by
  obtain ⟨h1, h2⟩ := h
  cases i with
  | jump k s =>
    simp only [Stack.trInstr]
    cases hpop : L.pop k with
    | none => simp [NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs]
    | some L' =>
      have hs := hs s L' (by simp [Stack.succs, hpop])
      simp [NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs, hs]
  | op o s =>
    have hlt := hs s L (by simp [Stack.succs])
    have key : NodeOk n (.op o s) := ⟨h1 o s rfl, h2, by simp [Emit.succs, hlt]⟩
    cases o with
    | la d x =>
      simp only [Stack.trInstr]
      split
      · refine ⟨rfl, ?_, by simp [Emit.succs, hlt]⟩
        simp only [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Op.uses,
          Allocate.Instr.dest, Sel.Op.dest, Option.toList_some, List.nil_append,
          List.mem_singleton] at h2
        simp only [Agg.Instr.temps, Allocate.Op.uses, Sel.Op.dest, Option.toList_some,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by decide, h2⟩
      · exact key
    | _ => exact key
  | cond t s1 s2 =>
    have hs1 := hs s1 L (by simp [Stack.succs])
    have hs2 := hs s2 L (by simp [Stack.succs])
    exact ⟨rfl, by simpa [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Instr.dest,
      Stack.trInstr, Agg.Instr.temps] using h2, by simp [Stack.trInstr, Emit.succs, hs1, hs2]⟩
  | jumpTable t cs d =>
    refine ⟨rfl, by simpa [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Instr.dest,
      Stack.trInstr, Agg.Instr.temps] using h2, fun s hs' => ?_⟩
    simp only [Stack.trInstr, Emit.succs, List.mem_cons, List.mem_map] at hs'
    rcases hs' with rfl | ⟨c, hc, rfl⟩
    · exact hs s L (by simp [Stack.succs])
    · exact hs c.2 L (by
        simp only [Stack.succs, List.mem_append, List.mem_map]
        exact .inl ⟨c, hc, rfl⟩)
  | enter decls s =>
    have hs := hs s (L.enter sz decls) (by simp [Stack.succs])
    simp only [Stack.trInstr]
    split <;> simp [NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs, hs]
  | uninit x t s =>
    have hs := hs s L (by simp [Stack.succs])
    simp [Stack.trInstr, NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs, hs]
  | ret t =>
    cases t with
    | none => simp [Stack.trInstr, NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs]
    | some t =>
      simp only [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Instr.dest,
        Option.toList_none, List.append_nil] at h2
      simpa [Stack.trInstr, NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs] using h2
  | exit t => simp [Stack.trInstr, NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs]
  | unreachable => simp [Stack.trInstr, NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs]

theorem chain_mem : ∀ (ops : List Op) (s next : Nat) (i : Stk.Instr),
    i ∈ Stack.chain ops s next →
      ∃ o ∈ ops, ∃ s' : Nat, i = .op o s' ∧ (s' = s ∨ s' + 1 < next + ops.length)
  | [], _, _, _, h => by cases h
  | [o], s, next, i, h => by
    simp only [Stack.chain, List.mem_singleton] at h
    exact ⟨o, List.mem_singleton_self _, s, h, .inl rfl⟩
  | o :: o2 :: os, s, next, i, h => by
    simp only [Stack.chain, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨o, List.mem_cons_self .., next, rfl, .inr (by simp only [List.length_cons]; omega)⟩
    · obtain ⟨o', ho, s', rfl, h1⟩ := chain_mem (o2 :: os) s (next + 1) i h
      refine ⟨o', List.mem_cons_of_mem _ ho, s', rfl, h1.imp_right fun h2 => ?_⟩
      simp only [List.length_cons] at h2 ⊢
      omega

theorem nodeOk_pro {sz : CType → Nat} {ps : List (Ident × CType)} {n e : Nat}
    (hps : ps.all (!Agg.isComposite ·.2) = true) (he : e < n) :
    ∀ i ∈ Stack.prologue sz ps n e, NodeOk (n + (Stack.prologue sz ps n e).length) i := by
  have hop : ∀ o ∈ Stack.argStores ps (Stack.entryLay sz ps), Agg.plainOp o = true ∧
      Stk.gp ∉ Allocate.Op.uses o ++ o.dest.toList := by
    intro o ho
    simp only [Stack.argStores, List.mem_map] at ho
    obtain ⟨⟨⟨x, t⟩, k⟩, hk, rfl⟩ := ho
    have := List.all_eq_true.1 hps (x, t)
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hk))
    refine ⟨by simpa [Agg.plainOp] using this, ?_⟩
    simp only [Allocate.Op.uses, Sel.Op.dest, Option.toList_none, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false, Abi.argReg, Stk.gp, Stk.sp]
    omega
  unfold Stack.prologue
  dsimp only
  split
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    refine ⟨rfl, by simp [Agg.Instr.temps], fun s hs => ?_⟩
    simp only [Emit.succs, List.mem_singleton] at hs
    subst hs
    simp only [List.length_cons, List.length_nil]
    omega
  · rename_i ops hne
    generalize Stack.argStores ps (Stack.entryLay sz ps) = os at hop hne
    have hlen : ∀ k, (Stack.chain os e k).length = os.length := by
      intro k
      clear hop hne
      induction os generalizing k with
      | nil => rfl
      | cons o os ih =>
        cases os with
        | nil => rfl
        | cons o2 os => simp only [Stack.chain, List.length_cons, ih (k + 1)]
    have h0 : 0 < os.length := List.length_pos_iff.2 fun h => hne h
    intro i hi
    simp only [List.length_cons, hlen]
    rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨rfl, by simp [Agg.Instr.temps], fun s hs => ?_⟩
      simp only [Emit.succs, List.mem_singleton] at hs
      subst hs
      omega
    · obtain ⟨o, ho, s', rfl, h⟩ := chain_mem os e (n + 2) i hi
      refine ⟨(hop o ho).1, (hop o ho).2, fun s hs => ?_⟩
      simp only [Emit.succs, List.mem_singleton] at hs
      subst hs
      rcases h with rfl | h <;> omega

/-- What pass 8 makes of a function that puts no struct value in a location
passes the check of the second part. -/
theorem check_stack (sz : CType → Nat) (Z : Nat) {f : Sel.FunDef}
    (hc : Stack.funOk sz f = true) (hr : Agg.isComposite f.ret = false)
    (hps : f.params.all (!Agg.isComposite ·.2) = true) (hp : ∀ i ∈ f.body.code, PlainS i) :
    Agg.plain (Stack.trFun sz f) = true ∧
      Agg.check sz .word Z (Stack.trFun sz f) (Agg.kinds sz .word (Stack.trFun sz f)) = true := by
  have he := lay_lt (StackProof.check_entry sz hc)
  have hsize := StackProof.trBody_size sz f.params f.body
  have key : ∀ (n : Nat) (i : Stk.Instr), (Stack.trBody sz f.params f.body).code[n]? = some i →
      NodeOk (Stack.trBody sz f.params f.body).code.size i := by
    intro n i hi
    rw [hsize]
    by_cases hn : n < f.body.code.size
    · have hg : f.body.code[n]? = some f.body.code[n] := Array.getElem?_eq_getElem hn
      cases hL : (Stack.layouts sz f.body f.params)[n]?.join with
      | some L =>
        rw [StackProof.trBody_node sz f.params f.body hL hg] at hi
        cases hi
        refine nodeOk_tr (hp _ (Array.getElem_mem hn)) fun s L' he => ?_
        have := lay_lt (StackProof.check_succ sz hc hL hg (s, L') he)
        exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
      | none =>
        simp only [Stack.trBody, List.getElem?_toArray] at hi
        rw [List.getElem?_append_left (by simpa using hn)] at hi
        simp only [List.getElem?_map, List.getElem?_range hn, hL, Option.map_some,
          Option.some.injEq] at hi
        subst hi
        simp [NodeOk, Agg.plainInstr, Agg.Instr.temps, Emit.succs]
    · rw [show n = f.body.code.size + (n - f.body.code.size) by omega,
        StackProof.trBody_pro] at hi
      exact nodeOk_pro hps he i (List.mem_of_getElem? hi)
  have hplain : Agg.plain (Stack.trFun sz f) = true := by
    simp only [Agg.plain, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨hr, hps⟩, Array.all_eq_true.2 fun n hn => ?_⟩
    exact (key n _ (Array.getElem?_eq_getElem hn)).1
  refine ⟨hplain, check_plain sz Z hplain ?_ ?_ fun n i hi => (key n i hi).2.2⟩
  · refine Array.all_eq_true.2 fun n hn => ?_
    simpa using (key n _ (Array.getElem?_eq_getElem hn)).2.1
  · show f.body.code.size < (Stack.trBody sz f.params f.body).code.size
    rw [hsize]
    have : (Stack.prologue sz f.params f.body.code.size f.body.entry).length ≠ 0 := by
      unfold Stack.prologue
      dsimp only
      split <;> simp
    omega

/-! ### The calling convention -/

theorem PlainO.mv {d a : Nat} (hd : d ≠ Stk.gp) (ha : a ≠ Stk.gp) : PlainO (.mv d a) :=
  ⟨rfl, by simp [Allocate.Op.uses, Sel.Op.dest, Ne.symm hd, Ne.symm ha]⟩

theorem expand_plain : ∀ (ops : List Op) (s n : Nat), (∀ o ∈ ops, PlainO o) →
    PlainS (Select.expand ops s n).1 ∧ ∀ i ∈ (Select.expand ops s n).2, PlainS i
  | [], _, _, _ => ⟨⟨nofun, by simp [Select.expand, Allocate.Instr.temps, Allocate.Instr.uses,
      Allocate.Instr.dest]⟩, nofun⟩
  | [o], s, _, h => ⟨(h o (List.mem_singleton_self _)).instr s, nofun⟩
  | o :: o2 :: os, s, n, h => by
    have ih := expand_plain (o2 :: os) s (n + 1) fun o ho => h o (List.mem_cons_of_mem _ ho)
    refine ⟨(h o (List.mem_cons_self ..)).instr n, fun i hi => ?_⟩
    simp only [Select.expand, List.mem_cons] at hi ih
    rcases hi with rfl | hi
    · exact ih.1
    · exact ih.2 i hi

theorem layout_plain {fin : Sel.Instr} (hf : PlainS fin) : ∀ (ops : List Op) (n : Nat),
    (∀ o ∈ ops, PlainO o) →
    PlainS (CallConv.layout ops fin n).1 ∧ ∀ i ∈ (CallConv.layout ops fin n).2, PlainS i
  | [], _, _ => ⟨hf, nofun⟩
  | o :: os, n, h => by
    have ih := layout_plain hf os (n + 1) fun o ho => h o (List.mem_cons_of_mem _ ho)
    refine ⟨(h o (List.mem_cons_self ..)).instr n, fun i hi => ?_⟩
    simp only [CallConv.layout, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ih.1
    · exact ih.2 i hi

theorem ne_gp {l : Nat} (h : Loc.allocatable l = true) : l ≠ Stk.gp := fun e => by
  subst e; revert h; decide

theorem argReg_ne_gp (i : Nat) : Abi.argReg i ≠ Stk.gp := by
  simp only [Abi.argReg, Stk.gp]; omega

theorem slot_ne_gp {g : Sel.Graph} {l : Nat} (h : CallConv.slotBase g ≤ l) : l ≠ Stk.gp := by
  have := CallConv.le_slotBase g
  simp only [Stk.gp]; omega

theorem callOps_plain (g : Sel.Graph) {d : Nat} {fty : CType} {f : Flat.Callee} {args : List Nat}
    (hp : Agg.plainOp (.call d fty f args) = true)
    (ha : ∀ l ∈ Allocate.Op.uses (.call d fty f args) ++ [d], l ≠ Stk.gp) :
    ∀ o ∈ CallConv.callOps g d fty f args, PlainO o := by
  have hargs : ∀ l ∈ args, l ≠ Stk.gp := fun l hl => ha l (by simp [Allocate.Op.uses, hl])
  have hft : ∀ l ∈ f.temps, l ≠ Stk.gp := fun l hl => ha l (by simp [Allocate.Op.uses, hl])
  have hd : d ≠ Stk.gp := ha d (by simp)
  have hst : ∀ i, CallConv.stageSlot g i ≠ Stk.gp := fun i =>
    slot_ne_gp (g := g) (by simp only [CallConv.stageSlot]; omega)
  have hcall : ∀ f' : Flat.Callee, (∀ l ∈ f'.temps, l ≠ Stk.gp) →
      PlainO (.call (Abi.argReg 0) fty f' []) := fun f' hf' => by
    refine ⟨by cases fty <;> exact hp, fun h => ?_⟩
    simp only [Allocate.Op.uses, Sel.Op.dest, List.append_nil, Option.toList_some,
      List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hf' _ h rfl
    · exact argReg_ne_gp 0 h.symm
  intro o ho
  unfold CallConv.callOps at ho
  split at ho
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ⟨⟨a, i⟩, hi, rfl⟩ | rfl | rfl
    · exact .mv (argReg_ne_gp i)
        (hargs a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi)))
    · exact hcall f hft
    · exact .mv hd (argReg_ne_gp 0)
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ((⟨⟨a, i⟩, hi, rfl⟩ | ⟨l, hl, rfl⟩) | ⟨i, -, rfl⟩) | rfl | rfl
    · exact .mv (hst i) (hargs a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi)))
    · exact .mv (hst _) (hft l hl)
    · exact .mv (argReg_ne_gp i) (hst i)
    · refine hcall _ fun l hl => ?_
      cases f with
      | tmp t =>
        simp only [Flat.Callee.map, Flat.Callee.temps, List.mem_singleton] at hl
        rw [hl]; exact hst _
      | fn g => cases hl
    · exact .mv hd (argReg_ne_gp 0)

theorem calleeReg_ne_gp {l : Nat} (h : l ∈ Loc.calleeRegs) : l ≠ Stk.gp := fun e => by
  subst e; revert h; decide

theorem restoreOps_plain (g : Sel.Graph) : ∀ o ∈ CallConv.restoreOps g, PlainO o := by
  intro o ho
  obtain ⟨⟨r, j⟩, hr, rfl⟩ := List.mem_map.1 ho
  have := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hr)
  exact .mv (calleeReg_ne_gp (List.mem_filter.1 this).1)
    (slot_ne_gp (g := g) (Nat.le_add_right _ _))

theorem entryOps_plain (g : Sel.Graph) : ∀ o ∈ CallConv.entryOps g, PlainO o := by
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨⟨r, j⟩, hr, rfl⟩ := List.mem_map.1 ho
    have := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hr)
    exact .mv (slot_ne_gp (g := g) (Nat.le_add_right _ _))
      (calleeReg_ne_gp (List.mem_filter.1 this).1)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ho
    have h3 : ∀ l ∈ Loc.callerRegs, l ≠ Stk.gp := by decide
    exact ⟨rfl, by simpa [Allocate.Op.uses, Sel.Op.dest] using
      (h3 l (List.mem_filter.1 hl).1).symm⟩

/-- An instruction puts no struct value in a location. -/
def PlainI (i : Sel.Instr) : Prop := ∀ o s, i = .op o s → Agg.plainOp o = true

theorem trNode_plain (g : Sel.Graph) (n : Nat) {i : Sel.Instr} (hp : PlainI i)
    (ha : ∀ l ∈ Allocate.Instr.temps i, l ≠ Stk.gp) :
    PlainS (CallConv.trNode g n i).1 ∧ ∀ j ∈ (CallConv.trNode g n i).2, PlainS j := by
  have hself : PlainS i := ⟨hp, fun h => ha _ h rfl⟩
  have hret : PlainS (.ret (some (Abi.argReg 0))) := ⟨nofun, by decide⟩
  cases i with
  | op o s =>
    cases o with
    | call d fty f args =>
      exact expand_plain _ s n (callOps_plain g (hp _ s rfl) (by
        simpa [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Instr.dest, Sel.Op.dest]
          using ha))
    | _ => exact ⟨hself, nofun⟩
  | ret t =>
    cases t with
    | none => exact layout_plain hself _ n (restoreOps_plain g)
    | some t =>
      refine layout_plain hret _ n fun o ho => ?_
      rcases List.mem_cons.1 ho with rfl | ho
      · exact .mv (argReg_ne_gp 0) (ha t (by simp [Allocate.Instr.temps, Allocate.Instr.uses]))
      · exact restoreOps_plain g o ho
  | exit t =>
    have hexit : PlainS (.exit (Abi.argReg 0)) := ⟨nofun, by decide⟩
    refine layout_plain hexit _ n fun o ho => ?_
    rw [List.mem_singleton.1 ho]
    exact .mv (argReg_ne_gp 0) (ha t (by simp [Allocate.Instr.temps, Allocate.Instr.uses]))
  | _ => exact ⟨hself, nofun⟩

theorem build_plain (g : Sel.Graph) (n : Nat) : ∀ (is : List Sel.Instr) (off : Nat),
    (∀ i ∈ is, PlainI i ∧ ∀ l ∈ Allocate.Instr.temps i, l ≠ Stk.gp) →
    ∀ i ∈ (CallConv.build g n is off).1 ++ (CallConv.build g n is off).2, PlainS i
  | [], _, _, _, h => by cases h
  | i :: is, off, h, j, hj => by
    have h1 := trNode_plain g (n + off) (h i (List.mem_cons_self ..)).1
      (h i (List.mem_cons_self ..)).2
    have ih := build_plain g n is (off + (CallConv.trNode g (n + off) i).2.length)
      fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [CallConv.build, List.mem_append, List.mem_cons] at hj ih
    rcases hj with (rfl | hj) | hj | hj
    · exact h1.1
    · exact ih _ (.inl hj)
    · exact h1.2 _ hj
    · exact ih _ (.inr hj)

theorem callConv_plain {g : Sel.Graph} (hok : CallConv.bodyOk g = true)
    (hp : ∀ i ∈ g.code, PlainI i) : ∀ i ∈ (CallConv.trBody g).code, PlainS i := by
  have hb := build_plain g g.code.size g.code.toList 0 fun i hi => by
    have hi := Array.mem_toList_iff.1 hi
    refine ⟨hp i hi, fun l hl => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Array.getElem_of_mem hi
    exact ne_gp (CallConv.allocatable_of hok
      (CallConv.mentions_temp (Array.getElem?_eq_getElem hn) hl))
  intro i hi
  unfold CallConv.trBody at hi
  dsimp only at hi
  split at hi
  · exact hb i (by simpa using hi)
  · rename_i ops hne
    have he := expand_plain (CallConv.entryOps g) g.entry
      (g.code.size + (CallConv.build g g.code.size g.code.toList 0).2.length + 1) (entryOps_plain g)
    simp only [List.mem_toArray, List.mem_append, List.mem_cons] at hi hb
    rcases hi with hi | rfl | hi
    · exact hb i hi
    · exact he.1
    · exact he.2 i hi

/-! ### Register allocation and selection -/

theorem rename_plain (φ : Nat → Nat) {i : Sel.Instr} (h : PlainI i) :
    PlainI (Allocate.Instr.rename φ i) := by
  cases i with
  | op o s =>
    intro o' s' e
    cases e
    have := h o s rfl
    cases o with
    | call d fty f args => cases fty <;> exact this
    | _ => exact this
  | _ => intro _ _ e; cases e

/-- Whether an instruction of a control-flow graph puts no struct value in
a temporary: it neither loads nor stores one, passes and returns none, and
passes at most as many arguments as there are registers. -/
def plainFlat : Flat.Instr → Bool
  | .load _ t _ | .store _ t _ _ => !Agg.isComposite t
  | .call _ (.function r ps _) _ _ =>
    !Agg.isComposite r && ps.all (!Agg.isComposite ·) && ps.length ≤ Abi.nArgRegs
  | .call .. => false
  | _ => true

theorem wrap_plain (X : Nat) (dm : safecc.C.DataModel) (k : safecc.C.IntKind) (d a : Nat) :
    (Select.wrap X dm k d a).all Agg.plainOp = true := by
  unfold Select.wrap
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem arithOk_plain (X : Nat) (dm : safecc.C.DataModel) (s d : Nat)
    (op : safecc.C.DataModel.ArithOp) (k : safecc.C.IntKind) (a b : Nat) :
    (Select.arithOk X dm s d op k a b).all Agg.plainOp = true := by
  cases op <;> simp only [Select.arithOk] <;> (repeat' split) <;> rfl

theorem selInstr_plain (X : Nat) (dm : safecc.C.DataModel) (tenv : safecc.C.TypeEnv) (s : Nat)
    {i : Flat.Instr} (h : plainFlat i = true) :
    (Select.selInstr X dm tenv s i).all Agg.plainOp = true := by
  cases i with
  | load => simpa [Select.selInstr, Agg.plainOp, plainFlat] using h
  | store => simpa [Select.selInstr, Agg.plainOp, plainFlat] using h
  | call d fty f args =>
    cases fty <;> simpa [Select.selInstr, Agg.plainOp, plainFlat] using h
  | unop d op k a =>
    cases op
    · simp only [Select.selInstr, List.all_append, wrap_plain, Bool.and_true]; rfl
    · simp only [Select.selInstr]
      split
      · rfl
      · simp only [List.all_cons, wrap_plain, Bool.and_true]; rfl
  | cast d t a =>
    simp only [Select.selInstr]
    split
    · rfl
    · simp only [List.all_cons, wrap_plain, Bool.and_true]; rfl
    · rfl
    · rfl
  | binop d op k a b =>
    simp only [Select.selInstr, List.all_cons]
    split
    · simp only [wrap_plain, Bool.and_true]; rfl
    · rfl
  | cmp d op k a b => cases op <;> rfl
  | ptrCmp d op a b => cases op <;> rfl
  | assignOp d lk op ck post a o b =>
    simp only [Select.selInstr, List.all_append, List.all_cons, wrap_plain]
    split <;> simp [wrap_plain, Agg.plainOp, Agg.isComposite]
  | vstore d t a b =>
    simp only [Select.selInstr]
    split
    · simp only [List.all_cons, wrap_plain, Bool.and_true]; rfl
    · rfl
  | norm d t a =>
    simp only [Select.selInstr]
    split
    · exact wrap_plain ..
    · rfl
  | arithOk d op k a b => exact arithOk_plain ..
  | _ => rfl

theorem expand_plainI : ∀ (ops : List Op) (s n : Nat), ops.all Agg.plainOp = true →
    PlainI (Select.expand ops s n).1 ∧ ∀ i ∈ (Select.expand ops s n).2, PlainI i
  | [], _, _, _ => ⟨nofun, nofun⟩
  | [o], s, _, h => ⟨fun _ _ e => by cases e; simpa using h, nofun⟩
  | o :: o2 :: os, s, n, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := expand_plainI (o2 :: os) s (n + 1) h.2
    refine ⟨fun _ _ e => by cases e; exact h.1, fun i hi => ?_⟩
    simp only [Select.expand, List.mem_cons] at hi ih
    rcases hi with rfl | hi
    · exact ih.1
    · exact ih.2 i hi

theorem selBuild_plain (X : Nat) (dm : safecc.C.DataModel) (tenv : safecc.C.TypeEnv) (s n : Nat) :
    ∀ (is : List Cfg.Instr) (off : Nat),
    (∀ i ∈ is, ∀ j m, i = .op j m → plainFlat j = true) →
    ∀ i ∈ (Select.build X dm tenv s n is off).1 ++ (Select.build X dm tenv s n is off).2, PlainI i
  | [], _, _, _, h => by cases h
  | i :: is, off, h, j, hj => by
    have h1 : PlainI (Select.selNode X dm tenv s (n + off) i).1 ∧
        ∀ j ∈ (Select.selNode X dm tenv s (n + off) i).2, PlainI j := by
      have h := h i (List.mem_cons_self ..)
      cases i with
      | op j m => exact expand_plainI _ m _ (selInstr_plain X dm tenv s (h j m rfl))
      | _ => exact ⟨nofun, nofun⟩
    have ih := selBuild_plain X dm tenv s n is
      (off + (Select.selNode X dm tenv s (n + off) i).2.length)
      fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [Select.build, List.mem_append, List.mem_cons] at hj ih
    rcases hj with (rfl | hj) | hj | hj
    · exact h1.1
    · exact ih _ (.inl hj)
    · exact h1.2 _ hj
    · exact ih _ (.inr hj)

theorem simp_plain (X : Nat) (F : Simplify.Facts) {o : Op} (h : Agg.plainOp o = true) :
    Agg.plainOp (Simplify.simp X F o) = true := by
  have hl : ∀ d n o', Agg.plainOp o' = true → Agg.plainOp (Simplify.liOr X d n o') = true := by
    intro d n o' h; unfold Simplify.liOr; split
    · rfl
    · exact h
  have hc : ∀ o' d a n, Agg.plainOp (Simplify.aluC X F o' d a n) = true := by
    intro o' d a n
    unfold Simplify.aluC
    split
    · exact hl _ _ _ rfl
    · cases o' <;> simp only <;> (try split) <;> rfl
  by_cases hcall : ∃ d fty f args, o = .call d fty f args
  · obtain ⟨d, fty, f, args, rfl⟩ := hcall
    cases fty <;> exact h
  cases o
  all_goals simp only [Simplify.simp]
  all_goals repeat' split
  all_goals first
    | exact h
    | rfl
    | exact hc ..
    | exact hl _ _ _ rfl
    | exact (hcall ⟨_, _, _, _, rfl⟩).elim
    | (simpa [Agg.plainOp] using h)

theorem simpI_plain (X : Nat) (F : Simplify.Facts) {i : Sel.Instr} (h : PlainI i) :
    PlainI (Simplify.simpI X F i) := by
  cases i with
  | op o s => intro o' s' e; cases e; exact simp_plain X F (h o s rfl)
  | _ => exact nofun

/-- Pass 4b puts no struct value in a temporary if there was none. -/
theorem simplify_plain (X : Nat) (dm : safecc.C.DataModel) (g : Sel.Graph) (h : ∀ i ∈ g.code, PlainI i) :
    ∀ i ∈ (Simplify.trBody X dm g).code, PlainI i := by
  have h1 : ∀ i ∈ Simplify.simpCode X g.code (Simplify.checkedFacts X dm g), PlainI i := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Array.mem_mapIdx.1 hi
    exact simpI_plain X _ (h _ (Array.getElem_mem hn))
  unfold Simplify.trBody Simplify.dropDead
  dsimp only
  split
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Array.mem_map.1 hi
    unfold Simplify.drop
    split
    · cases j with
      | op => exact nofun
      | _ => exact h1 _ hj
    · exact h1 _ hj
  · exact h1

/-- Pass 4c neither. -/
theorem coalesce_plain (g : Sel.Graph) (h : ∀ i ∈ g.code, PlainI i) :
    ∀ i ∈ (Coalesce.trBody g).code, PlainI i := by
  unfold Coalesce.trBody
  dsimp only
  split
  · intro i hi
    obtain ⟨n, hn, rfl⟩ := Array.mem_mapIdx.1 hi
    have hj := h _ (Array.getElem_mem hn)
    generalize g.code[n] = j at hj ⊢
    cases j with
    | op o s =>
      simp only [Coalesce.trInstr]
      split
      · exact nofun
      split
      · intro o' s' e
        cases e
        have := hj o s rfl
        cases o with
        | call d fty f args => cases fty <;> exact this
        | _ => exact this
      · exact hj
    | _ => exact hj
  · exact h

/-! ## The theorem -/

/-- Whether a function of a program of control-flow graphs puts no struct
or union value in a temporary, and takes and returns none. -/
def plainCfg (f : Cfg.FunDef) : Bool :=
  !Agg.isComposite f.ret && f.params.all (!Agg.isComposite ·.2) && f.body.code.all fun
    | .op i _ => plainFlat i
    | _ => true

/-- **A program without struct values in temporaries always passes** the
second part of pass 8: where the back end takes a program of control-flow
graphs through the passes before, `Agg.trProg` translates it, whatever
paths leave its variables unassigned. -/
theorem agg_total {t : safecc.Target} {cp : Cfg.Program} {ap : Sel.Program} {kp : Stk.Program}
    (hp : ∀ f ∈ cp.funs, plainCfg f = true) (habi : Back.toAbi t cp = .ok ap)
    (hstk : Stack.trProg t ap = .ok kp) : ∃ gp, Agg.trProg t kp = .ok gp := by
  -- the functions pass 6 makes
  have hap : ∀ f ∈ ap.funs, Agg.isComposite f.ret = false ∧
      f.params.all (!Agg.isComposite ·.2) = true ∧ ∀ i ∈ f.body.code, PlainS i := by
    unfold Back.toAbi Back.toLoc at habi
    cases hloc : Allocate.trProg (Back.toSel t cp) with
    | error e => rw [hloc] at habi; cases habi
    | ok lp =>
      rw [hloc] at habi
      obtain ⟨rfl, hok⟩ := CallConvProof.trProg_ok habi
      unfold Allocate.trProg at hloc
      split at hloc <;> cases hloc
      intro f hf
      simp only [Kit.mapProg, Back.toSel, Coalesce.trProg, Simplify.trProg, SelStart.trProg_eq, List.map_map, List.mem_map] at hf hok
      obtain ⟨f0, hf0, rfl⟩ := hf
      have h0 := hp f0 hf0
      simp only [plainCfg, Bool.and_eq_true, Bool.not_eq_true'] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      refine ⟨h1, h2, callConv_plain (hok _ ⟨f0, hf0, rfl⟩) fun i hi => ?_⟩
      simp only [Function.comp_apply, Kit.mapFun, Allocate.trBody, Allocate.rename,
        Array.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      refine rename_plain _ (coalesce_plain _ (simplify_plain _ _ _ (fun j hj => selBuild_plain _ _ _ _ _ f0.body.code.toList 0 ?_ j
        (by simpa [Select.trBody] using hj))) j hj)
      intro k hk j m e
      subst e
      obtain ⟨n, hn, e⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hk)
      have := Array.all_eq_true.1 h3 n hn
      rw [e] at this
      exact this
  unfold Stack.trProg at hstk
  dsimp only at hstk
  split at hstk
  · cases hstk
  rename_i hfind
  cases hstk
  have hok : ∀ f ∈ ap.funs, ∀ Z, Agg.plain (Stack.trFun (Stack.sizeOf t ap.composites) f) = true ∧
      Agg.check (Stack.sizeOf t ap.composites) .word Z (Stack.trFun (Stack.sizeOf t ap.composites) f)
        (Agg.kinds (Stack.sizeOf t ap.composites) .word
          (Stack.trFun (Stack.sizeOf t ap.composites) f)) = true := fun f hf Z => by
    obtain ⟨h1, h2, h3⟩ := hap f hf
    have := List.find?_eq_none.1 hfind f hf
    exact check_stack _ Z (by simpa using this) h1 h2 h3
  have hdk : Agg.dkOf { ap with funs := ap.funs.map (Stack.trFun (Stack.sizeOf t ap.composites)) }
      = .word := by
    unfold Agg.dkOf
    have : (ap.funs.map (Stack.trFun (Stack.sizeOf t ap.composites))).all Agg.plain = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]
      exact fun f hf => (hok f hf 0).1
    simp [this]
  unfold Agg.trProg
  dsimp only
  rw [hdk]
  split
  · rename_i f hf
    exfalso
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 h1
    have hm : Agg.mainOk ap.main (Stack.trFun (Stack.sizeOf t ap.composites) f0) = true := by
      unfold Agg.mainOk
      rw [show (Stack.trFun (Stack.sizeOf t ap.composites) f0).ret = f0.ret from rfl,
        (hap f0 hf0).1]
      simp
    rw [hm, (hok f0 hf0 _).2] at h2
    cases h2
  · exact ⟨_, rfl⟩

end safecc.Compiler.AggProof
