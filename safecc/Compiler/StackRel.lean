-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackLay
import safecc.Compiler.RawFrame

/-!
# Pass 8: activations and their blocks

The pieces of the matching relation of pass 8 that concern one activation:
well-formed layouts (`LW`: offsets within the depth), the blocks of an
activation's objects (`frameBlocks`: its parameters, then its open blocks),
closing blocks (`closeScopes_good`), and the actions whose result does not
depend on the slots: finding a function, returning, and the operations.
-/

namespace safecc.Compiler.StackProof

open safecc.C (Ident CType Ctx Slot Placement AllocId Fun)
open Sel (Op Instr Graph)
open Stack (Lay)

variable (sz : CType → Nat)

/-! ## Well-formed layouts -/

/-- The open blocks of a layout at depth `d`, innermost first: each within
the depth, with the variables outside it at offsets within the depth
below it. -/
def SW : List (Nat × List (Ident × Nat)) → Nat → Prop
  | [], _ => True
  | (n, env) :: sc, d => n ≤ d ∧ (∀ e ∈ env, e.2 ≤ d - n) ∧ SW sc (d - n)

/-- A layout whose variables lie within its depth. -/
def LW (L : Lay) : Prop := (∀ e ∈ L.env, e.2 ≤ L.depth) ∧ SW L.scopes L.depth

theorem place_le (decls : List (Ident × CType)) :
    ∀ (env : List (Ident × Nat)) (d : Nat), (∀ e ∈ env, e.2 ≤ d) →
      d ≤ (Stack.place sz decls env d).2 ∧
        ∀ e ∈ (Stack.place sz decls env d).1, e.2 ≤ (Stack.place sz decls env d).2 := by
  induction decls with
  | nil => intro env d h; exact ⟨Nat.le_refl _, h⟩
  | cons dc ds ih =>
    intro env d h
    obtain ⟨x, t⟩ := dc
    obtain ⟨i1, i2⟩ := ih ((x, d + Stack.room (sz t)) :: env) (d + Stack.room (sz t)) (by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.le_refl _
      · exact Nat.le_trans (h e he) (Nat.le_add_right _ _))
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) i1, i2⟩

theorem entry_wf (ps : List (Ident × CType)) : LW (Stack.entryLay sz ps) :=
  ⟨(place_le sz ps [] 0 (fun _ h => nomatch h)).2, trivial⟩

theorem enter_wf {L : Lay} (h : LW L) (decls : List (Ident × CType)) :
    LW (L.enter sz decls) ∧ L.depth ≤ (L.enter sz decls).depth := by
  obtain ⟨i1, i2⟩ := place_le sz decls L.env L.depth h.1
  refine ⟨⟨i2, ?_, ?_, ?_⟩, i1⟩
  · exact Nat.sub_le _ _
  · intro e he
    have := h.1 e he
    show e.2 ≤ (Stack.place sz decls L.env L.depth).2 -
      ((Stack.place sz decls L.env L.depth).2 - L.depth)
    omega
  · have : (Stack.place sz decls L.env L.depth).2 -
        ((Stack.place sz decls L.env L.depth).2 - L.depth) = L.depth := by omega
    show SW L.scopes ((Stack.place sz decls L.env L.depth).2 -
      ((Stack.place sz decls L.env L.depth).2 - L.depth))
    rw [this]
    exact h.2

theorem pop_wf : ∀ (k : Nat) (L L' : Lay), LW L → L.pop k = some L' →
    LW L' ∧ L'.depth ≤ L.depth
  | 0, L, L', h, e => by cases e; exact ⟨h, Nat.le_refl _⟩
  | _ + 1, ⟨_, [], _⟩, _, _, e => by cases e
  | k + 1, ⟨_, (n, env') :: sc, d⟩, L', h, e => by
    obtain ⟨-, h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := pop_wf k ⟨env', sc, d - n⟩ L' ⟨h2, h3⟩ e
    exact ⟨i1, Nat.le_trans i2 (Nat.sub_le _ _)⟩

theorem pop_all : ∀ (sc : List (Nat × List (Ident × Nat))) (env : List (Ident × Nat)) (d : Nat),
    ∃ L', (Lay.mk env sc d).pop sc.length = some L' ∧ L'.scopes = []
  | [], _, _ => ⟨_, rfl, rfl⟩
  | (n, env') :: sc, _, d => pop_all sc env' (d - n)

theorem pop_none : ∀ (k : Nat) (L : Lay), L.pop k = none → L.scopes.length < k
  | 0, L, e => by cases e
  | _ + 1, ⟨_, [], _⟩, _ => Nat.succ_pos _
  | k + 1, ⟨_, (n, env') :: sc, d⟩, e => by
    have := pop_none k ⟨env', sc, d - n⟩ e
    simp only [List.length_cons] at this ⊢
    omega

/-! ## The blocks of an activation -/

/-- The blocks of an activation with frame base `E` and parameters `P`: the
parameters, then its open blocks, outermost first. `sc` are its scopes and
`lsc` those of its layout, of depth `d`. -/
def frameBlocks (E : Nat) (P : List AllocId) :
    List Raw.Scope → List (Nat × List (Ident × Nat)) → Nat → List Blk
  | (ids, _) :: sc, (n, _) :: lsc, d => frameBlocks E P sc lsc (d - n) ++ [⟨ids, E - d, E - (d - n)⟩]
  | _, _, d => [⟨P, E - d, E⟩]

theorem frameBlocks_last (E : Nat) (P : List AllocId) :
    ∀ (sc : List Raw.Scope) (lsc : List (Nat × List (Ident × Nat))) (d : Nat),
      ∃ bs b, frameBlocks E P sc lsc d = bs ++ [b] ∧ b.lo = E - d
  | (_, _) :: _, (_, _) :: _, _ => ⟨_, _, rfl, rfl⟩
  | [], _, _ => ⟨[], _, rfl, rfl⟩
  | _ :: _, [], _ => ⟨[], _, rfl, rfl⟩

/-- The stack pointer of the blocks of a running activation is its frame
base minus its depth. -/
theorem top_frame (q E : Nat) (P : List AllocId) (bs : List Blk) (sc : List Raw.Scope)
    (lsc : List (Nat × List (Ident × Nat))) (d : Nat) :
    topOf q (bs ++ frameBlocks E P sc lsc d) = E - d := by
  obtain ⟨bs', b, e1, e2⟩ := frameBlocks_last E P sc lsc d
  rw [e1, ← List.append_assoc, topOf_append, e2]

/-! ## The invariant under changes of memory -/

theorem Good.of_slots {top : Nat} {S0 : List Slot} {M M' : Raw.Mem} {bs : List Blk}
    (h : Good top S0 M bs) (e : M'.slots = M.slots) (e' : M'.autoHi = M.autoHi) :
    Good top S0 M' bs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨by rw [e]; exact h1, h2, by rw [e]; exact h3, by rw [e]; exact h4,
    by rw [e]; exact h5, h6, h7, by rw [e]; exact h8, by rw [e']; exact h9⟩

theorem Good.of_only {top : Nat} {S0 : List Slot} {M M' : Raw.Mem} {bs : List Blk}
    (h : Good top S0 M bs) (e : M' = withSP M' M.slots M.place M.autoLo M.autoHi M.funs) :
    Good top S0 M' bs :=
  h.of_slots (by rw [e]) (by rw [e])

/-- Every access the raw machine allows is allowed by the stack-pointer
machine: a live allocation of start-up is one of its slots, and every other
lies in a block, between the stack pointer and start-up's (§6.2.4p2). -/
theorem good_wider {top : Nat} {S0 : List Slot} {M : Raw.Mem} {bs : List Blk}
    (h : Good top S0 M bs) : Wider M S0 (Placement.sp top M.slots) (Placement.sp top S0) := by
  intro a n hc
  rcases (Raw.Mem.canAccess_iff M a n).1 hc with ⟨hlt, -⟩ | ⟨i, s, e', hf, hl, h1, h2⟩
  · rw [h.auto] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  rcases Nat.lt_or_ge i S0.length with hlt | hge
  · rw [h.pre i hlt] at e'
    exact (Raw.Mem.canAccess_iff _ a n).2 (.inr ⟨i, s, e', hf, hl, h1, h2⟩)
  · obtain ⟨b, hb, hib⟩ := h.only i s hge e' hl
    obtain ⟨-, s', e2, -, f1, f2⟩ := h.mem b hb i hib
    rw [e'] at e2
    cases e2
    have f3 := h.fit b hb i hib s e'
    obtain ⟨c1, c2⟩ := (chain_le h.chain).2 b hb
    rw [good_sp h]
    simp only [Raw.Mem.canAccess, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inl ⟨⟨by omega, by omega⟩, by omega⟩

/-- An empty block at the stack pointer. -/
theorem good_push {top : Nat} {S0 : List Slot} {M : Raw.Mem} {bs : List Blk}
    (h : Good top S0 M bs) :
    Good top S0 M (bs ++ [⟨[], topOf (Placement.sp top S0) bs, topOf (Placement.sp top S0) bs⟩]) := by
  have hmod : topOf (Placement.sp top S0) bs % 16 = 0 := by
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
    · exact h.start
    · rw [List.concat_eq_append, topOf_append]; exact h.align b (by simp)
  refine ⟨h.pre, chain_append.2 ⟨h.chain, rfl, Nat.le_refl _⟩, ?_, ?_, ?_, ?_, h.start, ?_,
    h.auto⟩
  · intro b hb x hx
    rcases List.mem_append.1 hb with hb | hb
    · exact h.mem b hb x hx
    · simp only [List.mem_singleton] at hb; subst hb; cases hx
  · intro b hb hlt
    rcases List.mem_append.1 hb with hb | hb
    · exact h.low b hb hlt
    · simp only [List.mem_singleton] at hb; subst hb; exact absurd hlt (Nat.lt_irrefl _)
  · intro x s h1 h2 h3
    obtain ⟨b, hb, hx⟩ := h.only x s h1 h2 h3
    exact ⟨b, List.mem_append_left _ hb, hx⟩
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h.align b hb
    · simp only [List.mem_singleton] at hb; subst hb; exact hmod
  · intro b hb x hx
    rcases List.mem_append.1 hb with hb | hb
    · exact h.fit b hb x hx
    · simp only [List.mem_singleton] at hb; subst hb; cases hx

theorem only_trans {M M1 M2 : Raw.Mem} (h1 : Only M M1) (h2 : Only M1 M2) : Only M M2 := by
  have e1 : M1.place = M.place := by rw [h1]
  have e2 : M1.autoLo = M.autoLo := by rw [h1]
  have e3 : M1.autoHi = M.autoHi := by rw [h1]
  show M2 = withSP M M2.slots M.place M.autoLo M.autoHi
  rw [← e1, ← e2, ← e3]
  exact h2.trans (by rw [h1])

theorem kills_only (ids : List AllocId) (M : Raw.Mem) : Only M (ids.foldl Raw.Mem.kill M) := by
  rw [kills_other ids M]

/-! ## Closing blocks -/

theorem closeScopes_short {k : Nat} {env : Raw.Env} {sc : List Raw.Scope} {M M' : Raw.Mem}
    {r : Raw.Env × List Raw.Scope} (h : Raw.closeScopes k env sc M = .ok (r, M')) :
    k ≤ sc.length := by
  induction k generalizing env sc M with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases sc with
    | nil => cases h
    | cons s sc =>
      obtain ⟨ids, env'⟩ := s
      obtain ⟨u, M1, -, h2⟩ := rbind_ok h
      have := ih h2
      simp only [List.length_cons]
      omega

/-- Closing `k` blocks removes their blocks of objects: the stack pointer
goes back up to the depth of the layout with `k` blocks fewer. -/
theorem closeScopes_good {top : Nat} {S0 : List Slot} {E : Nat} {P : List AllocId}
    (bsF : List Blk) :
    ∀ (k : Nat) (L L' : Lay) (env : Raw.Env) (sc : List Raw.Scope) (M M' : Raw.Mem)
      (r : Raw.Env × List Raw.Scope),
      L.pop k = some L' → env = emap E L.env →
      sc.map (·.2) = L.scopes.map (fun s => emap E s.2) →
      Good top S0 M (bsF ++ frameBlocks E P sc L.scopes L.depth) →
      Raw.closeScopes k env sc M = .ok (r, M') →
      r.1 = emap E L'.env ∧ r.2.map (·.2) = L'.scopes.map (fun s => emap E s.2) ∧
        Good top S0 M' (bsF ++ frameBlocks E P r.2 L'.scopes L'.depth) ∧ Only M M'
  | 0, L, L', env, sc, M, M', r, hp, he, hs, hg, hx => by
    cases hp
    obtain ⟨e1, e2⟩ := rpure_ok hx
    subst e1 e2
    exact ⟨he, hs, hg, rfl⟩
  | k + 1, ⟨envL, [], d⟩, L', env, sc, M, M', r, hp, he, hs, hg, hx => by cases hp
  | k + 1, ⟨envL, (n, envO) :: lsc, d⟩, L', env, sc, M, M', r, hp, he, hs, hg, hx => by
    cases sc with
    | nil => cases hs
    | cons s sc =>
      obtain ⟨ids, envS⟩ := s
      simp only [List.map_cons, List.cons.injEq] at hs
      obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨u, M1, h1, h2⟩ := rbind_ok hx
      clear hx
      have eM1 : M1 = ids.foldl Raw.Mem.kill M := by cases h1; rfl
      subst eM1
      have hg' : Good top S0 (ids.foldl Raw.Mem.kill M)
          (bsF ++ frameBlocks E P sc lsc (d - n)) := by
        have := kill_good (bs := bsF ++ frameBlocks E P sc lsc (d - n))
          (b := ⟨ids, E - d, E - (d - n)⟩) (by
            rw [List.append_assoc]; exact hg)
        exact this
      obtain ⟨i1, i2, i3, i4⟩ := closeScopes_good bsF k ⟨envO, lsc, d - n⟩ L' envS sc _ M' r
        hp hs1 hs2 hg' h2
      refine ⟨i1, i2, i3, ?_⟩
      rw [kills_other ids M] at i4
      exact i4

/-! ## Functions -/

/-- The context of the translated program. -/
def tctx (ctx : Ctx Graph) : Ctx Stk.Graph :=
  { ctx with funcs := ctx.funcs.map fun e => (e.1, Stack.trFun sz e.2) }

theorem find?_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (List.mem_cons_self ..)]
    split
    · rfl
    · exact find?_congr fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `Raw.lookupFun` when the search succeeds (§6.5.2.2p1) and the frame
fits. -/
theorem lookupFun_of {B : Type} (ctx : Ctx B) (a : Nat) (M : Raw.Mem) (id : AllocId)
    (f : safecc.C.Fun B)
    (h : ctx.funcs.find? (fun x => (M.slots[x.1]?.map (·.base)) == some a) = some (id, f))
    (hc : Raw.FrameFits ctx f M) :
    Raw.lookupFun ctx a M = .ok (f, Raw.framed ctx f M) :=
  Raw.lookupFun_of h hc

/-- The function at an address is found from the start-up allocations
alone; its call takes the same frame. -/
theorem lookupFun_sim {ctx : Ctx Graph} {top : Nat} {S0 : List Slot} {M M1 : Raw.Mem}
    {bs : List Blk} {a : Nat} {f : Sel.FunDef} (P : Placement) (lo hi : Nat) (hg : Good top S0 M bs)
    (hf : ∀ e ∈ ctx.funcs, e.1 < S0.length) (h : Raw.lookupFun ctx a M = .ok (f, M1)) :
    M1 = Raw.framed ctx f M ∧ (∃ e ∈ ctx.funcs, e.2 = f ∧ (S0[e.1]?).map (·.base) = some a) ∧
      Raw.lookupFun (tctx sz ctx) a (withSP M S0 P lo hi) =
        .ok (Stack.trFun sz f, withSP M1 S0 P lo hi) := by
  obtain ⟨id, hl, hc, rfl⟩ := Raw.lookupFun_ok h
  have same : ∀ e ∈ ctx.funcs, M.slots[e.1]? = S0[e.1]? := fun e he => hg.pre e.1 (hf e he)
  have hmem := List.mem_of_find?_eq_some hl
  have hp := List.find?_some hl
  simp only [beq_iff_eq] at hp
  refine ⟨rfl, ⟨_, hmem, rfl, by rw [← same _ hmem]; exact hp⟩, ?_⟩
  refine Raw.lookupFun_of (id := id) ?_ hc
  simp only [tctx, List.find?_map]
  rw [find?_congr (q := fun x => Option.map (fun (s : Slot) => s.base) M.slots[x.1]? == some a)
    (fun x hx => by simp only [Function.comp_apply, same x hx]), hl]
  rfl

/-- The frame count is no part of `Good`. -/
theorem good_frames {top : Nat} {S0 : List Slot} {M : Raw.Mem} {bs : List Blk}
    (h : Good top S0 M bs) (n : Nat) : Good top S0 { M with frames := n } bs :=
  ⟨h.pre, h.chain, h.mem, h.low, h.only, h.align, h.start, h.fit, h.auto⟩

/-- Ending lifetimes leaves the frame count alone. -/
theorem kills_unframed {B : Type} (ctx : Ctx B) (f : safecc.C.Fun B) (ids : List AllocId)
    (M : Raw.Mem) :
    ids.foldl Raw.Mem.kill (Raw.unframed ctx f M) = Raw.unframed ctx f (ids.foldl Raw.Mem.kill M) := by
  induction ids generalizing M with
  | nil => rfl
  | cons i ids ih => exact ih (Raw.Mem.kill M i)

/-- The value a function returns (`Raw.leaveFun`). -/
def retv {B : Type} (ctx : Ctx B) (fd : Fun B) : Option Raw.Val → Raw.Val
  | some (.int n) =>
    match fd.ret with
    | .int k => .int (Sel.ofInt (Raw.xlen ctx) (ctx.dm.convert k n))
    | _ => .int (Sel.ofInt (Raw.xlen ctx) n)
  | some v => v
  | none =>
    if fd.ret == .void then .undef
    else if fd.name == ctx.mainName then .int 0
    else .undef

/-- The last step of `Raw.leaveFun`: the value, unless it is a struct
value for an integer or pointer return type (§6.8.6.4p3). -/
def retA {B : Type} (ctx : Ctx B) (fd : Fun B) (t : Option Raw.Val) : Raw.Act Raw.Val :=
  match t with
  | some (.agg bs) =>
    if Raw.scalarRet fd.ret then Raw.stuck "raw: a struct value returned for a scalar type"
    else pure (.agg bs)
  | _ => pure (retv ctx fd t)

theorem retA_pure {B : Type} {ctx : Ctx B} {fd : Fun B} {t : Option Raw.Val}
    (hok : ∀ bs, t = some (.agg bs) → Raw.scalarRet fd.ret = false) :
    retA ctx fd t = pure (retv ctx fd t) := by
  unfold retA
  split
  · rename_i bs
    simp only [hok bs rfl, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl

theorem retA_ok {B : Type} {ctx : Ctx B} {fd : Fun B} {t : Option Raw.Val} {M M' : Raw.Mem}
    {v : Raw.Val} (h : retA ctx fd t M = .ok (v, M')) :
    ∀ bs, t = some (.agg bs) → Raw.scalarRet fd.ret = false := by
  intro bs ht
  subst ht
  cases hs : Raw.scalarRet fd.ret
  · rfl
  · simp only [retA, hs, ↓reduceIte] at h
    cases h

theorem leaveFun_eq {B : Type} (ctx : Ctx B) (fd : Fun B) (ids : List AllocId)
    (t : Option Raw.Val) :
    Raw.leaveFun ctx fd ids t =
      (Raw.popFrame ctx fd >>= fun _ => Raw.killAll ids >>= fun _ => retA ctx fd t) := by
  unfold Raw.leaveFun
  congr 1
  funext _
  congr 1
  funext u
  cases t with
  | none =>
    show _ = pure (retv ctx fd none)
    simp only [retv]
    split
    · rfl
    · split <;> rfl
  | some w =>
    cases w with
    | int n =>
      show _ = pure (retv ctx fd (some (.int n)))
      simp only [retv]
      generalize fd.ret = rt
      cases rt <;> rfl
    | agg => rfl
    | undef => rfl

/-- Returning: the value does not depend on the memory, the frame given
back is the same, and the translation ends no lifetime. -/
theorem leaveFun_sim {ctx : Ctx Graph} {fd : Sel.FunDef} {ids : List AllocId}
    {t : Option Raw.Val} {M M1 : Raw.Mem} {v : Raw.Val}
    (h : Raw.leaveFun ctx fd ids t M = .ok (v, M1)) :
    M1 = ids.foldl Raw.Mem.kill (Raw.unframed ctx fd M) ∧
      ∀ N, Raw.leaveFun (tctx sz ctx) (Stack.trFun sz fd) [] t N =
        .ok (v, Raw.unframed ctx fd N) := by
  rw [leaveFun_eq] at h
  obtain ⟨u, M2, h1, h2⟩ := rbind_ok h
  rw [Raw.popFrame_eq] at h1
  cases h1
  obtain ⟨u', M3, h3, h4⟩ := rbind_ok h2
  have eM3 : M3 = ids.foldl Raw.Mem.kill (Raw.unframed ctx fd M) := by cases h3; rfl
  subst eM3
  have hok := retA_ok h4
  rw [retA_pure hok] at h4
  obtain ⟨e1, e2⟩ := rpure_ok h4
  subst e1 e2
  exact ⟨rfl, fun N => by
    rw [leaveFun_eq, retA_pure (ctx := tctx sz ctx) (fd := Stack.trFun sz fd) hok]; rfl⟩

/-! ## Operations -/

/-- Only `la` looks at the variables in scope. -/
theorem eval_env {B : Type} (ctx : Ctx B) (env : Raw.Env) (r : Raw.Regs) (o : Op)
    (h : ∀ d x, o = .la d x → env.lookup x = none) :
    Raw.Op.eval ctx env r o = Raw.Op.eval ctx [] r o := by
  cases o with
  | la d x =>
    simp only [Raw.Op.eval, Raw.lookupVar, h d x rfl, List.lookup]
  | _ => rfl

/-- An operation reads only its operands. -/
theorem eval_regs {B : Type} (ctx : Ctx B) (env : Raw.Env) {r r' : Raw.Regs} (o : Op)
    (h : ∀ t ∈ Allocate.Op.uses o, r' t = r t) :
    Raw.Op.eval ctx env r' o = Raw.Op.eval ctx env r o := by
  cases o <;> simp only [Allocate.Op.uses, List.mem_cons, or_false,
    forall_eq_or_imp, forall_eq, List.not_mem_nil, false_imp_iff, implies_true] at h <;>
    simp only [Raw.Op.eval, h]

end safecc.Compiler.StackProof
