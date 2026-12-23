-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.StackRel
import safecc.Compiler.SelArith

/-!
# Pass 8: the matching relation and the steps of a running activation

The relation between the raw machine under the stack oracle and the
stack-pointer machine (`safecc.Compiler.Stk`) running the translated
program:

* registers are equal except the stack pointer `sp`, which holds the
  activation's frame base minus the depth of its layout (`RG`);
* an activation runs the translated function at the same node, with the
  same slots, and its variables lie at its frame base minus their offsets
  in the layout of the node (`AR`);
* the frame base of each activation is the low end of the blocks of the
  activations below it (`FR`), and the live allocations after start-up's
  lie in the blocks of all activations (`Good`);
* the memories are equal except the slots: the stack-pointer machine keeps
  start-up's (`withSP`).

Then each step of a running activation is matched by one step of the
stack-pointer machine.
-/

namespace safecc.Compiler.StackProof

open safecc.C (Ident CType Ctx Slot Placement AllocId Fun)
open Sel (Op Instr Graph)
open Stack (Lay)

variable (sz : CType → Nat)

/-! ## The relation -/

/-- Registers: equal except `sp`, which holds `p`. -/
def RG (R R' : Raw.Regs) (p : Nat) : Prop := (∀ l, l ≠ Stk.sp → R' l = R l) ∧ R' Stk.sp = .int p

/-- An activation with frame base `E` at a node with layout `L`, and its
translation. -/
structure AR (E : Nat) (a : Raw.Activation) (A : Stk.Activation) (L : Lay) : Prop where
  fd : A.fd = Stack.trFun sz a.fd
  ok : Stack.funOk sz a.fd = true
  pc : A.pc = a.pc
  lay : (Stack.layouts sz a.fd.body a.fd.params)[a.pc]?.join = some L
  slots : A.slots = a.slots
  env : a.env = emap E L.env
  scopes : a.scopes.map (·.2) = L.scopes.map (fun s => emap E s.2)
  depth : L.depth ≤ E
  wf : LW L

/-- The stacks of activations, with the blocks of their objects: each
activation's frame base is the low end of the blocks below it. -/
inductive FR (q : Nat) : List Blk → List Raw.Activation → List Stk.Activation → Prop
  | nil : FR q [] [] []
  | cons {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
      {a : Raw.Activation} {A : Stk.Activation} {L : Lay} {E : Nat} :
      FR q bs stk STK → topOf q bs = E → AR sz E a A L →
      FR q (bs ++ frameBlocks E a.params a.scopes L.scopes L.depth) (a :: stk) (A :: STK)

/-- Machine states, with the blocks of their objects. -/
inductive SS (q : Nat) : Raw.State → Stk.State → List Blk → Prop
  | run {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
      {a : Raw.Activation} {A : Stk.Activation} {L : Lay} {E : Nat} {R R' : Raw.Regs} :
      FR sz q bs stk STK → topOf q bs = E → AR sz E a A L → RG R R' (E - L.depth) →
      SS q (.run a R stk) (.run A R' STK) (bs ++ frameBlocks E a.params a.scopes L.scopes L.depth)
  | call {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
      {fty : CType} {fv : Raw.Val} {R R' : Raw.Regs} :
      FR sz q bs stk STK → RG R R' (topOf q bs) →
      SS q (.call fty fv R stk) (.call fty fv R' STK) bs
  | ret {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
      {R R' : Raw.Regs} :
      FR sz q bs stk STK → RG R R' (topOf q bs) → SS q (.ret R stk) (.ret R' STK) bs
  /-- The program has ended inside a call: the frames in progress are
  abandoned. -/
  | halt {bs : List Blk} {R R' : Raw.Regs} {p : Nat} :
      RG R R' p → SS q (.ret R []) (.ret R' []) bs

/-! ## Registers -/

theorem view_rg {R R' : Raw.Regs} {p : Nat} (h : RG R R' p) (sl : Raw.Regs) {t : Nat}
    (ht : t ≠ Stk.sp) : Raw.view R' sl t = Raw.view R sl t := by
  unfold Raw.view
  split
  · exact h.1 t ht
  · rfl

theorem rg_set {R R' : Raw.Regs} {p : Nat} (h : RG R R' p) {d : Nat} (hd : d ≠ Stk.sp)
    (v : Raw.Val) : RG (R.set d v) (R'.set d v) p := by
  refine ⟨fun l hl => ?_, ?_⟩
  · simp only [Raw.Regs.set]
    split
    · rfl
    · exact h.1 l hl
  · simp only [Raw.Regs.set, Ne.symm hd, ↓reduceIte]
    exact h.2

theorem rg_sp {R R' : Raw.Regs} {p : Nat} (h : RG R R' p) (p' : Nat) :
    RG R (R'.set Stk.sp (.int p')) p' := by
  refine ⟨fun l hl => ?_, ?_⟩
  · simp only [Raw.Regs.set, hl, ↓reduceIte]
    exact h.1 l hl
  · simp [Raw.Regs.set]

theorem setDest_rg {R R' : Raw.Regs} {p : Nat} (h : RG R R' p) (sl : Raw.Regs)
    {dest : Option Nat} (hd : ∀ d, dest = some d → d ≠ Stk.sp) (v : Option Raw.Val) :
    (Raw.setDest R' sl dest v).2 = (Raw.setDest R sl dest v).2 ∧
      RG (Raw.setDest R sl dest v).1 (Raw.setDest R' sl dest v).1 p := by
  cases dest with
  | none => exact ⟨rfl, h⟩
  | some d =>
    cases v with
    | none => exact ⟨rfl, h⟩
    | some v =>
      simp only [Raw.setDest, Raw.write]
      split
      · exact ⟨rfl, rg_set h (hd d rfl) v⟩
      · exact ⟨rfl, h⟩

/-- `free`: the stack pointer moves up. -/
theorem free_eq {ctx' : Ctx Stk.Graph} {R : Raw.Regs} {p n : Nat} (h : R Stk.sp = .int p)
    (hn : p + n < 2 ^ Raw.xlen ctx') (M : Raw.Mem) :
    Stk.free ctx' n R M = .ok (R.set Stk.sp (.int (p + n)), { M with autoLo := p + n }) := by
  unfold Stk.free
  rw [h]
  simp only [hn, ↓reduceIte]
  rfl

/-- `alloc` that stays above the first page and at or above the floor. -/
theorem alloc_eq {R : Raw.Regs} {p n : Nat} (h : R Stk.sp = .int p) (M : Raw.Mem)
    (hn : n + max 4096 M.floor ≤ p) :
    Stk.alloc n R M = .ok (R.set Stk.sp (.int (p - n)), { M with autoLo := p - n }) := by
  unfold Stk.alloc
  rw [h]
  simp only [show ¬ p < n + max 4096 M.floor by omega, ↓reduceIte]

theorem chain_prefix {q : Nat} {bs : List Blk} : ∀ {cs : List Blk}, Chain q (bs ++ cs) → Chain q bs
  | [], h => by rwa [List.append_nil] at h
  | c :: cs, h => by
    rw [← List.singleton_append, ← List.append_assoc] at h
    exact (chain_append.1 (chain_prefix h)).1

/-- The memory of the stack-pointer machine for the raw machine's `M`:
start-up's slots, and the automatic objects between the stack pointer and
start-up's. -/
abbrev TM (top : Nat) (S0 : List Slot) (M : Raw.Mem) : Raw.Mem :=
  withSP M S0 M.place (Placement.sp top M.slots) (Placement.sp top S0)

/-- The stack-pointer machine's memory after a change of the slots that
moves the stack pointer to `lo`. -/
theorem tm_only {top : Nat} {S0 : List Slot} {M M1 : Raw.Mem} (h : Only M M1) {lo : Nat}
    (he : Placement.sp top M1.slots = lo) :
    { TM top S0 M with autoLo := lo } = TM top S0 M1 := by
  show withSP M S0 M.place lo (Placement.sp top S0) = _
  rw [he.symm, h]

theorem tm_slots {top : Nat} {S0 : List Slot} {M M1 : Raw.Mem}
    (h : M1 = withSP M1 M.slots M.place M.autoLo M.autoHi M.funs) :
    withSP M1 S0 M.place (Placement.sp top M.slots) (Placement.sp top S0) =
      TM top S0 M1 := by
  have e : M1.slots = M.slots := by rw [h]
  have e' : M1.place = M.place := by rw [h]
  rw [TM, e, e']

/-! ## Layouts -/

theorem emap_lookup (E : Nat) (x : Ident) :
    ∀ env : List (Ident × Nat), (emap E env).lookup x = (env.lookup x).map (E - ·)
  | [] => rfl
  | (y, n) :: env => by
    simp only [emap, List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact emap_lookup E x env

theorem lookup_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} {n : Nat} :
    ∀ {env : List (α × Nat)}, env.lookup x = some n → (x, n) ∈ env
  | [], h => by cases h
  | (y, m) :: env, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hy
      cases h
      simp only [beq_iff_eq] at hy
      subst hy
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ## Steps of a running activation -/

section Steps

variable {sz} {ctx : Ctx Graph} {top : Nat} {S0 : List Slot}
  (hsz : ∀ t s a, safecc.C.sizeAlign ctx.dm ctx.tenv t = some (s, a) → sz t = s)
  (hq : Placement.sp top S0 < 2 ^ Raw.xlen ctx)

/-- What a step leads to: related states and memories. -/
def Next (top : Nat) (S0 : List Slot) (s' : Raw.State) (M' : Raw.Mem) (S' : Stk.State) : Prop :=
  ∃ bs', SS sz (Placement.sp top S0) s' S' bs' ∧ Good top S0 M' bs' ∧
    ∃ code, M'.place = Placement.stack top code

/-- An operation other than a call. -/
theorem step_op {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
    {a : Raw.Activation} {L : Lay} {E : Nat} {R R' : Raw.Regs}
    {M M' : Raw.Mem} {s' : Raw.State} (o : Op) (s : Nat)
    (hfr : FR sz (Placement.sp top S0) bs stk STK) (hE : topOf (Placement.sp top S0) bs = E)
    (hok : Stack.funOk sz a.fd = true)
    (hl : (Stack.layouts sz a.fd.body a.fd.params)[s]?.join = some L)
    (henv : a.env = emap E L.env)
    (hsc : a.scopes.map (·.2) = L.scopes.map (fun s => emap E s.2))
    (hdep : L.depth ≤ E) (hwf : LW L) (hr : RG R R' (E - L.depth))
    (hg : Good top S0 M (bs ++ frameBlocks E a.params a.scopes L.scopes L.depth))
    (hp : ∃ code, M.place = Placement.stack top code)
    (hsp : ∀ t ∈ Allocate.Instr.temps (.op o s), t ≠ Stk.sp)
    (hla : ∀ d x, o = .la d x → a.env.lookup x = none)
    (h : (Raw.Op.eval ctx a.env (Raw.view R a.slots) o >>= fun v =>
      pure (Raw.State.run
        { a with pc := s, slots := (Raw.setDest R a.slots o.dest v).2 }
        (Raw.setDest R a.slots o.dest v).1 stk)) M = .ok (s', M')) :
    ∃ S', (Raw.Op.eval (tctx sz ctx) [] (Raw.view R' a.slots) o >>= fun v =>
      pure (Stk.State.run
        { fd := Stack.trFun sz a.fd, pc := s, slots := (Raw.setDest R' a.slots o.dest v).2 }
        (Raw.setDest R' a.slots o.dest v).1 STK))
        (TM top S0 M) =
      .ok (S', TM top S0 M') ∧ Next (sz := sz) top S0 s' M' S' := by
  obtain ⟨v, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨e1, e2⟩ := rpure_ok h2
  subst e1 e2
  have e : Raw.Op.eval (tctx sz ctx) [] (Raw.view R' a.slots) o =
      Raw.Op.eval ctx a.env (Raw.view R a.slots) o := by
    rw [eval_ctx ctx (tctx sz ctx) rfl rfl rfl rfl rfl,
      eval_regs ctx [] o (fun t ht => view_rg hr _ (hsp t (List.mem_append_left _ ht))),
      eval_env ctx a.env _ o hla]
  rw [e, rbind_of ((fwd_eval ctx a.env _ o).run h1 (good_wider hg) _)]
  have hd : ∀ d, o.dest = some d → d ≠ Stk.sp := fun d hd =>
    hsp d (List.mem_append_right _ (by simp [Allocate.Instr.dest, hd]))
  obtain ⟨w1, w2⟩ := setDest_rg hr a.slots hd v
  have hk := (fwd_eval ctx a.env _ o).keeps h1
  rw [w1, tm_slots hk]
  refine ⟨_, rfl, _, .run hfr hE ⟨rfl, hok, rfl, hl, rfl, henv, hsc, hdep, hwf⟩ w2,
    hg.of_only hk, by rw [hk]; exact hp⟩

include hsz hq in
theorem step_run {bs : List Blk} {stk : List Raw.Activation} {STK : List Stk.Activation}
    {a : Raw.Activation} {A : Stk.Activation} {L : Lay} {E : Nat} {R R' : Raw.Regs}
    {M M' : Raw.Mem} {s' : Raw.State}
    (hfr : FR sz (Placement.sp top S0) bs stk STK) (hE : topOf (Placement.sp top S0) bs = E)
    (ha : AR sz E a A L) (hr : RG R R' (E - L.depth))
    (hg : Good top S0 M (bs ++ frameBlocks E a.params a.scopes L.scopes L.depth))
    (hp : ∃ code, M.place = Placement.stack top code)
    (h : Raw.step ctx (.run a R stk) M = .ok (s', M')) :
    ∃ S', Stk.step (tctx sz ctx) (.run A R' STK) (TM top S0 M) =
      .ok (S', TM top S0 M') ∧ Next (sz := sz) top S0 s' M' S' := by
  obtain ⟨fd, pc, slots⟩ := A
  obtain ⟨h1, hok, h3, hlay, h5, henv, hsc, hdep, hwf⟩ := ha
  simp only at h1 h3 h5
  subst h1 h3 h5
  have hEq : E ≤ Placement.sp top S0 := by
    rw [← hE]; exact (chain_le (chain_prefix hg.chain)).1
  dsimp only [Raw.step] at h
  cases hi : a.fd.body.code[a.pc]? with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    have hcode := trBody_node sz a.fd.params a.fd.body hlay hi
    have hsp := check_sp sz hok hi
    have hsucc := check_succ sz hok hlay hi
    unfold Stk.step
    simp only [Stack.trFun]
    rw [hcode]
    cases i with
    | jump k s =>
      dsimp only [Stack.trInstr] at h ⊢
      obtain ⟨c, M1, h1, h2⟩ := rbind_ok h
      obtain ⟨e1, e2⟩ := rpure_ok h2
      subst e1 e2
      have hk := closeScopes_short h1
      have hlen : a.scopes.length = L.scopes.length := by
        simpa using congrArg List.length hsc
      cases hpop : L.pop k with
      | none => have := pop_none k L hpop; omega
      | some L' =>
        obtain ⟨i1, i2, i3, i4⟩ :=
          closeScopes_good bs k L L' a.env a.scopes M _ c hpop henv hsc hg h1
        obtain ⟨w1, w2⟩ := pop_wf k L L' hwf hpop
        have hl' := hsucc (s, L') (by simp [Stack.succs, hpop])
        simp only [Option.map_some, Option.getD_some]
        rw [rbind_of (free_eq hr.2 (by show _ < 2 ^ Raw.xlen ctx; omega) _)]
        have hv : E - L.depth + (L.depth - L'.depth) = E - L'.depth := by omega
        rw [hv]
        refine ⟨_, by rw [tm_only i4 (by rw [good_sp i3, top_frame])]; rfl, _, .run hfr hE ⟨rfl, hok, rfl, hl', rfl, i1, i2,
          Nat.le_trans w2 hdep, w1⟩ (rg_sp hr _), i3, by rw [i4]; exact hp⟩
    | op o s =>
      have hl' := hsucc (s, L) (by simp [Stack.succs])
      cases o with
      | call d fty f args =>
        dsimp only [Stack.trInstr] at h ⊢
        obtain ⟨fv, M1, h1, h⟩ := rbind_ok h
        obtain ⟨e1, e2⟩ := rpure_ok h
        subst e1 e2
        obtain ⟨rfl, hfv⟩ := Raw.callee_ok ctx h1
        have h1' : Raw.callee (tctx sz ctx) (Raw.view R' a.slots) f (TM top S0 M') =
            .ok (fv, TM top S0 M') := by
          have e := Raw.callee_congr ctx (ctx' := tctx sz ctx) rfl (r := Raw.view R a.slots)
            (r' := Raw.view R' a.slots) (f := f) fun t ht => view_rg hr _ (hsp t (by
              simp [Allocate.Instr.temps, Allocate.Instr.uses, Allocate.Op.uses, ht]))
          rw [e]
          exact hfv _
        rw [rbind_of h1']
        refine ⟨_, rfl, _, .call (.cons hfr hE ⟨rfl, hok, rfl, hl', rfl, henv, hsc, hdep, hwf⟩)
          ?_, hg, hp⟩
        rw [top_frame]
        exact hr
      | la d x =>
        cases hx : L.env.lookup x with
        | none =>
          dsimp only [Stack.trInstr] at h ⊢
          rw [hx]
          exact step_op (.la d x) s hfr hE hok hl' henv hsc hdep hwf hr hg hp hsp
            (fun _ _ e => by cases e; rw [henv, emap_lookup, hx]; rfl) h
        | some off =>
          dsimp only [Stack.trInstr] at h ⊢
          rw [hx]
          dsimp only
          have hoff : off ≤ L.depth := hwf.1 _ (lookup_mem hx)
          have hla : a.env.lookup x = some (E - off) := by rw [henv, emap_lookup, hx]; rfl
          have hv : Raw.Op.eval ctx a.env (Raw.view R a.slots) (.la d x) M =
              .ok (some (.int (E - off)), M) := by
            simp only [Raw.Op.eval, Raw.lookupVar, hla]
            rfl
          rw [rbind_of hv] at h
          obtain ⟨e1, e2⟩ := rpure_ok h
          subst e1 e2
          have hX : Raw.xlen (tctx sz ctx) = Raw.xlen ctx := rfl
          have hs2 : Raw.view R' a.slots Stk.sp = .int (E - L.depth) := hr.2
          have hw : Sel.AluOp.eval (Raw.xlen ctx) .add ((E - L.depth) % 2 ^ Raw.xlen ctx)
              (Sel.ofInt (Raw.xlen ctx) ((L.depth - off : Nat) : Int)) = E - off := by
            rw [SelSim.ofInt_ofNat (by omega), Nat.mod_eq_of_lt (by omega)]
            simp only [Sel.AluOp.eval]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have ht : Raw.Op.eval (tctx sz ctx) [] (Raw.view R' a.slots)
              (.alui .add d Stk.sp ((L.depth - off : Nat) : Int)) (TM top S0 M') =
              .ok (some (.int (E - off)), TM top S0 M') := by
            simp only [Raw.Op.eval, hs2, Raw.Val.isWord, Raw.Val.bits, hX, hw, ↓reduceIte]
            rfl
          rw [rbind_of ht]
          have hd : ∀ d', (Op.la d x).dest = some d' → d' ≠ Stk.sp := fun d' hd =>
            hsp d' (List.mem_append_right _ (by simp [Allocate.Instr.dest, hd]))
          obtain ⟨w1, w2⟩ := setDest_rg hr a.slots hd (some (.int (E - off)))
          refine ⟨_, rfl, _, .run hfr hE ⟨rfl, hok, rfl, hl', w1, henv, hsc, hdep, hwf⟩ w2, hg, hp⟩
      | _ =>
        dsimp only [Stack.trInstr] at h ⊢
        exact step_op _ s hfr hE hok hl' henv hsc hdep hwf hr hg hp hsp
          (fun _ _ e => nomatch e) h
    | cond t s1 s2 =>
      dsimp only [Stack.trInstr] at h ⊢
      rw [view_rg hr _ (hsp t (by simp [Allocate.Instr.temps, Allocate.Instr.uses]))]
      split at h
      · rename_i hw
        obtain ⟨e1, e2⟩ := rpure_ok h
        subst e1 e2
        simp only [hw, ↓reduceIte]
        have hl' : (Stack.layouts sz a.fd.body a.fd.params)[if (Raw.Val.bits (Raw.xlen ctx)
            (Raw.view R a.slots t) != 0) = true then s1 else s2]?.join = some L := by
          split
          · exact hsucc (s1, L) (by simp [Stack.succs])
          · exact hsucc (s2, L) (by simp [Stack.succs])
        exact ⟨_, rfl, _, .run hfr hE ⟨rfl, hok, rfl, hl', rfl, henv, hsc, hdep, hwf⟩ hr, hg, hp⟩
      · cases h
    | jumpTable t cases dflt =>
      dsimp only [Stack.trInstr] at h ⊢
      rw [view_rg hr _ (hsp t (by simp [Allocate.Instr.temps, Allocate.Instr.uses]))]
      split at h
      · rename_i hw
        obtain ⟨e1, e2⟩ := rpure_ok h
        subst e1 e2
        simp only [hw, ↓reduceIte]
        have hl' : (Stack.layouts sz a.fd.body a.fd.params)[(cases.lookup (Raw.Val.bits
            (Raw.xlen ctx) (Raw.view R a.slots t))).getD dflt]?.join = some L := by
          cases hc : cases.lookup (Raw.Val.bits (Raw.xlen ctx) (Raw.view R a.slots t)) with
          | none => exact hsucc (dflt, L) (by simp [Stack.succs])
          | some n =>
            have := lookup_mem hc
            exact hsucc (n, L) (by
              simp only [Stack.succs, List.mem_append, List.mem_map, List.mem_singleton]
              exact .inl ⟨_, this, rfl⟩)
        exact ⟨_, rfl, _, .run hfr hE ⟨rfl, hok, rfl, hl', rfl, henv, hsc, hdep, hwf⟩ hr, hg, hp⟩
      · cases h
    | enter decls s =>
      dsimp only [Stack.trInstr] at h ⊢
      obtain ⟨r, M1, h1, h2⟩ := rbind_ok h
      obtain ⟨e1, e2⟩ := rpure_ok h2
      subst e1 e2
      rw [henv] at h1
      have hg' := good_push hg
      rw [top_frame] at hg'
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := allocObjects_good ctx sz hsz (E - L.depth) E _ decls
        L.env L.depth hp hg' hdep h1
      have hl' := hsucc (s, L.enter sz decls) (by simp [Stack.succs])
      obtain ⟨w1, -⟩ := enter_wf sz hwf decls
      have hfb : frameBlocks E a.params ((r.2, a.env) :: a.scopes) (L.enter sz decls).scopes
          (L.enter sz decls).depth = frameBlocks E a.params a.scopes L.scopes L.depth ++
            [⟨r.2, E - (Stack.place sz decls L.env L.depth).2, E - L.depth⟩] := by
        simp only [Stack.Lay.enter, frameBlocks]
        rw [show (Stack.place sz decls L.env L.depth).2 - ((Stack.place sz decls L.env L.depth).2 -
          L.depth) = L.depth by omega]
      have hg2 : Good top S0 M' (bs ++ frameBlocks E a.params ((r.2, a.env) :: a.scopes)
          (L.enter sz decls).scopes (L.enter sz decls).depth) := by
        rw [hfb, ← List.append_assoc]
        exact i5
      have ha' : AR sz E { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes }
          { fd := Stack.trFun sz a.fd, pc := s, slots := a.slots } (L.enter sz decls) :=
        ⟨rfl, hok, rfl, hl', rfl, i1, by simp [Stack.Lay.enter, hsc, henv], i3, w1⟩
      have hsp' : Placement.sp top M'.slots = E - (L.enter sz decls).depth := by
        rw [good_sp hg2, top_frame]
      have hp' : ∃ code, M'.place = Placement.stack top code := by rw [i6]; exact hp
      by_cases hn : (L.enter sz decls).depth - L.depth = 0
      · simp only [hn, ↓reduceIte]
        rw [rbind_of (free_eq hr.2 (by show _ < 2 ^ Raw.xlen ctx; omega) _)]
        have hv : E - L.depth + 0 = E - (L.enter sz decls).depth := by
          simp only [Stack.Lay.enter] at hn ⊢; omega
        rw [hv, tm_only i6 hsp']
        exact ⟨_, rfl, _, .run hfr hE ha' (rg_sp hr _), hg2, hp'⟩
      · simp only [hn, ↓reduceIte]
        have hlt : L.depth < (Stack.place sz decls L.env L.depth).2 := by
          simp only [Stack.Lay.enter] at hn; omega
        have h4 := i4 hlt
        rw [rbind_of (alloc_eq hr.2 (TM top S0 M)
          (by show _ + max 4096 M.floor ≤ _; simp only [Stack.Lay.enter]; omega))]
        have hv : E - L.depth - ((L.enter sz decls).depth - L.depth) =
            E - (L.enter sz decls).depth := by simp only [Stack.Lay.enter]; omega
        rw [hv, tm_only i6 hsp']
        exact ⟨_, rfl, _, .run hfr hE ha' (rg_sp hr _), hg2, hp'⟩
    | uninit x t s =>
      dsimp only [Stack.trInstr] at h ⊢
      obtain ⟨e1, e2⟩ := rpure_ok h
      subst e1 e2
      have hl' := hsucc (s, L) (by simp [Stack.succs])
      rw [rbind_of (free_eq hr.2 (by show _ < 2 ^ Raw.xlen ctx; omega) _), Nat.add_zero,
        tm_only (M1 := M') rfl (by rw [good_sp hg, top_frame])]
      exact ⟨_, rfl, _, .run hfr hE ⟨rfl, hok, rfl, hl', rfl, henv, hsc, hdep, hwf⟩
        (rg_sp hr _), hg, hp⟩
    | ret t =>
      dsimp only [Stack.trInstr] at h ⊢
      obtain ⟨c, M1, h1, h2⟩ := rbind_ok h
      obtain ⟨v, M2, h3, h4⟩ := rbind_ok h2
      obtain ⟨e1, e2⟩ := rpure_ok h4
      subst e1 e2
      have hlen : a.scopes.length = L.scopes.length := by
        simpa using congrArg List.length hsc
      obtain ⟨L', hpop, hsc'⟩ := pop_all L.scopes L.env L.depth
      rw [← hlen] at hpop
      obtain ⟨j1, j2, j3, j4⟩ :=
        closeScopes_good bs a.scopes.length L L' a.env a.scopes M M1 c hpop henv hsc hg h1
      have hfb : frameBlocks E a.params c.2 L'.scopes L'.depth = [⟨a.params, E - L'.depth, E⟩] := by
        rw [hsc']
        cases c.2 <;> rfl
      rw [hfb] at j3
      obtain ⟨k1, k2⟩ := leaveFun_sim sz h3
      subst k1
      rw [kills_unframed]
      have hg2 := kill_good j3
      have htm : t.map (Raw.view R' a.slots) = t.map (Raw.view R a.slots) := by
        cases t with
        | none => rfl
        | some t =>
          simp only [Option.map_some, view_rg hr _ (hsp t (by
            simp [Allocate.Instr.temps, Allocate.Instr.uses]))]
      simp only [Stack.trFun] at k2
      rw [rbind_of (free_eq hr.2 (by show _ < 2 ^ Raw.xlen ctx; omega) _), htm, rbind_of (k2 _)]
      have hv : E - L.depth + L.depth = E := by omega
      rw [hv, tm_only (only_trans j4 (kills_only a.params M1)) (by rw [good_sp hg2, hE])]
      refine ⟨_, rfl, _, .ret hfr ?_, good_frames hg2 _, ?_⟩
      · rw [hE]
        exact rg_set (rg_sp hr E) (by simp [Abi.argReg, Stk.sp]) v
      · rw [kills_only a.params M1, j4]
        exact hp
    | exit t =>
      dsimp only [Stack.trInstr] at h ⊢
      have ht := check_exit sz hok hi
      subst ht
      have hv : Raw.view R a.slots (Abi.argReg 0) = R (Abi.argReg 0) := by
        simp [Raw.view, Abi.argReg]
      rw [hv] at h
      cases hw : R (Abi.argReg 0) with
      | int n =>
        rw [hw] at h
        obtain ⟨e1, e2⟩ := rpure_ok h
        subst e1 e2
        refine ⟨_, rfl, _, .halt (p := E - L.depth) ⟨fun l hl => ?_, hr.2⟩, hg, hp⟩
        rw [hr.1 l hl]
        simp only [Raw.Regs.set]
        split
        · rename_i e
          rw [e, hw]
        · rfl
      | _ => rw [hw] at h; cases h
    | unreachable => cases h

end Steps

end safecc.Compiler.StackProof
