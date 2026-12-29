-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachPush

/-!
# The simulation on the C machine: the parts of statements

The parts of a statement and of its translation, also in the body of a `switch`
on an integer of 64 bits, where the constants of the `case` labels are numbers
(`rl`); and the continuations after a step that changes the memory (`CR.ext`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

/-! ## Labels -/

theorem rl_hasLabel {o : Option (List Int)} {l : Label} (hl : ∀ cs, o = some cs → ∀ c, l = .caseOf c → c ∈ cs) (s :
    Stmt) :
    (rl o (stmt .ilp32 chk s)).hasLabel (rlLab o l) = s.hasLabel l := by
  cases o with
  | none => exact stmt_hasLabel l s
  | some cs => exact (relabel_hasLabel (hl cs rfl) _).trans (stmt_hasLabel l s)

theorem rl_catches {o : Option (List Int)} {l : Ident} (s : Stmt) : (rl o (stmt .ilp32 chk s)).catches l = s.catches l
    := by
  cases o with
  | none => exact stmt_catches l s
  | some cs => exact (relabel_catches cs l _).trans (stmt_catches l s)

theorem rlLab_named (o : Option (List Int)) (l : Ident) : rlLab o (.named l) = .named l := by cases o <;> rfl

theorem rlLab_beq {o : Option (List Int)} {a b : Label} (ha : ∀ cs, o = some cs → ∀ c, a = .caseOf c → c ∈ cs)
    (hb : ∀ cs, o = some cs → ∀ c, b = .caseOf c → c ∈ cs) : (rlLab o a == rlLab o b) = (a == b) := by
  cases o with
  | none => rfl
  | some cs => exact reLab_beq (ha cs rfl) (hb cs rfl)

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "SR" => StmtR chk used gs ctx

/-! ## The parts of a statement -/

theorem StmtR.seq {rv : Bool} {o : Option (List Int)} {a b s' : Stmt} (h : SR rv o (.seq a b) s') :
    ∃ a' b', s' = .seq a' b' ∧ SR rv o a a' ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  simp only [okS, Bool.and_eq_true] at h1
  simp only [stmt, calleesS, List.mem_append] at h2
  simp only [gensS, List.mem_append] at h3
  refine ⟨rl o (stmt .ilp32 chk a), rl o (stmt .ilp32 chk b), by cases o <;> simp [rl, stmt, relabel],
    ⟨⟨h1.1, fun g h => h2 g (.inl h), fun g h => h3 g (.inl h)⟩, fun cs e c hc => h4 cs e c ?_, rfl⟩,
    ⟨⟨h1.2, fun g h => h2 g (.inr h), fun g h => h3 g (.inr h)⟩, fun cs e c hc => h4 cs e c ?_, rfl⟩⟩ <;>
    simp [Stmt.caseLabels, hc]

/-- A condition. -/
structure CondR (chk : Bool) (used : List Ident) (gs : List Gen) (c : Expr) : Prop where
  ok : okE .ilp32 c = true
  gen : ∀ g ∈ gensE .ilp32 c, g ∈ gs
  use : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used

theorem CondR.of {c : Expr} (h1 : okE .ilp32 c = true) (h2 : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used)
    (h3 : ∀ g ∈ gensE .ilp32 c, g ∈ gs) : CondR chk used gs c := ⟨h1, h3, h2⟩

theorem CondR.exp {c : Expr} (h : CondR chk used gs c) : ExpR chk used gs (tstW chk c) c (tstA chk c) := .cond h.ok h.use h.gen

theorem StmtR.ite {rv : Bool} {o : Option (List Int)} {c : Expr} {a b s' : Stmt} (h : SR rv o (.ite c a b) s') :
    ∃ a' b', s' = .ite (testE .ilp32 chk c) a' b' ∧ CondR chk used gs c ∧ SR rv o a a' ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  simp only [okS, Bool.and_eq_true] at h1
  simp only [stmt, calleesS, List.mem_append] at h2
  simp only [gensS, List.mem_append] at h3
  refine ⟨rl o (stmt .ilp32 chk a), rl o (stmt .ilp32 chk b), by cases o <;> simp [rl, stmt, relabel],
    .of h1.1.1 (fun g h => h2 g (.inl (.inl h))) (fun g h => h3 g (.inl (.inl h))),
    ⟨⟨h1.1.2, fun g h => h2 g (.inl (.inr h)), fun g h => h3 g (.inl (.inr h))⟩, fun cs e c hc => h4 cs e c ?_, rfl⟩,
    ⟨⟨h1.2, fun g h => h2 g (.inr h), fun g h => h3 g (.inr h)⟩, fun cs e c hc => h4 cs e c ?_, rfl⟩⟩ <;>
    simp [Stmt.caseLabels, hc]

theorem StmtR.while {rv : Bool} {o : Option (List Int)} {c : Expr} {b s' : Stmt} (h : SR rv o (.while c b) s') :
    ∃ b', s' = .while (testE .ilp32 chk c) b' ∧ CondR chk used gs c ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  simp only [okS, Bool.and_eq_true] at h1
  simp only [stmt, calleesS, List.mem_append] at h2
  simp only [gensS, List.mem_append] at h3
  exact ⟨rl o (stmt .ilp32 chk b), by cases o <;> simp [rl, stmt, relabel],
    .of h1.1 (fun g h => h2 g (.inl h)) (fun g h => h3 g (.inl h)),
    ⟨⟨h1.2, fun g h => h2 g (.inr h), fun g h => h3 g (.inr h)⟩, fun cs e c hc => h4 cs e c (by simpa
        [Stmt.caseLabels] using hc), rfl⟩⟩

theorem StmtR.doWhile {rv : Bool} {o : Option (List Int)} {c : Expr} {b s' : Stmt} (h : SR rv o (.doWhile b c) s') :
    ∃ b', s' = .doWhile b' (testE .ilp32 chk c) ∧ CondR chk used gs c ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  simp only [okS, Bool.and_eq_true] at h1
  simp only [stmt, calleesS, List.mem_append] at h2
  simp only [gensS, List.mem_append] at h3
  exact ⟨rl o (stmt .ilp32 chk b), by cases o <;> simp [rl, stmt, relabel],
    .of h1.1 (fun g h => h2 g (by simp [h])) (fun g h => h3 g (.inl h)),
    ⟨⟨h1.2, fun g h => h2 g (by simp [h]), fun g h => h3 g (.inr h)⟩, fun cs e c hc => h4 cs e c (by simpa
        [Stmt.caseLabels] using hc), rfl⟩⟩

theorem StmtR.for {rv : Bool} {o : Option (List Int)} {c st : Option Expr} {b s' : Stmt} (h : SR rv o (.for c st b)
    s') :
    ∃ b', s' = .for (c.map (testE .ilp32 chk)) (st.map fun e => expr .ilp32 chk (unused .ilp32 e)) b' ∧
      (∀ e, c = some e → CondR chk used gs e) ∧
      (∀ e, st = some e → EOk chk used gs (unused .ilp32 e) ∧ okE .ilp32 e = true) ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  simp only [okS, Bool.and_eq_true] at h1
  simp only [stmt, calleesS, List.mem_append] at h2
  simp only [gensS, List.mem_append] at h3
  refine ⟨rl o (stmt .ilp32 chk b), by cases o <;> simp [rl, stmt, relabel], ?_, ?_,
    ⟨⟨h1.2, fun g h => h2 g (by simp [h]), fun g h => h3 g (.inr h)⟩, fun cs e c hc => h4 cs e c (by simpa
        [Stmt.caseLabels] using hc), rfl⟩⟩
  · rintro e rfl
    exact .of (by simpa using h1.1.1) (fun g h => h2 g (by simp [h])) (fun g h => h3 g (by simp [h]))
  · rintro e rfl
    have h5 : okE .ilp32 e = true := by simpa using h1.1.2
    exact ⟨⟨unused_okE h5, fun g h => h2 g (by simp [h]), fun g h => h3 g (by simp [h])⟩, h5⟩

theorem StmtR.block {rv : Bool} {o : Option (List Int)} {ds : List (Ident × CType)} {b s' : Stmt} (h : SR rv o (.block
    ds b) s') :
    ∃ b', s' = .block (ds.map fun d => (d.1, ty .ilp32 d.2)) b' ∧
      ds.all (fun d => tyOk d.2 && objOk .ilp32 ctx.tenv d.2) = true ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  simp only [okS, Bool.and_eq_true] at h1
  exact ⟨rl o (stmt .ilp32 chk b), by cases o <;> simp [rl, stmt, relabel], h1.1,
    ⟨⟨h1.2, by simpa only [stmt, calleesS] using h2, by simpa only [gensS] using h3⟩,
      fun cs e c hc => h4 cs e c (by simpa [Stmt.caseLabels] using hc), rfl⟩⟩

theorem StmtR.labeled {rv : Bool} {o : Option (List Int)} {l : Label} {b s' : Stmt} (h : SR rv o (.labeled l b) s') :
    ∃ b', s' = .labeled (rlLab o l) b' ∧ (∀ cs, o = some cs → ∀ c, l = .caseOf c → c ∈ cs) ∧ SR rv o b b' := by
  obtain ⟨⟨h1, h2, h3⟩, h4, rfl⟩ := h
  refine ⟨rl o (stmt .ilp32 chk b), by cases o <;> cases l <;> simp [rl, stmt, relabel, rlLab, reLab], ?_,
    ⟨⟨by simpa only [okS] using h1, by simpa only [stmt, calleesS] using h2, by simpa only [gensS] using h3⟩,
      fun cs e c hc => h4 cs e c (by simp [Stmt.caseLabels, hc]), rfl⟩⟩
  rintro cs rfl c rfl
  exact h4 cs rfl c (by simp [Stmt.caseLabels])

/-- A statement without a body stays what it is in the body of a `switch`. -/
theorem StmtR.leaf {rv : Bool} {o : Option (List Int)} {s s' : Stmt} (h : SR rv o s s')
    (hs : ∀ cs, relabel cs (stmt .ilp32 chk s) = stmt .ilp32 chk s) : s' = stmt .ilp32 chk s := by
  rw [h.eq]; cases o with
  | none => rfl
  | some cs => exact hs cs

/-! ## Continuations after a step -/

theorem kinds_ext {f f1 : AllocId → AllocId} {m m1 : Mem} (h : Ext f m f1 m1) {ids : List AllocId}
    (hi : ∀ id ∈ ids, ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) :
    (∀ id ∈ ids, ∃ a, m1.allocs[id]? = some a ∧ a.kind = .object) ∧ ids.map f = ids.map f1 := by
  refine ⟨fun i hi' => ?_, List.map_congr_left fun i hi' => ?_⟩
  · obtain ⟨a, ha, hk⟩ := hi i hi'
    obtain ⟨c, hc, -, hkc⟩ := h.grow.get i a ha
    exact ⟨c, hc, hkc.trans hk⟩
  · obtain ⟨a, ha, -⟩ := hi i hi'
    exact (h.same i (List.getElem?_eq_some_iff.1 ha).1).symm

theorem CR.ext {f f1 : AllocId → AllocId} {m m1 : Mem} (h : Ext f m f1 m1) {W : Wait} {k k' : Cont}
    (hk : CR chk used gs ctx ctx' f m W k k') : CR chk used gs ctx ctx' f1 m1 W k k' := by
  induction hk with
  | nil => exact .nil
  | fr hw hw' h1 _ ih => exact .fr hw hw' (FOk.ext h1 h) ih
  | call1 hw he ha _ ih => exact .call1 hw (he.at h) ha ih
  | call2 hw hv _ ih => exact .call2 hw (hv.at h) ih
  | arg1 he ha _ ih => exact .arg1 (he.at h) ha ih
  | arg2 hv hf _ ih => exact .arg2 (hv.at h) hf ih
  | exprF _ ih => exact .exprF ih
  | returnF _ ih => exact .returnF ih
  | iteF he hu ha hb _ ih => exact .iteF (he.at h) hu ha hb ih
  | whileCondF he hs _ ih => exact .whileCondF (he.at h) hs ih
  | doWhileCondF he hs _ ih => exact .doWhileCondF (he.at h) hs ih
  | forCondF he hs _ ih => exact .forCondF (he.at h) hs ih
  | forStepF he hs _ ih => exact .forStepF (he.at h) hs ih
  | switchF he hkd hn hch hb _ ih => exact .switchF (he.at h) hkd hn hch hb ih
  | switchW he hn hl hg hb _ ih => exact .switchW (he.at h) hn hl hg hb ih
  | catchF he hs _ ih => exact .catchF (he.at h) hs ih
  | seqF he hs _ ih => exact .seqF (he.at h) hs ih
  | whileF he hs _ ih => exact .whileF (he.at h) hs ih
  | doWhileF he hs _ ih => exact .doWhileF (he.at h) hs ih
  | forF he hs _ ih => exact .forF (he.at h) hs ih
  | switchBodyF _ ih => exact .switchBodyF ih
  | blockF hi _ ih => obtain ⟨h1, h2⟩ := kinds_ext h hi; rw [h2]; exact .blockF h1 ih
  | retF hok hi hw _ ih => obtain ⟨h1, h2⟩ := kinds_ext h hi; rw [h2]; exact .retF hok h1 hw ih

end

end safecc.Front.Wide
