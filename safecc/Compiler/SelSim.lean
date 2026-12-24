-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Select
import safecc.Compiler.Behaviour
import safecc.C.Events

/-!
# Pass 4: matching values, and chains of operations

The pieces of the simulation proof for instruction selection (pass 4 of
`docs/planning/04-compiler.md`) that do not depend on the instructions:
how C values correspond to register values (`VM`), the facts about the
data model the proof needs (`DMOK`), running a chain of operations
(`execOps`) and its steps in the selection machine (`chain`), and where
`Select.trBody` puts the instructions of each graph node
(`trBody_head`, `trBody_tail`).
-/

namespace safecc.Compiler.SelSim

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel)
open safecc.C.Interp
open Flat (Temp Temps)
open Sel (Val Regs Op ofInt)

/-! ## Matching values -/

/-- The register value `w` represents the C value `v` (`docs/planning/
04-compiler.md`, pass 4): an integer of kind `k` (in range, of a width that
fits a register) by its value modulo `2^X`, with the byte it carries if it
carries one, a pointer (whose address is
below `2^X`, as every reachable pointer's is) by itself, an
aggregate by its bytes. `void` is never used, so any register value
represents it; the missing result of a function is the undefined value, as
a returned value passes it on (§6.9.1p12). -/
inductive VM (dm : DataModel) (X : Nat) : Value → Val → Prop
  | int {k : IntKind} {x : Int} : dm.inRange k x → dm.width k ≤ X →
      VM dm X (.int k x) (.int (ofInt X x))
  | byte {k : IntKind} {x : Int} {t : safecc.C.ByteTag} : k.isChar = true → dm.inRange k x →
      dm.width k ≤ X → (t = .indet → x = 0) → VM dm X (.byte k x t) (.byte (ofInt X x) t)
  | ptr {p : Pointer} : p.addr < 2 ^ X → VM dm X (.ptr p) (.ptr p)
  | agg (bs : List safecc.C.MemByte) : VM dm X (.agg bs) (.agg bs)
  | void (w : Val) : VM dm X .void w
  | missing : VM dm X .missing .undef

/-- Temporaries and registers match. -/
def RM (dm : DataModel) (X : Nat) (tmp : Temps) (r : Regs) : Prop := ∀ t, VM dm X (tmp t) (r t)

theorem RM.init (dm : DataModel) (X : Nat) : RM dm X Temps.init Regs.init :=
  fun _ => .void _

theorem RM.set {dm : DataModel} {X : Nat} {tmp : Temps} {r : Regs} (h : RM dm X tmp r) {d : Temp}
    {v : Value} {w : Val} (hv : VM dm X v w) : RM dm X (tmp.set d v) (r.set d w) := by
  intro t
  simp only [Temps.set, Sel.Regs.set]
  split
  · exact hv
  · exact h t

/-- Writing a temporary the source does not use keeps the match. -/
theorem RM.set_void {dm : DataModel} {X : Nat} {tmp : Temps} {r : Regs} (h : RM dm X tmp r)
    {s : Temp} (hs : tmp s = .void) (w : Val) : RM dm X tmp (r.set s w) := by
  intro t
  simp only [Sel.Regs.set]
  split
  · subst t; rw [hs]; exact .void _
  · exact h t

/-- The addresses of named objects are below `2^X`. -/
def AddrsOK (X : Nat) (l : List (Ident × Pointer)) : Prop := ∀ e ∈ l, e.2.addr < 2 ^ X

/-! ## The data model -/

/-- What the proof needs of the data model, for register width `X`: true
of the RV64 and RV32 data models (`dmok_all`). -/
structure DMOK (dm : DataModel) (X : Nat) : Prop where
  ptr : 8 * dm.sizeofPointer = X
  ulong : dm.width .ulong = X
  long : dm.width .long = X
  conforms : dm.Conforms
  pos : 8 ≤ X
  widths : ∀ k, 0 < dm.width k
  int : dm.width .int ≤ X

theorem dmok_all : ∀ t ∈ safecc.Target.all, DMOK t.dataModel t.xlen := by
  intro t ht
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨rfl, rfl, rfl, DataModel.lp64_conforms, by decide, by intro k; cases k <;> decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, DataModel.ilp32_conforms, by decide, by intro k; cases k <;> decide, by decide⟩

/-! ## Chains of operations -/

/-- Whether an operation is a call (which suspends the activation). -/
def Op.isCall : Op → Bool
  | .call .. => true
  | _ => false

variable (ctx : Ctx Sel.Graph)

/-- Run operations in sequence, none of them a call. -/
def execOps (env : Env) : List Op → Regs → Act Regs
  | [], r => pure r
  | o :: os, r => do
    let v ← o.eval ctx env r
    execOps env os (Sel.setDest r o.dest v)

theorem run_step {s s' : Sel.State} {m m' : Mem} (hs : Sel.step ctx s m = .ok (s', m'))
    (hf : (Sel.lts ctx).final (s, m) = none) (n : Nat) :
    (Sel.lts ctx).run (n + 1) (s, m) = (Sel.lts ctx).run n (s', m') :=
  (Sel.lts ctx).run_succ (s := (s, m)) (s' := (s', m')) hf hs n

/-- The step of an operation that is not a call. -/
theorem step_op {a : Sel.Activation} {stk : Sel.Stack} {o : Op} {s : Nat}
    (hh : a.fd.body.code[a.pc]? = some (.op o s)) (hc : Op.isCall o = false) (m : Mem) :
    Sel.step ctx (.run a stk) m = (o.eval ctx a.env a.regs m).bind fun p =>
      .ok (.run { a with pc := s, regs := Sel.setDest a.regs o.dest p.1 } stk, p.2) := by
  cases o with
  | call => simp [Op.isCall] at hc
  | _ => simp only [Sel.step, hh]; rfl

/-- A chain of operations, laid out by `Select.expand`, runs as one step per
operation (one step for the empty chain). -/
theorem chain {env : Env} :
    ∀ (ops : List Op) (a : Sel.Activation) (stk : Sel.Stack) (s next : Nat) (r' : Regs)
      (m m' : Mem),
      (∀ o ∈ ops, Op.isCall o = false) → a.env = env →
      a.fd.body.code[a.pc]? = some (Select.expand ops s next).1 →
      (∀ j (h : j < (Select.expand ops s next).2.length),
        a.fd.body.code[next + j]? = some ((Select.expand ops s next).2[j])) →
      execOps ctx env ops a.regs m = .ok (r', m') →
      ∃ n, (Sel.lts ctx).run (n + 1) (.run a stk, m) =
        .ok (.run { a with pc := s, regs := r' } stk, m')
  | [], a, stk, s, next, r', m, m', _, _, hh, _, hx => by
    simp only [execOps, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨0, ?_⟩
    rw [run_step ctx (s' := .run { a with pc := s } stk) (m' := m) ?_ rfl]
    · rfl
    · simp only [Sel.step, hh, Select.expand]
      rfl
  | [o], a, stk, s, next, r', m, m', hc, he, hh, _, hx => by
    simp only [execOps] at hx
    have hc' : Op.isCall o = false := hc o (by simp)
    cases hv : o.eval ctx env a.regs m with
    | error e => simp [bind, StateT.bind, hv] at hx; cases hx
    | ok p =>
      obtain ⟨v, m1⟩ := p
      simp only [bind, StateT.bind, hv, pure, StateT.pure, Except.pure] at hx
      cases hx
      refine ⟨0, ?_⟩
      rw [run_step ctx (s' := .run { a with pc := s, regs := Sel.setDest a.regs o.dest v } stk)
        (m' := m1) ?_ rfl]
      · rfl
      · rw [step_op ctx (by simpa [Select.expand] using hh) hc', show o.eval ctx a.env a.regs m = _ from he ▸ hv]; rfl
  | o :: o2 :: os, a, stk, s, next, r', m, m', hc, he, hh, ht, hx => by
    simp only [execOps] at hx
    have hc' : Op.isCall o = false := hc o (by simp)
    cases hv : o.eval ctx env a.regs m with
    | error e => simp [bind, StateT.bind, hv] at hx; cases hx
    | ok p =>
      obtain ⟨v, m1⟩ := p
      simp only [bind, StateT.bind, hv] at hx
      let a1 : Sel.Activation := { a with pc := next, regs := Sel.setDest a.regs o.dest v }
      have e2 : Select.expand (o :: o2 :: os) s next =
          (.op o next, (Select.expand (o2 :: os) s (next + 1)).1 ::
            (Select.expand (o2 :: os) s (next + 1)).2) := rfl
      have hh1 : a1.fd.body.code[a1.pc]? = some (Select.expand (o2 :: os) s (next + 1)).1 := by
        have := ht 0 (by rw [e2]; simp)
        simpa [e2] using this
      have ht1 : ∀ j (h : j < (Select.expand (o2 :: os) s (next + 1)).2.length),
          a1.fd.body.code[next + 1 + j]? = some ((Select.expand (o2 :: os) s (next + 1)).2[j]) := by
        intro j h
        have := ht (j + 1) (by rw [e2]; simp; omega)
        rw [show next + (j + 1) = next + 1 + j by omega] at this
        simpa [e2] using this
      obtain ⟨n, hn⟩ := chain (o2 :: os) a1 stk s (next + 1) r' m1 m'
        (fun o' h => hc o' (List.mem_cons_of_mem _ h)) he hh1 ht1 hx
      refine ⟨n + 1, ?_⟩
      rw [run_step ctx (s' := .run a1 stk) (m' := m1) ?_ rfl]
      · exact hn
      · rw [step_op ctx (by simpa [e2] using hh) hc', show o.eval ctx a.env a.regs m = _ from he ▸ hv]; rfl

/-! ## Where the translation puts instructions -/

section Layout

variable (X : Nat) (dm : DataModel) (tenv : safecc.C.TypeEnv)

theorem build_length (s n : Nat) :
    ∀ (is : List Cfg.Instr) (off : Nat), (Select.build X dm tenv s n is off).1.length = is.length
  | [], _ => rfl
  | _ :: is, off => by simp [Select.build, build_length s n is]

theorem build_spec (s n : Nat) :
    ∀ (is : List Cfg.Instr) (off i : Nat) (ins : Cfg.Instr), is[i]? = some ins →
      ∃ q, (Select.build X dm tenv s n is off).1[i]? =
          some (Select.selNode X dm tenv s (n + off + q) ins).1 ∧
        ∀ j (h : j < (Select.selNode X dm tenv s (n + off + q) ins).2.length),
          (Select.build X dm tenv s n is off).2[q + j]? =
            some ((Select.selNode X dm tenv s (n + off + q) ins).2[j])
  | [], _, _, _, h => by simp at h
  | i0 :: is, off, 0, ins, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨0, by simp [Select.build], fun j hj => ?_⟩
    simp only [Select.build, Nat.add_zero, Nat.zero_add] at hj ⊢
    rw [List.getElem?_append_left hj]
    simp [List.getElem?_eq_getElem hj]
  | i0 :: is, off, i + 1, ins, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨q, h1, h2⟩ := build_spec s n is (off + (Select.selNode X dm tenv s (n + off) i0).2.length) i ins h
    let L := (Select.selNode X dm tenv s (n + off) i0).2.length
    refine ⟨L + q, ?_, fun j hj => ?_⟩
    · simp only [Select.build, List.getElem?_cons_succ]
      rw [h1]; congr 3; omega
    · have e : n + (off + L) + q = n + off + (L + q) := by omega
      have := h2 j (by rw [e]; exact hj)
      simp only [Select.build]
      rw [List.getElem?_append_right (by omega), show L + q + j - L = q + j by omega]
      rw [this]
      congr 2 <;> rw [e]

/-- The instructions of graph node `i`: its first one at `i`, the others
from some node `next` on. -/
theorem trBody_node (g : Cfg.Graph) {i : Nat} {ins : Cfg.Instr} (h : g.code[i]? = some ins) :
    ∃ next, (Select.trBody X dm tenv g).code[i]? =
        some (Select.selNode X dm tenv (Select.scratch g) next ins).1 ∧
      ∀ j (hj : j < (Select.selNode X dm tenv (Select.scratch g) next ins).2.length),
        (Select.trBody X dm tenv g).code[next + j]? =
          some ((Select.selNode X dm tenv (Select.scratch g) next ins).2[j]) := by
  have hl : g.code.toList[i]? = some ins := by simpa using h
  obtain ⟨q, h1, h2⟩ := build_spec X dm tenv (Select.scratch g) g.code.size g.code.toList 0 i ins hl
  have hlen := build_length X dm tenv (Select.scratch g) g.code.size g.code.toList 0
  have hi : i < g.code.size := by
    have := (List.getElem?_eq_some_iff.1 hl).1; simpa using this
  refine ⟨g.code.size + 0 + q, ?_, fun j hj => ?_⟩
  · simp only [Select.trBody, List.getElem?_toArray]
    rw [List.getElem?_append_left (by rw [hlen]; simpa using hi), h1]
  · simp only [Select.trBody, List.getElem?_toArray]
    rw [List.getElem?_append_right (by rw [hlen]; simp only [Array.length_toList]; omega)]
    have hs : g.code.toList.length = g.code.size := by simp
    rw [hlen, hs, show g.code.size + 0 + q + j - g.code.size = q + j by omega]
    exact h2 j hj

end Layout

end safecc.Compiler.SelSim
