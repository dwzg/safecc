-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndLoop
import safecc.Front.Sem.LoopInv

/-!
# A program that runs forever

`static unsigned n; int main(void) { while (1) n++; }`: the hypothesis of the theorem on programs that do not return
(`runFile_loop_spec`), a memory after every number of turns, is proved here for all numbers, with an invariant: `n` can be read and written
(`count_reaches`). So the process that the executable makes never fails and never terminates (`count_forever`, `count_file`).

What the unit means is computed for any frame sizes and any addresses of the objects, by the kernel. The executable is not: that `startSource` gives one is a
hypothesis, and so is, for the text of the file, that the parser gives the tree `tu`, since the kernel cannot run the parser. Both are checked by a run
below, as in `Overview.lean`.
-/

namespace LoopTests

open safecc safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Compiler

/-- The text of the file. -/
def src : String := "static unsigned n;\nint main(void) { while (1) n++; }\n"

open Ast in
/-- The body of `main`. -/
def body : List BlockItem := [.stmt 2 (.while (.const (.int 1 .int)) (.expr (some (.postfix false (.ident "n")))))]

open Ast in
/-- The syntax tree of the file. -/
def tu : TransUnit :=
  [.decl 1 (.decl [.storage "static", .prim "unsigned"] [⟨.mk [] (.ident "n"), none⟩]),
   .fn 2 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) [] body]

-- The tree is the one that the parser gives for the text.
#eval show IO Unit from do
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "count.c" src) with
  | .ok u => unless u.tree.yield == tu.tree.yield do throw (IO.userError "the syntax tree is not that of the text")
  | .error e => throw (IO.userError e)

-- The compiler takes the program, and `main` gets to a memory after 1000 turns by the evaluator.
#guard (startSource .rv64 "count.c" tu {} 100).isOk
#guard match startFile .rv64 (fun _ => none) "count.c" src {} 100 with
  | .ok (_, P, m) =>
    match P.funs "main" with
    | some f => (evalTurns .lp64 10 ((f.env P.sigs (fun _ _ _ => .error .unseq) [] P.fst).enter) (some (.const (.int 1 .int))) none
        (.expr (some (.postfix false (.ident "n")))) 1000 m).isSome
    | none => false
  | .error _ => false

/-! ## What the unit means -/

theorem read_ok (frame : String → Nat) (ptrs : String → Pointer) :
    (lunit .lp64 frame ptrs { ids := fun _ => none } (Ast.splitUnit tu)).isSome = true := by
  with_unfolding_all rfl

def unit (frame : String → Nat) (ptrs : String → Pointer) : List (String × LFun) × List LObj :=
  (lunit .lp64 frame ptrs { ids := fun _ => none } (Ast.splitUnit tu)).get (read_ok frame ptrs)

theorem unit_ok (frame : String → Nat) (ptrs : String → Pointer) :
    lunit .lp64 frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) = some (unit frame ptrs) := (Option.some_get _).symm

variable (frame : String → Nat) (ptrs : String → Pointer)
theorem main_some : ((unit frame ptrs).1.lookup "main").isSome = true := by with_unfolding_all rfl
def mainF : LFun := ((unit frame ptrs).1.lookup "main").get (main_some frame ptrs)
theorem main_ok : (unit frame ptrs).1.lookup "main" = some (mainF frame ptrs) := (Option.some_get _).symm
theorem main_params : (mainF frame ptrs).params = [] := by with_unfolding_all rfl
theorem main_body : (mainF frame ptrs).body = body := by with_unfolding_all rfl
theorem main_frame : (mainF frame ptrs).frame = frame "main" := by with_unfolding_all rfl

variable (sigs : String → Option (CType × List CType)) (call : String → List SV → Mem → Except Err (Option SV × Mem)) (st : FpStore)
def σ : PEnv := ((mainF frame ptrs).env sigs call [] st).enter
theorem σ_n : (σ frame ptrs sigs call st).ids "n" = some (.obj (.int .uint) {} (ptrs "n")) := by with_unfolding_all rfl
theorem cond_ok (m : Mem) : pcval .lp64 (σ frame ptrs sigs call st) m (.const (.int 1 .int)) = .ok (1, m) := by with_unfolding_all rfl
theorem blk (m : Mem) : lalloc .lp64 (tagsI .lp64 (σ frame ptrs sigs call st) body).tags m (blockTys .lp64 (σ frame ptrs sigs call st) body) = some (m, []) := by with_unfolding_all rfl
theorem ident_ok (m : Mem) : qrun .lp64 (σ frame ptrs sigs call st) m (.ident "n") = .ok (.ptr (ptrs "n"), m, {}) := by with_unfolding_all rfl
theorem ident_ty : qty .lp64 (σ frame ptrs sigs call st) (.ident "n") = some (.lv (.int .uint) {}) := by with_unfolding_all rfl
theorem body_ok {m m' : Mem} {v : SV}
    (h : qupd .lp64 (σ frame ptrs sigs call st) (.int .uint) .add .int true m (ptrs "n") (.int 1) = .ok (v, m')) :
    peff .lp64 (σ frame ptrs sigs call st) m (.postfix false (.ident "n")) = .ok m' := by
  have h0 : qrun .lp64 (σ frame ptrs sigs call st) m (.postfix false (.ident "n")) =
      .ok (v, m', ⟨[⟨ptrs "n", 4, none⟩], [⟨ptrs "n", 4, none⟩], [⟨ptrs "n", 4, none⟩]⟩) := by
    rw [qrun.eq_def]
    simp only [ident_ty, vkind]
    unfold qstore
    simp only [ident_ok, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
    rw [show (SV.ptr (ptrs "n")).toPtr = ptrs "n" from rfl, h]
    rfl
  unfold peff
  show ((qrun .lp64 (σ frame ptrs sigs call st) m (.postfix false (.ident "n")) >>= _).map _ : Except Err Mem) = _
  rw [h0]
  rfl

theorem turn_ok (m : Mem) {x : Int} (h : IntObj .lp64 m .uint (ptrs "n") x) :
    ∃ m', Turns .lp64 (σ frame ptrs sigs call st) (some (.const (.int 1 .int))) none (.expr (some (.postfix false (.ident "n")))) 1 m m' ∧
      ∃ y, IntObj .lp64 m' .uint (ptrs "n") y := by
  obtain ⟨z, hz⟩ : ∃ z, arithE .lp64 .add .uint .int x 1 = .ok z := ⟨_, rfl⟩
  obtain ⟨m', h1, h2⟩ := h.store (y := DataModel.lp64.convert .uint z) (by decide) (by decide) (DataModel.convert_inRange _ _ _ (by decide))
  have hq : qupd .lp64 (σ frame ptrs sigs call st) (.int .uint) .add .int true m (ptrs "n") (.int 1) = .ok (.int x, m') := by
    unfold qupd
    simp only [readSV_plain (k := .uint) rfl, h.value, Except.map, bind, Except.bind, SV.num, SV.toInt, hz, h1, pure, Except.pure, ite_true]
  exact ⟨m', .next (cond_ok ..) (by decide) (.run (.expr (body_ok _ _ _ _ _ hq)) (.pass fun _ _ e => by cases e)) (by decide) rfl .zero, _, h2⟩

/-- The program makes every number of turns, from every memory in which `n` can be read and written. -/
theorem count_reaches {P : LProg} (hf : P.funs "main" = some (mainF frame ptrs)) {m : Mem} {x : Int}
    (hroom : m.frames + frame "main" ≤ P.room) (h : IntObj .lp64 m .uint (ptrs "n") x) (n : Nat) :
    ∃ m', P.Reaches .lp64 m n m' := by
  refine LProg.reaches_of_inv (fun m => ∃ x, IntObj .lp64 m .uint (ptrs "n") x) (fun k m' ht => ?_)
    (m0 := { m with frames := m.frames + frame "main" }) ⟨x, h.wf, h.place, h.value⟩ (fun m ⟨x, h⟩ => turn_ok frame ptrs P.sigs (fun _ _ _ => .error .unseq) P.fst m h) n
  refine ⟨0, fun _ _ _ => .error .unseq, _, (fun _ _ _ _ h => by cases h), hf, main_params .., by rw [main_frame]; exact hroom, ?_⟩
  rw [main_body, main_frame]
  exact .block (blk ..) (.loop (.while ht))

theorem init_ok (m : Mem) : linitObjs .lp64 ptrs (unit frame ptrs).2 m = .ok m := by with_unfolding_all rfl
theorem protect_ok (m : Mem) : lprotect ptrs (unit frame ptrs).2 m = m := by with_unfolding_all rfl
theorem n_obj : ∃ o ∈ (unit frame ptrs).2, o.name = "n" ∧ o.ty = .int .uint ∧ ∀ a, o.al a = a :=
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by with_unfolding_all rfl, by with_unfolding_all rfl, fun a => Nat.lcm_one_right a⟩

/-- An object of type `unsigned int` that is zero when the program starts holds 0 (§6.7.9p10). -/
theorem zero_obj {os : List LObj} {m : Mem} (hw : m.WF) (h : ZeroObjs .lp64 os ptrs m) {o : LObj} (ho : o ∈ os)
    (ht : o.ty = .int .uint) (ha : ∀ a, o.al a = a) : IntObj .lp64 m .uint (ptrs o.name) 0 := by
  obtain ⟨id, a, sz, al, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h.1 o ho
  rw [ht] at h4
  cases h4
  rw [ha] at h10
  rw [show DataModel.lp64.sizeOf .uint = 4 from rfl] at h5 h6 h10
  rw [show max 4 1 = 4 from rfl] at h10
  have hc : m.check (ptrs o.name) 4 4 = .ok (id, 0) := by
    unfold Mem.check
    simp only [h1, h2, h8, h7, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega), h3, Nat.sub_self]
  refine ⟨hw, ⟨id, 0, a, hc, h2, h9⟩, ?_⟩
  unfold readInt Mem.loadBytes
  rw [show DataModel.lp64.sizeOf .uint = 4 from rfl]
  simp only [hc, h2, h6, bind, Except.bind]
  rfl

/-! ## The program -/

/-- **The program runs forever.** Whatever the devices answer, the process that the executable makes never fails and does not terminate. -/
theorem count_forever {ly : Layout} {fpFuel : Nat} {o : Compiled} {P : LProg} {m : Mem}
    (h : startSource .rv64 "count.c" tu ly fpFuel = .ok (o, P, m)) {img : Rv.Elf.Image} {s : Rv.State}
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input) :
    let L := Rv.eflts ((o.cfg .rv64).withInput I)
    L.Safe s ∧ L.Diverges s ∧ ∀ x tr, ¬ L.Terminates s x tr := by
  have ht : Target.rv64 ∈ Target.all := List.mem_cons_self
  obtain ⟨ptrs, fs, os, m0, m1, h1, h2, h3, h4, h5, rfl, h6⟩ := startSource_facts ht h
  have hu : (fs, os) = unit o.pf.frame ptrs := Option.some.inj (h1.symm.trans (unit_ok o.pf.frame ptrs))
  obtain rfl : fs = (unit o.pf.frame ptrs).1 := congrArg (·.1) hu
  obtain rfl : os = (unit o.pf.frame ptrs).2 := congrArg (·.2) hu
  have h5 : m1 = m0 := Except.ok.inj (h5.symm.trans (init_ok o.pf.frame ptrs m0))
  subst h5
  rw [protect_ok] at h h6
  obtain ⟨ob, ho, hn, hty, ha⟩ := n_obj o.pf.frame ptrs
  have hz := zero_obj ptrs h3 h4 (List.mem_append_left _ ho) hty ha
  rw [hn] at hz
  have hm := main_ok o.pf.frame ptrs
  have hr := fun n => count_reaches o.pf.frame ptrs (P := P) (by rw [h2]; exact hm) (by rw [← main_frame o.pf.frame ptrs]; exact h6 _ hm) hz n
  obtain ⟨a, b, c, -⟩ := startSource_loop ht h hp hs I hr
  exact ⟨a, b, c⟩

/-- The same from the text of the file, where the parser gives the tree `tu`. -/
theorem count_file {ly : Layout} {fpFuel : Nat} {o : Compiled} {P : LProg} {m : Mem}
    (hparse : Id.run (safecc.Front.parseFile .rv64 (fun _ => (none : Option String)) "count.c" src) = .ok tu)
    (h : startFile .rv64 (fun _ => none) "count.c" src ly fpFuel = .ok (o, P, m)) {img : Rv.Elf.Image} {s : Rv.State}
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input) :
    let L := Rv.eflts ((o.cfg .rv64).withInput I)
    L.Safe s ∧ L.Diverges s ∧ ∀ x tr, ¬ L.Terminates s x tr := by
  unfold startFile at h
  rw [hparse] at h
  exact count_forever h hp hs I

end LoopTests
