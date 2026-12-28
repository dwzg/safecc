-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndLoop
import safecc.Front.Sem.LoopInv
import safecc.Front.Sem.LoopEval

/-!
# A program that runs forever

`static unsigned n; int main(void) { while (1) n++; }` on RV64, and the same with `unsigned long long` on RV32, where the compiler makes
of the integer a structure of two words (`Wide.forTarget_behaves`). The hypothesis of the theorem on programs that do not return
(`runFile_loop_spec`), a memory after every number of turns, is proved here for all numbers, with an invariant: `n` can be read and written
(`count_reaches`). So the process that the executable makes never fails and never terminates (`count_forever`, `count_file`).

What the unit means is computed for any frame sizes and any addresses of the objects, by the kernel. The executable is not: that `startSource` gives one is a
hypothesis, and so is, for the text of the file, that the parser gives the tree `tu`, since the kernel cannot run the parser. Both are checked by a run
below, as in `Overview.lean`.
-/

namespace LoopTests

open safecc safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Compiler

/-- The two programs. -/
inductive Prog
  | word
  | wide

namespace Prog

def t : Prog → Target
  | word => .rv64
  | wide => .rv32

/-- The type of `n`. -/
def k : Prog → IntKind
  | word => .uint
  | wide => .ullong

def dm (c : Prog) : DataModel := c.t.dataModel

/-- The size of `n`. -/
def size : Prog → Nat
  | word => 4
  | wide => 8

/-- The type specifiers of `n` (§6.7.2). -/
def specs : Prog → List String
  | word => ["unsigned"]
  | wide => ["unsigned", "long", "long"]

theorem target (c : Prog) : c.t ∈ Target.all := by
  cases c
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

end Prog

/-- The text of the file. -/
def src (c : Prog) : String := "static " ++ " ".intercalate c.specs ++ " n;\nint main(void) { while (1) n++; }\n"

open Ast in
/-- The body of `main`. -/
def body : List BlockItem := [.stmt 2 (.while (.const (.int 1 .int)) (.expr (some (.postfix false (.ident "n")))))]

open Ast in
/-- The syntax tree of the file. -/
def tu (c : Prog) : TransUnit :=
  [.decl 1 (.decl (.storage "static" :: c.specs.map .prim) [⟨.mk [] (.ident "n"), none⟩]),
   .fn 2 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) [] body]

-- The trees are those that the parser gives for the texts.
#eval show IO Unit from do
  for c in [Prog.word, .wide] do
    match Id.run (safecc.Front.parseFile c.t (fun _ => (none : Option String)) "count.c" (src c)) with
    | .ok u => unless u.tree.yield == (tu c).tree.yield do throw (IO.userError "the syntax tree is not that of the text")
    | .error e => throw (IO.userError e)

-- The compiler takes the programs, and `main` gets to a memory after 1000 turns by the evaluator.
#guard [Prog.word, .wide].all fun c => (startSource c.t "count.c" (tu c) {} 100).isOk
#guard [Prog.word, .wide].all fun c => match startFile c.t (fun _ => none) "count.c" (src c) {} 100 with
  | .ok (_, P, m) =>
    match P.funs "main" with
    | some f => (evalTurns c.dm 10 ((f.env P.sigs (fun _ _ _ => .error .unseq) [] P.fst P.pf).enter) (some (.const (.int 1 .int))) none
        (.expr (some (.postfix false (.ident "n")))) 1000 m).isSome
    | none => false
  | .error _ => false
-- The second one has integers that the target has no registers for.
#guard match Elab.elabProgram .rv32 [("count.c", tu .wide)] with
  | .ok p => Wide.changes .rv32 p
  | .error _ => false

/-! ## What the unit means -/

variable (c : Prog)

theorem read_ok (frame : String → Nat) (ptrs : String → Pointer) :
    (lunit c.dm frame ptrs { ids := fun _ => none } (Ast.splitUnit (tu c))).isSome = true := by
  cases c <;> with_unfolding_all rfl

def unit (frame : String → Nat) (ptrs : String → Pointer) : List (String × LFun) × List LObj :=
  (lunit c.dm frame ptrs { ids := fun _ => none } (Ast.splitUnit (tu c))).get (read_ok c frame ptrs)

theorem unit_ok (frame : String → Nat) (ptrs : String → Pointer) :
    lunit c.dm frame ptrs { ids := fun _ => none } (Ast.splitUnit (tu c)) = some (unit c frame ptrs) := (Option.some_get _).symm

variable (frame : String → Nat) (ptrs : String → Pointer)
theorem main_some : ((unit c frame ptrs).1.lookup "main").isSome = true := by cases c <;> with_unfolding_all rfl
def mainF : LFun := ((unit c frame ptrs).1.lookup "main").get (main_some c frame ptrs)
theorem main_ok : (unit c frame ptrs).1.lookup "main" = some (mainF c frame ptrs) := (Option.some_get _).symm
theorem main_params : (mainF c frame ptrs).params = [] := by cases c <;> with_unfolding_all rfl
theorem main_body : (mainF c frame ptrs).body = body := by cases c <;> with_unfolding_all rfl
theorem main_frame : (mainF c frame ptrs).frame = frame "main" := by cases c <;> with_unfolding_all rfl

variable (sigs : String → Option (CType × List CType)) (call : String → List SV → Mem → Except Err (Option SV × Mem)) (st : FpStore) (dv : Platform)
def σ : PEnv := ((mainF c frame ptrs).env sigs call [] st dv).enter
theorem σ_n : (σ c frame ptrs sigs call st dv).ids "n" = some (.obj (.int c.k) {} (ptrs "n")) := by cases c <;> with_unfolding_all rfl
theorem cond_ok (m : Mem) : pcval c.dm (σ c frame ptrs sigs call st dv) m (.const (.int 1 .int)) = .ok (1, m) := by cases c <;> with_unfolding_all rfl
theorem blk (m : Mem) : lalloc c.dm (tagsI c.dm (σ c frame ptrs sigs call st dv) body).tags m (blockTys c.dm (σ c frame ptrs sigs call st dv) body) = some (m, []) := by cases c <;> with_unfolding_all rfl
theorem ident_ok (m : Mem) : qrun c.dm (σ c frame ptrs sigs call st dv) m (.ident "n") = .ok (.ptr (ptrs "n"), m, {}) := by cases c <;> with_unfolding_all rfl
theorem ident_ty : qty c.dm (σ c frame ptrs sigs call st dv) (.ident "n") = some (.lv (.int c.k) {}) := by cases c <;> with_unfolding_all rfl
theorem body_ok {m m' : Mem} {v : SV}
    (h : qupd c.dm (σ c frame ptrs sigs call st dv) (.int c.k) .add .int true m (ptrs "n") (.int 1) = .ok (v, m')) :
    peff c.dm (σ c frame ptrs sigs call st dv) m (.postfix false (.ident "n")) = .ok m' := by
  have h0 : qrun c.dm (σ c frame ptrs sigs call st dv) m (.postfix false (.ident "n")) =
      .ok (v, m', ⟨[⟨ptrs "n", c.size, none⟩], [⟨ptrs "n", c.size, none⟩], [⟨ptrs "n", c.size, none⟩]⟩) := by
    rw [qrun.eq_def]
    simp only [ident_ty, vkind]
    unfold qstore
    simp only [ident_ok, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
    rw [show (SV.ptr (ptrs "n")).toPtr = ptrs "n" from rfl, h]
    cases c <;> rfl
  unfold peff
  show ((qrun c.dm (σ c frame ptrs sigs call st dv) m (.postfix false (.ident "n")) >>= _).map _ : Except Err Mem) = _
  rw [h0]
  cases c <;> rfl

theorem turn_ok (m : Mem) {x : Int} (h : IntObj c.dm m c.k (ptrs "n") x) :
    ∃ m', Turns c.dm (σ c frame ptrs sigs call st dv) (some (.const (.int 1 .int))) none (.expr (some (.postfix false (.ident "n")))) 1 m m' ∧
      ∃ y, IntObj c.dm m' c.k (ptrs "n") y := by
  obtain ⟨z, hz⟩ : ∃ z, arithE c.dm .add c.k .int x 1 = .ok z := by cases c <;> exact ⟨_, rfl⟩
  obtain ⟨m', h1, h2⟩ := h.store (y := c.dm.convert c.k z) (by cases c <;> decide) (by cases c <;> decide) (DataModel.convert_inRange _ _ _ (by cases c <;> decide))
  have hq : qupd c.dm (σ c frame ptrs sigs call st dv) (.int c.k) .add .int true m (ptrs "n") (.int 1) = .ok (.int x, m') := by
    unfold qupd
    simp only [readSV_plain (k := c.k) (by cases c <;> rfl), h.value, Except.map, bind, Except.bind, SV.num, SV.toInt, hz, h1, pure, Except.pure, ite_true]
  exact ⟨m', .next (cond_ok ..) (by decide) (.run (.expr (body_ok _ _ _ _ _ _ _ hq)) (.pass fun _ _ e => by cases e)) (by decide) rfl .zero, _, h2⟩

/-- The program makes every number of turns, from every memory in which `n` can be read and written. -/
theorem count_reaches {P : LProg} (hf : P.funs "main" = some (mainF c frame ptrs)) {m : Mem} {x : Int}
    (hroom : m.frames + frame "main" ≤ P.room) (h : IntObj c.dm m c.k (ptrs "n") x) (n : Nat) :
    ∃ m', P.Reaches c.dm m n m' := by
  refine LProg.reaches_of_inv (fun m => ∃ x, IntObj c.dm m c.k (ptrs "n") x) (fun k m' ht => ?_)
    (m0 := { m with frames := m.frames + frame "main" }) ⟨x, h.wf, h.place, h.value⟩ (fun m ⟨x, h⟩ => turn_ok c frame ptrs P.sigs (fun _ _ _ => .error .unseq) P.fst P.pf m h) n
  refine ⟨0, 0, fun _ _ _ => .error .unseq, _, (fun _ _ _ _ h => by cases h), hf, main_params .., by rw [main_frame]; exact hroom, ?_⟩
  rw [main_body, main_frame]
  exact .block (blk ..) (.loop (.while ht))

theorem init_ok (m : Mem) : linitObjs c.dm ptrs (unit c frame ptrs).2 m = .ok m := by cases c <;> with_unfolding_all rfl
theorem protect_ok (m : Mem) : lprotect ptrs (unit c frame ptrs).2 m = m := by cases c <;> with_unfolding_all rfl
theorem n_obj : ∃ o ∈ (unit c frame ptrs).2, o.name = "n" ∧ o.ty = .int c.k ∧ ∀ a, o.al a = a := by
  cases c <;>
    exact ⟨_, List.mem_cons_self, by with_unfolding_all rfl, by with_unfolding_all rfl, fun a => Nat.lcm_one_right a⟩

/-- An object of the type of `n` that is zero when the program starts holds 0 (§6.7.9p10). -/
theorem zero_obj {os : List LObj} {m : Mem} (hw : m.WF) (h : ZeroObjs c.dm os ptrs m) {o : LObj} (ho : o ∈ os)
    (ht : o.ty = .int c.k) (ha : ∀ a, o.al a = a) : IntObj c.dm m c.k (ptrs o.name) 0 := by
  obtain ⟨id, a, sz, al, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h.1 o ho
  rw [ht] at h4
  cases h4
  rw [ha] at h10
  have hs : c.dm.sizeOf c.k = c.size ∧ 0 < c.size := by cases c <;> decide
  obtain ⟨hs, hpos⟩ := hs
  rw [hs] at h5 h6 h10
  rw [Nat.max_eq_left (by omega)] at h10
  have hc : m.check (ptrs o.name) c.size c.size = .ok (id, 0) := by
    unfold Mem.check
    simp only [h1, h2, h8, h7, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega), h3, Nat.sub_self]
  refine ⟨hw, ⟨id, 0, a, by rw [hs]; exact hc, h2, h9⟩, ?_⟩
  unfold readInt Mem.loadBytes
  rw [hs]
  simp only [hc, h2, h6, bind, Except.bind]
  cases c <;> rfl

/-! ## The program -/

/-- **The program runs forever.** Whatever the devices answer, the process that the executable makes never fails and does not terminate. -/
theorem count_forever {ly : Layout} {fpFuel : Nat} {o : Compiled} {P : LProg} {m : Mem}
    (h : startSource c.t "count.c" (tu c) ly fpFuel = .ok (o, P, m)) {img : Rv.Elf.Image} {s : Rv.State}
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input) :
    let L := Rv.eflts ((o.cfg c.t).withInput I)
    L.Safe s ∧ L.Diverges s ∧ ∀ x tr, ¬ L.Terminates s x tr := by
  have ht := c.target
  obtain ⟨ptrs, fs, os, m0, m1, h1, h2, h3, h4, h5, rfl, h6⟩ := startSource_facts ht h
  have hu : (fs, os) = unit c o.pf.frame ptrs := Option.some.inj (h1.symm.trans (unit_ok c o.pf.frame ptrs))
  obtain rfl : fs = (unit c o.pf.frame ptrs).1 := congrArg (·.1) hu
  obtain rfl : os = (unit c o.pf.frame ptrs).2 := congrArg (·.2) hu
  have h5 : m1 = m0 := Except.ok.inj (h5.symm.trans (init_ok c o.pf.frame ptrs m0))
  subst h5
  rw [protect_ok] at h h6
  obtain ⟨ob, ho, hn, hty, ha⟩ := n_obj c o.pf.frame ptrs
  have hz := zero_obj c ptrs h3 h4 (List.mem_append_left _ ho) hty ha
  rw [hn] at hz
  have hm := main_ok c o.pf.frame ptrs
  have hr := fun n => count_reaches c o.pf.frame ptrs (P := P.withInput I) (by show P.funs "main" = _; rw [h2]; exact hm) (by rw [← main_frame c o.pf.frame ptrs]; exact h6 _ hm) hz n
  obtain ⟨a, b, c, -⟩ := startSource_loop ht h hp hs I hr
  exact ⟨a, b, c⟩

/-- The same from the text of the file, where the parser gives the tree `tu`. -/
theorem count_file {ly : Layout} {fpFuel : Nat} {o : Compiled} {P : LProg} {m : Mem}
    (hparse : Id.run (safecc.Front.parseFile c.t (fun _ => (none : Option String)) "count.c" (src c)) = .ok (tu c))
    (h : startFile c.t (fun _ => none) "count.c" (src c) ly fpFuel = .ok (o, P, m)) {img : Rv.Elf.Image} {s : Rv.State}
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input) :
    let L := Rv.eflts ((o.cfg c.t).withInput I)
    L.Safe s ∧ L.Diverges s ∧ ∀ x tr, ¬ L.Terminates s x tr := by
  unfold startFile at h
  rw [hparse] at h
  exact count_forever c h hp hs I

/-! ## A loop that drives a device

tests/Device/forever/beat.c writes to a UART in every turn. The evaluator gives the memory after 12 turns, with the accesses; by
`evalTurns_sound` it is one that the program comes to (`Turns`). The bytes for the UART are the beginning of what the executable
prints under QEMU (scripts/difftest-run.sh compares with the same file). -/

def beat : String := include_str "../tests/Device/forever/beat.c"
def beatOut : String := include_str "../tests/Device/forever/beat.out"

/-- The UART of the `virt` machine of QEMU, idle: its status register reads 0x60. -/
def uart (x : Int) : Layout :=
  { top := 0x82000000, devices := [(0x10000000, 8)], accepts := fun a n => n == 1 && decide (0x10000000 ≤ a ∧ a < 0x10000008), input := fun _ _ _ => x }

/-- The bytes written to the UART in the first `n` turns of the loop, which is the last statement of `main`. -/
def beats (t : Target) (x : Int) (n : Nat) : Option String :=
  match startFile t (fun _ => none) "beat.c" beat (uart x) 100 with
  | .ok (o, P, m) =>
    match P.funs "main" with
    | some f =>
      match f.body with
      | [.stmt _ (.while c b)] =>
        (evalTurns t.dataModel 200 ((f.env P.sigs (evalCalls t.dataModel P (fun _ => .unseq) 200 8) [] P.fst P.pf).enter) (some c) none b n
          { m with frames := m.frames + f.frame }).map fun m' =>
          String.ofList ((deviceEvents o.pf m'.events.reverse).filterMap fun e => match e with
            | .vwrite 0x10000000 1 v => some (Char.ofNat v.toNat)
            | _ => none)
      | _ => none
    | none => none
  | .error _ => none

#guard [Target.rv64, Target.rv32].all fun t => beats t 0x60 12 == some beatOut
-- With other answers of the status register the same loop writes something else: the control flow is that of the input.
#guard [Target.rv64, Target.rv32].all fun t => (beats t 0x61 12).isSome && beats t 0x61 12 != some beatOut

/-! ## A loop in a function that `main` calls

In tests/Device/forever/schedule.c the loop is a `do` statement in an `if` statement of a function with parameters, two calls deep. By
`evalReaches_sound` the program comes to the memories that `evalReaches` gives (`LProg.Reaches`), which is what `runFile_loop_spec` asks for. -/

/-- The bytes written to the UART up to turn `n` of the loop that the program comes to. -/
def written (t : Target) (file : String) (n e : Nat) : Option String :=
  match startFile t (fun _ => none) "loop.c" file (uart 0x60) 100 with
  | .ok (o, P, m) =>
    (evalReaches t.dataModel P 100 e m n).map fun m' =>
      String.ofList ((deviceEvents o.pf m'.events.reverse).filterMap fun e => match e with
        | .vwrite 0x10000000 1 v => some (Char.ofNat v.toNat)
        | _ => none)
  | .error _ => none

def schedule : String := include_str "../tests/Device/forever/schedule.c"
def scheduleOut : String := include_str "../tests/Device/forever/schedule.out"

-- The first turn of a `do` statement comes after its body: 11 turns are 12 executions of it, and two lines.
#guard [Target.rv64, Target.rv32].all fun t =>
  (written t schedule 11 3).any fun w => w.length == 25 && w == String.ofList (scheduleOut.toList.take 25)
-- The loop is two calls deep.
#guard (written .rv64 schedule 11 1).isNone
-- The same evaluator on the program with the loop in `main`.
#guard [Target.rv64, Target.rv32].all fun t => written t beat 12 0 == some beatOut

/-- A program with one statement in `main` that is not a loop itself. -/
def small (s : String) : String :=
  "static volatile unsigned char *const u = (volatile unsigned char *)0x10000000;\n" ++
  "static void out(unsigned char c) { *u = c; }\nstatic void f(unsigned char c) { L: while (c) { out(c); if (c == 'd') c = 'a'; else c++; } }\n" ++
  "static int g(int d) { if (d) { out('g'); g(d - 1); } else for (;;) out('.'); return 0; }\nint main(void) { " ++ s ++ " }\n"

#guard written .rv64 (small "f('b');") 5 1 == some "bcdab"
#guard written .rv64 (small "int i = 0; if (i) f('c'); else f('a');") 3 1 == some "abc"
#guard written .rv64 (small "int i = 0; if (!i) again: { f('a'); }") 3 1 == some "abc"
#guard written .rv64 (small "g(3);") 2 4 == some "ggg.."
-- A finite loop before the last is no turn of it.
#guard written .rv64 (small "for (int i = 0; i < 3; i++) out('0' + i); f('a');") 2 1 == some "012ab"
-- A call that does not come to a loop, or a loop that ends, gives no turns beyond it.
#guard (written .rv64 (small "out('a');") 1 3).isNone
#guard (written .rv64 (small "f(0);") 1 3).isNone

end LoopTests
