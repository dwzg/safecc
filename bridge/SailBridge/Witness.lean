-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Source

/-!
# The theorem about the Sail model says something

`runSource_sail` has hypotheses about the source file, about the executable
and about the model before its reset. An implication whose hypotheses nothing
meets says nothing, so here they are met, for two C programs, at the width of
this build:

* the kernel runs `runSource` and the reader of ELF files on the syntax
  trees of the programs (`decide +kernel`, no compiled code): the front end,
  the compiler and the semantics of C give 42 and 3;
* the model's memory map is the one it is configured with (`defaultMap`),
  with main memory at `[2^31, 2^32)`, and the kernel checks that the
  executables lie there;
* a state of the model is built from *any* state by loading an executable
  and setting the registers that `PreReset` names (`board`).

What is left as a hypothesis is `ReservationIdle`: the model leaves the
function that cancels a load reservation open, so no computation can say what
it does.

That the syntax trees are those of the C texts is checked by evaluation
(`#guard`), as the kernel does not run the preprocessor. For two more
programs (`srcSum`, `srcWide`) `runSource` itself is run by evaluation, as
they cost the kernel too much.
-/

set_option autoImplicit false

namespace SailBridge

open_model

/-! ## The memory map the model is configured with -/

/-- The regions `sail_model_init` writes to `pma_regions`: a ROM, the devices
and main memory. The attributes the bridge does not ask about are variables:
`rom`, `io` and `ram`. -/
def defaultMap (rom io ram : PMA) : List PMA_Region :=
  [{ base := 0x1000#64, size := 0x1000#64, attributes := rom, include_in_device_tree := false },
   { base := 0x2000000#64, size := 0x10000000#64, attributes := io, include_in_device_tree := false },
   { base := 0x80000000#64, size := 0x80000000#64, attributes := ram, include_in_device_tree := true }]

/-- Bounds of closed regions; their attributes are variables, which
`decide` would not accept. -/
macro "bounds" : tactic => `(tactic| first | decide | (dsimp only; decide))

theorem mainAt_default (rom io ram : PMA) (hr : ram.readable = true) (hw : ram.writable = true)
    (hx : ram.executable = true) :
    MainAt (defaultMap rom io ram) (2 ^ 31) (2 ^ 32) :=
  .cons _ (.cons _ (.head [] (by bounds) hr hw hx) (by bounds) (by bounds)) (by bounds) (by bounds)

theorem clintAt_default (rom io ram : PMA) (hr : io.readable = true) (hw : io.writable = true) :
    ClintAt (defaultMap rom io ram) :=
  .cons _ (.head _ (by bounds) (by bounds) (by bounds) hr hw) (by bounds)

/-- Attributes of a region that can be read and written, executed or not, and
raises an exception for every misaligned load or store. -/
def rw (x : Bool) : PMA :=
  { (default : PMA) with
    readable := true, writable := true, executable := x
    misaligned_exceptions := { (default : PMAMisalignedExceptions) with
      load_store := some .AlignmentException } }

/-- The default map, with these attributes. -/
def map0 : List PMA_Region := defaultMap default (rw false) (rw true)

/-! ## A state of the model with an executable loaded -/

/-- Any state `σ0` of the model, with the memory map `map0`, the image `img`
loaded, and the registers of `PreReset` as the model initializes them, on
hart 0. -/
noncomputable def board (img : safecc.Rv.Elf.Image) (σ0 : SState) : SState :=
  { ((((((σ0.write .pma_regions map0).write .pc_reset_address (BitVec.ofNat XLEN img.entry)).write
      .triggers (vectorInit trig_reset_val)).write .written_trigger_index none).write
      .htif_tohost_base none).write .mseccfg 0#64).write .mhartid 0#XLEN with
    mem := fun a => ((img.mem a).getD 0).toBitVec }

/-- The model has a state: `board` starts from something. -/
theorem sState_nonempty : Nonempty SState := by
  have h : ∀ r : Register, Nonempty (RegisterType r) := by
    intro r; cases r <;> exact ⟨default⟩
  exact ⟨⟨fun _ => 0, fun r => Classical.choice (h r), fun _ => 0⟩⟩

theorem board_preReset (img : safecc.Rv.Elf.Image) (σ0 : SState) : PreReset (board img σ0) :=
  ⟨triggersOff_init, rfl, rfl, by show _get_Seccfg_PMM 0#64 = 0#2; decide, rfl⟩

/-- The segments of an image lie in `[2^31, 2^32)`, with its entry point. -/
def inRam (img : safecc.Rv.Elf.Image) : Bool :=
  decide (img.entry < 2 ^ XLEN) &&
    img.segs.all fun g => decide (2 ^ 31 ≤ g.vaddr) && decide (g.vaddr + g.memsz ≤ 2 ^ 32)

theorem board_loaded {img : safecc.Rv.Elf.Image} (h : inRam img = true) (σ0 : SState) :
    Loaded img (board img σ0) := by
  simp only [inRam, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, fun a b hb => ?_⟩
  · show (BitVec.ofNat XLEN img.entry).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  · show ((img.mem a).getD 0).toBitVec = _
    rw [hb]; rfl

theorem board_ram {img : safecc.Rv.Elf.Image} (h : inRam img = true) (σ0 : SState) :
    InMainMemory img ((board img σ0).read .pma_regions) := by
  refine ⟨2 ^ 31, 2 ^ 32, by decide, by decide, mainAt_default _ _ _ rfl rfl rfl, fun a b hb => ?_⟩
  simp only [inRam, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold safecc.Rv.Elf.Image.mem at hb
  obtain ⟨g, hg, hb⟩ := List.exists_of_findSome?_eq_some hb
  have hr := h.2 g hg
  unfold safecc.Rv.Elf.Segment.byte? at hb
  split at hb
  · omega
  · cases hb

/-! ## Two programs -/

open safecc safecc.C safecc.Front safecc.Front.Sem safecc.Compiler

/-- The target of this build's width. -/
abbrev target : Target := if XLEN = 64 then .rv64 else .rv32

/-- The objects below `0x84000000` (`--top 0x84000000`), in the model's main
memory, and the model's CLINT as the device. -/
def ly : Layout := { top := 0x84000000, devices := [(clintBase, clintSize)], accepts := Clint.accepts }

private def lit (n : Nat) (k : IntKind := .int) : Ast.Expr := .const (.int n k)
private def mainD : Ast.Declarator :=
  .mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)

/-- A loop. -/
def srcLoop : String :=
  "int main(void) { int s = 0; while (s < 42) s += 14; return s; }
"

def tuLoop : Ast.TransUnit :=
  [.fn 1 [.prim "int"] mainD []
     [.decl 1 (.decl [.prim "int"] [⟨.mk [] (.ident "s"), some (.expr (lit 0))⟩]),
      .stmt 1 (.while (.binary .lt (.ident "s") (lit 42)) (.expr (some (.assign "+=" (.ident "s") (lit 14))))),
      .stmt 1 (.return (some (.ident "s")))]]

/-- A 64-bit integer: on RV32 the program is lowered (`Front.Wide`), and
functions of the lowering convert it to `int`. The value is
`5 * 2 ^ 32 + 3`. -/
def srcBig : String :=
  "static long long x = 21474836483LL;
int main(void) { return x; }
"

def tuBig : Ast.TransUnit :=
  [.decl 1 (.decl [.storage "static", .prim "long", .prim "long"]
     [⟨.mk [] (.ident "x"), some (.expr (lit 21474836483 .llong))⟩]),
   .fn 2 [.prim "int"] mainD [] [.stmt 2 (.return (some (.ident "x")))]]

/-- A loop over an initialized array, through a pointer and a call. The
kernel compiles and runs it too, but with 8 GB of memory, so this program is
run by evaluation only. -/
def srcSum : String :=
  "static int tab[4] = {1, 2, 3, 4};
static int sum(const int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
int main(void) { tab[0] = 5; return sum(tab, 4) * 3; }
"

/-- Arithmetic on a 64-bit integer with a carry into its high word, by
evaluation only: the functions of the lowering for it take the kernel
minutes to compile. -/
def srcWide : String :=
  "static unsigned long long x = 4294967295ULL;
int main(void) { x = x + 2; return (int)(x >> 32) + (int)x * 41; }
"

-- By evaluation: the trees spell the tokens of the texts, as the parser reads them.
#guard [(srcLoop, tuLoop), (srcBig, tuBig)].all fun (s, u) =>
  match Id.run (Front.parseFile target (fun _ => (none : Option String)) "main.c" s) with
  | .ok tu => tu.tree.yield == u.tree.yield
  | .error _ => false

/-- Whether `runSource` gives the value `x`, without an access to a device, and an executable that reads as
an image in `[2^31, 2^32)`. -/
def gives (r : Except SrcFail (Compiled × SV × Mem)) (x : Int) : Bool :=
  match r with
  | .ok (o, v, m') =>
    decide (v.toInt = x) && (Interp.deviceEvents o.pf m'.events.reverse).isEmpty && match safecc.Rv.Elf.parse o.file with
      | some img => inRam img
      | none => false
  | .error _ => false

-- By evaluation: `runSource` gives 42 for the texts of the other two programs.
#guard [srcSum, srcWide].all fun s =>
  match Id.run (Front.parseFile target (fun _ => (none : Option String)) "main.c" s) with
  | .ok tu => gives (runSource target "main.c" tu ly 60 4 4) 42
  | .error _ => false

/-- **An instance of `runSource_sail`** for every program for which `gives`
is computed: from any state `σ0` of the model with the executable loaded, the
model, reset and run by its loop, takes the trap of the call of `exit` with
the value `x`. -/
theorem exits_of_gives {tu : Ast.TransUnit} {fuel d fpFuel : Nat} {x : Int}
    (h : gives (runSource target "main.c" tu ly fuel d fpFuel) x = true) (hcr : ReservationIdle) :
    ∃ o v m' img, runSource target "main.c" tu ly fuel d fpFuel = .ok (o, v, m') ∧
      safecc.Rv.Elf.parse o.file = some img ∧
      ∀ σ0, ∃ σ1, run (reset ()) (board img σ0) = .ok ((), σ1) ∧
        ∃ k i no σ', sailAt 0 0 σ1 k = some (i, no, σ') ∧ ExitCall σ' (o.pf.halt + 4) x := by
  unfold gives at h
  split at h
  case h_2 => cases h
  rename_i o v m' hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨rfl, hd⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i img hi
  refine ⟨o, v, m', img, hr, hi, fun σ0 => ?_⟩
  obtain ⟨-, σ1, h1, k, i, no, σ', h2, h3, -⟩ := runSource_sail (by simp [target, Target.all]) rfl hr hi (board_loaded h σ0)
    (board_ram h σ0) (.clint rfl rfl (clintAt_default _ _ _ rfl rfl)) hcr (board_preReset img σ0) hd
  exact ⟨σ1, h1, k, i, no, σ', h2, h3⟩

set_option maxRecDepth 100000 in
/-- The kernel compiles and runs the first program. -/
theorem loop_gives : gives (runSource target "main.c" tuLoop ly 60 4 4) 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel compiles and runs the second program. -/
theorem big_gives : gives (runSource target "main.c" tuBig ly 60 4 4) 3 = true := by decide +kernel

/-- **`srcLoop` returns 42 on the Sail model.** -/
theorem loop_exits (hcr : ReservationIdle) :
    ∃ o v m' img, runSource target "main.c" tuLoop ly 60 4 4 = .ok (o, v, m') ∧
      safecc.Rv.Elf.parse o.file = some img ∧
      ∀ σ0, ∃ σ1, run (reset ()) (board img σ0) = .ok ((), σ1) ∧
        ∃ k i no σ', sailAt 0 0 σ1 k = some (i, no, σ') ∧ ExitCall σ' (o.pf.halt + 4) 42 :=
  exits_of_gives loop_gives hcr

/-- **`srcBig` returns 3 on the Sail model.** -/
theorem big_exits (hcr : ReservationIdle) :
    ∃ o v m' img, runSource target "main.c" tuBig ly 60 4 4 = .ok (o, v, m') ∧
      safecc.Rv.Elf.parse o.file = some img ∧
      ∀ σ0, ∃ σ1, run (reset ()) (board img σ0) = .ok ((), σ1) ∧
        ∃ k i no σ', sailAt 0 0 σ1 k = some (i, no, σ') ∧ ExitCall σ' (o.pf.halt + 4) 3 :=
  exits_of_gives big_gives hcr

end SailBridge
