-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import LeanRV32D

/-!
# What the width decides: RV32

The bridge has one set of sources (`bridge/SailBridge`) and two builds of
them: `bridge/` against the Sail model for RV64, `bridge/rv32/` against
the one for RV32. Each build has its own version of this file, which says
what differs, as macros. A macro is replaced before elaboration, so a
theorem that mentions `XLEN` is a theorem about the numeral 32.

The two versions define the same names:
- `XLEN`: the width of the integer registers; `XMSB`: `XLEN - 1`;
  `XMSB_PRED`: `XLEN - 2`; `XLEN2`: twice `XLEN`; `XBYTES`: the bytes of a register;
- `PLEN`: the width of a physical address in the model
  (`physaddrbits_len`: 34 on RV32, for `Sv32`);
- `pbits% a`: the physical address of the virtual address `a` when
  translation is off, as the model has it: `a` extended with zeros;
  `pma_addr% a`: the physical address `a` with the 64 bits of the bounds
  of a PMA region;
- `access_width% n`: `n` is the number of bytes of a load or store;
  `clint_width% n` (a `Bool`) and `clint_width_prop% n` (a `Prop`): of an
  access to a register of the CLINT;
- `on_rv32% p`: the condition `p` on RV32, `True` on RV64. It marks the
  hypotheses that RV32 adds to a lemma;
- `cases_width h`, `cases_clint_width h`: cases on `h : access_width% n`
  and on `h : clint_width_prop% n`;
- `open_model`, `model% x`, `modelNs`: the namespace of the model.

See `docs/planning/13-bridge32.md`.
-/

namespace SailBridge

macro "XLEN" : term => `(32)
macro "XMSB" : term => `(31)
macro "XMSB_PRED" : term => `(30)
macro "XLEN2" : term => `(64)
macro "XBYTES" : term => `(4)
macro "PLEN" : term => `(34)

macro "pbits% " a:term:max : term => `(BitVec.setWidth 34 $a)
macro "pma_addr% " a:term:max : term => `(BitVec.setWidth 64 $a)

macro "access_width% " n:term:max : term => `($n = 1 ∨ $n = 2 ∨ $n = 4)
macro "clint_width% " n:term:max : term => `($n == 4)
macro "clint_width_prop% " n:term:max : term => `($n = 4)
macro "on_rv32% " p:term:max : term => `($p)

set_option hygiene false in
macro "cases_width " h:ident : tactic => `(tactic| rcases $h:ident with rfl | rfl | rfl)
set_option hygiene false in
macro "cases_clint_width " h:ident : tactic => `(tactic| subst $h:ident)

/-- The namespace of the model. -/
def modelNs : Lean.Name := `LeanRV32D

macro "open_model" : command => `(open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions)

/-- The model's constant `n`, where `n` alone would mean another. -/
macro "model% " n:ident : term => return Lean.mkIdent (modelNs ++ n.getId)

end SailBridge
