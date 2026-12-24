-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge

/-!
The bridge's theorems assume a memory map: `MainAt` (main memory that is
readable, writable and executable) and `ClintAt` (the CLINT can be read and
written). This check, run by `scripts/bridge.sh` for both widths, shows
that the memory map the model is configured with satisfies them: main
memory is `[2^31, 2^32)`. The regions are those `sail_model_init` writes
to `pma_regions`; the attributes the bridge does not ask about are left
arbitrary.
-/

namespace SailBridge

open_model

/-- The regions of the model's configuration: a ROM, the devices and main
memory, with `rom`, `io` and `ram` for the attributes. -/
def defaultMap (rom io ram : PMA) : List PMA_Region :=
  [{ base := 0x1000#64, size := 0x1000#64, attributes := rom, include_in_device_tree := false },
   { base := 0x2000000#64, size := 0x10000000#64, attributes := io, include_in_device_tree := false },
   { base := 0x80000000#64, size := 0x80000000#64, attributes := ram, include_in_device_tree := true }]

/-- Bounds of closed regions; their attributes are variables, which
`decide` would not accept. -/
macro "bounds" : tactic => `(tactic| first | decide | (dsimp only; decide))

theorem mainAt_default (rom io ram : PMA) (hr : ram.readable = true) (hw : ram.writable = true)
    (hx : ram.executable = true) (hm : ram.misaligned_exceptions.load_store = none) :
    MainAt (defaultMap rom io ram) (2 ^ 31) (2 ^ 32) :=
  .cons _ (.cons _ (.head [] (by bounds) hr hw hx hm) (by bounds) (by bounds)) (by bounds) (by bounds)

theorem clintAt_default (rom io ram : PMA) (hr : io.readable = true) (hw : io.writable = true) :
    ClintAt (defaultMap rom io ram) :=
  .cons _ (.head _ (by bounds) (by bounds) (by bounds) hr hw) (by bounds)

#assert_std_axioms mainAt_default
#assert_std_axioms clintAt_default

end SailBridge
