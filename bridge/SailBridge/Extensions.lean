-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp

/-!
# Extension checks the decoder makes

The Sail decoder asks `currentlyEnabled` whether an extension is enabled
before it tries some encodings, whatever the word. These lemmas say what
those checks do on a bridge state: they read registers only, so they leave
the state alone, and `Zihintpause`, which the model's hart supports, is
enabled. Whether `Zicfilp` is enabled depends on the privilege and the
configuration registers; the decoding of the instructions safecc emits
does not depend on it.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem run_zihintpause (σ : SState) :
    run (currentlyEnabled .Ext_Zihintpause) σ = .ok (true, σ) := by
  simp only [currentlyEnabled, hartSupports]; rfl

theorem run_zicfilp (σ : SState) : ∃ b, run (currentlyEnabled .Ext_Zicfilp) σ = .ok (b, σ) := by
  simp only [currentlyEnabled, hartSupports, andM, toBool, run_bind, run_readReg, run_pure,
    except_bind_ok, get_xLPE, read_senvcfg, read_henvcfg, inVirtualPrivilege]
  repeat
    first
    | exact ⟨_, rfl⟩
    | rw [get_xLPE.eq_def]
    | (rw [run_readReg]; simp only [except_bind_ok])
    | split
    | simp only [run_bind, run_pure, except_bind_ok, currentlyEnabled, hartSupports, andM, toBool,
        read_senvcfg, read_henvcfg, inVirtualPrivilege]

end SailBridge
