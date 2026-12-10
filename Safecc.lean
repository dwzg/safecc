-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Safecc.Version
import Safecc.C.ImplDefined
import Safecc.Target
/-!
# safecc

This is the root of the verified library. Every declaration under `Safecc`
must pass `lake lint`: no `unsafe`, `partial`, `opaque`, `@[extern]`,
`@[implemented_by]` or user axioms, and only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) may appear. See `CONTRIBUTING.md`.
-/
