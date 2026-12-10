-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Version
import safecc.C.ImplDefined
import safecc.Target
/-!
# safecc

This is the root of the verified library. Every declaration under `safecc`
must pass `lake lint`: no `unsafe`, `partial`, `opaque`, `@[extern]`,
`@[implemented_by]` or user axioms, and only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) may appear. See `CONTRIBUTING.md`.
-/
