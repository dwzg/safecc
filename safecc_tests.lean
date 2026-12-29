-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc_tests.ImplDefined
import safecc_tests.Types
import safecc_tests.Integers
import safecc_tests.Memory
import safecc_tests.KernelRun
import safecc_tests.Volatile
import safecc_tests.Placement
import safecc_tests.Simplify
import safecc_tests.Fold
import safecc_tests.Allocate
import safecc_tests.Rv
import safecc_tests.Encode
import safecc_tests.Emit
import safecc_tests.Elf
import safecc_tests.Lex
import safecc_tests.Preprocess
import safecc_tests.Macros
import safecc_tests.Directives
import safecc_tests.Files
import safecc_tests.Token
import safecc_tests.Phase7
import safecc_tests.Parse
import safecc_tests.Scopes
import safecc_tests.Refused
import safecc_tests.Elab
import safecc_tests.Checked
import safecc_tests.Safe
import safecc_tests.Bound
import safecc_tests.Guard
import safecc_tests.Wide
import safecc_tests.WideHelpers
import safecc_tests.Link
import safecc_tests.Ieee
import safecc_tests.Float
import safecc_tests.FpHelpers
import safecc_tests.FpStore
import safecc_tests.Sem
import safecc_tests.EndToEnd
import safecc_tests.EndToEndWide
import safecc_tests.Overview
import safecc_tests.Loops
import safecc_tests.Surface
import safecc_tests.Witness
/-!
# safecc tests

`lake test` builds this library. A failing `#guard` or `example` is a build
error.
-/
