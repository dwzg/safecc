-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Allocate

/-!
# The allocation validator

`Allocate.check` accepts an allocation only if no temporary is overwritten
while live and no temporary live across a call is in a caller-saved
register.
-/

open safecc safecc.Compiler safecc.Compiler.Sel

namespace AllocateTests

/-- `t0 := 1; t1 := 2; t2 := t0 + t1; return t2`. -/
private def add : Graph :=
  { code := #[.op (.li 0 1) 1, .op (.li 1 2) 2, .op (.alu .add 2 0 1) 3,
              .ret (some 2)],
    entry := 0 }

-- `t2` may share `t0`'s register: `t0` is dead once `t2` is written.
#guard Allocate.check add #[10, 11, 10]
-- `t1` may not share it: `t0` is still live.
#guard !Allocate.check add #[10, 10, 12]
-- Reserved registers and the zero register are refused.
#guard !Allocate.check add #[30, 11, 10]
#guard !Allocate.check add #[0, 11, 10]
-- Stack slots are allowed.
#guard Allocate.check add #[32, 33, 10]

/-- `t0 := 1; t1 := &f; t2 := t1(); t3 := t0 + t2; return t3`. -/
private def call : Graph :=
  { code := #[.op (.li 0 1) 1, .op (.lfun 1 "f") 2, .op (.call 2 .void (.tmp 1) []) 3,
              .op (.alu .add 3 0 2) 4, .ret (some 3)],
    entry := 0 }

-- `t0` is live across the call: a callee-saved register or a slot is right,
-- an argument register is not.
#guard Allocate.check call #[8, 10, 10, 10]
#guard Allocate.check call #[32, 10, 10, 10]
#guard !Allocate.check call #[11, 10, 10, 10]

-- The allocator's own answers pass.
#guard Allocate.check add (Allocate.allocate add)
#guard Allocate.check call (Allocate.allocate call)

end AllocateTests
