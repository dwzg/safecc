# The implementation's own objects (C17 5.2.3)

*State: `.scratch`, `.wide`, `.unit` and `.place` are automatic objects of the function.*

Some assignments of the source are several steps in the core program. A bit-field is stored byte
by byte, or by a load and a store of its unit; `x += y` on a floating type is a call and a store; an
lvalue that has a side effect is evaluated once. Between the steps the elaborator keeps a value or an
address in an object that no program can name:

| Object | What it keeps | Declared by |
|---|---|---|
| `.scratch` | the new value of a bit-field, the right operand of `op=`, the old value of `x++` | `Ast.valueDecls` |
| `.wide` | the same, of type `long double` | `Ast.valueDecls` |
| `.unit` | the unit of a volatile bit-field between its load and its store | `Ast.valueDecls` |
| `.place` | the address of an lvalue that is evaluated once | `Ast.valueDecls` |
| `.kept0` to `.kept3` | such an address while the right operand calls functions or keeps addresses itself | `Ast.keepDecls` |

Until 2026-12-27 the first four had static storage duration, one of each for the program or the unit. That
was right as long as nothing runs between two steps: the elaborator puts no call there. But a handler
of an interrupt or a signal can run there. §5.2.3 asks for functions that "may be interrupted at any
time by a signal, or may be called by a signal handler, or both, with no alteration to earlier, but
still active, invocations' control flow, return values, or objects with automatic storage duration".
A handler that assigned to a bit-field would have made the assignment that it interrupted store its own value.

## The design

- **Automatic objects.** `Ast.keepUnit` writes their declarations at the start of the body of each function
  that has an assignment which may need them, by its form (`valueDecls`). So each execution of a function
  has objects of its own (§6.2.4p7). An object that is declared and not used costs its place
  in the frame only.
- **A function that is missed** gets a temporary object (`Elab.scratchVar`, `tempVar`), not a static one. Outside
  of functions no expression that needs one is evaluated (§6.6p3, §6.5.3.4p2).
- **Their names in the core program** are fixed: `__safecc_value`, `__safecc_wide`, `__safecc_unit`,
  `__safecc_place` (`Elab.valueNames`). The checks of the safe profile know the objects by them
  (`Safe.ownName`, `Guard.placeVar`). These names are reserved (§7.1.3p1), and a file that declares one is
  rejected (`Ast.reservedDecl`, `Front.reservedError`): an object, a function, a parameter, a type, a tag, a member or an
  enumeration constant whose name begins with `__safecc_`. A macro of such a name is not rejected: it
  is gone before the elaborator, and hides none of these objects.
- **The surface semantics** has the same declarations (`Ast.unitDecls`), so its programs have no object
  of the implementation at file scope any more, and the theorem on programs without objects says so.
- **`Err.clobbered`** stays. The semantics does not compute with what it reads back from such an object, but checks that it
  is what was kept. That this never fails needs an invariant over the whole semantics, which is not
  proved: no pointer that the program can form has the provenance of one of these objects.

The other way, to leave them static and to let the entry of a handler save and restore them, would have needed
no change. It would do for the handlers of one hart, not for threads or a second hart, and every context switch
written by hand would have had to know the objects.

## What it costs

Measured on 2026-12-27 with the 220 programs of `tests/Run`, `tests/Heldout` and `tests/Heldout2`:

| | RV64 | RV32 |
|---|---|---|
| code of all programs | -45,480 bytes (-0.49 %) | -28,668 bytes (-0.20 %) |
| room for objects on the stack, static ones included | +16 bytes | -144 bytes |
| frames of slots and return addresses | -16 bytes | +784 bytes (+0.3 %) |

An automatic object may live in a register, a static one may not, so the code gets smaller. The static `.scratch` took
16 bytes in each program, so in the frames of the functions there are about 3,500 bytes more (1.2 %), and 16 bytes
fewer below them. An object that lives in a register has its place in the frame all the same (04-compiler.md, pass 3);
to leave out such places is an item of its own for the back end (08-open-work.md).
The bound of `--bounded` counts them: it is 24 to 131 bytes larger for 22 of the 117 runs of these programs that are in the
profile (both targets), and none left the profile.

The first version declared the objects in each function with `op=`, `++` or `--` where the unit mentions a floating type
anywhere, and `<stddef.h>` was enough for that (`max_align_t`): the frames grew by 4.3 %. Now the identifiers in the operands
say whether they may have such a type (`KeepNames`, `ValueUse.updFlt`, `ValueUse.updVol`, `ValueUse.setsBit`).

## What else a handler relies on

Not only these objects have fixed places. The code keeps structure values in buffers at `gp`
(04-compiler.md, "Aggregates"), and uses two stacks: the objects lie below `sp` and
the slots and return addresses above `tp`. The generated code

- writes `gp` in the start only, and reaches the buffers relative to it;
- accesses nothing below `sp`, and nothing above `tp` but return addresses of open frames: these are in a region of
  their own 16 MiB above their frames, and move with `tp`, so those of the handler lie above those of the program;
- relies on nothing else that the start sets: that sets `sp`, `gp` and `tp`, and all other registers to 0.

`scripts/check-wx.py` checks the first two in the machine code of the test programs. No theorem speaks of a
program that is interrupted. The safety manual (section 4) says what the entry of a handler has to do; when safecc
provides one, that is its specification.
