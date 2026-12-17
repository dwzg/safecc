# Open work: proofs and the safe profile

What is supported but not proved, and what the safe profile still
leaves out, ordered from the hardest to the easiest. Each item is
worked on in turn; its state is kept here.

| # | Item | State |
|---|------|-------|
| 1 | **The elaborator proved** (`safecc.Front.Elab`): a semantics of the surface language written from the standard, and the theorem that the core program the elaborator gives means the same. Grown fragment by fragment. Proved: integer expressions without side effects (`safecc.Front.Sem.ElabInt`, `elab_int`); assignments, compound assignments, `++` and `--` on an integer object whose right operand has no side effect (`safecc.Front.Sem.ElabAssign`, `elab_assign`); integer expressions whose operands have side effects, with the unsequenced accesses of §6.5p2 undefined (`safecc.Front.Sem.ElabEff`, `elab_eff`); expression statements, `if`, `while`, `do`, `for`, `break`, `continue` and blocks of them over those expressions, as a refinement that leaves unsequenced accesses undefined, divergence included (`safecc.Front.Sem.ElabStmt`, `elab_stmt`); that every order of evaluation the standard allows at an operator gives what `run` gives (`safecc.Front.Sem.Order`, `run_order`); pointers and arrays in expressions without side effects (`&`, `*`, subscripts, a pointer plus or minus an integer, the difference and the comparisons of pointers), and members of structures and unions (`.` and `->`, without bit-fields, flexible array members or anonymous members), as a refinement, without the checks of the safe profile (`safecc.Front.Sem.ElabPtr`, `elab_ptr`); a simple assignment to an integer, pointer, structure or union object any lvalue of that fragment designates, through a pointer, a subscript or a member, and compound assignment, `++` and `--` on such an integer object, and `+=`, `-=`, `++` and `--` on such a pointer object (`safecc.Front.Sem.ElabPAssign`, `elab_pasg`); the expressions of those two fragments whose operands are such assignments, such as `*p++ = a[i]--`, with the unsequenced accesses of §6.5p2 found by the bytes they touch (`safecc.Front.Sem.ElabPEff`, `elab_peff`); the statements of `elab_stmt` over those expressions, with controlling expressions of integer or pointer type, for the executions that complete (`safecc.Front.Sem.ElabPStmt`, `elab_pstmt`); `switch` with `case` and `default` labels whose constants are integer or character constants, labeled statements, `goto` and `return` without an expression, with jumps into loop bodies (`safecc.Front.Sem.ElabLStmt`, `elab_lstmt`). Next: the other statements (`for` with a declaration, `return` with an expression); declarations and initializers; functions and the program. | in progress |
| 2 | **Floating types in the core semantics**, with the IEEE 754 model (`safecc.C.Ieee`) as their meaning, and the proof that the functions the elaborator calls compute it. | open |
| 3 | **Floating types in the safe profile** (after 2). | open |
| 4 | **Pointers that are members, and arrays of pointers, in the safe profile** (lists, trees, tables of strings). | open |
| 5 | **The preprocessor proved** (phase 4): a specification of §6.10 that `expand` meets. | open |
| 6 | **Pointer arithmetic and relational comparisons in the safe profile**, and counted pointers moved by a variable index. | open |
| 7 | **The RV32 lowering of 64-bit integers proved** (`safecc.Front.Wide`), and its run-time checks. | open |
| 8 | **The Sail bridge on RV32.** | open |
| 9 | **Functions with a variable number of arguments in the safe profile.** | open |
| 10 | **Pointers of static storage duration that the program assigns, in the safe profile.** | open |
| 11 | **Unions as values, and volatile objects that are not device registers, in the safe profile.** | open |
| 12 | **Pointers to objects of the function that may point to one of several, or are compared, in the safe profile.** | open |
| 13 | **`const` pointers of static storage duration, and returning one, in the safe profile.** | open |
