#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Write safecc/Front/Sem/FastExpr.lean and FastEval.lean from the semantics.

The functions of the surface semantics that see the memory exist twice: on
the memory of the semantics (Mem), and on one with arrays (FMem,
safecc/Front/Sem/FastMem.lean), on which `safecc --run-surface` runs them.
The second copies are written by this script from the text of the first, so
nobody edits them. After a change of one of those functions:

    scripts/gen-fast.py            write the two files
    scripts/gen-fast.py --check    fail if they are not what it writes

A new function that sees the memory goes into EXPR or STMT below, before
those that use it. That each copy does what its original does is proved by
hand in safecc/Front/Sem/FastEq.lean: a changed function that keeps its
operators often needs nothing there, a new operator a lemma, and a new
expression a case of qrun_eq.
"""
import re
import sys
from pathlib import Path

SEM = Path(__file__).resolve().parent.parent / "safecc/Front/Sem"

# The functions on which the expressions rest, in an order in which each comes
# after those it uses.
EXPR = [
    ("Int.lean", "readInt"), ("Assign.lean", "writeInt"), ("BitField.lean", "bfRaw bfRead"),
    ("Ptr.lean", "readFlt readPtr readSV readDev readVol lconv padd pdiff pcmp"), ("PAssign.lean", "writeSV pstore stash unstash"),
    ("PBase.lean", "pconv pToInt vrdMem RUNOP vjoin qconv qnum qnumFor qconvN vget writeVol vput vasgn vasgnP vupd vupdP vupdT qmap vaStartRun qmapM qbin qseq settled qstore "
     "qupd keepInt qvupd fpConv fpBin fpUn qargsCons slotRun qtrailCons qcall qcallD callVia derefFn callRun "
     "ptrConvRun qtest condArm castRun bfStoreBytes qbfUpd qbfStore qbfStoreR qstashed qbfUpdR qbfPost "
     "qbfGet placed qbfPlaced qbfStoreP qbfUpdP qbfPlacedL qbfStoreL qbfUpdL qbfGetP qbfPostP"),
    ("VolBit.lean", "qoff unitAddr unitGet unitOld unitPut unitVal unitStore unitUpd qvbGet qvbBy updOf keepAt qvbStore qvbUpd qvbPost"),
    ("InitList.lean", "lstore lstep lat lzeroRun lzeros lstoreF lvalV lleafRun lleavesF linitF"),
    ("Fun.lean", "byteAt lbitS"),
    ("PEff.lean", "aggVal fput fpStep addrKept ldHeld ldHalfPut ldPut ldAsg fpAsg heldAt qvupdL qvupdBy fpStepP fpAsgP fpAsgL fpAsgBy fpPostNew fpPostStep fpPostBy bfRhs keptF qbfNewF qbfUpdF flexAddr QRUN"),
]
# Those that evaluate whole expressions.
STMT = [
    ("PEff.lean", "qval qvalN qdisc"), ("PStmt.lean", "pcval peff"), ("Stmt.lean", "condv stepv"),
    ("LStmt.lean", "lundef lundefB linit lval lleaves linitI lstoreI lzerosI lleavesV linitV linitD"), ("Fun.lean", "lstores lleafS lleavesS linitS linitObjs"),
]
# The functions that evaluate calls: they take the meaning of the calls on an
# FMem, `callF`, after the data model and the identifiers in scope.
CALLS = ("qrun qbase qrunArgs qrunTrail qrunTab qrunGen qval qvalN qdisc peff pcval linit lval lleaves linitI lleavesV linitV linitD lleafS lleavesS linitS").split()

# The functions that see the storage of the operations on floating types: they
# take the fast one, `fstF`, after the identifiers in scope (`stored`).
STORES = ("qconv qconvN vaStartRun fpStepP ptrConvRun castRun condArm lundefB lzeros lzerosI lleafRun lleavesF linitF fpStep fpAsg fpAsgP fpAsgL fpAsgBy fpPostNew "
          "fpPostStep fpPostBy bfRhs qbfNewF qbfUpdF " + " ".join(CALLS)).split()

ATOM = r"(?:[\wσ.']+|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))"


def memory(t):
    """The text `t` on an FMem."""
    t = re.sub(r"\bMem\b(?!\.)", "FMem", t)
    t = re.sub(r"\bemitEv (m'?) ", r"\1.emit ", t)
    t = re.sub(r"\bfnOfPtr m ", "m.fnOfPtr ", t)
    t = re.sub(r"\bfnAt m ", "m.fnAt ", t)
    t = t.replace("(σ.call g)", "(callF g)").replace("σ.call g ", "callF g ")
    t = re.sub(r"\b(callVia|callRun) σ", r"\1 σ callF", t)
    t = re.sub(r"(?<![.\w])(" + "|".join(CALLS) + r") dm (" + ATOM + ")", r"\1 dm \2 callF", t)
    return stored(t)


def stored(t):
    """The text `t` with the fast storage for that of the semantics."""
    def store(a):
        m = re.fullmatch(r"\(σ\.(fpAt|trAt) dm (.*)\)", a)
        if m:
            return f"(fstF.fpAt dm {m[2]})" if m[1] == "fpAt" else f"(fstF.trAt dm σ {m[2]})"
        return "FStore.start" if a == "σ.atStart" else "fstF"
    t = re.sub(r"(?<![.\w])(" + "|".join(STORES) + r") dm (" + ATOM + ")", lambda m: f"{m[1]} dm {m[2]} {store(m[2])}", t)
    t = re.sub(r"\(σ\.fpAt dm (" + ATOM + r")\)\.fst", r"(fstF.fpAt dm \1)", t)
    return t.replace("σ.fst", "fstF").replace(": FpStore)", ": FStore)")


def definition(name, text):
    """The definition of `name` in `text`, without its comments."""
    m = re.search(r"^(?:@\[.*\] )?def " + re.escape(name) + r"\b.*?(?=\n\s*\n)", text, re.M | re.S)
    if not m:
        sys.exit(f"gen-fast: no definition of {name}")
    return re.sub(r"^\s*--.*\n", "", m.group(0), flags=re.M)


def scoped(name, t):
    """The identifiers in scope are the section variable σ: a definition that
    binds them itself does not, nor pass them to itself."""
    if "(σ : PEnv) " in t:
        t = t.replace("(σ : PEnv) ", "")
        t = re.sub(r"\b" + name + r" σ ", name + " ", t)
    return t


def docced(name, t):
    return f"/-- `Sem.{name}`, on an `FMem`. -/\n{t}\n"


RUNOP = """/-- `Sem.runOp`, on an `FMem`, with a storage that gives the memory after the
operation. -/
def runOp (dm : DataModel) (st : FStore) (o : FOp) (m : FMem) : Except Err (SV × FMem) :=
  match o.val dm with
  | none => .error (.ub .floatToInt)
  | some v =>
    match st o m with
    | none => .error .room
    | some m' => .ok (v.sv, m')
"""


def qrun(text):
    """The mutual block of `qrun`."""
    i = text.index("def qrun (m : Mem)")
    t = text[i:text.index("\nend\n", i)]
    t = re.sub(r"/--.*?-/\n", "", t, flags=re.S)
    t = re.sub(r"^\s*--.*\n", "", t, flags=re.M)
    t = re.sub(r"^def (\w+)", r"/-- `Sem.\1`, on an `FMem`. -/\ndef \1", memory(t), flags=re.M)
    return "mutual\n" + t.rstrip() + "\nend\n"


def pieces(table):
    out = []
    for file, names in table:
        text = (SEM / file).read_text()
        for n in names.split():
            if n == "RUNOP":
                out.append(RUNOP)
            elif n == "QRUN":
                out.append(qrun(text))
            else:
                out.append(docced(n, memory(scoped(n, definition(n, text)))))
    return "\n".join(out)


HEAD = """-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Written by scripts/gen-fast.py. Do not edit.
import {imports}

/-!
# {title}

{doc}
-/

namespace safecc.Front.Sem.Fast

open safecc.C

"""

EXPRS = HEAD.format(imports="safecc.Front.Sem.FastStore",
                    title="The expressions of the surface semantics on a fast memory", doc="""\
The functions of the surface semantics that see the memory, on an `FMem`:
each is the one of the same name in `safecc.Front.Sem`, word for word, with
the operations of `FMem` for those of `Mem`. `safecc.Front.Sem.FastEq` proves
that they do the same, so they are no second semantics.

The meaning of the calls, `PEnv.call`, is a function of a `Mem`; here it is
the argument `callF`. So is the storage of the operations on floating types,
`PEnv.fst`, which is here the argument `fstF`, and gives the memory after the
operation.""") + """\
variable (dm : DataModel) (σ : PEnv) (fstF : FStore) (callF : String → List SV → FMem → Except Err (Option SV × FMem))

"""

FIXED = """/-- `LRes`, with an `FMem`. -/
inductive Res where
  | ok (o : Out) (m : FMem)
  | jump (j : Jump) (m : FMem)
  | ub (u : UB)
  | unseq
  | oom
  | clobbered

/-- `Sem.lofErr`, for `Res`. -/
def lofErr : Err → Res
  | .ub u => .ub u
  | .unseq => .unseq
  | .room => .oom
  | .clobbered => .clobbered

/-- `Sem.brkN`, for `Res`. -/
def brkN : Res → Res
  | .ok .brk m => .ok .normal m
  | r => r

/-- `Sem.lalloc`, on an `FMem`. -/
def lalloc (E : TypeEnv) : FMem → List CType → Option (FMem × List Pointer)
  | m, [] => some (m, [])
  | m, t :: ts =>
    match sizeAlign dm E t with
    | some (sz, a) =>
      match m.alloc sz a (Interp.readable t sz) with
      | some (m', id, base) => (lalloc E m' ts).map fun r => (r.1, ⟨.alloc id, base⟩ :: r.2)
      | none => none
    | none => none

/-- `Sem.lkillM`, on an `FMem`. -/
def lkillM (ps : List Pointer) (m : FMem) : FMem :=
  ps.foldr (fun p m => match p.prov with
    | .alloc id => m.kill id
    | .empty => m) m

/-- `Sem.lkill`, for `Res`. -/
def lkill (ps : List Pointer) : Res → Res
  | .ok o m => .ok o (lkillM ps m)
  | .jump j m => .jump j (lkillM ps m)
  | r => r

/-- `Sem.protectAt`, on an `FMem`. -/
def protectAt (p : Pointer) (m : FMem) : FMem :=
  match p.prov with
  | .alloc id => m.protect id
  | .empty => m

/-- `Sem.lprotect`, on an `FMem`. -/
def lprotect (ptrs : String → Pointer) (objs : List LObj) (m : FMem) : FMem :=
  objs.foldl (fun m o => if o.const then protectAt (ptrs o.name) m else m) m

/-- No call returns: what a call in the initializer of an object with static
storage duration means (`PEnv.call`), of which there is none (§6.7.9p4). -/
def nocall : String → List SV → FMem → Except Err (Option SV × FMem) := fun _ _ _ => .error .unseq
"""


def evaluator():
    text = (SEM / "Eval.lean").read_text()
    i = text.index("mutual\n")
    stmts = text[i:text.index("\nend\n", i) + 5]
    j = text.index("def evalCall ")
    j = text.rindex("/--", 0, j)
    prog = text[j:text.index("/-! ## Soundness", j)]
    stmts, prog = ("".join(re.sub(r"/--.*?-/\n", "", t, flags=re.S)) for t in (stmts, prog))
    stmts, prog = (re.sub(r"^\s*--.*\n", "", memory(t).replace("LRes", "Res"), flags=re.M) for t in (stmts, prog))
    prog = re.sub(r"\{ (m\d?) with frames := (.*?) \}", r"(\1.withFrames (\2))", prog)
    # a call runs with the meaning of the calls on both memories: the semantics
    # has it in the identifiers in scope, and the copy as `callF`
    prog = prog.replace("(call : String → List SV → FMem → Except Err (Option SV × FMem))",
                        "(call : String → List SV → Mem → Except Err (Option SV × Mem))\n"
                        "    (callF : String → List SV → FMem → Except Err (Option SV × FMem))")
    prog = prog.replace("evalR dm fuel", "evalR dm fstF callF fuel")
    prog = re.sub(r"evalCall dm P \(evalCalls (dm )?P bad fuel d\)",
                  r"evalCall dm fstF P (Sem.evalCalls dm P bad fuel d) (evalCalls \1P bad fuel d)", prog)
    prog = re.sub(r"(?<!Sem\.)\b(evalCalls|evalMain|evalFrom) dm P", r"\1 dm fstF P", prog)
    prog = prog.replace("linitObjs dm ptrs", "linitObjs dm .no nocall ptrs")
    stmts, prog = (re.sub(r"^def (\w+)", r"/-- `Sem.\1`, on an `FMem`. -/\ndef \1", t, flags=re.M)
                   for t in (stmts, prog))
    return stmts, prog


def files():
    stmts, prog = evaluator()
    end = "\nend safecc.Front.Sem.Fast\n"
    evals = HEAD.format(imports="safecc.Front.Sem.FastExpr", title="The evaluator on a fast memory", doc="""\
`safecc.Front.Sem.Eval`, word for word, on an `FMem`, as
`safecc.Front.Sem.FastExpr` has the expressions. `safecc.Front.Sem.FastEq`
proves that `Fast.evalProg` gives what `evalProg` gives.""")
    evals += "variable (dm : DataModel)\n\n" + FIXED + """
section
variable (fstF : FStore) (callF : String → List SV → FMem → Except Err (Option SV × FMem))

""" + stmts + "end\n\nvariable (fstF : FStore)\n\n" + prog.rstrip() + "\n"
    return {"FastExpr.lean": EXPRS + pieces(EXPR) + "\n" + pieces(STMT) + end, "FastEval.lean": evals + end}


if __name__ == "__main__":
    check = sys.argv[1:] == ["--check"]
    if sys.argv[1:] and not check:
        sys.exit(__doc__)
    bad = [n for n, t in files().items() if not (SEM / n).exists() or (SEM / n).read_text() != t]
    if check and bad:
        sys.exit("gen-fast: not as scripts/gen-fast.py writes them: " + ", ".join(bad))
    for n, t in files().items():
        if not check and n in bad:
            (SEM / n).write_text(t)
            print(f"gen-fast: wrote safecc/Front/Sem/{n}")
    if check:
        print("gen-fast: OK (FastExpr.lean and FastEval.lean are as written from the semantics)")
