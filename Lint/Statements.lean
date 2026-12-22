-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
/-!
# Statement lock

Prints, for each declaration named in `Lint/statements.txt`, its fully
elaborated statement (its type), the axioms it depends on, and a SHA-256
digest of the statement; for the entries marked `def`, also the body of
the definition and its digest. `scripts/check-statements.sh` compares the
output with the committed lock `docs/statements.lock`, so that a change to
a headline theorem's statement, or to the definitions that give it its
meaning, cannot go unnoticed: it fails CI unless the lock is rewritten
(`scripts/check-statements.sh --accept`) in the same commit.

The digest is SHA-256 of the term itself, written out node by node
(`termText`): constants with their universe levels, applications, binders
with their names and kinds, literals. It pins down the term (but for the
names of bound variables where a subterm occurs again) and does not go through the pretty
printer, which gives a fixed error message for a term too deep for the
stack: a digest of its output would then be that of the message, whatever
the term, and depend on the machine. The lock also shows the statement
printed readably (full names, nothing elided or truncated), for review;
the digest guards what the readable text may not show, such as an implicit
argument or a coercion. Where the printer fails, so does this tool.

The axioms are collected by walking the proofs here (`visit`), not read
from the lists Lean stores in `.olean` files.

The body digest covers the auxiliary definitions Lean generates under
the name of a definition and that its body uses (`auxOf`): for a
definition by structural recursion the body itself is only `brecOn`
applied to `NAME._f`, which holds the cases, and the matchers
`NAME.match_N` hold its patterns. Their names are listed on the line
`body-aux`.

Why bodies are locked only for the entries marked `def`: the statements
mean what the entry points of the semantics say (`lunit`,
`LProg.RunsFrom`, `LProg.Returns`, `cLTS`, `Rv.eflts`), so those bodies
are locked; they are short and change rarely, and a change to them is a
change to what the theorems claim. The definitions under them (the
statement semantics `LRun`, the interpreter, the RISC-V step function)
are not: they grow with every extension of the fragment, a lock on them
would be accepted routinely and so protect nothing, and their contents
are pinned down by the tests and the differential tests instead.

Usage: `lake exe stmtlock LIST` (after `lake build safecc_lib`). Each
line of `LIST` is `theorem NAME`, `type NAME` (lock the type only) or
`def NAME` (lock the type and the body); `#` starts a comment. The
modules imported are those named on lines `import MODULE` (default
`safecc`). A name that does not exist is printed as `missing`, so that
the comparison with the lock fails.

This tool is meta code and not verified; it is part of the review
process, like the trust linter.
-/

open Lean Meta

namespace stmtlock

/-! ## SHA-256 (FIPS 180-4) -/

def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message padded to a multiple of 64 bytes (FIPS 180-4 §5.1.1). -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let mut b := msg.push 0x80
  while b.size % 64 != 56 do
    b := b.push 0
  let bits := (len * 8 : Nat)
  for i in [0:8] do
    b := b.push (UInt8.ofNat ((bits >>> (8 * (7 - i))) % 256))
  return b

def sha256 (msg : ByteArray) : String := Id.run do
  let b := pad msg
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for blk in [0:b.size / 64] do
    let mut w : Array UInt32 := #[]
    for t in [0:16] do
      let i := blk * 64 + 4 * t
      w := w.push ((b.get! i).toUInt32 <<< 24 ||| (b.get! (i+1)).toUInt32 <<< 16 |||
        (b.get! (i+2)).toUInt32 <<< 8 ||| (b.get! (i+3)).toUInt32)
    for t in [16:64] do
      let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
      let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
      w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
    let mut a := h[0]!; let mut bb := h[1]!; let mut c := h[2]!; let mut d := h[3]!
    let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
    for t in [0:64] do
      let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
      let t1 := hh + S1 + ch + kTable[t]! + w[t]!
      let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c)
      let t2 := S0 + maj
      hh := g; g := f; f := e; e := d + t1; d := c; c := bb; bb := a; a := t1 + t2
    h := #[h[0]! + a, h[1]! + bb, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
      h[7]! + hh]
  let hex (x : UInt32) : String :=
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    "".pushn '0' (8 - s.length) ++ s
  return String.join (h.toList.map hex)

/-! ## Printing -/

/-- Options for the readable statement: full names, nothing elided. -/
def readable (o : Options) : Options :=
  o |>.setBool `pp.fullNames true
    |>.setBool `pp.proofs true
    |>.setBool `pp.deepTerms true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.oneline false
    |>.set `pp.maxSteps (100000000 : Nat)
    |>.set `format.width (100 : Nat)

/-- The expression printed readably. The printer does not throw where it
fails: it returns a message in place of the term, which must not get into
the lock. -/
def pp (e : Expr) : MetaM String :=
  withOptions readable do
    let s := toString (← ppExpr e)
    if (s.splitOn "failed to pretty print").length > 1 then
      throwError "stmtlock: the pretty printer failed on a locked declaration"
    return s

/-! ## The term as text, for the digest -/

/-- State of `termNode`: the nodes written so far, and the number of each
subterm that has one. -/
structure Nodes where
  ids : Std.HashMap Expr Nat := {}
  lines : Array String := #[]

/-- A name, unambiguously: its components, strings quoted. -/
def nameText : Name → String
  | .anonymous => "_"
  | .str p s => s!"{nameText p}.{s.quote}"
  | .num p n => s!"{nameText p}.{n}"

def levelText : Level → String
  | .zero => "0"
  | .succ l => s!"(S {levelText l})"
  | .max a b => s!"(max {levelText a} {levelText b})"
  | .imax a b => s!"(imax {levelText a} {levelText b})"
  | .param n => s!"(param {nameText n})"
  | .mvar m => s!"(mvar {nameText m.name})"

def binderText : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Write the nodes of `e` that have no number yet, subterms first, one a
line, and return the number of `e`. A node refers to its subterms by their
numbers, so equal subterms are written once, with the names of bound
variables of the first, and the text determines the term up to those
names. Metadata (`mdata`) is left out: it has no meaning. -/
partial def termNode (e : Expr) : StateM Nodes Nat := do
  if let .mdata _ b := e then return ← termNode b
  if let some i := (← get).ids.get? e then return i
  let line ← match e with
    | .bvar i => pure s!"bvar {i}"
    | .fvar x => pure s!"fvar {nameText x.name}"
    | .mvar x => pure s!"mvar {nameText x.name}"
    | .sort l => pure s!"sort {levelText l}"
    | .const n ls => pure s!"const {nameText n} {" ".intercalate (ls.map levelText)}"
    | .app f a => do pure s!"app {← termNode f} {← termNode a}"
    | .lam x t b i => do pure s!"lam {binderText i} {nameText x} {← termNode t} {← termNode b}"
    | .forallE x t b i => do
      pure s!"pi {binderText i} {nameText x} {← termNode t} {← termNode b}"
    | .letE x t v b nd => do
      pure s!"let {nd} {nameText x} {← termNode t} {← termNode v} {← termNode b}"
    | .lit (.natVal k) => pure s!"nat {k}"
    | .lit (.strVal t) => pure s!"str {t.quote}"
    | .proj n i b => do pure s!"proj {nameText n} {i} {← termNode b}"
    | .mdata _ _ => pure "mdata"
  let i := (← get).lines.size
  modify fun s => { ids := s.ids.insert e i, lines := s.lines.push line }
  return i

/-- The term as text: its nodes, the term itself last, unless a node
before it is the same term. -/
def termText (e : Expr) : String :=
  let (i, s) := (termNode e).run {}
  "\n".intercalate s.lines.toList ++ s!"\n= {i}\n"

def indent (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun l => if l.isEmpty then l else "    " ++ l)

inductive Kind | thm | type | defn

/-- The constants a constant refers to: in its type, its body, and, for an
inductive type, its constructors. -/
def succs (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some info => info.type.getUsedConstants
  | none => #[]

/-- State of Tarjan's strongly-connected-components algorithm. -/
structure Walk where
  next : Nat := 0
  index : NameMap Nat := {}
  low : NameMap Nat := {}
  stack : Array Name := #[]
  onStack : NameSet := {}
  axioms : NameMap NameSet := {}

/-- Walk the constants reachable from `v` (Tarjan's algorithm), and
record, for each, the axioms it depends on, transitively. The constants
of a strongly connected component (an inductive type and its
constructors) depend on the same axioms; components are finished after
the ones they refer to. The cache is shared by all the constants asked
for, as the proofs share most of their lemmas. Unlike
`Lean.collectAxioms`, this walks every body itself, instead of using the
axiom lists that Lean stores in `.olean` files. -/
partial def visit (env : Environment) (v : Name) : StateM Walk Unit := do
  let i := (← get).next
  modify fun s => { s with
    next := i + 1
    index := s.index.insert v i
    low := s.low.insert v i
    stack := s.stack.push v
    onStack := s.onStack.insert v }
  for w in succs env v do
    if !(← get).index.contains w then
      visit env w
      modify fun s => { s with low := s.low.insert v (min ((s.low.get? v).getD 0) ((s.low.get? w).getD 0)) }
    else if (← get).onStack.contains w then
      modify fun s => { s with low := s.low.insert v (min ((s.low.get? v).getD 0) ((s.index.get? w).getD 0)) }
  let s ← get
  if (s.low.get? v).getD 0 == i then
    -- `v` is the root of a component: its members are on the stack above it.
    let some pos := s.stack.findIdx? (· == v) | return
    let comp := s.stack.extract pos s.stack.size
    let inComp : NameSet := comp.foldl (·.insert ·) {}
    let mut axs : NameSet := {}
    for m in comp do
      if let some (.axiomInfo _) := env.find? m then axs := axs.insert m
      for w in succs env m do
        unless inComp.contains w do
          axs := axs.union ((s.axioms.get? w).getD {})
    let found := axs
    set { s with
      stack := s.stack.extract 0 pos
      onStack := comp.foldl (·.erase ·) s.onStack
      axioms := comp.foldl (·.insert · found) s.axioms }

def axiomsOf (env : Environment) (names : Array Name) : Array (Array String) :=
  let go : StateM Walk (Array (Array String)) := names.mapM fun n => do
    let s : Walk ← get
    unless s.index.contains n do visit env n
    let s : Walk ← get
    let axs := (s.axioms.get? n).getD {}
    return (axs.toArray.map toString).qsort (· < ·)
  go.run' {}

/-- The auxiliary definitions Lean generated for the definition `n` and
that its body uses, transitively: the constants named under `n`
(`n._f` of structural recursion, the matchers `n.match_1`, `n._unary`
of well-founded recursion, ...), in the order of their names. Without
them the body is only `brecOn` applied to `n._f`, and a change to the
cases of the definition would not change its digest. -/
def auxOf (env : Environment) (n : Name) (v : Expr) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := v.getUsedConstants
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c || c == n || !n.isPrefixOf c then continue
    seen := seen.insert c
    if let some i := env.find? c then
      if let some w := i.value? (allowOpaque := true) then
        todo := todo ++ w.getUsedConstants
      todo := todo ++ i.type.getUsedConstants
  return seen.toArray.qsort (·.toString < ·.toString)

/-- The text the body digest is taken of: the body, then each auxiliary
definition (`auxOf`) with its name, type and value. -/
def bodyText (env : Environment) (n : Name) (v : Expr) : String := Id.run do
  let mut out := termText v
  for c in auxOf env n v do
    let some i := env.find? c | continue
    out := out ++ s!"{nameText c} :\n{termText i.type}"
    if let some w := i.value? (allowOpaque := true) then
      out := out ++ s!":=\n{termText w}"
  return out

def entry (kind : Kind) (n : Name) (axs : Array String) : MetaM String := do
  let some info := (← getEnv).find? n
    | return s!"## {n}\nmissing\n"
  let kindStr := match info with
    | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
    | .recInfo _ => "recursor" | .quotInfo _ => "quot"
  let ty := info.type
  let mut out := s!"## {n}\nkind: {kindStr}\n"
  out := out ++ s!"universes: {info.levelParams}\n"
  out := out ++ s!"axioms: {", ".intercalate axs.toList}\n"
  out := out ++ s!"type-digest: {sha256 (termText ty).toUTF8}\n"
  match kind, info.value? (allowOpaque := true) with
  | .defn, some v =>
    out := out ++ s!"body-digest: {sha256 (bodyText (← getEnv) n v).toUTF8}\n"
    let aux := auxOf (← getEnv) n v
    unless aux.isEmpty do
      out := out ++ s!"body-aux: {", ".intercalate (aux.toList.map toString)}\n"
  | .defn, none => out := out ++ "body-digest: none\n"
  | _, _ => pure ()
  out := out ++ s!"type:\n{indent (← pp ty)}\n"
  match kind, info.value? (allowOpaque := true) with
  | .defn, some v => out := out ++ s!"body:\n{indent (← pp v)}\n"
  | _, _ => pure ()
  return out

end stmtlock

open stmtlock in
def main (args : List String) : IO UInt32 := do
  if let ["--sha256", file] := args then
    -- Self-test of the digest, against an independent implementation.
    IO.println (sha256 (← IO.FS.readBinFile file))
    return 0
  let [listFile] := args
    | IO.eprintln "usage: stmtlock LIST | stmtlock --sha256 FILE"; return 2
  let mut mods : Array Name := #[]
  let mut items : Array (Kind × Name) := #[]
  for line in (← IO.FS.lines listFile) do
    let line := (line.splitOn "#").head!.trimAscii.toString
    if line.isEmpty then continue
    match line.splitOn " " |>.filter (· ≠ "") with
    | ["import", m] => mods := mods.push m.toName
    | ["theorem", n] => items := items.push (.thm, n.toName)
    | ["type", n] => items := items.push (.type, n.toName)
    | ["def", n] => items := items.push (.defn, n.toName)
    | _ => IO.eprintln s!"stmtlock: cannot parse line: {line}"; return 2
  if mods.isEmpty then mods := #[`safecc]
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => ({ module := m } : Import)) {}
  let ctx : Core.Context :=
    { fileName := "<stmtlock>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env }
  let axs := axiomsOf env (items.map (·.2))
  let mut first := true
  for (k, n) in items, ax in axs do
    let (s, _) ← ((entry k n ax).run' {} {}).toIO ctx st
    unless first do IO.println ""
    first := false
    IO.print s
  return 0
