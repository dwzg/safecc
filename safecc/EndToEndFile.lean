-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndEval
import safecc.Front.PP.ExecUnique
import safecc.Front.Scope.OneTree
import safecc.Front.TokenSpec

/-!
# The end-to-end theorem from the text of the source file

`runSource_exit` speaks of a syntax tree. `runFile` starts from the characters of
the source file and of the files that it includes, and `runFile_exit` says of them
what the executable does: translation phases 1 to 4 are those of the specification
(`safecc.Front.PP.Phase4`), the tree is the derivation of the tokens in the grammar
of Annex A.2 that the standard means (`safecc.Front.Scoping.Right`; there is no other,
`right_unique`), and the process does what the surface semantics says of the tree.

`runFile_exit_spec` says the same without a function of the compiler between the characters and the tree:
phases 5 to 7 are those of `safecc.Front.Phase7` (§5.1.1.2p1(5) to (7), §6.4), and each of the three
relations has one result.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler
open safecc.Front (Token)

/-- **What the program of a source file does**, computed from its text: the file `path` with the
characters `src`, which may include the files `files`, is preprocessed and parsed (`parseFile`), and
the tree is compiled and run in the surface semantics (`runSource`). The driver does the same with
files that it reads (`safecc --run-surface`). -/
def runFile (t : Target) (files : String → Option String) (path src : String) (ly : Layout)
    (fuel d fpFuel : Nat) : Except SrcFail (Compiled × SV × Mem) :=
  match Id.run (parseFile t (fun p => files p) path src) with
  | .error e => .error (.reject e)
  | .ok tu => runSource t path tu ly fuel d fpFuel

/-- What `parseFile` gives is a derivation of the tokens of the file (§5.1.1.2p1, Annex A.2), the one that
the standard means (`Scoping.Right`). -/
theorem parseFile_sound {t : Target} {files : String → Option String} {path src : String} {tu : Ast.TransUnit}
    (h : Id.run (parseFile t (fun p => files p) path src) = .ok tu) :
    ∃ (pts : List Tok) (ts : Array LTok), PP.Phase4 .safecc t files path src (pts.map Tok.pp) ∧
      tokens t.dataModel pts = .ok ts ∧ Scoping.Right (ts.toList.map (·.tok)) tu.tree := by
  have h1 : (parseFileAsk t path src).ans files = .ok tu := by
    rw [← PP.go_ans files _ [] (by simp)]; exact h
  unfold parseFileAsk at h1
  rw [PP.ans_bind] at h1
  obtain ⟨pp, h2, h3⟩ := PP.ex_bind'.1 h1
  split at h3
  · rename_i tu' h4
    cases h3
    obtain ⟨ts, h5, h6⟩ := PP.ex_bind'.1 h4
    exact ⟨pp.toList, ts, PP.preprocessAsk_sound h2, h5, parse_sound h6⟩
  · cases h3

/-- **From the text of the source file to the process** (§5.1.1.2, §5.1.2.2.3), on both targets. Let
`runFile` give the executable `o`, the value `v` and the memory `m'` for the characters `src` of a source
file and the files `files` that it can include. Then:

* the text has the preprocessing tokens `pts` after translation phase 4, by the specification of §6.10
  (`Phase4`), and no others (`phase4_unique`);
* they become the tokens `ts` in phases 5 to 7, and `tu` is the derivation tree of these in the grammar of
  Annex A.2 that the standard means by its scopes and its rules on typedef names (`Scoping.Right`), of
  which there is only one (`Scoping.right_unique`);
* `runSource` gives `o`, `v` and `m'` for this tree, by the surface semantics;
* if the devices answer as the layout says, or if `main` makes no access to a device and they answer anything, the process
  that the executable makes, loaded as `s`, never fails, terminates
  with the exit status `v` and the accesses of `main` to devices as its trace, with no other, and does not
  run forever (`runSource_exit`);
* the executable is the same whatever the devices answer.

Every hypothesis but that the machine has loaded the executable is a computation. The headers and the
predefined macros are taken from the implementation (see `Phase4`). -/
theorem runFile_exit {t : Target} {files : String → Option String} {path src : String} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : SV} {m' : Mem} (ht : t ∈ Target.all)
    (h : runFile t files path src ly fuel d fpFuel = .ok (o, v, m'))
    {img : Rv.Elf.Image} {s : Rv.State} (hp : Rv.Elf.parse o.file = some img)
    (hs : EmitProof.Loads img s) :
    (∃ (pts : List Tok) (ts : Array LTok) (tu : Ast.TransUnit),
      PP.Phase4 .safecc t files path src (pts.map Tok.pp) ∧ tokens t.dataModel pts = .ok ts ∧
      Scoping.Right (ts.toList.map (·.tok)) tu.tree ∧
      runSource t path tu ly fuel d fpFuel = .ok (o, v, m')) ∧
    t.dataModel.inRange .int v.toInt ∧
    (∀ I : Rv.Input, I = ly.input ∨ deviceEvents o.pf m'.events.reverse = [] →
      let L := Rv.eflts ((o.cfg t).withInput I)
      L.Safe s ∧
        (∀ x tr, L.Terminates s x tr ↔
          x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
        ¬ L.Diverges s) ∧
    ∀ (I : Rv.Input) (o' : Compiled) (v' : SV) (m2 : Mem),
      runFile t files path src { ly with input := I } fuel d fpFuel = .ok (o', v', m2) → o'.file = o.file := by
  unfold runFile at h
  split at h
  · cases h
  rename_i tu htu
  obtain ⟨pts, ts, h1, h2, h3⟩ := parseFile_sound htu
  obtain ⟨h4, h5, h6⟩ := runSource_exit ht h hp hs
  refine ⟨⟨pts, ts, tu, h1, h2, h3, h⟩, h4, h5, fun I o' v' m2 h' => h6 I o' v' m2 ?_⟩
  unfold runFile at h'
  rw [htu] at h'
  exact h'

/-- **From the characters to the process, by the specifications alone.** `runFile_exit` with phases 5 to 7 by
their specification (`Phase7`), and with the tree as the only one that the text has: the text has the
preprocessing tokens `pts` by §5.1.1.2p1(1) to (4) and §6.10, these are the tokens `ts` by (5) to (7) and
§6.4, `tu` is a derivation of them by Annex A.2 and the rules on scopes, and whoever follows the three
relations for this text gets the same tree. The syntax tree `tu` has the line numbers besides, which
`runSource` gives with an error only. -/
theorem runFile_exit_spec {t : Target} {files : String → Option String} {path src : String} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : SV} {m' : Mem} (ht : t ∈ Target.all)
    (h : runFile t files path src ly fuel d fpFuel = .ok (o, v, m'))
    {img : Rv.Elf.Image} {s : Rv.State} (hp : Rv.Elf.parse o.file = some img)
    (hs : EmitProof.Loads img s) :
    (∃ (pts : List PP.PTok) (ts : List LTok) (tu : Ast.TransUnit),
      PP.Phase4 .safecc t files path src pts ∧ Phase7 t.dataModel pts ts ∧
      Scoping.Right (ts.map (·.tok)) tu.tree ∧
      (∀ pts' ts' tree, PP.Phase4 .safecc t files path src pts' → Phase7 t.dataModel pts' ts' →
        Scoping.Right (ts'.map (·.tok)) tree → tree = tu.tree) ∧
      runSource t path tu ly fuel d fpFuel = .ok (o, v, m')) ∧
    t.dataModel.inRange .int v.toInt ∧
    (∀ I : Rv.Input, I = ly.input ∨ deviceEvents o.pf m'.events.reverse = [] →
      let L := Rv.eflts ((o.cfg t).withInput I)
      L.Safe s ∧
        (∀ x tr, L.Terminates s x tr ↔
          x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
        ¬ L.Diverges s) ∧
    ∀ (I : Rv.Input) (o' : Compiled) (v' : SV) (m2 : Mem),
      runFile t files path src { ly with input := I } fuel d fpFuel = .ok (o', v', m2) → o'.file = o.file := by
  obtain ⟨⟨pts, ts, tu, h1, h2, h3, h4⟩, h5⟩ := runFile_exit ht h hp hs
  have h6 := tokens_iff.1 h2
  refine ⟨⟨_, _, tu, h1, h6, h3, fun pts' ts' tree a b c => ?_, h4⟩, h5⟩
  cases PP.phase4_unique a h1
  cases phase7_unique b h6
  exact Scoping.right_unique c h3

/-- **`runFile_exit_spec` for a program that makes no access to a device**: whatever the devices answer, all of it holds. -/
theorem runFile_exit_nodev {t : Target} {files : String → Option String} {path src : String} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : SV} {m' : Mem} (ht : t ∈ Target.all)
    (h : runFile t files path src ly fuel d fpFuel = .ok (o, v, m'))
    {img : Rv.Elf.Image} {s : Rv.State} (hp : Rv.Elf.parse o.file = some img)
    (hs : EmitProof.Loads img s) (hd : deviceEvents o.pf m'.events.reverse = []) :
    (∃ (pts : List PP.PTok) (ts : List LTok) (tu : Ast.TransUnit),
      PP.Phase4 .safecc t files path src pts ∧ Phase7 t.dataModel pts ts ∧
      Scoping.Right (ts.map (·.tok)) tu.tree ∧
      (∀ pts' ts' tree, PP.Phase4 .safecc t files path src pts' → Phase7 t.dataModel pts' ts' →
        Scoping.Right (ts'.map (·.tok)) tree → tree = tu.tree) ∧
      runSource t path tu ly fuel d fpFuel = .ok (o, v, m')) ∧
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨h1, h2, h3, -⟩ := runFile_exit_spec ht h hp hs
  exact ⟨h1, h2, fun I => h3 I (.inr hd)⟩

end safecc.Front.Sem
