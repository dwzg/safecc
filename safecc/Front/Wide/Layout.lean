-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Act
import safecc.Front.Fp.Map

/-!
# The structure and union types of the lowered program

The lowering defines its structure `tag` before the types of the program
and puts it for the wide integers in them. Both have 8 bytes with the
alignment 8, so every type keeps its size and its alignment, and every
member its offset (§6.7.2.1p15, implementation-defined there).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp
open safecc.Front.Fp (defStep)

/-- What is known of a type of the program, in the lowered one. -/
def infoLow (ci : CompositeInfo) : CompositeInfo := { ci with decl := defn .ilp32 ci.decl }

/-- The layout of the structure of two words. -/
def sInfo : CompositeInfo := ⟨sDef .ilp32, 8, 8, [0, 4]⟩

/-- The types of the lowered program: the structure is the oldest. -/
def envLow (E : TypeEnv) : TypeEnv := E.map infoLow ++ [sInfo]

/-- No type of the program has the tag of the structure. -/
def NoTag (E : TypeEnv) : Prop := ∀ ci ∈ E, ci.decl.tag ≠ tag

theorem find_map (E : TypeEnv) (k : CompositeKind) (tg : String) :
    List.find? (fun ci => ci.decl.kind == k && ci.decl.tag == tg) (E.map infoLow) =
      (List.find? (fun ci => ci.decl.kind == k && ci.decl.tag == tg) E).map infoLow := by
  rw [List.find?_map]
  congr 1

theorem envLow_find {E : TypeEnv} {k : CompositeKind} {tg : String} (h : tg ≠ tag) :
    (envLow E).find? k tg = (E.find? k tg).map infoLow := by
  unfold TypeEnv.find? envLow
  rw [List.find?_append, find_map]
  have : List.find? (fun ci => ci.decl.kind == k && ci.decl.tag == tg) [sInfo] = none := by
    rw [List.find?_cons_of_neg, List.find?_nil]
    have : (sInfo.decl.tag == tg) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
    rw [this]; simp
  rw [this, Option.or_none]

theorem envLow_tag {E : TypeEnv} (h : NoTag E) : (envLow E).find? .struct tag = some sInfo := by
  unfold TypeEnv.find? envLow
  rw [List.find?_append, find_map]
  have : List.find? (fun ci => ci.decl.kind == .struct && ci.decl.tag == tag) E = none :=
    List.find?_eq_none.2 fun ci hci => by
      have : (ci.decl.tag == tag) = false := beq_eq_false_iff_ne.2 (h ci hci)
      rw [this]; simp
  rw [this]
  rfl

/-- Every type keeps its size and its alignment (§6.5.3.4). -/
theorem ty_size {E : TypeEnv} (hE : NoTag E) : ∀ t : CType, tyOk t = true →
    sizeAlign .ilp32 (envLow E) (ty .ilp32 t) = sizeAlign .ilp32 E t
  | .void, _ => rfl
  | .int k, _ => by
    rw [ty_int]
    split
    · rename_i h
      show Option.map _ ((envLow E).find? .struct tag) = _
      rw [envLow_tag hE]
      cases k <;> first | rfl | cases h
    · rfl
  | .float _, h => by simp [tyOk] at h
  | .pointer _ _, _ => by rw [ty]; rfl
  | .array t n, h => by
    rw [tyOk] at h
    rw [ty]
    simp only [sizeAlign, ty_size hE t h]
  | .function .., _ => by rw [ty]; rfl
  | .composite k tg, h => by
    rw [tyOk] at h
    rw [ty_comp]
    show Option.map _ ((envLow E).find? k tg) = Option.map _ (E.find? k tg)
    rw [envLow_find (by simpa using h), Option.map_map]
    rfl

theorem structOffsets_low {E : TypeEnv} (hE : NoTag E) : ∀ (ms : List Member) (cur al : Nat),
    ms.all (fun m => tyOk m.ty) = true →
    structOffsets .ilp32 (envLow E) (ms.map fun m => { m with ty := ty .ilp32 m.ty }) cur al =
      structOffsets .ilp32 E ms cur al
  | [], _, _, _ => rfl
  | m :: ms, cur, al, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, structOffsets, ty_size hE m.ty h.1]
    split
    · rfl
    · simp only [structOffsets_low hE ms _ _ h.2]

theorem unionSizeAlign_low {E : TypeEnv} (hE : NoTag E) : ∀ (ms : List Member),
    ms.all (fun m => tyOk m.ty) = true →
    unionSizeAlign .ilp32 (envLow E) (ms.map fun m => { m with ty := ty .ilp32 m.ty }) = unionSizeAlign .ilp32 E ms
  | [], _ => rfl
  | m :: ms, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, unionSizeAlign, ty_size hE m.ty h.1, unionSizeAlign_low hE ms h.2]

theorem define_low {E : TypeEnv} (hE : NoTag E) (d : CompositeDef) (ht : d.tag ≠ tag)
    (h : d.members.all (fun m => tyOk m.ty) = true) :
    TypeEnv.define .ilp32 (envLow E) (defn .ilp32 d) = (TypeEnv.define .ilp32 E d).map envLow := by
  unfold TypeEnv.define
  have e1 : ((envLow E).find? (defn .ilp32 d).kind (defn .ilp32 d).tag).isSome = (E.find? d.kind d.tag).isSome := by
    rw [show (defn .ilp32 d).tag = d.tag from rfl, envLow_find ht, Option.isSome_map]; rfl
  have e2 : (defn .ilp32 d).members.isEmpty = d.members.isEmpty := by simp [defn]
  have e3 : (defn .ilp32 d).members.map (·.name) = d.members.map (·.name) := by
    simp [defn, Function.comp_def]
  have e4 : (defn .ilp32 d).members.length = d.members.length := by simp [defn]
  rw [e1, e2, e3, e4, show (defn .ilp32 d).align = d.align from rfl]
  have e5 := structOffsets_low hE d.members 0 d.align h
  have e6 := unionSizeAlign_low hE d.members h
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp only [show (defn .ilp32 d).kind = d.kind from rfl]
  cases d.kind with
  | struct =>
    simp only
    rw [show structOffsets .ilp32 (envLow E) (defn .ilp32 d).members 0 d.align = _ from e5]
    split <;> rfl
  | union =>
    simp only
    rw [show unionSizeAlign .ilp32 (envLow E) (defn .ilp32 d).members = _ from e6]
    split
    · rfl
    · simp [envLow, infoLow, defn]

theorem define_decl {dm : DataModel} {E E' : TypeEnv} {d : CompositeDef} (h : TypeEnv.define dm E d = some E') :
    ∃ c, E' = c :: E ∧ c.decl = d := by
  unfold TypeEnv.define at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> split at h <;> first | cases h; done | (cases h; exact ⟨_, rfl, rfl⟩)

/-- The types of the program, defined in order after the structure. -/
theorem fold_low : ∀ (ds : List CompositeDef) (E : TypeEnv), NoTag E → (∀ d ∈ ds, d.tag ≠ tag) →
    ds.all (fun d => d.members.all fun m => tyOk m.ty) = true →
    (ds.map (defn .ilp32)).foldlM (init := envLow E) (defStep .ilp32) =
      (ds.foldlM (init := E) (defStep .ilp32)).map envLow ∧
    ∀ E', ds.foldlM (init := E) (defStep .ilp32) = .ok E' → NoTag E'
  | [], E, hE, _, _ => ⟨rfl, fun _ h => by cases h; exact hE⟩
  | d :: ds, E, hE, ht, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hd := ht d List.mem_cons_self
    simp only [List.map_cons, List.foldlM_cons, defStep, define_low hE d hd h.1]
    cases hdef : TypeEnv.define .ilp32 E d with
    | none => exact ⟨rfl, fun _ h => by cases h⟩
    | some E' =>
      obtain ⟨c, rfl, hc⟩ := define_decl hdef
      exact fold_low ds _ (fun ci hci => by
        rcases List.mem_cons.1 hci with rfl | hci
        · rw [hc]; exact hd
        · exact hE ci hci) (fun d h => ht d (List.mem_cons_of_mem _ h)) h.2

theorem define_sDef : TypeEnv.define .ilp32 [] (sDef .ilp32) = some (envLow []) := by
  have e : structOffsets .ilp32 [] (sDef .ilp32).members 0 (sDef .ilp32).align = some ([0, 4], 8, 8) := by
    simp [sDef, structOffsets, sizeAlign, DataModel.sizeOf, U, alignUp, show DataModel.ilp32.sizeofInt = 4 from rfl,
      show DataModel.ilp32.sizeofLongLong = 8 from rfl]
  unfold TypeEnv.define
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  simp only [e, show (sDef .ilp32).kind = .struct from rfl]
  rfl

/-- **The types of the lowered program**, from those of the program. -/
theorem fold_all {cs : List CompositeDef} (ht : ∀ d ∈ cs, d.tag ≠ tag)
    (h : cs.all (fun d => d.members.all fun m => tyOk m.ty) = true) :
    (sDef .ilp32 :: cs.map (defn .ilp32)).foldlM (init := ([] : TypeEnv)) (defStep .ilp32) =
      (cs.foldlM (init := ([] : TypeEnv)) (defStep .ilp32)).map envLow ∧
    ∀ E, cs.foldlM (init := ([] : TypeEnv)) (defStep .ilp32) = .ok E → NoTag E := by
  simp only [List.foldlM_cons, defStep, define_sDef]
  exact fold_low cs [] (fun _ h => by cases h) ht h

theorem memberGo : ∀ (ms : List Member) (os : List Nat) (f : String),
    memberOffset?.go f (ms.map fun m => { m with ty := ty .ilp32 m.ty }) os =
      (memberOffset?.go f ms os).map fun r => (r.1, ty .ilp32 r.2)
  | [], _, _ => by simp [memberOffset?.go]
  | _ :: _, [], _ => by simp [memberOffset?.go]
  | m :: ms, o :: os, f => by
    simp only [List.map_cons, memberOffset?.go]
    split
    · rfl
    · exact memberGo ms os f

/-- Every member keeps its offset. -/
theorem member_low {E : TypeEnv} (k : CompositeKind) (tg f : String) (h : tg ≠ tag) :
    memberOffset? (envLow E) k tg f = (memberOffset? E k tg f).map fun r => (r.1, ty .ilp32 r.2) := by
  unfold memberOffset?
  rw [envLow_find h]
  cases E.find? k tg with
  | none => rfl
  | some ci => exact memberGo ci.decl.members ci.offsets f

/-- The structure in a program that has it (`TC`). -/
theorem tc_low {B : Type} {ctx : Ctx B} {E : TypeEnv} (hE : NoTag E) (hd : ctx.dm = .ilp32)
    (h : ctx.tenv = envLow E) : TC ctx := by
  have e : ∀ f, memberOffset? ctx.tenv .struct tag f = memberOffset?.go f (sDef .ilp32).members [0, 4] := fun f => by
    unfold memberOffset?
    rw [h, envLow_tag hE]
    rfl
  refine ⟨hd, ?_, by rw [e]; rfl, by rw [e]; rfl⟩
  rw [hd, h]
  show Option.map _ ((envLow E).find? .struct tag) = _
  rw [envLow_tag hE]
  rfl

end safecc.Front.Wide
