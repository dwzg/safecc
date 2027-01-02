-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.FastEval
import safecc.Front.Sem.LUnit
import safecc.Front.Sem.LStats
import safecc.C.PlaceKept

/-!
# The evaluator on a fast memory is the evaluator

Each function of `safecc.Front.Sem.FastExpr` and `safecc.Front.Sem.FastEval`
gives on an `FMem` what the function of the same name in the semantics gives
on the memory that it stands for (`FMem.mem`). So `Fast.evalProg` is
`evalProg` (`Fast.evalProg_eq`).
-/

namespace safecc.Front.Sem.Fast

open safecc.C

/-! ## What the results stand for -/

abbrev c3 {α β : Type} (r : α × FMem × β) : α × Mem × β := (r.1, r.2.1.mem, r.2.2)
abbrev c2 {α : Type} (r : α × FMem) : α × Mem := (r.1, r.2.mem)
abbrev c12 {α : Type} (r : FMem × α) : Mem × α := (r.1.mem, r.2)

theorem bindM {ε α α' β β' : Type} {c1 : α → α'} {c2 : β → β'} {x : Except ε α} {y : Except ε α'}
    {f : α → Except ε β} {g : α' → Except ε β'} (h : x.map c1 = y) (hf : ∀ a, (f a).map c2 = g (c1 a)) :
    (x >>= f).map c2 = y >>= g := by
  subst h; cases x with
  | error e => rfl
  | ok a => exact hf a

theorem bind0 {ε α β β' : Type} {c2 : β → β'} {x y : Except ε α}
    {f : α → Except ε β} {g : α → Except ε β'} (h : x = y) (hf : ∀ a, (f a).map c2 = g a) :
    (x >>= f).map c2 = y >>= g := by
  subst h; cases x with
  | error e => rfl
  | ok a => exact hf a

theorem okBind {ε α β : Type} (a : α) (f : α → Except ε β) : ((Except.ok a : Except ε α) >>= f) = f a := rfl

theorem mapOk {ε α β : Type} (a : α) (c : α → β) : (Except.ok a : Except ε α).map c = .ok (c a) := rfl

theorem liftM {α β : Type} {c : α → β} {x : Except UB α} {y : Except UB β} (h : x.map c = y) :
    (lift x).map c = lift y := by subst h; cases x <;> rfl

theorem mapM' {ε α β γ : Type} {c : β → γ} {x : Except ε α} {f : α → β} :
    (Except.map f x).map c = Except.map (fun a => c (f a)) x := by cases x <;> rfl

/-- An evaluation on an `FMem` does what `r` does. -/
abbrev Sim {α β : Type} (rF : FMem → Except Err (α × FMem × β)) (r : Mem → Except Err (α × Mem × β)) : Prop :=
  ∀ m, (rF m).map c3 = r m.mem

variable {dm : DataModel} {σ : PEnv} {fs : FStore} [hfs : StEq fs σ.fst]
  {c : String → List SV → FMem → Except Err (Option SV × FMem)}

/-! ## The accesses -/

theorem readInt_eq (m : FMem) (k : IntKind) (p : Pointer) : readInt dm m k p = Sem.readInt dm m.mem k p := by
  unfold readInt Sem.readInt; rw [FMem.loadBytes_eq]

theorem writeInt_eq (m : FMem) (k : IntKind) (p : Pointer) (x : Int) :
    (writeInt dm m k p x).map FMem.mem = Sem.writeInt dm m.mem k p x := FMem.storeBytes_eq _ _ _ _

theorem bfRaw_eq (m : FMem) (q : Pointer) (bit : Nat) : ∀ n, bfRaw dm m q bit n = Sem.bfRaw dm m.mem q bit n
  | 0 => rfl
  | n + 1 => by simp only [bfRaw, Sem.bfRaw, bfRaw_eq m q bit n, FMem.ptrAdd_eq, readInt_eq]

theorem bfRead_eq (m : FMem) (p : Pointer) (b : BitF) : bfRead dm m p b = Sem.bfRead dm m.mem p b := by
  simp only [bfRead, Sem.bfRead, bfRaw_eq]

theorem readFlt_eq (m : FMem) (k : FloatKind) (p : Pointer) : readFlt m k p = Sem.readFlt m.mem k p := by
  simp only [readFlt, Sem.readFlt, FMem.loadBytes_eq]

theorem readPtr_eq (m : FMem) (p : Pointer) : readPtr dm m p = Sem.readPtr dm m.mem p := by
  simp only [readPtr, Sem.readPtr, FMem.loadBytes_eq, FMem.decodePtr_eq]

theorem readSV_eq (m : FMem) (k : IntKind) (p : Pointer) : readSV dm m k p = Sem.readSV dm m.mem k p := by
  unfold readSV Sem.readSV; rw [FMem.loadBytes_eq]

theorem writeSV_eq (m : FMem) (k : IntKind) (p : Pointer) (v : SV) :
    (writeSV dm m k p v).map FMem.mem = Sem.writeSV dm m.mem k p v := by
  cases v <;> exact FMem.storeBytes_eq _ _ _ _

theorem readVol_eq (m : FMem) (k : IntKind) (p : Pointer) : readVol dm σ m k p = Sem.readVol dm σ m.mem k p := by
  unfold readVol Sem.readVol
  split
  · rfl
  · exact readSV_eq ..

theorem writeVol_eq (m : FMem) (k : IntKind) (p : Pointer) (v : SV) :
    (writeVol dm σ m k p v).map FMem.mem = Sem.writeVol dm σ m.mem k p v := by
  unfold writeVol Sem.writeVol
  split
  · split <;> rfl
  · exact writeSV_eq ..

theorem lconv_eq (m : FMem) (k : Option Cl) (v : SV) : lconv dm σ m k v = Sem.lconv dm σ m.mem k v := by
  unfold lconv Sem.lconv; simp only [readVol_eq, readSV_eq, readPtr_eq, readFlt_eq, FMem.loadBytes_eq]; rfl

theorem padd_eq (m : FMem) (t : CType) (p : Pointer) (n : Int) : padd dm σ m t p n = Sem.padd dm σ m.mem t p n := by
  simp only [padd, Sem.padd, FMem.move_eq]

theorem pdiff_eq (m : FMem) (t : CType) (p q : Pointer) : pdiff dm σ m t p q = Sem.pdiff dm σ m.mem t p q := by
  simp only [pdiff, Sem.pdiff, FMem.dist_eq]

theorem pcmp_eq (m : FMem) (op : DataModel.CmpOp) (p q : Pointer) : pcmp m op p q = Sem.pcmp m.mem op p q := by
  unfold pcmp Sem.pcmp; simp only [FMem.ptrEq_eq, FMem.order_eq]; rfl

theorem pstore_eq (m : FMem) (t : CType) (p : Pointer) (v : SV) :
    (pstore dm σ m t p v).map FMem.mem = Sem.pstore dm σ m.mem t p v := by
  cases t with
  | composite k tag =>
    cases v with
    | agg bs =>
      simp only [pstore, Sem.pstore]
      cases sizeAlign dm σ.tags (.composite k tag) with
      | none => rfl
      | some r =>
        dsimp only
        split
        · exact FMem.storeBytes_eq _ _ _ _
        · rfl
    | _ => rfl
  | _ => cases v <;> first | exact FMem.storeBytes_eq _ _ _ _ | rfl

theorem pconv_eq (E : TypeEnv) (t : CType) (m : FMem) (v : SV) : pconv dm E t m v = Sem.pconv dm E t m.mem v := by
  unfold pconv Sem.pconv; simp only [FMem.intToPtr_eq]; rfl

theorem pToInt_eq (k : IntKind) (m : FMem) (p : Pointer) :
    (pToInt dm k m p).map c2 = Sem.pToInt dm k m.mem p := by
  unfold pToInt Sem.pToInt
  rw [← FMem.ptrToInt_eq, ← FMem.ptrEq_eq]
  split
  · cases m.ptrEq p .null <;> rfl
  · dsimp only; split <;> rfl

theorem vrdMem_eq (k : Option Cl) (v w : SV) (m : FMem) : (vrdMem dm k v w m).mem = Sem.vrdMem dm k v w m.mem := by
  unfold vrdMem Sem.vrdMem; cases vty k <;> rfl

theorem vget_eq (k : IntKind) (m : FMem) (p : Pointer) : (vget dm σ k m p).map c2 = Sem.vget dm σ k m.mem p :=
  bind0 (readVol_eq ..) fun _ => bind0 rfl fun _ => rfl

theorem vput_eq (k : IntKind) (m : FMem) (p : Pointer) (x : SV) :
    (vput dm σ k m p x).map FMem.mem = Sem.vput dm σ k m.mem p x := bindM (writeVol_eq ..) fun _ => rfl

theorem vasgn_eq (k : IntKind) (m : FMem) (p : Pointer) (v : SV) :
    (vasgn dm σ k m p v).map c2 = Sem.vasgn dm σ k m.mem p v :=
  bind0 rfl fun _ => bindM (vput_eq ..) fun _ => rfl

theorem vupd_eq (k : IntKind) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : FMem) (p : Pointer)
    (y : SV) : (vupd dm σ k aop kr post m p y).map c2 = Sem.vupd dm σ k aop kr post m.mem p y := by
  refine bindM (vget_eq ..) fun ⟨old, m1⟩ => ?_
  refine bind0 rfl fun res => ?_
  exact bindM (vput_eq ..) fun _ => rfl

/-- What a store through `qstore` does for an assignment to a volatile pointer or floating
object. -/
theorem vasgnP_eq (t : CType) (m : FMem) (p : Pointer) (v : SV) :
    (vasgnP dm σ t m p v).map c2 = Sem.vasgnP dm σ t m.mem p v :=
  bindM (pstore_eq ..) fun _ => rfl

theorem vupdP_eq (q : Quals) (t : CType) (aop : DataModel.ArithOp) (post : Bool) (m : FMem) (p : Pointer) (y : SV) :
    (vupdP dm σ q t aop post m p y).map c2 = Sem.vupdP dm σ q t aop post m.mem p y := by
  unfold vupdP Sem.vupdP
  refine bind0 (readPtr_eq ..) fun old => ?_
  refine bind0 (FMem.move_eq ..) fun new => ?_
  exact bindM (vasgnP_eq ..) fun _ => rfl

theorem vupdT_eq (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : FMem) (p : Pointer) (y : SV) :
    (vupdT dm σ t aop kr post m p y).map c2 = Sem.vupdT dm σ t aop kr post m.mem p y := by
  cases t with
  | int k => exact vupd_eq ..
  | pointer q u => exact vupdP_eq ..
  | _ => rfl

/-! ## The operators -/

theorem runOp_eq (f : FStore) {st : FpStore} [h : StEq f st] (o : FOp) (m : FMem) :
    (runOp dm f o m).map c2 = Sem.runOp dm st o m.mem := by
  have h := h.eq o m
  unfold runOp Sem.runOp fpRun
  cases o.val dm with
  | none => rfl
  | some v =>
    dsimp only
    rcases hf : f o m with _ | m' <;> rcases hs : st o m.mem with _ | as <;> rw [hf, hs] at h <;>
      simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at h
    · rfl
    · simp only [Except.map, c2, h]

theorem vjoin_eq (f : FStore) {st : FpStore} [StEq f st] (k : Option Cl) (w : SV) (m : FMem) :
    (vjoin dm f k w m).map FMem.mem = Sem.vjoin dm st k w m.mem := by
  unfold vjoin Sem.vjoin
  generalize vty k = o
  rcases o with _ | t
  · rfl
  cases t with
  | float k =>
    cases k with
    | longDouble =>
      dsimp only
      rw [← runOp_eq f]; cases runOp dm f (.ldc w.toBits) m <;> rfl
    | _ => rfl
  | _ => rfl

theorem qconv_eq (k : Option Cl) (r : SV × FMem × BFoot) :
    (qconv dm σ fs k r).map c3 = Sem.qconv dm σ k (c3 r) := by
  obtain ⟨v, m, f⟩ := r
  unfold qconv Sem.qconv
  refine bind0 (by simp only [lconv_eq]) fun w => bindM ?_ fun _ => rfl
  rw [vjoin_eq fs (st := σ.fst), vrdMem_eq]

theorem qnum_eq {rF r} (h : Sim rF r) : Sim (qnum rF) (Sem.qnum r) := fun m =>
  bindM (h m) fun ⟨_, _, _⟩ => bind0 rfl fun _ => rfl

theorem qnumFor_eq (k : IntKind) {rF r} (h : Sim rF r) : Sim (qnumFor k rF) (Sem.qnumFor k r) := by
  unfold qnumFor Sem.qnumFor
  split
  · exact h
  · exact qnum_eq h

theorem qconvN_eq (k : Option Cl) (r : SV × FMem × BFoot) :
    (qconvN dm σ fs k r).map c3 = Sem.qconvN dm σ k (c3 r) :=
  bindM (qconv_eq k r) fun ⟨_, _, _⟩ => bind0 rfl fun _ => rfl

theorem qmap_eq {rF r} {gF : FMem → SV → Except UB SV} {g : Mem → SV → Except UB SV} (h : Sim rF r)
    (hg : ∀ m v, gF m v = g m.mem v) : Sim (qmap rF gF) (Sem.qmap r g) := fun m =>
  bindM (h m) fun ⟨v, m1, f⟩ => bind0 (by simp only [hg]) fun _ => rfl

theorem vaStartRun_eq (p : Pointer) : Sim (vaStartRun dm σ fs p) (Sem.vaStartRun dm σ p) :=
  qmap_eq (fun _ => qconv_eq ..) fun _ _ => pconv_eq ..

theorem slotRun_eq (t : CType) (p : Pointer) (i : Nat) :
    Sim (slotRun dm σ t p i) (Sem.slotRun dm σ t p i) := fun m =>
  bind0 (by simp only [padd_eq]) fun q => bind0 (by simp only [pconv_eq]) fun _ => rfl

theorem qtrailCons_eq {rF RF : FMem → Except Err (FMem × BFoot)} {r R : Mem → Except Err (Mem × BFoot)}
    (h : ∀ m, (rF m).map c12 = r m.mem) (h' : ∀ m, (RF m).map c12 = R m.mem) (m : FMem) :
    (qtrailCons rF RF m).map c12 = Sem.qtrailCons r R m.mem := by
  refine bindM (h m) fun ⟨m1, f1⟩ => bindM (h' m1) fun ⟨m2, f2⟩ => ?_
  dsimp only
  split <;> rfl

theorem qmapM_eq {rF r} {gF : FMem → SV → Except UB (SV × FMem)} {g : Mem → SV → Except UB (SV × Mem)}
    (h : Sim rF r) (hg : ∀ m v, (gF m v).map c2 = g m.mem v) : Sim (qmapM rF gF) (Sem.qmapM r g) := fun m =>
  bindM (h m) fun ⟨v, m1, _⟩ => bindM (liftM (hg m1 v)) fun _ => rfl

theorem qbin_eq {rF r sF s} {gF : FMem → SV → SV → Except UB SV} {g : Mem → SV → SV → Except UB SV}
    (h : Sim rF r) (h' : Sim sF s) (hg : ∀ m v w, gF m v w = g m.mem v w) :
    Sim (qbin rF sF gF) (Sem.qbin r s g) := fun m => by
  refine bindM (h m) fun ⟨v1, m1, f1⟩ => bindM (h' m1) fun ⟨v2, m2, f2⟩ => ?_
  dsimp only
  split
  · rfl
  · exact bind0 (by simp only [hg]) fun _ => rfl

theorem qseq_eq {rF r} (f : BFoot) (h : Sim rF r) : Sim (qseq f rF) (Sem.qseq f r) := fun m =>
  bindM (h m) fun _ => rfl

theorem settled_eq {rF r} (h : Sim rF r) : Sim (settled rF) (Sem.settled r) := fun m =>
  bindM (h m) fun _ => rfl

theorem qstore_eq {rF r sF s} {gF : FMem → Pointer → SV → Except UB (SV × FMem)}
    {g : Mem → Pointer → SV → Except UB (SV × Mem)} (t : CType) (b : Bool) (h : Sim rF r) (h' : Sim sF s)
    (hg : ∀ m p v, (gF m p v).map c2 = g m.mem p v) :
    Sim (qstore dm σ t b rF sF gF) (Sem.qstore dm σ t b r s g) := fun m => by
  refine bindM (h m) fun ⟨v1, m1, f1⟩ => bindM (h' m1) fun ⟨v2, m2, f2⟩ => ?_
  dsimp only
  split
  · rfl
  · exact bindM (liftM (hg ..)) fun _ => rfl

theorem qupd_eq (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : FMem) (p : Pointer)
    (y : SV) : (qupd dm σ t aop kr post m p y).map c2 = Sem.qupd dm σ t aop kr post m.mem p y := by
  cases t with
  | int k => exact bind0 (readSV_eq ..) fun _ => bind0 rfl fun _ => bind0 rfl fun _ => bindM (writeInt_eq ..) fun _ => rfl
  | pointer q t' =>
    exact bind0 (readPtr_eq ..) fun _ => bind0 (FMem.move_eq ..) fun _ => bindM (pstore_eq ..) fun _ => rfl
  | _ => rfl

theorem keepInt_eq (st : Option Pointer) (m : FMem) (x : Int) :
    (keepInt dm st m x).map FMem.mem = Sem.keepInt dm st m.mem x := by
  unfold keepInt Sem.keepInt; split
  · exact liftM (writeInt_eq ..)
  · rfl

theorem qvupd_eq {rF r sF s} (st : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) (h : Sim rF r) (h' : Sim sF s) :
    Sim (qvupd dm σ st t aop kr post rF sF) (Sem.qvupd dm σ st t aop kr post r s) := fun m =>
  bindM (h' m) fun ⟨_, _, _⟩ => bindM (keepInt_eq ..) fun m2 => bindM (h m2) fun ⟨_, m3, _⟩ =>
    qstore_eq _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => vupdT_eq ..) m3

theorem fpConv_eq {rF r} (f : FStore) {st : FpStore} [StEq f st] (t vt : CType) (h : Sim rF r) :
    Sim (fpConv dm f t vt rF) (Sem.fpConv dm st t vt r) := fun m => by
  refine bindM (h m) fun ⟨v, m1, f⟩ => ?_
  dsimp only
  cases convOp t (v.cst vt) with
  | some o => exact bindM (runOp_eq ..) fun _ => rfl
  | none => rfl

theorem fpBin_eq {rF r sF s} (f f1 f2 : FStore) {st s1 s2 : FpStore} [StEq f st] [StEq f1 s1] [StEq f2 s2] (k : FloatKind) (op : Nat → Nat → FOp) (t1 t2 : CType)
    (h : Sim rF r) (h' : Sim sF s) :
    Sim (fpBin dm f f1 f2 k op t1 t2 rF sF) (Sem.fpBin dm st s1 s2 k op t1 t2 r s) := fun m => by
  refine bindM (fpConv_eq _ _ _ h m) fun ⟨v1, m1, f1⟩ => bindM (fpConv_eq _ _ _ h' m1) fun ⟨v2, m2, f2⟩ => ?_
  dsimp only
  split
  · rfl
  · exact bindM (runOp_eq ..) fun _ => rfl

theorem fpUn_eq {rF r} (f : FStore) {st : FpStore} [StEq f st] (op : Nat → FOp) (h : Sim rF r) :
    Sim (fpUn dm f op rF) (Sem.fpUn dm st op r) := fun m =>
  bindM (h m) fun _ => bindM (runOp_eq ..) fun _ => rfl

/-! ## Calls -/

/-- The calls mean on an `FMem` what `call` says. -/
def CallsEq (c : String → List SV → FMem → Except Err (Option SV × FMem))
    (call : String → List SV → Mem → Except Err (Option SV × Mem)) : Prop :=
  ∀ g vs m, (c g vs m).map c2 = call g vs m.mem

theorem qargsCons_eq {rF r} {RF : FMem → Except Err (List SV × FMem × BFoot)} {R} (h : Sim rF r) (h' : Sim RF R) :
    Sim (qargsCons rF RF) (Sem.qargsCons r R) := fun m => by
  refine bindM (h m) fun ⟨v1, m1, f1⟩ => bindM (h' m1) fun ⟨v2, m2, f2⟩ => ?_
  dsimp only
  split <;> rfl

theorem qcall_eq {RF : FMem → Except Err (List SV × FMem × BFoot)} {R} {gF : List SV → FMem → Except Err (Option SV × FMem)}
    {g} (h : Sim RF R) (hg : ∀ vs m, (gF vs m).map c2 = g vs m.mem) : Sim (qcall RF gF) (Sem.qcall R g) := fun m =>
  bindM (h m) fun ⟨vs, m1, f⟩ => bindM (hg vs m1) fun ⟨v, m2⟩ => by cases v <;> rfl

theorem qcallD_eq {RF : FMem → Except Err (List SV × FMem × BFoot)} {R} {gF : List SV → FMem → Except Err (Option SV × FMem)}
    {g} (h : Sim RF R) (hg : ∀ vs m, (gF vs m).map c2 = g vs m.mem) : Sim (qcallD RF gF) (Sem.qcallD R g) := fun m =>
  bindM (h m) fun ⟨vs, m1, _⟩ => bindM (hg vs m1) fun _ => rfl

theorem callVia_eq (hc : CallsEq c σ.call) (r : CType) (ps : List CType) (vs : List SV) (m : FMem) :
    (callVia σ c r ps vs m).map c2 = Sem.callVia σ r ps vs m.mem := by
  cases vs with
  | nil => rfl
  | cons fv vs =>
    simp only [callVia, Sem.callVia, ← FMem.fnOfPtr_eq]
    cases m.fnOfPtr fv.toPtr with
    | none => rfl
    | some g =>
      dsimp only
      split
      · exact hc g vs m
      · rfl

theorem derefFn_eq (m : FMem) (v : SV) : derefFn m v = Sem.derefFn m.mem v := by
  simp only [derefFn, Sem.derefFn, FMem.fnOfPtr_eq]

theorem callRun_eq (hc : CallsEq c σ.call) (f : Ast.Expr) (k : Option Cl) {FF F}
    {RF : List CType → FMem → Except Err (List SV × FMem × BFoot)} {R} (d : Bool) (hF : Sim FF F)
    (hR : ∀ ps, Sim (RF ps) (R ps)) : Sim (callRun σ c f k FF RF d) (Sem.callRun σ f k F R d) := fun m => by
  unfold callRun Sem.callRun
  cases fnId σ f with
  | some r =>
    obtain ⟨g, r, ps⟩ := r
    dsimp only
    split
    · exact qcallD_eq (hR ps) (hc g) m
    · exact qcall_eq (hR ps) (hc g) m
  | none =>
    dsimp only
    split <;> rename_i h <;> simp only [h]
    · split
      · exact qcallD_eq (qargsCons_eq hF (hR _)) (callVia_eq hc _ _) m
      · exact qcall_eq (qargsCons_eq hF (hR _)) (callVia_eq hc _ _) m
    · rfl

/-! ## Conversions -/

theorem ptrConvRun_eq (t : CType) (k : Option Cl) {rF r} (h : Sim rF r) :
    Sim (ptrConvRun dm σ fs t k rF) (Sem.ptrConvRun dm σ t k r) := by
  unfold ptrConvRun Sem.ptrConvRun
  cases t <;> cases k.map Cl.vt <;> try (first | exact h | exact qnumFor_eq _ h)
  all_goals rename_i a <;> cases a <;> try (first | exact h | exact qnumFor_eq _ h)
  all_goals dsimp only
  all_goals first
    | exact fpConv_eq _ _ _ (qnum_eq h)
    | exact qnumFor_eq _ h
    | exact qmapM_eq h (fun _ _ => pToInt_eq ..)
    | (split
       · first | exact h | exact fpConv_eq _ _ _ (qnum_eq h)
       · first | exact h | exact qmap_eq h fun _ _ => pconv_eq ..)

theorem qtest_eq (f : FStore) {st : FpStore} [StEq f st] (k : Option Cl) {rF r} (h : Sim rF r) :
    Sim (qtest dm f k rF) (Sem.qtest dm st k r) := by
  unfold qtest Sem.qtest
  cases k.map Cl.vt with
  | none => exact h
  | some t =>
    cases t with
    | pointer q t => exact qmap_eq h fun m v => by simp only [FMem.ptrEq_eq]
    | float k => exact fpUn_eq _ _ h
    | _ => exact h

theorem condArm_eq (t : CType) (k : Option Cl) {rF r} (h : Sim rF r) :
    Sim (condArm dm σ fs t k rF) (Sem.condArm dm σ t k r) := by
  unfold condArm Sem.condArm
  split <;> rename_i h1 <;> simp only [h1]
  · exact qmap_eq h fun _ _ => rfl
  · exact ptrConvRun_eq _ _ h

theorem castRun_eq (tn : Ast.TypeName) (off : Option Nat) (k : Option Cl) {rF r} (h : Sim rF r) :
    Sim (castRun dm σ fs tn off k rF) (Sem.castRun dm σ tn off k r) := fun m => by
  unfold castRun Sem.castRun
  have hq : (qmap (match ltyName σ.stags σ.tds tn with
      | some (.int k) => qnumFor k rF
      | _ => qnum rF) (fun m1 v =>
      match ltyName σ.stags σ.tds tn with
      | some (.int k) => pure (v.conv dm k)
      | some (.pointer _ t) => pconv dm σ.tags t m1 v
      | _ => pure v) m).map c3 = Sem.qmap (match ltyName σ.stags σ.tds tn with
      | some (.int k) => Sem.qnumFor k r
      | _ => Sem.qnum r) (fun m1 v =>
      match ltyName σ.stags σ.tds tn with
      | some (.int k) => pure (v.conv dm k)
      | some (.pointer _ t) => Sem.pconv dm σ.tags t m1 v
      | _ => pure v) m.mem := qmap_eq (by
        cases ltyName σ.stags σ.tds tn with
        | none => exact qnum_eq h
        | some t => cases t <;> first | exact qnumFor_eq _ h | exact qnum_eq h) (fun _ _ => by
        cases ltyName σ.stags σ.tds tn with
        | none => rfl
        | some t => cases t <;> first | rfl | exact pconv_eq ..) m
  generalize ltyName σ.stags σ.tds tn = T at hq ⊢
  generalize k.map Cl.vt = V
  cases T with
  | none => exact hq
  | some T =>
    cases T <;> cases V <;> try exact hq
    all_goals rename_i a <;> cases a <;> try exact hq
    all_goals dsimp only
    all_goals first
      | exact fpConv_eq _ _ _ (qnum_eq h) m
      | (cases off with
         | none => exact qmapM_eq h (fun _ _ => pToInt_eq ..) m
         | some o => rfl)
      | (split
         · exact fpConv_eq _ _ _ (qnum_eq h) m
         · exact h m)

/-! ## Bit-fields -/

theorem bfStoreBytes_eq (q : Pointer) (bit w U : Nat) (m : FMem) : ∀ n,
    (bfStoreBytes dm q bit w U m n).map FMem.mem = Sem.bfStoreBytes dm q bit w U m.mem n
  | 0 => rfl
  | n + 1 => by
    refine bindM (bfStoreBytes_eq q bit w U m n) fun m' => ?_
    refine bind0 (FMem.ptrAdd_eq ..) fun p => ?_
    dsimp only
    split
    · exact bind0 rfl fun _ => bindM (writeInt_eq ..) fun m'' => bind0 (readInt_eq ..) fun _ => rfl
    · exact bind0 (readInt_eq ..) fun _ => bindM (writeInt_eq ..) fun m'' => bind0 (readInt_eq ..) fun _ => rfl

theorem qbfUpd_eq (aop : DataModel.ArithOp) (ck kr : IntKind) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfUpd dm aop ck kr rF sF) (Sem.qbfUpd dm aop ck kr r s) :=
  qbin_eq (qmap_eq h fun _ _ => rfl) (qmap_eq h' fun _ _ => rfl) fun _ _ _ => rfl

theorem qbfStore_eq (b : BitF) (ps : Pointer) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfStore dm b ps rF sF) (Sem.qbfStore dm b ps r s) := fun m => by
  refine bindM (h m) fun ⟨p, m1, fl⟩ => bindM (h' m1) fun ⟨v, m2, fr⟩ => ?_
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  refine bindM (liftM (writeInt_eq ..)) fun m3 => bind0 (by simp only [readInt_eq]) fun x => ?_
  exact bindM (liftM (bfStoreBytes_eq ..)) fun _ => rfl

theorem qbfStoreR_eq (b : BitF) (ps : Pointer) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfStoreR dm b ps rF sF) (Sem.qbfStoreR dm b ps r s) := fun m =>
  bindM (h' m) fun ⟨_, m1, _⟩ => qbfStore_eq _ _ h (fun _ => rfl) m1

theorem qstashed_eq (ps : Pointer) (kr : IntKind) (y : SV) (fr : BFoot) :
    Sim (qstashed dm ps kr y fr) (Sem.qstashed dm ps kr y fr) := fun m =>
  bind0 (by simp only [readInt_eq]) fun _ => by split <;> rfl

theorem qbfUpdR_eq (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp) (kr : IntKind) {rF r sF s tF t}
    (h : Sim rF r) (h' : Sim sF s) (h2 : Sim tF t) :
    Sim (qbfUpdR dm b ps aop kr rF sF tF) (Sem.qbfUpdR dm b ps aop kr r s t) := fun m =>
  bindM (h2 m) fun ⟨_, _, _⟩ => bindM (liftM (writeInt_eq ..)) fun m2 =>
    qbfStore_eq _ _ h (qbfUpd_eq _ _ _ h' (qstashed_eq _ _ _ _)) m2

theorem qbfPost_eq (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfPost dm b ps aop rF sF) (Sem.qbfPost dm b ps aop r s) := fun m => by
  refine bindM (h m) fun ⟨p, m1, fl⟩ => bindM (h' m1) fun ⟨v, m2, fr⟩ => ?_
  dsimp only
  split
  · rfl
  refine bindM (liftM (writeInt_eq ..)) fun m3 => bind0 (by simp only [readInt_eq]) fun y => ?_
  refine bind0 rfl fun nv => ?_
  exact bindM (liftM (bfStoreBytes_eq ..)) fun _ => rfl

theorem qbfGet_eq (b : BitF) {rF r} (h : Sim rF r) : Sim (qbfGet dm b rF) (Sem.qbfGet dm b r) := fun m =>
  bindM (h m) fun ⟨_, _, _⟩ => bind0 (by simp only [bfRead_eq]) fun _ => rfl

theorem placed_eq (pp q : Pointer) : Sim (placed dm pp q) (Sem.placed dm pp q) := fun m =>
  bind0 (by simp only [readPtr_eq]) fun p => by
    split
    · rfl
    · rfl

theorem qbfPlaced_eq (b : BitF) (pp : Pointer) (fr : BFoot) {rF r KF K} (h : Sim rF r)
    (hK : ∀ {xF x}, Sim xF x → Sim (KF xF) (K x)) :
    Sim (qbfPlaced dm b pp rF fr KF) (Sem.qbfPlaced dm b pp r fr K) := fun m => by
  refine bindM (h m) fun ⟨p, m1, fl⟩ => ?_
  dsimp only
  split
  · rfl
  refine bindM (liftM (FMem.storeBytes_eq ..)) fun m2 => bindM (placed_eq _ _ m2) fun _ => ?_
  exact bindM (hK (placed_eq _ _) m2) fun _ => rfl

theorem qbfStoreP_eq (b : BitF) (ps pp : Pointer) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfStoreP dm b ps pp rF sF) (Sem.qbfStoreP dm b ps pp r s) := fun m =>
  bindM (h' m) fun ⟨_, _, _⟩ => bindM (liftM (writeInt_eq ..)) fun m2 =>
    qbfPlaced_eq _ _ _ h (fun hx => qbfStore_eq _ _ hx (qstashed_eq _ _ _ _)) m2

theorem qbfUpdP_eq (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) (kr : IntKind) {rF r sF s}
    (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfUpdP dm b ps pp aop kr rF sF) (Sem.qbfUpdP dm b ps pp aop kr r s) := fun m =>
  bindM (h' m) fun ⟨_, _, _⟩ => bindM (liftM (writeInt_eq ..)) fun m2 =>
    qbfPlaced_eq _ _ _ h
      (fun hx => qbfStore_eq _ _ hx (qbfUpd_eq _ _ _ (qbfGet_eq _ hx) (qstashed_eq _ _ _ _))) m2

theorem qbfPlacedL_eq (b : BitF) (pp : Pointer) {keepF : FMem → SV → Except UB FMem} {keep : Mem → SV → Except UB Mem}
    (hk : ∀ m y, (keepF m y).map FMem.mem = keep m.mem y) {rF r sF s KF K} (h : Sim rF r) (h' : Sim sF s)
    (hK : ∀ {y fr xF x}, Sim xF x → Sim (KF y fr xF) (K y fr x)) :
    Sim (qbfPlacedL dm b pp keepF rF sF KF) (Sem.qbfPlacedL dm b pp keep r s K) := fun m => by
  refine bindM (h m) fun ⟨p, m1, fl⟩ => ?_
  dsimp only
  refine bindM (liftM (FMem.storeBytes_eq ..)) fun m2 => bindM (placed_eq _ _ m2) fun _ => ?_
  refine bindM (h' m2) fun ⟨y, m3, fr⟩ => ?_
  dsimp only
  split
  · rfl
  refine bindM (liftM (hk ..)) fun m4 => ?_
  exact bindM (hK (placed_eq _ _) m4) fun _ => rfl

/-! ### Volatile bit-fields -/

theorem qoff_eq (o : Nat) {rF r} (h : Sim rF r) : Sim (qoff dm o rF) (Sem.qoff dm o r) :=
  qmap_eq h fun _ _ => rfl

theorem unitAddr_eq (uk : IntKind) (o : Nat) (m : FMem) (v : SV) :
    unitAddr dm σ uk o m v = Sem.unitAddr dm σ uk o m.mem v := by
  unfold unitAddr Sem.unitAddr
  simp only [padd_eq, pconv_eq]

theorem unitGet_eq (uk : IntKind) (o : Nat) {rF r} (h : Sim rF r) :
    Sim (unitGet dm σ uk o rF) (Sem.unitGet dm σ uk o r) := fun m =>
  bindM (h m) fun ⟨_, _, _⟩ => bind0 (by simp only [unitAddr_eq]) fun _ =>
    bindM (liftM (vget_eq ..)) fun ⟨_, _⟩ => rfl

theorem unitOld_eq (uk : IntKind) (b : BitF) {rF r} (h : Sim rF r) :
    Sim (unitOld dm uk b rF) (Sem.unitOld dm uk b r) := fun m => by
  unfold unitOld Sem.unitOld
  split
  · rfl
  · exact h m

theorem unitPut_eq (uk : IntKind) (o sh : Nat) (b : BitF) (ps : Pointer) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (unitPut dm σ uk o sh b ps rF sF) (Sem.unitPut dm σ uk o sh b ps r s) := fun m => by
  refine bindM (h m) fun ⟨p, m1, fl⟩ => bind0 (by simp only [unitAddr_eq]) fun q => ?_
  dsimp only
  split
  · rfl
  refine bindM (unitOld_eq _ _ h' m1) fun ⟨_, m2, _⟩ => bind0 (by simp only [readInt_eq]) fun y => ?_
  exact bindM (liftM (vput_eq ..)) fun _ => rfl

theorem unitVal_eq (b : BitF) (ps : Pointer) : Sim (unitVal dm b ps) (Sem.unitVal dm b ps) := fun m =>
  bind0 (by simp only [readInt_eq]) fun _ => rfl

theorem unitStore_eq (uk : IntKind) (o sh : Nat) (b : BitF) (ps : Pointer) {rF r sF s tF t} (h : Sim rF r)
    (h' : Sim sF s) (h2 : Sim tF t) :
    Sim (unitStore dm σ uk o sh b ps rF sF tF) (Sem.unitStore dm σ uk o sh b ps r s t) := fun m =>
  bindM (h2 m) fun ⟨_, _, _⟩ => bindM (liftM (writeInt_eq ..)) fun m2 =>
    bindM (unitPut_eq _ _ _ _ _ h h' m2) fun ⟨_, m3, _⟩ => bindM (unitVal_eq _ _ m3) fun _ => rfl

theorem unitUpd_eq (uk : IntKind) (o sh : Nat) (b : BitF) (ps pu : Pointer) (post : Bool) {rF r newF new} (h : Sim rF r)
    (hn : ∀ {xF x}, Sim xF x → Sim (newF xF) (new x)) :
    Sim (unitUpd dm σ uk o sh b ps pu post newF rF) (Sem.unitUpd dm σ uk o sh b ps pu post new r) := fun m => by
  refine bindM (unitGet_eq _ _ h m) fun ⟨u, m1, f⟩ => bindM (liftM (writeInt_eq ..)) fun m2 => ?_
  have hr := qstashed_eq (dm := dm) pu (uwork uk) u {}
  have hc : Sim _ _ := qmap_eq (gF := fun _ w => .ok (.int (bfValue dm b.kind b.width (w.toInt / 2 ^ sh % 2 ^ b.width))))
    (g := fun _ w => .ok (.int (bfValue dm b.kind b.width (w.toInt / 2 ^ sh % 2 ^ b.width)))) hr fun _ _ => rfl
  refine bindM (unitStore_eq _ _ _ _ _ h hr (hn hc) m2) fun ⟨v, m3, _⟩ => ?_
  cases post
  · rfl
  · exact bindM (hc m3) fun _ => rfl

theorem qvbGet_eq (b : BitF) (u : BUnit) {rF r} (h : Sim rF r) : Sim (qvbGet dm σ b u rF) (Sem.qvbGet dm σ b u r) :=
  fun m => bindM (unitGet_eq _ _ (qoff_eq _ h) m) fun ⟨_, _, _⟩ => by
    dsimp only
    split <;> rfl

theorem qvbBy_eq (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) {keepF : FMem → SV → Except UB FMem}
    {keep : Mem → SV → Except UB Mem} (hk : ∀ m y, (keepF m y).map FMem.mem = keep m.mem y) {rF r sF s KF K} (h : Sim rF r)
    (h' : Sim sF s) (hK : ∀ {y fr xF x}, Sim xF x → Sim (KF xF y fr) (K x y fr)) :
    Sim (qvbBy dm w p b u rF sF keepF KF) (Sem.qvbBy dm w p b u r s keep K) := fun m => by
  have twice : ((do
      let (y, m1, fr) ← sF m
      let m2 ← lift (keepF m1 y)
      let (q, _, fl) ← rF m2
      let sp := bfSpan dm b q.toPtr
      if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
      let (v, m3, _) ← KF (qoff dm b.off rF) y fr m2
      pure (v, m3, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)) : Except Err (SV × FMem × BFoot)).map c3 =
      (do
      let (y, m1, fr) ← s m.mem
      let m2 ← lift (keep m1 y)
      let (q, _, fl) ← r m2
      let sp := bfSpan dm b q.toPtr
      if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
      let (v, m3, _) ← K (Sem.qoff dm b.off r) y fr m2
      pure (v, m3, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)) := by
    refine bindM (h' m) fun ⟨y, m1, fr⟩ => bindM (liftM (hk ..)) fun m2 => bindM (h m2) fun ⟨q, _, fl⟩ => ?_
    dsimp only
    split
    · rfl
    exact bindM (hK (qoff_eq _ h) m2) fun _ => rfl
  cases w with
  | after =>
    cases p with
    | none => exact twice
    | some pp =>
      exact bindM (h' m) fun ⟨y, m1, fr⟩ => bindM (liftM (hk ..)) fun m2 =>
        qbfPlaced_eq _ _ _ h (fun hx => hK (qoff_eq _ hx)) m2
  | before =>
    cases p with
    | none => exact twice
    | some pp => exact qbfPlacedL_eq (KF := fun y fr r => KF (qoff dm 0 r) y fr) (K := fun y fr r => K (Sem.qoff dm 0 r) y fr) _ _ hk h h' (fun hx => hK (qoff_eq _ hx)) m
  | _ => exact twice

theorem updOf_eq (b : BitF) (fr : BFoot) {rF r EF E} (h : Sim rF r) (h' : Sim EF E) :
    Sim (updOf dm b rF fr EF) (Sem.updOf dm b r fr E) := fun m => by
  refine bindM (h m) fun ⟨q, _, _⟩ => ?_
  dsimp only
  split
  · rfl
  · exact h' m

theorem keepAt_eq (ps : Pointer) (m : FMem) (y : SV) : (keepAt dm ps m y).map FMem.mem = Sem.keepAt dm ps m.mem y :=
  writeInt_eq ..

theorem qvbStore_eq (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps : Pointer) {rF r sF s} (h : Sim rF r)
    (h' : Sim sF s) : Sim (qvbStore dm σ w p b u ps rF sF) (Sem.qvbStore dm σ w p b u ps r s) :=
  qvbBy_eq _ _ _ _ (keepAt_eq ps) h (qmap_eq h' fun _ _ => rfl) fun hx =>
    unitStore_eq _ _ _ _ _ hx (unitGet_eq _ _ hx) (qstashed_eq _ _ _ _)

theorem qvbUpd_eq (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps pu : Pointer) (aop : DataModel.ArithOp)
    (kr : IntKind) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qvbUpd dm σ w p b u ps pu aop kr rF sF) (Sem.qvbUpd dm σ w p b u ps pu aop kr r s) :=
  qvbBy_eq _ _ _ _ (keepAt_eq ps) h h' fun hx =>
    updOf_eq _ _ hx (unitUpd_eq _ _ _ _ _ _ _ hx fun hc => qbfUpd_eq _ _ _ hc (qstashed_eq _ _ _ _))

theorem qvbPost_eq (w : LvWay) (p : Option Pointer) (b : BitF) (u : BUnit) (ps pu : Pointer) (aop : DataModel.ArithOp)
    {rF r} (h : Sim rF r) : Sim (qvbPost dm σ w p b u ps pu aop rF) (Sem.qvbPost dm σ w p b u ps pu aop r) :=
  qvbBy_eq _ _ _ _ (fun _ _ => rfl) h (fun _ => rfl) fun hx =>
    unitUpd_eq _ _ _ _ _ _ _ hx fun hc => qbfUpd_eq _ _ _ hc fun _ => rfl

theorem qbfStoreL_eq (b : BitF) (ps pp : Pointer) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfStoreL dm b ps pp rF sF) (Sem.qbfStoreL dm b ps pp r s) :=
  qbfPlacedL_eq _ _ (fun _ _ => writeInt_eq ..) h h' fun hx => qbfStore_eq _ _ hx (qstashed_eq _ _ _ _)

theorem qbfUpdL_eq (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) (kr : IntKind) {rF r sF s}
    (h : Sim rF r) (h' : Sim sF s) :
    Sim (qbfUpdL dm b ps pp aop kr rF sF) (Sem.qbfUpdL dm b ps pp aop kr r s) :=
  qbfPlacedL_eq _ _ (fun _ _ => writeInt_eq ..) h h' fun hx =>
    qbfStore_eq _ _ hx (qbfUpd_eq _ _ _ (qbfGet_eq _ hx) (qstashed_eq _ _ _ _))

theorem qbfGetP_eq (b : BitF) (pp : Pointer) {rF r} (h : Sim rF r) :
    Sim (qbfGetP dm b pp rF) (Sem.qbfGetP dm b pp r) := fun m => by
  refine bindM (h m) fun ⟨p, m1, fl⟩ => ?_
  dsimp only
  split
  · rfl
  refine bindM (liftM (FMem.storeBytes_eq ..)) fun m2 => bindM (placed_eq _ _ m2) fun _ => ?_
  exact bindM (qbfGet_eq _ (placed_eq _ _) m2) fun _ => rfl

theorem qbfPostP_eq (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) {rF r} (h : Sim rF r) :
    Sim (qbfPostP dm b ps pp aop rF) (Sem.qbfPostP dm b ps pp aop r) :=
  qbfPlaced_eq _ _ _ h fun hx => qbfPost_eq _ _ _ hx (qbfGet_eq _ hx)

/-! ## Initializer lists -/

theorem storeAt_eq (t : CType) (m : FMem) (p : Pointer) (v : SV) :
    (do
      let m' ← pstore dm σ m t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m') : Except UB (SV × FMem)).map c2 = (do
      let m' ← Sem.pstore dm σ m.mem t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← Sem.lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m') : Except UB (SV × Mem)) :=
  bindM (pstore_eq ..) fun _ => bind0 (lconv_eq ..) fun _ => rfl

/-- `storeAt_eq` for an object that is volatile if `vq`. -/
theorem storeAtV_eq (vq : Bool) (t : CType) (m : FMem) (p : Pointer) (v : SV) :
    (if vq then vasgnP dm σ t m p v else do
      let m' ← pstore dm σ m t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m') : Except UB (SV × FMem)).map c2 = (if vq then Sem.vasgnP dm σ t m.mem p v else do
      let m' ← Sem.pstore dm σ m.mem t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← Sem.lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m') : Except UB (SV × Mem)) := by
  cases vq
  · exact storeAt_eq ..
  · exact vasgnP_eq ..

theorem lstore_eq (m : FMem) (t : CType) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    (lstore dm σ m t rF sF).map FMem.mem = Sem.lstore dm σ m.mem t r s := by
  unfold lstore Sem.lstore
  rw [mapM', ← qstore_eq t false h h' (storeAt_eq t), mapM']
  rfl

theorem lstep_eq {rF r} (h : Sim rF r) (l : LStep) : Sim (lstep dm σ rF l) (Sem.lstep dm σ r l) := by
  unfold lstep Sem.lstep
  cases l with
  | elem t i => exact qbin_eq h (fun _ => rfl) fun _ _ _ => padd_eq ..
  | mem o => exact qmap_eq h fun _ _ => rfl

theorem lat_eq (p : Pointer) (path : List LStep) : Sim (lat dm σ p path) (Sem.lat dm σ p path) := by
  unfold lat Sem.lat
  have : ∀ {rF r}, Sim rF r → Sim (path.foldl (lstep dm σ) rF) (path.foldl (Sem.lstep dm σ) r) := by
    induction path with
    | nil => exact fun h => h
    | cons l path ih => exact fun h => ih (lstep_eq h l)
  exact this fun _ => rfl

theorem lzeroRun_eq (f : FStore) {st : FpStore} [StEq f st] (t : CType) : Sim (lzeroRun dm f t) (Sem.lzeroRun dm st t) := by
  intro m
  cases t with
  | float k =>
    cases k with
    | longDouble => exact bindM (runOp_eq ..) fun _ => rfl
    | _ => rfl
  | _ => rfl

theorem lzeros_eq (p : Pointer) : ∀ (zs : List (Nat × CType × List LStep)) (m : FMem),
    (lzeros dm σ fs p zs m).map FMem.mem = Sem.lzeros dm σ p zs m.mem
  | [], _ => rfl
  | (_, t, path) :: zs, m => bindM (lstore_eq m t (lat_eq p path) (lzeroRun_eq _ _)) fun m' => lzeros_eq p zs m'

theorem lstoreF_eq (m : FMem) (t : CType) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    (lstoreF dm σ m t rF sF).map c12 = Sem.lstoreF dm σ m.mem t r s := by
  unfold lstoreF Sem.lstoreF
  rw [mapM', ← qstore_eq t false h h' (storeAt_eq t), mapM']
  rfl

theorem lvalV_eq {VF : Ast.Expr → FMem → Except Err (SV × FMem × BFoot)} {V} (h : ∀ e, Sim (VF e) (V e)) (l : LLeaf) :
    Sim (lvalV VF l) (Sem.lvalV V l) := fun m => by
  unfold lvalV Sem.lvalV
  cases l.cv with
  | some v => rfl
  | none => exact h l.e m

theorem lleafRun_eq (k : Option Cl) (l : LLeaf) {rF r} (h : Sim rF r) :
    Sim (lleafRun dm σ fs k l rF) (Sem.lleafRun dm σ k l r) := by
  unfold lleafRun Sem.lleafRun
  split
  · exact h
  · exact ptrConvRun_eq _ _ h

theorem lleavesF_eq (Q : Ast.Expr → Option Cl) {VF : Ast.Expr → FMem → Except Err (SV × FMem × BFoot)} {V}
    (h : ∀ e, Sim (VF e) (V e)) (p : Pointer) : ∀ (ls : List LLeaf) (m : FMem),
    (lleavesF dm σ fs Q VF p ls m).map c12 = Sem.lleavesF dm σ Q V p ls m.mem
  | [], _ => rfl
  | l :: ls, m => by
    unfold lleavesF Sem.lleavesF
    cases l.pk with
    | some _ => exact lleavesF_eq Q h p ls m
    | none =>
      cases l.bf with
      | none =>
        exact bindM (lstoreF_eq m l.ty (lat_eq p l.path) (lleafRun_eq _ _ (lvalV_eq h l))) fun ⟨m1, _⟩ =>
          bindM (lleavesF_eq Q h p ls m1) fun _ => rfl
      | some r =>
        obtain ⟨bit, w⟩ := r
        dsimp only
        cases scratchPtr σ with
        | none => cases l.ty <;> rfl
        | some ps =>
          cases l.ty with
          | int k =>
            exact bindM (qbfStoreR_eq _ ps (lat_eq p l.path) (qnum_eq (lleafRun_eq _ _ (lvalV_eq h l))) m) fun ⟨_, m1, _⟩ =>
              bindM (lleavesF_eq Q h p ls m1) fun _ => rfl
          | _ => rfl

theorem linitF_eq (Q : Ast.Expr → Option Cl) {VF : Ast.Expr → FMem → Except Err (SV × FMem × BFoot)} {V}
    (h : ∀ e, Sim (VF e) (V e)) (m : FMem) (t : CType) (p : Pointer) (i : Ast.Init) :
    (linitF dm σ fs Q VF m t p i).map c12 = Sem.linitF dm σ Q V m.mem t p i := by
  cases i with
  | expr e => exact lstoreF_eq m t (fun _ => rfl) (ptrConvRun_eq _ _ (h e))
  | list items b =>
    unfold linitF Sem.linitF
    dsimp only
    cases lobj dm σ.ecs σ.tags σ.bits (lokQ dm σ Q) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      exact bindM (lzeros_eq _ _ _) fun m1 => bindM (lzeros_eq _ _ m1) fun m2 =>
        bindM (lleavesF_eq Q h p _ m2) fun _ => rfl
    | none => rfl

/-! ## Expressions -/

theorem flexAddr_eq (m : FMem) (o : Nat) (t : CType) (r : SV) :
    flexAddr dm σ m o t r = Sem.flexAddr dm σ m.mem o t r := by
  simp only [flexAddr, Sem.flexAddr, padd_eq, pconv_eq]

theorem aggVal_eq (m : FMem) (o : Nat) (t : CType) (v : SV) :
    aggVal dm σ m o t v = Sem.aggVal dm σ m.mem o t v := by
  unfold aggVal Sem.aggVal; simp only [FMem.decodePtr_eq]; rfl

theorem fput_eq (vq : Bool) (t : CType) (m : FMem) (p : Pointer) (v : SV) :
    (fput dm σ vq t m p v).map c2 = Sem.fput dm σ vq t m.mem p v := by
  unfold fput Sem.fput
  split
  · cases t with
    | int k => exact vasgn_eq ..
    | _ => exact vasgnP_eq ..
  · exact storeAt_eq t m p v

theorem fpStep_eq (vq : Bool) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) (p : SV) (fl : BFoot) (y : SV) (fr : BFoot) :
    Sim (fpStep dm σ fs vq l r op t tr p fl y fr) (Sem.fpStep dm σ vq l r op t tr p fl y fr) := by
  unfold fpStep Sem.fpStep
  exact qstore_eq _ _ (fun _ => rfl)
    (ptrConvRun_eq _ _ (fpBin_eq _ _ _ _ _ _ _ (fun _ => qconvN_eq ..) fun _ => rfl)) (fput_eq vq t)

theorem stash_eq (k : FloatKind) (m : FMem) (p : Pointer) (b : Nat) :
    (stash dm k m p b).map FMem.mem = Sem.stash dm k m.mem p b := by
  unfold stash Sem.stash
  split
  · exact FMem.storeBytes_eq ..
  · exact writeInt_eq ..

theorem unstash_eq (k : FloatKind) (m : FMem) (p : Pointer) : unstash dm k m p = Sem.unstash dm k m.mem p := by
  unfold unstash Sem.unstash
  simp only [readFlt_eq, readInt_eq]

theorem ldHeld_eq (ws pp p : Pointer) (v : SV) (m : FMem) : ldHeld dm ws pp p v m = Sem.ldHeld dm ws pp p v m.mem := by
  unfold ldHeld Sem.ldHeld
  simp only [readPtr_eq, unstash_eq]

theorem ldHalfPut_eq (p : Pointer) (i x : Int) (m : FMem) :
    (ldHalfPut dm σ p i x m).map FMem.mem = Sem.ldHalfPut dm σ p i x m.mem :=
  bind0 (by simp only [pconv_eq]) fun _ => bind0 (by simp only [padd_eq]) fun _ =>
    bindM (liftM (writeInt_eq ..)) fun _ => rfl

theorem ldPut_eq (ws pp p : Pointer) (v : SV) (m : FMem) :
    (ldPut dm σ ws pp p v m).map FMem.mem = Sem.ldPut dm σ ws pp p v m.mem :=
  bind0 (ldHeld_eq ..) fun _ => bindM (ldHalfPut_eq ..) fun _ => bind0 (ldHeld_eq ..) fun _ =>
    bindM (ldHalfPut_eq ..) fun _ => bind0 (ldHeld_eq ..) fun _ => rfl

theorem fpAsg_eq (vq : Bool) (ps : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) {rF r' sF s}
    (h : Sim rF r') (h' : Sim sF s) :
    Sim (fpAsg dm σ fs vq ps l r op t tr rF sF) (Sem.fpAsg dm σ vq ps l r op t tr r' s) := fun m =>
  bindM (fpConv_eq _ _ _ h' m) fun ⟨_, _, _⟩ => bindM (liftM (stash_eq ..)) fun m2 =>
    bindM (h m2) fun ⟨_, m3, _⟩ => fpStep_eq _ _ _ _ _ _ _ _ _ _ m3

theorem addrKept_eq (pp : Pointer) (t : CType) {rF r'} (h : Sim rF r') :
    Sim (addrKept dm σ pp t rF) (Sem.addrKept dm σ pp t r') := fun m => by
  refine bindM (h m) fun ⟨_, _, _⟩ => bindM (liftM (pstore_eq ..)) fun m2 =>
    bind0 (by simp only [readPtr_eq]) fun q => ?_
  dsimp only
  split <;> rfl

theorem ldAsg_eq (ws pp : Pointer) {rF r' sF s} (h : Sim rF r') (h' : Sim sF s) :
    Sim (ldAsg dm σ ws pp rF sF) (Sem.ldAsg dm σ ws pp r' s) := fun m =>
  bindM (h' m) fun ⟨_, _, _⟩ => bindM (liftM (stash_eq ..)) fun m2 => bindM (addrKept_eq pp _ h m2) fun ⟨_, m3, _⟩ =>
    bindM (qstore_eq _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) m3) fun ⟨_, _, _⟩ =>
      bindM (ldPut_eq ..) fun _ => rfl

theorem fpStepP_eq (vq : Bool) (ws pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) (p : SV) (fl : BFoot) (y : SV) (fr : BFoot) :
    Sim (fpStepP dm σ fs vq ws pp l r op t tr p fl y fr) (Sem.fpStepP dm σ vq ws pp l r op t tr p fl y fr) := fun m => by
  unfold fpStepP Sem.fpStepP
  split
  · exact bindM (qstore_eq _ _ (fun _ => rfl)
      (ptrConvRun_eq _ _ (fpBin_eq _ _ _ _ _ _ _ (fun _ => qconvN_eq ..) fun _ => rfl)) (fun _ _ _ => rfl) m) fun ⟨_, _, _⟩ =>
        bindM (liftM (stash_eq ..)) fun _ => bindM (ldPut_eq ..) fun _ => rfl
  · exact fpStep_eq _ _ _ _ _ _ _ _ _ _ m

theorem heldAt_eq (pp : Pointer) (p : SV) (fl : BFoot) : Sim (heldAt dm pp p fl) (Sem.heldAt dm pp p fl) := fun m =>
  bind0 (by simp only [readPtr_eq]) fun q => by
    dsimp only
    split <;> rfl

theorem qvupdL_eq (pp : Pointer) (st : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qvupdL dm σ pp st t aop kr post rF sF) (Sem.qvupdL dm σ pp st t aop kr post r s) := fun m =>
  bindM (addrKept_eq pp t h m) fun ⟨_, m1, _⟩ => qvupd_eq _ _ _ _ _ (heldAt_eq pp _ _) h' m1

theorem qvupdBy_eq (tw : Bool) (pp st : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind)
    (post : Bool) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    Sim (qvupdBy dm σ tw pp st t aop kr post rF sF) (Sem.qvupdBy dm σ tw pp st t aop kr post r s) := by
  cases tw <;> cases pp <;> first
    | exact qvupd_eq _ _ _ _ _ h h'
    | exact qvupdL_eq _ _ _ _ _ _ h h'
    | exact fun _ => rfl

theorem fpAsgP_eq (vq : Bool) (ps pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) {rF r' sF s}
    (h : Sim rF r') (h' : Sim sF s) :
    Sim (fpAsgP dm σ fs vq ps pp l r op t tr rF sF) (Sem.fpAsgP dm σ vq ps pp l r op t tr r' s) := fun m => by
  refine bindM (fpConv_eq _ _ _ h' m) fun ⟨_, _, _⟩ => bindM (liftM (stash_eq ..)) fun m2 =>
    bindM (addrKept_eq pp t h m2) fun ⟨_, m3, _⟩ => bind0 (by simp only [unstash_eq]) fun z => ?_
  dsimp only
  split
  · rfl
  · exact fpStepP_eq _ _ _ _ _ _ _ _ _ _ _ _ m3

theorem fpAsgL_eq (vq : Bool) (ps pp : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType) {rF r' sF s}
    (h : Sim rF r') (h' : Sim sF s) :
    Sim (fpAsgL dm σ fs vq ps pp l r op t tr rF sF) (Sem.fpAsgL dm σ vq ps pp l r op t tr r' s) := fun m => by
  refine bindM (addrKept_eq pp t h m) fun ⟨_, m1, _⟩ => bindM (fpConv_eq _ _ _ h' m1) fun ⟨_, _, _⟩ =>
    bindM (liftM (stash_eq ..)) fun m3 => bind0 (by simp only [readPtr_eq]) fun q => ?_
  dsimp only
  split
  · rfl
  · exact fpStepP_eq _ _ _ _ _ _ _ _ _ _ _ _ m3

theorem fpAsgBy_eq (vq : Bool) (w : LvWay) (ps : Pointer) (pp : Option Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (t tr : CType)
    {rF r' sF s} (h : Sim rF r') (h' : Sim sF s) :
    Sim (fpAsgBy dm σ fs vq w ps pp l r op t tr rF sF) (Sem.fpAsgBy dm σ vq w ps pp l r op t tr r' s) := by
  cases w <;> cases pp <;> first
    | exact fpAsg_eq _ _ _ _ _ _ _ h h'
    | exact fpAsgP_eq _ _ _ _ _ _ _ _ h h'
    | exact fpAsgL_eq _ _ _ _ _ _ _ _ h h'
    | exact fun _ => rfl

theorem bfRhs_eq (b : BitF) (e : Ast.Expr) (k : Option Cl) {rF r} (h : Sim rF r) :
    Sim (bfRhs dm σ fs b e k rF) (Sem.bfRhs dm σ b e k r) := by
  unfold bfRhs Sem.bfRhs
  cases fltOf k with
  | none => exact h
  | some _ => exact ptrConvRun_eq _ _ h

theorem keptF_eq (k : FloatKind) (pf : Pointer) (y : SV) (fr : BFoot) :
    Sim (keptF dm k pf y fr) (Sem.keptF dm k pf y fr) := fun m =>
  bind0 (by simp only [unstash_eq]) fun z => by split <;> rfl

theorem qbfNewF_eq (b : BitF) (pf : Pointer) (l r : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) {rF r'} (y : SV)
    (fr : BFoot) (h : Sim rF r') :
    Sim (qbfNewF dm σ fs b pf l r op k rF y fr) (Sem.qbfNewF dm σ b pf l r op k r' y fr) := by
  unfold qbfNewF Sem.qbfNewF
  exact ptrConvRun_eq _ _ (fpBin_eq _ _ _ _ _ _ _ (qmap_eq h fun _ _ => rfl) (keptF_eq _ _ _ _))

theorem qbfUpdF_eq (w : LvWay) (b : BitF) (ps pf : Pointer) (pp : Option Pointer) (l r : Ast.Expr) (op : Ast.BinOp)
    (k : FloatKind) {rF r' r1F r1 sF s} (h : Sim rF r') (h1 : Sim r1F r1) (h' : Sim sF s) :
    Sim (qbfUpdF dm σ fs w b ps pf pp l r op k rF r1F sF) (Sem.qbfUpdF dm σ w b ps pf pp l r op k r' r1 s) := by
  -- the program names the structure
  have twice : Sim (fun m => do
      let (y, m1, fr) ← sF m
      let m2 ← lift (stash dm k m1 pf y.toBits)
      qbfStoreR dm b ps rF (qbfNewF dm σ fs b pf l r op k r1F y fr) m2) (fun m => do
      let (y, m1, fr) ← s m
      let m2 ← lift (Sem.stash dm k m1 pf y.toBits)
      Sem.qbfStoreR dm b ps r' (Sem.qbfNewF dm σ b pf l r op k r1 y fr) m2) := fun m =>
    bindM (h' m) fun ⟨y, _, fr⟩ => bindM (liftM (stash_eq ..)) fun m2 =>
      qbfStoreR_eq _ _ h (qbfNewF_eq b pf l r op k y fr h1) m2
  unfold qbfUpdF Sem.qbfUpdF
  cases w with
  | twice => exact twice
  | none => exact twice
  | after => cases pp with
    | none => exact twice
    | some pp =>
      exact fun m => bindM (h' m) fun ⟨y, _, fr⟩ => bindM (liftM (stash_eq ..)) fun m2 =>
        qbfPlaced_eq _ _ _ h (fun hx => qbfStoreR_eq _ _ hx (qbfNewF_eq b pf l r op k y fr (qbfGet_eq _ hx))) m2
  | before => cases pp with
    | none => exact twice
    | some pp =>
      exact qbfPlacedL_eq _ _ (fun _ _ => stash_eq ..) h h' fun hx =>
        qbfStoreR_eq _ _ hx (qbfNewF_eq b pf l r op k _ _ (qbfGet_eq _ hx))

theorem fpPostNew_eq (vq : Bool) (ps : Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) (p : SV) :
    Sim (fpPostNew dm σ fs vq ps l op k p) (Sem.fpPostNew dm σ vq ps l op k p) := by
  unfold fpPostNew Sem.fpPostNew
  exact ptrConvRun_eq _ _ (fpBin_eq _ _ _ _ _ _ _
    (fun m => bindM (qconvN_eq ..) fun ⟨_, _, _⟩ => bindM (liftM (stash_eq ..)) fun _ => rfl)
    (fpConv_eq _ _ _ fun _ => rfl))

theorem fpPostStep_eq (vq : Bool) (ps : Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind) (p : SV) (fl : BFoot) :
    Sim (fpPostStep dm σ fs vq ps l op k p fl) (Sem.fpPostStep dm σ vq ps l op k p fl) := fun m => by
  have h0 : (qconvN dm σ fs (some (.lv (.float k) ⟨false, vq⟩)) (p, m, {})).map c3 =
      Sem.qconvN dm σ (some (.lv (.float k) ⟨false, vq⟩)) (p, m.mem, {}) := qconvN_eq ..
  unfold fpPostStep Sem.fpPostStep
  rw [← h0]
  rcases qconvN dm σ fs (some (.lv (.float k) ⟨false, vq⟩)) (p, m, {}) with _ | ⟨y, m0, f0⟩
  · rfl
  rw [mapOk, okBind, okBind]
  refine bindM (c1 := c3) (qstore_eq (.float k) false (fun _ => rfl) (fpPostNew_eq vq ps l op k p)
    (fput_eq vq _) m) fun ⟨_, m1, _⟩ => ?_
  refine bind0 (by simp only [unstash_eq]) fun z => ?_
  dsimp only
  split <;> rfl

theorem fpPostBy_eq (vq : Bool) (w : LvWay) (ps : Pointer) (pp : Option Pointer) (l : Ast.Expr) (op : Ast.BinOp) (k : FloatKind)
    {rF r'} (h : Sim rF r') :
    Sim (fpPostBy dm σ fs vq w ps pp l op k rF) (Sem.fpPostBy dm σ vq w ps pp l op k r') := fun m => by
  have h1 : ∀ pp, (addrKept dm σ pp (.float k) rF m >>= fun x => fpPostStep dm σ fs vq ps l op k x.1 x.2.2 x.2.1).map c3 =
      (Sem.addrKept dm σ pp (.float k) r' m.mem >>= fun x => Sem.fpPostStep dm σ vq ps l op k x.1 x.2.2 x.2.1) :=
    fun pp => bindM (addrKept_eq pp _ h m) fun ⟨_, m1, _⟩ => fpPostStep_eq _ _ _ _ _ _ _ m1
  cases w with
  | twice => exact bindM (h m) fun ⟨_, m1, _⟩ => fpPostStep_eq vq ps l op k _ _ m1
  | none => cases pp <;> rfl
  | after => cases pp with
    | none => rfl
    | some pp => exact h1 pp
  | before => cases pp with
    | none => rfl
    | some pp => exact h1 pp

theorem tabE_append {α : Type} (d : α) (l' : List (Ast.Expr × α)) (e : Ast.Expr) : ∀ l,
    tabE d (l ++ l') e = tabE (tabE d l' e) l e
  | [] => rfl
  | (x, a) :: l => by simp only [List.cons_append, tabE, tabE_append d l' e l]

theorem val_eq (v : SV) (f : BFoot) : Sim (fun m => pure (v, m, f)) (fun m => pure (v, m, f)) := fun _ => rfl

theorem qmapV_eq {rF r} {g : SV → Except UB SV} (h : Sim rF r) :
    Sim (qmap rF fun _ v => g v) (Sem.qmap r fun _ v => g v) := qmap_eq h fun _ _ => rfl

/-- The binary operators but `&&`, `||` and the operations on floating types:
from the operands to the result. -/
theorem binop_eq (op : Ast.BinOp) (a b : Ast.Expr) (ta tb : CType) (m2 : FMem) (va vb : SV) :
    (match ta, tb with
      | .pointer _ t, .int _ =>
        match cmpOf op with
        | some cop => pcmp m2 cop va.toPtr vb.toPtr
        | none =>
          if op = .add then padd dm σ m2 t va.toPtr vb.toInt
          else padd dm σ m2 t va.toPtr (-vb.toInt)
      | .int _, .pointer _ _ => pcmp m2 ((cmpOf op).getD .eq) va.toPtr vb.toPtr
      | .pointer _ t, .pointer _ _ =>
        match cmpOf op with
        | some cop => pcmp m2 cop va.toPtr vb.toPtr
        | none => pdiff dm σ m2 t va.toPtr vb.toPtr
      | _, _ =>
        let ka := kindOfCl (qty dm σ a)
        let kb := kindOfCl (qty dm σ b)
        let k := dm.commonKind ka kb
        let x := va.toInt
        let y := vb.toInt
        match arithOf op, cmpOf op with
        | some aop, _ =>
          if aop.isShift then
            .int <$> dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
              (dm.convert (dm.promote kb) y)
          else .int <$> dm.arith aop k (dm.convert k x) (dm.convert k y)
        | none, some cop => pure (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
        | none, none => pure (.int 0) : Except UB SV) =
    match ta, tb with
      | .pointer _ t, .int _ =>
        match cmpOf op with
        | some cop => Sem.pcmp m2.mem cop va.toPtr vb.toPtr
        | none =>
          if op = .add then Sem.padd dm σ m2.mem t va.toPtr vb.toInt
          else Sem.padd dm σ m2.mem t va.toPtr (-vb.toInt)
      | .int _, .pointer _ _ => Sem.pcmp m2.mem ((cmpOf op).getD .eq) va.toPtr vb.toPtr
      | .pointer _ t, .pointer _ _ =>
        match cmpOf op with
        | some cop => Sem.pcmp m2.mem cop va.toPtr vb.toPtr
        | none => Sem.pdiff dm σ m2.mem t va.toPtr vb.toPtr
      | _, _ =>
        let ka := kindOfCl (qty dm σ a)
        let kb := kindOfCl (qty dm σ b)
        let k := dm.commonKind ka kb
        let x := va.toInt
        let y := vb.toInt
        match arithOf op, cmpOf op with
        | some aop, _ =>
          if aop.isShift then
            .int <$> dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
              (dm.convert (dm.promote kb) y)
          else .int <$> dm.arith aop k (dm.convert k x) (dm.convert k y)
        | none, some cop => pure (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
        | none, none => pure (.int 0) := by
  simp only [pcmp_eq, padd_eq, pdiff_eq]

theorem sizeOf_voidArg (a : Ast.Expr) : sizeOf (voidArg a) ≤ sizeOf a := by
  unfold voidArg
  split
  · split
    · simp
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- `Sem.qdisc_qval`. -/
theorem qdisc_qval {e : Ast.Expr} (hn : ∀ f args, e ≠ .call f args) (m : FMem) :
    qdisc dm σ fs c m e = qval dm σ fs c m e := by
  cases e with
  | call f args => exact absurd rfl (hn f args)
  | _ => rfl

theorem qrun_cast (m : FMem) (tn : Ast.TypeName) (x : Ast.Expr) :
    qrun dm σ fs c m (.cast tn x) =
      castRun dm (σ.fpAt dm x) (fs.fpAt dm x) tn (offCast dm σ tn x) (qty dm σ x) (fun m => qrun dm σ fs c m x >>= qconv dm σ fs (qty dm σ x)) m := by
  rw [qrun]

theorem qrun_callId (m : FMem) (f : Ast.Expr) (args : List Ast.Expr) :
    qrun dm σ fs c m (.call f args) =
      callRun σ c f (callTy (qty dm σ f) fun _ => qtyProm dm σ args) (fun m => qrun dm σ fs c m f >>= qconv dm σ fs (qty dm σ f))
        (fun ps m => qrunArgs dm σ fs c m (Ast.oldFn f).1 args ps) false m := by
  rw [qrun]

/-- `Sem.qrun_comma`. -/
theorem qrun_comma (m : FMem) (a b : Ast.Expr) : qrun dm σ fs c m (.comma a b) = (do
    let (_, m1, fa) ← qdisc dm σ fs c m (voidArg a)
    qseq fa (fun m => qrun dm σ fs c m b >>= qconv dm σ fs (qty dm σ b)) m1) := by
  by_cases hx : ∃ tn f args, a = .cast tn (.call f args)
  · obtain ⟨tn, f, args, rfl⟩ := hx
    rw [qrun.eq_14]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, qdisc]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, qdisc, qval, qrun_cast, qrun_callId]
  by_cases hc : ∃ tn e, a = .cast tn e
  · obtain ⟨tn, e, rfl⟩ := hc
    have hn : ∀ f args, e ≠ .call f args := fun f args h => hx ⟨tn, f, args, by rw [h]⟩
    rw [qrun.eq_15 _ _ _ _ _ _ _ _ hn]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, qdisc_qval hn, qval]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, qdisc, qval, qrun_cast]
  by_cases hk : ∃ f args, a = .call f args
  · obtain ⟨f, args, rfl⟩ := hk
    rw [qrun.eq_16]
    simp only [voidArg, qdisc]
  have hn : ∀ f args, a ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
  have hc' : ∀ tn e, a ≠ .cast tn e := fun tn e h => hc ⟨tn, e, h⟩
  rw [qrun.eq_17 _ _ _ _ _ _ _ (fun tn f args h => hx ⟨tn, f, args, h⟩) (fun tn e h => hc ⟨tn, e, h⟩)
    (fun f args h => hk ⟨f, args, h⟩)]
  simp only [voidArg_not hc', qdisc_qval hn, qval]

set_option hygiene false in
/-- The value of the expression `e` (`qval`). -/
local macro "V!" e:term:max : term => `((fun m => bindM (qrun_eq hc $e m) (qconv_eq _) :
  Sim (fun m => qrun dm σ fs c m $e >>= qconv dm σ fs (qty dm σ $e))
    (fun m => Sem.qrun dm σ m $e >>= Sem.qconv dm σ (qty dm σ $e))))

set_option hygiene false in
/-- The value of the expression `e`, as a number (`qvalN`). -/
local macro "N!" e:term:max : term => `((fun m => bindM (qrun_eq hc $e m) (qconvN_eq _) :
  Sim (fun m => qrun dm σ fs c m $e >>= qconvN dm σ fs (qty dm σ $e))
    (fun m => Sem.qrun dm σ m $e >>= Sem.qconvN dm σ (qty dm σ $e))))

set_option hygiene false in
/-- What the expression `e` evaluates to. -/
local macro "E!" e:term:max : term => `((fun m => qrun_eq hc $e m :
  Sim (fun m => qrun dm σ fs c m $e) (fun m => Sem.qrun dm σ m $e)))

set_option hygiene false in
/-- The structure that the bit-field `e` is a member of. -/
local macro "B!" e:term:max : term => `((fun m => qbase_eq hc $e m :
  Sim (fun m => qbase dm σ fs c m $e) (fun m => Sem.qbase dm σ m $e)))

set_option hygiene false in
/-- `++l` and `--l` on a bit-field. -/
local macro "bfPreN!" : tactic => `(tactic| (
  try dsimp only
  cases bfL dm σ l with
  | none => cases scratchPtr σ <;> rfl
  | some b =>
    cases scratchPtr σ with
    | none => rfl
    | some ps =>
      dsimp only
      cases bfWay (nfId σ) l oneE <;> cases placePtr σ <;> first
        | exact qbfUpdP_eq _ _ _ _ _ (B! l) (val_eq _ _) m
        | exact qbfUpdL_eq _ _ _ _ _ (B! l) (val_eq _ _) m
        | exact qbfUpdR_eq _ _ _ _ (B! l) (E! l) (val_eq _ _) m))

set_option hygiene false in
/-- `++l` and `--l` on a bit-field, a volatile one first. -/
local macro "bfPre!" : tactic => `(tactic| (
  dsimp only
  cases bfLV dm σ l with
  | none => bfPreN!
  | some x =>
    cases hs : scratchPtr σ with
    | none => cases bfL dm σ l <;> rfl
    | some ps =>
      cases unitPtr σ with
      | none => rw [← hs]; bfPreN!
      | some pu => exact qvbUpd_eq _ _ _ _ _ _ _ _ (B! l) (val_eq _ _) m))

set_option hygiene false in
/-- `l++` and `l--` on a bit-field. -/
local macro "bfPostN!" : tactic => `(tactic| (
  try dsimp only
  cases bfL dm σ l with
  | none => cases scratchPtr σ <;> rfl
  | some b =>
    cases scratchPtr σ with
    | none => rfl
    | some ps =>
      dsimp only
      cases bfBase l <;> cases placePtr σ <;> first
        | exact qbfPostP_eq _ _ _ _ (B! l) m
        | exact qbfPost_eq _ _ _ (B! l) (E! l) m))

set_option hygiene false in
/-- `l++` and `l--` on a bit-field, a volatile one first. -/
local macro "bfPost!" : tactic => `(tactic| (
  dsimp only
  cases bfLV dm σ l with
  | none => bfPostN!
  | some x =>
    cases hs : scratchPtr σ with
    | none => cases bfL dm σ l <;> rfl
    | some ps =>
      cases unitPtr σ with
      | none => rw [← hs]; bfPostN!
      | some pu => exact qvbPost_eq _ _ _ _ _ _ _ (B! l) m))

set_option hygiene false in
/-- An assignment to a bit-field `l`. -/
local macro "bfAsg!" : tactic => `(tactic| (
  dsimp only
  cases bfLV dm σ l with
  | some x =>
    cases scratchPtr σ with
    | none => cases bfL dm σ l <;> rfl
    | some ps =>
      dsimp only
      split
      · exact qvbStore_eq _ _ _ _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
      · cases compoundOf op with
        | none => rfl
        | some aop =>
          cases unitPtr σ with
          | none => rfl
          | some pu => exact qvbUpd_eq _ _ _ _ _ _ _ _ (B! l) (N! r) m
  | none =>
  dsimp only
  cases bfL dm σ l with
  | none => cases scratchPtr σ <;> rfl
  | some b =>
    cases scratchPtr σ with
    | none => rfl
    | some ps =>
      dsimp only
      cases compoundOf op with
      | none =>
        dsimp only
        cases bfWay (nfId σ) l r <;> cases placeFor σ l r <;> dsimp only <;> split <;> first
          | rfl
          | exact qbfStoreP_eq _ _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
          | exact qbfStoreL_eq _ _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
          | exact qbfStoreR_eq _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
      | some aop =>
        cases fltOf (qty dm σ r) with
        | some k =>
          dsimp only
          cases stashPtr σ k with
          | none => rfl
          | some pf => exact qbfUpdF_eq _ _ _ _ _ _ _ _ _ (B! l) (E! l) (N! r) m
        | none =>
          dsimp only
          cases bfWay (nfId σ) l r <;> cases placeFor σ l r <;> dsimp only <;> split <;> first
            | exact qbfStoreP_eq _ _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
            | exact qbfStoreL_eq _ _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
            | exact qbfStoreR_eq _ _ (B! l) (bfRhs_eq _ _ _ (N! r)) m
            | exact qbfUpdP_eq _ _ _ _ _ (B! l) (N! r) m
            | exact qbfUpdL_eq _ _ _ _ _ (B! l) (N! r) m
            | exact qbfUpdR_eq _ _ _ _ (B! l) (E! l) (N! r) m))

set_option maxHeartbeats 1000000 in
mutual
/-- `Fast.qrun` does what `qrun` does. -/
theorem qrun_eq (hc : CallsEq c σ.call) : ∀ (e : Ast.Expr) (m : FMem),
    (qrun dm σ fs c m e).map c3 = Sem.qrun dm σ m.mem e
  | .const t, _ => by
    cases t with
    | float sp =>
      simp only [qrun, Sem.qrun]
      rcases fltConst sp with _ | ⟨k, b⟩
      · rfl
      · cases k with
        | longDouble => exact bindM (runOp_eq ..) fun _ => rfl
        | _ => rfl
    | _ => simp only [qrun, Sem.qrun] <;> rfl
  | .ident x, m => by
    simp only [qrun, Sem.qrun, ← FMem.fnAt_eq]
    split
    · cases σ.ids Elab.argsName with
      | none => rfl
      | some d => cases d <;> first | rfl | exact vaStartRun_eq _ m
    cases σ.ids x with
    | none => rfl
    | some d =>
      cases d with
      | fn g r ps => dsimp only; cases m.fnAt g <;> rfl
      | _ => rfl
  | .string t, m => by
    cases t with
    | str k vs =>
      cases k with
      | char =>
        simp only [qrun, Sem.qrun]
        cases σ.ids (Elab.strName vs) with
        | none => rfl
        | some d => cases d <;> rfl
      | _ => simp only [qrun, Sem.qrun] <;> rfl
    | _ => simp only [qrun, Sem.qrun] <;> rfl
  | .paren e, m => by simp only [qrun, Sem.qrun]; exact qrun_eq hc e m
  | .unary op e, m => by
    simp only [qrun, Sem.qrun]
    split
    · exact qrun_eq hc e m
    split
    · exact fpUn_eq _ _ (N! e) m
    split
    · exact bindM (qrun_eq hc e m) (qconvN_eq _)
    refine qmap_eq (rF := _) (r := _) ?_ ?_ m
    · split
      · exact qtest_eq _ _ (N! e)
      · exact N! e
    · intro m1 v
      split
      · split
        · exact derefFn_eq ..
        · rfl
      · rfl
  | .cast tn e, m => by
    simp only [qrun, Sem.qrun]
    exact castRun_eq _ _ _ (V! e) m
  | .index a i, m => by
    simp only [qrun, Sem.qrun]
    cases (qty dm σ a).map Cl.vt with
    | none =>
      try dsimp only
      cases (qty dm σ i).map Cl.vt with
      | none => rfl
      | some t => cases t <;> first | rfl | exact qbin_eq (N! i) (N! a) (fun _ _ _ => padd_eq ..) m
    | some t =>
      cases t with
      | pointer q t => exact qbin_eq (N! a) (N! i) (fun _ _ _ => padd_eq ..) m
      | _ =>
        try dsimp only
        cases (qty dm σ i).map Cl.vt with
        | none => rfl
        | some t => cases t <;> first | rfl | exact qbin_eq (N! i) (N! a) (fun _ _ _ => padd_eq ..) m
  | .binary op a b, m => by
    have land : ∀ (r : SV × FMem × BFoot), (qseq r.2.2 (qmap (qtest dm fs (qty dm σ b) fun m => qrun dm σ fs c m b >>= qconvN dm σ fs (qty dm σ b))
        fun _ vb => pure (.int (bit (vb.toInt != 0)))) r.2.1).map c3 =
        Sem.qseq r.2.2 (Sem.qmap (Sem.qtest dm σ.fst (qty dm σ b) fun m => Sem.qrun dm σ m b >>= Sem.qconvN dm σ (qty dm σ b))
        fun _ vb => pure (.int (bit (vb.toInt != 0)))) r.2.1.mem := fun r =>
      qseq_eq _ (qmapV_eq (qtest_eq _ _ (N! b))) r.2.1
    by_cases h1 : op = .land
    · subst h1
      simp only [qrun, Sem.qrun]
      refine bindM (qtest_eq _ _ (N! a) m) fun ⟨va, m1, fa⟩ => ?_
      dsimp only
      split
      · rfl
      · exact land (va, m1, fa)
    by_cases h2 : op = .lor
    · subst h2
      simp only [qrun, Sem.qrun]
      refine bindM (qtest_eq _ _ (N! a) m) fun ⟨va, m1, fa⟩ => ?_
      dsimp only
      split
      · exact land (va, m1, fa)
      · rfl
    rw [qrun, Sem.qrun]
    · dsimp only
      split
      · exact fpBin_eq _ _ _ _ _ _ _ (N! a) (N! b) m
      · have ha : Sim (fun m => qrun dm σ fs c m a >>= qconvN dm σ fs (qty dm σ a))
            (fun m => Sem.qrun dm σ m a >>= Sem.qconvN dm σ (qty dm σ a)) := N! a
        have hb : Sim (fun m => qrun dm σ fs c m b >>= qconvN dm σ fs (qty dm σ b))
            (fun m => Sem.qrun dm σ m b >>= Sem.qconvN dm σ (qty dm σ b)) := N! b
        have hg := fun m2 va vb => binop_eq (dm := dm) (σ := σ) op a b
          (((qty dm σ a).map Cl.vt).getD (.int .int)) (((qty dm σ b).map Cl.vt).getD (.int .int)) m2 va vb
        generalize ((qty dm σ a).map Cl.vt).getD (.int .int) = ta at hg ⊢
        generalize ((qty dm σ b).map Cl.vt).getD (.int .int) = tb at hg ⊢
        generalize hco : cmpOf op = co at hg ⊢
        cases ta <;> cases tb <;> try exact qbin_eq ha hb hg m
        cases co with
        | none =>
          refine qbin_eq hb ha ?_ m
          intro _ _ _; exact padd_eq ..
        | some _ => exact qbin_eq ha hb hg m
    all_goals assumption
  | .cond e a b, m => by
    simp only [qrun, Sem.qrun]
    refine bindM (qtest_eq _ _ (N! e) m) fun ⟨va, m1, fa⟩ => ?_
    dsimp only
    cases (qty dm σ (.cond e a b)).map Cl.vt with
    | none =>
      dsimp only
      split
      · exact qseq_eq _ (qmapV_eq (N! a)) m1
      · exact qseq_eq _ (qmapV_eq (N! b)) m1
    | some t =>
      cases t with
      | pointer q t =>
        dsimp only
        split
        · exact qseq_eq _ (condArm_eq _ _ (N! a)) m1
        · exact qseq_eq _ (condArm_eq _ _ (N! b)) m1
      | composite k t =>
        dsimp only
        split
        · exact qseq_eq _ (N! a) m1
        · exact qseq_eq _ (N! b) m1
      | float k =>
        dsimp only
        split
        · exact qseq_eq _ (ptrConvRun_eq _ _ (N! a)) m1
        · exact qseq_eq _ (ptrConvRun_eq _ _ (N! b)) m1
      | _ =>
        dsimp only
        split
        · exact qseq_eq _ (qmapV_eq (N! a)) m1
        · exact qseq_eq _ (qmapV_eq (N! b)) m1
  | .sizeofE e, m => by simp only [qrun, Sem.qrun]; rfl
  | .sizeofT tn, m => by simp only [qrun, Sem.qrun]; rfl
  | .alignofT tn, m => by simp only [qrun, Sem.qrun]; rfl
  | .generic e as, m => by
    simp only [qrun, Sem.qrun]
    cases (qty dm σ e).bind fun cc => genIx σ cc.vt as with
    | some i => exact qrunGen_eq hc as i m
    | none => rfl
  | .trailing x as, m => by
    simp only [qrun, Sem.qrun]
    split
    · rfl
    cases σ.ids x with
    | none => rfl
    | some d => cases d <;> first | rfl | exact bindM (qrunTrail_eq hc _ as 0 m) fun _ => rfl
  | .call f args, m => by
    simp only [qrun, Sem.qrun]
    exact callRun_eq hc _ _ _ (V! f) (fun ps => qrunArgs_eq hc _ args ps) m
  | .comma a b, m => by
    rw [qrun_comma, Sem.qrun_comma]
    have := sizeOf_voidArg a
    exact bindM (qdisc_eq hc (voidArg a) m) fun r => qseq_eq _ (V! b) r.2.1
  | .member e arrow f, m => by
    simp only [qrun, Sem.qrun]
    have hr : Sim (if arrow then fun m => qrun dm σ fs c m e >>= qconv dm σ fs (qty dm σ e) else fun m => qrun dm σ fs c m e)
        (if arrow then fun m => Sem.qrun dm σ m e >>= Sem.qconv dm σ (qty dm σ e) else fun m => Sem.qrun dm σ m e) := by
      split
      · exact V! e
      · exact E! e
    cases bfMemV dm σ e arrow f with
    | some x => exact qvbGet_eq _ _ hr m
    | none =>
    dsimp only
    cases bfMem dm σ e arrow f with
    | some b =>
      dsimp only
      split
      · cases placePtr σ with
        | none => rfl
        | some pp => exact qbfGetP_eq _ _ hr m
      · exact bindM (hr m) fun ⟨r, m1, fp⟩ => bind0 (by simp only [bfRead_eq]) fun _ => rfl
    | none =>
      refine qmap_eq hr ?_ m
      intro m1 r
      simp only [aggVal_eq, flexAddr_eq]
      rfl
  | .prefix dec l, m => by
    simp only [qrun, Sem.qrun]
    cases qty dm σ l with
    | none => bfPre!
    | some k =>
      cases k with
      | rv t => bfPre!
      | lv t q =>
        dsimp only
        cases vkind (some (.lv t q)) with
        | some k => exact qvupdBy_eq _ _ _ _ _ _ _ (E! l) (val_eq _ _) m
        | none =>
          dsimp only
          split
          · cases stashPtr σ _ with
            | none => rfl
            | some ps => exact fpAsgBy_eq _ _ _ _ _ _ _ _ _ (E! l) (val_eq _ _) m
          split
          · exact qvupdBy_eq _ _ _ _ _ _ _ (E! l) (val_eq _ _) m
          · exact qstore_eq _ _ (E! l) (val_eq _ _) (fun _ _ _ => qupd_eq ..) m
  | .postfix dec l, m => by
    simp only [qrun, Sem.qrun]
    cases qty dm σ l with
    | none => bfPost!
    | some k =>
      cases k with
      | rv t => bfPost!
      | lv t q =>
        dsimp only
        cases vkind (some (.lv t q)) with
        | some k => exact qvupdBy_eq _ _ _ _ _ _ _ (E! l) (val_eq _ _) m
        | none =>
          cases t with
          | float k =>
            dsimp only
            cases stashPtr σ k with
            | none => rfl
            | some ps => exact fpPostBy_eq _ _ _ _ _ _ _ (E! l) m
          | _ =>
            dsimp only
            split
            · exact qvupdBy_eq _ _ _ _ _ _ _ (E! l) (val_eq _ _) m
            · exact qstore_eq _ _ (E! l) (val_eq _ _) (fun _ _ _ => qupd_eq ..) m
  | .compound (.mk _ d) items b, m => by
    simp only [qrun, Sem.qrun]
    cases d.name?.bind σ.ids with
    | none => rfl
    | some k =>
      cases k with
      | obj t _ p => exact bindM (linitF_eq _ (fun e => qrunTab_eq hc e items (val_eq _ _)) m t p _) fun _ => rfl
      | _ => rfl
  | .assign op l r, m => by
    simp only [qrun, Sem.qrun]
    cases qty dm σ l with
    | none => bfAsg!
    | some k =>
      cases k with
      | rv t => bfAsg!
      | lv t q =>
        dsimp only
        cases vkind (some (.lv t q)) with
        | some k =>
          dsimp only
          split
          · exact qstore_eq _ _ (E! l) (ptrConvRun_eq _ _ (V! r)) (fun _ _ _ => vasgn_eq ..) m
          split
          · cases stashPtr σ _ with
            | none => rfl
            | some ps => exact fpAsgBy_eq _ _ _ _ _ _ _ _ _ (E! l) (N! r) m
          · exact qvupdBy_eq _ _ _ _ _ _ _ (E! l) (N! r) m
        | none =>
          dsimp only
          split
          · split
            · cases widePtr σ <;> cases placePtr σ <;> first
                | exact ldAsg_eq _ _ (E! l) (ptrConvRun_eq _ _ (V! r)) m
                | rfl
            · exact qstore_eq _ _ (E! l) (ptrConvRun_eq _ _ (V! r)) (storeAtV_eq _ t) m
          split
          · exact qvupdBy_eq _ _ _ _ _ _ _ (E! l) (N! r) m
          split
          · cases stashPtr σ _ with
            | none => rfl
            | some ps => exact fpAsgBy_eq _ _ _ _ _ _ _ _ _ (E! l) (N! r) m
          · exact qstore_eq _ _ (E! l) (N! r) (fun _ _ _ => qupd_eq ..) m
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (simp_wf; first | omega | (apply Prod.Lex.left; omega) | (simp only [Prod.lex_def]; omega))

theorem qbase_eq (hc : CallsEq c σ.call) (e : Ast.Expr) (m : FMem) :
    (qbase dm σ fs c m e).map c3 = Sem.qbase dm σ m.mem e := by
  cases e with
  | member e arrow f =>
    simp only [qbase, Sem.qbase]
    split
    · exact (V! e) m
    · exact qrun_eq hc e m
  | _ => simp only [qbase, Sem.qbase] <;> rfl
termination_by (sizeOf e, 0)

theorem qrunTab_eq (hc : CallsEq c σ.call) (e : Ast.Expr) : ∀ (items : List Ast.InitItem)
    {dF : FMem → Except Err (SV × FMem × BFoot)} {d}, Sim dF d →
    Sim (tabE dF (qrunTab dm σ fs c items) e) (tabE d (Sem.qrunTab dm σ items) e)
  | [], _, _, h => by simp only [qrunTab, Sem.qrunTab, tabE]; exact h
  | .mk _ (.expr x) :: rest, _, _, h => by
    simp only [qrunTab, Sem.qrunTab, tabE]
    split
    · exact V! x
    · exact qrunTab_eq hc e rest h
  | .mk _ (.list items _) :: rest, _, _, h => by
    simp only [qrunTab, Sem.qrunTab, tabE_append]
    exact qrunTab_eq hc e items (qrunTab_eq hc e rest h)
termination_by items => (sizeOf items, 0)

theorem qrunArgs_eq (hc : CallsEq c σ.call) (o : Bool) : ∀ (as : List Ast.Expr) (ps : List CType),
    Sim (fun m => qrunArgs dm σ fs c m o as ps) (fun m => Sem.qrunArgs dm σ m o as ps)
  | a :: as, t :: ts => by
    simp only [qrunArgs, Sem.qrunArgs]
    exact qargsCons_eq (qmap_eq (ptrConvRun_eq _ _ (V! a)) fun _ _ => rfl) (qrunArgs_eq hc o as ts)
  | [], _ => by intro m; cases ‹List CType› <;> simp only [qrunArgs, Sem.qrunArgs] <;> rfl
  | _ :: _, [] => by intro m; simp only [qrunArgs, Sem.qrunArgs]; rfl
termination_by as => (sizeOf as, 0)

theorem qrunTrail_eq (hc : CallsEq c σ.call) (p : Pointer) : ∀ (as : List Ast.Expr) (i : Nat) (m : FMem),
    (qrunTrail dm σ fs c m p i as).map c12 = Sem.qrunTrail dm σ m.mem p i as
  | [], _, _ => by simp only [qrunTrail, Sem.qrunTrail]; rfl
  | a :: as, i, m => by
    simp only [qrunTrail, Sem.qrunTrail]
    exact qtrailCons_eq (fun m => lstoreF_eq m _ (slotRun_eq _ _ _) (ptrConvRun_eq _ _ (V! a)))
      (qrunTrail_eq hc p as _) m
termination_by as => (sizeOf as, 0)

theorem qrunGen_eq (hc : CallsEq c σ.call) : ∀ (as : List Ast.GenericAssoc) (i : Nat) (m : FMem),
    (qrunGen dm σ fs c m as i).map c3 = Sem.qrunGen dm σ m.mem as i
  | [], _, _ => by simp only [qrunGen, Sem.qrunGen]; rfl
  | .mk _ e :: _, 0, m => by simp only [qrunGen, Sem.qrunGen]; exact qrun_eq hc e m
  | .mk _ _ :: as, i + 1, m => by simp only [qrunGen, Sem.qrunGen]; exact qrunGen_eq hc as i m
termination_by as => (sizeOf as, 0)

/-- `Fast.qdisc` does what `qdisc` does. -/
theorem qdisc_eq (hc : CallsEq c σ.call) (e : Ast.Expr) : Sim (fun m => qdisc dm σ fs c m e) (fun m => Sem.qdisc dm σ m e) := by
  by_cases h : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := h
    exact callRun_eq hc _ _ _ (V! f) (fun ps => qrunArgs_eq hc _ args ps)
  · have hn : ∀ f args, e ≠ .call f args := fun f args he => h ⟨f, args, he⟩
    intro m
    dsimp only
    rw [qdisc_qval hn, Sem.qdisc_qval dm σ hn]
    exact bindM (qrun_eq hc e m) (qconv_eq _)
termination_by (sizeOf e, 1)
end

theorem qval_eq (hc : CallsEq c σ.call) (m : FMem) (e : Ast.Expr) :
    (qval dm σ fs c m e).map c3 = Sem.qval dm σ m.mem e := bindM (qrun_eq hc e m) (qconv_eq _)

theorem qvalN_eq (hc : CallsEq c σ.call) (m : FMem) (e : Ast.Expr) :
    (qvalN dm σ fs c m e).map c3 = Sem.qvalN dm σ m.mem e := qnum_eq (fun m => qval_eq hc m e) m

/-! ## Statements -/

theorem pcval_eq (hc : CallsEq c σ.call) (m : FMem) (e : Ast.Expr) :
    (pcval dm σ fs c m e).map c2 = Sem.pcval dm σ m.mem e := by
  refine bindM (qvalN_eq hc m e) fun ⟨v, m1, _⟩ => ?_
  cases v with
  | ptr p =>
    dsimp only
    rw [← FMem.ptrEq_eq]
    cases m1.ptrEq p .null <;> rfl
  | flt k b => exact bindM (runOp_eq ..) fun _ => rfl
  | _ => rfl

theorem discM_eq (hc : CallsEq c σ.call) (m : FMem) (e : Ast.Expr) :
    ((qdisc dm σ fs c m e).map fun p => p.2.1).map FMem.mem = (Sem.qdisc dm σ m.mem e).map fun p => p.2.1 := by
  rw [mapM', ← show _ = Sem.qdisc dm σ m.mem e from qdisc_eq (fs := fs) hc e m, mapM']

theorem peff_eq (hc : CallsEq c σ.call) : ∀ (m : FMem) (e : Ast.Expr),
    (peff dm σ fs c m e).map FMem.mem = Sem.peff dm σ m.mem e
  | m, .cast tn e => by
    simp only [peff, Sem.peff]
    split
    · exact peff_eq hc m e
    · exact discM_eq hc m _
  | m, .paren e => by simp only [peff, Sem.peff]; exact peff_eq hc m e
  | m, .comma a b => by
    simp only [peff, Sem.peff]
    exact bindM (peff_eq hc m a) fun m1 => peff_eq hc m1 b
  | m, .cond x a b => by
    simp only [peff, Sem.peff]
    split
    · exact discM_eq hc m _
    · refine bindM (pcval_eq hc m x) fun ⟨v, m1⟩ => ?_
      dsimp only
      split
      · exact peff_eq hc m1 a
      · exact peff_eq hc m1 b
  | m, .ident _ | m, .const _ | m, .string _ | m, .generic .. | m, .index .. | m, .call .. | m, .member ..
  | m, .postfix .. | m, .compound .. | m, .prefix .. | m, .unary .. | m, .sizeofE _ | m, .sizeofT _
  | m, .alignofT _ | m, .binary .. | m, .assign .. | m, .trailing .. => by
    simp only [peff, Sem.peff]; exact discM_eq hc m _

theorem lundef_eq (E : TypeEnv) (m : FMem) (p : Pointer) (t : CType) :
    (lundef dm E m p t).map FMem.mem = Sem.lundef dm E m.mem p t := by
  unfold lundef Sem.lundef
  cases sizeAlign dm E t with
  | none => rfl
  | some r => exact FMem.storeBytes_eq _ _ _ _

theorem lundefB_eq (m : FMem) (p : Pointer) (t : CType) :
    (lundefB dm σ fs m p t).map FMem.mem = Sem.lundefB dm σ m.mem p t := by
  unfold lundefB Sem.lundefB
  have h := lundef_eq (dm := dm) σ.tags m p t
  revert h
  cases lundef dm σ.tags m p t with
  | error u => intro h; rw [← h]; rfl
  | ok m1 => intro h; rw [← h]; exact lzeros_eq p _ m1

theorem linit_eq (hc : CallsEq c σ.call) (m : FMem) (t : CType) (p : Pointer) (e : Ast.Expr) :
    (linit dm σ fs c m t p e).map FMem.mem = Sem.linit dm σ m.mem t p e :=
  lstore_eq m t (fun _ => rfl) (settled_eq (ptrConvRun_eq _ _ fun m => qval_eq hc m e))

theorem lval_eq (hc : CallsEq c σ.call) (l : LLeaf) : Sim (lval dm σ fs c l) (Sem.lval dm σ l) := fun m => by
  unfold lval Sem.lval
  cases l.cv with
  | some v => rfl
  | none => exact qval_eq hc m l.e

theorem lleaves_eq (hc : CallsEq c σ.call) (p : Pointer) : ∀ (ls : List LLeaf) (m : FMem),
    (lleaves dm σ fs c p ls m).map FMem.mem = Sem.lleaves dm σ p ls m.mem
  | [], _ => rfl
  | l :: ls, m => by
    unfold lleaves Sem.lleaves
    cases l.pk with
    | some _ => exact lleaves_eq hc p ls m
    | none =>
      cases l.bf with
      | none =>
        exact bindM (lstore_eq m l.ty (lat_eq p l.path) (lleafRun_eq _ _ (lval_eq hc l))) fun m1 =>
          lleaves_eq hc p ls m1
      | some r =>
        obtain ⟨bit, w⟩ := r
        dsimp only
        cases scratchPtr σ with
        | none => cases l.ty <;> rfl
        | some ps =>
          cases l.ty with
          | int k =>
            exact bindM (qbfStoreR_eq _ ps (lat_eq p l.path) (qnum_eq (lleafRun_eq _ _ (lval_eq hc l))) m) fun ⟨_, m1, _⟩ =>
              lleaves_eq hc p ls m1
          | _ => rfl

theorem linitI_eq (hc : CallsEq c σ.call) (m : FMem) (t : CType) (p : Pointer) (i : Ast.Init) :
    (linitI dm σ fs c m t p i).map FMem.mem = Sem.linitI dm σ m.mem t p i := by
  cases i with
  | expr e => exact linit_eq hc m t p e
  | list items b =>
    unfold linitI Sem.linitI
    dsimp only
    cases lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      exact bindM (lzeros_eq _ _ _) fun m1 => bindM (lzeros_eq _ _ m1) fun m2 => lleaves_eq hc p _ m2
    | none => rfl

theorem trAt_call (t : CType) (e : Ast.Expr) : (σ.trAt dm t e).call = σ.call := by
  unfold PEnv.trAt; split <;> rfl

theorem byteAt_eq (m : FMem) (p : Pointer) : byteAt m p = Sem.byteAt m.mem p := by
  unfold byteAt Sem.byteAt
  rw [FMem.loadBytes_eq]
  rcases m.mem.loadBytes p 1 1 with _ | _ | ⟨b, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · cases b with
    | byte v q => cases q <;> rfl
    | _ => rfl
  · rfl

theorem lbitS_eq (p : Pointer) (path : List LStep) (bit w U : Nat) : ∀ (n : Nat) (m : FMem),
    (lbitS dm σ p path bit w U n m).map FMem.mem = Sem.lbitS dm σ p path bit w U n m.mem
  | 0, _ => rfl
  | n + 1, m => by
    unfold lbitS Sem.lbitS
    refine bindM (lbitS_eq p path bit w U n m) fun m1 => bindM (lat_eq p _ m1) fun ⟨q, _, _⟩ => ?_
    refine lstore_eq m1 _ (lat_eq p _) fun m => ?_
    show Except.ok _ = Except.ok _
    rw [← byteAt_eq]

theorem lleafS_eq (hc : CallsEq c σ.call) (p : Pointer) (l : LLeaf) (m : FMem) :
    (lleafS dm σ fs c p l m).map FMem.mem = Sem.lleafS dm σ p l m.mem := by
  have hc' : CallsEq c (σ.trAt dm l.ty l.e).call := by rw [trAt_call]; exact hc
  have h1 := lleaves_eq (dm := dm) (fs := fs.trAt dm σ l.ty l.e) hc' p [l] m
  have h2 := fun bit w U n => lbitS_eq (dm := dm) (σ := σ) p l.path bit w U n
  have h3 := qnum_eq (lleafRun_eq (dm := dm) (σ := σ.trAt dm l.ty l.e) (fs := fs.trAt dm σ l.ty l.e) (qty dm (σ.trAt dm l.ty l.e) l.e) l
    (lval_eq (dm := dm) (σ := σ.trAt dm l.ty l.e) (fs := fs.trAt dm σ l.ty l.e) hc' l)) m
  unfold lleafS Sem.lleafS
  rcases l.pk with _ | _
  · rcases l.bf with _ | ⟨bit, w⟩
    · exact h1
    · generalize l.ty = t at h1 h3 ⊢
      cases t with
      | int k => exact bindM h3 fun ⟨v, m1, _⟩ => h2 _ _ _ _ m1
      | _ => exact h1
  · exact h1

theorem lleavesS_eq (hc : CallsEq c σ.call) (p : Pointer) : ∀ (ls : List LLeaf) (m : FMem),
    (lleavesS dm σ fs c p ls m).map FMem.mem = Sem.lleavesS dm σ p ls m.mem
  | [], _ => rfl
  | l :: ls, m => by
    unfold lleavesS Sem.lleavesS
    split
    · rfl
    · exact bindM (lleafS_eq hc p l m) fun m1 => lleavesS_eq hc p ls m1

theorem linitS_eq (hc : CallsEq c σ.call) (m : FMem) (t : CType) (p : Pointer) (i : Ast.Init) :
    (linitS dm σ fs c m t p i).map FMem.mem = Sem.linitS dm σ m.mem t p i := by
  cases i with
  | expr e =>
    unfold linitS Sem.linitS
    dsimp only
    split
    · rfl
    · exact linit_eq (by rw [trAt_call]; exact hc) m t p e
  | list items b =>
    unfold linitS Sem.linitS
    dsimp only
    cases lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      exact bindM (lzeros_eq _ _ _) fun m1 => bindM (lzeros_eq _ _ m1) fun m2 => lleavesS_eq hc p _ m2
    | none => rfl

theorem lstoreI_eq (vol : Bool) (m : FMem) (t : CType) {rF r sF s} (h : Sim rF r) (h' : Sim sF s) :
    (lstoreI dm σ vol m t rF sF).map FMem.mem = Sem.lstoreI dm σ vol m.mem t r s := by
  cases vol with
  | false => exact lstore_eq m t h h'
  | true =>
    cases t with
    | int k =>
      unfold lstoreI Sem.lstoreI
      dsimp only
      rw [mapM', ← qstore_eq (.int k) false h h' (fun m p v => vasgn_eq k m p v), mapM']
    | pointer q u =>
      unfold lstoreI Sem.lstoreI
      dsimp only
      rw [mapM', ← qstore_eq (.pointer q u) false h h' (fun m p v => vasgnP_eq _ m p v), mapM']
    | float k =>
      unfold lstoreI Sem.lstoreI
      dsimp only
      rw [mapM', ← qstore_eq (.float k) false h h' (fun m p v => vasgnP_eq _ m p v), mapM']
    | _ => exact lstore_eq m _ h h'

theorem lzerosI_eq (vol : Bool) (p : Pointer) : ∀ (zs : List (Nat × CType × List LStep)) (m : FMem),
    (lzerosI dm σ fs vol p zs m).map FMem.mem = Sem.lzerosI dm σ vol p zs m.mem
  | [], _ => rfl
  | (_, t, path) :: zs, m =>
    bindM (lstoreI_eq vol m t (lat_eq p path) (lzeroRun_eq _ _)) fun m' => lzerosI_eq vol p zs m'

theorem lleavesV_eq (hc : CallsEq c σ.call) (p : Pointer) : ∀ (ls : List LLeaf) (m : FMem),
    (lleavesV dm σ fs c p ls m).map FMem.mem = Sem.lleavesV dm σ p ls m.mem
  | [], _ => rfl
  | l :: ls, m => by
    unfold lleavesV Sem.lleavesV
    cases l.pk with
    | some _ => exact lleavesV_eq hc p ls m
    | none =>
      exact bindM (lstoreI_eq true m l.ty (lat_eq p l.path) (lleafRun_eq _ _ (lval_eq hc l))) fun m1 =>
        lleavesV_eq hc p ls m1

theorem linitV_eq (hc : CallsEq c σ.call) (m : FMem) (t : CType) (p : Pointer) (i : Ast.Init) :
    (linitV dm σ fs c m t p i).map FMem.mem = Sem.linitV dm σ m.mem t p i := by
  cases i with
  | expr e => exact lstoreI_eq true m t (fun _ => rfl) (settled_eq (ptrConvRun_eq _ _ fun m => qval_eq hc m e))
  | list items b =>
    unfold linitV Sem.linitV
    dsimp only
    cases lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      exact bindM (lzeros_eq _ _ _) fun m1 => bindM (lzerosI_eq _ _ _ m1) fun m2 => lleavesV_eq hc p _ m2
    | none => rfl

theorem linitD_eq (hc : CallsEq c σ.call) (m : FMem) (x : String) (t : CType) (p : Pointer) (i : Ast.Init) :
    (linitD dm σ fs c m x t p i).map FMem.mem = Sem.linitD dm σ m.mem x t p i := by
  unfold linitD Sem.linitD
  split
  · rfl
  split
  · exact linitV_eq hc m t p i
  · exact linitI_eq hc m t p i

theorem lstores_eq : ∀ (ts : List CType) (ps : List Pointer) (vs : List SV) (m : FMem),
    (lstores dm σ ts ps vs m).map FMem.mem = Sem.lstores dm σ ts ps vs m.mem
  | t :: ts, p :: ps, v :: vs, m => bindM (pstore_eq m t p v) fun m1 => lstores_eq ts ps vs m1
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp only [lstores, Sem.lstores]; rfl

theorem lalloc_eq (E : TypeEnv) : ∀ (ts : List CType) (m : FMem),
    (lalloc dm E m ts).map (fun r => (r.1.mem, r.2)) = Sem.lalloc dm E m.mem ts
  | [], _ => rfl
  | t :: ts, m => by
    unfold lalloc Sem.lalloc
    cases sizeAlign dm E t with
    | none => rfl
    | some r =>
      obtain ⟨sz, a⟩ := r
      dsimp only
      rw [show Interp.freshBytes t sz = if Interp.readable t sz then List.replicate sz .indet else [] from rfl,
        FMem.alloc_eq]
      cases h : m.alloc sz a (Interp.readable t sz) with
      | none => rfl
      | some r =>
        obtain ⟨m', id, base⟩ := r
        simp only [Option.map_some]
        rw [← lalloc_eq E ts m', FMem.alloc_base h]
        cases lalloc dm E m' ts <;> rfl

theorem lkillM_eq (ps : List Pointer) (m : FMem) : (lkillM ps m).mem = Sem.lkillM ps m.mem := by
  unfold lkillM Sem.lkillM
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons, ← ih]
    cases p.prov with
    | empty => rfl
    | alloc id => exact FMem.kill_eq _ _

theorem protectAt_eq (p : Pointer) (m : FMem) : (protectAt p m).mem = Sem.protectAt p m.mem := by
  unfold protectAt Sem.protectAt
  cases p.prov with
  | empty => rfl
  | alloc id => exact FMem.protect_eq m id

theorem lprotect_eq (ptrs : String → Pointer) : ∀ (objs : List LObj) (m : FMem),
    (lprotect ptrs objs m).mem = Sem.lprotect ptrs objs m.mem
  | [], _ => rfl
  | o :: objs, m => by
    have ih := lprotect_eq ptrs objs
    simp only [lprotect, Sem.lprotect, List.foldl_cons] at ih ⊢
    rw [ih]
    split
    · rw [protectAt_eq]
    · rfl

theorem linitObjs_eq (ptrs : String → Pointer) : ∀ (objs : List LObj) (m : FMem),
    (∀ o ∈ objs, CallsEq c o.σ.call ∧ StEq fs o.σ.fst) →
    (linitObjs dm fs c ptrs objs m).map FMem.mem = Sem.linitObjs dm ptrs objs m.mem
  | [], _, _ => rfl
  | o :: objs, m, h => by
    have ih := fun m => linitObjs_eq ptrs objs m fun o ho => h o (List.mem_cons_of_mem _ ho)
    unfold linitObjs Sem.linitObjs
    cases o.init with
    | none => exact ih m
    | some i =>
      haveI := (h o List.mem_cons_self).2
      exact bindM (linitS_eq (h o List.mem_cons_self).1 m o.ty _ i) fun m1 => ih m1

/-- The end of an execution that `r` stands for. -/
def Res.res : Res → LRes
  | .ok o m => .ok o m.mem
  | .jump j m => .jump j m.mem
  | .ub u => .ub u
  | .unseq => .unseq
  | .oom => .oom
  | .clobbered => .clobbered

theorem lofErr_eq (e : Err) : (lofErr e).res = Sem.lofErr e := by cases e <;> rfl

theorem brkN_eq (r : Res) : (brkN r).res = Sem.brkN r.res := by
  cases r with
  | ok o m => cases o <;> rfl
  | _ => rfl

theorem lkill_eq (ps : List Pointer) (r : Res) : (lkill ps r).res = Sem.lkill ps r.res := by
  cases r <;> simp only [lkill, Sem.lkill, Res.res, lkillM_eq]

theorem map_ok {ε α β : Type} (f : α → β) (a : α) : Except.map f (.ok a : Except ε α) = .ok (f a) := rfl

/-- The four functions of the evaluator, with the fuel `n`. -/
structure EvalEq (dm : DataModel) (fs : FStore) (c : String → List SV → FMem → Except Err (Option SV × FMem)) (n : Nat) :
    Prop where
  x : ∀ {σ} [StEq fs σ.fst], CallsEq c σ.call → ∀ m s t, (evalX dm fs c n σ m s t).map Res.res = Sem.evalX dm n σ m.mem s t
  r : ∀ {σ} [StEq fs σ.fst], CallsEq c σ.call → ∀ m s t, (evalR dm fs c n σ m s t).map Res.res = Sem.evalR dm n σ m.mem s t
  i : ∀ {σ} [StEq fs σ.fst], CallsEq c σ.call → ∀ ps m s t, (evalI dm fs c n σ ps m s t).map Res.res = Sem.evalI dm n σ ps m.mem s t
  ir : ∀ {σ} [StEq fs σ.fst], CallsEq c σ.call → ∀ ps m s t,
    (evalIR dm fs c n σ ps m s t).map Res.res = Sem.evalIR dm n σ ps m.mem s t

theorem CallsEq.tagsS (hc : CallsEq c σ.call) (s : Ast.Stmt) : CallsEq c (tagsS dm σ s).call := by
  rw [tagsS_call]; exact hc

theorem evalX_eq {n : Nat} (ih : EvalEq dm fs c n) (hc : CallsEq c σ.call) (m : FMem) (s : Ast.Stmt) (t : Option Tgt) :
    (evalX dm fs c (n + 1) σ m s t).map Res.res = Sem.evalX dm (n + 1) σ m.mem s t := by
  have after : ∀ (x : Except Halt Res) (y : Except Halt LRes) (k : FMem → Except Halt Res) (k' : Mem → Except Halt LRes),
      x.map Res.res = y → (∀ m, (k m).map Res.res = k' m.mem) →
      (match x with
        | .error h => .error h
        | .ok (.ok .brk m') => .ok (.ok .normal m')
        | .ok (.ok _ m') => k m'
        | .ok r => .ok r : Except Halt Res).map Res.res =
      match y with
        | .error h => .error h
        | .ok (.ok .brk m') => .ok (.ok .normal m')
        | .ok (.ok _ m') => k' m'
        | .ok r => .ok r := by
    intro x y k k' h hk
    subst h
    cases x with
    | error h => rfl
    | ok r =>
      cases r with
      | ok o m => cases o <;> first | rfl | exact hk m
      | _ => rfl
  cases s with
  | expr e =>
    cases t <;> cases e <;> simp only [evalX, Sem.evalX] <;> try rfl
    rename_i e
    rw [← peff_eq (fs := fs) hc]
    cases peff dm σ fs c m e with
    | error x => exact congrArg Except.ok (lofErr_eq x)
    | ok m' => rfl
  | «break» | «continue» | goto l => cases t <;> rfl
  | «return» e =>
    cases t <;> cases e <;> simp only [evalX, Sem.evalX] <;> try rfl
    rename_i e
    rw [← ptrConvRun_eq (fs := fs.fpAt dm e) σ.ret (qty dm σ e) (σ := σ.fpAt dm e) (rF := fun m => qval dm σ fs c m e)
      (r := fun m => Sem.qval dm σ m e) (fun m => qval_eq hc m e) m]
    cases ptrConvRun dm (σ.fpAt dm e) (fs.fpAt dm e) σ.ret (qty dm σ e) (fun m => qval dm σ fs c m e) m with
    | error x => exact congrArg Except.ok (lofErr_eq x)
    | ok r => rfl
  | ifThen e b =>
    cases t with
    | some t =>
      simp only [evalX, Sem.evalX]
      split
      · exact ih.r hc m b _
      · rfl
    | none =>
      simp only [evalX, Sem.evalX]
      rw [← pcval_eq (fs := fs) hc]
      cases pcval dm σ fs c m e with
      | error x => exact congrArg Except.ok (lofErr_eq x)
      | ok r =>
        obtain ⟨x, m1⟩ := r
        simp only [map_ok]
        split
        · rfl
        · exact ih.r hc _ b _
  | ifElse e a b =>
    cases t with
    | some t =>
      simp only [evalX, Sem.evalX]
      split
      · exact ih.r hc m a _
      · exact ih.r (hc.tagsS a) m b _
    | none =>
      simp only [evalX, Sem.evalX]
      rw [← pcval_eq (fs := fs) hc]
      cases pcval dm σ fs c m e with
      | error x => exact congrArg Except.ok (lofErr_eq x)
      | ok r =>
        obtain ⟨x, m1⟩ := r
        simp only [map_ok]
        split
        · exact ih.r (hc.tagsS a) _ b _
        · exact ih.r hc _ a _
  | «while» e b =>
    cases t with
    | some t =>
      simp only [evalX, Sem.evalX]
      exact after _ _ (fun m => evalX dm fs c n σ m (.while e b) none) (fun m => Sem.evalX dm n σ m (.while e b) none)
        (ih.r hc m b _) fun m => ih.x hc m _ _
    | none =>
      simp only [evalX, Sem.evalX]
      rw [← pcval_eq (fs := fs) hc]
      cases pcval dm σ fs c m e with
      | error x => exact congrArg Except.ok (lofErr_eq x)
      | ok r =>
        obtain ⟨x, m1⟩ := r
        simp only [map_ok]
        split
        · rfl
        · exact after _ _ (fun m => evalX dm fs c n σ m (.while e b) none) (fun m => Sem.evalX dm n σ m (.while e b) none)
            (ih.r hc _ b _) fun m => ih.x hc m _ _
  | doWhile b e =>
    simp only [evalX, Sem.evalX]
    refine after _ _ (fun m' => match pcval dm (tagsS dm σ b) fs c m' e with
        | .error x => .ok (lofErr x)
        | .ok (x, m1) => if x = 0 then .ok (.ok .normal m1) else evalX dm fs c n σ m1 (.doWhile b e) none)
      (fun m' => match Sem.pcval dm (tagsS dm σ b) m' e with
        | .error x => .ok (Sem.lofErr x)
        | .ok (x, m1) => if x = 0 then .ok (.ok .normal m1) else Sem.evalX dm n σ m1 (.doWhile b e) none)
      (ih.r hc m b _) fun m => ?_
    rw [← pcval_eq (fs := fs) (hc.tagsS b)]
    cases pcval dm (tagsS dm σ b) fs c m e with
    | error x => exact congrArg Except.ok (lofErr_eq x)
    | ok r =>
      obtain ⟨x, m1⟩ := r
      simp only [map_ok]
      split
      · rfl
      · exact ih.x hc _ _ _
  | «for» i e st b =>
    cases i with
    | some i =>
      cases t with
      | some t => simp only [evalX, Sem.evalX]; exact ih.x hc m _ _
      | none =>
        simp only [evalX, Sem.evalX]
        rw [← peff_eq (fs := fs) hc]
        cases peff dm σ fs c m i with
        | error x => exact congrArg Except.ok (lofErr_eq x)
        | ok m' => exact ih.x hc m' _ _
    | none =>
      have step : ∀ m, (match stepv (peff dm σ fs c) m st with
          | .error y => .ok (lofErr y)
          | .ok m'' => evalX dm fs c n σ m'' (.for none e st b) none : Except Halt Res).map Res.res =
          match Sem.stepv (Sem.peff dm σ) m.mem st with
          | .error y => .ok (Sem.lofErr y)
          | .ok m'' => Sem.evalX dm n σ m'' (.for none e st b) none := by
        intro m
        cases st with
        | none => exact ih.x hc m _ _
        | some e' =>
          simp only [stepv, Sem.stepv]
          rw [← peff_eq (fs := fs) hc]
          cases peff dm σ fs c m e' with
          | error x => exact congrArg Except.ok (lofErr_eq x)
          | ok m' => exact ih.x hc m' _ _
      cases t with
      | some t =>
        simp only [evalX, Sem.evalX]
        exact after _ _ (fun m => match stepv (peff dm σ fs c) m st with
            | .error y => .ok (lofErr y)
            | .ok m'' => evalX dm fs c n σ m'' (.for none e st b) none)
              (fun m => match Sem.stepv (Sem.peff dm σ) m st with
            | .error y => .ok (Sem.lofErr y)
            | .ok m'' => Sem.evalX dm n σ m'' (.for none e st b) none)
              (ih.r hc m b _) step
      | none =>
        simp only [evalX, Sem.evalX]
        have hcv : (condv (pcval dm σ fs c) m e).map c2 = Sem.condv (Sem.pcval dm σ) m.mem e := by
          cases e with
          | none => rfl
          | some e => exact pcval_eq hc m e
        rw [← hcv]
        cases condv (pcval dm σ fs c) m e with
        | error x => exact congrArg Except.ok (lofErr_eq x)
        | ok r =>
          obtain ⟨x, m1⟩ := r
          simp only [map_ok]
          split
          · rfl
          · exact after _ _ (fun m => match stepv (peff dm σ fs c) m st with
            | .error y => .ok (lofErr y)
            | .ok m'' => evalX dm fs c n σ m'' (.for none e st b) none)
              (fun m => match Sem.stepv (Sem.peff dm σ) m st with
            | .error y => .ok (Sem.lofErr y)
            | .ok m'' => Sem.evalX dm n σ m'' (.for none e st b) none)
              (ih.r hc _ b _) step
  | compound items =>
    simp only [evalX, Sem.evalX]
    rw [← lalloc_eq]
    cases lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) with
    | none => rfl
    | some r =>
      obtain ⟨m1, ps⟩ := r
      simp only [Option.map_some]
      rw [← ih.ir (σ := σ.enter) hc ps m1 items t]
      cases evalIR dm fs c n σ.enter ps m1 items t with
      | error h => rfl
      | ok r => exact congrArg Except.ok (lkill_eq ps r)
  | forDecl d e st b => simp only [evalX, Sem.evalX]; exact ih.x hc m _ _
  | labeled l b | case e b | default b =>
    cases t with
    | none => simp only [evalX, Sem.evalX]; exact ih.r hc m b _
    | some t => simp only [evalX, Sem.evalX]; split <;> exact ih.r hc m b _
  | switch e b =>
    have brk : ∀ m t, (match evalR dm fs c n σ m b t with
        | .error h => .error h
        | .ok r => .ok (brkN r) : Except Halt Res).map Res.res =
        match Sem.evalR dm n σ m.mem b t with
        | .error h => .error h
        | .ok r => .ok (Sem.brkN r) := by
      intro m t
      rw [← ih.r (σ := σ) hc m b t]
      cases evalR dm fs c n σ m b t with
      | error h => rfl
      | ok r => exact congrArg Except.ok (brkN_eq r)
    cases t with
    | some t =>
      cases t with
      | named l => simp only [evalX, Sem.evalX]; exact brk m _
      | _ => rfl
    | none =>
      simp only [evalX, Sem.evalX]
      rw [← pcval_eq (fs := fs) hc]
      cases pcval dm σ fs c m e with
      | error x => exact congrArg Except.ok (lofErr_eq x)
      | ok r =>
        obtain ⟨x, m1⟩ := r
        simp only [map_ok]
        cases swKind dm σ e with
        | none => rfl
        | some k =>
          dsimp only
          split
          · exact brk _ _
          split
          · exact brk _ _
          · rfl

theorem evalR_eq {n : Nat} (ih : EvalEq dm fs c n) (hc : CallsEq c σ.call) (m : FMem) (s : Ast.Stmt) (t : Option Tgt) :
    (evalR dm fs c (n + 1) σ m s t).map Res.res = Sem.evalR dm (n + 1) σ m.mem s t := by
  simp only [evalR, Sem.evalR]
  rw [← ih.x (σ := σ) hc]
  cases evalX dm fs c n σ m s t with
  | error h => rfl
  | ok r =>
    cases r with
    | jump j m =>
      cases j with
      | goto l =>
        simp only [map_ok, Res.res]
        split
        · exact ih.r hc m s _
        · rfl
      | ret v => rfl
    | _ => rfl

theorem evalIR_eq {n : Nat} (ih : EvalEq dm fs c n) (hc : CallsEq c σ.call) (ps : List Pointer) (m : FMem)
    (s : List Ast.BlockItem) (t : Option Tgt) :
    (evalIR dm fs c (n + 1) σ ps m s t).map Res.res = Sem.evalIR dm (n + 1) σ ps m.mem s t := by
  simp only [evalIR, Sem.evalIR]
  rw [← ih.i (σ := σ) hc]
  cases evalI dm fs c n σ ps m s t with
  | error h => rfl
  | ok r =>
    cases r with
    | jump j m =>
      cases j with
      | goto l =>
        simp only [map_ok, Res.res]
        split
        · exact ih.ir hc ps m s _
        · rfl
      | ret v => rfl
    | _ => rfl

theorem lenumerators_call {dm : DataModel} : ∀ {σ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int},
    lenumerators dm σ items next = some σ1 → σ1.call = σ.call
  | _, _, [], _, h => by cases h; rfl
  | σ, σ1, .mk x v :: rest, next, h => by
    unfold lenumerators at h
    split at h
    · split at h
      · exact (lenumerators_call h).trans rfl
      · cases h
    · cases h

theorem lstatItem_call {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lstatItem dm σ d = some σ1) :
    σ1.call = σ.call := by
  obtain ⟨σ2, x, t, c, i, p, h1, -, -, -, rfl⟩ := lstatItem_some h
  obtain ⟨d', h2, -⟩ := lstatDecl_some h1
  rw [lstatTy_eq h2]; rfl

theorem lextItem_call {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lextItem dm σ d = some σ1) :
    σ1.call = σ.call := by
  obtain ⟨x, t, c, p, -, -, -, -, rfl⟩ := lextItem_some h
  rfl

theorem lextItem_fst {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lextItem dm σ d = some σ1) :
    σ1.fst = σ.fst := by
  obtain ⟨x, t, c, p, -, -, -, -, rfl⟩ := lextItem_some h
  rfl

theorem lenumerators_fst {dm : DataModel} : ∀ {σ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int},
    lenumerators dm σ items next = some σ1 → σ1.fst = σ.fst
  | _, _, [], _, h => by cases h; rfl
  | σ, σ1, .mk x v :: rest, next, h => by
    unfold lenumerators at h
    split at h
    · split at h
      · exact (lenumerators_fst h).trans rfl
      · cases h
    · cases h

theorem lstatItem_fst {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lstatItem dm σ d = some σ1) :
    σ1.fst = σ.fst := by
  obtain ⟨σ2, x, t, c, i, p, h1, -, -, -, rfl⟩ := lstatItem_some h
  obtain ⟨d', h2, -⟩ := lstatDecl_some h1
  rw [lstatTy_eq h2]; rfl

theorem evalI_eq {n : Nat} (ih : EvalEq dm fs c n) (hc : CallsEq c σ.call) (ps : List Pointer) (m : FMem)
    (s : List Ast.BlockItem) (t : Option Tgt) :
    (evalI dm fs c (n + 1) σ ps m s t).map Res.res = Sem.evalI dm (n + 1) σ ps m.mem s t := by
  cases s with
  | nil => cases t <;> cases ps <;> rfl
  | cons it rest =>
    cases it with
    | stmt l s =>
      have after : ∀ t, (match evalR dm fs c n σ m s t with
          | .ok (.ok .normal m') => evalIR dm fs c n (tagsS dm σ s) ps m' rest none
          | r => r).map Res.res =
          match Sem.evalR dm n σ m.mem s t with
          | .ok (.ok .normal m') => Sem.evalIR dm n (tagsS dm σ s) ps m' rest none
          | r => r := by
        intro t
        rw [← ih.r (σ := σ) hc]
        cases evalR dm fs c n σ m s t with
        | error h => rfl
        | ok r =>
          cases r with
          | ok o m => cases o <;> first | rfl | exact ih.ir (hc.tagsS s) ps m rest _
          | _ => rfl
      cases t with
      | none => simp only [evalI, Sem.evalI]; exact after none
      | some t =>
        simp only [evalI, Sem.evalI]
        split
        · exact after _
        · exact ih.ir (hc.tagsS s) ps m rest _
    | decl l d =>
      simp only [evalI, Sem.evalI]
      cases ldecl (lsizeT dm σ) σ.stags σ.tds d with
      | some r =>
        obtain ⟨x, ty, q, i⟩ := r
        cases ps with
        | nil => rfl
        | cons p ps =>
          cases t with
          | some tg => exact ih.ir (σ := σ.bind x _) hc ps m rest _
          | none =>
            cases i with
            | none =>
              dsimp only
              rw [← lundefB_eq (fs := fs) (σ := σ.bind x (.obj ty q p))]
              cases lundefB dm (σ.bind x (.obj ty q p)) fs m p ty with
              | error u => exact congrArg Except.ok (lofErr_eq u)
              | ok m1 => exact ih.ir (σ := σ.bind x _) hc ps m1 rest _
            | some i =>
              dsimp only
              rw [← linitD_eq (fs := fs) (σ := σ.bind x (.obj ty q p)) hc]
              cases linitD dm (σ.bind x (.obj ty q p)) fs c m x
                  (ldim dm (σ.ecsIn x) σ.tags σ.bits ty (some i)) p i with
              | error u => exact congrArg Except.ok (lofErr_eq u)
              | ok m1 => exact ih.ir (σ := σ.bind x _) hc ps m1 rest _
      | none =>
        dsimp only
        split
        · exact ih.ir (by rw [PEnv.fwdTag_call]; exact hc) ps m rest _
        · dsimp only
          split
          · rename_i σ1 h1
            simp only [h1]
            haveI := StEq.of (fs := fs) (σ' := σ1) (σ := σ) (by rw [PEnv.defBlock_eq h1]; rfl)
            exact ih.i (by rw [PEnv.defBlock_call h1]; exact hc) ps m _ _
          · rename_i h1; simp only [h1]; rfl
        · dsimp only
          split
          · rename_i σ1 h1
            simp only [h1]
            haveI := StEq.of (fs := fs) (σ' := σ1) (σ := σ) (by rw [lenumerators_fst h1]; cases ‹Option String› <;> rfl)
            exact ih.ir (by rw [lenumerators_call h1]; cases ‹Option String› <;> exact hc) ps m rest _
          · rename_i h1; simp only [h1]; rfl
        · exact ih.ir hc ps m rest _
        · rename_i hn1 hn2 hn3 hn4
          cases h1 : ltdef dm σ d with
          | some r =>
            dsimp only
            split
            · exact (hn1 _ _ rfl).elim
            · exact (hn2 _ _ _ _ rfl).elim
            · exact (hn3 _ _ _ rfl).elim
            · exact (hn4 _ _ rfl).elim
            · simp only [h1]; exact ih.ir (σ := σ.bind _ _) hc ps m rest _
          | none =>
            dsimp only
            cases h2 : lstatItem dm σ d with
            | some σ1 =>
              dsimp only
              split
              · exact (hn1 _ _ rfl).elim
              · exact (hn2 _ _ _ _ rfl).elim
              · exact (hn3 _ _ _ rfl).elim
              · exact (hn4 _ _ rfl).elim
              · simp only [h1, h2]
                haveI := StEq.of (fs := fs) (σ' := σ1) (σ := σ) (lstatItem_fst h2)
                exact ih.ir (by rw [lstatItem_call h2]; exact hc) ps m rest _
            | none =>
              cases h3 : lextItem dm σ d with
              | some σ1 =>
                dsimp only
                split
                · exact (hn1 _ _ rfl).elim
                · exact (hn2 _ _ _ _ rfl).elim
                · exact (hn3 _ _ _ rfl).elim
                · exact (hn4 _ _ rfl).elim
                · simp only [h1, h2, h3]
                  haveI := StEq.of (fs := fs) (σ' := σ1) (σ := σ) (lextItem_fst h3)
                  exact ih.ir (by rw [lextItem_call h3]; exact hc) ps m rest _
              | none =>
                rcases h4 : lalignD dm σ d with _ | ⟨σ1, d'⟩
                · dsimp only
                  split
                  · exact (hn1 _ _ rfl).elim
                  · exact (hn2 _ _ _ _ rfl).elim
                  · exact (hn3 _ _ _ rfl).elim
                  · exact (hn4 _ _ rfl).elim
                  · simp only [h1, h2, h3, h4]; rfl
                · dsimp only
                  split
                  · exact (hn1 _ _ rfl).elim
                  · exact (hn2 _ _ _ _ rfl).elim
                  · exact (hn3 _ _ _ rfl).elim
                  · exact (hn4 _ _ rfl).elim
                  · simp only [h1, h2, h3, h4]
                    haveI := StEq.of (fs := fs) (σ' := σ1) (σ := σ) (by rw [lalignD_eq h4]; rfl)
                    exact ih.i (by rw [lalignD_call h4]; exact hc) ps m _ _

theorem evalAll_eq : ∀ n, EvalEq dm fs c n
  | 0 => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1 =>
    have ih := evalAll_eq n
    ⟨evalX_eq ih, evalR_eq ih, evalI_eq ih, evalIR_eq ih⟩

/-! ## Programs -/

theorem foldl_bind_call (cs : List (String × Qual)) : ∀ (l : List ((String × CType) × Pointer)) (σ : PEnv),
    (l.foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) p)) σ).call = σ.call
  | [], _ => rfl
  | _ :: l, _ => foldl_bind_call cs l _

theorem foldl_bind_fst (cs : List (String × Qual)) : ∀ (l : List ((String × CType) × Pointer)) (σ : PEnv),
    (l.foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) p)) σ).fst = σ.fst
  | [], _ => rfl
  | _ :: l, _ => foldl_bind_fst cs l _

theorem evalCall_eq {P : LProg} [StEq fs P.fst] {call : String → List SV → Mem → Except Err (Option SV × Mem)}
    (hc : CallsEq c call) (fuel : Nat) (g : String) (f : LFun) (vs : List SV) (m : FMem) :
    (evalCall dm fs P call c fuel g f vs m).map c2 = Sem.evalCall dm P call fuel g f vs m.mem := by
  unfold evalCall Sem.evalCall
  have e : { m.mem with frames := m.mem.frames + f.frame } = (m.withFrames (m.frames + f.frame)).mem := rfl
  rw [e, show m.mem.frames = m.frames from rfl]
  split
  case isFalse => rfl
  rw [← lalloc_eq]
  cases lalloc dm f.σ.tags (m.withFrames (m.frames + f.frame)) (f.params.map (·.2)) with
  | none => rfl
  | some r =>
    obtain ⟨m1, ps⟩ := r
    simp only [Option.map_some]
    rw [← lstores_eq]
    cases lstores dm f.σ (f.params.map (·.2)) ps vs m1 with
    | error u => rfl
    | ok m2 =>
      simp only [map_ok]
      haveI : StEq fs (f.env P.sigs call ps P.fst P.pf).fst := by
        unfold LFun.env; rw [foldl_bind_fst]; assumption
      rw [← (evalAll_eq (fs := fs) fuel).r (σ := f.env P.sigs call ps P.fst P.pf) (by
        unfold LFun.env; rw [foldl_bind_call]; exact hc)]
      have hk : ∀ m3 : FMem, (lkillM ps (m3.withFrames (m3.frames - f.frame))).mem =
          Sem.lkillM ps { m3.mem with frames := m3.mem.frames - f.frame } := fun m3 => lkillM_eq _ _
      cases evalR dm fs c fuel (f.env P.sigs call ps P.fst P.pf) m2 (.compound f.body) none with
      | error h => rfl
      | ok r =>
        simp only [map_ok]
        cases r with
        | ok o m3 =>
          cases o with
          | normal =>
            simp only [Res.res]
            split
            · split
              · simp only [map_ok, c2, hk]
              · rfl
            · simp only [map_ok, c2, hk]
          | _ => rfl
        | jump j m3 =>
          cases j with
          | goto l => rfl
          | ret v =>
            cases v with
            | none =>
              simp only [Res.res]
              split
              · simp only [map_ok, c2, hk]
              · rfl
            | some tw =>
              obtain ⟨t, w⟩ := tw
              simp only [Res.res]
              split
              · simp only [map_ok, c2, hk]
              · rfl
        | _ => rfl

theorem evalCalls_eq (P : LProg) [StEq fs P.fst] (bad : Halt → Err) (fuel : Nat) :
    ∀ d, CallsEq (evalCalls dm fs P bad fuel d) (Sem.evalCalls dm P bad fuel d)
  | 0 => fun _ _ _ => rfl
  | d + 1 => fun g vs m => by
    simp only [evalCalls, Sem.evalCalls]
    cases P.funs g with
    | none => rfl
    | some f =>
      dsimp only
      rw [← evalCall_eq (fs := fs) (evalCalls_eq P bad fuel d)]
      cases evalCall dm fs P (Sem.evalCalls dm P bad fuel d) (evalCalls dm fs P bad fuel d) fuel g f vs m with
      | ok r => rfl
      | error w => cases w <;> rfl

theorem evalMain_eq (P : LProg) [StEq fs P.fst] (bad : Halt → Err) (fuel d : Nat) (argv : Pointer) (m : FMem) :
    (evalMain dm fs P bad fuel d argv m).map c2 = Sem.evalMain dm P bad fuel d argv m.mem := by
  unfold evalMain Sem.evalMain
  cases P.funs "main" with
  | none => rfl
  | some f =>
    dsimp only
    cases f.params with
    | nil =>
      dsimp only
      rw [← evalCall_eq (fs := fs) (evalCalls_eq (fs := fs) P bad fuel d)]
      cases evalCall dm fs P (Sem.evalCalls dm P bad fuel d) (evalCalls dm fs P bad fuel d) fuel "main" f [] m with
      | error e => rfl
      | ok r => obtain ⟨v, m1⟩ := r; cases v <;> rfl
    | cons _ _ =>
      dsimp only
      have e : { m.mem with frames := m.mem.frames + P.startFrame } = (m.withFrames (m.frames + P.startFrame)).mem := rfl
      rw [e, ← evalCall_eq (fs := fs) (evalCalls_eq (fs := fs) P bad fuel d)]
      cases evalCall dm fs P (Sem.evalCalls dm P bad fuel d) (evalCalls dm fs P bad fuel d) fuel "main" f [.int 0, .ptr argv]
          (m.withFrames (m.frames + P.startFrame)) with
      | error e => rfl
      | ok r => obtain ⟨v, m1⟩ := r; cases v <;> rfl

theorem evalFrom_eq {P : LProg} [StEq fs P.fst]
    (h : ∀ o ∈ P.objs, CallsEq nocall o.σ.call ∧ StEq .no o.σ.fst) (bad : Halt → Err) (fuel d : Nat)
    (ptrs : String → Pointer) (m : FMem) :
    (evalFrom dm fs P bad fuel d ptrs m).map c2 = Sem.evalFrom dm P bad fuel d ptrs m.mem := by
  unfold evalFrom Sem.evalFrom
  rw [← linitObjs_eq ptrs P.objs m h]
  cases linitObjs dm .no nocall ptrs P.objs m with
  | error e => rfl
  | ok m1 =>
    simp only [map_ok]
    rw [← lprotect_eq]
    exact evalMain_eq ..

/-- **The evaluator on a fast memory gives what the evaluator gives**: the
same value, the memory that its memory stands for, and the same reason where
there is no value. The calls in the initializers of the objects with static
storage duration, of which there are none (§6.7.9p4), mean nothing. -/
theorem evalProg_eq {P : LProg} [StEq fs P.fst]
    (h : ∀ o ∈ P.objs, CallsEq nocall o.σ.call ∧ StEq .no o.σ.fst) (fuel d : Nat)
    (ptrs : String → Pointer) (m : FMem) :
    (evalProg dm fs P fuel d ptrs m).map c2 = Sem.evalProg dm P fuel d ptrs m.mem := by
  have key : ∀ x y z : Except Why (SV × FMem),
      (match x with
        | .error (.err .room) =>
          match y with
          | .error (.err .unseq) => .error (.halt .fuel)
          | _ =>
            match z with
            | .error (.err .unseq) => .error (.halt .stuck)
            | _ => .error (.err .room)
        | r => r : Except Why (SV × FMem)).map c2 =
      match x.map c2 with
        | .error (.err .room) =>
          match y.map c2 with
          | .error (.err .unseq) => .error (.halt .fuel)
          | _ =>
            match z.map c2 with
            | .error (.err .unseq) => .error (.halt .stuck)
            | _ => .error (.err .room)
        | r => r := by
    intro x y z
    rcases x with ((_ | _ | _) | _) | _ <;> try rfl
    rcases y with ((_ | _ | _) | _) | _ <;> try rfl
    all_goals rcases z with ((_ | _ | _) | _) | _ <;> rfl
  unfold evalProg Sem.evalProg
  simp only [← evalFrom_eq (fs := fs) h]
  exact key _ _ _

/-! ## The calls in the initializers of a translation unit -/

variable {frame : String → Nat} {ptrs : String → Pointer}

theorem fwdFile_cf {σ σ1 : PEnv} {k : CompositeKind} {x : String} (h : σ.fwdFile k x = some σ1) :
    (σ1.call, σ1.fst) = (σ.call, σ.fst) := by
  unfold PEnv.fwdFile at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem ldefineT_cf {σ σ1 : PEnv} {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    (h : ldefineT dm σ u tag members = some σ1) : (σ1.call, σ1.fst) = (σ.call, σ.fst) :=
  Prod.ext (ldefineT_ids h).2.2.1 (ldefineT_fst h)

theorem ltagDecl_cf {σ σ1 : PEnv} {dcl : Ast.Decl} {r : Option (String × CType × Qual × Option Ast.Init)}
    (h : ltagDecl dm σ dcl = some (σ1, r)) : (σ1.call, σ1.fst) = (σ.call, σ.fst) := by
  rcases ltagDecl_some h with ⟨_, _, _, _, h2⟩ | ⟨u, tag, members, ds, _, _, h2, _⟩
  · exact fwdFile_cf h2
  · exact ldefineT_cf h2

theorem ltagTdef_cf {σ σ1 : PEnv} {dcl : Ast.Decl} {x : String} {t : CType} {c : Qual}
    (h : ltagTdef dm σ dcl = some (σ1, x, t, c)) : (σ1.call, σ1.fst) = (σ.call, σ.fst) := by
  unfold ltagTdef at h
  split at h
  · split at h
    · rename_i hd
      obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      exact fwdFile_cf hd
    · cases h
  · split at h
    · split at h
      · rename_i hd
        obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        exact ldefineT_cf hd
      · cases h
    · cases h
  · cases h

theorem _root_.safecc.Front.Sem.LObjDecl.cf {σ σ1 : PEnv} {dcl : Ast.Decl}
    {r : String × CType × Qual × Option Ast.Init × Bool} (h : LObjDecl dm σ dcl σ1 r) :
    (σ1.call, σ1.fst) = (σ.call, σ.fst) := by
  rcases h.2 with ⟨_, rfl⟩ | ⟨_, _, h⟩
  · rfl
  · exact ltagDecl_cf h

/-- What the calls mean in the scope of an object with static storage
duration, and the storage of the operations on floating types there, are what
they are at file scope at its declaration. -/
theorem lunitA_call {C : (String → List SV → Mem → Except Err (Option SV × Mem)) × FpStore} :
    ∀ {σ : PEnv} {os : List (LObj × Bool)} {tu : Ast.TransUnit} {fs : List (String × LFun)}
      {os' : List LObj},
    lunitA dm frame ptrs σ os tu = some (fs, os') → (σ.call, σ.fst) = C →
      (∀ p ∈ os, (p.1.σ.call, p.1.σ.fst) = C) → ∀ o ∈ os', (o.σ.call, o.σ.fst) = C
  | σ, _, [], fs, os', h, _, hos, o, ho => by
    obtain ⟨-, -, rfl⟩ := lunitA_nil h
    rw [List.mem_map] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    exact hos p (List.mem_filter.1 hp).1
  | σ, os, .decl _ _ :: _, fs, os', h, hσ, hos, o, ho => by
    have hobj : ∀ {σ1 σ2 : PEnv} {os2 : List (LObj × Bool)} {x : String} {t : CType} {c : Qual}
        {init : Option Ast.Init} {ext : Bool} {al : Nat},
        lobjDecl dm ptrs σ1 os x t c init ext al = some (σ2, os2) → (σ1.call, σ1.fst) = C →
        (σ2.call, σ2.fst) = C ∧ ∀ p ∈ os2, (p.1.σ.call, p.1.σ.fst) = C := by
      intro σ1 σ2 os2 x t c init ext al hd hs1
      rcases lobjDecl_some hd with ⟨-, -, -, -, -, -, rfl, rfl⟩ |
        ⟨T0, p0, -, -, -, -, -, -, rfl, rfl⟩
      · refine ⟨hs1, fun p hp => ?_⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact hos p hp
        · simp only [List.mem_singleton] at hp
          subst hp; exact hs1
      · refine ⟨hs1, fun p hp => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        unfold lupd
        split
        · dsimp only
          split
          · exact hos q hq
          · exact hs1
        · exact hos q hq
    have hen : ∀ {σ1 : PEnv} {d : Ast.Decl}, lenumDecl dm σ d = some σ1 → (σ1.call, σ1.fst) = C := by
      intro σ1 d he
      obtain ⟨o, items, c, -, he⟩ := lenumDecl_some he
      rw [lenumerators_call he, lenumerators_fst he]
      cases o <;> exact hσ
    rcases lunitA_decl h with ⟨x, _, _, _, _, _, ⟨hx, -, h1, f, hl, -⟩ | ⟨_, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hd, h1⟩ | ⟨σ1, _, _, ht, h1⟩ |
      ⟨σ1, _, _, _, he, -, -, h1⟩ | ⟨x, t, c, _, _, _, _, _, hx, h1⟩ |
      ⟨σ1, x, t, c, _, _, _, _, _, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, heo, -, hd, h1⟩ | ⟨x, t, c, _, _, hx, -, -, h1⟩ |
      ⟨x, t, c, _, _, hx, -, h1⟩ | ⟨-, h1⟩ |
      ⟨_, _, _, _, x, t, c, init, _, σ2, os2, -, -, -, hd, h1⟩
    · exact lunitA_call h1 hσ hos o ho
    · exact lunitA_call h1 hσ hos o ho
    · obtain ⟨h2, h3⟩ := hobj hd (hld.cf.trans hσ)
      exact lunitA_call h1 h2 h3 o ho
    · exact lunitA_call h1 ((ltagDecl_cf ht).trans hσ) hos o ho
    · exact lunitA_call h1 (hen he) hos o ho
    · exact lunitA_call h1 hσ hos o ho
    · exact lunitA_call h1 ((ltagTdef_cf htt).trans hσ) hos o ho
    · obtain ⟨o0, it0, c0, d0, -, he, -, -⟩ := lenumObj_some heo
      obtain ⟨h2, h3⟩ := hobj hd (hen he)
      exact lunitA_call h1 h2 h3 o ho
    · refine lunitA_call h1 hσ (fun p hp => ?_) o ho
      rcases List.mem_append.1 hp with hp | hp
      · exact hos p hp
      · simp only [List.mem_singleton] at hp
        subst hp; exact hσ
    · exact lunitA_call h1 hσ hos o ho
    · exact lunitA_call h1 hσ hos o ho
    · obtain ⟨h2, h3⟩ := hobj hd hσ
      exact lunitA_call h1 h2 h3 o ho
  | σ, _, .fn .. :: _, _, _, h, hσ, hos, o, ho => by
    obtain ⟨_, x, ret, params, cs, _, _, _, _, _, _, _, h1, _, rfl, -⟩ := lunitA_fn h
    refine lunitA_call h1 hσ (fun p hp => ?_) o ho
    rcases List.mem_append.1 hp with hp | hp
    · exact hos p hp
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hp
      exact (lfunStats_facts b hb').1.trans hσ

/-- No call returns in the initializers of the objects of a translation unit
(`nocall`), as `lunit` reads it, and no operation has a storage. -/
theorem lunit_nocall {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs { ids := fun _ => none } tu = some (fs, os)) :
    ∀ o ∈ os, CallsEq nocall o.σ.call ∧ StEq .no o.σ.fst := by
  intro o ho
  have : (o.σ.call, o.σ.fst) = ((fun _ _ _ => .error .unseq), fun _ _ => none) :=
    lunitA_call (lunit_some h) rfl (fun p hp => by cases hp) o ho
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  dsimp only at h1 h2
  rw [h1, h2]
  exact ⟨fun _ _ _ => rfl, inferInstance⟩

/-! ## The memory a program starts with -/

theorem allocObjs_place : ∀ (os : List LObj) (m : Mem) {m' : Mem}, allocObjs dm os m = some m' → m'.place = m.place
  | [], _, _, h => by cases h; rfl
  | o :: os, m, m', h => by
    simp only [allocObjs] at h
    split at h
    · split at h
      · rename_i m1 _ ha
        exact (allocObjs_place os m1 h).trans (C.Interp.alloc_place ha)
      · cases h
    · cases h

theorem allocFuns_place : ∀ (fs : List String) (m : Mem) {m' : Mem}, allocFuns fs m = some m' → m'.place = m.place
  | [], _, _, h => by cases h; rfl
  | f :: fs, m, m', h => by
    simp only [allocFuns] at h
    split at h
    · rename_i m1 _ ha
      exact (allocFuns_place fs m1 h).trans (C.Interp.alloc_place ha)
    · cases h

/-- The memory a program starts with has the oracle of the platform. -/
theorem initMem_place {xlen : Nat} {pf : Platform} {os : List LObj} {fs : List String} {m0 : Mem}
    (h : InitMem dm xlen pf os fs m0) : m0.place = pf.place := by
  unfold InitMem at h
  obtain ⟨m1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact (allocFuns_place _ _ h2).trans (allocObjs_place _ _ h1)

end safecc.Front.Sem.Fast
