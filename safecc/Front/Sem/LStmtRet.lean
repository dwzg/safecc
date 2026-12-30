-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt

/-!
# The value a `return` statement returns

Every execution of the statements of `safecc.Front.Sem.LStmt` that ends
by a `return` with a value gives that value with the return type of the
function, converted to it as if by assignment (§6.8.6.4p3): a value
`retConv dm rt w`. For an integer return type this is an integer in
range of the type, and for a pointer return type a pointer
(`fits_retConv`).
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel}

/-- A declaration in a block does not change the return type of the
function (§6.2.1p4, §6.8.6.4p3). -/
@[simp] theorem PEnv.bind_ret (σ : PEnv) (x : String) (d : PDen) : (σ.bind x d).ret = σ.ret :=
  rfl

/-- The value a `return` statement returns, converted to the return type
`rt` (§6.8.6.4p3, §6.3.1.3): for an integer type, an integer in range of
it, which carries a byte only for a character type; for a pointer type, a
pointer. -/
theorem fits_retConv {rt : CType} {w : SV} :
    (∀ k, rt = .int k → 0 < dm.width k → ∃ x,
      (retConv dm rt w = .int x ∨ k.isChar = true ∧ ∃ t, retConv dm rt w = .byte x t) ∧ dm.inRange k x) ∧
    (∀ q t, rt = .pointer q t → ∃ p, retConv dm rt w = .ptr p) :=
  ⟨fun k hk hw => by
    subst hk
    rw [retConv_int]
    split
    · rename_i hc
      cases w <;> first
        | exact ⟨_, .inl rfl, dm.convert_inRange k _ hw⟩
        | exact ⟨_, .inr ⟨hc, _, rfl⟩, dm.convert_inRange k _ hw⟩
    · exact ⟨_, .inl rfl, dm.convert_inRange k _ hw⟩, fun _ _ ht => ht ▸ ⟨_, rfl⟩⟩

/-- An execution that ends by a `return` with a value gives the value
converted to the return type `rt` (§6.8.6.4p3). -/
def RetConvd (dm : DataModel) (rt : CType) : LRes → Prop
  | .jump (.ret (some (t, v))) _ => t = rt ∧ ∃ w, v = retConv dm rt w
  | _ => True

theorem retConvd_lkill {rt : CType} {ps : List Pointer} {r : LRes} (h : RetConvd dm rt r) :
    RetConvd dm rt (lkill ps r) := by
  rcases r with ⟨o, m⟩ | ⟨(_ | ⟨_, _⟩) | _, m⟩ | u | _ | _ | _ <;> first | trivial | exact h

theorem retConvd_brkN {rt : CType} {r : LRes} (h : RetConvd dm rt r) :
    RetConvd dm rt (brkN r) := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · cases o <;> trivial
  · exact h
  · trivial
  · trivial
  · trivial
  · trivial

theorem retConvd_lofErr {rt : CType} {x : Err} : RetConvd dm rt (lofErr x) := by
  cases x <;> trivial

set_option maxHeartbeats 800000 in
mutual
theorem LExec.retConvd {σ : PEnv} {m : Mem} {st : Ast.Stmt} {t : Option Tgt} {r : LRes} :
    LExec dm σ m st t r → RetConvd dm σ.ret r
  | .null => trivial
  | .expr _ => trivial
  | .exprErr _ => retConvd_lofErr
  | .ifThenT _ _ h => h.retConvd
  | .ifThenF _ => trivial
  | .ifThenErr _ => retConvd_lofErr
  | .ifElseT _ _ h => h.retConvd
  | .ifElseF _ h => tagsS_ret dm σ _ ▸ h.retConvd
  | .ifElseErr _ => retConvd_lofErr
  | .whileF _ => trivial
  | .whileErr _ => retConvd_lofErr
  | .whileBrk _ _ _ => trivial
  | .whileBodyErr _ _ h _ => h.retConvd
  | .whileNext _ _ _ _ h => h.retConvd
  | .doBrk _ => trivial
  | .doBodyErr h _ => h.retConvd
  | .doF _ _ _ => trivial
  | .doCondErr _ _ _ => retConvd_lofErr
  | .doNext _ _ _ _ h => h.retConvd
  | .forInit _ h => h.retConvd
  | .forInitErr _ => retConvd_lofErr
  | .forF _ => trivial
  | .forCondErr _ => retConvd_lofErr
  | .forBrk _ _ _ => trivial
  | .forBodyErr _ _ h _ => h.retConvd
  | .forStepErr _ _ _ _ _ => retConvd_lofErr
  | .forNext _ _ _ _ _ h => h.retConvd
  | .brk => trivial
  | .cont => trivial
  | .goto => trivial
  | .ret => trivial
  | .retv _ => ⟨rfl, _, rfl⟩
  | .retvErr _ => retConvd_lofErr
  | .block _ h => retConvd_lkill h.retConvd
  | .blockOom _ => trivial
  | .forDecl h => h.retConvd
  | .labeled h => h.retConvd
  | .case h => h.retConvd
  | .default h => h.retConvd
  | .switchErr _ => retConvd_lofErr
  | .switchNone _ _ _ _ => trivial
  | .switchCase _ _ _ h => retConvd_brkN h.retConvd
  | .switchDflt _ _ _ _ h => retConvd_brkN h.retConvd
  | .labeledHit h => h.retConvd
  | .labeledL _ h => h.retConvd
  | .switchL h => retConvd_brkN h.retConvd
  | .caseHit _ h => h.retConvd
  | .caseL _ h => h.retConvd
  | .defaultHit h => h.retConvd
  | .defaultL _ h => h.retConvd
  | .blockL _ h => retConvd_lkill h.retConvd
  | .ifThenL _ h => h.retConvd
  | .ifElseL1 _ h => h.retConvd
  | .ifElseL2 _ h => tagsS_ret dm σ _ ▸ h.retConvd
  | .whileLBrk _ => trivial
  | .whileLErr h _ => h.retConvd
  | .whileLNext _ _ h => h.retConvd
  | .doLBrk _ => trivial
  | .doLErr h _ => h.retConvd
  | .doLF _ _ _ => trivial
  | .doLCondErr _ _ _ => retConvd_lofErr
  | .doLNext _ _ _ _ h => h.retConvd
  | .forInitL h => h.retConvd
  | .forLBrk _ => trivial
  | .forLErr h _ => h.retConvd
  | .forLStepErr _ _ _ => retConvd_lofErr
  | .forLNext _ _ _ h => h.retConvd

theorem LRun.retConvd {σ : PEnv} {m : Mem} {st : Ast.Stmt} {t : Option Tgt} {r : LRes} :
    LRun dm σ m st t r → RetConvd dm σ.ret r
  | .run h hc => LCatch.retConvd h.retConvd hc

theorem LCatch.retConvd {σ : PEnv} {st : Ast.Stmt} {r0 r : LRes} :
    RetConvd dm σ.ret r0 → LCatch dm σ st r0 r → RetConvd dm σ.ret r
  | h, .pass _ => h
  | _, .again _ hr => hr.retConvd

theorem LItems.retConvd {σ : PEnv} {ps : List Pointer} {m : Mem} {items : List Ast.BlockItem}
    {t : Option Tgt} {r : LRes} : LItems dm σ ps m items t r → RetConvd dm σ.ret r
  | .nil => trivial
  | .next _ h => tagsS_ret dm σ _ ▸ h.retConvd
  | .stop h _ => h.retConvd
  | .nextL _ _ h => tagsS_ret dm σ _ ▸ h.retConvd
  | .stopL _ h _ => h.retConvd
  | .skipL _ h => tagsS_ret dm σ _ ▸ h.retConvd
  | .fwd h => PEnv.fwdTag_ret σ _ _ ▸ h.retConvd
  | .tagDef hd h => PEnv.defBlock_ret hd ▸ h.retConvd
  | .alignD hd h => lalignD_ret hd ▸ h.retConvd
  | .enumD he h => (lenumerators_ret he).trans (PEnv.enumTag_ret _ _) ▸ h.retConvd
  | .tdefD _ h => h.retConvd
  | .assertD h => h.retConvd
  | .statD hd h => lstatItem_ret hd ▸ h.retConvd
  | .extD hd h => lextItem_ret hd ▸ h.retConvd
  | .decl _ _ h => h.retConvd
  | .declErr _ _ => retConvd_lofErr
  | .declI _ _ h => h.retConvd
  | .declIErr _ _ => retConvd_lofErr
  | .declL _ h => h.retConvd

theorem LItemsRun.retConvd {σ : PEnv} {ps : List Pointer} {m : Mem}
    {items : List Ast.BlockItem} {t : Option Tgt} {r : LRes} :
    LItemsRun dm σ ps m items t r → RetConvd dm σ.ret r
  | .run h hc => LCatchI.retConvd h.retConvd hc

theorem LCatchI.retConvd {σ : PEnv} {ps : List Pointer} {items : List Ast.BlockItem}
    {r0 r : LRes} : RetConvd dm σ.ret r0 → LCatchI dm σ ps items r0 r → RetConvd dm σ.ret r
  | h, .pass _ => h
  | _, .again _ hr => hr.retConvd
end

end safecc.Front.Sem
