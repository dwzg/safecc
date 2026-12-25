import safecc.Front.Sem.ElabStatic
import safecc.Front.Sem.LInit
open safecc safecc.C safecc.Front safecc.Front.Elab
namespace safecc.Front.Sem
section
variable (dm : DataModel)
/-- The value of the byte at `p`, or 0 if it is indeterminate or a byte of a
pointer. -/
def byteAt (m : Mem) (p : Pointer) : Nat :=
  match m.loadBytes p 1 1 with
  | .ok [.byte v .empty] => v.toNat
  | _ => 0

/-- The first `n` of the bytes that hold the bit-field of `w` bits from bit `bit`
of the member that `path` leads to in the object at `p` get the bits `U`, at
their place, and keep the others (`bfByte`, §6.7.2.1p11, §3.14p2). -/
def lbitS (σ : PEnv) (p : Pointer) (path : List LStep) (bit w U : Nat) : Nat → Mem → Except Err Mem
  | 0, m => .ok m
  | n + 1, m => do
    let m ← lbitS σ p path bit w U n m
    let r1 := lat dm σ p (path ++ [.elem (.int .uchar) (bit / 8 + n)])
    let (q, _, _) ← r1 m
    lstore dm σ m (.int .uchar) r1 fun m => .ok (.int (bfByte bit w n U (byteAt m q.toPtr) : Nat), m, {})


end
/-- One leaf of an object with static storage duration stored: that of a bit-field
gets the bits of its value in the bytes that hold it (`lbitS`). -/
def lleafS (dm : DataModel) (σ : PEnv) (p : Pointer) (l : LLeaf) (m : Mem) : Except Err Mem :=
  match l.pk, l.bf, l.ty with
  | none, some (bit, w), .int k => do
    let σ' := σ.trAt dm l.ty l.e
    let (v, m, _) ← qnum (lleafRun dm σ' (qty dm σ' l.e) l (lval dm σ' l)) m
    lbitS dm σ p l.path bit w ((bfBits w (dm.convert k v.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w) m
  | _, _, _ => lleaves dm (σ.trAt dm l.ty l.e) p [l] m

/-- `lleavesS` with bit-fields. -/
def lleavesD (dm : DataModel) (σ : PEnv) (p : Pointer) : List LLeaf → Mem → Except Err Mem
  | [], m => .ok m
  | l :: ls, m => do
    if l.pk.isNone && l.cv.isNone && trNone dm σ l.ty l.e then throw .room
    let m ← lleafS dm σ p l m
    lleavesD dm σ p ls m


section
variable {dm : DataModel} {σ : PEnv} {ptrs : String → Pointer} {tab : String → Option (Nat × Nat)} {fns : List String}

/-- The bytes of a bit-field that lie in the object are stored. -/
theorem lbitS_prog {y : String} {sz al : Nat} (hy : tab y = some (sz, al)) {path : List LStep} {bit w U : Nat} :
    ∀ (n : Nat) {m : Mem}, LMemOk dm ptrs tab fns m →
      ((List.range n).all fun i => lplaced dm σ.tags sz al (.int .uchar) (path ++ [.elem (.int .uchar) (bit / 8 + i)])) = true →
      ∃ m', lbitS dm σ (ptrs y) path bit w U n m = .ok m' ∧ LMemOk dm ptrs tab fns m'
  | 0, m, hm, _ => ⟨m, rfl, hm⟩
  | n + 1, m, hm, h => by
    simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨m1, h1, hm1⟩ := lbitS_prog (U := U) (w := w) hy n hm h.1
    obtain ⟨m0, h0, -⟩ := lstoreAt_prog (σ := σ) (r2 := fun m => .ok (.int 0, m, {})) (v := .int 0) hm1 hy h.2 rfl rfl
    obtain ⟨pv, m2, f1, -, -, -, e1, -, -⟩ := Static.lstore_ok h0
    obtain ⟨m3, h3, hm3⟩ := lstoreAt_prog (σ := σ) (v := .int (bfByte bit w n U (byteAt m1 pv.toPtr) : Nat))
      (r2 := fun m => .ok (.int (bfByte bit w n U (byteAt m pv.toPtr) : Nat), m, {})) hm1 hy h.2 rfl rfl
    refine ⟨m3, ?_, hm3⟩
    simp only [lbitS, h1, bind, Except.bind, e1]
    exact h3
end
#print axioms lbitS_prog
end safecc.Front.Sem
