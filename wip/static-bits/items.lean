import safecc.Front.Sem.ElabStatic
open safecc safecc.C safecc.Front safecc.Front.Elab
namespace safecc.Front.Sem.Static
section defs
/-- The value of the byte at the offset `o` of an object whose bytes are zero
after the items `its`, the last first, are stored in it; `none` for a byte of an
address. -/
def itemByte (dm : DataModel) (o : Nat) : List InitItem → Option Nat
  | [] => some 0
  | .int off k v :: its =>
    if off ≤ o ∧ o < off + dm.sizeOf k then
      some ((dm.convert k v % (2 : Int) ^ (8 * dm.sizeOf k)).toNat / 2 ^ (8 * (o - off)) % 256)
    else itemByte dm o its
  | .addr off _ _ :: its => if off ≤ o ∧ o < off + dm.sizeofPointer then none else itemByte dm o its

/-- The bits of byte `i` (counted from byte `bit / 8`) of the bytes that hold the
`w` bits from bit `bit` (§6.7.2.1p11). -/
def bitMask (bit w i : Nat) : Nat :=
  2 ^ (min (bit % 8 + w) (8 * i + 8) - 8 * i) - 2 ^ (max (bit % 8) (8 * i) - 8 * i)

/-- The items `its`, the last first, and those of the first `n` bytes that hold
the bit-field of `w` bits from bit `bit` of the member at the offset `off`: each
byte with the bits `u` of the value, at their place, and the other bits as the
items before leave them (§3.14p2). -/
def bitItems (dm : DataModel) (off bit w u : Nat) : Nat → List InitItem → Option (List InitItem)
  | 0, its => some its
  | n + 1, its => do
    let its ← bitItems dm off bit w u n its
    let old ← itemByte dm (off + (bit / 8 + n)) its
    some (.int (off + (bit / 8 + n)) .uchar
      (((old &&& (255 - bitMask bit w n)) ||| (u / 2 ^ (8 * n) &&& bitMask bit w n) : Nat) : Int) :: its)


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


end defs

theorem leBytes_get : ∀ (n v j : Nat), j < n →
    (Mem.leBytes n v)[j]? = some (UInt8.ofNat (v / 2 ^ (8 * j) % 256))
  | 0, _, _, h => by omega
  | n + 1, v, 0, _ => by simp [Mem.leBytes]
  | n + 1, v, j + 1, h => by
    have e : 2 ^ (8 * (j + 1)) = 256 * 2 ^ (8 * j) := by
      rw [show 8 * (j + 1) = 8 + 8 * j by omega, Nat.pow_add]
    simp only [Mem.leBytes, List.getElem?_cons_succ, leBytes_get n (v / 256) j (by omega), Nat.div_div_eq_div_mul, e]

/-- The bytes `bs` are those that the items `its`, the last first, leave in an
object whose bytes were zero (`itemByte`), but for those of an address. -/
def ItemBytes (dm : DataModel) (its : List InitItem) (bs : List MemByte) : Prop :=
  ∀ o b, o < bs.length → itemByte dm o its = some b → bs[o]? = some (.byte (UInt8.ofNat b) .empty)

theorem ItemBytes.zero (dm : DataModel) (n : Nat) : ItemBytes dm [] (List.replicate n (.byte 0 .empty)) := by
  intro o b ho h
  simp only [itemByte, Option.some.injEq] at h
  subst h
  rw [List.length_replicate] at ho
  simp [List.getElem?_replicate, ho]

/-- An integer more. -/
theorem ItemBytes.int {dm : DataModel} {its : List InitItem} {bs : List MemByte} (h : ItemBytes dm its bs)
    {off : Nat} {k : IntKind} {v : Int} (hl : off + dm.sizeOf k ≤ bs.length) :
    ItemBytes dm (.int off k v :: its) (Mem.writeAt bs off (Mem.encodeInt (dm.sizeOf k) (dm.convert k v))) := by
  have hn : (Mem.encodeInt (dm.sizeOf k) (dm.convert k v)).length = dm.sizeOf k := by
    simp [Mem.encodeInt, Mem.leBytes_length]
  intro o b ho hb
  have hlen : (Mem.writeAt bs off (Mem.encodeInt (dm.sizeOf k) (dm.convert k v))).length = bs.length := by
    simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop, hn]; omega
  rw [hlen] at ho
  rw [writeAt_get _ _ _ _ (by rw [hn]; exact hl), hn]
  simp only [itemByte] at hb
  by_cases h1 : off ≤ o ∧ o < off + dm.sizeOf k
  · rw [ite_eq_left h1] at hb
    rw [ite_eq_right (by omega), ite_eq_left h1.2]
    cases hb
    simp only [Mem.encodeInt, List.getElem?_map, leBytes_get (dm.sizeOf k) _ (o - off) (show o - off < dm.sizeOf k by omega),
      Option.map_some]
  · rw [ite_eq_right h1] at hb
    by_cases h2 : o < off
    · rw [ite_eq_left h2]; exact h o b ho hb
    · rw [ite_eq_right h2, ite_eq_right (by omega)]; exact h o b ho hb

/-- An address more. -/
theorem ItemBytes.addr {dm : DataModel} {its : List InitItem} {bs : List MemByte} (h : ItemBytes dm its bs)
    {off : Nat} {x : Ident} {d : Nat} {q : Pointer} (hl : off + dm.sizeofPointer ≤ bs.length) :
    ItemBytes dm (.addr off x d :: its) (Mem.writeAt bs off (Mem.encodePtr dm.sizeofPointer q)) := by
  have hn : (Mem.encodePtr dm.sizeofPointer q).length = dm.sizeofPointer := by
    simp [Mem.encodePtr, Mem.leBytes_length]
  intro o b ho hb
  have hlen : (Mem.writeAt bs off (Mem.encodePtr dm.sizeofPointer q)).length = bs.length := by
    simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop, hn]; omega
  rw [hlen] at ho
  rw [writeAt_get _ _ _ _ (by rw [hn]; exact hl), hn]
  simp only [itemByte] at hb
  by_cases h1 : off ≤ o ∧ o < off + dm.sizeofPointer
  · rw [ite_eq_left h1] at hb; cases hb
  · rw [ite_eq_right h1] at hb
    by_cases h2 : o < off
    · rw [ite_eq_left h2]; exact h o b ho hb
    · rw [ite_eq_right h2, ite_eq_right (by omega)]; exact h o b ho hb


theorem itemByte_lt {dm : DataModel} {o : Nat} : ∀ {its : List InitItem} {b : Nat}, itemByte dm o its = some b → b < 256
  | [], b, h => by cases h; decide
  | .int .. :: its, b, h => by
    simp only [itemByte] at h
    split at h
    · cases h; exact Nat.mod_lt _ (by decide)
    · exact itemByte_lt h
  | .addr .. :: its, b, h => by
    simp only [itemByte] at h
    split at h
    · cases h
    · exact itemByte_lt h

section
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt}

/-- The object at `p`, whose bytes are those that the items `its` leave. -/
def HoldsItems (dm : DataModel) (p : Pointer) (its : List InitItem) (m : Mem) : Prop :=
  ∃ id a, p.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.bytes.length = a.size ∧ ItemBytes dm its a.bytes

/-- The bytes that hold a bit-field, stored one after the other as `lbitS` does,
are the items of the elaborator (`bitItems`). -/
theorem lbitS_items (hs : PSane dm) (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    {gl fp : List (Ident × Pointer)} {p : Pointer} {path : List LStep} {off bit w U : Nat}
    (hoff : off = poff (dm := dm) σ.tags path) :
    ∀ (n : Nat) {its its' : List InitItem} {m m' : Mem}, off + (bit / 8 + n) < 2 ^ (8 * dm.sizeofPointer) →
      Small dm ctx m → BaseAt p m → HoldsItems dm p its m →
      bitItems dm off bit w U n its = some its' → lbitS dm σ p path bit w U n m = .ok m' →
      ∃ new, its' = new.reverse ++ its ∧ storeItems dm gl fp p new m = .ok m' ∧ HoldsItems dm p its' m'
  | 0, its, its', m, m', _, _, _, hI, h1, h2 => by
    cases h1; cases h2
    exact ⟨[], rfl, rfl, hI⟩
  | n + 1, its, its', m, m', hlt, hm, hb, hI, h1, h2 => by
    simp only [bitItems, bind, Option.bind_eq_some_iff] at h1
    obtain ⟨its1, h1, old, hold, h3⟩ := h1
    cases h3
    simp only [lbitS] at h2
    obtain ⟨m1, h4, h2⟩ := bind_ok.1 h2
    obtain ⟨new, rfl, hst, hI1⟩ := lbitS_items (gl := gl) (fp := fp) hs hszp hoff n (by omega) hm hb hI h1 h4
    obtain ⟨⟨q, mq, fq⟩, hq, h2⟩ := bind_ok.1 h2
    have hm1 := storeItems_small hm hst
    have hb1 := hb.storeItems hst
    obtain ⟨pv, m2, f1, v, m3, f2, e1, e2, e3⟩ := lstore_ok h2
    rw [hq] at e1
    cases e1
    cases e2
    have hq' := hq
    unfold lat at hq'
    obtain ⟨g1, g2, g3⟩ := lat_ok (dm := dm) (σ := σ) (p := p) (path ++ [.elem (.int .uchar) (bit / 8 + n)])
      (fun m => .ok (.ptr p, m, {})) 0 (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m1 _ hq'
    simp only at g1 g2 g3
    subst g1
    have hsu : szOf dm σ.tags (.int .uchar) = 1 := by simp [szOf, sizeAlign, DataModel.sizeOf]
    rw [poff_append, Nat.add_zero] at g3
    simp only [poff, hsu, Nat.mul_one, Nat.add_zero, ← hoff] at g3
    have hqa := addr_at (off := off + (bit / 8 + n)) hszp hm1 hb1 g2 g3 (by omega) (pstore_base rfl e3)
    have hqe : q.toPtr = { p with addr := p.addr + (off + (bit / 8 + n)) } := by
      rcases hqq : q.toPtr with ⟨a, b⟩
      rw [hqq] at g2 hqa
      simp only at g2 hqa
      rw [g2, hqa]
    -- the byte as it was
    obtain ⟨id, a, hp, ha, hla, hib⟩ := hI1
    have h1u : dm.sizeOf .uchar = 1 := rfl
    have hsb : mq.storeBytes q.toPtr (Mem.encodeInt 1 (dm.convert .uchar (dm.convert .uchar
        ((bfByte bit w n U (byteAt mq q.toPtr) : Nat) : Int)))) 1 = .ok m' := e3
    have hln : ∀ x, (Mem.encodeInt 1 x).length = 1 := fun x => by simp [Mem.encodeInt, Mem.leBytes_length]
    obtain ⟨id', o', a', hc, ha', -, hm'⟩ := storeBytes_ok hsb
    rw [hln] at hc
    obtain ⟨a2, ha2, hp2, -, -, hb1', hb2', -, ho'⟩ := Mem.check_some hc
    have hid : id' = id := by
      rw [g2, hp] at hp2; cases hp2; rfl
    subst hid
    rw [ha] at ha' ha2
    cases ha'; cases ha2
    have hbase := hb1 _ a hp ha
    have hao : o' = off + (bit / 8 + n) := by rw [ho', hqa, hbase]; omega
    have hol : off + (bit / 8 + n) < a.bytes.length := by rw [hla]; omega
    have hby := hib _ _ hol hold
    have hold' : byteAt mq q.toPtr = old := by
      have hlb : mq.loadBytes q.toPtr 1 1 = .ok [.byte (UInt8.ofNat old) .empty] := by
        simp only [Mem.loadBytes, hc, bind, Except.bind, ha, hao]
        congr 1
        rw [List.take_one, List.head?_drop, hby]
        rfl
      unfold byteAt
      rw [hlb]
      have := itemByte_lt hold
      simp only [UInt8.toNat_ofNat']
      omega
    rw [hold'] at hsb hm'
    have hcc : dm.convert .uchar (dm.convert .uchar ((bfByte bit w n U old : Nat) : Int)) =
        dm.convert .uchar ((bfByte bit w n U old : Nat) : Int) := convert_convert hs.sane _ _
    rw [hcc] at hsb hm'
    refine ⟨new ++ [.int (off + (bit / 8 + n)) .uchar ((bfByte bit w n U old : Nat) : Int)], ?_, ?_, ?_⟩
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rfl
    · rw [storeItems_append hst]
      simp only [storeItems, storeItem, h1u, ← hqe, hsb]
    · refine ⟨id', { a with bytes := Mem.writeAt a.bytes o' (Mem.encodeInt 1 (dm.convert .uchar
        ((bfByte bit w n U old : Nat) : Int))) }, hp, ?_, ?_, ?_⟩
      · rw [hm', List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1]
      · show (Mem.writeAt a.bytes o' _).length = a.size
        rw [← hla, hao]
        simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop, hln]; omega
      · show ItemBytes dm _ (Mem.writeAt a.bytes o' _)
        rw [hao]
        exact ItemBytes.int (k := .uchar) hib (by rw [h1u]; omega)
end

/-- The items of the leaf of a bit-field (`bitItems`): the value `v` of its type
modulo two to the power of its width (§6.7.2.1p10, §6.3.1.3). -/
def bitLeaf (dm : DataModel) (l : Leaf) (bit w : Nat) (v : Int) (its : List InitItem) : Option (List InitItem) :=
  bitItems dm l.off bit w ((v % 2 ^ w * 2 ^ (bit % 8) : Int).toNat) (bitCount bit w) its


/-- The number that the leaf `l` gives its bit-field: that of its constant, if its
expression is built from constants (`Leaf.cst`), else the integer that it folds
to, `c`. -/
def bitVal (dm : DataModel) (ec : String → Option Int) (l : Leaf) (c : Option CVal) : Option Int :=
  match l.cst dm ec, c with
  | some (.int _ x), _ => some x
  | some _, _ => none
  | none, some (.int _ x) => some x
  | none, _ => none

def staticItemsD (t : QType) (leaves : List Leaf) (used : Nat) : E (List InitItem × CType) := do
  let (leaves, _) ← resolveUnions leaves
  let dm := (← get).dm
  let s ← get
  let ec := s.ecs
  let mut items : List InitItem := []
  for l in leaves do
    match l.bits, l.ty, bitVal dm ec l (← Elab.cval l.val) with
    | some (bit, w), .int _, some v =>
      match bitLeaf dm l bit w v items.reverse with
      | some its => items := its.reverse
      | none => err "the initializer of a bit-field in the bytes of an address is not supported"
      continue
    | some _, _, _ =>
      err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
    | none, _, _ => pure ()
    if let some c := l.cst dm ec then
      items := items ++ cstItems l.off c
      continue
    match l.ty, ← Elab.cval l.val with
    | .int k, some (.int _ v) => items := items ++ [.int l.off k v]
    -- a floating value is the integer of its encoding (`Fp`)
    | .float _, some (.int k v) => items := items ++ [.int l.off k v]
    | .float .longDouble, some (.quad b) =>
      items := items ++ [.int l.off .ullong (b % 2 ^ 64 : Nat), .int (l.off + 8) .ullong (b / 2 ^ 64 : Nat)]
    | .pointer .., some (.addr (some x) d) =>
      if d < 0 then err "an address constant before the start of its object is not supported"
      noteRef x
      items := items ++ [.addr l.off x d.toNat]
    | .pointer .., some (.addr none v) => items := items ++ [.int l.off (sizeKind dm) v]
    | _, _ => err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
  return (items, completeArray t.ty used)


/-- `LeafItems` after the items `pre`, for a leaf of a bit-field too. -/
def LeafItemsB (s : Elab.St) (pre : List InitItem) (l : Leaf) (its : List InitItem) : Prop :=
  match l.bits with
  | some (bit, w) => ∃ k x, l.ty = .int k ∧
      bitVal s.dm s.ecs l (Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) l.val) = some x ∧
      bitLeaf s.dm l bit w x pre.reverse = some (pre ++ its).reverse
  | none => LeafItems s l its

/-- The leaves `ls` have the items `its`, in order, after the items `pre`. -/
def AllItemsB (s : Elab.St) : List InitItem → List Leaf → List InitItem → Prop
  | _, [], its => its = []
  | pre, l :: ls, its => ∃ i1 i2, its = i1 ++ i2 ∧ LeafItemsB s pre l i1 ∧ AllItemsB s (pre ++ i1) ls i2

theorem AllItemsB.snoc {s : Elab.St} {l : Leaf} {i : List InitItem} :
    ∀ {ls : List Leaf} {pre its : List InitItem}, AllItemsB s pre ls its → LeafItemsB s (pre ++ its) l i →
    AllItemsB s pre (ls ++ [l]) (its ++ i)
  | [], pre, its, h, h' => by cases h; exact ⟨i, [], by simp, by simpa using h', rfl⟩
  | _ :: ls, pre, its, ⟨i1, i2, e, h1, h2⟩, h' => ⟨i1, i2 ++ i, by rw [e, List.append_assoc], h1,
      AllItemsB.snoc h2 (by rw [List.append_assoc, ← e]; exact h')⟩

/-- Items that a bit-field adds are more than there were. -/
theorem bitItems_ext {dm : DataModel} {off bit w u : Nat} : ∀ {n : Nat} {its its' : List InitItem},
    bitItems dm off bit w u n its = some its' → ∃ new, its' = new ++ its
  | 0, _, _, h => by cases h; exact ⟨[], rfl⟩
  | n + 1, _, _, h => by
    simp only [bitItems, bind, Option.bind_eq_some_iff] at h
    obtain ⟨i1, h1, old, -, h3⟩ := h
    cases h3
    obtain ⟨new, rfl⟩ := bitItems_ext h1
    exact ⟨_ :: new, rfl⟩

theorem staticItems_gen {t : QType} {leaves : List Leaf} {used : Nat} {s s' : Elab.St}
    {items : List InitItem} {ty : CType}
    (hcons : ∀ l ∈ leaves, ∀ l' ∈ leaves, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j')
    (h : staticItemsD t leaves used s = .ok ((items, ty), s')) :
    ty = completeArray t.ty used ∧ (∃ rs, s' = { s with refs := rs ++ s.refs }) ∧
      AllItemsB s [] (leaves.filter (·.pick.isNone)) items := by
  unfold staticItemsD at h
  obtain ⟨⟨⟨lv1, pk⟩, s0⟩, h0, -⟩ := bind_ok.1 h
  obtain ⟨e0, hs0, -⟩ := resolveUnions_ok hcons h0
  simp only at e0
  subst e0 hs0
  rw [bind_of h0] at h
  dsimp only at h
  clear hcons h0
  generalize leaves.filter (·.pick.isNone) = leaves at h ⊢
  rw [bind_of (show (get : E Elab.St) s0 = .ok (s0, s0) from rfl)] at h
  rw [bind_of (show (get : E Elab.St) s0 = .ok (s0, s0) from rfl)] at h
  obtain ⟨⟨its, s2⟩, h1, h⟩ := bind_ok.1 h
  have hR := forIn_rel (fun done (b : List InitItem) st =>
      (∃ rs, st = { s0 with refs := rs ++ s0.refs }) ∧ AllItemsB s0 [] done b)
      leaves [] [] s0 s2 its ?_ ⟨⟨[], by simp⟩, rfl⟩ h1
  · obtain ⟨⟨rs, rfl⟩, hA⟩ := hR
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, ⟨rs, rfl⟩, by simpa using hA⟩
  · intro a ha pre b1 st y st2 hR hf
    obtain ⟨⟨rs, rfl⟩, hA⟩ := hR
    have hcv : Elab.cval a.val { s0 with refs := rs ++ s0.refs } =
        .ok (Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val,
          { s0 with refs := rs ++ s0.refs }) := rfl
    rw [bind_of hcv] at hf
    rcases hbits : a.bits with _ | ⟨bit, w⟩
    rotate_left
    · -- a bit-field
      rcases hty : a.ty with _ | k | _ | _ | _ | _ | _ <;>
        rcases hc : bitVal s0.dm s0.ecs a (Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val) with _ | x <;>
        simp only [hbits, hty, hc] at hf
      all_goals try exact absurd hf err_bind_ok
      rcases hbl : bitLeaf s0.dm a bit w x b1.reverse with _ | its1 <;> simp only [hbl] at hf
      · exact absurd hf err_bind_ok
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨new, hnew⟩ := bitItems_ext (show bitItems _ _ _ _ _ _ _ = some its1 from hbl)
        subst hnew
        refine ⟨_, rfl, ⟨rs, rfl⟩, ?_⟩
        rw [List.reverse_append, List.reverse_reverse]
        refine AllItemsB.snoc hA ?_
        simp only [LeafItemsB, hbits]
        exact ⟨k, x, hty, hc, by simp [hbl]⟩
    simp only [hbits] at hf
    cases hcst : a.cst s0.dm s0.ecs with
    | some c =>
      simp only [hcst] at hf
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, rfl, ⟨rs, rfl⟩, AllItemsB.snoc hA (by simp only [LeafItemsB, hbits, LeafItems, hcst])⟩
    | none =>
    simp only [hcst] at hf
    have key : ∀ {c it}, Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val = some c →
        leafItem s0.dm a c = some it → LeafItemsB s0 ([] ++ b1) a [it] := by
      intro c it h1 h2
      simp only [LeafItemsB, hbits, LeafItems, hcst]
      exact .inr ⟨c, it, h1, h2, rfl⟩
    have keyl : ∀ its, a.ty = .float .longDouble → LeafItemsB s0 ([] ++ b1) a its := by
      intro its h
      simp only [LeafItemsB, hbits, LeafItems, hcst]
      exact .inl h
    rw [bind_of hcv] at hf
    generalize hc : Elab.constVal s0.dm s0.tenv (fun x => s0.isGlobalName x) a.val = oc at hf
    obtain ⟨off, aty, alv, aval, apick, abits, asrc⟩ := a
    cases aty <;> dsimp only at hf hc ⊢
    all_goals rcases oc with _ | ⟨k', v⟩ | ⟨_ | x, d⟩ | b
    all_goals first
      | exact absurd hf err_ok
      | (rename_i fk; cases fk <;> first
          | exact absurd hf err_ok
          | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
             obtain ⟨rfl, rfl⟩ := hf
             first
               | exact ⟨_, rfl, ⟨rs, rfl⟩, AllItemsB.snoc hA (keyl _ rfl)⟩
               | exact ⟨_, rfl, ⟨rs, rfl⟩, AllItemsB.snoc hA (key hc rfl)⟩))
      | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
         obtain ⟨rfl, rfl⟩ := hf
         exact ⟨_, rfl, ⟨rs, rfl⟩, AllItemsB.snoc hA (key hc rfl)⟩)
      | skip
    · by_cases hd : d < 0
      · simp only [hd, ↓reduceIte, bind, StateT.bind] at hf
        obtain ⟨_, h2, -⟩ := bind_ok.1 hf
        exact absurd h2 err_ok
      · simp only [hd, ↓reduceIte, noteRef, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        refine ⟨_, rfl, ⟨x :: rs, rfl⟩, AllItemsB.snoc hA (key hc ?_)⟩
        simp [leafItem, hd]


theorem HoldsItems.store {ctx : Ctx Stmt} {dm : DataModel} {gl fp : List (Ident × Pointer)} {p : Pointer} :
    ∀ {is its : List InitItem} {m m' : Mem}, BaseAt p m → HoldsItems dm p its m →
      storeItems dm gl fp p is m = .ok m' → HoldsItems dm p (is.reverse ++ its) m'
  | [], its, m, m', _, hI, h => by cases h; exact hI
  | i :: is, its, m, m', hb, hI, h => by
    simp only [storeItems] at h
    split at h
    · rename_i m1 h1
      have hs1 : storeItems dm gl fp p [i] m = .ok m1 := by simp only [storeItems, h1]
      have hb1 : BaseAt p m1 := hb.storeItems hs1
      rw [List.reverse_cons, List.append_assoc]
      refine HoldsItems.store (ctx := ctx) hb1 ?_ h
      obtain ⟨id, a, hp, ha, hla, hib⟩ := hI
      have key : ∀ {off : Nat} {bs : List MemByte}, m.storeBytes { p with addr := p.addr + off } bs 1 = .ok m1 →
          (off + bs.length ≤ a.bytes.length → ItemBytes dm (i :: its) (Mem.writeAt a.bytes off bs)) →
          HoldsItems dm p ([i] ++ its) m1 := by
        intro off bs hs hw
        obtain ⟨id', o', a', hc, ha', -, rfl⟩ := storeBytes_ok hs
        obtain ⟨a2, ha2, hp2, -, -, hb1', hb2', -, ho'⟩ := Mem.check_some hc
        have hid : id' = id := by
          simp only [hp] at hp2; cases hp2; rfl
        subst hid
        rw [ha] at ha' ha2
        cases ha'; cases ha2
        have hbase := hb _ a hp ha
        simp only at hb1' hb2' ho'
        have hao : o' = off := by omega
        subst hao
        have hle : o' + bs.length ≤ a.bytes.length := by omega
        refine ⟨id', { a with bytes := Mem.writeAt a.bytes o' bs }, hp,
          List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, ?_, hw hle⟩
        show (Mem.writeAt a.bytes o' bs).length = a.size
        rw [← hla]
        simp only [Mem.writeAt, List.length_append, List.length_take, List.length_drop]; omega
      cases i with
      | int off k v =>
        exact key h1 fun hle => hib.int (by
          simpa [Mem.encodeInt, Mem.leBytes_length] using hle)
      | addr off x d =>
        simp only [storeItem] at h1
        split at h1
        · exact key h1 fun hle => hib.addr (by simpa [Mem.encodePtr, Mem.leBytes_length] using hle)
        · cases h1
    · cases h

section
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt}

open safecc.C.Interp in
/-- The integer constant that the elaborator folds a leaf of an integer type to
is the value of its expression, converted to that type (§6.7.9p11). -/
theorem leaf_int (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none) (hfp : NoHelper ctx)
    {val : Expr} {r2 : Mem → Except Err (SV × Mem × BFoot)} {k : IntKind} {env : C.Env}
    (hQ : QR dm ctx env val (.int k) (qmap r2 fun _ w => .ok (storeV dm (.int k) w)))
    {static : Ident → Bool} (hse : ∀ y, static y = true → env.lookup y = none) {k' : IntKind} {x : Int}
    (hcv : Elab.constVal dm σ.tags static val = some (.int k' x)) (hte : TExt σ.tags ctx.tenv)
    {m m2 : Mem} {w : SV} {f2 : BFoot} (hm : Small dm ctx m) (h2 : r2 m = .ok (w, m2, f2)) :
    m2 = m ∧ x = dm.convert k w.toInt := by
  obtain ⟨-, -, N, hN⟩ := hQ m hm _ _ _ (qmap_of h2 rfl)
  obtain ⟨hm2, hci, -⟩ := (const_ok hc hte hsz hse hgf hfp N).1 _ _ _ _ _ hcv (hN N (Nat.le_refl _))
  refine ⟨hm2, ?_⟩
  cases w with
  | byte z tg => simp [CValIs, toVal, storeV, SV.conv] at hci
  | _ =>
    simp only [storeV, SV.conv, CValIs, toVal, SV.toInt_int, Value.int.injEq] at hci
    exact hci.2.symm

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

theorem lleavesD_ok {p : Pointer} {l : LLeaf} {ls : List LLeaf} {m m1 : Mem} (hb : l.pk = none → l.bf = none)
    (h : lleavesD dm σ p (l :: ls) m = .ok m1) :
    ¬ (l.pk.isNone && l.cv.isNone && trNone dm σ l.ty l.e) = true ∧
      ∃ m2, lleaves dm (σ.trAt dm l.ty l.e) p [l] m = .ok m2 ∧ lleavesD dm σ p ls m2 = .ok m1 := by
  simp only [lleavesD] at h
  split at h
  · cases h
  · rename_i hn
    obtain ⟨m2, h1, h⟩ := bind_ok.1 h
    refine ⟨hn, m2, ?_, h⟩
    unfold lleafS at h1
    rcases hp : l.pk with _ | j
    · simpa only [hp, hb hp] using h1
    · simpa only [hp] using h1

theorem lleavesD_bit {p : Pointer} {l : LLeaf} {ls : List LLeaf} {m m1 : Mem} {bit w : Nat} {k : IntKind}
    (hp : l.pk = none) (hb : l.bf = some (bit, w)) (ht : l.ty = .int k)
    (h : lleavesD dm σ p (l :: ls) m = .ok m1) :
    ∃ v m0 f m2, qnum (lleafRun dm (σ.trAt dm l.ty l.e) (qty dm (σ.trAt dm l.ty l.e) l.e) l
        (lval dm (σ.trAt dm l.ty l.e) l)) m = .ok (v, m0, f) ∧
      lbitS dm σ p l.path bit w ((bfBits w (dm.convert k v.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w) m0 = .ok m2 ∧
      lleavesD dm σ p ls m2 = .ok m1 := by
  simp only [lleavesD] at h
  split at h
  · cases h
  · obtain ⟨m2, h1, h⟩ := bind_ok.1 h
    unfold lleafS at h1
    simp only [hp, hb, ht] at h1
    obtain ⟨⟨v, m0, f⟩, h2, h1⟩ := bind_ok.1 h1
    exact ⟨v, m0, f, m2, by simpa only [ht] using h2, h1, h⟩

/-- The value of an expression built from constants, stored in an integer. -/
theorem trCst_int (hs : PSane dm) {e : Ast.Expr} {k k' : IntKind} {x : Int} (h : trCst dm σ.ecs (.int k) e = some (.int k' x))
    (m : Mem) : ∃ w, ptrConvRun dm ((σ.trAt dm (.int k) e).fpAt dm e) (.int k) (qty dm σ e)
      (fun m => qval dm (σ.trAt dm (.int k) e) m e) m = .ok (w, m, {}) ∧ w.num = .ok w ∧ x = dm.convert k w.toInt := by
  obtain ⟨c, hc, hcv⟩ := Option.bind_eq_some_iff.1 h
  have hok := (fcValG_run (σ := σ.atStart) hs (CstAt.atStart σ) e hc).2.1
  obtain ⟨hty, hok', hint⟩ := conv_ty hs hok hcv
  refine ⟨_, trCst_run hs σ hc hcv m, ?_⟩
  cases hf : fltConv (.int k) c.ty with
  | false =>
    obtain ⟨k1, k0, y, h1, rfl, h2⟩ := hint hf
    cases h1; cases h2
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte]
    cases hty
    exact ⟨rfl, (inRange_convert hs hok').symm⟩

set_option maxHeartbeats 800000 in
theorem leaves_itemsB {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : NoHelper ctx)
    {s0 : Elab.St} (hs0d : s0.dm = dm) (hs0t : s0.tenv = σ.tags)
    (hs0c : ∀ t {e c}, qty dm σ e = some c → trCst dm s0.ecs t e = trCst dm σ.ecs t e) {lv0 : Expr} {p : Pointer}
    {S S' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    {env : C.Env} (hse : ∀ y, s0.isGlobalName y = true → env.lookup y = none)
    (hL : Leaves dm σ ctx env K lv0 S ls sls S') :
    ∀ (pre its : List InitItem) (m m1 : Mem), PAgrees dm σ S ctx env →
    (∀ sl ∈ sls, sl.off = poff (dm := dm) σ.tags sl.path ∧ sl.off < 2 ^ (8 * dm.sizeofPointer) ∧
      ∀ bit w, sl.bf = some (bit, w) → sl.off + (bit / 8 + bfCount bit w) < 2 ^ (8 * dm.sizeofPointer)) →
    AllItemsB s0 pre (ls.filter (·.pick.isNone)) its →
    Small dm ctx m → NoExposed m → BaseAt p m → HoldsItems dm p pre.reverse m → lleavesD dm σ p sls m = .ok m1 →
    storeItems dm ctx.globals ctx.funPtrs p its m = .ok m1 := by
  induction hL with
  | nil =>
    intro pre its m m1 _ _ hA _ _ _ _ h
    cases hA
    simp only [lleavesD, Except.ok.injEq] at h; subst h; rfl
  | skip k _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    exact ih pre its m m1 (ha.keep k) hof hA hm hx hb hI h
  | pick hp e2 _ _ _ _ _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    replace h := lleavesD_ok (fun h0 => by rw [e2] at h0; cases h0) h
    simp only [List.filter_cons, hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hA
    obtain ⟨-, m2, h1, h⟩ := h
    simp only [lleaves, e2, Except.ok.injEq] at h1
    subst h1
    exact ih pre its m m1 ha (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA hm hx hb hI h
  | @leaf S1 S2 S3 S4 S5 l ls sl sls n v0 v hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    obtain ⟨ho1, ho2, hbn⟩ := hof sl (List.mem_cons_self ..)
    simp only [List.filter_cons, e6, Option.isNone_none, ↓reduceIte] at hA
    obtain ⟨i1, its', rfl, hi1, hA'⟩ := hA
    simp only [lok, Bool.and_eq_true] at e9
    obtain ⟨k1, hQ⟩ := elab_leaf hs hc ha e9.2 e10 e1 e2 e3
    have hv : ∀ σ', lval dm σ' sl = fun m => qval dm σ' m sl.e := by
      intro σ'; funext m; simp [lval, e11]
    rcases hsb : sl.bf with _ | ⟨bit, w⟩
    rotate_left
    · -- a bit-field: its bits in the bytes that hold it
      obtain ⟨k0, hty0, -⟩ := e13 bit w hsb
      simp only [LeafItemsB, e7, hsb, hs0d] at hi1
      obtain ⟨k', x, hty, hbv, hbl⟩ := hi1
      obtain ⟨v1, m0, f, m2, hq, hbs, hrest⟩ := lleavesD_bit e12 hsb hty0 h
      have hval : m0 = m ∧ x = dm.convert k0 v1.toInt := by
        obtain ⟨w1, hq, hnum⟩ := qnum_ok hq
        simp only [lleafRun, e11, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hv, qty_trAt] at hq
        rw [hty0] at hq
        have hte : l.cst dm s0.ecs = trCst dm σ.ecs (.int k0) sl.e := by
          obtain ⟨cq, hcq⟩ := linitOk_qty e9.2
          simp only [Leaf.cst, e14, Option.bind_some, e5, hty0]
          exact hs0c _ hcq
        unfold bitVal at hbv
        rw [hte] at hbv
        rcases hcst : trCst dm σ.ecs (.int k0) sl.e with _ | c' <;> rw [hcst] at hbv
        · -- not built from constants
          have hcv : ∃ kx, Elab.constVal dm s0.tenv (fun x => s0.isGlobalName x) l.val = some (.int kx x) := by
            split at hbv <;> first | (cases hbv; done) | skip
            all_goals simp_all
          obtain ⟨kx, hcv⟩ := hcv
          rw [hs0t] at hcv
          have hq0 := hQ (by rw [hty0]; rfl)
          rw [hty0] at hq0
          rw [show σ.trAt dm (.int k0) sl.e = σ by simp [PEnv.trAt, hcst]] at hq
          obtain ⟨g1, g2⟩ := leaf_int hc hsz hgf hfp hq0 hse hcv ha.ctenv hm hq
          refine ⟨g1, ?_⟩
          rw [g2]
          cases w1 with
          | byte z tg => cases tg <;> cases hnum; rfl
          | _ => cases hnum; rfl
        · cases c' with
          | flt => cases hbv
          | int kx y =>
            cases hbv
            obtain ⟨w2, g1, g2, g3⟩ := trCst_int hs hcst m
            rw [g1] at hq
            cases hq
            rw [g2] at hnum
            cases hnum
            exact ⟨rfl, g3⟩
      obtain ⟨rfl, hx0⟩ := hval
      have hoU : sl.off + (bit / 8 + bfCount bit w) < 2 ^ (8 * dm.sizeofPointer) := hbn bit w hsb
      have hbl' : bitItems dm sl.off bit w ((bfBits w (dm.convert k0 v1.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w)
          pre.reverse = some (pre ++ i1).reverse := by
        rw [← hx0, ← e4]; exact hbl
      obtain ⟨new, hnew, hst, hI2⟩ := lbitS_items (gl := ctx.globals) (fp := ctx.funPtrs) hs hszp ho1 _ hoU hm hb hI hbl' hbs
      have hni : new = i1 := by
        rw [List.reverse_append] at hnew
        exact (List.reverse_inj.1 (List.append_cancel_right hnew)).symm
      subst hni
      rw [storeItems_append hst]
      exact ih (pre ++ new) its' m2 m1 (ha.keep k1) (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA'
        (storeItems_small hm hst) (hx.storeItems hst) (hb.storeItems hst) hI2 hrest
    replace hbn := hsb
    simp only [LeafItemsB, e7, hsb] at hi1
    obtain ⟨hno, m2, h1, h⟩ := lleavesD_ok (fun _ => hsb) h
    simp only [lleaves, hv, e12, hbn, lleafRun, e11, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, qty_trAt] at h1
    obtain ⟨m2', s2', h1⟩ := bind_ok.1 h1
    cases h1
    obtain ⟨pv, m1', f1, -, -, -, el, -, -⟩ := lstore_ok s2'
    obtain ⟨g1, g2, g3⟩ := lat_ok (σ := σ.trAt dm sl.ty sl.e) (p := p) sl.path _ 0
      (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m _ el
    rw [trAt_tags] at g3
    simp only at g1 g2 g3
    subst m1'
    have hqa := fun hq => addr_at (off := sl.off) hszp hm hb g2 (by rw [g3, Nat.add_zero, ← ho1]) ho2 hq
    have hr1 : ∀ x, lat dm (σ.trAt dm sl.ty sl.e) p sl.path m = .ok x → x.1.toPtr = pv.toPtr ∧ x.2.1 = m :=
      fun x hx => by rw [el] at hx; cases hx; exact ⟨rfl, rfl⟩
    -- the rest of the leaves, once those of this one are stored
    have rest : storeItems dm ctx.globals ctx.funPtrs p i1 m = .ok m2 →
        storeItems dm ctx.globals ctx.funPtrs p (i1 ++ its') m = .ok m1 := fun hst => by
      rw [storeItems_append hst]
      exact ih (pre ++ i1) its' m2 m1 (ha.keep k1) (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA'
        (storeItems_small hm hst) (hx.storeItems hst) (hb.storeItems hst)
        (by rw [List.reverse_append]; exact hI.store (ctx := ctx) hb hst) h
    obtain ⟨cq, hcq⟩ := linitOk_qty e9.2
    have hcst0 := hs0c sl.ty hcq
    rcases hcst : trCst dm σ.ecs sl.ty sl.e with _ | c' <;> rw [hcst] at hcst0
    · -- not built from constants
      have hl0 : l.cst s0.dm s0.ecs = none := by simp [Leaf.cst, e14, e5, hs0d, hcst0]
      simp only [LeafItems, hl0] at hi1
      rcases hi1 with hld | ⟨c, it, hcv, hit, rfl⟩
      · have hsl : sl.ty = .float .longDouble := e5 ▸ hld
        rw [hsl] at hcst
        exact absurd hno (by simp [e11, e12, trNone, hsl, hcst])
      rw [hs0d, hs0t] at hcv
      rw [hs0d] at hit
      -- a structure or union has no item: its value is no constant (§6.6p7)
      have hscl : scalarTy sl.ty = true := by
        have h1 := e9.1
        cases ht : sl.ty with
        | composite k tag =>
          exfalso
          rw [← e5] at ht
          cases c with
          | addr b d => cases b <;> simp [leafItem, ht] at hit
          | _ => simp [leafItem, ht] at hit
        | _ => simpa [ht, scalarTy, compTy] using h1
      rw [show σ.trAt dm sl.ty sl.e = σ by simp [PEnv.trAt, hcst]] at s2' hr1
      have hst := store_leaf (σ := σ) hs hc hsz hszp hgf hfp hscl (hQ hscl) hse hcv ha.ctenv e5 hit hm hx
        (p := p) (q := pv.toPtr) g2 (fun hq => by rw [e4]; exact hqa hq) hr1 s2'
      exact rest (by simp only [storeItems, hst])
    · have hl0 : l.cst s0.dm s0.ecs = some c' := by simp [Leaf.cst, e14, e5, hs0d, hcst0]
      simp only [LeafItems, hl0] at hi1
      subst hi1
      have hscl : scalarTy sl.ty = true := by
        obtain ⟨c0, h0, h1⟩ := Option.bind_eq_some_iff.1 hcst
        have hok := (fcValG_run (σ := σ.atStart) hs (CstAt.atStart σ) sl.e h0).2.1
        have := (conv_ty hs hok h1).1
        rw [← this]; cases c' <;> rfl
      refine rest ?_
      rw [e4]
      exact store_trCst (σ := σ) hs hcst hm.2.2.1 hscl g2 hqa hr1 rfl s2'
  | @chr S1 S2 l ls sl sls k v e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ ih =>
    intro pre its m m1 ha hof hA hm hx hb hI h
    simp only [List.filter_cons, e6, Option.isNone_none, ↓reduceIte] at hA
    obtain ⟨i1, its', rfl, hi1, hA'⟩ := hA
    have hl0 : l.cst s0.dm s0.ecs = none := by simp [Leaf.cst, e11]
    simp only [LeafItemsB, e7, LeafItems, hl0] at hi1
    obtain ⟨-, m2, h1, h⟩ := lleavesD_ok (fun _ => e10) h
    rcases hi1 with hld | ⟨c, it, hcv, hit, rfl⟩
    · rw [e5, e2] at hld; cases hld
    rw [hs0d, hs0t] at hcv
    rw [hs0d] at hit
    have hv : ∀ σ', lval dm σ' sl = fun m => .ok (.int v, m, {}) := by
      intro σ'; funext m; simp [lval, e1]
    simp only [lleaves, hv, e9, e10, lleafRun, e1, Option.isSome_some, ↓reduceIte] at h1
    obtain ⟨m2', s2', h1⟩ := bind_ok.1 h1
    cases h1
    obtain ⟨pv, m1', f1, -, -, -, el, -, -⟩ := lstore_ok s2'
    obtain ⟨g1, g2, g3⟩ := lat_ok (σ := σ.trAt dm sl.ty sl.e) (p := p) sl.path _ 0
      (fun m x h => by cases h; exact ⟨rfl, rfl, rfl⟩) m _ el
    rw [trAt_tags] at g3
    simp only at g1 g2 g3
    subst m1'
    obtain ⟨ho1, ho2, -⟩ := hof sl (List.mem_cons_self ..)
    have hQ : QR dm ctx env l.val sl.ty (qmap (fun m => .ok (.int v, m, {}))
        fun _ w => .ok (storeV dm sl.ty w)) := by
      rw [e3, e2]
      have e : qmap (fun m => (.ok (.int v, m, {}) : Except Err (SV × Mem × BFoot)))
          (fun _ w => .ok (storeV dm (.int k) w)) =
          fun m => .ok (.int (dm.convert k v), m, {}) := by
        funext m; simp [qmap, storeV, SV.toInt_int]; rfl
      rw [e]
      exact QR.const hc (dm.convert_inRange _ _ (hs.sane.width k))
    have hst := store_leaf (σ := σ.trAt dm sl.ty sl.e) hs hc hsz hszp hgf hfp (by rw [e2]; rfl) hQ hse
      (by rw [trAt_tags]; exact hcv) (by rw [trAt_tags]; exact ha.ctenv) e5
      hit hm hx (p := p) (q := pv.toPtr) g2
      (fun hq => by rw [e4]; exact addr_at hszp hm hb g2 (by rw [g3, Nat.add_zero, ← ho1]) ho2 hq)
      (fun x hx => by rw [el] at hx; cases hx; exact ⟨rfl, rfl⟩) s2'
    have hst : storeItems dm ctx.globals ctx.funPtrs p [it] m = .ok m2 := by simp only [storeItems, hst]
    rw [storeItems_append hst]
    exact ih (pre ++ [it]) its' m2 m1 ha (fun sl' h' => hof sl' (List.mem_cons_of_mem _ h')) hA'
      (storeItems_small hm hst) (hx.storeItems hst) (hb.storeItems hst)
      (by rw [List.reverse_append]; exact hI.store (ctx := ctx) hb hst) h


#print axioms leaves_itemsB
end
end safecc.Front.Sem.Static
