-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachBin

/-!
# The simulation on the C machine: places

The frames that give a place or wait for one: `*`, members, loads, addresses,
simple assignments and the accesses to volatile objects.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare False {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "O0" => Ok0 chk used gs ctx ctx'
local notation "O1" => Ok1 chk used gs ctx ctx'

/-- The kind of a value of the type `t`. -/
def kt : CType → Option IntKind
  | .int k => some k
  | _ => none

omit hL in
theorem KT.ko {t : CType} {v : Value} (h : KT t v) : KO (kt t) v := by
  cases v with
  | int k x => rw [show t = .int k from h]; rfl
  | byte k x tg => rw [h.1]; exact ⟨rfl, h.2⟩
  | missing => trivial
  | _ => show kt t = none
         cases t <;> first | rfl | exact absurd rfl ((show ∀ k, _ ≠ CType.int k from h) _)

omit hL in
/-- A frame after which there is a value, and which waits for a place. -/
theorem ok0_lval {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {κ2 : Option IntKind} {W : Wait}
    (hW : WK κ2 W) {x : Pointer → Act Value} (hs : ∀ p k, step ctx (.retLv p (φ :: k)) = (do return .retRv (← x p) k))
    (h : ∀ {f m m' p q r m1}, Ext f0 m0 f m → RR f m m' → PtrR f m.allocs.length p q → x p m = .ok (r, m1) →
      KO κ2 r ∧ ∀ k', ∃ w m1', Go ctx' (.retLv q (fs ++ k'), m') (.retRv w k', m1') ∧ PV f m m1 r w m1') :
    O0 f0 m0 φ fs .lval W := by
  intro f m m' k k' s t h1 h2 h3
  cases h3 with
  | lval hq =>
    refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e⟩
    rw [hs] at h4
    obtain ⟨r, h5, rfl⟩ := act_step h4
    obtain ⟨h6, h7⟩ := h h1 h2 hq h5
    obtain ⟨w', m1', h8, f1, h9, h10, h11⟩ := h7 k'
    exact ⟨_, m1', f1, .inl h8, h10, h11, .ret (hW.ret h6 h9)⟩

omit hL in
/-- `*` (§6.5.3.2p4). -/
theorem ok_deref {f0 : AllocId → AllocId} {m0 : Mem} {κ : Option IntKind} : O0 f0 m0 .derefF [.derefF] (.val κ) .lval
    := by
  intro f m m' k k' s t h1 h2 h3
  cases h3 with
  | val hk hv =>
    refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e; revert hf; exact noTrap (by cases ‹Value›
        <;> rfl)⟩
    obtain ⟨p, h5, rfl⟩ := act_step (x := asPtr _) (g := fun p => .retLv p k) h4
    obtain ⟨rfl, rfl⟩ := asPtr_ok h5
    obtain ⟨q, rfl, hq⟩ := VR.ptr hv
    exact ⟨_, m', f, .inl (.one rfl), h2, .refl f _, .ret (.lval hq)⟩

omit hL in
/-- `.` (§6.5.2.3p3). -/
theorem ok_member (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {kd : CompositeKind} {tg fld :
    String}
    (ht : tg ≠ tag) : O0 f0 m0 (.memberF kd tg fld) [.memberF kd tg fld] .lval .lval := by
  intro f m m' k k' s t h1 h2 h3
  cases h3 with
  | lval hq =>
    refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e⟩
    obtain ⟨r, h5, rfl⟩ := act_step (x := memberPtr ctx _ kd tg fld) (g := fun p => .retLv p k) h4
    obtain ⟨rfl, r', h6, h7⟩ := memberPtr_rel hc ht hq h5 m'
    refine ⟨.retLv r' k', m', f, .inl (.one ?_), h2, .refl f _, .ret (.lval h7)⟩
    simp only [step, List.cons_append, List.nil_append, bind, StateT.bind, Except.bind, h6]; rfl

omit hL in
/-- The value of an object (§6.3.2.1p2). -/
theorem ok_load (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {t : CType} (ht : tyOk t = true)
    {W : Wait} (hW : WK (kt t) W) : O0 f0 m0 (.loadF t) [.loadF (ty .ilp32 t)] .lval W :=
  ok0_lval hW (x := loadVal ctx t) (fun _ _ => rfl) fun {f m m' p q r m1} _ h2 hq h => by
    obtain ⟨rfl, h3, -, h4⟩ := loadVal_rel (L := False) hc ht h2 hq h
    obtain ⟨w, _, h5, rfl, h6⟩ := h4.out
    refine ⟨h3.ko, fun k' => ⟨w, _, .one ?_, f, h6, h2, .refl f _⟩⟩
    simp only [step, List.cons_append, List.nil_append, bind, StateT.bind, Except.bind, h5]; rfl

omit hL in
/-- `&`, and the conversion of an array to a pointer (§6.5.3.2p3, §6.3.2.1p3). -/
theorem ok_addr {f0 : AllocId → AllocId} {m0 : Mem} {W : Wait} (hW : WK none W) : O0 f0 m0 .addrF [.addrF] .lval W :=
  ok0_lval hW (x := fun p => pure (.ptr p)) (fun _ _ => rfl) fun {f m m' p q r m1} _ h2 hq h => by
    cases h
    exact ⟨rfl, fun k' => ⟨.ptr q, m', .one rfl, f, ⟨q, rfl, hq⟩, h2, .refl f _⟩⟩

omit hL in
/-- A frame that evaluates the expression `r` after a place, which the frame `φ2 p` then has. -/
theorem ok1_place {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {W0 W1 W : Wait}
    {P : Pointer → Pointer → Prop} (h0 : W0 = .lval ∨ W0 = .lvp P)
    {φ2 : Pointer → Frame} {env env' : Env} {r r' : Expr}
    (hs : ∀ p k, step ctx (.retLv p (φ :: k)) = pure (.rv env r (φ2 p :: k)))
    (he : EnvR f0 m0.allocs.length env env') (h2 : ExpR chk used gs W1 r r')
    (h : ∀ {f m m' p q}, Ext f0 m0 f m → RR f m m' → PtrR f m.allocs.length p q → (W0 = .lvp P → P p q) →
      ∀ k', ∃ m1' f1 fs2, Go ctx' (.retLv q (fs ++ k'), m') (.rv env' r' (fs2 ++ k'), m1') ∧ RR f1 m m1' ∧
        Ext f m f1 m ∧ O0 f1 m (φ2 p) fs2 W1 W) : O1 f0 m0 φ fs W0 W := by
  intro f m m' k k' s t h1 h3 h4
  have key : ∀ {p q : Pointer}, PtrR f m.allocs.length p q → (W0 = .lvp P → P p q) → s = .retLv p (φ :: k) →
      t = .retLv q (fs ++ k') → (∀ s1 m1, step ctx s m = .ok (s1, m1) → ∃ t1 m1' f1, Adv ctx' (s, m) (s1, m1) (t, m')
          (t1, m1') ∧
        RR f1 m1 m1' ∧ Ext f m f1 m1 ∧ Next chk used gs ctx ctx' O0 f1 m1 m1' k k' W s1 t1) ∧
        (chk = true → TrapSt ctx.dm s → Traps ctx' (t, m') m.events) := by
    rintro p q hq hp rfl rfl
    refine ⟨fun s1 m1 h5 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e⟩
    rw [hs] at h5
    cases h5
    obtain ⟨m1', f1, fs2, h7, h8, h9, h10⟩ := h h1 h3 hq hp k'
    exact ⟨_, m1', f1, .inl h7, h8, h9, .rv (he.at (h1.trans h9)) h2 h10⟩
  cases h4 with
  | val | drop => rcases h0 with h0 | h0 <;> cases h0
  | lval hq => exact key hq nofun rfl rfl
  | lvp hq hp => exact key hq (fun e => by cases e; exact hp) rfl rfl

omit hL in
/-- **Simple assignment** (§6.5.16.1). -/
theorem ok_assign1 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {t : CType}
    (ht : tyOk t = true) {r : Expr} {W : Wait} (hW : WK (kt t) W) (h2 : EOk chk used gs r) (hf : fits .ilp32 t r = true)
    (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.assign1F t env r) [.assign1F (ty .ilp32 t) env' (expr .ilp32 chk r)] .lval W := by
  refine ok1_place (P := Obj) (.inl rfl) (φ2 := fun p => .assign2F t p) (fun _ _ => rfl) he (.val h2) fun {f m m' p q}
      h3 h4 hq _ k' =>
    ⟨m', f, [.assign2F (ty .ilp32 t) q], .one rfl, h4, .refl f _, ?_⟩
  refine ok0_act hW (by simp) (x := assignVal ctx t p) (fun _ _ => rfl) (fun {f m m' v w r m1} g1 h2 h3 h4 h5 => ?_)
    fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
  obtain ⟨h6, -, h7⟩ := assignVal_rel (L := False) hc ht h2 (hq.at g1) h3 ((ko_iff.1 h4).fit hf) h5
  exact ⟨h6.ko, .act (fun _ => rfl) h7⟩

/-! ## Volatile objects of 32 bits or less -/

/-- The frames that `freshE` puts around the place `l`. -/
def freshFr (l : Expr) : List Frame :=
  match l with
  | .var _ => []
  | _ => [.addrF, .castF U, .castF (.pointer {} .void), .derefF]

/-- What the frame of a volatile access waits for: that the object has a name is known. -/
def plW (l : Expr) : Wait :=
  match l with
  | .var _ => .lvp Obj
  | _ => .lval

omit hL in
theorem plW_ok (l : Expr) {c : Ctx Stmt} {env : Env} : LvW chk c env (plW (expr .ilp32 chk l)) l := by
  cases h : expr .ilp32 chk l <;> first | exact .lval | exact .obj ⟨_, h⟩

omit hL in
theorem plW_or (l : Expr) : plW l = .lval ∨ plW l = .lvp Obj := by cases l <;> first | exact .inr rfl | exact .inl rfl

omit hL in
theorem push_fresh {c : Ctx Stmt} {env : Env} {l : Expr} {k : Cont} {m : Mem} :
    Go0 c (.lv env (freshE l) k, m) (.lv env l (freshFr l ++ k), m) := by
  cases l with
  | var x => exact .refl
  | _ => exact (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans (Go.one rfl).go0

omit hL in
/-- The place of a volatile access: a pointer made from the address. It is the counterpart if the object is there. -/
theorem go_fresh (hc : CtxR chk used gs ctx ctx') {l : Expr} {f : AllocId → AllocId} {m1 m1' : Mem} {p q : Pointer}
    (hr : RR f m1 m1') (hq : PtrR f m1.allocs.length p q) (hp : plW l = .lvp Obj → p.prov ≠ .empty) (k : Cont) :
    ∃ q' m2', Go0 ctx' (.retLv q (freshFr l ++ k), m1') (.retLv q' k, m2') ∧ RR f m1 m2' ∧
      (p.addr < 4294967296 ∧ q'.addr = p.addr ∧ Fresh ctx p q') ∧
      ∀ i, p.prov = .alloc i → i < m1.allocs.length ∧ (LiveAt m1 i p → q'.prov = .alloc (f i)) := by
  by_cases hx : plW l = .lvp Obj
  · have e : freshFr l = [] := by cases l <;> first | rfl | cases hx
    rw [e]
    exact ⟨q, m1', .refl, hr, ⟨hq.lt, hq.addr, fun he => absurd he (hp hx)⟩,
      fun i hi => ⟨(hq.prov i hi).1, fun _ => (hq.prov i hi).2⟩⟩
  have e : freshFr l = [.addrF, .castF U, .castF (.pointer {} .void), .derefF] := by
    cases l <;> first | rfl | exact absurd rfl hx
  rw [e]
  have hin : ctx'.dm.inRange .uint p.addr := by rw [hc.tc.dm, inRange_uint]; have := hq.lt; omega
  have hr2 := hr.exposeR (provIds q.prov)
  have ha : (ctx'.dm.convert .ulong (p.addr : Int)).toNat = p.addr := by
    have := hq.lt; rw [hc.tc.dm, convUlong]; omega
  have s1 : castVal ctx' U (.ptr q) m1' = .ok (.int .uint p.addr, m1'.expose (provIds q.prov)) := by
    show (do let a ← exposeAddr q
             if decide (ctx'.dm.inRange .uint a) then return .int .uint a
             else throw (.ub .ptrToIntRange) : Act Value) m1' = _
    simp only [bind, StateT.bind, Except.bind, exposeAddr_eq, hq.addr, hin, decide_true, ite_true]; rfl
  have s2 : castVal ctx' (.pointer {} .void) (.int .uint p.addr) (m1'.expose (provIds q.prov)) =
      .ok (.ptr ((m1'.expose (provIds q.prov)).intToPtr p.addr), m1'.expose (provIds q.prov)) := by
    show Except.ok (Value.ptr (Mem.intToPtr _ (ctx'.dm.convert .ulong (p.addr : Int)).toNat), _) = _
    rw [ha]
  refine ⟨(m1'.expose (provIds q.prov)).intToPtr p.addr, m1'.expose (provIds q.prov), ?_, hr2,
    ⟨hq.lt, intToPtr_addr _ _, fun hp s hs hdv => ?_⟩, fun i hi => ⟨(hq.prov i hi).1, fun hlive => ?_⟩⟩
  · refine (Go.one rfl).go0.trans <| (Go.one (s' := .retRv (.int .uint p.addr) (.castF (.pointer {} .void) :: .derefF
        :: k))
      (m' := m1'.expose (provIds q.prov)) ?_).go0.trans <| (Go.one (s' := .retRv (.ptr ((m1'.expose (provIds
          q.prov)).intToPtr
        p.addr)) (.derefF :: k)) (m' := m1'.expose (provIds q.prov)) ?_).go0.trans (Go.one rfl).go0
    · show (castVal ctx' U (.ptr q) >>= fun a => pure (.retRv a (.castF (.pointer {} .void) :: .derefF :: k)) : Act
          State) m1' = _
      simp only [bind, StateT.bind, Except.bind, s1]; rfl
    · show (castVal ctx' (.pointer {} .void) (.int .uint p.addr) >>= fun a => pure (.retRv a (.derefF :: k)) : Act
          State) _ = _
      simp only [bind, StateT.bind, Except.bind, s2]; rfl
  rotate_left
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ := hlive
    obtain ⟨hin, hqp⟩ := hq.prov i hi
    obtain ⟨b, hb, hab⟩ := hr.mr.get i a h1
    obtain ⟨c, hc1, hc2, hc3⟩ := expose_exp (ids := provIds q.prov) hb
    have h0 : p.addr ≠ 0 := by have := hr.mr.fit0 h1 h2; omega
    unfold Mem.intToPtr
    rw [ite_eq_right h0]
    refine recover_eq hr2.mr.sep hc1 (hc3.2 (.inr (by rw [hqp]; exact List.mem_singleton.2 rfl))) ?_ ?_ ?_ ?_
    · rw [hc2]; exact hab.live.trans h2
    · rw [hc2]; exact hab.kind.trans h3
    · rw [hc2]; show b.base ≤ _; rw [hab.base]; exact h4
    · rw [hc2]; show _ ≤ b.base + b.size; rw [hab.base, hab.size]; exact h5
  · -- a device is where no object is
    cases hp' : ((m1'.expose (provIds q.prov)).intToPtr p.addr).prov with
    | empty => rfl
    | alloc j =>
      exfalso
      unfold Mem.intToPtr at hp'
      split at hp'
      · cases hp'
      · obtain ⟨a, h1, -, h2, -, h4, h5⟩ := recover_some hp'
        have hfit := hr2.mr.fit j a h1 h2
        have h6 := hr2.limit; have h7 := hr2.floor'
        rcases hc.devices _ _ hs hdv with h8 | h8 <;> omega

omit hL in
/-- A volatile read (§6.7.3p7). -/
theorem ok_vload (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {t : CType}
    (hw : wideT .ilp32 t = false) (ht : tyOk t = true) {l : Expr} {W : Wait} (hW : WK (kt t) W) :
    O0 f0 m0 (.vloadF t) (freshFr l ++ [.vloadF (ty .ilp32 t)]) (plW l) W := by
  intro f m m' k k' s t' h1 h2 h3
  have key : ∀ {p q : Pointer}, PtrR f m.allocs.length p q → (plW l = .lvp Obj → p.prov ≠ .empty) → s = .retLv p
      (.vloadF t :: k) →
      t' = .retLv q ((freshFr l ++ [.vloadF (ty .ilp32 t)]) ++ k') → (∀ s1 m1, step ctx s m = .ok (s1, m1) → ∃ t1 m1'
          f1,
        Adv ctx' (s, m) (s1, m1) (t', m') (t1, m1') ∧ RR f1 m1 m1' ∧ Ext f m f1 m1 ∧
          Next chk used gs ctx ctx' (fun _ _ _ _ _ _ => False) f1 m1 m1' k k' W s1 t1) ∧
        (chk = true → TrapSt ctx.dm s → Traps ctx' (t', m') m.events) := by
    rintro p q hq hp rfl rfl
    refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e⟩
    obtain ⟨r, h5, rfl⟩ := act_step (x := volatileRead ctx t p) (g := fun r => .retRv r k) h4
    obtain ⟨q', m2', g1, g2, ⟨hlt, had, hfr⟩, hpr⟩ := go_fresh hc h2 hq hp (.vloadF (ty .ilp32 t) :: k')
    have hq' : PtrR f m.allocs.length p q' := ⟨hlt, had, fun i hi => ⟨(hpr i hi).1, (hpr i hi).2 (by
      obtain ⟨s, al, hck⟩ := volatileRead_check hc.dm ht g2.mr.wf h5
      exact volatile_live hck i hi)⟩⟩
    obtain ⟨h6, h7⟩ := volatileRead_rel (L := False) hc hw ht g2 hq' hfr h5
    obtain ⟨w, m1', h8, f1, h9, h10, h11⟩ := h7.out
    refine ⟨.retRv w k', m1', f1, .inl ?_, h10, h11, .ret (hW.ret h6.ko h9)⟩
    rw [List.append_assoc]
    refine g1.then (.one ?_)
    simp only [step, bind, StateT.bind, Except.bind, h8]; rfl
  have hor := plW_or l
  revert h3 hor
  generalize plW l = W0 at key
  intro h3 hor
  cases h3 with
  | val | drop => rcases hor with h | h <;> cases h
  | lval hq => exact key hq nofun rfl rfl
  | lvp hq hp => exact key hq (fun e => by cases e; exact hp) rfl rfl

omit hL in
/-- A volatile write (§6.7.3p7). -/
theorem ok_vstore (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {t : CType}
    (hw : wideT .ilp32 t = false) (ht : tyOk t = true) {l r : Expr} {W : Wait} (hW : WK (kt t) W) (h2 : EOk chk used
        gs r)
    (hf : fits .ilp32 t r = true) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.vstore1F t env r) (freshFr l ++ [.vstore1F (ty .ilp32 t) env' (expr .ilp32 chk r)]) (plW l) W := by
  refine ok1_place (plW_or l) (φ2 := fun p => .vstore2F t p) (fun _ _ => rfl) he (.val h2) fun {f m m' p q} h3 h4 hq
      hp k' => ?_
  obtain ⟨q', m2', g1, g2, ⟨hlt, had, hfr⟩, hpr⟩ := go_fresh hc h4 hq hp (.vstore1F (ty .ilp32 t) env' (expr .ilp32
      chk r) :: k')
  refine ⟨m2', f, [.vstore2F (ty .ilp32 t) q'], ?_, g2, .refl f _, ?_⟩
  · rw [List.append_assoc]; exact g1.then (.one rfl)
  refine ok0_act hW (by simp) (x := volatileWrite ctx t p) (fun _ _ => rfl) (fun {f1 m1 m1' v w r1 m2} k6 h2 h3 h4 h5
      => ?_)
    fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
  -- the object was there when the lvalue was evaluated, since it is when it is written
  have hq' : PtrR f1 m1.allocs.length p q' := ⟨hlt, had, fun i hi => by
    obtain ⟨g1, g2⟩ := hpr i hi
    obtain ⟨s, al, hck⟩ := volatileWrite_check h5
    refine ⟨Nat.lt_of_lt_of_le g1 k6.grow.len, ?_⟩
    rw [k6.same i g1]
    exact g2 (k6.grow.liveAt g1 (volatile_live hck i hi))⟩
  obtain ⟨h6, h7⟩ := volatileWrite_rel (L := False) hc hw ht h2 hq' hfr h3 ((ko_iff.1 h4).fit hf) h5
  exact ⟨h6.ko, .act (fun _ => rfl) h7⟩

end

end safecc.Front.Wide
