-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPEffBase
import safecc.C.InterpMono

/-!
# A member of a structure or union value that is no lvalue

`(a = b).y`, `(c ? s : t).y` and `(e, s).y` (§6.5.2.3p3): the elaborator
reads the member from the object whose value the expression has
(`Elab.valAddr`). Here: where the core gives the value of the expression, it
gives the address of that object, with the same memory, and the object holds
the bytes of the value (`valAddr_eval`); a member of the object holds the
bytes the surface semantics takes from the value (`aggVal`,
`QR.valMember`).
-/
namespace safecc.Front.Sem
open safecc.C safecc.C.Interp safecc.Front.Elab
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- A step of the interpreter's monad that gives a result: its parts do. -/
theorem stepM_ok {α β : Type} {x : M α} {f : α → M β} {m m' : Mem} {b : β} :
    (x >>= f) m = .ok (b, m') ↔ ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m') := by
  show (x m >>= fun p => f p.1 p.2) = _ ↔ _
  rcases x m with e | ⟨a, m1⟩
  · simp [bind, Except.bind]
  · simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, m1, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ => h⟩

/-- More fuel gives the same result. -/
theorem evalRv_le {e : Expr} {f g : Nat} {m m' : Mem} {v : Value} (hfg : f ≤ g)
    (h : evalRv ctx env f e m = .ok (v, m')) : evalRv ctx env g e m = .ok (v, m') := by
  rw [evalRv_mono env e hfg m (by rw [h]; exact fun h => nomatch h), h]

theorem evalLv_le {e : Expr} {f g : Nat} {m m' : Mem} {p : Pointer} (hfg : f ≤ g)
    (h : evalLv ctx env f e m = .ok (p, m')) : evalLv ctx env g e m = .ok (p, m') := by
  rw [evalLv_mono env e hfg m (by rw [h]; exact fun h => nomatch h), h]

/-- An object, or a member of one, is where it is whatever the memory. -/
theorem simpleLv_eval : ∀ {e : Expr}, simpleLv e = true → ∀ {f : Nat} {m m' : Mem} {p : Pointer},
    evalLv ctx env f e m = .ok (p, m') →
      m' = m ∧ ∀ m2, evalLv ctx env f e m2 = .ok (p, m2)
  | _, _, 0, _, _, _, h => by rw [evalLv] at h; cases h
  | .var x, _, f + 1, m, m', p, h => by
    simp only [evalLv, act_ok] at h ⊢
    unfold lookupVar at h ⊢
    rcases hx : (env.lookup x <|> ctx.globals.lookup x) with _ | q <;> rw [hx] at h
    · exact (stuck_ok.1 h).elim
    · cases h; exact ⟨rfl, fun _ => rfl⟩
  | .member e k tag g, hs, f + 1, m, m', p, h => by
    rw [evalLv] at h
    obtain ⟨q, m1, h1, h2⟩ := stepM_ok.1 h
    obtain ⟨rfl, hq⟩ := simpleLv_eval (e := e) (by simpa [simpleLv] using hs) h1
    rw [act_ok] at h2
    unfold memberPtr at h2
    rcases hm : memberOffset? ctx.tenv k tag g with _ | ⟨o, t⟩ <;> rw [hm] at h2
    rotate_left
    · cases h2
      refine ⟨rfl, fun m2 => ?_⟩
      rw [evalLv]
      exact stepM_ok.2 ⟨q, m2, hq m2, by rw [act_ok]; unfold memberPtr; rw [hm]; rfl⟩
    · exact (stuck_ok.1 h2).elim

/-- The bytes of an object of a structure or union type, as the core loads
them (§6.2.6.1p4). -/
theorem loadVal_agg {k : CompositeKind} {tag : String} {n al : Nat}
    (hsz : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, al)) {p : Pointer}
    {m m' : Mem} {v : Value} (h : loadVal ctx (.composite k tag) p m = .ok (v, m')) :
    m' = m ∧ ∃ bs, m.loadBytes p n al = .ok bs ∧ v = .agg bs := by
  unfold loadVal at h
  simp only [Interp.sizeAlignOf, hsz] at h
  cases hx : m.loadBytes p n al with
  | error u =>
    exfalso
    simp [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
      MonadStateOf.get, StateT.get, hx, Interp.liftUB, throw, throwThe, MonadExceptOf.throw,
      StateT.lift] at h
  | ok bs =>
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
      MonadStateOf.get, StateT.get, hx, Interp.liftUB, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.symm, bs, rfl, h.1.symm⟩

/-- **The object a value is the value of.** Where the core evaluates `e`, of
a structure or union type, to a value, `valAddr` evaluates to the address of
an object that holds the bytes of the value, and leaves the same memory. -/
theorem valAddr_eval {k : CompositeKind} {tag : String} {n al : Nat}
    (hsz : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, al)) :
    ∀ {e a : Expr}, valAddr k tag e = some a → ∀ {f : Nat} {m m' : Mem} {v : Value},
      evalRv ctx env f e m = .ok (v, m') →
      ∃ g p bs, evalRv ctx env g a m = .ok (.ptr p, m') ∧ m'.loadBytes p n al = .ok bs ∧
        v = .agg bs
  | _, _, _, 0, _, _, _, h => by rw [evalRv] at h; cases h
  | .load t lv, a, ha, f + 1, m, m', v, h => by
    cases t with
    | composite k' tag' =>
      simp only [valAddr, Option.ite_none_right_eq_some, Option.some.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      rw [evalRv] at h
      obtain ⟨p, m1, h1, h2⟩ := stepM_ok.1 h
      obtain ⟨rfl, bs, hb, rfl⟩ := loadVal_agg hsz (act_ok.1 h2)
      refine ⟨f + 1, p, bs, ?_, hb, rfl⟩
      rw [evalRv]
      exact stepM_ok.2 ⟨p, _, h1, rfl⟩
    | _ => simp [valAddr] at ha
  | .comma e1 e2, a, ha, f + 1, m, m', v, h => by
    simp only [valAddr, Option.map_eq_some_iff] at ha
    obtain ⟨a2, ha2, rfl⟩ := ha
    rw [evalRv] at h
    obtain ⟨x, m1, h1, h2⟩ := stepM_ok.1 h
    obtain ⟨g, p, bs, hg, hb, hv⟩ := valAddr_eval hsz ha2 h2
    refine ⟨max f g + 1, p, bs, ?_, hb, hv⟩
    rw [evalRv]
    exact stepM_ok.2 ⟨x, m1, evalRv_le (by omega) h1, evalRv_le (by omega) hg⟩
  | .cond c e1 e2, a, ha, f + 1, m, m', v, h => by
    simp only [valAddr] at ha
    split at ha
    · rename_i a1 a2 h1 h2
      cases ha
      rw [evalRv] at h
      obtain ⟨x, m1, hx, h⟩ := stepM_ok.1 h
      obtain ⟨b, m2, hb, h⟩ := stepM_ok.1 h
      have key : ∃ g p bs, evalRv ctx env g (if b then a1 else a2) m2 = .ok (.ptr p, m') ∧
          m'.loadBytes p n al = .ok bs ∧ v = .agg bs := by
        cases b
        · exact valAddr_eval hsz h2 h
        · exact valAddr_eval hsz h1 h
      obtain ⟨g, p, bs, hg, hl, hv⟩ := key
      refine ⟨max f g + 1, p, bs, ?_, hl, hv⟩
      rw [evalRv]
      exact stepM_ok.2 ⟨x, m1, evalRv_le (by omega) hx,
        stepM_ok.2 ⟨b, m2, hb, evalRv_le (by omega) hg⟩⟩
    · cases ha
  | .assign t l r, a, ha, f + 1, m, m', v, h => by
    cases t with
    | composite k' tag' =>
      simp only [valAddr, Option.ite_none_right_eq_some, Option.some.injEq] at ha
      obtain ⟨⟨rfl, rfl, hl⟩, rfl⟩ := ha
      have h0 := h
      rw [evalRv] at h
      obtain ⟨p, m1, h1, h⟩ := stepM_ok.1 h
      obtain ⟨w, m2, h2, h⟩ := stepM_ok.1 h
      rw [act_ok] at h
      unfold assignVal at h
      obtain ⟨⟨u, m3⟩, h3, h4⟩ := mbind_ok.1 (show (storeVal ctx (.composite k' tag') p w m2 >>=
        fun q => loadVal ctx (.composite k' tag') p q.2) = .ok (v, m') from h)
      obtain ⟨rfl, bs, hb, rfl⟩ := loadVal_agg hsz h4
      refine ⟨f + 2, p, bs, ?_, hb, rfl⟩
      rw [evalRv]
      refine stepM_ok.2 ⟨_, _, h0, ?_⟩
      rw [evalRv]
      exact stepM_ok.2 ⟨p, _, (simpleLv_eval hl h1).2 _, rfl⟩
    | _ => simp [valAddr] at ha
  | .intConst .., _, ha, _ + 1, _, _, _, _ | .nullPtr .., _, ha, _ + 1, _, _, _, _
  | .addrOf .., _, ha, _ + 1, _, _, _, _ | .decay .., _, ha, _ + 1, _, _, _, _
  | .funcAddr .., _, ha, _ + 1, _, _, _, _ | .unop .., _, ha, _ + 1, _, _, _, _
  | .lnot .., _, ha, _ + 1, _, _, _, _ | .cast .., _, ha, _ + 1, _, _, _, _
  | .binop .., _, ha, _ + 1, _, _, _, _ | .cmp .., _, ha, _ + 1, _, _, _, _
  | .ptrCmp .., _, ha, _ + 1, _, _, _, _ | .ptrAdd .., _, ha, _ + 1, _, _, _, _
  | .ptrDiff .., _, ha, _ + 1, _, _, _, _ | .logAnd .., _, ha, _ + 1, _, _, _, _
  | .logOr .., _, ha, _ + 1, _, _, _, _ | .assignOp .., _, ha, _ + 1, _, _, _, _
  | .ptrAssignAdd .., _, ha, _ + 1, _, _, _, _ | .vload .., _, ha, _ + 1, _, _, _, _
  | .vstore .., _, ha, _ + 1, _, _, _, _ | .call .., _, ha, _ + 1, _, _, _, _
  | .var .., _, ha, _ + 1, _, _, _, _ | .deref .., _, ha, _ + 1, _, _, _, _
  | .member .., _, ha, _ + 1, _, _, _, _ => by simp [valAddr] at ha

theorem QR.valMemberAt {k : CompositeKind} {tag : String} {n al : Nat} {ce a ce1 : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} {t : CType} {o : Nat} {g : Mem → SV → Except UB SV}
    (hc : ctx.dm = dm) (h : QR dm ctx env ce (.composite k tag) r)
    (ha : valAddr k tag ce = some a)
    (hsz : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, al))
    (hch : MChain ctx.tenv (.deref a) ce1 o)
    (hl : ∀ {r'}, QL dm ctx env ce1 r' → QR dm ctx env (.load t ce1) t (qmap r' g))
    {g' : Mem → SV → Except UB SV}
    (hg : ∀ {m : Mem} {p : Pointer} {bs w}, AddrsOk dm m → m.loadBytes p n al = .ok bs → g' m (.agg bs) = .ok w →
      g m (.ptr { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) }) = .ok w) :
    QR dm ctx env (.load t ce1) t (qmap r g') := by
  classical
  intro m hm w m' fp hv
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ hr
  cases v with
  | int _ | byte _ _ | ptr _ | flt _ _ => cases hf
  | agg bs =>
  obtain ⟨g0, p, bs', hg0, hb, hv'⟩ := valAddr_eval hsz ha (hN N (Nat.le_refl _))
  simp only [toVal, Value.agg.injEq] at hv'
  subst hv'
  -- the address of the object, as a function of the memory
  let r0 : Mem → Except Err (SV × Mem × BFoot) := fun m1 =>
    if m1 = m then .ok (.ptr p, m', fp) else .error .unseq
  have hq : QR dm ctx env a (.pointer {} (.composite k tag)) r0 := by
    intro m1 _ v1 m2 f1 h1
    simp only [r0] at h1
    split at h1
    · rename_i e
      subst e
      cases h1
      exact ⟨trivial, hm', g0, fun f hf => evalRv_le hf hg0⟩
    · cases h1
  refine hl (QL.chain hc hch (QL.deref hq)) m hm w m' fp ?_
  refine qmap_of (qmap_of (v := .ptr p) (by simp [r0]) rfl) ?_
  simpa [SV.toPtr] using hg hm'.2.2.2 hb hv

/-- The bytes of a part of an object (§6.2.6.1p4): those at its offset,
where the part lies in the object and is aligned. Its address is one a
pointer represents (`AddrsOk`). -/
theorem loadBytes_part {m : Mem} (hm : AddrsOk dm m) {p : Pointer} {n al o s a : Nat}
    {bs : List MemByte} (h : m.loadBytes p n al = .ok bs) (ho : o + s ≤ n) (hs : 0 < s)
    (hal : al ≠ 0) (hd : al % a = 0) (hoa : o % a = 0) :
    m.loadBytes { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) } s a =
      .ok ((bs.drop o).take s) := by
  unfold Mem.loadBytes at h ⊢
  unfold Mem.check at h ⊢
  rcases hp : p.prov with _ | id <;> simp only [hp, bind, Except.bind] at h ⊢
  · cases h
  rcases ha : m.allocs[id]? with _ | c <;> simp only [ha] at h ⊢
  · cases h
  have hb : c.base + c.size ≤ 2 ^ (8 * dm.sizeofPointer) := hm.2 c (List.mem_of_getElem? ha)
  split at h
  · cases h
  rename_i v0 hv0
  split at hv0
  · cases hv0
  rename_i h1
  split at hv0
  · cases hv0
  rename_i h2
  split at hv0
  · cases hv0
  rename_i h3
  split at hv0
  · cases hv0
  rename_i h4
  cases hv0
  simp only [ha] at h
  simp only [Except.ok.injEq] at h
  have hlt : p.addr + o < 2 ^ (8 * dm.sizeofPointer) := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have h4' : p.addr % al = 0 := by
    by_cases h : p.addr % al = 0
    · exact h
    · exact absurd ⟨hal, h⟩ h4
  have h5 : (p.addr + o) % a = 0 := by
    have e1 : p.addr % a = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hd) (Nat.dvd_of_mod_eq_zero h4'))
    rw [Nat.add_mod, e1, hoa]; simp
  rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by simp [h5])]
  subst h
  have e : p.addr + o - c.base = (p.addr - c.base) + o := by omega
  simp only [e, ha, Except.ok.injEq, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]

/-- **The member of a value.** The core's load of the member of the object
the value is the value of gives the value of the member the surface
semantics takes from the bytes of the value (§6.5.2.3p3, `aggVal`). -/
theorem QR.valMember (hs : PSane dm) (hc : ctx.dm = dm) (hte : TExt σ.tags ctx.tenv)
    {k : CompositeKind} {tag : String} {n al : Nat} {ce a ce1 : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} {t : CType} {o s a' : Nat}
    (h : QR dm ctx env ce (.composite k tag) r) (ha : valAddr k tag ce = some a)
    (hsz : sizeAlign dm σ.tags (.composite k tag) = some (n, al))
    (hch : MChain ctx.tenv (.deref a) ce1 o) (ht : (scalarTy t || compTy t) = true)
    (hst : sizeAlign dm σ.tags t = some (s, a')) (hs0 : 0 < s) (ho : o + s ≤ n)
    (hal : al ≠ 0) (hd : al % a' = 0) (hoa : o % a' = 0) :
    QR dm ctx env (.load t ce1) t (qmap r fun m v => aggVal dm σ m o t v) := by
  have hsz' : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, al) := by
    rw [hc]; exact sizeAlign_ext hte _ hsz
  cases t with
  | int k0 =>
    refine QR.valMemberAt hc h ha hsz' hch (fun h => QR.load_int hs.sane hc h) fun {m p bs w} hok hb hg => ?_
    unfold aggVal at hg
    cases hst
    have := loadBytes_part hok hb ho hs0 hal hd hoa
    simpa [readSV, this, SV.toPtr, bind, Except.bind] using hg
  | pointer q u =>
    refine QR.valMemberAt hc h ha hsz' hch (fun h => QR.load_ptr hc h) fun {m p bs w} hok hb hg => ?_
    unfold aggVal at hg
    cases hst
    have := loadBytes_part hok hb ho hs0 hal hd hoa
    simpa [readPtr, this, SV.toPtr, bind, Except.bind] using hg
  | composite k0 tag0 =>
    refine QR.valMemberAt hc h ha hsz' hch
      (fun h => QR.load_agg (by rw [hc]; exact sizeAlign_ext hte _ hst) h) fun {m p bs w} hok hb hg => ?_
    unfold aggVal at hg
    have := loadBytes_part hok hb ho hs0 hal hd hoa
    simpa [szOf, hst, this, SV.toPtr, Functor.map, Except.map] using hg
  | float k0 =>
    have hk : fragFlt k0 = true := by simpa [scalarTy, compTy] using ht
    refine QR.valMemberAt hc h ha hsz' hch (fun h => QR.load_flt hs hc hk h) fun {m p bs w} hok hb hg => ?_
    unfold aggVal at hg
    rw [sizeAlign_flt] at hst
    cases hst
    have := loadBytes_part hok hb ho hs0 hal hd hoa
    simp only at hg
    simpa [readFlt, this, SV.toPtr, bind, Except.bind, Functor.map] using hg
  | _ => simp [scalarTy, compTy] at ht

/-! ## A bit-field of a value -/

mutual
/-- **The object that a value is read from.** Where the core evaluates the
lvalue `e` to a pointer, `lvRead` evaluates in the same way and then as `rd` of
an lvalue that designates the same object in the memory after it. -/
theorem lvRead_eval : ∀ {e a : Expr} {rd : Expr → Expr}, lvRead rd e = some a →
    ∀ {f : Nat} {m m' : Mem} {p : Pointer}, evalLv ctx env f e m = .ok (p, m') →
      ∃ l, (∃ g, evalLv ctx env g l m' = .ok (p, m')) ∧ ∀ {g w m2}, evalRv ctx env g (rd l) m' = .ok (w, m2) →
        ∃ g', evalRv ctx env g' a m = .ok (w, m2)
  | _, _, _, _, 0, _, _, _, h => by rw [evalLv] at h; cases h
  | .var x, a, rd, ha, f + 1, m, m', p, h => by
    simp only [lvRead, Option.some.injEq] at ha
    subst ha
    obtain ⟨rfl, -⟩ := simpleLv_eval (e := .var x) rfl h
    exact ⟨.var x, ⟨_, h⟩, fun {g w m2} hw => ⟨g, hw⟩⟩
  | .member e k tag n, a, rd, ha, f + 1, m, m', p, h => by
    simp only [lvRead] at ha
    rw [evalLv] at h
    obtain ⟨q, m1, h1, h2⟩ := stepM_ok.1 h
    obtain ⟨l, ⟨g, hl⟩, hr⟩ := lvRead_eval ha h1
    obtain rfl : m1 = m' := by
      rw [act_ok] at h2
      unfold memberPtr at h2
      rcases hm : memberOffset? ctx.tenv k tag n with _ | ⟨o, t⟩ <;> rw [hm] at h2
      · exact (stuck_ok.1 h2).elim
      · cases h2; rfl
    refine ⟨.member l k tag n, ⟨g + 1, ?_⟩, hr⟩
    rw [evalLv]
    exact stepM_ok.2 ⟨q, _, hl, h2⟩
  | .deref b, a, rd, ha, f + 1, m, m', p, h => by
    simp only [lvRead] at ha
    rw [evalLv] at h
    obtain ⟨v, m1, h1, h2⟩ := stepM_ok.1 h
    cases v with
    | ptr q =>
      obtain ⟨rfl, rfl⟩ : q = p ∧ m1 = m' := by
        rw [act_ok] at h2
        cases h2; exact ⟨rfl, rfl⟩
      exact adRead_eval ha h1
    | _ => rw [act_ok] at h2; simp [asPtr, stuck, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h2
  | .intConst .., _, _, ha, _ + 1, _, _, _, _ | .nullPtr .., _, _, ha, _ + 1, _, _, _, _
  | .addrOf .., _, _, ha, _ + 1, _, _, _, _ | .decay .., _, _, ha, _ + 1, _, _, _, _
  | .funcAddr .., _, _, ha, _ + 1, _, _, _, _ | .unop .., _, _, ha, _ + 1, _, _, _, _
  | .lnot .., _, _, ha, _ + 1, _, _, _, _ | .cast .., _, _, ha, _ + 1, _, _, _, _
  | .binop .., _, _, ha, _ + 1, _, _, _, _ | .cmp .., _, _, ha, _ + 1, _, _, _, _
  | .ptrCmp .., _, _, ha, _ + 1, _, _, _, _ | .ptrAdd .., _, _, ha, _ + 1, _, _, _, _
  | .ptrDiff .., _, _, ha, _ + 1, _, _, _, _ | .logAnd .., _, _, ha, _ + 1, _, _, _, _
  | .logOr .., _, _, ha, _ + 1, _, _, _, _ | .assignOp .., _, _, ha, _ + 1, _, _, _, _
  | .ptrAssignAdd .., _, _, ha, _ + 1, _, _, _, _ | .vload .., _, _, ha, _ + 1, _, _, _, _
  | .vstore .., _, _, ha, _ + 1, _, _, _, _ | .call .., _, _, ha, _ + 1, _, _, _, _
  | .load .., _, _, ha, _ + 1, _, _, _, _ | .assign .., _, _, ha, _ + 1, _, _, _, _
  | .comma .., _, _, ha, _ + 1, _, _, _, _ | .cond .., _, _, ha, _ + 1, _, _, _, _ => by simp [lvRead] at ha

/-- As `lvRead_eval`, for the address of the object. -/
theorem adRead_eval : ∀ {e a : Expr} {rd : Expr → Expr}, adRead rd e = some a →
    ∀ {f : Nat} {m m' : Mem} {p : Pointer}, evalRv ctx env f e m = .ok (.ptr p, m') →
      ∃ l, (∃ g, evalLv ctx env g l m' = .ok (p, m')) ∧ ∀ {g w m2}, evalRv ctx env g (rd l) m' = .ok (w, m2) →
        ∃ g', evalRv ctx env g' a m = .ok (w, m2)
  | _, _, _, _, 0, _, _, _, h => by rw [evalRv] at h; cases h
  | .addrOf e, a, rd, ha, f + 1, m, m', p, h => by
    simp only [adRead] at ha
    rw [evalRv] at h
    obtain ⟨q, m1, h1, h2⟩ := stepM_ok.1 h
    cases h2
    exact lvRead_eval ha h1
  | .comma e1 e2, a, rd, ha, f + 1, m, m', p, h => by
    simp only [adRead, Option.map_eq_some_iff] at ha
    obtain ⟨a2, ha2, rfl⟩ := ha
    rw [evalRv] at h
    obtain ⟨x, m1, h1, h2⟩ := stepM_ok.1 h
    obtain ⟨l, hl, hr⟩ := adRead_eval ha2 h2
    refine ⟨l, hl, fun {g w m2} hw => ?_⟩
    obtain ⟨g', hw⟩ := hr hw
    refine ⟨max f g' + 1, ?_⟩
    rw [evalRv]
    exact stepM_ok.2 ⟨x, m1, evalRv_le (by omega) h1, evalRv_le (by omega) hw⟩
  | .cond c e1 e2, a, rd, ha, f + 1, m, m', p, h => by
    simp only [adRead] at ha
    split at ha
    · rename_i a1 a2 h1 h2
      cases ha
      rw [evalRv] at h
      obtain ⟨x, m1, hx, h⟩ := stepM_ok.1 h
      obtain ⟨b, m2, hb, h⟩ := stepM_ok.1 h
      have key : ∃ l, (∃ g, evalLv ctx env g l m' = .ok (p, m')) ∧
          ∀ {g w m3}, evalRv ctx env g (rd l) m' = .ok (w, m3) →
            ∃ g', evalRv ctx env g' (if b then a1 else a2) m2 = .ok (w, m3) := by
        cases b
        · exact adRead_eval h2 h
        · exact adRead_eval h1 h
      obtain ⟨l, hl, hr⟩ := key
      refine ⟨l, hl, fun {g w m3} hw => ?_⟩
      obtain ⟨g', hw⟩ := hr hw
      refine ⟨max f g' + 1, ?_⟩
      rw [evalRv]
      exact stepM_ok.2 ⟨x, m1, evalRv_le (by omega) hx,
        stepM_ok.2 ⟨b, m2, hb, evalRv_le (by omega) hw⟩⟩
    · cases ha
  | .intConst .., _, _, ha, _ + 1, _, _, _, _ | .nullPtr .., _, _, ha, _ + 1, _, _, _, _
  | .var .., _, _, ha, _ + 1, _, _, _, _ | .decay .., _, _, ha, _ + 1, _, _, _, _
  | .funcAddr .., _, _, ha, _ + 1, _, _, _, _ | .unop .., _, _, ha, _ + 1, _, _, _, _
  | .lnot .., _, _, ha, _ + 1, _, _, _, _ | .cast .., _, _, ha, _ + 1, _, _, _, _
  | .binop .., _, _, ha, _ + 1, _, _, _, _ | .cmp .., _, _, ha, _ + 1, _, _, _, _
  | .ptrCmp .., _, _, ha, _ + 1, _, _, _, _ | .ptrAdd .., _, _, ha, _ + 1, _, _, _, _
  | .ptrDiff .., _, _, ha, _ + 1, _, _, _, _ | .logAnd .., _, _, ha, _ + 1, _, _, _, _
  | .logOr .., _, _, ha, _ + 1, _, _, _, _ | .assignOp .., _, _, ha, _ + 1, _, _, _, _
  | .ptrAssignAdd .., _, _, ha, _ + 1, _, _, _, _ | .vload .., _, _, ha, _ + 1, _, _, _, _
  | .vstore .., _, _, ha, _ + 1, _, _, _, _ | .call .., _, _, ha, _ + 1, _, _, _, _
  | .load .., _, _, ha, _ + 1, _, _, _, _ | .assign .., _, _, ha, _ + 1, _, _, _, _
  | .deref .., _, _, ha, _ + 1, _, _, _, _ | .member .., _, _, ha, _ + 1, _, _, _, _ => by simp [adRead] at ha
end

/-- A member of a core lvalue is read as the lvalue is. -/
theorem MChain.lvRead {E : TypeEnv} {e0 e : Expr} {o : Nat} (h : MChain E e0 e o) :
    (∀ rd, (Elab.lvRead rd e0).isSome = true) → ∀ rd, (Elab.lvRead rd e).isSome = true := by
  induction h with
  | one _ => intro h rd; simp only [Elab.lvRead]; exact h _
  | step _ _ ih => intro h rd; exact ih (fun rd => by simp only [Elab.lvRead]; exact h _) rd

/-- A pointer moved over bytes that can be read stays in their object
(§6.5.6p8). -/
theorem loadBytes_ptrAdd {m : Mem} (hm : AddrsOk dm m) {p : Pointer} {n al o j : Nat} {bs : List MemByte}
    (h : m.loadBytes p n al = .ok bs) (hj : o + j < n) :
    m.ptrAdd { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) } (j : Int) 1 =
      .ok { p with addr := (p.addr + (o + j)) % 2 ^ (8 * dm.sizeofPointer) } := by
  unfold Mem.loadBytes at h
  obtain ⟨⟨id, off⟩, hc, -⟩ := mbind_ok.1 h
  unfold Mem.check at hc
  split at hc
  · cases hc
  rename_i id' hp
  split at hc
  · cases hc
  rename_i c ha
  have hb : c.base + c.size ≤ 2 ^ (8 * dm.sizeofPointer) := hm.2 c (List.mem_of_getElem? ha)
  split at hc
  · cases hc
  rename_i h1
  split at hc
  · cases hc
  rename_i h2
  split at hc
  · cases hc
  rename_i h3
  have e1 : (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) = p.addr + o := Nat.mod_eq_of_lt (by omega)
  have e2 : (p.addr + (o + j)) % 2 ^ (8 * dm.sizeofPointer) = p.addr + (o + j) := Nat.mod_eq_of_lt (by omega)
  simp only [Mem.ptrAdd, Mem.objectOf, hp, ha, h1, h2, e1, e2, bind, Except.bind, pure, Except.pure,
    Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by omega), if_neg (by omega)]
  congr 2
  omega

/-- The bytes that hold a bit-field, read from the object and taken from its
bytes (`bfRaw`, `bfRawB`). -/
theorem bfRaw_part {m : Mem} (hm : AddrsOk dm m) {p : Pointer} {n al o bit : Nat} {bs : List MemByte}
    (h : m.loadBytes p n al = .ok bs) (hal : al ≠ 0) : ∀ {j : Nat} {x : Int}, o + (bit / 8 + j) ≤ n →
      bfRawB dm (bs.drop o) bit j = .ok x →
      bfRaw dm m { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) } bit j = .ok x
  | 0, _, _, hx => hx
  | j + 1, x, ho, hx => by
    unfold bfRawB at hx
    obtain ⟨a, ha, hx⟩ := mbind_ok.1 hx
    obtain ⟨b, hb, hx⟩ := mbind_ok.1 hx
    unfold bfRaw
    refine mbind_ok.2 ⟨a, bfRaw_part hm h hal (by omega) ha, ?_⟩
    refine mbind_ok.2 ⟨_, loadBytes_ptrAdd hm h (by omega), ?_⟩
    refine mbind_ok.2 ⟨b, ?_, hx⟩
    unfold readInt
    have := loadBytes_part (a := 1) (s := 1) (o := o + (bit / 8 + j)) hm h (by omega) (by decide) hal
      (Nat.mod_one _) (Nat.mod_one _)
    refine mbind_ok.2 ⟨_, this, ?_⟩
    rwa [List.drop_drop] at hb

/-- **A bit-field of a value.** What the elaborator gives for the bit-field `b`
of the structure or union value of `ce` (`Elab.lvRead`) has the value that the
surface semantics takes from the bytes of the value (§6.5.2.3p3, `bitVal`). -/
theorem QR.valBit (hs : PSane dm) (hc : ctx.dm = dm) (hte : TExt σ.tags ctx.tenv)
    {k : CompositeKind} {tag rn : String} {n al : Nat} {ce a a' : Expr} {tr : CType}
    {r : Mem → Except Err (SV × Mem × BFoot)} {b : BitF}
    (h : QR dm ctx env ce (.composite k tag) r)
    (ha : valAddr k tag ce = some a')
    (hx : lvRead (fun lv => (bitRV dm lv b).e) (.member (.deref a') k tag rn) = some a)
    (hsz : sizeAlign dm σ.tags (.composite k tag) = some (n, al)) (hal : al ≠ 0)
    (hrn : memberOffset? σ.tags k tag rn = some (b.off, tr)) (hk : bfType b.kind = true)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind) (hsw : b.bit % 8 + b.width ≤ dm.width .uint)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    (hn : b.off + (b.bit / 8 + bfCount b.bit b.width) ≤ n) :
    QR dm ctx env a (.int (bitKind dm b.kind b.width)) (qmap r fun _ v => bitVal dm b v) := by
  classical
  have hsz' : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, al) := by
    rw [hc]; exact sizeAlign_ext hte _ hsz
  intro m hm w m' fp hv
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ hr
  cases v with
  | int _ | byte _ _ | ptr _ | flt _ _ => cases hf
  | agg bs =>
  obtain ⟨g0, p, bs', hg0, hb, hv'⟩ := valAddr_eval hsz' ha (hN N (Nat.le_refl _))
  simp only [toVal, Value.agg.injEq] at hv'
  subst hv'
  -- the bytes of the member that holds the bit-field, in this memory
  let q : Pointer := { p with addr := (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  have hg1 : evalLv ctx env (g0 + 2) (.member (.deref a') k tag rn) m = .ok (q, m') := by
    rw [evalLv]
    refine stepM_ok.2 ⟨p, m', ?_, ?_⟩
    · rw [evalLv]
      exact stepM_ok.2 ⟨.ptr p, m', hg0, rfl⟩
    · rw [act_ok]
      unfold memberPtr
      rw [memberOffset_ext hte hrn]
      simp only [q, hc]
      rfl
  obtain ⟨lv, ⟨g1, hg1⟩, hrd⟩ := lvRead_eval hx hg1
  let r0 : Mem → Except UB SV := fun m1 => if m1 = m' then .ok (.ptr q) else .error .invalidDeref
  have hl : LEv dm ctx env lv r0 := by
    refine ⟨g1, fun f hf m1 _ v1 h1 => ?_⟩
    simp only [r0] at h1
    split at h1
    · rename_i e
      subst e
      cases h1
      exact ⟨q, rfl, evalLv_le hf hg1⟩
    · cases h1
  obtain ⟨N1, hN1⟩ := REv.bitRead hs hc hl hk hw0 hwk hsw hj
  simp only [bitVal, bfVal] at hv
  obtain ⟨y, hy, rfl⟩ : ∃ y, (do let x ← bfRawB dm (bs.drop b.off) b.bit (bfCount b.bit b.width)
                                 pure (bfValue dm b.kind b.width (x / 2 ^ (b.bit % 8) % 2 ^ b.width))) = .ok y ∧
      SV.int y = w := by
    generalize hz : (do let x ← bfRawB dm (bs.drop b.off) b.bit (bfCount b.bit b.width)
                        pure (bfValue dm b.kind b.width (x / 2 ^ (b.bit % 8) % 2 ^ b.width))) = z at hv
    cases z with
    | error _ => cases hv
    | ok y => exact ⟨y, rfl, by simpa [Except.map] using hv⟩
  obtain ⟨x, hx, hy⟩ := mbind_ok.1 hy
  cases hy
  have hbr := bfRaw_part hm'.2.2.2 hb hal hn hx
  obtain ⟨hfit, he⟩ := hN1 N1 (Nat.le_refl _) m' hm' (.int (bfValue dm b.kind b.width (x / 2 ^ (b.bit % 8) % 2 ^ b.width)))
    (by simp only [r0, ↓reduceIte, Except.bind, SV.toPtr_ptr, q, hbr, Except.map])
  obtain ⟨g', hg'⟩ := hrd he
  exact ⟨hfit, hm', g', fun f hf => evalRv_le hf hg'⟩

/-- The value of an assignment is not that of a call. -/
theorem asgE_aggE : ∀ (e : Ast.Expr), asgE e = true → aggE e = true
  | .paren e, h => asgE_aggE e h
  | .cond _ a b, h => by
    simp only [asgE, Bool.and_eq_true] at h
    simp only [aggE, asgE_aggE a h.1, asgE_aggE b h.2, Bool.and_self]
  | .comma _ b, h => asgE_aggE b h
  | .assign _ _ _, h => h
  | .member _ false _, _ => rfl
  | .ident _, h | .const _, h | .string _, h | .unary .., h | .binary .., h
  | .index .., h | .postfix .., h | .prefix .., h | .cast .., h | .sizeofE _, h
  | .sizeofT _, h | .alignofT _, h | .generic .., h | .trailing .., h
  | .compound .., h | .member _ true _, h | .call .., h => by cases h

/-- **Reading a bit-field of a value** (§6.5.2.3p3): the elaborator reads it from
the object that the value is assigned to (`Elab.valMember`). -/
theorem elab_valBit (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {e : Ast.Expr} {f : String} {s s1 : Elab.St} {v : EV} {ce : Cl} {b : BitF}
    (ha : PAgrees dm σ s ctx env) (hq : qty dm σ e = some ce) (hrm : rvMem dm σ e (some ce) f = none)
    (hrb : rvBit dm σ e (some ce) f = some b) (he : elabExpr (n + 1) (.member e false f) s = .ok (v, s1)) :
    QRes dm σ ctx env (.member e false f) s v s1 (.rv (.int (bfKind dm b.kind b.width))) := by
  obtain ⟨k, tag, n1, al, hce, hbf, hsz, hag, hn, hal⟩ := rvBit_some _ _ hrb
  cases hce
  obtain ⟨bf, -, -, -, -, -, -, -, -, hk, hw0, hwk, hsw, hj⟩ := bfOf_some hbf
  have hkind := bitKind_bfKind hs.sane hk hw0 hwk
  have hbm0 : bfMem dm σ e false f = none := by simp [bfMem, hq, Cl.base]
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
  rcases ih e n (by omega) ha hq h1 with hR | ⟨-, k', hk', -⟩ | ⟨-, t', hk', -⟩
  rotate_left
  · cases hk'
  · cases hk'
  obtain ⟨k1, f1, l1, nv1, t1, ev1⟩ := hR
  obtain ⟨a, haa⟩ := NVOk.agg nv1 t1 (asgE_aggE e hag)
  have ha1 := ha.keep k1
  dsimp only at he
  simp only [l1, t1, valMember, haa, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, ha1.guard, Bool.false_eq_true, ↓reduceIte] at he
  obtain ⟨⟨_, _⟩, hg, he⟩ := mbind_ok.1 he
  cases hg
  simp only [ha1.guard, Bool.false_eq_true, ↓reduceIte] at he
  obtain ⟨rn, tr, hrn, hsel⟩ := selectMember_bits (v := { e := .deref a, t := .composite k tag, lv := true }) ha1 rfl hbf
  obtain ⟨⟨m0, s2⟩, hsel', he⟩ := mbind_ok.1 he
  rw [hsel] at hsel'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsel'
  obtain ⟨rfl, rfl⟩ := hsel'
  obtain ⟨a', haa', hx⟩ := NVOk.asg nv1 t1 hag
  rw [haa] at haa'
  cases haa'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hx (fun lv => (bitRV dm (.member lv k tag rn) b).e))
  replace hx : lvRead (fun lv => (bitRV dm lv b).e) (.member (.deref a) k tag rn) = some x := by
    simpa only [lvRead] using hx
  have hx' : lvRead (fun lv => bitValue s0.dm (bitWork s0.dm b.bit b.width)
      (bitLoad s0.dm (fun i => elemLv s0.dm (.int .uchar) lv i) b.bit b.width false)
      b.width b.kind) (.member (.deref a) k tag rn) = some x := by rw [ha1.dm]; exact hx
  simp only [bitEV, Bool.or_self, Bool.false_or, Option.bind_some] at he
  obtain ⟨⟨_, _⟩, hg2, he⟩ := mbind_ok.1 he
  cases hg2
  dsimp only at he
  rw [hx'] at he
  simp only [ha1.dm, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨k1, rfl, rfl, NVOk.of rfl rfl, by rw [hkind], ?_⟩
  have h := QR.valBit hs hc ha.ctenv ev1 haa hx hsz hal hrn hk hw0 hwk hsw hj hn
  rw [hkind] at h
  refine h.mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  simpa only [qrun, hbm0, hq, Option.bind_some, Cl.base, Bool.false_eq_true, ↓reduceIte,
    hrm, hrb] using hw

end safecc.Front.Sem
