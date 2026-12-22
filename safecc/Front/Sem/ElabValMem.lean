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
    (hg : ∀ {m : Mem} {p : Pointer} {bs w}, m.loadBytes p n al = .ok bs → g' m (.agg bs) = .ok w →
      g m (.ptr { p with addr := (p.addr + o) % 2 ^ (8 * dm.sizeofPointer) }) = .ok w) :
    QR dm ctx env (.load t ce1) t (qmap r g') := by
  classical
  intro m hm w m' fp hv
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ hr
  cases v with
  | int _ | ptr _ => cases hf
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
  simpa [SV.toPtr] using hg hb hv

/-- A new object lies below `Mem.limit` (`Mem.fits`), so its addresses are
ones a pointer represents where the limit is (`addrsOk`). -/
theorem addrsOk_alloc {m m' : Mem} {kind : AllocKind} {sz al : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (hl : m.limit ≤ 2 ^ (8 * dm.sizeofPointer))
    (hm : addrsOk dm m = true) (h : m.alloc kind sz al ro init = some (m', id)) :
    addrsOk dm m' = true ∧ m'.limit ≤ 2 ^ (8 * dm.sizeofPointer) := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [Mem.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    refine ⟨?_, hl⟩
    simp only [addrsOk, List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq]
    exact ⟨hm, by omega⟩
  · cases h

/-- The bytes of a part of an object (§6.2.6.1p4): those at its offset,
where the part lies in the object and is aligned. Its address is one a
pointer represents (`addrsOk`). -/
theorem loadBytes_part {m : Mem} (hm : addrsOk dm m = true) {p : Pointer} {n al o s a : Nat}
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
  have hb : c.base + c.size ≤ 2 ^ (8 * dm.sizeofPointer) := by
    have := List.all_eq_true.1 hm c (List.mem_of_getElem? ha)
    simpa using this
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
    refine QR.valMemberAt hc h ha hsz' hch (fun h => QR.load_int hs.sane hc h) fun {m p bs w} hb hg => ?_
    unfold aggVal at hg
    split at hg
    · rename_i hok
      cases hst
      have := loadBytes_part hok hb ho hs0 hal hd hoa
      simpa [readInt, this, SV.toPtr, bind, Except.bind] using hg
    · cases hg
  | pointer q u =>
    refine QR.valMemberAt hc h ha hsz' hch (fun h => QR.load_ptr hc h) fun {m p bs w} hb hg => ?_
    unfold aggVal at hg
    split at hg
    · rename_i hok
      cases hst
      have := loadBytes_part hok hb ho hs0 hal hd hoa
      simpa [readPtr, this, SV.toPtr, bind, Except.bind] using hg
    · cases hg
  | composite k0 tag0 =>
    refine QR.valMemberAt hc h ha hsz' hch
      (fun h => QR.load_agg (by rw [hc]; exact sizeAlign_ext hte _ hst) h) fun {m p bs w} hb hg => ?_
    unfold aggVal at hg
    split at hg
    · rename_i hok
      have := loadBytes_part hok hb ho hs0 hal hd hoa
      simpa [szOf, hst, this, SV.toPtr, Functor.map, Except.map] using hg
    · cases hg
  | _ => simp [scalarTy, compTy] at ht

end safecc.Front.Sem
