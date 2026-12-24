-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Kit
import safecc.Front.Fp.Sound
import safecc.Front.Fp.Helpers
import safecc.Front.Fp.Step

/-!
# The halves of a `long double`

`mk128`, `lo128` and `hi128` make the structure that holds a `long double`
from two words and take it apart. They access its bytes through a pointer
to `unsigned long long` (§6.5.3.2p4, §6.5.6p8), which the conditions of
`safecc.Front.Fp.Vc` do not have; so what they do is proved here in the
interpreter directly. The other functions for `long double` reach the
halves only through these three.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

variable {ctx : Ctx Stmt}

/-- The structure of two words. -/
def mkS : PFn where
  ty := .function ldTy [.int .ullong, .int .ullong] false
  pre | [.u64 lo, .u64 hi] => lo < 2 ^ 64 ∧ hi < 2 ^ 64 | _ => False
  val | [.u64 lo, .u64 hi] => .agg lo hi | _ => .i32 0

def loS : PFn where
  ty := .function (.int .ullong) [ldTy] false
  pre | [.agg lo hi] => lo < 2 ^ 64 ∧ hi < 2 ^ 64 | _ => False
  val | [.agg lo _] => .u64 lo | _ => .i32 0

def hiS : PFn where
  ty := .function (.int .ullong) [ldTy] false
  pre | [.agg lo hi] => lo < 2 ^ 64 ∧ hi < 2 ^ 64 | _ => False
  val | [.agg _ hi] => .u64 hi | _ => .i32 0

/-- The pointer to the half `h` of the object at `p`. -/
def halfAt (p : Pointer) (h : Nat) : Pointer := { p with addr := p.addr + 8 * h }

theorem halfAt_zero (p : Pointer) : halfAt p 0 = p := rfl

/-- An evaluation that gives the value `v` and leaves the memory. -/
def Gives {α : Type} (c : Nat → M α) (m : Mem) (v : α) : Prop :=
  Run c m fun r m' => r = v ∧ m' = m

theorem Gives.andThen {α β : Type} {c : Nat → M α} {x : α → Act β} {m : Mem} {v : α} {b : β}
    (h : Gives c m v) (hx : x v m = .ok (b, m)) : Gives (fun f => c f >>= fun a => act (x a)) m b := by
  refine Run.andThen h ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨b, _, hx, rfl, rfl⟩

section

variable {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell} {env : Env}

/-- The object of a cell of the structure: its allocation. -/
theorem Rep.ldAt (h : Rep ctx m0 fr ρ H m) {i : Nat} {v : Option V} (hc : H[i]? = some ⟨ldTy, v⟩) :
    ∃ (p : Pointer) (id : Nat) (a : Allocation), ρ.getD i .null = p ∧ ρ[i]? = some p ∧
      p.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base = p.addr ∧ a.live = true ∧
      a.kind = .object ∧ a.readOnly = false ∧ a.size = 16 ∧ p.addr % 16 = 0 ∧ a.bytes.length = 16 ∧
      ∀ w, v = some w → a.bytes = enc ctx.dm ρ w := by
  obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.cells i _ hc
  obtain ⟨s, e1, e2, e2', e3, e4, e5, e6⟩ := h7.size
  obtain rfl := e6 rfl
  exact ⟨p, id, a, by rw [List.getD_eq_getElem?_getD, h1]; rfl, h1, h2, h4, h5, h7.live, h7.kind, h7.rw,
    e3, h5 ▸ e4, e5, fun w hw => (h7.val w hw).2.2⟩

theorem check_half {p : Pointer} {id : Nat} {a : Allocation} {h : Nat} (hh : h < 2)
    (hp : p.prov = .alloc id) (ha : m.allocs[id]? = some a) (hb : a.base = p.addr) (hl : a.live = true)
    (hk : a.kind = .object) (hs : a.size = 16) (hal : p.addr % 16 = 0) :
    m.check (halfAt p h) 8 8 = .ok (id, 8 * h) := by
  unfold Mem.check halfAt
  simp only [hp, ha, hl, hk]
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2; omega

theorem ullong_size (hd : DmOk ctx.dm) : sizeAlign ctx.dm ctx.tenv (.int .ullong) = some (8, 8) := by
  simp [sizeAlign, DataModel.sizeOf, hd.llong]

/-- The word in the half of an object is read as an `unsigned long long`. -/
theorem load_half (hd : DmOk ctx.dm) {p : Pointer} {id : Nat} {a : Allocation} {h x : Nat} (hh : h < 2)
    (hp : p.prov = .alloc id) (ha : m.allocs[id]? = some a) (hb : a.base = p.addr) (hl : a.live = true)
    (hk : a.kind = .object) (hs : a.size = 16) (hal : p.addr % 16 = 0) (hx : x < 2 ^ 64)
    (hby : (a.bytes.drop (8 * h)).take 8 = Mem.encodeInt 8 x) :
    loadVal ctx (.int .ullong) (halfAt p h) m = .ok (.int .ullong x, m) := by
  have w := widths hd
  have hd' := decodeInt_enc (dm := ctx.dm) (k := .ullong) (by decide) (by rw [w.2.2.2]; decide)
    ((inRange_ullong hd x).2 (natR hx))
  simp only [DataModel.sizeOf, hd.llong] at hd'
  have e : m.loadBytes (halfAt p h) 8 8 = .ok (Mem.encodeInt 8 x) := by
    unfold Mem.loadBytes
    simp only [bind, Except.bind, check_half hh hp ha hb hl hk hs hal, ha, hby]
  unfold Interp.loadVal
  simp only [bind, StateT.bind, Except.bind, Interp.sizeAlignOf, ullong_size hd, pure, StateT.pure,
    Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, e,
    Compiler.Kit.decodeIntVal_num (k := .ullong) rfl, hd', Functor.map, Except.map]

theorem half_ptrAdd {p : Pointer} {id : Nat} {a : Allocation} {h : Nat} (hh : h < 2)
    (hp : p.prov = .alloc id) (ha : m.allocs[id]? = some a) (hb : a.base = p.addr) (hl : a.live = true)
    (hk : a.kind = .object) (hs : a.size = 16) : m.ptrAdd p (h : Nat) 8 = .ok (halfAt p h) := by
  unfold Mem.ptrAdd Mem.objectOf
  simp only [hp, ha, hl, hk, bind, Except.bind, pure, Except.pure]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : ((p.addr : Int) + (h : Nat) * (8 : Nat)).toNat = p.addr + 8 * h := by omega
  rw [this]; simp [halfAt, hp]

/-- A name designates its object. -/
theorem gives_var {x : Ident} {p : Pointer} (h : env.lookup x = some p) :
    Gives (fun f => evalLv ctx env f (.var x)) m p :=
  Run.succ (d := fun _ => act (lookupVar ctx env x)) (fun f => by rw [evalLv])
    (Run.act (by simp only [lookupVar, h]; rfl) ⟨rfl, rfl⟩)

theorem gives_load {t : CType} {e : Expr} {p : Pointer} {v : Value}
    (h : Gives (fun f => evalLv ctx env f e) m p) (hl : loadVal ctx t p m = .ok (v, m)) :
    Gives (fun f => evalRv ctx env f (.load t e)) m v :=
  Run.succ (d := fun f => evalLv ctx env f e >>= fun p => act (loadVal ctx t p))
    (fun f => by rw [evalRv]) (h.andThen hl)

theorem gives_deref {e : Expr} {p : Pointer} (h : Gives (fun f => evalRv ctx env f e) m (.ptr p)) :
    Gives (fun f => evalLv ctx env f (.deref e)) m p :=
  Run.succ (d := fun f => evalRv ctx env f e >>= fun v => act (asPtr v))
    (fun f => by rw [evalLv]) (h.andThen (x := asPtr) rfl)

/-- `(unsigned long long *)&x` for an object of the structure (§6.3.2.3p7:
it is aligned for the type). -/
theorem gives_cast (hd : DmOk ctx.dm) {x : Ident} {p : Pointer} {s : CType} (h : env.lookup x = some p)
    (hal : p.addr % 16 = 0) :
    Gives (fun f => evalRv ctx env f (.cast s (.pointer {} (.int .ullong)) (.addrOf (.var x)))) m (.ptr p) := by
  refine Run.succ (d := fun f => evalRv ctx env f (.addrOf (.var x)) >>= fun v =>
    act (castVal ctx (.pointer {} (.int .ullong)) v)) (fun f => by rw [evalRv]) ?_
  refine Gives.andThen (v := .ptr p) ?_ ?_
  · refine Run.succ (d := fun f => evalLv ctx env f (.var x) >>= fun p => pure (.ptr p))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (gives_var h) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact Run.pure ⟨rfl, rfl⟩
  · simp only [castVal, ullong_size hd]
    rw [ite_eq_right (by omega)]; rfl

theorem gives_const (hd : DmOk ctx.dm) {h : Nat} (hh : h < 2) :
    Gives (fun f => evalRv ctx env f (.intConst .int h)) m (.int .int h) :=
  Run.succ (d := fun _ => act (constVal ctx .int h)) (fun f => by rw [evalRv])
    (Run.act (by simp only [constVal, (inRange_int hd (h : Int)).2 (by unfold inI32; omega)]; rfl) ⟨rfl, rfl⟩)

theorem gives_add (hd : DmOk ctx.dm) {e : Expr} {p q : Pointer} {h : Nat} (hh : h < 2)
    (he : Gives (fun f => evalRv ctx env f e) m (.ptr p)) (ha : m.ptrAdd p (h : Nat) 8 = .ok q) :
    Gives (fun f => evalRv ctx env f (.ptrAdd (.int .ullong) e (.intConst .int h))) m (.ptr q) := by
  refine Run.succ (d := fun f => evalRv ctx env f e >>= fun v1 => act (asPtr v1) >>= fun p =>
    evalRv ctx env f (.intConst .int h) >>= fun v2 => act (ptrAddVal ctx (.int .ullong) p v2))
    (fun f => by rw [evalRv]) ?_
  refine Run.bind he ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Run.bind (Run.act (P := fun x m' => x = p ∧ m' = _) rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Gives.andThen (gives_const hd hh) ?_
  simp only [ptrAddVal, asInt, bind, StateT.bind, Except.bind, Interp.sizeAlignOf, ullong_size hd, pure,
    StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, ha]

end

/-! ## Statements -/

theorem run_exec {env : Env} {s : Stmt} {d : Nat → M Outcome} {m : Mem} {P : Outcome → Mem → Prop}
    (h : ∀ f, execStmt ctx env (f + 1) s none = d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env f s (some (.named l)) else pure o
      | o => pure o) (hd : Run d m P) (hg : ∀ o m', P o m' → ∀ l, o ≠ .goto l) :
    Run (fun f => execStmt ctx env f s none) m P := by
  refine Run.succ (d := fun f => d f >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env f s (some (.named l)) else pure o
      | o => pure o) h ?_
  refine Run.bind hd ?_
  intro o m' hp
  cases o <;> first | exact Run.pure hp | exact absurd rfl (hg _ _ hp _)

theorem run_return {env : Env} {e : Expr} {v : Value} {m : Mem}
    (h : Gives (fun f => evalRv ctx env f e) m v) :
    Gives (fun f => execStmt ctx env f (.return (some e)) none) m (.ret (some v)) := by
  refine run_exec (d := fun f => evalRv ctx env f e >>= fun v => pure (.ret (some v)))
    (fun f => by rw [execStmt.eq_def]; rfl) ?_ (by rintro _ _ ⟨rfl, -⟩ l h; cases h)
  refine Run.bind h ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact Run.pure ⟨rfl, rfl⟩

theorem run_block0 {env : Env} {b : Stmt} {o : Outcome} {m : Mem} (ho : ∀ l, o ≠ .goto l)
    (h : Gives (fun f => execStmt ctx env f b none) m o) :
    Gives (fun f => execStmt ctx env f (.block [] b) none) m o := by
  refine run_exec (d := fun f => act (allocObjects ctx env []) >>= fun r =>
      execStmt ctx r.1 f b none >>= fun o => act (killAll r.2) >>= fun _ => pure o)
    (fun f => by rw [execStmt.eq_def]; rfl) ?_ (by rintro _ _ ⟨rfl, -⟩; exact ho)
  refine Run.bind (Run.act (P := fun r m' => r = (env, []) ∧ m' = m) rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Run.bind h ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Run.bind (Run.act (P := fun _ m' => m' = _) (x := killAll []) (a := ()) rfl rfl) ?_
  rintro _ _ rfl
  exact Run.pure ⟨rfl, rfl⟩

/-! ## `lo128` and `hi128` -/

theorem half_calls (hd : DmOk ctx.dm) (hl : LdOk ctx) {g : Ident} {fd : FunDef} (hlk : Linked ctx g fd)
    {s : PFn} {h : Nat} (hh : h < 2) {e : Expr} (hty : s.ty = fd.type) (hret : fd.ret = .int .ullong)
    (hps : fd.params = [("a", ldTy)]) (hb : fd.body = .block [] (.return (some (.load (.int .ullong) (.deref e)))))
    (hpre : ∀ args, s.pre args → ∃ lo hi, args = [.agg lo hi] ∧ lo < 2 ^ 64 ∧ hi < 2 ^ 64 ∧
      s.val args = .u64 (if h = 0 then lo else hi))
    (he : ∀ (env : Env) (m : Mem) (p : Pointer) (id : Nat) (a : Allocation), env.lookup "a" = some p →
      p.addr % 16 = 0 → p.prov = .alloc id → m.allocs[id]? = some a → a.base = p.addr → a.live = true →
      a.kind = .object → a.size = 16 → Gives (fun f => evalRv ctx env f e) m (.ptr (halfAt p h))) :
    CallsP ctx g s := by
  obtain ⟨p, id, h1, h2, h3⟩ := hlk.ptr
  refine calls_frame h1 (fun args ha => ?_) fun m hm args ha hg => ?_
  · obtain ⟨lo, hi, rfl, -, -, hv⟩ := hpre args ha
    exact ⟨by simp [V.flat], by rw [hv]; trivial⟩
  obtain ⟨lo, hi, rfl, hlo, hhi, hv⟩ := hpre args ha
  rw [hty, hv]
  refine call_run (F := {}) ⟨by simp, by simp⟩ hd h1 h2 h3 (by rw [hps]; decide)
    (by rw [hps]; simpa using ⟨16, hl, by decide, by decide, fun _ => rfl⟩) (Rep.start hm)
    (e := .ret (.u64 (if h = 0 then lo else hi))) (by rw [hps]; exact ⟨trivial, trivial⟩)
    ⟨trivial, by rw [hret]; trivial, .inl ⟨rfl, by rw [hret]; decide⟩⟩ (fun env ρ' fr' m' hE hm' => ?_) hg
  rw [hps] at hE hm' ⊢
  simp only [cells, List.nil_append] at hm'
  have hc : ([⟨ldTy, some (.agg lo hi)⟩] : List Cell)[0]? = some ⟨ldTy, some (.agg lo hi)⟩ := rfl
  obtain ⟨q, qid, a, q1, q2, q3, q4, q5, q6, q7, -, q9, q10, q11, q12⟩ := hm'.ldAt hc
  obtain ⟨q', hq', hq2⟩ := hE "a" 0 rfl
  simp only [List.length_nil, Nat.zero_add, q2, Option.some.injEq] at hq2
  subst hq2
  have hby := q12 _ rfl
  have hlen := encodeInt_length 8 (lo : Int)
  have hval : (a.bytes.drop (8 * h)).take 8 = Mem.encodeInt 8 ((if h = 0 then lo else hi : Nat) : Int) := by
    rw [hby]
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl | rfl
    · simp only [enc, Nat.mul_zero, List.drop_zero, ite_true]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · simp only [enc, Nat.mul_one, Nat.one_ne_zero, ite_false]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
        List.take_of_length_le (by rw [encodeInt_length]; omega)]
  rw [hb]
  refine Run.mono (run_block0 (by intro l h; cases h) (run_return (gives_load
    (gives_deref (he env m' q qid a hq' q10 q3 q4 q5 q6 q7 q9))
    (load_half hd hh q3 q4 q5 q6 q7 q9 q10 (by split <;> assumption) hval)))) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨.ret (.u64 (if h = 0 then lo else hi)), _, rfl, ?_, rfl, rfl, hm', rfl, rfl⟩
  intro v hv
  cases hv
  exact ⟨trivial, by show _ < _; split <;> assumption⟩

theorem lo_calls (hd : DmOk ctx.dm) (hl : LdOk ctx) (h : Linked ctx "__safecc_fp_lo128" Core.lo128) :
    CallsP ctx "__safecc_fp_lo128" loS := by
  refine half_calls hd hl h (h := 0) (by decide) rfl rfl rfl rfl (fun args ha => ?_)
    fun env m p id a h1 h2 _ _ _ _ _ _ => gives_cast hd h1 h2
  unfold loS at ha ⊢
  simp only at ha
  split at ha
  · exact ⟨_, _, rfl, ha.1, ha.2, rfl⟩
  · exact ha.elim

theorem hi_calls (hd : DmOk ctx.dm) (hl : LdOk ctx) (h : Linked ctx "__safecc_fp_hi128" Core.hi128) :
    CallsP ctx "__safecc_fp_hi128" hiS := by
  refine half_calls hd hl h (h := 1) (by decide) rfl rfl rfl rfl (fun args ha => ?_)
    fun env m p id a h1 h2 h3 h4 h5 h6 h7 h8 => gives_add (h := 1) hd (by decide) (gives_cast hd h1 h2)
      (half_ptrAdd (by decide) h3 h4 h5 h6 h7 h8)
  unfold hiS at ha ⊢
  simp only at ha
  split at ha
  · exact ⟨_, _, rfl, ha.1, ha.2, rfl⟩
  · exact ha.elim

/-! ## `mk128` -/

section

variable {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell} {env : Env}

/-- A word is stored in a half of an object of the structure; the other
half stays. -/
theorem store_half (hd : DmOk ctx.dm) (hm : Rep ctx m0 fr ρ H m) {i : Nat}
    (hc : H[i]? = some ⟨ldTy, none⟩) {p : Pointer} (hp : ρ[i]? = some p) {id : Nat} {a : Allocation}
    (hid : p.prov = .alloc id) (ha : m.allocs[id]? = some a) {h x : Nat} (hh : h < 2) (hx : x < 2 ^ 64) :
    ∃ m', assignVal ctx (.int .ullong) (halfAt p h) (.int .ullong x) m = .ok (.int .ullong x, m') ∧
      Rep ctx m0 fr ρ H m' ∧
      m'.allocs[id]? = some { a with bytes := Mem.writeAt a.bytes (8 * h) (Mem.encodeInt 8 x) } := by
  obtain ⟨q, qid, b, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, -⟩ := hm.ldAt hc
  rw [hp] at q2; cases q2
  rw [hid] at q3; cases q3
  rw [ha] at q4; cases q4
  have hlen := encodeInt_length 8 (x : Int)
  have hwl : (Mem.writeAt a.bytes (8 * h) (Mem.encodeInt 8 x)).length = 16 := by
    rw [Mem.writeAt_length _ _ _ (by omega)]; exact q11
  have hs : sizeAlign ctx.dm ctx.tenv ldTy = some (16, 16) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hca⟩ := hm.cells i _ hc
    obtain ⟨s, e1, -, -, -, -, -, e6⟩ := hca.size
    obtain rfl := e6 rfl
    exact e1
  -- storing the word is storing all the bytes
  obtain ⟨m', g1, g2⟩ := hm.storeBytes (c' := ⟨ldTy, none⟩) hc rfl hs hwl (fun v hv => by cases hv)
  rw [q1] at g1
  have hck : m.check p (Mem.writeAt a.bytes (8 * h) (Mem.encodeInt 8 x)).length 16 = .ok (id, 0) := by
    unfold Mem.check
    simp only [hid, ha, q6, q7, hwl]
    rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [q5]
  have hm' : m' = Mem.mk (m.allocs.set id
      ({ a with bytes := Mem.writeAt a.bytes (8 * h) (Mem.encodeInt 8 x) } : Allocation))
      m.limit m.events m.place m.frames m.floor := by
    unfold Mem.storeBytes at g1
    simp only [bind, Except.bind, hck, ha, q8, Bool.false_eq_true, ite_false, Except.ok.injEq] at g1
    rw [← g1]
    congr 3
    · exact q8.symm
    · generalize Mem.writeAt a.bytes (8 * h) (Mem.encodeInt 8 x) = bs at *
      simp [Mem.writeAt, hwl, q11]
  have hst : m.storeBytes (halfAt p h) (Mem.encodeInt 8 x) 8 = .ok m' := by
    unfold Mem.storeBytes
    simp only [bind, Except.bind, hlen, check_half hh hid ha q5 q6 q7 q9 q10, ha, q8, Bool.false_eq_true,
      ite_false]
    rw [hm', q8]
  have hget : m'.allocs[id]? = some { a with bytes := Mem.writeAt a.bytes (8 * h) (Mem.encodeInt 8 x) } := by
    rw [hm']; simp [(List.getElem?_eq_some_iff.1 ha).1]
  have hset : H.set i ⟨ldTy, none⟩ = H := by
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hc
    rw [← he]; exact List.set_getElem_self hl
  rw [hset] at g2
  refine ⟨m', ?_, g2, hget⟩
  have hl := load_half (m := m') hd hh hid hget q5 q6 q7 q9 q10 hx (by
    have := Mem.readAt_writeAt a.bytes (Mem.encodeInt 8 x) (8 * h) (by omega)
    rw [hlen] at this; exact this)
  unfold assignVal Interp.storeVal
  simp only [bind, StateT.bind, Except.bind, Interp.sizeAlignOf, ullong_size hd, pure, StateT.pure,
    Except.pure, conv_ullong hd hx, get, getThe, MonadStateOf.get, StateT.get, liftUB, hst, set,
    StateT.set, MonadStateOf.set, hl]

theorem run_assign {t : CType} {l r : Expr} {p : Pointer} {v w : Value} {m' : Mem}
    (hl : Gives (fun f => evalLv ctx env f l) m p) (hr : Gives (fun f => evalRv ctx env f r) m v)
    (ha : assignVal ctx t p v m = .ok (w, m')) :
    Run (fun f => execStmt ctx env f (.expr (.assign t l r)) none) m fun o m1 => o = .normal ∧ m1 = m' := by
  refine run_exec (d := fun f => evalRv ctx env f (.assign t l r) >>= fun _ => pure .normal)
    (fun f => by rw [execStmt.eq_def]; rfl) ?_ (by rintro _ _ ⟨rfl, -⟩ l h; cases h)
  refine Run.bind (P := fun _ m1 => m1 = m') ?_ (by rintro _ _ rfl; exact Run.pure ⟨rfl, rfl⟩)
  refine Run.succ (d := fun f => evalLv ctx env f l >>= fun p => evalRv ctx env f r >>= fun v =>
    act (assignVal ctx t p v)) (fun f => by rw [evalRv]) ?_
  refine Run.bind hl ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Run.andThen hr ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨w, m', ha, rfl⟩

theorem run_seq {a b : Stmt} {P : Mem → Prop} {Q : Outcome → Mem → Prop}
    (ha : Run (fun f => execStmt ctx env f a none) m fun o m' => o = .normal ∧ P m')
    (hb : ∀ m', P m' → Run (fun f => execStmt ctx env f b none) m' Q) (hQ : ∀ o m', Q o m' → ∀ l, o ≠ .goto l) :
    Run (fun f => execStmt ctx env f (.seq a b) none) m Q := by
  refine run_exec (d := fun f => execStmt ctx env f a none >>= fun o =>
      match o with
      | .normal => execStmt ctx env f b none
      | o => pure o) (fun f => by rw [execStmt.eq_def]; rfl) ?_ hQ
  refine Run.bind ha ?_
  rintro _ m' ⟨rfl, hp⟩
  exact hb m' hp

end

theorem mk_calls (hd : DmOk ctx.dm) (hl : LdOk ctx) (hlk : Linked ctx "__safecc_fp_mk128" Core.mk128) :
    CallsP ctx "__safecc_fp_mk128" mkS := by
  obtain ⟨p, id, h1, h2, h3⟩ := hlk.ptr
  have hpre : ∀ args, mkS.pre args → ∃ lo hi, args = [.u64 lo, .u64 hi] ∧ lo < 2 ^ 64 ∧ hi < 2 ^ 64 ∧
      mkS.val args = .agg lo hi := by
    intro args ha
    unfold mkS at ha ⊢
    simp only at ha
    split at ha
    · exact ⟨_, _, rfl, ha.1, ha.2, rfl⟩
    · exact ha.elim
  refine calls_frame h1 (fun args ha => ?_) fun m hm args ha hg => ?_
  · obtain ⟨lo, hi, rfl, -, -, hv⟩ := hpre args ha
    exact ⟨by simp [V.flat], by rw [hv]; trivial⟩
  obtain ⟨lo, hi, rfl, hlo, hhi, hv⟩ := hpre args ha
  rw [hv]
  have hF : FnsOk ctx {} := ⟨by simp, by simp⟩
  refine call_run hF hd h1 h2 h3 (fd := Core.mk128) (by decide)
    (by
      intro d hd'
      have : d.2 = .int .ullong := by
        simp only [Core.mk128, List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl <;> rfl
      rw [this]; exact okTy_size hd rfl) (Rep.start hm)
    (e := .ret (.agg lo hi)) ⟨trivial, trivial, trivial⟩
    ⟨trivial, trivial, .inl ⟨rfl, by decide⟩⟩ (fun env ρ' fr' m' hE hm' => ?_) hg
  unfold Core.mk128
  refine run_stmt (d := fun f => act (allocObjects ctx env _) >>= fun r =>
      execStmt ctx r.1 f _ none >>= fun o => act (killAll r.2) >>= fun _ => pure o)
      (fun f => by rw [execStmt.eq_def]; rfl) ?_
  have hsz : ∀ d ∈ [("r", ldTy), ("p", CType.pointer {} (.int .ullong))], Sized ctx d.2 := by
    intro d hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl
    · exact ⟨16, hl, by decide, by decide, fun _ => rfl⟩
    · exact okTy_size hd rfl
  rcases allocs_sound (nO := 0) [("r", ldTy), ("p", CType.pointer {} (.int .ullong))] env []
      (binds 0 [("lo", .int .ullong), ("hi", .int .ullong)] []) 2 ρ' _ m' hm' hsz hE rfl with
    h' | ⟨env', ids, ps, m1, g1, g2, g3, g4, g5⟩
  · exact Run.bind (P := fun _ _ => False) (Run.actOom h') (fun _ _ hf => hf.elim)
  refine Run.bind (Run.act (P := fun r m' => r = (env', ids) ∧ m' = m1)
    (by rw [← List.append_nil ids]; exact g1) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.nil_append, List.map_cons, List.map_nil] at g2
  obtain ⟨plo, l1, l1'⟩ := g3 "lo" 0 rfl
  obtain ⟨phi, l2, l2'⟩ := g3 "hi" 1 rfl
  obtain ⟨pr, l3, l3'⟩ := g3 "r" 2 rfl
  obtain ⟨pp, l4, l4'⟩ := g3 "p" 3 rfl
  simp only [Nat.zero_add] at l1' l2' l3' l4'
  generalize hρ2 : ρ' ++ ps = ρ2 at *
  have gd : ∀ {i q}, ρ2[i]? = some q → ρ2.getD i .null = q := fun h => by
    rw [List.getD_eq_getElem?_getD, h]; rfl
  have rd : ∀ {H : List Cell} {m2 : Mem} (hm2 : Rep ctx m fr' ρ2 H m2) {x : Ident} {i : Nat} {q : Pointer}
      {t : CType} {v : V}, env'.lookup x = some q → ρ2[i]? = some q → H[i]? = some ⟨t, some v⟩ →
      Gives (fun f => evalRv ctx env' f (.load t (.var x))) m2 (conc ρ2 v) := by
    intro H m2 hm2 x i q t v hx hq hc
    have := (hm2.loadVal hd hc).1
    rw [gd hq] at this
    exact gives_load (gives_var hx) this
  have post : ∀ {m2 : Mem} {bs : List MemByte} {pv : Option V},
      Rep ctx m fr' ρ2 [⟨.int .ullong, some (.u64 lo)⟩, ⟨.int .ullong, some (.u64 hi)⟩, ⟨ldTy, none⟩,
        ⟨.pointer {} (.int .ullong), pv⟩] m2 → bs = Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi →
      Run (fun f => act (killAll ids) >>= fun _ => pure (Outcome.ret (some (.agg bs)))) m2
        (PostS ctx m fr' ρ' ⟨[], cells Core.mk128.params [.u64 lo, .u64 hi]⟩
          fun o S => o = .ret (.agg lo hi) ∧ S.O = []) := by
    intro m2 bs pv hm2 hbs
    refine Run.bind (Run.act (P := fun _ m' => m' = ids.foldl Mem.kill m2)
      (x := killAll ids) (a := ()) rfl rfl) ?_
    rintro _ _ rfl
    refine Run.pure ⟨.ret (.agg lo hi), ⟨[], [⟨.int .ullong, some (.u64 lo)⟩, ⟨.int .ullong, some (.u64 hi)⟩]⟩,
      ?_, ?_, rfl, rfl, ?_, rfl, rfl⟩
    · rw [hbs]; rfl
    · intro v hv; cases hv; exact ⟨trivial, hlo, hhi⟩
    · subst hρ2
      exact kills_sound ids ps [⟨ldTy, none⟩, ⟨.pointer {} (.int .ullong), pv⟩] m2 hm2 g4 g5
  -- the statements
  refine Run.bind (P := fun o m2 => ∃ bs pv, o = .ret (some (.agg bs)) ∧
    Rep ctx m fr' ρ2 [⟨.int .ullong, some (.u64 lo)⟩, ⟨.int .ullong, some (.u64 hi)⟩, ⟨ldTy, none⟩,
      ⟨.pointer {} (.int .ullong), pv⟩] m2 ∧ bs = Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi) ?_
    (by rintro _ m2 ⟨bs, pv, rfl, h1, h2⟩; exact post h1 h2)
  have hng : ∀ (o : Outcome) (m2 : Mem), (∃ bs pv, o = .ret (some (.agg bs)) ∧
    Rep ctx m fr' ρ2 [⟨.int .ullong, some (.u64 lo)⟩, ⟨.int .ullong, some (.u64 hi)⟩, ⟨ldTy, none⟩,
      ⟨.pointer {} (.int .ullong), pv⟩] m2 ∧ bs = Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi) →
      ∀ l, o ≠ .goto l := by
    rintro _ _ ⟨_, _, rfl, -⟩ l h; cases h
  refine run_seq (P := fun m2 => Rep ctx m fr' ρ2 [⟨.int .ullong, some (.u64 lo)⟩,
    ⟨.int .ullong, some (.u64 hi)⟩, ⟨ldTy, none⟩, ⟨.pointer {} (.int .ullong), none⟩] m2) ?_ ?_ hng
  · have := wp_sound hF hd (.uninit "r" ldTy) (S := ⟨[], [⟨.int .ullong, some (.u64 lo)⟩,
      ⟨.int .ullong, some (.u64 hi)⟩, ⟨ldTy, none⟩, ⟨.pointer {} (.int .ullong), none⟩]⟩)
      (Q := fun o S => o = .norm ∧ S = ⟨[], [⟨.int .ullong, some (.u64 lo)⟩,
      ⟨.int .ullong, some (.u64 hi)⟩, ⟨ldTy, none⟩, ⟨.pointer {} (.int .ullong), none⟩]⟩) g3 g2 ⟨rfl, rfl, rfl⟩
    exact this.mono fun o m2 ⟨_, _, h1, _, _, _, h2, h3, h4⟩ => by subst h3 h4; exact ⟨h1, h2⟩
  intro m2 k2
  obtain ⟨qr, idr, ar, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩ := k2.ldAt (i := 2) rfl
  rw [l3'] at a2; cases a2
  obtain ⟨m3, b1, b2⟩ := k2.storeVal hd (i := 3) (c := ⟨.pointer {} (.int .ullong), none⟩) rfl
    (v := .ptr 2) trivial (by show 2 < 3; decide)
  have b3 := (b2.loadVal hd (i := 3) (t := .pointer {} (.int .ullong)) (v := .ptr 2) rfl).1
  rw [gd l4'] at b1 b3
  simp only [conc, gd l3'] at b1 b3
  refine run_seq (P := fun m => m = m3) (run_assign (gives_var l4) (gives_cast hd l3 a10)
    (w := .ptr pr) (by simp only [assignVal, bind, StateT.bind, Except.bind, b1, b3])) ?_ hng
  intro x hx; rw [hx]; clear hx x
  simp only [List.set_cons_succ, List.set_cons_zero] at b2
  obtain ⟨qr, idr, ar, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩ := b2.ldAt (i := 2) rfl
  rw [l3'] at a2; cases a2
  have lp : ∀ {m2 : Mem}, Rep ctx m fr' ρ2 [⟨.int .ullong, some (.u64 lo)⟩, ⟨.int .ullong, some (.u64 hi)⟩,
      ⟨ldTy, none⟩, ⟨.pointer {} (.int .ullong), some (.ptr 2)⟩] m2 →
      Gives (fun f => evalRv ctx env' f (.load (.pointer {} (.int .ullong)) (.var "p"))) m2 (.ptr pr) := by
    intro m2 h
    have := rd h l4 l4' (v := .ptr 2) rfl
    simp only [conc, gd l3'] at this
    exact this
  obtain ⟨m4, c1, c2, c3⟩ := store_half hd b2 (i := 2) rfl l3' a3 a4 (h := 0) (by decide) hlo
  refine run_seq (P := fun m => m = m4) (run_assign (gives_deref (gives_add (h := 0) hd (by decide) (lp b2)
    (half_ptrAdd (by decide) a3 a4 a5 a6 a7 a9))) (rd b2 l1 l1' (v := .u64 lo) rfl) c1) ?_ hng
  intro x hx; rw [hx]; clear hx x
  obtain ⟨m5, d1, d2, d3⟩ := store_half hd c2 (i := 2) rfl l3' a3 c3 (h := 1) (by decide) hhi
  refine run_seq (P := fun m => m = m5) (run_assign (gives_deref (gives_add (h := 1) hd (by decide) (lp c2)
    (half_ptrAdd (by decide) a3 c3 a5 a6 a7 a9))) (rd c2 l2 l2' (v := .u64 hi) rfl) d1) ?_ hng
  intro x hx; rw [hx]; clear hx x
  -- the bytes are those of the two words
  have e1 := encodeInt_length 8 (lo : Int)
  have e2 := encodeInt_length 8 (hi : Int)
  have hby : Mem.writeAt (Mem.writeAt ar.bytes (8 * 0) (Mem.encodeInt 8 lo)) (8 * 1) (Mem.encodeInt 8 hi) =
      Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi := by
    generalize Mem.encodeInt 8 (lo : Int) = x at *
    generalize Mem.encodeInt 8 (hi : Int) = y at *
    simp only [Mem.writeAt, Nat.mul_zero, List.take_zero, List.nil_append, Nat.zero_add, Nat.mul_one, e1]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_of_length_le (by simp; omega), List.append_nil]
  refine (run_return (gives_load (v := .agg (Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi)) (gives_var l3) ?_)).mono ?_
  · obtain ⟨qr, idr', ar', -, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, -⟩ := d2.ldAt (i := 2) rfl
    rw [l3'] at f2; cases f2
    rw [a3] at f3; cases f3
    have hck : m5.check pr 16 16 = .ok (idr, 0) := by
      unfold Mem.check
      simp only [a3, f4, f6, f7]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [f5]
    have hlb : m5.loadBytes pr 16 16 = .ok (Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi) := by
      unfold Mem.loadBytes
      simp only [bind, Except.bind, hck, d3, hby, List.drop_zero]
      rw [List.take_of_length_le (by simp; omega)]
    have hl' : sizeAlign ctx.dm ctx.tenv (.composite .struct ".ld") = some (16, 16) := hl
    unfold Interp.loadVal
    simp only [bind, StateT.bind, Except.bind, Interp.sizeAlignOf, hl',
      pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, hlb]
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, d2, rfl⟩

end safecc.Front.Fp
