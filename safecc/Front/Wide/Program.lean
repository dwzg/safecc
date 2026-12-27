-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide
import safecc.Front.Wide.Room
import safecc.C.InterpMono

/-!
# The program that the driver hands to the compiler

What `forTarget` gives does what the program does (`forTarget_run`): on a
target with registers of 64 bits, and for a program without wider
integers, it is the program itself; otherwise it is the lowered program
(`runMain_low`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-- Whether the program is changed for the target `t`. -/
def changes (t : Target) (p : Program) : Bool := decide (t.xlen < 64) && !narrowProg t.dataModel p

/-- The functions that are put in front of the program for the target `t`. -/
def addedFuns (t : Target) (p : Program) (chk : Bool := false) : List FunDef :=
  if changes t p then inFront t.dataModel chk p else []

/-- The program with a function in front for each one that is added. -/
def withAdded (t : Target) (p : Program) (chk : Bool := false) : Program :=
  Fp.withFuns ((addedFuns t p chk).map dummy) p

/-- The platform for the core program: `pf` without the memory that the
functions which `lower` adds may need (`memNeed`). If that has no bound or
there is not enough of it, there is no room for anything: not for the
frames, or not for the objects, where the first object of a program would
lie below what is left (`Platform.place`). (The functions have a bound,
since they do not call each other in a cycle.) -/
def userPlatform (t : Target) (p : Program) (pf : Platform) (chk : Bool := false) : Platform :=
  if changes t p then
    match memNeed pf.frame p chk with
    | some n =>
      if n.2 ≤ pf.frameRoom ∧ max 4096 pf.floor + n.1 ≤ pf.place .object [] 1 1 then aside n pf
      else { pf with floor := 2 ^ t.xlen }
    | none => { pf with floor := 2 ^ t.xlen }
  else pf

/-- A program `prog` that the target takes for `p`: `p` itself if there is nothing to change, and otherwise the lowered
one, whose names and tags do not clash. -/
def LowerOk (t : Target) (chk : Bool) (p prog : Program) : Prop :=
  (changes t p = false ∧ prog = p) ∨
  (changes t p = true ∧ prog = lowered t.dataModel chk p ∧ (∀ d ∈ p.composites, d.tag ≠ tag) ∧
    ((lowered t.dataModel chk p).funs.map (·.name)).Nodup)

/-- The devices are the same. -/
theorem userPlatform_inDevice (t : Target) (p : Program) (pf : Platform) (chk : Bool) (a s : Nat) :
    inDevice (userPlatform t p pf chk) a s = inDevice pf a s := by
  unfold userPlatform
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem target_narrow : ∀ t ∈ Target.all, t.xlen < 64 → t.dataModel = .ilp32 ∧ t.xlen = 32 := by
  decide +kernel

/-- What `lower` checks. -/
theorem lower_ok {chk : Bool} {t : Target} {p p' : Program} (hn : narrowProg t.dataModel p = false) (h : lower t p chk = .ok p') :
    p' = lowered t.dataModel chk p ∧ (∀ d ∈ p.composites, d.tag ≠ tag) ∧
      ((lowered t.dataModel chk p).funs.map (·.name)).Nodup ∧
      ∀ g ∈ p.globals, g.name ∉ (inFront t.dataModel chk p).map (·.name) := by
  unfold lower at h
  simp only [hn, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true, decide_eq_false_iff_not,
    Classical.not_not, List.any_eq_false] at h1 h2
  refine ⟨rfl, fun d hd e => ?_, h2.1, fun g hg hm => ?_⟩
  · have := h1.2 d hd
    rw [e] at this
    exact absurd this (by decide +kernel)
  · have := h2.2 g hg
    rw [List.contains_iff_mem.2 hm] at this; cases this

theorem forTarget_cases {chk : Bool} {t : Target} (ht : t ∈ Target.all) {p p' : Program} (h : forTarget t p chk = .ok p') :
    (changes t p = false ∧ p' = p) ∨
    (changes t p = true ∧ t.dataModel = .ilp32 ∧ t.xlen = 32 ∧ p' = lowered .ilp32 chk p ∧
      (∀ d ∈ p.composites, d.tag ≠ tag) ∧ ((lowered .ilp32 chk p).funs.map (·.name)).Nodup ∧
      ∀ g ∈ p.globals, g.name ∉ (inFront .ilp32 chk p).map (·.name)) := by
  by_cases hx : t.xlen < 64
  · cases hn : narrowProg t.dataModel p with
    | true => exact .inl ⟨by simp [changes, hn], forTarget_eq (fun _ => hn) h⟩
    | false =>
      obtain ⟨hd, hx'⟩ := target_narrow t ht hx
      unfold forTarget at h
      rw [ite_eq_left hx] at h
      have := lower_ok hn h
      rw [hd] at this
      exact .inr ⟨by simp [changes, hn, hx], hd, hx', this⟩
  · exact .inl ⟨by simp [changes, hx], forTarget_eq (fun h => absurd h hx) h⟩

/-- What the target takes for a program is the program or the lowered one. -/
theorem forTarget_lower {chk : Bool} {t : Target} (ht : t ∈ Target.all) {p p' : Program}
    (h : forTarget t p chk = .ok p') : LowerOk t chk p p' := by
  rcases forTarget_cases ht h with ⟨hc, e⟩ | ⟨hc, hd, -, e, h1, h2, -⟩
  · exact .inl ⟨hc, e⟩
  · rw [← hd] at e h2; exact .inr ⟨hc, e, h1, h2⟩

/-- **The compiler's program does what the program does.** The program
`p` with functions in front that it does not call (`withAdded`; none if
the program is not changed) starts as `p'`, and when its `main` returns an
integer, `main` of `p'` returns it too, with the same events, unless a
run of `p'` runs out of memory (`Lim`). -/
theorem forTarget_run {t : Target} (ht : t ∈ Target.all) {p p' : Program} (h : forTarget t p = .ok p')
    (hw : changes t p = true → okProg t.dataModel p = true) {pf : Platform} {top code : Nat} (hp : pf.place = .stack top code)
    {ctx : Ctx Stmt} {m : Mem} {q : Pointer} (hs : startProgram t p' pf = .ok (ctx, m, q)) :
    ∃ ctx0, startProgram t (withAdded t p) pf = .ok (ctx0, m, q) ∧ ctx0.globals = ctx.globals ∧
      ∀ {n : Nat} {x : Int} {m1 : Mem}, runMain t (withAdded t p) pf n = .ok (.int .int x, m1) →
        (changes t p = true → ∀ k e, runMain t p' pf k = .error e → ¬ Lim e) →
        ∃ k m2, runMain t p' pf k = .ok (.int .int x, m2) ∧ m2.events = m1.events := by
  rcases forTarget_cases ht h with ⟨hc, rfl⟩ | ⟨hc, hd, hx, rfl, h1, h2, -⟩
  · have e : withAdded t p' = p' := by simp [withAdded, addedFuns, hc, Fp.withFuns]
    rw [e]
    exact ⟨ctx, hs, rfl, fun h _ => ⟨_, _, h, rfl⟩⟩
  · have e : withAdded t p = withDummies false p := by simp [withAdded, addedFuns, hc, hd, withDummies]
    have hok := hw hc
    rw [hd] at hok
    rw [e]
    obtain ⟨ctx0, ctx1, h3, h3', hgl, hq, -, -, -, -, -, h4, h5⟩ := start_rel hd hx hp ⟨pf.floor, pf.frameRoom, rfl⟩
      (Nat.le_refl _) (Nat.le_refl _) rfl (fun _ _ => Iff.rfl) hok h1 h2 hs (startsToo_self _ _)
    refine ⟨ctx0, h3, hgl, fun hr hl => ?_⟩
    obtain ⟨N, ⟨-, e, he, h5⟩ | ⟨m2, h5, h6⟩⟩ := runMain_low (L := True) h3 h3' hq h4 h5 inferInstance hr
    · exact absurd he (hl hc N e (h5 N (Nat.le_refl N)))
    · exact ⟨N, m2, h5 N (Nat.le_refl N), h6⟩

theorem limit_fold {F G : Nat} : ∀ (l : List (Nat × Nat)) (a : Nat), (∀ d ∈ l, F ≤ d.1 ↔ G ≤ d.1) →
    l.foldl (fun l d => if F ≤ d.1 then min l d.1 else l) a = l.foldl (fun l d => if G ≤ d.1 then min l d.1 else l) a
  | [], _, _ => rfl
  | d :: l, a, h => by
    simp only [List.foldl_cons, h d List.mem_cons_self]
    exact limit_fold l _ fun e he => h e (List.mem_cons_of_mem _ he)

theorem le_limit {F top : Nat} : ∀ (l : List (Nat × Nat)) (a : Nat), top ≤ a → (∀ d ∈ l, F ≤ d.1 → top ≤ d.1) →
    top ≤ l.foldl (fun l d => if F ≤ d.1 then min l d.1 else l) a
  | [], _, h, _ => h
  | d :: l, a, h, hd => by
    rw [List.foldl_cons]
    refine le_limit l _ ?_ fun e he => hd e (List.mem_cons_of_mem _ he)
    split
    · exact Nat.le_min.2 ⟨h, hd d List.mem_cons_self ‹_›⟩
    · exact h

/-- The lowered program, with checks or without, starts on `pf` if it does on `userPlatform t p pf`. The core program
starts there, the contexts and the memories are related, and the functions of the lowering have the room they need. -/
theorem low_room {chk : Bool} {t : Target} (hd : t.dataModel = .ilp32) (hx : t.xlen = 32) {p : Program} (hc : changes t p = true)
    (hok : okProg t.dataModel p = true) (h1 : ∀ d ∈ p.composites, d.tag ≠ tag) (h2 : ((lowered .ilp32 chk p).funs.map (·.name)).Nodup)
    {pf : Platform} {top code : Nat} (hp : pf.place = .stack top code) (htop : top ≤ 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ (top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ pf.floor)) {ctx : Ctx Stmt} {m : Mem} {q : Pointer}
    (hs : startProgram t (lowered .ilp32 chk p) (userPlatform t p pf chk) = .ok (ctx, m, q)) :
    ∃ ctx0 ctx1, startProgram t (withAdded t p chk) (userPlatform t p pf chk) = .ok (ctx0, m, q) ∧ ctx0.globals = ctx.globals ∧
      startProgram t (lowered .ilp32 chk p) pf = .ok (ctx1, withFloor pf.floor m, q) ∧ PtrR id m.allocs.length q q ∧
      CtxR chk (usedBy chk p) (gens .ilp32 p) ctx0 ctx1 ∧ R (ctx := ctx0) (ctx' := ctx1) {} id m (withFloor pf.floor m) ∧
      SetAside (usedBy chk p) (gens .ilp32 p) ctx0 ctx1 := by
  have e : withAdded t p chk = withDummies chk p := by simp [withAdded, addedFuns, hc, hd, withDummies]
  rw [hd] at hok
  rw [hx] at htop
  -- without room nothing starts
  have hno : ∀ pf' : Platform, pf'.place = .stack top code → startProgram t (lowered .ilp32 chk p) { pf' with floor := 2 ^ t.xlen } =
      .ok (ctx, m, q) → False := fun pf' hp' hs => by
    have := (start_top hd hx (pf := { pf' with floor := 2 ^ t.xlen }) (top := top) hp' h2 hs)
    rw [hx] at this
    exact Nat.lt_irrefl _ this
  unfold userPlatform at hs ⊢
  simp only [hc, ite_true] at hs ⊢
  cases hn : memNeed pf.frame p chk with
  | none => rw [hn] at hs; exact (hno pf hp hs).elim
  | some n =>
    rw [hn] at hs
    simp only at hs ⊢
    by_cases hfr : n.2 ≤ pf.frameRoom ∧ max 4096 pf.floor + n.1 ≤ pf.place .object [] 1 1
    rotate_left
    · rw [ite_eq_right hfr] at hs; exact (hno pf hp hs).elim
    rw [ite_eq_left hfr] at hs ⊢
    obtain ⟨hfr, hlow⟩ := hfr
    have hlow : max 4096 pf.floor + n.1 ≤ top / 16 * 16 := by
      rw [hp] at hlow
      have : (top / 16 * 16 - 1 - 1) / 16 * 16 ≤ top / 16 * 16 := by omega
      exact Nat.le_trans hlow this
    have h16 := Nat.div_mul_le_self top 16
    have hside : ∀ d ∈ pf.devices, (max 4096 pf.floor + n.1 ≤ d.1 ↔ pf.floor ≤ d.1) := fun d hd => by
      have := hdev d hd
      omega
    have hlim : (aside n pf).limit (2 ^ 32) = pf.limit (2 ^ 32) := limit_fold _ _ hside
    have htl : top ≤ pf.limit (2 ^ 32) := le_limit _ _ htop fun d hd h => by
      have := hdev d hd
      omega
    rw [e]
    obtain ⟨ctx0, ctx1, h3, h3', hgl, hq, hlk, -, -, -, ⟨r, E, rfl, rfl, rfl⟩, h4, h5⟩ :=
      start_rel hd hx hp ⟨_, _, rfl⟩ (pfU := aside n pf) (by show pf.floor ≤ max 4096 pf.floor + n.1; omega)
        (Nat.sub_le _ _) hlim (fun d hd => by
          have := hdev d hd
          show _ ≤ max 4096 pf.floor + n.1 ↔ _
          omega) hok h1 h2 hs (fun r hr => startup_lower (by omega) (fun d hd => by
          have := hdev d hd
          omega) hlim hr)
    exact ⟨_, _, h3, hgl, h3', hq, h4, h5, setAside hn hfr hp htl hlow rfl rfl hlk⟩

/-- **The compiler's program does what the program does, with the room it
needs set aside.** The program `p` runs on `userPlatform t p pf`, `p'` on
`pf`, where the devices are above the objects or below the floor. Then
`p'` starts too, and does the same with no condition on its run. -/
theorem forTarget_room {t : Target} (ht : t ∈ Target.all) {p p' : Program} (h : forTarget t p = .ok p')
    (hw : changes t p = true → okProg t.dataModel p = true) {pf : Platform} {top code : Nat} (hp : pf.place = .stack top code)
    (htop : top ≤ 2 ^ t.xlen) (hdev : ∀ d ∈ pf.devices, 4096 ≤ d.1 ∧ (top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ pf.floor))
    {ctx : Ctx Stmt} {m : Mem} {q : Pointer} (hs : startProgram t p' (userPlatform t p pf) = .ok (ctx, m, q)) :
    ∃ ctx0 ctx1 m', startProgram t (withAdded t p) (userPlatform t p pf) = .ok (ctx0, m, q) ∧
      ctx0.globals = ctx.globals ∧ startProgram t p' pf = .ok (ctx1, m', q) ∧
      ∀ {n : Nat} {x : Int} {m1 : Mem}, runMain t (withAdded t p) (userPlatform t p pf) n = .ok (.int .int x, m1) →
        ∃ k m2, runMain t p' pf k = .ok (.int .int x, m2) ∧ m2.events = m1.events := by
  rcases forTarget_cases ht h with ⟨hc, rfl⟩ | ⟨hc, hd, hx, rfl, h1, h2, -⟩
  · have e : withAdded t p' = p' := by simp [withAdded, addedFuns, hc, Fp.withFuns]
    have e2 : userPlatform t p' pf = pf := by simp [userPlatform, hc]
    rw [e2] at hs ⊢
    rw [e]
    exact ⟨ctx, ctx, m, hs, rfl, hs, fun h => ⟨_, _, h, rfl⟩⟩
  · obtain ⟨ctx0, ctx1, h3, hgl, h3', hq, h4, h5, h6⟩ := low_room hd hx hc (hw hc) h1 h2 hp htop hdev hs
    refine ⟨_, _, _, h3, hgl, h3', fun hr => ?_⟩
    obtain ⟨N, ⟨hL, -⟩ | ⟨m2, h5, h6⟩⟩ := runMain_low (L := False) h3 h3' hq h4 h5 ⟨.inr ⟨rfl, h6⟩⟩ hr
    · exact hL.elim
    · exact ⟨N, m2, h5 N (Nat.le_refl N), h6⟩

/-- A program whose `main` returns with some fuel stops at a limit with
none: that is what `forTarget_run` and the end-to-end theorems ask. -/
theorem no_limit {t : Target} {p : Program} {pf : Platform} {n : Nat} {r : Value × Mem}
    (h : runMain t p pf n = .ok r) (k : Nat) (e : Stop) (he : runMain t p pf k = .error e) : ¬ Lim e := by
  unfold runMain at h he
  cases hs : startProgram t p pf with
  | error _ => rw [hs] at h; cases h
  | ok s =>
    obtain ⟨ctx, m, q⟩ := s
    rw [hs] at h he
    have h : callFun ctx n mainType (.ptr q) [] m = .ok r := h
    have he : callFun ctx k mainType (.ptr q) [] m = .error e := he
    rcases Nat.le_total k n with hk | hk
    · by_cases hf : e = .outOfFuel
      · subst hf; exact id
      · have := callFun_mono (ctx := ctx) mainType (.ptr q) [] hk m (by rw [he]; simpa using hf)
        rw [h, he] at this; cases this
    · have := callFun_mono (ctx := ctx) mainType (.ptr q) [] hk m (by rw [h]; simp)
      rw [h, he] at this; cases this

end safecc.Front.Wide
