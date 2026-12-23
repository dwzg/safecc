-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Wrap
import safecc.Front.Fp.Link

/-!
# The functions for floating-point arithmetic are correct

In a program that contains the functions for floating-point arithmetic it
needs (`needed`, what `elabProgram` adds), each function for `float` and
`double` that elaborated code calls returns what the model of IEC 60559
says (`Elab.Fp.evalInt`, `safecc.C.Ieee`), on all arguments
(`fp_correct`): the call ends, given enough fuel, has no undefined
behaviour, and leaves the memory as it was, but for the objects of the
functions, whose lifetimes have ended (§6.2.4p2). The one other way it can
end is that the platform has no room for the objects or the frame of a
function (§5.2.4.1), as for any call.

A conversion to an integer type is covered where the integer has a value
in the type; the behaviour is undefined otherwise (§6.3.1.4p1), and
`evalInt` gives no value. The functions for `long double` are in
`safecc.Front.Fp.Correct128`.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

variable {ctx : Ctx Stmt}

/-- The functions for `float` and `double` that elaborated code calls: the
kinds of the result and of the parameters. -/
def sigs : List (String × IntKind × List IntKind) := [
  ("add32", .uint, [.uint, .uint]),
  ("sub32", .uint, [.uint, .uint]),
  ("mul32", .uint, [.uint, .uint]),
  ("div32", .uint, [.uint, .uint]),
  ("add64", .ullong, [.ullong, .ullong]),
  ("sub64", .ullong, [.ullong, .ullong]),
  ("mul64", .ullong, [.ullong, .ullong]),
  ("div64", .ullong, [.ullong, .ullong]),
  ("radd32", .uint, [.uint, .uint]),
  ("rsub32", .uint, [.uint, .uint]),
  ("rmul32", .uint, [.uint, .uint]),
  ("rdiv32", .uint, [.uint, .uint]),
  ("radd64", .ullong, [.ullong, .ullong]),
  ("rsub64", .ullong, [.ullong, .ullong]),
  ("rmul64", .ullong, [.ullong, .ullong]),
  ("rdiv64", .ullong, [.ullong, .ullong]),
  ("eq32", .int, [.uint, .uint]),
  ("ne32", .int, [.uint, .uint]),
  ("lt32", .int, [.uint, .uint]),
  ("le32", .int, [.uint, .uint]),
  ("gt32", .int, [.uint, .uint]),
  ("ge32", .int, [.uint, .uint]),
  ("eq64", .int, [.ullong, .ullong]),
  ("ne64", .int, [.ullong, .ullong]),
  ("lt64", .int, [.ullong, .ullong]),
  ("le64", .int, [.ullong, .ullong]),
  ("gt64", .int, [.ullong, .ullong]),
  ("ge64", .int, [.ullong, .ullong]),
  ("nz32", .int, [.uint]),
  ("nz64", .int, [.ullong]),
  ("f2d", .ullong, [.uint]),
  ("d2f", .uint, [.ullong]),
  ("f2i", .llong, [.uint]),
  ("d2i", .llong, [.ullong]),
  ("f2u", .ullong, [.uint]),
  ("d2u", .ullong, [.ullong]),
  ("i2f", .uint, [.llong]),
  ("u2f", .uint, [.ullong]),
  ("i2d", .ullong, [.llong]),
  ("u2d", .ullong, [.ullong])]

theorem evalRev_sig {name : String} {args : List Int} {k : IntKind} {v : Int}
    (h : Elab.Fp.evalRev name args = some (k, v)) :
    ∃ ks, (name, k, ks) ∈ sigs ∧ args.length = ks.length := by
  unfold Elab.Fp.evalRev at h
  simp only at h
  split at h <;> first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       first
         | exact ⟨[.uint, .uint], by decide, rfl⟩ | exact ⟨[.ullong, .ullong], by decide, rfl⟩)
    | cases h

/-- Every function that the model gives a value has a signature. -/
theorem evalInt_sig {name : String} {args : List Int} {k : IntKind} {v : Int}
    (h : Elab.Fp.evalInt name args = some (k, v)) :
    ∃ ks, (name, k, ks) ∈ sigs ∧ args.length = ks.length := by
  unfold Elab.Fp.evalInt at h
  simp only at h
  split at h <;> first
    | (simp only [Option.some.injEq, Prod.mk.injEq, Elab.Fp.ofBool] at h
       obtain ⟨rfl, -⟩ := h
       first
         | exact ⟨[.uint, .uint], by decide, rfl⟩ | exact ⟨[.ullong, .ullong], by decide, rfl⟩
         | exact ⟨[.uint], by decide, rfl⟩ | exact ⟨[.ullong], by decide, rfl⟩
         | exact ⟨[.llong], by decide, rfl⟩)
    | (obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
       simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       first
         | exact ⟨[.uint], by decide, rfl⟩ | exact ⟨[.ullong], by decide, rfl⟩)
    | exact evalRev_sig h

/-! ## Each function, given that those it calls are there -/

/-- Some functions by name. -/
def Fns.of (ps : List (Ident × PFn)) (es : List (Ident × EFn)) : Fns where
  p g := ps.lookup g
  e g := es.lookup g

theorem lookup_mem {α : Type} {g : Ident} {s : α} : ∀ {l : List (Ident × α)}, l.lookup g = some s → (g, s) ∈ l
  | (x, t) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hx
      cases h
      rw [show g = x by simpa using hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem Fns.of_ok {ps : List (Ident × PFn)} {es : List (Ident × EFn)}
    (hp : ∀ x ∈ ps, CallsP ctx x.1 x.2) (he : ∀ x ∈ es, CallsE ctx x.1 x.2) : FnsOk ctx (.of ps es) where
  p g s h := hp (g, s) (lookup_mem h)
  e g s h := he (g, s) (lookup_mem h)

theorem Fns.of_sep {ps : List (Ident × PFn)} {es : List (Ident × EFn)}
    (h : ∀ x ∈ es, ps.lookup x.1 = none) : (Fns.of ps es).Sep :=
  fun g s hs => h (g, s) (lookup_mem hs)

macro "mem" : tactic => `(tactic| (unfold Core.funs; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- What the proofs use of a program: it has the functions of `N`, which
are closed under calls. -/
structure Has (ctx : Ctx Stmt) (N : List FunDef) : Prop where
  dm : DmOk ctx.dm
  linked : ∀ fd ∈ N, Linked ctx fd.name fd
  closed : ∀ f ∈ N, ∀ h ∈ Core.funs, h.name ∈ calleesS f.body → h ∈ N

section calls

variable {N : List FunDef} (C : Has ctx N)
include C

theorem Has.len_calls (h : Core.len ∈ N) : CallsP ctx "__safecc_fp_len" lenS :=
  (len_ok (F := .of [] []) (Fns.of_sep (by simp))).calls (Fns.of_ok (by simp) (by simp)) C.dm (C.linked _ h)

theorem Has.unpack_calls (h : Core.unpack ∈ N) : CallsE ctx "__safecc_fp_unpack" unpackS :=
  (unpack_ok (F := .of [] []) (Fns.of_sep (by simp))).calls (Fns.of_ok (by simp) (by simp)) C.dm (C.linked _ h)

theorem Has.round_calls (h : Core.round ∈ N) : CallsP ctx "__safecc_fp_round" roundS := by
  have h1 := C.len_calls (C.closed _ h _ (by mem) (by decide))
  exact (round_ok (F := .of [("__safecc_fp_len", lenS)] []) (Fns.of_sep (by simp)) rfl).calls
    (Fns.of_ok (by simpa using h1) (by simp)) C.dm (C.linked _ h)

theorem Has.cmp_calls (h : Core.cmp ∈ N) : CallsP ctx "__safecc_fp_cmp" cmpS :=
  (cmp_ok (F := .of [] []) (Fns.of_sep (by simp))).calls (Fns.of_ok (by simp) (by simp)) C.dm (C.linked _ h)

theorem Has.toint_calls (h : Core.toint ∈ N) : CallsP ctx "__safecc_fp_toint" tointS := by
  have h1 := C.unpack_calls (C.closed _ h _ (by mem) (by decide))
  exact (toint_ok (F := .of [] [("__safecc_fp_unpack", unpackS)]) (Fns.of_sep (by simp)) rfl).calls
    (Fns.of_ok (by simp) (by simpa using h1)) C.dm (C.linked _ h)

theorem Has.ofint_calls (h : Core.ofint ∈ N) : CallsP ctx "__safecc_fp_ofint" ofintS := by
  have h1 := C.round_calls (C.closed _ h _ (by mem) (by decide))
  exact (ofint_ok (F := .of [("__safecc_fp_round", roundS)] []) (Fns.of_sep (by simp)) rfl).calls
    (Fns.of_ok (by simpa using h1) (by simp)) C.dm (C.linked _ h)

theorem Has.conv_calls (h : Core.conv ∈ N) : CallsP ctx "__safecc_fp_conv" convS := by
  have h1 := C.round_calls (C.closed _ h _ (by mem) (by decide))
  have h2 := C.unpack_calls (C.closed _ h _ (by mem) (by decide))
  exact (conv_ok (F := .of [("__safecc_fp_round", roundS)] [("__safecc_fp_unpack", unpackS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl).calls
    (Fns.of_ok (by simpa using h1) (by simpa using h2)) C.dm (C.linked _ h)

theorem Has.add_calls (h : Core.add ∈ N) : CallsP ctx "__safecc_fp_add" addS := by
  have h1 := C.round_calls (C.closed _ h _ (by mem) (by decide))
  have h2 := C.unpack_calls (C.closed _ h _ (by mem) (by decide))
  exact (add_ok (F := .of [("__safecc_fp_round", roundS)] [("__safecc_fp_unpack", unpackS)])
    (Fns.of_sep (by simp [List.lookup])) rfl rfl).calls
    (Fns.of_ok (by simpa using h1) (by simpa using h2)) C.dm (C.linked _ h)

theorem Has.mul_calls (h : Core.mul ∈ N) : CallsP ctx "__safecc_fp_mul" mulS := by
  have h1 := C.round_calls (C.closed _ h _ (by mem) (by decide))
  have h2 := C.unpack_calls (C.closed _ h _ (by mem) (by decide))
  have h3 := C.len_calls (C.closed _ h _ (by mem) (by decide))
  exact (mul_ok (F := .of [("__safecc_fp_round", roundS), ("__safecc_fp_len", lenS)]
    [("__safecc_fp_unpack", unpackS)]) (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h3⟩) (by simpa using h2)) C.dm (C.linked _ h)

theorem Has.div_calls (h : Core.div ∈ N) : CallsP ctx "__safecc_fp_div" divS := by
  have h1 := C.round_calls (C.closed _ h _ (by mem) (by decide))
  have h2 := C.unpack_calls (C.closed _ h _ (by mem) (by decide))
  have h3 := C.len_calls (C.closed _ h _ (by mem) (by decide))
  exact (div_ok (F := .of [("__safecc_fp_round", roundS), ("__safecc_fp_len", lenS)]
    [("__safecc_fp_unpack", unpackS)]) (Fns.of_sep (by simp [List.lookup])) rfl rfl rfl).calls
    (Fns.of_ok (by simpa using ⟨h1, h3⟩) (by simpa using h2)) C.dm (C.linked _ h)

end calls

/-- A function that calls one other. -/
theorem one {g : Ident} {s : PFn} (h : CallsP ctx g s) {fd : FunDef} {w : PFn}
    (hw : ∀ {F : Fns}, F.Sep → F.p g = some s → POk F fd w) :
    ∃ F, FnsOk ctx F ∧ POk F fd w :=
  ⟨.of [(g, s)] [], Fns.of_ok (by simpa using h) (by simp),
    hw (Fns.of_sep (by simp)) (by simp [Fns.of, List.lookup])⟩

/-- A function that calls no other. -/
theorem none_ok {fd : FunDef} {w : PFn} (hw : ∀ {F : Fns}, F.Sep → POk F fd w) :
    ∃ F, FnsOk ctx F ∧ POk F fd w :=
  ⟨.of [] [], Fns.of_ok (by simp) (by simp), hw (Fns.of_sep (by simp))⟩

/-- **Each function does what `wrapS` says when it is called**, if the
program contains those that `used` needs. -/
theorem sigs_calls (hd : DmOk ctx.dm) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {name : String} {k : IntKind} {ks : List IntKind}
    (hs : (name, k, ks) ∈ sigs) (hu : name ∈ used) :
    CallsP ctx ("__safecc_fp_" ++ name) (wrapS name k ks) := by
  have C : Has ctx (needed used) := ⟨hd, hl, fun f hf h hh hc => needs_closed _ _ funs_ordered f hf h hh hc⟩
  have cal : ∀ f h : FunDef, f ∈ needed used → h ∈ Core.funs → h.name ∈ calleesS f.body → h ∈ needed used :=
    fun f h hf hh hc => C.closed f hf h hh hc
  have H : ∀ (fd : FunDef), fd ∈ Core.funs → ∀ {n : String} {w : PFn}, n ∈ used →
      (fd ∈ needed used → ∃ F, FnsOk ctx F ∧ POk F fd w) → fd.name = "__safecc_fp_" ++ n →
      (fd.params.all fun d => okTy d.2) = true → fd.ret ≠ .void →
      CallsP ctx ("__safecc_fp_" ++ n) w := by
    intro fd hfd n w hn h he hp hv
    have hm : fd ∈ needed used := needs_mem _ _ _ hfd (by rw [he]; exact List.mem_map_of_mem hn)
    obtain ⟨F, h1, h2⟩ := h hm
    rw [← he]
    exact h2.calls h1 hd (hl _ hm) (.inl hp) hv
  simp only [sigs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact H Core.add32 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.add32 Core.add hn (by mem) (by decide)) ) fun hF h => add32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.sub32 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.sub32 Core.add hn (by mem) (by decide)) ) fun hF h => sub32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.mul32 (by mem) hu (fun hn => one (g := "__safecc_fp_mul") (C.mul_calls (cal Core.mul32 Core.mul hn (by mem) (by decide)) ) fun hF h => mul32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.div32 (by mem) hu (fun hn => one (g := "__safecc_fp_div") (C.div_calls (cal Core.div32 Core.div hn (by mem) (by decide)) ) fun hF h => div32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.add64 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.add64 Core.add hn (by mem) (by decide)) ) fun hF h => add64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.sub64 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.sub64 Core.add hn (by mem) (by decide)) ) fun hF h => sub64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.mul64 (by mem) hu (fun hn => one (g := "__safecc_fp_mul") (C.mul_calls (cal Core.mul64 Core.mul hn (by mem) (by decide)) ) fun hF h => mul64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.div64 (by mem) hu (fun hn => one (g := "__safecc_fp_div") (C.div_calls (cal Core.div64 Core.div hn (by mem) (by decide)) ) fun hF h => div64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.radd32 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.radd32 Core.add hn (by mem) (by decide)) ) fun hF h => radd32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.rsub32 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.rsub32 Core.add hn (by mem) (by decide)) ) fun hF h => rsub32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.rmul32 (by mem) hu (fun hn => one (g := "__safecc_fp_mul") (C.mul_calls (cal Core.rmul32 Core.mul hn (by mem) (by decide)) ) fun hF h => rmul32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.rdiv32 (by mem) hu (fun hn => one (g := "__safecc_fp_div") (C.div_calls (cal Core.rdiv32 Core.div hn (by mem) (by decide)) ) fun hF h => rdiv32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.radd64 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.radd64 Core.add hn (by mem) (by decide)) ) fun hF h => radd64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.rsub64 (by mem) hu (fun hn => one (g := "__safecc_fp_add") (C.add_calls (cal Core.rsub64 Core.add hn (by mem) (by decide)) ) fun hF h => rsub64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.rmul64 (by mem) hu (fun hn => one (g := "__safecc_fp_mul") (C.mul_calls (cal Core.rmul64 Core.mul hn (by mem) (by decide)) ) fun hF h => rmul64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.rdiv64 (by mem) hu (fun hn => one (g := "__safecc_fp_div") (C.div_calls (cal Core.rdiv64 Core.div hn (by mem) (by decide)) ) fun hF h => rdiv64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.eq32 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.eq32 Core.cmp hn (by mem) (by decide)) ) fun hF h => eq32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.ne32 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.ne32 Core.cmp hn (by mem) (by decide)) ) fun hF h => ne32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.lt32 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.lt32 Core.cmp hn (by mem) (by decide)) ) fun hF h => lt32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.le32 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.le32 Core.cmp hn (by mem) (by decide)) ) fun hF h => le32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.gt32 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.gt32 Core.cmp hn (by mem) (by decide)) ) fun hF h => gt32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.ge32 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.ge32 Core.cmp hn (by mem) (by decide)) ) fun hF h => ge32_ok hF h) rfl (by decide) (by decide)
  · exact H Core.eq64 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.eq64 Core.cmp hn (by mem) (by decide)) ) fun hF h => eq64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.ne64 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.ne64 Core.cmp hn (by mem) (by decide)) ) fun hF h => ne64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.lt64 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.lt64 Core.cmp hn (by mem) (by decide)) ) fun hF h => lt64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.le64 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.le64 Core.cmp hn (by mem) (by decide)) ) fun hF h => le64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.gt64 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.gt64 Core.cmp hn (by mem) (by decide)) ) fun hF h => gt64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.ge64 (by mem) hu (fun hn => one (g := "__safecc_fp_cmp") (C.cmp_calls (cal Core.ge64 Core.cmp hn (by mem) (by decide)) ) fun hF h => ge64_ok hF h) rfl (by decide) (by decide)
  · exact H Core.nz32 (by mem) hu (fun hn => none_ok fun hF => nz32_ok hF) rfl (by decide) (by decide)
  · exact H Core.nz64 (by mem) hu (fun hn => none_ok fun hF => nz64_ok hF) rfl (by decide) (by decide)
  · exact H Core.f2d (by mem) hu (fun hn => one (g := "__safecc_fp_conv") (C.conv_calls (cal Core.f2d Core.conv hn (by mem) (by decide)) ) fun hF h => f2d_ok hF h) rfl (by decide) (by decide)
  · exact H Core.d2f (by mem) hu (fun hn => one (g := "__safecc_fp_conv") (C.conv_calls (cal Core.d2f Core.conv hn (by mem) (by decide)) ) fun hF h => d2f_ok hF h) rfl (by decide) (by decide)
  · exact H Core.f2i (by mem) hu (fun hn => one (g := "__safecc_fp_toint") (C.toint_calls (cal Core.f2i Core.toint hn (by mem) (by decide)) ) fun hF h => f2i_ok hF h) rfl (by decide) (by decide)
  · exact H Core.d2i (by mem) hu (fun hn => one (g := "__safecc_fp_toint") (C.toint_calls (cal Core.d2i Core.toint hn (by mem) (by decide)) ) fun hF h => d2i_ok hF h) rfl (by decide) (by decide)
  · exact H Core.f2u (by mem) hu (fun hn => one (g := "__safecc_fp_toint") (C.toint_calls (cal Core.f2u Core.toint hn (by mem) (by decide)) ) fun hF h => f2u_ok hF h) rfl (by decide) (by decide)
  · exact H Core.d2u (by mem) hu (fun hn => one (g := "__safecc_fp_toint") (C.toint_calls (cal Core.d2u Core.toint hn (by mem) (by decide)) ) fun hF h => d2u_ok hF h) rfl (by decide) (by decide)
  · exact H Core.i2f (by mem) hu (fun hn => one (g := "__safecc_fp_ofint") (C.ofint_calls (cal Core.i2f Core.ofint hn (by mem) (by decide)) ) fun hF h => i2f_ok hF h) rfl (by decide) (by decide)
  · exact H Core.u2f (by mem) hu (fun hn => one (g := "__safecc_fp_round") (C.round_calls (cal Core.u2f Core.round hn (by mem) (by decide)) ) fun hF h => u2f_ok hF h) rfl (by decide) (by decide)
  · exact H Core.i2d (by mem) hu (fun hn => one (g := "__safecc_fp_ofint") (C.ofint_calls (cal Core.i2d Core.ofint hn (by mem) (by decide)) ) fun hF h => i2d_ok hF h) rfl (by decide) (by decide)
  · exact H Core.u2d (by mem) hu (fun hn => one (g := "__safecc_fp_round") (C.round_calls (cal Core.u2d Core.round hn (by mem) (by decide)) ) fun hF h => u2d_ok hF h) rfl (by decide) (by decide)

/-! ## The theorem -/

/-- The values that hold the integers `args` of the kinds `ks`. -/
theorem args_conc (hd : DmOk ctx.dm) (ρ : List Pointer) : ∀ (ks : List IntKind) (args : List Int),
    args.length = ks.length → (∀ k ∈ ks, k = .uint ∨ k = .ullong ∨ k = .llong) →
    (∀ x ∈ ks.zip args, ctx.dm.inRange x.1 x.2) →
    (List.zipWith toV ks args).map (conc ρ) = List.zipWith Value.int ks args ∧
    (List.zipWith toV ks args).map V.val = args ∧
    argsOk (List.zipWith toV ks args) (ks.map .int) ∧
    ∀ v ∈ List.zipWith toV ks args, v.good 0
  | [], [], _, _, _ => ⟨rfl, rfl, trivial, by simp⟩
  | k :: ks, a :: args, hl, hk, hr => by
    obtain ⟨h1, h2, h3, h4⟩ := args_conc hd ρ ks args (by simpa using hl)
      (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) (fun x hx => hr x (by simp [hx]))
    have ha : ctx.dm.inRange k a := hr (k, a) (by simp)
    have key : conc ρ (toV k a) = .int k a ∧ (toV k a).val = a ∧ (toV k a).hasTy (.int k) ∧
        (toV k a).good 0 := by
      rcases hk k List.mem_cons_self with rfl | rfl | rfl
      · have := (inRange_uint hd a).1 ha
        exact ⟨by simp [toV, conc, Int.toNat_of_nonneg this.1], by simp [toV, V.val, Int.toNat_of_nonneg this.1],
          trivial, by simp only [toV, V.good]; omega⟩
      · have := (inRange_ullong hd a).1 ha
        exact ⟨by simp [toV, conc, Int.toNat_of_nonneg this.1], by simp [toV, V.val, Int.toNat_of_nonneg this.1],
          trivial, by simp only [toV, V.good]; omega⟩
      · exact ⟨rfl, rfl, trivial, (inRange_llong hd a).1 ha⟩
    obtain ⟨k1, k2, k3, k4⟩ := key
    refine ⟨by simp [k1, h1], by simp [k2, h2], ⟨k3, h3⟩, ?_⟩
    intro v hv
    simp only [List.zipWith_cons_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact k4
    · exact h4 v hv
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

theorem sigs_kinds : ∀ x ∈ sigs, (∀ k ∈ x.2.2, k = .uint ∨ k = .ullong ∨ k = .llong) := by decide

theorem toV_concR {k : IntKind} {v : Int} {name : String} {args : List Int} (ρ : List Pointer)
    (h : Elab.Fp.evalRev name args = some (k, v)) : conc ρ (toV k v) = .int k v := by
  unfold Elab.Fp.evalRev at h
  simp only at h
  split at h <;> first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       simp [toV, conc])
    | cases h

/-- The value of the model is one of the kind of the result. -/
theorem toV_conc {k : IntKind} {v : Int} {name : String} {args : List Int} (ρ : List Pointer)
    (h : Elab.Fp.evalInt name args = some (k, v)) : conc ρ (toV k v) = .int k v := by
  unfold Elab.Fp.evalInt at h
  simp only at h
  split at h <;> first
    | (simp only [Option.some.injEq, Prod.mk.injEq, Elab.Fp.ofBool] at h
       obtain ⟨rfl, rfl⟩ := h
       simp [toV, conc])
    | (obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨hw, h⟩ := Option.ite_none_right_eq_some.1 h
       simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       first
         | rfl
         | simp [toV, conc, Int.toNat_of_nonneg hw.1])
    | exact toV_concR ρ h

/-- What a call leaves of the memory `m`: all of it as it was, and the
objects of the functions that were called, whose lifetimes have ended
(§6.2.4p2). -/
def After (m m' : Mem) : Prop :=
  ∃ dead, m' = { m with allocs := m.allocs ++ dead } ∧ ∀ a ∈ dead,
    a.live = false ∧ a.kind = .object ∧ (a.size ≤ 16 ∧ a.base + a.size ≤ m.limit) ∧
      a.bytes.length = a.size

/-- **The functions for floating-point arithmetic are correct.** Let the
program contain the functions `needed used`, with the function `name`
among those used, and let the model give the value `v` of the kind `k` for
the arguments `args` (`Elab.Fp.evalInt`), each in the range of the type of
its parameter. Then a call of the function, with enough fuel, returns `v`
and leaves the memory as it was (`After`), or there was no room for an
object or a frame. -/
theorem fp_correct (hd : DmOk ctx.dm) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {name : String} (hu : name ∈ used)
    {k : IntKind} {ks : List IntKind} (hs : (name, k, ks) ∈ sigs) {args : List Int} {v : Int}
    (hlen : args.length = ks.length) (hr : ∀ x ∈ ks.zip args, ctx.dm.inRange x.1 x.2)
    (hv : Elab.Fp.evalInt name args = some (k, v)) :
    ∃ p, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some p ∧ ∀ m, Base ctx m → ∃ N,
      (∀ f, N ≤ f → callFun ctx f (.function (.int k) (ks.map .int) false) (.ptr p)
        (List.zipWith Value.int ks args) m = .error .outOfMemory) ∨
      ∃ m', (∀ f, N ≤ f → callFun ctx f (.function (.int k) (ks.map .int) false) (.ptr p)
        (List.zipWith Value.int ks args) m = .ok (.int k v, m')) ∧ After m m' := by
  obtain ⟨p, hp, hc⟩ := sigs_calls hd hl hs hu
  refine ⟨p, hp, fun m hb => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := args_conc hd [] ks args hlen (sigs_kinds _ hs) hr
  have hval : (wrapS name k ks).val (List.zipWith toV ks args) = toV k v := by
    simp only [wrapS, h2, hv]
  have := hc m m.frames [] [] m (.start hb) (List.zipWith toV ks args)
    ⟨h3, h4, v, by rw [h2]; exact hv⟩ h4
  rw [h1, hval, toV_conc [] hv] at this
  obtain ⟨N, h | ⟨r, m', h, rfl, -, h'⟩⟩ := this
  · exact ⟨N, .inl h⟩
  · exact ⟨N, .inr ⟨m', h, h'.done rfl⟩⟩

end safecc.Front.Fp
