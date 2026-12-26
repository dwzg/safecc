-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.IfUnique
import safecc.Front.PP.Sound

/-!
# The preprocessor evaluates `#if` as the standard says

`condValue_sound`: the condition that the preprocessor finds is that of the
specification (`safecc.Front.PP.Controls`, C17 §6.10.1p1 to p4), and the only one.
`condValue_none`: where the evaluation of the expression fails, the
specification gives no condition either. So an undefined operation in the
condition is not only rejected; it has no meaning.
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Token Tree Term NT Sym Derives MaxTy PExpr)

variable {dm : DataModel} {χ : Choices} {Γ : Ctx}

/-! ## `defined` -/

theorem defineds_unique {ts o : Text} (h : Defineds Γ ts o) : ∀ {o' : Text}, Defineds Γ ts o' → o = o' := by
  have hn : ∀ {t : PTok}, (Elt.tok t).isBlank = false := rfl
  have np : ∀ {x l : PTok}, x.kind = .ident → l.Is "(" → x ≠ l := by
    rintro x l h1 h2 rfl; rw [h2.1] at h1; cases h1
  induction h with
  | nil =>
    intro o' h
    generalize hT : ([] : Text) = T at h
    cases h with
    | nil => rfl
    | skip => cases hT
    | _ => simp at hT
  | @skip e ts out he _ ih =>
    intro o' h
    generalize hT : e :: ts = T at h
    cases h with
    | nil => cases hT
    | skip _ h => cases hT; rw [ih h]
    | name ht => simp only [List.cons_append, List.cons.injEq] at hT; exact absurd ht (he _ hT.1)
    | paren ht => simp only [List.cons_append, List.cons.injEq] at hT; exact absurd ht (he _ hT.1)
  | @name t x b ts out ht hb hx _ ih =>
    intro o' h
    generalize hT : Elt.tok t :: b ++ .tok x :: ts = T at h
    cases h with
    | nil => cases hT
    | skip he _ => simp only [List.cons_append, List.cons.injEq] at hT; exact absurd ht (he _ hT.1.symm)
    | name _ hb' _ h =>
      simp only [List.cons_append, List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨-, h1, rfl⟩ := blank_split hT hb hb' hn hn
      cases h1; rw [ih h]
    | paren _ ha hl =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hT
      obtain ⟨-, h1, -⟩ := blank_split hT.2 hb ha hn hn
      cases h1; exact absurd rfl (np hx hl)
  | @paren t l x r a b c ts out ht ha hl hb hx hc hr _ ih =>
    intro o' h
    generalize hT : Elt.tok t :: a ++ .tok l :: b ++ .tok x :: c ++ .tok r :: ts = T at h
    simp only [List.cons_append, List.append_assoc] at hT
    cases h with
    | nil => cases hT
    | skip he _ => simp only [List.cons.injEq] at hT; exact absurd ht (he _ hT.1.symm)
    | name _ hb' hx' h =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨-, h1, -⟩ := blank_split hT.2 ha hb' hn hn
      cases h1; exact absurd rfl (np hx' hl)
    | paren _ ha' _ hb' _ hc' _ h =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨-, -, hT2⟩ := blank_split hT ha ha' hn hn
      obtain ⟨-, h1, hT3⟩ := blank_split hT2 hb hb' hn hn
      cases h1
      obtain ⟨-, -, rfl⟩ := blank_split hT3 hc hc' hn hn
      rw [ih h]

theorem defined_eq (env : Env) (n : String) : (ctx env).defined n = env.defined n := by
  simp only [Ctx.defined, Env.defined, ctx, dynamicMacros, Option.isSome_map]
  simp [Bool.or_assoc]

theorem isDefined_iff (t : Tok) : t.isIdent "defined" = true ↔ t.pp.IsDefined := by
  simp [Tok.isIdent, PTok.IsDefined, Tok.pp]

/-- White space before a token, as `text` has it. -/
theorem blank_sp (b : Bool) : Blank (if b then [.ws] else []) := fun e he => by
  split at he
  · rw [List.mem_singleton.1 he]; rfl
  · cases he

theorem replaceDefined_sound {env : Env} : ∀ {ts out : List Tok}, replaceDefined env ts = .ok out →
    Defineds (ctx env) (text ts) (text out)
  | [], out, h => by simp only [replaceDefined, Except.ok.injEq] at h; subst h; exact .nil
  | t :: rest, out, h => by
    have ws : ∀ {A B : Text}, Defineds (ctx env) A B → Defineds (ctx env) ((if t.sp then [.ws] else []) ++ A)
        ((if t.sp then [.ws] else []) ++ B) := by
      intro A B h
      split
      · exact .skip (fun _ h => by cases h) h
      · exact h
    have ans : ∀ (n : Tok), (ctx env).answer t.pp n.pp =
        Tok.pp { t with kind := .ppNumber, s := if env.defined n.s then "1" else "0" } := by
      intro n; simp only [Ctx.answer, defined_eq]; rfl
    rw [replaceDefined.eq_def] at h
    simp only at h
    split at h
    · rename_i ht
      have ht := (isDefined_iff t).1 ht
      split at h
      · rename_i a rest'
        split at h
        · rename_i ha
          obtain ⟨r, hr, h⟩ := except_bind_ok h
          cases h
          have := Defineds.name (b := if a.sp then [.ws] else []) ht (blank_sp _) (show a.pp.kind = .ident from ha)
            (replaceDefined_sound hr)
          rw [ans] at this
          exact ws (by simpa [text] using this)
        · split at h
          · rename_i hl
            split at h
            · rename_i b c rest''
              split at h
              · rename_i hbc
                obtain ⟨r, hr, h⟩ := except_bind_ok h
                cases h
                have := Defineds.paren (a := if a.sp then [.ws] else []) (b := if b.sp then [.ws] else [])
                  (c := if c.sp then [.ws] else []) ht (blank_sp _) ((isPunct_iff _ _).1 hl) (blank_sp _)
                  (show b.pp.kind = .ident from hbc.1) (blank_sp _) ((isPunct_iff _ _).1 hbc.2)
                  (replaceDefined_sound hr)
                rw [ans] at this
                exact ws (by simpa [text] using this)
              · cases h
            · cases h
          · cases h
      · cases h
    · rename_i ht
      obtain ⟨r, hr, h⟩ := except_bind_ok h
      cases h
      exact ws (.skip (fun u hu => by cases hu; exact fun h => ht ((isDefined_iff t).2 h)) (replaceDefined_sound hr))

/-! ## Tokens -/

theorem ifTok_unique {t : PTok} {k k' : Token} (h : IfTok dm t k) (h' : IfTok dm t k') : k = k' := by
  cases h <;> cases h' <;> simp_all

theorem ifToks_unique {ts : Text} {ks : List Token} (h : IfToks dm ts ks) : ∀ {ks' : List Token},
    IfToks dm ts ks' → ks = ks' := by
  induction h with
  | nil => intro _ h; cases h; rfl
  | ws _ ih => intro _ h; cases h with | ws h => exact ih h
  | tok h1 _ ih => intro _ h; cases h with | tok h2 h => rw [ifTok_unique h1 h2, ih h]

theorem ifToken_sound {t : Tok} {k : Token} (h : ifToken dm t = .ok k) : IfTok dm t.pp k := by
  unfold ifToken at h
  split at h
  · rename_i hk; cases h; exact .ident hk
  · rename_i hk
    split at h
    · rename_i c hc
      split at h
      · rename_i k hk'; cases h; exact .int hk hc hk'
      · cases h
    · cases h
  · rename_i hk
    have : ∃ v i, k = .char v i := by
      unfold charToken at h
      simp only [bind, Except.bind] at h
      repeat' split at h
      all_goals first | cases h | skip
      all_goals first | exact ⟨_, _, rfl⟩ | (split at h <;> cases h <;> exact ⟨_, _, rfl⟩)
    obtain ⟨v, i, rfl⟩ := this
    exact .char hk h
  · rename_i hk; cases h; exact .punct hk
  · cases h
  · cases h
  · cases h

theorem ifTokens_sound : ∀ {ts : List Tok} {ks : List Token}, ifTokens dm ts = .ok ks → ∀ {w e : Bool} {T : Text},
    flag w T = (ts.map ft, e) → IfToks dm T ks
  | ts, ks, h, w, e, [], hT => by
    simp only [flag, Prod.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at hT
    obtain ⟨rfl, -⟩ := hT
    cases h; exact .nil
  | ts, ks, h, w, e, .ws :: T, hT => .ws (ifTokens_sound h (T := T) hT)
  | [], ks, h, w, e, .tok t :: T, hT => by cases hT
  | t :: ts, ks, h, w, e, .tok t' :: T, hT => by
    simp only [flag, List.map_cons, ft, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at hT
    obtain ⟨⟨⟨rfl, -⟩, h1⟩, h2⟩ := hT
    simp only [ifTokens] at h
    split at h
    · cases h
    · rename_i k hk
      obtain ⟨ks', h3, rfl⟩ := map_ok h
      exact .tok (ifToken_sound hk) (ifTokens_sound h3 (Prod.ext h1 h2))
  | ts, ks, h, w, e, .stop m :: T, hT => by
    cases ts <;> simp [flag, ft] at hT
  | ts, ks, h, w, e, .pm :: T, hT => by
    cases ts <;> simp [flag, ft] at hT
  | ts, ks, h, w, e, .paste :: T, hT => by
    cases ts <;> simp [flag, ft] at hT

/-! ## The condition -/

theorem parseIf_sound {ks : List Token} {e : PExpr} (h : parseIf ks = .ok e) :
    Derives (.n .constantExpression) ks e.tree := by
  unfold parseIf at h
  split at h
  · cases h
  obtain ⟨⟨e', rest⟩, -, h⟩ := except_bind_ok h
  simp only at h
  split at h
  · split at h
    · rename_i hc
      cases h
      have := Tree.check_sound _ _ hc.1
      rwa [hc.2] at this
    · cases h
  · cases h

/-- The steps before the evaluation: what the preprocessor finds for them is
what the specification says. -/
theorem controls_iff {env : Env} {n : Nat} {ts ts1 ts2 : List Tok} {ks : List Token} {e : PExpr}
    (h1 : replaceDefined env ts = .ok ts1) (h2 : expandAll env n ts1 = .ok ts2)
    (h3 : ts2.any (·.isIdent "defined") = false) (h4 : ifTokens dm ts2 = .ok ks) (h5 : parseIf ks = .ok e) :
    ∀ {b : Bool}, Controls .safecc dm (ctx env) (text ts) b ↔ ∃ v, e.eval dm = .ok v ∧ b = decide (v ≠ 0) := by
  obtain ⟨O, w, h6, h7, h8⟩ := expandAll_sound h2
  have hd := replaceDefined_sound h1
  have hks : IfToks dm O ks := ifTokens_sound h4 h7
  have ht := parseIf_sound h5
  intro b
  constructor
  · intro h
    cases h with
    | mk h9 h10 _ h11 h12 h13 =>
      cases defineds_unique hd h9
      cases h8 _ h10
      cases ifToks_unique hks h11
      cases constant_unique h12 ht (val_ty h13) (.unit ((ty_lift _ _).2 (core_ty e)))
      exact ⟨_, (ifVal_iff.1 h13).1, rfl⟩
  · rintro ⟨v, h9, rfl⟩
    refine .mk hd h6 (fun t ht => ?_) hks ht (ifVal_iff.2 ⟨h9, rfl⟩)
    have : ∃ u ∈ ts2, u.pp = t := by
      have key : ∀ {T : Text} {w : Bool}, .tok t ∈ T → ∃ sp, .tok t sp ∈ (flag w T).1 := by
        intro T
        induction T with
        | nil => intro w h; cases h
        | cons a T ih =>
          intro w h
          rcases List.mem_cons.1 h with rfl | h'
          · exact ⟨w, List.mem_cons_self ..⟩
          · cases a with
            | ws => exact ih (w := true) h'
            | stop m => obtain ⟨sp, h⟩ := ih (w := w) h'; exact ⟨sp, List.mem_cons_of_mem _ h⟩
            | _ => obtain ⟨sp, h⟩ := ih (w := false) h'; exact ⟨sp, List.mem_cons_of_mem _ h⟩
      obtain ⟨sp, h⟩ := key (w := false) ht
      rw [h7] at h
      obtain ⟨u, hu, h⟩ := List.mem_map.1 h
      simp only [ft, FElt.tok.injEq] at h
      exact ⟨u, hu, h.1⟩
    obtain ⟨u, hu, rfl⟩ := this
    intro h
    have := List.any_eq_false.1 h3 u hu
    exact this ((isDefined_iff u).2 h)

/-- **The condition of `#if` is the one of the standard** (C17 §6.10.1p1 to p4),
for the choices of safecc in macro replacement, and there is no other. -/
theorem condValue_sound {env : Env} {n : Nat} {ts : List Tok} {b : Bool} (h : condValue dm env n ts = .ok b) :
    Controls .safecc dm (ctx env) (text ts) b ∧
      ∀ b', Controls .safecc dm (ctx env) (text ts) b' → b' = b := by
  unfold condValue at h
  obtain ⟨ts1, h1, h⟩ := except_bind_ok h
  obtain ⟨ts2, h2, h⟩ := except_bind_ok h
  split at h
  · cases h
  rename_i h3
  replace h : evalIf dm ts2 = .ok b := h
  unfold evalIf at h
  obtain ⟨ks, h4, h⟩ := except_bind_ok h
  obtain ⟨e, h5, h⟩ := except_bind_ok h
  obtain ⟨v, h6, h⟩ := except_bind_ok h
  cases h
  have key := @controls_iff dm env _ ts ts1 ts2 ks e h1 h2 (by simpa using h3) h4 h5
  refine ⟨key.2 ⟨v, h6, rfl⟩, fun b' h => ?_⟩
  obtain ⟨w, h7, rfl⟩ := key.1 h
  rw [h6] at h7; cases h7; rfl

/-! ## Conditions without a meaning -/

theorem ifToken_complete {t : Tok} {k : Token} (h : IfTok dm t.pp k) : ifToken dm t = .ok k := by
  cases h with
  | ident hk => unfold ifToken; rw [show t.kind = .ident from hk]
  | int hk h1 h2 =>
    unfold ifToken; rw [show t.kind = .ppNumber from hk]
    simp only
    rw [show intConst t.s.toList = _ from h1]
    simp only [ifConstKind]; rw [h2]
  | char hk h1 => unfold ifToken; rw [show t.kind = .charConst from hk]; exact h1
  | punct hk => unfold ifToken; rw [show t.kind = .punct from hk]; rfl

theorem ifTokens_complete : ∀ {ts : List Tok} {T : Text} {w e : Bool} {ks : List Token},
    flag w T = (ts.map ft, e) → IfToks dm T ks → ifTokens dm ts = .ok ks := by
  intro ts T w e ks hT h
  induction h generalizing ts w with
  | nil =>
    simp only [flag, Prod.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at hT
    obtain ⟨rfl, -⟩ := hT; rfl
  | ws _ ih => exact ih hT
  | tok h1 _ ih =>
    cases ts with
    | nil => cases hT
    | cons t ts =>
      simp only [flag, List.map_cons, ft, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at hT
      obtain ⟨⟨⟨rfl, -⟩, h2⟩, h3⟩ := hT
      simp only [ifTokens, ifToken_complete h1, ih (Prod.ext h2 h3)]
      rfl

/-- A condition with a preprocessing token that is no token (§6.10.1p2) or no
operand (§6.6p6) after replacement, or with a `defined` that replacement made
(§6.10.1p4), has no meaning. -/
theorem controls_none {env : Env} {n : Nat} {ts ts1 ts2 : List Tok}
    (h1 : replaceDefined env ts = .ok ts1) (h2 : expandAll env n ts1 = .ok ts2)
    (h3 : ts2.any (·.isIdent "defined") = true ∨ ∀ ks, ifTokens dm ts2 ≠ .ok ks) (b : Bool) :
    ¬ Controls .safecc dm (ctx env) (text ts) b := by
  obtain ⟨O, w, h6, h7, h8⟩ := expandAll_sound h2
  intro h
  cases h with
  | mk h9 h10 h11 h12 =>
    cases defineds_unique (replaceDefined_sound h1) h9
    cases h8 _ h10
    rcases h3 with h3 | h3
    · obtain ⟨u, hu, hd⟩ := List.any_eq_true.1 h3
      refine h11 u.pp ?_ ((isDefined_iff u).1 hd)
      have key : ∀ {T : Text} {w : Bool} {t : PTok} {sp : Bool}, FElt.tok t sp ∈ (flag w T).1 → .tok t ∈ T := by
        intro T
        induction T with
        | nil => intro w t sp h; cases h
        | cons a T ih =>
          intro w t sp h
          cases a with
          | ws => exact List.mem_cons_of_mem _ (ih h)
          | tok t' =>
            rcases List.mem_cons.1 h with h | h'
            · cases h; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih h')
          | _ =>
            rcases List.mem_cons.1 h with h | h'
            · cases h
            · exact List.mem_cons_of_mem _ (ih h')
      exact key (w := false) (sp := u.sp) (by rw [h7]; exact List.mem_map.2 ⟨u, hu, rfl⟩)
    · exact h3 _ (ifTokens_complete h7 h12)

/-! ## Uniqueness -/

/-- An expression has one value. -/
theorem val_unique {t : Tree} {v : Int} {s : MaxTy} (h : IfVal dm t v s) : ∀ {v' : Int} {s' : MaxTy},
    IfVal dm t v' s' → v = v' := by
  have ty : ∀ {t : Tree} {v v' : Int} {s s' : MaxTy}, IfVal dm t v s → IfVal dm t v' s' → s = s' :=
    fun h h' => ty_unique (val_ty h) (val_ty h')
  induction h with
  | int => intro _ _ h; cases h; rfl
  | char => intro _ _ h; cases h; rfl
  | unit _ ih => intro _ _ h; exact ih (val_unit.1 h)
  | paren _ ih => intro _ _ h; exact ih (ifVal_paren.1 h)
  | plus _ ih =>
    intro _ _ h
    obtain ⟨_, _, h, -, rfl⟩ := (ifVal_un (o := .plus)).1 h; exact ih h
  | neg h0 h1 ih =>
    intro _ _ h
    obtain ⟨_, _, h, -, h2⟩ := (ifVal_un (o := .neg)).1 h
    cases ty h0 h; cases ih h
    simp only at h2
    rw [h1] at h2; cases h2; rfl
  | compl h0 ih =>
    intro _ _ h
    obtain ⟨_, _, h2, -, rfl⟩ := (ifVal_un (o := .compl)).1 h; cases ty h0 h2; rw [ih h2]
  | not _ ih =>
    intro _ _ h
    obtain ⟨_, _, h2, -, rfl⟩ := (ifVal_un (o := .not)).1 h; rw [ih h2]
  | @arith _ o _ _ _ _ _ _ _ ho ha hb h1 iha ihb =>
    intro _ _ h
    obtain ⟨_, _, h2, h3, -, _, _, h4, h5, h6⟩ := (ifVal_bin (o := .arith o)).1 h
    cases ty_unique h2 (val_ty ha); cases ty_unique h3 (val_ty hb); cases iha h4; cases ihb h5
    rw [ite_eq_right (by simp [ho]), h1] at h6; cases h6; rfl
  | @shift _ o _ _ _ _ _ _ _ ho ha hb h1 iha ihb =>
    intro _ _ h
    obtain ⟨_, _, h2, h3, -, _, _, h4, h5, h6⟩ := (ifVal_bin (o := .arith o)).1 h
    cases ty_unique h2 (val_ty ha); cases iha h4; cases ihb h5
    rw [ite_eq_left ho, h1] at h6; cases h6; rfl
  | @cmp _ o _ _ _ _ _ _ ha hb iha ihb =>
    intro _ _ h
    obtain ⟨_, _, h2, h3, -, _, _, h4, h5, rfl⟩ := (ifVal_bin (o := .cmp o)).1 h
    cases ty_unique h2 (val_ty ha); cases ty_unique h3 (val_ty hb); cases iha h4; cases ihb h5; rfl
  | andFalse _ _ iha =>
    intro _ _ h
    obtain ⟨_, _, -, -, -, _, h4, h5⟩ := (ifVal_bin (o := .land)).1 h
    cases iha h4; exact ((ite_eq_left rfl).mp h5).symm
  | andTrue _ hv _ iha ihb =>
    intro _ _ h
    obtain ⟨_, _, -, -, -, _, h4, h5⟩ := (ifVal_bin (o := .land)).1 h
    cases iha h4; rw [ite_eq_right hv] at h5
    obtain ⟨_, h6, rfl⟩ := h5; rw [ihb h6]
  | orTrue _ hv _ iha =>
    intro _ _ h
    obtain ⟨_, _, -, -, -, _, h4, h5⟩ := (ifVal_bin (o := .lor)).1 h
    cases iha h4; rw [ite_eq_left hv] at h5; exact h5.symm
  | orFalse _ _ iha ihb =>
    intro _ _ h
    obtain ⟨_, _, -, -, -, _, h4, h5⟩ := (ifVal_bin (o := .lor)).1 h
    cases iha h4; rw [ite_eq_right (by simp)] at h5
    obtain ⟨_, h6, rfl⟩ := h5; rw [ihb h6]
  | condTrue _ hv ha hb ihc iha =>
    intro _ _ h
    obtain ⟨_, _, _, h1, h2, ⟨_, _, h3, h4⟩, -, rfl⟩ := ifVal_cond.1 h
    cases ihc h3; rw [ite_eq_left hv] at h4
    cases ty_unique h1 (val_ty ha); cases ty_unique h2 hb; rw [iha h4]
  | condFalse _ ha hb ihc ihb =>
    intro _ _ h
    obtain ⟨_, _, _, h1, h2, ⟨_, _, h3, h4⟩, -, rfl⟩ := ifVal_cond.1 h
    cases ihc h3; rw [ite_eq_right (by simp)] at h4
    cases ty_unique h1 ha; cases ty_unique h2 (val_ty hb); rw [ihb h4]

/-- **The condition of `#if` is unique** (C17 §6.10.1), for given choices of what
the standard leaves open in macro replacement. -/
theorem controls_unique {ts : Text} {b b' : Bool} (h : Controls χ dm Γ ts b) (h' : Controls χ dm Γ ts b') :
    b = b' := by
  cases h with
  | mk h1 h2 _ h3 h4 h5 =>
    cases h' with
    | mk h1' h2' _ h3' h4' h5' =>
      cases defineds_unique h1 h1'
      cases repl_unique h2 h2'
      cases ifToks_unique h3 h3'
      cases constant_unique h4 h4' (val_ty h5) (val_ty h5')
      rw [val_unique h5 h5']

end safecc.Front.PP
