-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Token
import safecc.Front.PP.Flag

/-!
# Translation phases 5 to 7, specified

What tokens the preprocessing tokens of a translation unit become (C17 §5.1.1.2p1(5) to (7), §6.4p1).
`Phase7 dm ps ts` is written from §6.4.1, §6.4.2, §6.4.4, §6.4.5 and §6.4.6; `safecc.Front.tokens` computes it
(`tokens_iff`).

* **Escape sequences** (`CChars`). An octal or hexadecimal one is the longest sequence of characters that
  can be one (§6.4.4.4p7), an octal one of at most three digits (p1).
* **Constants.** The type of an integer constant is the first of the list of §6.4.4.1p5
  (`intConstKinds`, the table there) that can represent its value (`IntType`). A floating constant keeps its spelling:
  its value is that of `safecc.Front.Elab.Fp.literal`, by which the semantics reads it.
* **Implementation-defined**, by J.3.4 and the header of `safecc.Front.Token`: the execution character
  set (UTF-8, UTF-16 and code points), the value of a character constant of several characters, and
  that string literals of different encoding prefixes are not concatenated (§6.4.5p5).
* A preprocessing token that has not the form of a token has none (§6.4p2), so the relation does not hold of
  the text.
-/

namespace safecc.Front

open safecc.C

/-! ## Characters and escape sequences (§6.4.4.4, §6.4.5) -/

/-- The characters `cs` between the quotes are the c-chars or s-chars `us` (§6.4.4.4p1, §6.4.5p1): each
a character, by its code point, or (`true`) the number of a numeric escape sequence. -/
inductive CChars : List Char → List (Bool × Nat) → Prop
  | nil : CChars [] []
  /-- Any character but a backslash (a quote or a new-line cannot stand there, §6.4). -/
  | char {c : Char} {cs : List Char} {us : List (Bool × Nat)} : c ≠ '\\' → CChars cs us →
      CChars (c :: cs) ((false, c.toNat) :: us)
  /-- §6.4.4.4p3, §5.2.2: a simple escape sequence. -/
  | simple {c : Char} {v : Nat} {cs : List Char} {us : List (Bool × Nat)} : simpleEscape c = some v →
      CChars cs us → CChars ('\\' :: c :: cs) ((false, v) :: us)
  /-- §6.4.4.4p5, p7: up to three octal digits, as many as there are. -/
  | octal {ds cs : List Char} {v : Nat} {us : List (Bool × Nat)} : ds ≠ [] → ds.length ≤ 3 →
      digitsVal 8 ds = some v → (ds.length = 3 ∨ ∀ c ∈ cs.head?, digitVal 8 c = none) → CChars cs us →
      CChars ('\\' :: (ds ++ cs)) ((true, v) :: us)
  /-- §6.4.4.4p6, p7: all hexadecimal digits that there are, one at least. -/
  | hex {ds cs : List Char} {v : Nat} {us : List (Bool × Nat)} : ds ≠ [] → digitsVal 16 ds = some v →
      (∀ c ∈ cs.head?, digitVal 16 c = none) → CChars cs us →
      CChars ('\\' :: 'x' :: (ds ++ cs)) ((true, v) :: us)
  /-- §6.4.3: a universal character name, of four or eight hexadecimal digits. -/
  | ucn {u : Char} {ds cs : List Char} {v : Nat} {us : List (Bool × Nat)} :
      (u = 'u' ∧ ds.length = 4 ∨ u = 'U' ∧ ds.length = 8) → digitsVal 16 ds = some v → ucnOk v = true →
      CChars cs us → CChars ('\\' :: u :: (ds ++ cs)) ((false, v) :: us)

theorem digits_all {b : Nat} {ds : List Char} {a v : Nat}
    (h : ds.foldl (fun acc c => do let a ← acc; let d ← digitVal b c; pure (a * b + d)) (some a) = some v) :
    ∀ d ∈ ds, (digitVal b d).isSome = true := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons] at h
    cases hd : digitVal b d with
    | none =>
      rw [hd] at h
      have : ∀ (l : List Char), l.foldl (fun acc c => do let a ← acc; let d ← digitVal b c; pure (a * b + d))
          (none : Option Nat) = none := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      simp only [bind, Option.bind] at h
      exact absurd ((this ds).symm.trans h) (by simp)
    | some w =>
      rw [hd] at h
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp [hd]
      · exact ih h c hc

theorem digits_some {b : Nat} {ds : List Char} (h : ∀ d ∈ ds, (digitVal b d).isSome = true) (a : Nat) :
    ∃ v, ds.foldl (fun acc c => do let a ← acc; let d ← digitVal b c; pure (a * b + d)) (some a) = some v := by
  induction ds generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons d ds ih =>
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h d (by simp))
    simp only [List.foldl_cons, hw]
    exact ih (fun c hc => h c (by simp [hc])) _

/-- The digits that a list begins with. -/
theorem takeWhile_digits {b : Nat} {ds cs : List Char} (h : ∀ d ∈ ds, (digitVal b d).isSome = true)
    (hc : ∀ c ∈ cs.head?, digitVal b c = none) :
    (ds ++ cs).takeWhile (fun d => (digitVal b d).isSome) = ds := by
  induction ds with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp [hc c (by simp)]
  | cons d ds ih =>
    simp only [List.cons_append, List.takeWhile, h d (by simp)]
    rw [ih (fun c hc => h c (by simp [hc]))]

theorem map_ok' {α β : Type} {f : α → β} {x : Except String α} {b : β} (h : x.map f = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, by simpa [Except.map] using h⟩

/-- The digits in front are all digits, and no other one follows. -/
theorem digits_front (b : Nat) (r : List Char) :
    let ds := r.takeWhile fun d => (digitVal b d).isSome
    r = ds ++ r.drop ds.length ∧ ∀ c ∈ (r.drop ds.length).head?, digitVal b c = none := by
  induction r with
  | nil => simp
  | cons c r ih =>
    simp only [List.takeWhile]
    cases h : (digitVal b c).isSome with
    | true => exact ⟨by simpa using ih.1, by simpa using ih.2⟩
    | false => simp at h; simp [h]

/-- The same for at most three octal digits. -/
theorem octal_front (r : List Char) :
    let ds := (r.take 3).takeWhile fun d => (digitVal 8 d).isSome
    r = ds ++ r.drop ds.length ∧ ds.length ≤ 3 ∧
      (ds.length = 3 ∨ ∀ c ∈ (r.drop ds.length).head?, digitVal 8 c = none) := by
  match r with
  | [] => simp
  | [a] => cases ha : digitVal 8 a <;> simp [List.takeWhile, ha]
  | [a, b] => cases ha : digitVal 8 a <;> cases hb : digitVal 8 b <;> simp [List.takeWhile, ha, hb]
  | a :: b :: c :: r =>
    cases ha : digitVal 8 a <;> cases hb : digitVal 8 b <;> cases hc : digitVal 8 c <;>
      simp [List.takeWhile, ha, hb, hc]

theorem octal_take {ds cs : List Char} (h : ∀ d ∈ ds, (digitVal 8 d).isSome = true) (hl : ds.length ≤ 3)
    (hm : ds.length = 3 ∨ ∀ c ∈ cs.head?, digitVal 8 c = none) :
    ((ds ++ cs).take 3).takeWhile (fun d => (digitVal 8 d).isSome) = ds := by
  match ds, h, hl, hm with
  | [], _, _, hm =>
    cases cs with
    | nil => rfl
    | cons c cs => simp [hm.resolve_left (by simp) c (by simp)]
  | [a], h, _, hm =>
    cases cs with
    | nil => simp [List.takeWhile, h a (by simp)]
    | cons c cs => simp [List.takeWhile, h a (by simp), hm.resolve_left (by simp) c (by simp)]
  | [a, b], h, _, hm =>
    cases cs with
    | nil => simp [List.takeWhile, h a (by simp), h b (by simp)]
    | cons c cs => simp [List.takeWhile, h a (by simp), h b (by simp), hm.resolve_left (by simp) c (by simp)]
  | [a, b, c], h, _, _ => simp [List.takeWhile, h a (by simp), h b (by simp), h c (by simp)]
  | _ :: _ :: _ :: _ :: _, _, hl, _ => simp at hl

theorem decode_sound {n : Nat} : ∀ {cs : List Char} {us : List (Bool × Nat)},
    decodeUnits n cs = .ok us → CChars cs us := by
  induction n with
  | zero => intro cs us h; simp [decodeUnits] at h
  | succ n ih =>
    intro cs us h
    unfold decodeUnits at h
    split at h
    · cases ‹n + 1 = 0›
    · cases h; exact .nil
    · rename_i n' c r he
      cases he
      split at h
      · obtain ⟨us, h1, rfl⟩ := map_ok' h
        exact .simple ‹_› (ih h1)
      · split at h
        · rename_i hx; subst hx
          simp only at h
          split at h
          · split at h
            · cases h
            · rename_i v hv hd
              obtain ⟨us, h1, rfl⟩ := map_ok' h
              obtain ⟨h2, h3⟩ := digits_front 16 r
              have := CChars.hex (cs := r.drop (r.takeWhile fun d => (digitVal 16 d).isSome).length)
                (by simpa using hd) hv h3 (ih h1)
              rwa [← h2] at this
          · cases h
        · split at h
          · rename_i hx
            have go : ∀ (k : Nat), (c = 'u' ∧ k = 4 ∨ c = 'U' ∧ k = 8) →
                (match digitsVal 16 (r.take k) with
                  | some v =>
                    if (r.take k).length ≠ k then .error "literal: short universal character name"
                    else if !ucnOk v then
                      .error "literal: a universal character name for a character it may not name \
                        (C17 6.4.3p2)"
                    else (decodeUnits n (r.drop k)).map ((false, v) :: ·)
                  | none => .error "literal: bad universal character name" : Except String (List (Bool × Nat))) =
                .ok us →
                CChars ('\\' :: c :: r) us := by
              intro k hk h
              split at h
              · rename_i v hv
                split at h
                · cases h
                · split at h
                  · cases h
                  · rename_i hl hu
                    obtain ⟨us, h1, rfl⟩ := map_ok' h
                    have hl : (r.take k).length = k := by simpa using hl
                    have := CChars.ucn (u := c) (cs := r.drop k) (ds := r.take k) (by
                      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact .inl ⟨rfl, hl⟩
                      · exact .inr ⟨rfl, hl⟩) hv (by simpa using hu) (ih h1)
                    rwa [List.take_append_drop] at this
              · cases h
            rcases hx with rfl | rfl
            · exact go 4 (.inl ⟨rfl, rfl⟩) h
            · exact go 8 (.inr ⟨rfl, rfl⟩) h
          · simp only at h
            split at h
            · split at h
              · cases h
              · rename_i v hv hd
                obtain ⟨us, h1, rfl⟩ := map_ok' h
                obtain ⟨h2, h3, h4⟩ := octal_front (c :: r)
                have := CChars.octal (by simpa using hd) h3 hv h4 (ih h1)
                rwa [← h2] at this
            · cases h
    · rename_i n' c r hn he
      cases he
      split at h
      · cases h
      · obtain ⟨us, h1, rfl⟩ := map_ok' h
        exact .char ‹_› (ih h1)

theorem simple_octal {c : Char} (h : (digitVal 8 c).isSome = true) :
    simpleEscape c = none ∧ c ≠ 'x' ∧ c ≠ 'u' ∧ c ≠ 'U' ∧ c ≠ '\\' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold simpleEscape; split <;> first | rfl | (exact absurd h (by decide))
  all_goals rintro rfl; exact absurd h (by decide)

theorem decode_complete {cs : List Char} {us : List (Bool × Nat)} (h : CChars cs us) :
    ∀ {n : Nat}, cs.length < n → decodeUnits n cs = .ok us := by
  induction h with
  | nil => intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩; simp [decodeUnits]
  | char hc _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [decodeUnits, ite_eq_right hc, ih (by simp at hn; omega)]
    · rfl
    · intro _ _ he _; exact hc he
  | simple hv _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [decodeUnits, hv, ih (by simp at hn; omega)]
    rfl
  | @octal ds cs v us hne hl hv hm _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd := digits_all hv
    have ht := octal_take hd hl hm
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds =>
      obtain ⟨h1, h2, h3, h4, -⟩ := simple_octal (hd d (by simp))
      rw [List.cons_append] at ht ⊢
      rw [decodeUnits, h1]
      simp only [h2, h3, h4, or_self, ite_false, ht, hv]
      rw [show (d :: (ds ++ cs)).drop (d :: ds).length = cs by simp]
      rw [ih (by simp at hn; omega)]
      rfl
  | @hex ds cs v us hne hv hm _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ht := takeWhile_digits (digits_all hv) hm
    rw [decodeUnits, show simpleEscape 'x' = none by rfl]
    simp only [ite_true, ht, hv]
    rw [ite_eq_right (by simpa using hne), show (ds ++ cs).drop ds.length = cs by simp,
      ih (by simp at hn; omega)]
    rfl
  | @ucn u ds cs v us hu hv ho _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases hu with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · rw [decodeUnits, show simpleEscape 'u' = none by rfl]
      have h1 : (ds ++ cs).take 4 = ds := by rw [← hl]; simp
      have h2 : (ds ++ cs).drop 4 = cs := by rw [← hl]; simp
      simp only [show ('u' = 'x') = False by simp, ite_false, true_or, ite_true, h1, h2, hv]
      rw [ite_eq_right (by simp [hl]), ite_eq_right (by simp [ho]), ih (by simp at hn; omega)]
      rfl
    · rw [decodeUnits, show simpleEscape 'U' = none by rfl]
      have h1 : (ds ++ cs).take 8 = ds := by rw [← hl]; simp
      have h2 : (ds ++ cs).drop 8 = cs := by rw [← hl]; simp
      simp only [show ('U' = 'x') = False by simp, show ('U' = 'u') = False by simp, ite_false, or_true,
        ite_true, h1, h2, hv]
      rw [ite_eq_right (by simp [hl]), ite_eq_right (by simp [ho]), ih (by simp at hn; omega)]
      rfl

theorem decode_iff {cs : List Char} {us : List (Bool × Nat)} {n : Nat} (hn : cs.length < n) :
    decodeUnits n cs = .ok us ↔ CChars cs us :=
  ⟨decode_sound, fun h => decode_complete h hn⟩

/-! ## Integer constants (§6.4.4.1) -/

/-- `long-suffix` and `long-long-suffix`, if any, by the number of `l`s (§6.4.4.1p1). -/
inductive LongSuffix : List Char → Nat → Prop
  | none : LongSuffix [] 0
  | l : LongSuffix ['l'] 1
  | L : LongSuffix ['L'] 1
  | ll : LongSuffix ['l', 'l'] 2
  | LL : LongSuffix ['L', 'L'] 2

/-- `integer-suffix`, if any: whether it has `u`, and the number of `l`s. -/
inductive IntSuffix : List Char → Bool → Nat → Prop
  | long {s : List Char} {l : Nat} : LongSuffix s l → IntSuffix s false l
  | unsigned {s : List Char} {l : Nat} {u : Char} : u = 'u' ∨ u = 'U' → LongSuffix s l → IntSuffix (u :: s) true l
  | behind {s : List Char} {l : Nat} {u : Char} : u = 'u' ∨ u = 'U' → LongSuffix s l → IntSuffix (s ++ [u]) true l

/-- `s` spells the integer constant `c` (§6.4.4.1p1, p4): its value by its digits. -/
inductive IntSpelled : List Char → IntConst → Prop
  | decimal {d : Char} {ds suf : List Char} {v l : Nat} {u : Bool} : d ≠ '0' →
      digitsVal 10 (d :: ds) = some v → IntSuffix suf u l →
      IntSpelled (d :: ds ++ suf) { value := v, unsigned := u, longs := l, decimal := true }
  | octal {ds suf : List Char} {v l : Nat} {u : Bool} : digitsVal 8 ('0' :: ds) = some v → IntSuffix suf u l →
      IntSpelled ('0' :: ds ++ suf) { value := v, unsigned := u, longs := l, decimal := false }
  | hex {x : Char} {ds suf : List Char} {v l : Nat} {u : Bool} : x = 'x' ∨ x = 'X' → ds ≠ [] →
      digitsVal 16 ds = some v → IntSuffix suf u l →
      IntSpelled ('0' :: x :: ds ++ suf) { value := v, unsigned := u, longs := l, decimal := false }

theorem suffix_sound {s : List Char} {u : Bool} {l : Nat} (h : intSuffix s = some (u, l)) :
    IntSuffix s u l := by
  unfold intSuffix at h
  have longs : ∀ {r : List Char} {l : Nat}, (match r with
      | [] => some 0
      | ['l'] | ['L'] => some 1
      | ['l', 'l'] | ['L', 'L'] => some 2
      | _ => none : Option Nat) = some l → LongSuffix r l := by
    intro r l h
    split at h <;> cases h <;> constructor
  simp only at h
  split at h
  · obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact .unsigned (.inl rfl) (longs h1)
  · obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact .unsigned (.inr rfl) (longs h1)
  · split at h
    · rename_i r hr
      obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
      rw [show s = r.reverse ++ ['u'] by rw [← List.reverse_reverse s, hr]; simp]
      exact .behind (.inl rfl) (longs h1)
    · rename_i r hr
      obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
      rw [show s = r.reverse ++ ['U'] by rw [← List.reverse_reverse s, hr]; simp]
      exact .behind (.inr rfl) (longs h1)
    · obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact .long (longs h1)

theorem suffix_iff {s : List Char} {u : Bool} {l : Nat} : intSuffix s = some (u, l) ↔ IntSuffix s u l := by
  refine ⟨suffix_sound, fun h => ?_⟩
  cases h with
  | long h => cases h <;> rfl
  | unsigned hu h => rcases hu with rfl | rfl <;> cases h <;> rfl
  | behind hu h => rcases hu with rfl | rfl <;> cases h <;> rfl

theorem suffix_digit {s : List Char} {u : Bool} {l b : Nat} (hb : b = 8 ∨ b = 10 ∨ b = 16) (h : IntSuffix s u l) :
    ∀ c ∈ s.head?, digitVal b c = none := by
  rcases hb with rfl | rfl | rfl <;>
  · cases h with
    | long h => cases h <;> simp <;> decide
    | unsigned hu h => rcases hu with rfl | rfl <;> cases h <;> simp <;> decide
    | behind hu h => rcases hu with rfl | rfl <;> cases h <;> simp <;> decide

/-- The part of `intConst` behind the prefix. -/
def intBody (base : Nat) (body : List Char) (dec : Bool) : Option IntConst :=
  let ds := body.takeWhile (fun c => (digitVal base c).isSome)
  if ds.isEmpty then none
  else do
    let v ← digitsVal base ds
    let (u, l) ← intSuffix (body.drop ds.length)
    pure { value := v, unsigned := u, longs := l, decimal := dec }

theorem intBody_iff {b : Nat} (hb : b = 8 ∨ b = 10 ∨ b = 16) {body : List Char} {dec : Bool} {c : IntConst} :
    intBody b body dec = some c ↔ ∃ ds suf v u l, body = ds ++ suf ∧ ds ≠ [] ∧ digitsVal b ds = some v ∧
      IntSuffix suf u l ∧ c = { value := v, unsigned := u, longs := l, decimal := dec } := by
  constructor
  · intro h
    unfold intBody at h
    simp only at h
    split at h
    · cases h
    · rename_i hne
      obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨u, l⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      cases h4
      exact ⟨_, _, v, u, l, (digits_front b body).1, by simpa using hne, h1, suffix_sound h3, rfl⟩
  · rintro ⟨ds, suf, v, u, l, rfl, hne, hv, hs, rfl⟩
    unfold intBody
    simp only [takeWhile_digits (digits_all hv) (suffix_digit hb hs)]
    rw [ite_eq_right (by simpa using hne), hv, show (ds ++ suf).drop ds.length = suf by simp,
      suffix_iff.2 hs]
    rfl

theorem intConst_eq (s : List Char) : intConst s = match s with
    | '0' :: 'x' :: r | '0' :: 'X' :: r => intBody 16 r false
    | '0' :: r => intBody 8 ('0' :: r) false
    | r => intBody 10 r true := by
  unfold intConst
  split
  rename_i he
  revert he
  split <;> intro he <;> cases he <;> first
    | rfl
    | (split <;> first | rfl | (cases ‹_ :: _ = _ :: _›; rfl) | (exfalso; simp_all))

theorem intConst_iff {s : List Char} {c : IntConst} : intConst s = some c ↔ IntSpelled s c := by
  rw [intConst_eq]
  constructor
  · intro h
    split at h
    · obtain ⟨ds, suf, v, u, l, rfl, h1, h2, h3, rfl⟩ := (intBody_iff (by simp)).1 h
      exact .hex (.inl rfl) h1 h2 h3
    · obtain ⟨ds, suf, v, u, l, rfl, h1, h2, h3, rfl⟩ := (intBody_iff (by simp)).1 h
      exact .hex (.inr rfl) h1 h2 h3
    · obtain ⟨ds, suf, v, u, l, h0, h1, h2, h3, rfl⟩ := (intBody_iff (by simp)).1 h
      cases ds with
      | nil => exact absurd rfl h1
      | cons d ds => cases h0; exact .octal h2 h3
    · rename_i h4 h5 h6
      obtain ⟨ds, suf, v, u, l, rfl, h1, h2, h3, rfl⟩ := (intBody_iff (by simp)).1 h
      cases ds with
      | nil => exact absurd rfl h1
      | cons d ds => exact .decimal (fun hd => h6 _ (by rw [hd]; rfl)) h2 h3
  · intro h
    cases h with
    | @decimal d ds suf v l u hd hv hs =>
      have := (intBody_iff (b := 10) (dec := true) (by simp)).2
        ⟨d :: ds, suf, v, u, l, rfl, by simp, hv, hs, rfl⟩
      split
      · rename_i he; simp only [List.cons_append, List.cons.injEq] at he; exact absurd he.1 hd
      · rename_i he; simp only [List.cons_append, List.cons.injEq] at he; exact absurd he.1 hd
      · rename_i he; simp only [List.cons_append, List.cons.injEq] at he; exact absurd he.1 hd
      · exact this
    | @octal ds suf v l u hv hs =>
      have := (intBody_iff (b := 8) (dec := false) (by simp)).2
        ⟨'0' :: ds, suf, v, u, l, rfl, by simp, hv, hs, rfl⟩
      have no : ∀ x r, x = 'x' ∨ x = 'X' → ds ++ suf ≠ x :: r := by
        intro x r hx he
        have hx' : (digitVal 8 x).isSome = false := by rcases hx with rfl | rfl <;> decide
        cases ds with
        | nil =>
          rw [List.nil_append] at he; subst he
          generalize hy : x :: r = y at hs
          cases hs with
          | long h => cases h <;> cases hy <;> rcases hx with h | h <;> cases h
          | unsigned hu _ => cases hy; rcases hx with rfl | rfl <;> rcases hu with h | h <;> cases h
          | behind hu h =>
            rcases hu with rfl | rfl <;> cases h <;> cases hy <;> rcases hx with h | h <;> cases h
        | cons d ds =>
          cases he
          rw [digits_all hv x (by simp)] at hx'; cases hx'
      split
      · rename_i r he; simp only [List.cons_append, List.cons.injEq, true_and] at he; exact absurd he (no _ _ (.inl rfl))
      · rename_i r he; simp only [List.cons_append, List.cons.injEq, true_and] at he; exact absurd he (no _ _ (.inr rfl))
      · rename_i he; cases he; exact this
      · rename_i h; exact absurd rfl (h _)
    | hex hx hne hv hs =>
      rcases hx with rfl | rfl <;>
        exact (intBody_iff (b := 16) (dec := false) (by simp)).2 ⟨_, _, _, _, _, rfl, hne, hv, hs, rfl⟩

/-- `k` is the type of the integer constant `c`: "the first of the corresponding list in which its value can be
represented" (§6.4.4.1p5). -/
def IntType (dm : DataModel) (c : IntConst) (k : IntKind) : Prop :=
  ∃ before behind, intConstKinds c = before ++ k :: behind ∧ (c.value : Int) ≤ dm.maxValue k ∧
    ∀ k' ∈ before, dm.maxValue k' < c.value

theorem intType_iff {dm : DataModel} {c : IntConst} {k : IntKind} :
    intConstKind dm c = some k ↔ IntType dm c k := by
  unfold intConstKind IntType
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨h1, a, b, h2, h3⟩
    exact ⟨a, b, h2, by simpa using h1, fun k' hk => by simpa using h3 k' hk⟩
  · rintro ⟨a, b, h2, h1, h3⟩
    exact ⟨by simpa using h1, a, b, h2, fun k' hk => by simpa using h3 k' hk⟩

/-! ## Character constants (§6.4.4.4) -/

/-- The bytes of a c-char in the execution character set: a numeric escape sequence is one byte
(§6.4.4.4p5, p6), a character has those of its UTF-8 encoding (J.3.4). -/
def cbytes : Bool × Nat → List Nat
  | (true, v) => [v]
  | (false, v) => utf8 v

/-- §6.4.4.4p9: a numeric escape sequence is in the range of the unsigned type that corresponds to one of
`bits` bits. A character is a code point. -/
def InRange (bits : Nat) (u : Bool × Nat) : Prop := if u.1 then u.2 < 2 ^ bits else u.2 ≤ 0x10FFFF

/-- `s` spells the character constant `t` (§6.4.4.4p1). -/
inductive CharSpelled (dm : DataModel) : List Char → Token → Prop
  /-- p10: of type `int`, with the value of a `char` that holds the character. -/
  | one {cs : List Char} {us : List (Bool × Nat)} {b : Nat} : CChars cs us → (∀ u ∈ us, InRange 8 u) →
      us.flatMap cbytes = [b] → CharSpelled dm ('\'' :: (cs ++ ['\'']))
        (.char (if dm.charIsSigned ∧ b ≥ 128 then (b : Int) - 256 else b) .int)
  /-- p10: "an integer character constant containing more than one character … is
  implementation-defined" (`multiChar`). -/
  | several {cs : List Char} {us : List (Bool × Nat)} : CChars cs us → (∀ u ∈ us, InRange 8 u) →
      2 ≤ (us.flatMap cbytes).length →
      CharSpelled dm ('\'' :: (cs ++ ['\''])) (.char (multiChar (us.flatMap cbytes)) .int)
  /-- p11: a wide one has the type of its prefix, and here, if it has several characters, the value of
  the last one, which that type can represent. The constraint of p9 is on each of them. -/
  | wide {p : String} {cs : List Char} {us : List (Bool × Nat)} {u : Bool × Nat} : p ∈ ["L", "u", "U"] →
      CChars cs us → (∀ u ∈ us, InRange (8 * dm.sizeOf (prefixKind p)) u) → us.getLast? = some u →
      u.2 < 2 ^ (8 * dm.sizeOf (prefixKind p)) → CharSpelled dm (p.toList ++ '\'' :: (cs ++ ['\'']))
        (.char (if dm.isSigned (prefixKind p) ∧ (u.2 : Int) > dm.maxValue (prefixKind p)
          then (u.2 : Int) - 2 ^ (8 * dm.sizeOf (prefixKind p)) else u.2) (prefixKind p))

theorem bytes_iff {us : List (Bool × Nat)} {bs : List Nat} :
    charBytes us = .ok bs ↔ (∀ u ∈ us, InRange 8 u) ∧ bs = us.flatMap cbytes := by
  induction us generalizing bs with
  | nil => simp [charBytes, eq_comm]
  | cons u us ih =>
    obtain ⟨e, v⟩ := u
    rw [charBytes]
    cases h : charBytes us with
    | error m =>
      constructor
      · intro h'; cases h'
      · rintro ⟨h1, -⟩
        have := ih (bs := us.flatMap cbytes)
        rw [h] at this
        cases this.2 ⟨fun u hu => h1 u (by simp [hu]), rfl⟩
    | ok rest =>
      obtain ⟨h1, rfl⟩ := ih.1 h
      simp only [bind, Except.bind]
      cases e with
      | true =>
        simp only [ite_true]
        by_cases hv : v < 256
        · rw [ite_eq_left hv]
          simp only [Except.ok.injEq, List.mem_cons, forall_eq_or_imp, List.flatMap_cons, cbytes]
          exact ⟨fun h => ⟨⟨by simpa [InRange] using hv, h1⟩, by simpa using h.symm⟩, fun h => by simpa using h.2.symm⟩
        · rw [ite_eq_right hv]
          refine ⟨fun h => (by cases h), fun h => absurd (h.1 (true, v) (by simp)) (by simpa [InRange] using hv)⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        by_cases hv : v > 0x10FFFF
        · rw [ite_eq_left hv]
          refine ⟨fun h => (by cases h), fun h => absurd (h.1 (false, v) (by simp)) (by simp only [InRange]; simp; omega)⟩
        · rw [ite_eq_right hv]
          simp only [Except.ok.injEq, List.mem_cons, forall_eq_or_imp, List.flatMap_cons, cbytes]
          exact ⟨fun h => ⟨⟨by simp only [InRange]; simp; omega, h1⟩, h.symm⟩, fun h => h.2.symm⟩

/-- What `charUnits` and `stringUnits` do behind the prefix: the text between the quotes `q`. -/
def quoted (q : Char) (r : List Char) (msg : String) : Except String (List (Bool × Nat)) :=
  match r with
  | c :: body => if c = q ∧ body.getLast? = some q then decodeUnits (body.length + 1) body.dropLast else .error msg
  | [] => .error msg

theorem quoted_iff {q : Char} {r : List Char} {m : String} {us : List (Bool × Nat)} :
    quoted q r m = .ok us ↔ ∃ cs, r = q :: (cs ++ [q]) ∧ CChars cs us := by
  constructor
  · intro h
    unfold quoted at h
    split at h
    · split at h
      · rename_i c body hc
        obtain ⟨rfl, hl⟩ := hc
        refine ⟨body.dropLast, ?_, decode_sound h⟩
        have hne : body ≠ [] := by rintro rfl; cases hl
        have := List.dropLast_concat_getLast hne
        rw [List.getLast?_eq_some_getLast hne] at hl
        rw [Option.some.inj hl] at this; rw [this]
      · cases h
    · cases h
  · rintro ⟨cs, rfl, h⟩
    have hl : (cs ++ [q]).getLast? = some q := by simp
    simp only [quoted, hl, and_self, ite_true]
    exact decode_complete (by simpa using h) (by simp; omega)

theorem quote_match {α : Type} (q : Char) (r : List Char) (m : String) (f : List (Bool × Nat) → α)
    {g : List Char → Except String α}
    (hg : ∀ body, g (q :: body) = if body.getLast? = some q then (decodeUnits (body.length + 1) body.dropLast).map f
      else .error m) (ho : ∀ r, (∀ body, r ≠ q :: body) → g r = .error m) : g r = (quoted q r m).map f := by
  cases r with
  | nil => rw [ho [] (by simp)]; rfl
  | cons c body =>
    by_cases hc : c = q
    · subst hc
      rw [hg]; unfold quoted
      by_cases h : body.getLast? = some c <;> simp [h, Except.map]
    · rw [ho _ (by intro b h; cases h; exact hc rfl)]; unfold quoted; simp [hc, Except.map]

theorem charUnits_eq (s : List Char) : charUnits s = match s with
    | 'L' :: r => (quoted '\'' r "literal: bad character constant").map ("L", ·)
    | 'u' :: r => (quoted '\'' r "literal: bad character constant").map ("u", ·)
    | 'U' :: r => (quoted '\'' r "literal: bad character constant").map ("U", ·)
    | r => (quoted '\'' r "literal: bad character constant").map ("", ·) := by
  have go : ∀ (pre : String) (r : List Char), (match r with
      | '\'' :: body =>
        if body.getLast? = some '\'' then (decodeUnits (body.length + 1) body.dropLast).map (pre, ·)
        else .error "literal: bad character constant"
      | _ => .error "literal: bad character constant" : Except String (String × List (Bool × Nat))) =
      (quoted '\'' r "literal: bad character constant").map (pre, ·) := by
    intro pre r
    refine quote_match '\'' r _ (pre, ·) (g := fun r => match r with
      | '\'' :: body =>
        if body.getLast? = some '\'' then (decodeUnits (body.length + 1) body.dropLast).map (pre, ·)
        else .error "literal: bad character constant"
      | _ => .error "literal: bad character constant") (fun _ => rfl) (fun r h => ?_)
    cases r with
    | nil => rfl
    | cons c body =>
      by_cases hc : c = '\''
      · exact absurd (by rw [hc]) (h body)
      · simp
  unfold charUnits
  split
  rename_i pre r he
  refine (go pre r).trans ?_
  revert he
  split <;> intro he <;> cases he <;> first
    | rfl
    | (split <;> first | rfl | (exfalso; simp_all))

theorem stringUnits_eq (s : List Char) : stringUnits s = match s with
    | 'u' :: '8' :: r => (quoted '"' r "literal: bad string literal").map ("u8", ·)
    | 'L' :: r => (quoted '"' r "literal: bad string literal").map ("L", ·)
    | 'u' :: r => (quoted '"' r "literal: bad string literal").map ("u", ·)
    | 'U' :: r => (quoted '"' r "literal: bad string literal").map ("U", ·)
    | r => (quoted '"' r "literal: bad string literal").map ("", ·) := by
  have go : ∀ (pre : String) (r : List Char), (match r with
      | '"' :: body =>
        if body.getLast? = some '"' then (decodeUnits (body.length + 1) body.dropLast).map (pre, ·)
        else .error "literal: bad string literal"
      | _ => .error "literal: bad string literal" : Except String (String × List (Bool × Nat))) =
      (quoted '"' r "literal: bad string literal").map (pre, ·) := by
    intro pre r
    refine quote_match '"' r _ (pre, ·) (g := fun r => match r with
      | '"' :: body =>
        if body.getLast? = some '"' then (decodeUnits (body.length + 1) body.dropLast).map (pre, ·)
        else .error "literal: bad string literal"
      | _ => .error "literal: bad string literal") (fun _ => rfl) (fun r h => ?_)
    cases r with
    | nil => rfl
    | cons c body =>
      by_cases hc : c = '"'
      · exact absurd (by rw [hc]) (h body)
      · simp
  unfold stringUnits
  split
  rename_i pre r he
  refine (go pre r).trans ?_
  revert he
  split <;> intro he <;> cases he <;> first
    | rfl
    | (split <;> first | rfl | (cases ‹_ :: _ = _ :: _›; rfl) | (exfalso; simp_all))

/-- The prefix `p` and the units `us` of a literal with the quotes `q` that `s` spells (§6.4.4.4p1,
§6.4.5p1). -/
def Spelled (q : Char) (ps : List String) (s : List Char) (p : String) (us : List (Bool × Nat)) : Prop :=
  p ∈ ps ∧ ∃ cs, s = p.toList ++ q :: (cs ++ [q]) ∧ CChars cs us

theorem charUnits_iff {s : List Char} {p : String} {us : List (Bool × Nat)} :
    charUnits s = .ok (p, us) ↔ Spelled '\'' ["", "L", "u", "U"] s p us := by
  rw [charUnits_eq]
  constructor
  · intro h
    split at h <;>
    · obtain ⟨us, h1, h2⟩ := map_ok' h
      cases h2
      obtain ⟨cs, rfl, h3⟩ := quoted_iff.1 h1
      exact ⟨by simp, cs, rfl, h3⟩
  · rintro ⟨hp, cs, rfl, h⟩
    have hq := (quoted_iff (q := '\'') (m := "literal: bad character constant")).2 ⟨cs, rfl, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
    · show Except.map _ (quoted '\'' ('\'' :: (cs ++ ['\''])) _) = _
      rw [hq]; rfl

theorem stringUnits_iff {s : List Char} {p : String} {us : List (Bool × Nat)} :
    stringUnits s = .ok (p, us) ↔ Spelled '"' ["", "u8", "L", "u", "U"] s p us := by
  rw [stringUnits_eq]
  constructor
  · intro h
    split at h <;>
    · obtain ⟨us, h1, h2⟩ := map_ok' h
      cases h2
      obtain ⟨cs, rfl, h3⟩ := quoted_iff.1 h1
      exact ⟨by simp, cs, rfl, h3⟩
  · rintro ⟨hp, cs, rfl, h⟩
    have hq := (quoted_iff (q := '"') (m := "literal: bad string literal")).2 ⟨cs, rfl, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    · show Except.map _ (quoted '"' ('"' :: (cs ++ ['"'])) _) = _
      rw [hq]; rfl

theorem inRange_all {n : Nat} {us : List (Bool × Nat)} :
    us.all (fun (esc, v) => if esc then v < 2 ^ n else v ≤ 0x10FFFF) = true ↔ ∀ u ∈ us, InRange n u := by
  rw [List.all_eq_true]
  refine forall_congr' fun u => forall_congr' fun _ => ?_
  obtain ⟨e, v⟩ := u
  cases e <;> simp [InRange]

theorem charToken_iff {dm : DataModel} {s : List Char} {t : Token} :
    charToken dm (String.ofList s) = .ok t ↔ CharSpelled dm s t := by
  unfold charToken
  rw [String.toList_ofList]
  constructor
  · intro h
    cases hu : charUnits s with
    | error => rw [hu] at h; cases h
    | ok r =>
      obtain ⟨p, us⟩ := r
      rw [hu] at h
      obtain ⟨hp, cs, rfl, hc⟩ := charUnits_iff.1 hu
      simp only [bind, Except.bind] at h
      split at h
      · rename_i he; subst he
        cases hb : charBytes us with
        | error => rw [hb] at h; cases h
        | ok bs =>
          rw [hb] at h
          obtain ⟨h1, rfl⟩ := bytes_iff.1 hb
          simp only at h
          split at h
          · cases h
          · cases h; exact .one hc h1 ‹_›
          · rename_i h2 h3; cases h
            refine .several hc h1 ?_
            match hl : us.flatMap cbytes with
            | [] => exact absurd hl h2
            | [b] => exact absurd hl (h3 b)
            | _ :: _ :: _ => simp
      · rename_i hne
        split at h
        · cases h
        · rename_i e v hl
          split at h
          · rename_i hv
            cases h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact absurd rfl hne
            all_goals exact .wide (by simp) hc (inRange_all.1 hv.1) hl hv.2
          · cases h
  · intro h
    cases h with
    | @one cs us b hc hr hb =>
      have hu : charUnits ('\'' :: (cs ++ ['\''])) = .ok ("", us) := charUnits_iff.2 ⟨by simp, cs, rfl, hc⟩
      rw [hu]
      simp only [bind, Except.bind, ite_true]
      rw [bytes_iff.2 ⟨hr, rfl⟩, hb]
    | @several cs us hc hr hb =>
      have hu : charUnits ('\'' :: (cs ++ ['\''])) = .ok ("", us) := charUnits_iff.2 ⟨by simp, cs, rfl, hc⟩
      rw [hu]
      simp only [bind, Except.bind, ite_true]
      rw [bytes_iff.2 ⟨hr, rfl⟩]
      match hl : us.flatMap cbytes with
      | [] => rw [hl] at hb; simp at hb
      | [b] => rw [hl] at hb; simp at hb
      | _ :: _ :: _ => rfl
    | @wide p cs us u hp hc ho hl hv =>
      obtain ⟨e, v⟩ := u
      have hu : charUnits (p.toList ++ '\'' :: (cs ++ ['\''])) = .ok (p, us) :=
        charUnits_iff.2 ⟨by simp only [List.mem_cons] at hp ⊢; exact .inr hp, cs, rfl, hc⟩
      have hne : p ≠ "" := by rintro rfl; exact absurd hp (by decide)
      rw [hu]
      simp only [bind, Except.bind]
      rw [ite_eq_right hne]
      simp only [hl]
      rw [ite_eq_left ⟨inRange_all.2 ho, hv⟩]

/-! ## String literals (§6.4.5) -/

/-- The prefix `q` that string literals with the prefixes `ps` have together: each has it or none, and one
has it unless none has any (§6.4.5p5). -/
def Joined (ps : List String) (q : String) : Prop :=
  (∀ p ∈ ps, p = "" ∨ p = q) ∧ (q = "" ∨ q ∈ ps)

theorem joined_iff {ps : List String} {q : String} : joinPrefix ps = some q ↔ Joined ps q := by
  unfold Joined
  induction ps generalizing q with
  | nil => simp [joinPrefix, eq_comm]
  | cons p ps ih =>
    rw [joinPrefix]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i q' hq
        obtain ⟨h1, h2⟩ := ih.1 hq
        split at h
        · rename_i hp; cases h
          exact ⟨by simpa [hp] using h1, h2.imp id (by simp +contextual)⟩
        · split at h
          · rename_i hp hq'
            cases h
            refine ⟨?_, .inr (by simp)⟩
            intro x hx
            rcases List.mem_cons.1 hx with hx | hx
            · exact .inr hx
            · rcases hq' with hq' | hq'
              · rcases h1 x hx with h | h
                · exact .inl h
                · exact .inl (h.trans hq')
              · exact hq' ▸ h1 x hx
          · cases h
    · rintro ⟨h1, h2⟩
      by_cases hp : p = ""
      · subst hp
        have := ih.2 ⟨fun x hx => h1 x (by simp [hx]), by
          rcases h2 with h2 | h2
          · exact .inl h2
          · rcases List.mem_cons.1 h2 with h | h
            · exact .inl h
            · exact .inr h⟩
        rw [this]; simp
      · have hpq : p = q := (h1 p (by simp)).resolve_left hp
        subst hpq
        by_cases hm : p ∈ ps
        · rw [ih.2 ⟨fun x hx => h1 x (by simp [hx]), .inr hm⟩]; simp [hp]
        · have : joinPrefix ps = some "" := ih.2 ⟨fun x hx => .inl ((h1 x (by simp [hx])).resolve_right (by
            rintro rfl; exact hm hx)), .inl rfl⟩
          rw [this]; simp [hp]

/-- `R` of the elements of two lists. -/
inductive All {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All R as bs → All R (a :: as) (b :: bs)

theorem mapM_iff {α β : Type} {f : α → Except String β} {R : α → β → Prop} (h : ∀ a b, f a = .ok b ↔ R a b)
    {as : List α} {bs : List β} : as.mapM f = .ok bs ↔ All R as bs := by
  induction as generalizing bs with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq]
    exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | cons a as ih =>
    rw [List.mapM_cons]
    constructor
    · intro h'
      cases ha : f a with
      | error => rw [ha] at h'; cases h'
      | ok b =>
        cases hs : as.mapM f with
        | error => rw [ha, hs] at h'; cases h'
        | ok bs =>
          rw [ha, hs] at h'; cases h'
          exact .cons ((h a b).1 ha) (ih.1 hs)
    · intro h'
      cases h' with
      | cons h1 h2 => rw [(h _ _).2 h1, ih.2 h2]; rfl

/-- The string literals `l` that stand next to each other are the token `t` (§5.1.1.2p1(5) and (6),
§6.4.5p5, p6): `us` are the prefix and the characters of each, `q` is the prefix that they have together, and
the elements are those that each character gives in that encoding (`strUnits`). -/
def StrSpelled (dm : DataModel) (l : List PP.PTok) (t : Token) : Prop :=
  ∃ (us : List (String × List (Bool × Nat))) (q : String) (vs : List (List Nat)), All (fun t u => Spelled '"' ["", "u8", "L", "u", "U"] t.s.toList u.1 u.2) l us ∧
    Joined (us.map (·.1)) q ∧
    All (fun u v => strUnits dm (prefixKind q) u = .ok v) (us.map (·.2)).flatten vs ∧
    t = .str (prefixKind q) vs.flatten

theorem All.of_map {α β γ : Type} {R : α → β → Prop} {f : γ → α} {as : List γ} {bs : List β} :
    All R (as.map f) bs ↔ All (fun a b => R (f a) b) as bs := by
  induction as generalizing bs with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil
  | cons a as ih =>
    constructor <;> intro h <;> cases h with
    | cons h1 h2 => first | exact .cons h1 (ih.1 h2) | exact .cons h1 (ih.2 h2)

theorem joinStrings_iff {dm : DataModel} {l : List Tok} {k : IntKind} {vs : List Nat} :
    joinStrings dm l = .ok (k, vs) ↔ StrSpelled dm (l.map Tok.pp) (.str k vs) := by
  have h1 := fun us => mapM_iff (f := fun t : Tok => stringUnits t.s.toList)
    (R := fun t u => Spelled '"' ["", "u8", "L", "u", "U"] t.s.toList u.1 u.2)
    (fun t u => stringUnits_iff (p := u.1) (us := u.2)) (as := l) (bs := us)
  have h2 := fun q as bs => mapM_iff (f := strUnits dm (prefixKind q))
    (R := fun u v => strUnits dm (prefixKind q) u = .ok v) (fun _ _ => Iff.rfl) (as := as) (bs := bs)
  unfold joinStrings StrSpelled
  constructor
  · intro h
    cases ha : l.mapM fun t => stringUnits t.s.toList with
    | error => rw [ha] at h; cases h
    | ok us =>
      rw [ha] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i q hq
        cases hb : (us.map (·.2)).flatten.mapM (strUnits dm (prefixKind q)) with
        | error => rw [hb] at h; cases h
        | ok ws =>
          rw [hb] at h; cases h
          exact ⟨us, q, ws, All.of_map.2 ((h1 us).1 ha), joined_iff.1 hq, (h2 q _ _).1 hb, rfl⟩
  · rintro ⟨us, q, ws, a, b, c, e⟩
    cases e
    rw [(h1 us).2 (All.of_map.1 a)]
    simp only [bind, Except.bind]
    rw [joined_iff.2 b]
    simp only
    rw [(h2 q _ _).2 c]
    rfl

/-! ## Tokens (§6.4p1) -/

/-- The preprocessing token `p`, which is no string literal, becomes the token `t`. -/
inductive IsTok (dm : DataModel) (p : PP.PTok) : Token → Prop
  /-- §6.4.1p1, p2: a keyword of the list there, or `__counted_by`, which is reserved (§7.1.3p1). -/
  | keyword : p.kind = .ident → p.s ∈ keywords ∨ p.s ∈ extKeywords → IsTok dm p (.kw p.s)
  /-- §6.4.2.1. -/
  | ident : p.kind = .ident → ¬ (p.s ∈ keywords ∨ p.s ∈ extKeywords) → IsTok dm p (.ident p.s)
  /-- §6.4.4.1: an integer constant with its value and type. One that no type of its list can represent
  has none (§6.4.4p2). -/
  | int {c : IntConst} {k : IntKind} : p.kind = .ppNumber → IntSpelled p.s.toList c → IntType dm c k →
      IsTok dm p (.int c.value k)
  /-- §6.4.4.2: a floating constant (`floatRe`), with its spelling. -/
  | float : p.kind = .ppNumber → (∀ c, ¬ IntSpelled p.s.toList c) → Matches floatRe p.s.toList →
      IsTok dm p (.float p.s)
  /-- §6.4.4.4. -/
  | char {t : Token} : p.kind = .charConst → CharSpelled dm p.s.toList t → IsTok dm p t
  /-- §6.4.6: a punctuator, or the one that a digraph stands for (p3). -/
  | punct : p.kind = .punct → IsTok dm p (.punct (undigraph p.s))

/-- **Phases 5 to 7**: the preprocessing tokens `ps` of a translation unit become the tokens `ts`, each with
its line. Adjacent string literals, as many as there are, become one token (§5.1.1.2p1(6)). -/
inductive Phase7 (dm : DataModel) : List PP.PTok → List LTok → Prop
  | nil : Phase7 dm [] []
  | tok {p : PP.PTok} {t : Token} {ps : List PP.PTok} {ts : List LTok} : p.kind ≠ .stringLit → IsTok dm p t →
      Phase7 dm ps ts → Phase7 dm (p :: ps) ({ tok := t, line := p.line } :: ts)
  | str {p : PP.PTok} {l ps : List PP.PTok} {t : Token} {ts : List LTok} : p.kind = .stringLit →
      (∀ q ∈ l, q.kind = .stringLit) → (∀ q ∈ ps.head?, q.kind ≠ .stringLit) → StrSpelled dm (p :: l) t →
      Phase7 dm ps ts → Phase7 dm (p :: (l ++ ps)) ({ tok := t, line := p.line } :: ts)

/-- The elements in front that have the property `f`, and the others. -/
theorem front {α : Type} (f : α → Bool) (l : List α) :
    l = l.takeWhile f ++ l.drop (l.takeWhile f).length ∧ (∀ a ∈ l.takeWhile f, f a = true) ∧
      ∀ a ∈ (l.drop (l.takeWhile f).length).head?, f a = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.takeWhile]
    cases h : f a with
    | true =>
      refine ⟨by simpa using ih.1, fun b hb => ?_, by simpa using ih.2.2⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h
      · exact ih.2.1 b hb
    | false => simp [h]

theorem front_eq {α : Type} {f : α → Bool} {l r : List α} (h : ∀ a ∈ l, f a = true)
    (hr : ∀ a ∈ r.head?, f a = false) : (l ++ r).takeWhile f = l := by
  induction l with
  | nil => cases r with
    | nil => rfl
    | cons a r => simp [hr a (by simp)]
  | cons a l ih =>
    simp only [List.cons_append, List.takeWhile, h a (by simp)]
    rw [ih (fun b hb => h b (by simp [hb]))]

theorem isTok_sound {dm : DataModel} {p : Tok} {t : Token} (h : IsTok dm p.pp t)
    (n : Nat) (ps : List Tok) (out : Array LTok) :
    tokensAux dm (n + 1) (p :: ps) out = tokensAux dm n ps (out.push { tok := t, line := p.line }) := by
  conv => lhs; rw [tokensAux]
  cases h with
  | keyword hk h => simp only [Tok.pp] at hk h ⊢; simp only [hk]; rw [ite_eq_left h]
  | ident hk h => simp only [Tok.pp] at hk h ⊢; simp only [hk]; rw [ite_eq_right h]
  | int hk h1 h2 =>
    simp only [Tok.pp] at hk h1
    simp only [hk, intConst_iff.2 h1, intType_iff.2 h2]
  | float hk h1 h2 =>
    simp only [Tok.pp] at hk h1 h2 ⊢
    have : intConst p.s.toList = none := by
      cases h : intConst p.s.toList with
      | none => rfl
      | some c => exact absurd (intConst_iff.1 h) (h1 c)
    simp only [hk, this, (accepts_iff _ _).2 h2, ite_true]
  | char hk h =>
    simp only [Tok.pp] at hk h
    have := charToken_iff.2 h
    rw [String.ofList_toList] at this
    simp only [hk, this]
  | punct hk => simp only [Tok.pp] at hk ⊢; simp only [hk]

theorem tokensAux_sound {dm : DataModel} {n : Nat} : ∀ {ps : List Tok} {out ts : Array LTok},
    tokensAux dm n ps out = .ok ts → ∃ us, ts = out ++ us.toArray ∧ Phase7 dm (ps.map Tok.pp) us := by
  induction n with
  | zero =>
    intro ps out ts h
    cases ps with
    | nil => cases h; exact ⟨[], by simp, .nil⟩
    | cons => cases h
  | succ n ih =>
    intro ps out ts h
    cases ps with
    | nil => cases h; exact ⟨[], by simp, .nil⟩
    | cons p ps =>
      -- one token, and the others
      have go : ∀ {t : Token}, p.kind ≠ .stringLit → IsTok dm p.pp t →
          tokensAux dm n ps (out.push { tok := t, line := p.line }) = .ok ts →
          ∃ us, ts = out ++ us.toArray ∧ Phase7 dm ((p :: ps).map Tok.pp) us := by
        intro t h1 h2 h3
        obtain ⟨us, rfl, h4⟩ := ih h3
        exact ⟨{ tok := t, line := p.line } :: us, by simp, .tok h1 h2 h4⟩
      unfold tokensAux at h
      simp only at h
      split at h
      · rename_i hk
        split at h
        · exact go (by simp [hk]) (.keyword hk ‹_›) h
        · exact go (by simp [hk]) (.ident hk ‹_›) h
      · rename_i hk
        split at h
        · split at h
          · exact go (by simp [hk]) (.int hk (intConst_iff.1 ‹_›) (intType_iff.1 ‹_›)) h
          · cases h
        · rename_i hc
          split at h
          · refine go (by simp [hk]) (.float hk (fun c h' => ?_) ((accepts_iff _ _).1 ‹_›)) h
            rw [show intConst p.s.toList = some c from intConst_iff.2 h'] at hc; cases hc
          · cases h
      · rename_i hk
        split at h
        · rename_i t ht
          exact go (by simp [hk]) (.char hk (charToken_iff.1 (by rwa [String.ofList_toList]))) h
        · cases h
      · rename_i hk
        split at h
        · rename_i k vs hj
          obtain ⟨us, rfl, h4⟩ := ih h
          obtain ⟨h5, h6, h7⟩ := front (·.kind == Kind.stringLit) ps
          rw [h5, List.map_cons, List.map_append]
          refine ⟨{ tok := .str k vs, line := p.line } :: us, by simp, .str hk ?_ ?_ (joinStrings_iff.1 hj) h4⟩
          · intro q hq
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
            exact eq_of_beq (h6 a ha)
          · intro q hq
            rw [List.head?_map] at hq
            obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hq
            exact fun h => by have := h7 a ha; rw [show a.kind = _ from h] at this; cases this
        · cases h
      · rename_i hk; exact go (by simp [hk]) (.punct hk) h
      · cases h
      · cases h

theorem tokensAux_complete {dm : DataModel} {ps : List PP.PTok} {us : List LTok} (h : Phase7 dm ps us) :
    ∀ {qs : List Tok} {n : Nat} {out : Array LTok}, qs.map Tok.pp = ps → qs.length ≤ n →
      tokensAux dm n qs out = .ok (out ++ us.toArray) := by
  induction h with
  | nil => intro qs n out hq _; cases List.map_eq_nil_iff.1 hq; simp [tokensAux]
  | tok hk ht _ ih =>
    intro qs n out hq hn
    obtain ⟨q, qs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hq
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [isTok_sound ht, ih rfl (by simpa using hn)]
    simp [Tok.pp]
  | @str p l ps t ts hk hl hp ht _ ih =>
    intro qs n out hq hn
    obtain ⟨q, qs, rfl, rfl, hq'⟩ := List.map_eq_cons_iff.1 hq
    obtain ⟨m, qs, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hq'
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨us, e, vs, a, b, c, rfl⟩ := ht
    have h1 : (m ++ qs).takeWhile (·.kind == Kind.stringLit) = m := by
      refine front_eq (fun a ha => by simpa [Tok.pp] using hl a.pp (List.mem_map_of_mem ha)) (fun a ha => ?_)
      simpa [Tok.pp] using hp a.pp (by rw [List.head?_map, ha]; rfl)
    have h2 := joinStrings_iff.2 (show StrSpelled dm ((q :: m).map Tok.pp) _ from ⟨us, e, vs, a, b, c, rfl⟩)
    have hk' : q.kind = Kind.stringLit := hk
    rw [tokensAux]
    simp only [hk', h1, h2]
    rw [show (m ++ qs).drop m.length = qs by simp, ih rfl (by simp at hn ⊢; omega)]
    simp [Tok.pp]

/-- `tokens` is what the specification says, and rejects only what has no tokens by it. -/
theorem tokens_iff {dm : DataModel} {ps : List Tok} {ts : Array LTok} :
    tokens dm ps = .ok ts ↔ Phase7 dm (ps.map Tok.pp) ts.toList := by
  constructor
  · intro h
    obtain ⟨us, h1, h2⟩ := tokensAux_sound h
    rw [h1]; simpa using h2
  · intro h
    have := tokensAux_complete h (n := ps.length + 1) (out := #[]) rfl (by omega)
    simpa [tokens] using this

/-- The tokens of a translation unit are unique. -/
theorem phase7_unique {dm : DataModel} {ps : List PP.PTok} {ts us : List LTok} (h : Phase7 dm ps ts)
    (h' : Phase7 dm ps us) : ts = us := by
  let qs : List Tok := ps.map fun p => { kind := p.kind, s := p.s, line := p.line, fixed := p.fixed }
  have hq : qs.map Tok.pp = ps := by simp [qs, Tok.pp, Function.comp_def]
  have h1 := (tokens_iff (ps := qs) (ts := ts.toArray)).2 (by simpa [hq] using h)
  have h2 := (tokens_iff (ps := qs) (ts := us.toArray)).2 (by simpa [hq] using h')
  rw [h1] at h2
  simpa using h2

end safecc.Front
