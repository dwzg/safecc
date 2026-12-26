-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.TokenSpec

/-!
# Goals for translation phases 5 to 7

The examples of §6.4.4.4 and §6.4.5 and the table of §6.4.4.1p5, stated of the specification
(`safecc.Front.TokenSpec`) and proved from its rules. The function `tokens` has goals of its own in
`safecc_tests/Token.lean`.
-/

namespace Phase7Tests

open safecc.Front safecc.C

/-! ## Character constants -/

-- §6.4.4.4p12: the null character
example : CharSpelled .lp64 "'\\0'".toList (.char 0 .int) :=
  .one (cs := ['\\', '0']) (.octal (ds := ['0']) (cs := []) (by simp) (by simp) (by rfl) (.inr (by simp)) .nil)
    (by simp [InRange]) (by rfl)

-- p14: '\x123' has one character, and '\0223' two, the values 0x12 and '3'
example : CChars "\\x123".toList [(true, 0x123)] :=
  .hex (ds := ['1', '2', '3']) (cs := []) (by simp) (by rfl) (by simp) .nil
example : CChars "\\0223".toList [(true, 0x12), (false, 51)] :=
  .octal (ds := ['0', '2', '2']) (cs := ['3']) (by simp) (by simp) (by rfl) (.inl rfl) (.char (by decide) .nil)
-- and no others (p7: the longest sequence)
example : ¬ CChars ['\\', 'x', '1', '2', '3'] [(true, 0x12), (false, 51)] := by
  intro h
  generalize hs : ['\\', 'x', '1', '2', '3'] = s at h
  cases h with
  | @octal ds cs v us h1 _ h2 _ _ =>
    cases ds with
    | nil => exact h1 rfl
    | cons d ds =>
      have hd : d = 'x' := by
        have : 'x' = d := (List.cons.inj (List.cons.inj hs).2).1
        exact this.symm
      have := digits_all h2 d (by simp)
      rw [hd] at this; exact absurd this (by decide)
  | @hex ds cs v us _ h2 h3 h4 =>
    have hs : ['1', '2', '3'] = ds ++ cs := (List.cons.inj (List.cons.inj hs).2).2
    match ds, hs with
    | [], hs => exact absurd h2 (by decide)
    | [a], hs => cases hs; exact absurd h2 (by decide)
    | [a, b], hs => cases hs; exact absurd (h3 '3' (by simp)) (by decide)
    | [a, b, c], hs => cases hs; exact absurd h2 (by decide)
    | _ :: _ :: _ :: _ :: _, hs => simp at hs
example : ¬ CChars ['\\', '0', '2', '2', '3'] [(true, 0x93)] := by
  intro h
  generalize hs : ['\\', '0', '2', '2', '3'] = s at h
  cases h with
  | hex => exact absurd (List.cons.inj (List.cons.inj hs).2).1 (by decide)
  | @octal ds cs v us _ h1 h2 h3 h4 =>
    cases h4
    have hs : ['0', '2', '2', '3'] = ds := by simpa using (List.cons.inj hs).2
    subst hs; simp at h1

-- p15: L'\1234' has the values 0123 and '4'
example : CChars "\\1234".toList [(true, 0o123), (false, 52)] :=
  .octal (ds := ['1', '2', '3']) (cs := ['4']) (by simp) (by simp) (by rfl) (.inl rfl) (.char (by decide) .nil)

-- p9: '\x100' is out of the range of unsigned char
example : ¬ InRange 8 (true, 0x100) := by simp [InRange]

-- on each character of a wide constant, not on the last one alone
example : CharSpelled .lp64 "L'\\x12\\n'".toList (.char 10 .int) :=
  .wide (p := "L") (cs := ['\\', 'x', '1', '2', '\\', 'n']) (u := (false, 10)) (by simp)
    (.hex (ds := ['1', '2']) (cs := ['\\', 'n']) (by simp) (by rfl) (by simp; rfl) (.simple (by rfl) .nil))
    (by simp [InRange]; decide) (by rfl) (by decide)
example (t : Token) : ¬ CharSpelled .lp64
    ['L', '\'', '\\', 'x', '1', '2', '3', '4', '5', '6', '7', '8', '9', '\\', 'n', '\''] t := by
  intro h
  generalize hs : ['L', '\'', '\\', 'x', '1', '2', '3', '4', '5', '6', '7', '8', '9', '\\', 'n', '\''] = s at h
  cases h with
  | one | several => exact absurd (List.cons.inj hs).1 (by decide)
  | @wide p cs us u hp hc ho =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · -- the characters between the quotes, and what they are
      have hs : ['\\', 'x', '1', '2', '3', '4', '5', '6', '7', '8', '9', '\\', 'n'] ++ ['\''] = cs ++ ['\''] :=
        (List.cons.inj (List.cons.inj hs).2).2
      have hs := List.append_cancel_right hs
      subst hs
      have hu := decode_complete hc (n := 14) (by decide)
      rw [show decodeUnits 14 ['\\', 'x', '1', '2', '3', '4', '5', '6', '7', '8', '9', '\\', 'n'] =
        .ok [(true, 0x123456789), (false, 10)] by rfl] at hu
      cases hu
      exact absurd (ho (true, 0x123456789) (by simp)) (by simp [InRange]; decide)
    · exact absurd (List.cons.inj hs).1 (by decide)
    · exact absurd (List.cons.inj hs).1 (by decide)

/-! ## String literals (§6.4.5p8) -/

/-- The preprocessing token of a string literal. -/
def lit (s : String) : PP.PTok := { kind := .stringLit, s := s }

-- "\x12" "3": two characters, as escape sequences are converted before the literals are joined
example : StrSpelled .lp64 [lit "\"\\x12\"", lit "\"3\""] (.str .char [0x12, 51]) :=
  ⟨[("", [(true, 0x12)]), ("", [(false, 51)])], "", [[0x12], [51]],
    .cons ⟨by simp, "\\x12".toList, by rfl, .hex (ds := ['1', '2']) (cs := []) (by simp) (by rfl) (by simp) .nil⟩
      (.cons ⟨by simp, "3".toList, by rfl, .char (by decide) .nil⟩ .nil),
    ⟨by simp, .inl rfl⟩, .cons (by rfl) (.cons (by rfl) .nil), by rfl⟩

-- p5: a literal without a prefix is encoded with that of the one that follows it
example : StrSpelled .lp64 [lit "\"\\u00e9\"", lit "L\"b\""] (.str .int [0xE9, 98]) :=
  ⟨[("", [(false, 0xE9)]), ("L", [(false, 98)])], "L", [[0xE9], [98]],
    .cons ⟨by simp, "\\u00e9".toList, by rfl,
        .ucn (u := 'u') (ds := ['0', '0', 'e', '9']) (cs := []) (.inl (by simp)) (by rfl) (by rfl) .nil⟩
      (.cons ⟨by simp, "b".toList, by rfl, .char (by decide) .nil⟩ .nil),
    ⟨by simp, .inr (by simp)⟩, .cons (by rfl) (.cons (by rfl) .nil), by rfl⟩
-- and two different ones have none together
example (q : String) : ¬ Joined ["L", "", "u"] q := by
  rintro ⟨h, -⟩
  have h1 := (h "L" (by simp)).resolve_left (by decide)
  have h2 := (h "u" (by simp)).resolve_left (by decide)
  exact absurd (h1.trans h2.symm) (by decide)

/-! ## Integer constants (§6.4.4.1p5) -/

example : IntSpelled "0x7fU".toList { value := 127, unsigned := true, longs := 0, decimal := false } :=
  .hex (ds := ['7', 'f']) (.inl rfl) (by simp) (by rfl) (.unsigned (.inr rfl) .none)
example : IntSpelled "017uLL".toList { value := 15, unsigned := true, longs := 2, decimal := false } :=
  .octal (ds := ['1', '7']) (by rfl) (.unsigned (.inl rfl) .LL)

/-- The type of the constant of this value on RV64 and RV32. -/
def types (v : Nat) (u : Bool) (l : Nat) (d : Bool) (k64 k32 : IntKind) : Prop :=
  IntType .lp64 ⟨v, u, l, d⟩ k64 ∧ IntType .ilp32 ⟨v, u, l, d⟩ k32

-- a decimal one is never unsigned without `u`
example : types (2 ^ 31 - 1) false 0 true .int .int :=
  ⟨⟨[], [.long, .llong], by rfl, by decide, by simp⟩, ⟨[], [.long, .llong], by rfl, by decide, by simp⟩⟩
example : types (2 ^ 31) false 0 true .long .llong :=
  ⟨⟨[.int], [.llong], by rfl, by decide, by decide⟩, ⟨[.int, .long], [], by rfl, by decide, by decide⟩⟩
-- a hexadecimal one can be
example : types (2 ^ 31) false 0 false .uint .uint :=
  ⟨⟨[.int], [.long, .ulong, .llong, .ullong], by rfl, by decide, by decide⟩,
    ⟨[.int], [.long, .ulong, .llong, .ullong], by rfl, by decide, by decide⟩⟩
example : types (2 ^ 63) false 0 false .ulong .ullong :=
  ⟨⟨[.int, .uint, .long], [.llong, .ullong], by rfl, by decide, by decide⟩,
    ⟨[.int, .uint, .long, .ulong, .llong], [], by rfl, by decide, by decide⟩⟩
-- the first type of the list, and not a later one
example : ¬ IntType .lp64 ⟨5, false, 0, true⟩ .long := by
  rintro ⟨a, b, h, -, h3⟩
  match a, h with
  | [], h => cases h
  | k :: a, h =>
    have hk : k = .int := (List.cons.inj h).1.symm
    exact absurd (h3 k (by simp)) (by rw [hk]; decide)
-- 2^63 without a suffix has no type (§6.4.4p2)
example (k : IntKind) : ¬ IntType .lp64 ⟨2 ^ 63, false, 0, true⟩ k := by
  intro h; have := intType_iff.2 h
  rw [show intConstKind .lp64 ⟨2 ^ 63, false, 0, true⟩ = none by decide] at this; cases this

end Phase7Tests
