-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Fetch

/-!
# Devices that change with time

A platform answers a read of a device register with `input events addr
size`, a function of the device events so far (`Platform.input`; the
accesses to devices are the observable behaviour, C17 §5.1.2.3p6, and what
a volatile read returns is unknown to the implementation, §6.7.3p7). A
clock does not fit that description at first sight: what it returns
depends on when it is asked, that is, on the number of instructions the
processor has executed, which no C program sees.

This module shows that such devices are covered all the same.
- `trun` runs the machine with a device that changes with time: step `k`
  takes the value of a device read from the input `J k`.
- `oracle` builds, from that run, one input for the whole of it: a device
  read is answered as the step that performs it was. This is well defined
  because the device events only grow: the number of device events so far
  (`devCount`) tells the reads apart, and a step that performs no device
  read does not consult the input.
- `frun_oracle`: the run with the time-dependent device is the run of the
  machine with that one input.
- `limit` is one input for runs of every length from a state, and
  `frun_limit` the same statement for it.

So a statement about every platform input, as the compiler's theorem is,
is a statement about every device that changes with time, and about any
environment whose answers a deterministic run fixes.
-/

namespace safecc.Rv

open safecc.C (Fault Event Platform)
open safecc.C.Interp (inDevice deviceEvents deviceBits)

/-- What a platform answers device reads with (`Platform.input`). -/
abbrev Input := List Event → Nat → Nat → Int

/-- The configuration with the input `I` in place of its platform's. -/
def Config.withInput (cfg : Config) (I : Input) : Config :=
  { cfg with platform := cfg.platform.withInput I }

/-- The number of device events of a state: the length of the list its
next device read passes to the input. -/
def devCount (cfg : Config) (s : State) : Nat := (deviceEvents cfg.platform s.events.reverse).length

/-- The configuration with its own input is itself. -/
theorem Config.withInput_self (cfg : Config) : cfg.withInput cfg.platform.input = cfg := rfl

@[simp] theorem Config.withInput_xlen (cfg : Config) (I : Input) : (cfg.withInput I).xlen = cfg.xlen := rfl

variable (cfg : Config)

/-- Run the machine that fetches from memory for at most `n` steps, with a
device that changes with time: the step number `k` (counted from the first
argument) takes the value of a device read from the input `J k`. -/
def trun (J : Nat → Input) : Nat → Nat → State → Except Fault State
  | _, 0, s => .ok s
  | k, n + 1, s => if s.pc = cfg.halt then .ok s else
    match fstep (cfg.withInput (J k)) s with
    | .ok s' => trun J (k + 1) n s'
    | .error f => .error f

/-- One input for the run `trun cfg J k n s`: a device read is answered as
the step that performs it was. A step that adds a device event answers the
reads with at most its number of device events; later steps answer the
longer ones. -/
def oracle (J : Nat → Input) : Nat → Nat → State → Input
  | k, 0, _ => J k
  | k, n + 1, s => if s.pc = cfg.halt then J k else
    match fstep (cfg.withInput (J k)) s with
    | .ok s' =>
      if devCount cfg s' = devCount cfg s then oracle J (k + 1) n s'
      else fun evs a sz => if evs.length ≤ devCount cfg s then J k evs a sz else oracle J (k + 1) n s' evs a sz
    | .error _ => J k

variable {cfg}

/-- Writing a register keeps the events. -/
theorem State.events_set (s : State) (rd : Reg) (v : Nat) : (s.set rd v).events = s.events := by
  unfold State.set
  split <;> rfl

/-- A step's events: those before, or one device event more. -/
theorem exec_events {s s' : State} {i : Instr} (h : exec cfg s i = .ok s') :
    s'.events = s.events ∨ devCount cfg s' = devCount cfg s + 1 := by
  have hj : ∀ (t : State) (a : Nat), jumpTo t a = .ok s' → s'.events = t.events := by
    intro t a ht
    unfold jumpTo at ht
    split at ht
    · cases ht; rfl
    · cases ht
  cases i with
  | lui rd imm => cases h; exact .inl (State.events_set _ _ _)
  | auipc rd imm => cases h; exact .inl (State.events_set _ _ _)
  | jal rd off => exact .inl ((hj _ _ h).trans (State.events_set _ _ _))
  | jalr rd rs1 off => exact .inl ((hj _ _ h).trans (State.events_set _ _ _))
  | branch op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · exact .inl (hj _ _ h)
    · cases h; exact .inl rfl
  | opimm op rd rs1 imm => cases h; exact .inl (State.events_set _ _ _)
  | op op rd rs1 rs2 => cases h; exact .inl (State.events_set _ _ _)
  | load op rd rs1 off =>
    simp only [exec, loadBytes] at h
    split at h
    · cases h
    split at h
    · cases h
    · split at h
      · rename_i hd
        cases h
        right
        simp only [devCount, State.events_set, List.reverse_cons, deviceEvents, List.filterMap_append,
          List.filterMap_cons, hd, ↓reduceIte, List.filterMap_nil, List.length_append, List.length_cons,
          List.length_nil]
      · cases h; exact .inl (State.events_set _ _ _)
  | store op rs1 rs2 off =>
    simp only [exec, storeBytes] at h
    split at h
    · cases h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hd
          cases h
          right
          simp only [devCount, List.reverse_cons, deviceEvents, List.filterMap_append,
            List.filterMap_cons, hd, ↓reduceIte, List.filterMap_nil, List.length_append, List.length_cons,
            List.length_nil]
        · cases h; exact .inl rfl
  | ecall => cases h

/-- Executing an instruction with two inputs that agree on the device
events so far gives the same. -/
theorem exec_congr {I I' : Input} {s : State} (i : Instr)
    (h : ∀ a sz, I (deviceEvents cfg.platform s.events.reverse) a sz =
      I' (deviceEvents cfg.platform s.events.reverse) a sz) :
    exec (cfg.withInput I) s i = exec (cfg.withInput I') s i := by
  cases i with
  | load op rd rs1 off =>
    have hb : ∀ a n, deviceBits (cfg.withInput I).platform s.events.reverse a n =
        deviceBits (cfg.withInput I').platform s.events.reverse a n := by
      intro a n
      show (I (deviceEvents cfg.platform s.events.reverse) a n % _).toNat =
        (I' (deviceEvents cfg.platform s.events.reverse) a n % _).toNat
      rw [h]
    have e : ∀ a n, loadBytes (cfg.withInput I) s a n = loadBytes (cfg.withInput I') s a n := by
      intro a n
      simp only [loadBytes, hb]
      rfl
    simp only [exec, e]
    rfl
  | _ => rfl

/-- Executing an instruction does not depend on the input, unless it adds
a device event. -/
theorem exec_input (I I' : Input) (s : State) (i : Instr) :
    exec (cfg.withInput I) s i = exec (cfg.withInput I') s i ∨
      ∀ s', exec (cfg.withInput I) s i = .ok s' → devCount cfg s' = devCount cfg s + 1 := by
  cases i with
  | load op rd rs1 off =>
    cases hd : inDevice cfg.platform (trunc cfg.xlen (s.get rs1 + off)) op.bytes with
    | false =>
      left
      have e : ∀ K : Input, loadBytes (cfg.withInput K) s (trunc cfg.xlen (s.get rs1 + off)) op.bytes =
          (safecc.C.Mem.leValue (s.read (trunc cfg.xlen (s.get rs1 + off)) op.bytes), s) := by
        intro K
        simp only [loadBytes]
        rw [show inDevice (cfg.withInput K).platform _ _ = false from hd]
        rfl
      simp only [exec, Config.withInput_xlen, e]
      rfl
    | true =>
      right
      intro s' h
      rcases exec_events (cfg := cfg.withInput I) h with he | he
      · exfalso
        simp only [exec, loadBytes] at h
        have hd' : inDevice (cfg.withInput I).platform
            (trunc (cfg.withInput I).xlen (s.get rs1 + off)) op.bytes = true := hd
        rw [hd'] at h
        split at h
        · cases h
        split at h
        · cases h
        · cases h
          rw [State.events_set] at he
          exact absurd (congrArg List.length he) (by simp)
      · exact he
  | _ => exact .inl rfl

/-- A step of the machine with the input `K`, unfolded. -/
theorem fstep_withInput (K : Input) (s : State) :
    fstep (cfg.withInput K) s =
      if s.pc % 4 = 0 ∧ cfg.rom s.pc = true then
        match decode cfg.xlen (safecc.C.Mem.leValue (s.read s.pc 4)) with
        | some i => if i.valid cfg.xlen then exec (cfg.withInput K) s i
          else .error (.stuck "rv: illegal instruction")
        | none => .error (.stuck "rv: illegal instruction")
      else .error (.stuck "rv: no instruction") := rfl

/-- What a step is: the execution of the instruction at `pc`, or a fault
that does not depend on the input. -/
theorem fstep_cases (s : State) :
    (∃ i, ∀ K : Input, fstep (cfg.withInput K) s = exec (cfg.withInput K) s i) ∨
      ∃ f, ∀ K : Input, fstep (cfg.withInput K) s = .error f := by
  by_cases hf : s.pc % 4 = 0 ∧ cfg.rom s.pc = true
  · cases hd : decode cfg.xlen (safecc.C.Mem.leValue (s.read s.pc 4)) with
    | none =>
      exact .inr ⟨.stuck "rv: illegal instruction", fun K => by
        rw [fstep_withInput]; simp only [hf, and_self, ↓reduceIte, hd]⟩
    | some i =>
      by_cases hv : i.valid cfg.xlen = true
      · exact .inl ⟨i, fun K => by rw [fstep_withInput]; simp only [hf, and_self, ↓reduceIte, hd, hv]⟩
      · exact .inr ⟨.stuck "rv: illegal instruction", fun K => by
          rw [fstep_withInput]; simp only [hf, and_self, ↓reduceIte, hd, hv, Bool.false_eq_true]⟩
  · exact .inr ⟨.stuck "rv: no instruction", fun K => by rw [fstep_withInput]; simp only [hf, ↓reduceIte]⟩

/-- A step with two inputs that agree on the device events so far gives
the same. -/
theorem fstep_congr {I I' : Input} {s : State}
    (h : ∀ a sz, I (deviceEvents cfg.platform s.events.reverse) a sz =
      I' (deviceEvents cfg.platform s.events.reverse) a sz) :
    fstep (cfg.withInput I) s = fstep (cfg.withInput I') s := by
  rcases fstep_cases (cfg := cfg) s with ⟨i, hi⟩ | ⟨f, hf⟩
  · rw [hi, hi, exec_congr _ h]
  · rw [hf, hf]

/-- A step does not depend on the input, unless it adds a device event. -/
theorem fstep_input (I I' : Input) (s : State) :
    fstep (cfg.withInput I) s = fstep (cfg.withInput I') s ∨
      ∀ s', fstep (cfg.withInput I) s = .ok s' → devCount cfg s' = devCount cfg s + 1 := by
  rcases fstep_cases (cfg := cfg) s with ⟨i, hi⟩ | ⟨f, hf⟩
  · rw [hi, hi]; exact exec_input I I' s i
  · rw [hf, hf]; exact .inl rfl

/-- A step never removes device events. -/
theorem fstep_devCount {s s' : State} (h : fstep cfg s = .ok s') : devCount cfg s ≤ devCount cfg s' := by
  unfold fstep at h
  split at h
  · split at h
    · split at h
      · rcases exec_events h with he | he
        · simp only [devCount, he]; exact Nat.le_refl _
        · omega
      · cases h
    · cases h
  · cases h

/-- A run of the machine with the input `K`, unfolded. -/
theorem frun_withInput_succ (K : Input) (n : Nat) (s : State) :
    frun (cfg.withInput K) (n + 1) s =
      if s.pc = cfg.halt then .ok s else
        match fstep (cfg.withInput K) s with
        | .ok s' => frun (cfg.withInput K) n s'
        | .error f => .error f := rfl

/-- Runs with two inputs that agree on every list of device events at
least as long as the state's are the same. -/
theorem frun_congr {I I' : Input} : ∀ (n : Nat) (s : State),
    (∀ evs a sz, devCount cfg s ≤ evs.length → I evs a sz = I' evs a sz) →
    frun (cfg.withInput I) n s = frun (cfg.withInput I') n s
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have hs : fstep (cfg.withInput I) s = fstep (cfg.withInput I') s :=
      fstep_congr fun a sz => h _ a sz (Nat.le_refl _)
    rw [frun_withInput_succ, frun_withInput_succ, hs]
    split
    · rfl
    · cases hk : fstep (cfg.withInput I') s with
      | error f => rfl
      | ok s' =>
        exact frun_congr n s' fun evs a sz hl =>
          h evs a sz (Nat.le_trans (fstep_devCount (cfg := cfg.withInput I') hk) hl)

/-- **A device that changes with time is a platform input.** The run in
which step `k` takes its device reads from `J k` is the run of the machine
whose platform has the one input `oracle cfg J k n s`. -/
theorem frun_oracle (J : Nat → Input) : ∀ (n k : Nat) (s : State),
    frun (cfg.withInput (oracle cfg J k n s)) n s = trun cfg J k n s
  | 0, _, _ => rfl
  | n + 1, k, s => by
    rw [frun_withInput_succ]
    by_cases hp : s.pc = cfg.halt
    · simp only [trun, hp, ↓reduceIte]
    cases hJ : fstep (cfg.withInput (J k)) s with
    | error f =>
      have ho : oracle cfg J k (n + 1) s = J k := by simp only [oracle, hp, ↓reduceIte, hJ]
      rw [ho]
      simp only [trun, hp, ↓reduceIte, hJ]
    | ok s' =>
      have hmono : devCount cfg s ≤ devCount cfg s' := fstep_devCount (cfg := cfg.withInput (J k)) hJ
      -- the input of the whole run answers this step as `J k` does
      have hstep : fstep (cfg.withInput (oracle cfg J k (n + 1) s)) s = .ok s' := by
        rcases fstep_input (J k) (oracle cfg J k (n + 1) s) s with he | he
        · rw [← he]; exact hJ
        · have hne : devCount cfg s' ≠ devCount cfg s := by have := he s' hJ; omega
          rw [← hJ]
          refine fstep_congr fun a sz => ?_
          simp only [oracle, hp, ↓reduceIte, hJ, hne]
          simp only [devCount, Nat.le_refl, ↓reduceIte]
      -- and the rest of the run as the input of the rest does
      have hrest : frun (cfg.withInput (oracle cfg J k (n + 1) s)) n s' =
          frun (cfg.withInput (oracle cfg J (k + 1) n s')) n s' := by
        refine frun_congr n s' fun evs a sz hl => ?_
        by_cases hc : devCount cfg s' = devCount cfg s
        · simp only [oracle, hp, ↓reduceIte, hJ, hc]
        · have hlt : ¬ evs.length ≤ devCount cfg s := by omega
          simp only [oracle, hp, ↓reduceIte, hJ, hc, hlt]
      simp only [trun, hp, ↓reduceIte, hJ, hstep]
      rw [hrest]
      exact frun_oracle J n (k + 1) s'

/-! ## One input for a run of any length

`oracle cfg J k n s` is an input for `n` steps. The inputs for different
`n` agree on the reads the shorter run performs, so they have a limit:
one input under which the machine runs as `trun` does for every number of
steps. A program that does not halt then has one input for its whole
run. -/

/-- A step that faults does so with every input. -/
theorem exec_error (I I' : Input) {s : State} {i : Instr} {f : Fault}
    (h : exec (cfg.withInput I) s i = .error f) : exec (cfg.withInput I') s i = .error f := by
  cases i with
  | load op rd rs1 off =>
    have hv : ∀ K : Input, vacantAccess (cfg.withInput K) (trunc cfg.xlen (s.get rs1 + off)) op.bytes =
        vacantAccess cfg (trunc cfg.xlen (s.get rs1 + off)) op.bytes := fun _ => rfl
    have hm : ∀ K : Input, misaligned (cfg.withInput K) (trunc cfg.xlen (s.get rs1 + off)) op.bytes =
        misaligned cfg (trunc cfg.xlen (s.get rs1 + off)) op.bytes := fun _ => rfl
    simp only [exec, Config.withInput_xlen, hv, hm] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact h
    rename_i hc
    simp only [hc]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact h
    · cases h
  | _ => exact h

/-- A step that faults does so with every input. -/
theorem fstep_error (I I' : Input) {s : State} {f : Fault}
    (h : fstep (cfg.withInput I) s = .error f) : fstep (cfg.withInput I') s = .error f := by
  rcases fstep_cases (cfg := cfg) s with ⟨i, hi⟩ | ⟨f', hf⟩
  · rw [hi] at h ⊢; exact exec_error I I' h
  · rw [hf] at h ⊢; exact h

/-- A step adds at most one device event. -/
theorem fstep_devCount_cases {s s' : State} (h : fstep cfg s = .ok s') :
    devCount cfg s' = devCount cfg s ∨ devCount cfg s' = devCount cfg s + 1 := by
  unfold fstep at h
  split at h
  · split at h
    · split at h
      · rcases exec_events h with he | he
        · left; simp only [devCount, he]
        · exact .inr he
      · cases h
    · cases h
  · cases h

variable (cfg) in
/-- The last state of the run `trun cfg J k n s`: the state it returns,
or the one whose step faults. -/
def tlast (J : Nat → Input) : Nat → Nat → State → State
  | _, 0, s => s
  | k, n + 1, s => if s.pc = cfg.halt then s else
    match fstep (cfg.withInput (J k)) s with
    | .ok s' => tlast J (k + 1) n s'
    | .error _ => s

/-- A run never removes device events. -/
theorem tlast_devCount (J : Nat → Input) : ∀ (n k : Nat) (s : State),
    devCount cfg s ≤ devCount cfg (tlast cfg J k n s)
  | 0, _, _ => Nat.le_refl _
  | n + 1, k, s => by
    simp only [tlast]
    split
    · exact Nat.le_refl _
    · split
      · rename_i s' hs
        exact Nat.le_trans (fstep_devCount (cfg := cfg.withInput (J k)) hs) (tlast_devCount J n (k + 1) s')
      · exact Nat.le_refl _

/-- **The inputs of longer runs agree with the shorter's on its reads.**
On a list of device events that the run of `n` steps has passed (its last
state has more), the input for `n + m` steps is the input for `n`. -/
theorem oracle_stable (J : Nat → Input) (evs : List Event) : ∀ (n k : Nat) (s : State),
    devCount cfg s ≤ evs.length → evs.length < devCount cfg (tlast cfg J k n s) →
    ∀ m, oracle cfg J k (n + m) s evs = oracle cfg J k n s evs
  | 0, _, _, h1, h2, _ => absurd h2 (by simp only [tlast]; omega)
  | n + 1, k, s, h1, h2, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [tlast] at h2
    by_cases hp : s.pc = cfg.halt
    · simp only [hp, ↓reduceIte] at h2; omega
    simp only [hp, ↓reduceIte] at h2
    cases hJ : fstep (cfg.withInput (J k)) s with
    | error f => simp only [hJ] at h2; omega
    | ok s' =>
      simp only [hJ] at h2
      by_cases hc : devCount cfg s' = devCount cfg s
      · simp only [oracle, hp, ↓reduceIte, hJ, hc]
        exact oracle_stable J evs n (k + 1) s' (by omega) h2 m
      · by_cases hl : evs.length ≤ devCount cfg s
        · simp only [oracle, hp, ↓reduceIte, hJ, hc, hl]
        · simp only [oracle, hp, ↓reduceIte, hJ, hc, hl]
          have := fstep_devCount_cases (cfg := cfg.withInput (J k)) hJ
          exact oracle_stable J evs n (k + 1) s'
            (by rcases this with e | e
                · exact absurd e hc
                · have e' : devCount cfg s' = devCount cfg s + 1 := e
                  omega) h2 m

/-- The run of the machine with an input that answers as `oracle` does the
reads the run `trun` passes is that run. -/
theorem frun_of_oracle (J : Nat → Input) (I : Input) : ∀ (n k : Nat) (s : State),
    (∀ evs, devCount cfg s ≤ evs.length → evs.length < devCount cfg (tlast cfg J k n s) →
      I evs = oracle cfg J k n s evs) →
    frun (cfg.withInput I) n s = trun cfg J k n s
  | 0, _, _, _ => rfl
  | n + 1, k, s, h => by
    rw [frun_withInput_succ]
    by_cases hp : s.pc = cfg.halt
    · simp only [trun, hp, ↓reduceIte]
    simp only [tlast, hp, ↓reduceIte] at h
    cases hJ : fstep (cfg.withInput (J k)) s with
    | error f => simp only [trun, hp, ↓reduceIte, hJ, fstep_error (J k) I hJ]
    | ok s' =>
      simp only [hJ] at h
      have hmono : devCount cfg s ≤ devCount cfg s' := fstep_devCount (cfg := cfg.withInput (J k)) hJ
      have hlast := tlast_devCount (cfg := cfg) J n (k + 1) s'
      have hstep : fstep (cfg.withInput I) s = .ok s' := by
        rcases fstep_input (J k) I s with he | he
        · rw [← he]; exact hJ
        · have hne : devCount cfg s' ≠ devCount cfg s := by have := he s' hJ; omega
          rw [← hJ]
          refine fstep_congr fun a sz => ?_
          have hlen : (deviceEvents cfg.platform s.events.reverse).length = devCount cfg s := rfl
          rw [h _ (by rw [hlen]; exact Nat.le_refl _) (by have := he s' hJ; omega)]
          simp only [oracle, hp, ↓reduceIte, hJ, hne]
          simp only [devCount, Nat.le_refl, ↓reduceIte]
      simp only [trun, hp, ↓reduceIte, hJ, hstep]
      refine frun_of_oracle J I n (k + 1) s' fun evs h1 h2 => ?_
      rw [h evs (by omega) h2]
      by_cases hc : devCount cfg s' = devCount cfg s
      · simp only [oracle, hp, ↓reduceIte, hJ, hc]
      · have hlt : ¬ evs.length ≤ devCount cfg s := by omega
        simp only [oracle, hp, ↓reduceIte, hJ, hc, hlt]

open Classical in
variable (cfg) in
/-- One input for the whole run from `s` in which step `k` takes its
device reads from `J k`: a list of device events that the run passes
after some number of steps is answered by the input for that many
(`oracle`); which number does not matter (`oracle_stable`). A list the
run never passes is never asked for. -/
noncomputable def limit (J : Nat → Input) (s : State) : Input := fun evs =>
  if h : ∃ n, evs.length < devCount cfg (tlast cfg J 0 n s) then oracle cfg J 0 (choose h) s evs
  else J 0 evs

/-- **A device that changes with time is a platform input, for a run of
any length.** With the one input `limit cfg J s`, the machine runs from
`s` as the run in which step `k` takes its device reads from `J k`, for
every number of steps. -/
theorem frun_limit (J : Nat → Input) (s : State) (n : Nat) :
    frun (cfg.withInput (limit cfg J s)) n s = trun cfg J 0 n s := by
  refine frun_of_oracle J _ n 0 s fun evs h1 h2 => ?_
  have h : ∃ n, evs.length < devCount cfg (tlast cfg J 0 n s) := ⟨n, h2⟩
  have hc := Classical.choose_spec h
  simp only [limit, h, ↓reduceDIte]
  rcases Nat.le_total (Classical.choose h) n with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]
    exact (oracle_stable J evs _ 0 s h1 hc d).symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]
    exact oracle_stable J evs n 0 s h1 h2 d

end safecc.Rv
