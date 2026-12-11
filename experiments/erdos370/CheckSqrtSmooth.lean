import ErdosSwarm

/-!
# Checks for Erdős #370

The literal FC statement, the `Results` export, the smallest instance `n = 63`
(`63 = 3²·7` with `7 < √63`, `64 = 2⁶` with `2 < 8`), and the axiom lists.
-/

open ErdosSwarm.Erdos370

/-- The literal FC statement. -/
example : { n | Nat.maxPrimeFac n < √n ∧ Nat.maxPrimeFac (n + 1) < √(n + 1) }.Infinite :=
  ErdosSwarm.Results.erdos_370

example : type_of% @_root_.Erdos370.erdos_370 := ErdosSwarm.Erdos370.erdos_370

/-- The smallest instance: `n = 63`. -/
example : 63 ∈ { n | Nat.maxPrimeFac n < √n ∧ Nat.maxPrimeFac (n + 1) < √(n + 1) } := by
  have h63 : Nat.maxPrimeFac 63 = 7 := by decide +kernel
  have h64 : Nat.maxPrimeFac 64 = 2 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [h63, Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [show (63 + 1 : ℕ) = 64 from rfl, h64, Real.lt_sqrt (by norm_num)]
    norm_num

/-- No `n < 63` works, so `63` is the smallest instance. -/
example : ∀ n < 63,
    n ∉ { n : ℕ | Nat.maxPrimeFac n < √n ∧ Nat.maxPrimeFac (n + 1) < √(n + 1) } := by
  have key : ∀ n < 63, ¬ (Nat.maxPrimeFac n ^ 2 < n ∧ Nat.maxPrimeFac (n + 1) ^ 2 < n + 1) := by
    decide +kernel
  rintro n hn ⟨h1, h2⟩
  rw [Real.lt_sqrt (by positivity)] at h1 h2
  exact key n hn ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- info: 'ErdosSwarm.Erdos370.erdos_370' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos370.erdos_370

/-- info: 'ErdosSwarm.Results.erdos_370' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_370

/-- info: 'ErdosSwarm.Erdos370.lt_sqrt_of_F_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_sqrt_of_F_le
