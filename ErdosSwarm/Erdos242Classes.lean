import FormalConjectures.ErdosProblems.«242»

/-!
# Erdős #242 (Erdős–Straus): `4/n = 1/x + 1/y + 1/z` for every `n > 2` with `n % 24 ≠ 1`

FC `Erdos242.erdos_242` (open) asks for `1 ≤ x < y < z` with `4/n = 1/x + 1/y + 1/z` for every
`n > 2`. This file proves it outside the residue class `1 mod 24`, by five classical identities.
Each one gives three distinct denominators:

* `n = 2m` (`m ≥ 2`): `4/n = 1/m + 1/(m+1) + 1/(m(m+1))`.
* `n = 4k+3`: with `N = n(k+1)`, `4/n = 1/(k+1) + 1/(N+1) + 1/(N(N+1))`.
* `n = 8k+5`: `4/n = 1/(2k+2) + 1/(n(k+1)) + 1/(2n(k+1))`.
* `n = 3j+2` (`j ≥ 1`): `4/n = 1/(j+1) + 1/n + 1/(n(j+1))`.
* `n = 3m`: `4/n = 1/m + 1/(4m) + 1/(12m)` (the scaled `4/3 = 1 + 1/4 + 1/12`).

An odd `n` that is not `3 mod 4` is `1 mod 4`, and it is `1 or 5 mod 8`. If it is `1 mod 8`
and not `0` or `2 mod 3`, then it is `1 mod 24`.

* `erdos_242_of_mod_24`: the FC body for `n > 2`, `n % 24 ≠ 1`.
* `erdos_242_type_of`: the same as `type_of% Erdos242.erdos_242 n`.
-/

namespace ErdosSwarm.Erdos242Classes

/-- The FC body of `erdos_242` at `n`, without the hypothesis `2 < n`. -/
def ES (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- `N + 1 < N(N+1)` for `N ≥ 2`. -/
theorem succ_lt_mul_succ (N : ℕ) (hN : 2 ≤ N) : N + 1 < N * (N + 1) := by
  nlinarith

/-- `n = 2m`, `m ≥ 2`: `4/n = 1/m + 1/(m+1) + 1/(m(m+1))`. -/
theorem es_even (m : ℕ) (hm : 2 ≤ m) : ES (2 * m) := by
  refine ⟨m, m + 1, m * (m + 1), by omega, by omega, by nlinarith, ?_⟩
  have h0 : (m : ℚ) ≠ 0 := by positivity
  have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 4k+3`: with `N = n(k+1)`, `4/n = 1/(k+1) + 1/(N+1) + 1/(N(N+1))`. -/
theorem es_three_mod_four (k : ℕ) : ES (4 * k + 3) := by
  refine ⟨k + 1, (4 * k + 3) * (k + 1) + 1, ((4 * k + 3) * (k + 1)) * ((4 * k + 3) * (k + 1) + 1),
    by omega, by nlinarith, succ_lt_mul_succ _ (by nlinarith), ?_⟩
  have h0 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  have h2 : ((4 * (k : ℚ) + 3) * (k + 1) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 8k+5`: `4/n = 1/(2k+2) + 1/(n(k+1)) + 1/(2n(k+1))`. -/
theorem es_five_mod_eight (k : ℕ) : ES (8 * k + 5) := by
  refine ⟨2 * k + 2, (8 * k + 5) * (k + 1), 2 * ((8 * k + 5) * (k + 1)),
    by omega, by nlinarith, by nlinarith, ?_⟩
  have h0 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (8 * (k : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 3j+2`, `j ≥ 1`: `4/n = 1/(j+1) + 1/n + 1/(n(j+1))`. -/
theorem es_two_mod_three (j : ℕ) (hj : 1 ≤ j) : ES (3 * j + 2) := by
  refine ⟨j + 1, 3 * j + 2, (3 * j + 2) * (j + 1), by omega, by omega, by nlinarith, ?_⟩
  have h0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (3 * (j : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 3m`, `m ≥ 1`: `4/n = 1/m + 1/(4m) + 1/(12m)`. -/
theorem es_three_dvd (m : ℕ) (hm : 1 ≤ m) : ES (3 * m) := by
  refine ⟨m, 4 * m, 12 * m, hm, by omega, by omega, ?_⟩
  have h0 : (m : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Erdős #242 outside `1 mod 24`.** For every `n > 2` with `n % 24 ≠ 1` there are
`1 ≤ x < y < z` with `4/n = 1/x + 1/y + 1/z`. -/
theorem erdos_242_of_mod_24 (n : ℕ) (hn : 2 < n) (h24 : n % 24 ≠ 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  show ES n
  by_cases h2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact es_even m (by omega)
  by_cases h4 : n % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    exact es_three_mod_four k
  by_cases h8 : n % 8 = 5
  · obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 5 := ⟨n / 8, by omega⟩
    exact es_five_mod_eight k
  by_cases h3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    exact es_three_dvd m (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, n = 3 * j + 2 := ⟨n / 3, by omega⟩
  exact es_two_mod_three j (by omega)

/-- `erdos_242_of_mod_24` stated with FC's own statement through `type_of%`. -/
theorem erdos_242_type_of (n : ℕ) (h24 : n % 24 ≠ 1) :
    type_of% (_root_.Erdos242.erdos_242 n) :=
  fun hn => erdos_242_of_mod_24 n hn h24

/- Mordell's classes modulo 840. -/

/-- `n = 5m`: `4/n = 1/(2m) + 1/(4m) + 1/(20m)` (the scaled `4/5 = 1/2 + 1/4 + 1/20`). -/
theorem es_five_dvd (m : ℕ) (hm : 1 ≤ m) : ES (5 * m) := by
  refine ⟨2 * m, 4 * m, 20 * m, by omega, by omega, by omega, ?_⟩
  have h0 : (m : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 7m`: `4/n = 1/(2m) + 1/(21m) + 1/(42m)` (the scaled `4/7 = 1/2 + 1/21 + 1/42`). -/
theorem es_seven_dvd (m : ℕ) (hm : 1 ≤ m) : ES (7 * m) := by
  refine ⟨2 * m, 21 * m, 42 * m, by omega, by omega, by omega, ?_⟩
  have h0 : (m : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 40j+33`: `4/n = 1/(10(j+1)) + 1/(2n(j+1)) + 1/(5n(j+1))`. -/
theorem es_33_mod_40 (j : ℕ) : ES (40 * j + 33) := by
  refine ⟨10 * (j + 1), 2 * (40 * j + 33) * (j + 1), 5 * (40 * j + 33) * (j + 1),
    by omega, by nlinarith, by nlinarith, ?_⟩
  have h0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (40 * (j : ℚ) + 33) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 120j+97`: `4/n = 1/(30j+28) + 1/(n(2j+2)) + 1/(n(30j+28)(j+1))`. -/
theorem es_97_mod_120 (j : ℕ) : ES (120 * j + 97) := by
  refine ⟨30 * j + 28, (120 * j + 97) * (2 * j + 2), (120 * j + 97) * ((30 * j + 28) * (j + 1)),
    by omega, by nlinarith, mul_lt_mul_of_pos_left (by nlinarith) (by omega), ?_⟩
  have h0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (120 * (j : ℚ) + 97) ≠ 0 := by positivity
  have h2 : (30 * (j : ℚ) + 28) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 28j+17`: `4/n = 1/(7j+6) + 1/(n(j+1)) + 1/(n(7j+6)(j+1))`. -/
theorem es_17_mod_28 (j : ℕ) : ES (28 * j + 17) := by
  refine ⟨7 * j + 6, (28 * j + 17) * (j + 1), (28 * j + 17) * ((7 * j + 6) * (j + 1)),
    by omega, by nlinarith, mul_lt_mul_of_pos_left (by nlinarith) (by omega), ?_⟩
  have h0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (28 * (j : ℚ) + 17) ≠ 0 := by positivity
  have h2 : (7 * (j : ℚ) + 6) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 56j+41`: `4/n = 1/(14j+12) + 1/(n(2j+2)) + 1/(n(14j+12)(j+1))`. -/
theorem es_41_mod_56 (j : ℕ) : ES (56 * j + 41) := by
  refine ⟨14 * j + 12, (56 * j + 41) * (2 * j + 2), (56 * j + 41) * ((14 * j + 12) * (j + 1)),
    by omega, by nlinarith, mul_lt_mul_of_pos_left (by nlinarith) (by omega), ?_⟩
  have h0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (56 * (j : ℚ) + 41) ≠ 0 := by positivity
  have h2 : (14 * (j : ℚ) + 12) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `n = 7j+5`, `j ≥ 2`: `4/n = 1/(2(j+1)) + 1/(2n) + 1/(n(j+1))`. -/
theorem es_five_mod_seven (j : ℕ) (hj : 2 ≤ j) : ES (7 * j + 5) := by
  refine ⟨2 * (j + 1), 2 * (7 * j + 5), (7 * j + 5) * (j + 1),
    by omega, by omega, by nlinarith, ?_⟩
  have h0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h1 : (7 * (j : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Erdős #242 outside Mordell's six classes.** For every `n > 2` whose residue mod `840` is not
one of the squares `1, 121, 169, 289, 361, 529` there are `1 ≤ x < y < z` with
`4/n = 1/x + 1/y + 1/z`. -/
theorem erdos_242_of_mod_840 (n : ℕ) (hn : 2 < n)
    (h840 : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h840
  by_cases h24 : n % 24 ≠ 1
  · exact erdos_242_of_mod_24 n hn h24
  show ES n
  by_cases h5 : n % 5 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 * m := ⟨n / 5, by omega⟩
    exact es_five_dvd m (by omega)
  by_cases h53 : n % 5 = 3
  · obtain ⟨j, rfl⟩ : ∃ j, n = 40 * j + 33 := ⟨n / 40, by omega⟩
    exact es_33_mod_40 j
  by_cases h52 : n % 5 = 2
  · obtain ⟨j, rfl⟩ : ∃ j, n = 120 * j + 97 := ⟨n / 120, by omega⟩
    exact es_97_mod_120 j
  by_cases h7 : n % 7 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    exact es_seven_dvd m (by omega)
  by_cases h73 : n % 7 = 3
  · obtain ⟨j, rfl⟩ : ∃ j, n = 28 * j + 17 := ⟨n / 28, by omega⟩
    exact es_17_mod_28 j
  by_cases h76 : n % 7 = 6
  · obtain ⟨j, rfl⟩ : ∃ j, n = 56 * j + 41 := ⟨n / 56, by omega⟩
    exact es_41_mod_56 j
  by_cases h75 : n % 7 = 5
  · obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 5 := ⟨n / 7, by omega⟩
    exact es_five_mod_seven j (by omega)
  exfalso
  have h24' : n % 24 = 1 := not_not.1 h24
  have ha : n % 5 = 1 ∨ n % 5 = 4 := by omega
  have hb : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
  clear h5 h53 h52 h7 h73 h76 h75 h24
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h840
  rcases ha with ha | ha <;> rcases hb with hb | hb | hb <;> omega

/-- `erdos_242_of_mod_840` stated with FC's own statement through `type_of%`. -/
theorem erdos_242_type_of_mod_840 (n : ℕ)
    (h840 : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    type_of% (_root_.Erdos242.erdos_242 n) :=
  fun hn => erdos_242_of_mod_840 n hn h840

end ErdosSwarm.Erdos242Classes
