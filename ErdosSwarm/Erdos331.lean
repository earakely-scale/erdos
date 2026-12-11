import FormalConjectures.ErdosProblems.«331»

/-!
# Erdős Problem 331: Ruzsa's counterexample

`A = EvenDigits` is the set of numbers whose base-4 digits are all `0` or `1` (binary digits only in
even places). `B = OddDigits` is the set of numbers whose base-4 digits are all `0` or `2` (binary
digits only in odd places).

* `unique_rep`: every `s` has at most one representation `s = a + b` with `a ∈ A`, `b ∈ B`. By
  strong induction on `s`: the last base-4 digit of `s` is `a % 4 + b % 4 ≤ 3`, which determines
  `a % 4`, and `s / 4 = a / 4 + b / 4` with `a / 4 ∈ A`, `b / 4 ∈ B`.
* `pow_le_count_evenDigits`, `pow_le_count_oddDigits`: below `4 ^ m` there are at least `2 ^ m`
  elements of `A` (resp. `B`), via the injection `(x, r) ↦ 4 x + r`.
* `sqrt_le_count_evenDigits`, `sqrt_le_count_oddDigits`: `√n ≤ 2 · |A ∩ [0, n)|` for `n ≥ 1`,
  hence the two `IsBigO` hypotheses.
* `erdos_331`: the FC statement, by `type_of%`. The solution set
  `{a₁ + b₂ = a₂ + b₁, a₁ ≠ a₂}` is empty, so it is not infinite.
-/

namespace ErdosSwarm.Erdos331

open Nat Filter Asymptotics

/-- Numbers whose base-4 digits are all `0` or `1`. -/
def EvenDigits : Set ℕ := {n | ∀ j, n / 4 ^ j % 4 ≤ 1}

/-- Numbers whose base-4 digits are all `0` or `2`. -/
def OddDigits : Set ℕ := {n | ∀ j, n / 4 ^ j % 4 = 0 ∨ n / 4 ^ j % 4 = 2}

theorem div_four_div_pow (n j : ℕ) : n / 4 / 4 ^ j = n / 4 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem EvenDigits.mod_four {n : ℕ} (h : n ∈ EvenDigits) : n % 4 ≤ 1 := by
  simpa using h 0

theorem OddDigits.mod_four {n : ℕ} (h : n ∈ OddDigits) : n % 4 = 0 ∨ n % 4 = 2 := by
  simpa using h 0

theorem EvenDigits.div_four {n : ℕ} (h : n ∈ EvenDigits) : n / 4 ∈ EvenDigits := fun j => by
  rw [div_four_div_pow]
  exact h (j + 1)

theorem OddDigits.div_four {n : ℕ} (h : n ∈ OddDigits) : n / 4 ∈ OddDigits := fun j => by
  rw [div_four_div_pow]
  exact h (j + 1)

theorem EvenDigits.four_mul_add {x r : ℕ} (hx : x ∈ EvenDigits) (hr : r ≤ 1) :
    4 * x + r ∈ EvenDigits := by
  intro j
  cases j with
  | zero => simp only [pow_zero, Nat.div_one]; omega
  | succ j =>
    rw [← div_four_div_pow, show (4 * x + r) / 4 = x by omega]
    exact hx j

theorem OddDigits.four_mul_add {x r : ℕ} (hx : x ∈ OddDigits) (hr : r = 0 ∨ r = 2) :
    4 * x + r ∈ OddDigits := by
  intro j
  cases j with
  | zero => simp only [pow_zero, Nat.div_one]; omega
  | succ j =>
    rw [← div_four_div_pow, show (4 * x + r) / 4 = x by omega]
    exact hx j

/-- **Unique representation.** If `a₁ + b₁ = a₂ + b₂` with `aᵢ ∈ EvenDigits` and
`bᵢ ∈ OddDigits`, then `a₁ = a₂`. -/
theorem unique_rep (s : ℕ) :
    ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ ∈ EvenDigits → b₁ ∈ OddDigits → a₂ ∈ EvenDigits → b₂ ∈ OddDigits →
      a₁ + b₁ = s → a₂ + b₂ = s → a₁ = a₂ := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h₁ h₂
    have r₁ := EvenDigits.mod_four ha₁
    have r₂ := EvenDigits.mod_four ha₂
    have r₃ := OddDigits.mod_four hb₁
    have r₄ := OddDigits.mod_four hb₂
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · omega
    have e := ih (s / 4) (by omega) (a₁ / 4) (b₁ / 4) (a₂ / 4) (b₂ / 4)
      (EvenDigits.div_four ha₁) (OddDigits.div_four hb₁) (EvenDigits.div_four ha₂)
      (OddDigits.div_four hb₂) (by omega) (by omega)
    omega

/-- At least `2 ^ m` elements of `EvenDigits` lie below `4 ^ m`. -/
theorem pow_le_count_evenDigits {_ : DecidablePred (· ∈ EvenDigits)} (m : ℕ) :
    2 ^ m ≤ count (· ∈ EvenDigits) (4 ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, count_one]
    simp [EvenDigits]
  | succ m ih =>
    rw [count_eq_card_filter_range] at ih ⊢
    set s := (Finset.range (4 ^ m)).filter (· ∈ EvenDigits)
    have hcard : (s ×ˢ Finset.range 2).card ≤
        ((Finset.range (4 ^ (m + 1))).filter (· ∈ EvenDigits)).card := by
      refine Finset.card_le_card_of_injOn (fun p => 4 * p.1 + p.2) ?_ ?_
      · intro p hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, s, Finset.mem_filter,
          Finset.mem_range] at hp
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨by rw [pow_succ]; omega, EvenDigits.four_mul_add hp.1.2 (by omega)⟩
      · intro p hp q hq hpq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
        simp only at hpq
        exact Prod.ext (by omega) (by omega)
    rw [Finset.card_product, Finset.card_range] at hcard
    rw [pow_succ]
    omega

/-- At least `2 ^ m` elements of `OddDigits` lie below `4 ^ m`. -/
theorem pow_le_count_oddDigits {_ : DecidablePred (· ∈ OddDigits)} (m : ℕ) :
    2 ^ m ≤ count (· ∈ OddDigits) (4 ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, count_one]
    simp [OddDigits]
  | succ m ih =>
    rw [count_eq_card_filter_range] at ih ⊢
    set s := (Finset.range (4 ^ m)).filter (· ∈ OddDigits)
    have hcard : (s ×ˢ Finset.range 2).card ≤
        ((Finset.range (4 ^ (m + 1))).filter (· ∈ OddDigits)).card := by
      refine Finset.card_le_card_of_injOn (fun p => 4 * p.1 + 2 * p.2) ?_ ?_
      · intro p hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, s, Finset.mem_filter,
          Finset.mem_range] at hp
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨by rw [pow_succ]; omega, OddDigits.four_mul_add hp.1.2 (by omega)⟩
      · intro p hp q hq hpq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
        simp only at hpq
        exact Prod.ext (by omega) (by omega)
    rw [Finset.card_product, Finset.card_range] at hcard
    rw [pow_succ]
    omega

/-- From `2 ^ m ≤ count (4 ^ m)` for all `m`: `√n ≤ 2 · count n` for `n ≥ 1`. -/
theorem sqrt_le_two_mul_count {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ m, 2 ^ m ≤ count p (4 ^ m)) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n ≤ 2 * (count p n : ℝ) := by
  set m := Nat.log 4 n
  have h1 : 4 ^ m ≤ n := Nat.pow_log_le_self 4 (by omega)
  have h2 : n < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : 2 ^ m ≤ count p n := (hp m).trans (count_monotone p h1)
  have h4 : Real.sqrt n ≤ 2 ^ (m + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (n : ℝ) ≤ 4 ^ (m + 1) := by exact_mod_cast h2.le
    calc (n : ℝ) ≤ 4 ^ (m + 1) := this
      _ = ((2 : ℝ) ^ (m + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : ((2 ^ m : ℕ) : ℝ) ≤ (count p n : ℝ) := by exact_mod_cast h3
  push_cast at h5
  calc Real.sqrt n ≤ 2 ^ (m + 1) := h4
    _ = 2 * 2 ^ m := by ring
    _ ≤ 2 * (count p n : ℝ) := by linarith

/-- `n ^ (1/2) = O(count p n)` from the dyadic lower bound. -/
theorem isBigO_of_pow_le_count {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ m, 2 ^ m ≤ count p (4 ^ m)) :
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count p n : ℝ)) := by
  refine IsBigO.of_bound 2 (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast, ← Real.sqrt_eq_rpow]
  exact sqrt_le_two_mul_count hp hn

theorem isBigO_evenDigits {_ : DecidablePred (· ∈ EvenDigits)} :
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
      (fun (n : ℕ) ↦ (count (· ∈ EvenDigits) n : ℝ)) :=
  isBigO_of_pow_le_count pow_le_count_evenDigits

theorem isBigO_oddDigits {_ : DecidablePred (· ∈ OddDigits)} :
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
      (fun (n : ℕ) ↦ (count (· ∈ OddDigits) n : ℝ)) :=
  isBigO_of_pow_le_count pow_le_count_oddDigits

/-- The solution set for Ruzsa's pair is empty. -/
theorem solutions_eq_empty :
    { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ EvenDigits ∧ a₂ ∈ EvenDigits ∧ b₁ ∈ OddDigits ∧ b₂ ∈ OddDigits ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ } = ∅ := by
  ext ⟨a₁, a₂, b₁, b₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ha₁, ha₂, hb₁, hb₂, hne, heq⟩
  exact hne (unique_rep _ a₁ b₂ a₂ b₁ ha₁ hb₂ ha₂ hb₁ rfl heq.symm)

/-- **Erdős #331** (Ruzsa): two sets with `≫ √N` elements up to `N` and only finitely many
(in fact no) solutions to `a₁ - a₂ = b₁ - b₂ ≠ 0`. -/
theorem erdos_331 : type_of% @_root_.Erdos331.erdos_331 := by
  intro h
  have hinf := h EvenDigits OddDigits isBigO_evenDigits isBigO_oddDigits
  rw [solutions_eq_empty] at hinf
  exact hinf Set.finite_empty

end ErdosSwarm.Erdos331
