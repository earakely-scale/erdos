import FormalConjectures.ErdosProblems.«673»

/-!
# Erdős Problem 673: Tao's two-sided bound on `G n`

Write `1 = d₁ < ⋯ < d_τ = n` for the divisors of `n` and `G n = ∑_{i<τ} dᵢ / dᵢ₊₁`
(FC: `Erdos673.G`, with `dᵢ₊₁ = Nat.nth (· ∣ n) i`).

* Upper bound: each of the `τ(n) - 1` ratios is at most `1`, so `G n ≤ τ(n)`.
* Lower bound: let `m ∣ n` with `m > 1`. For each divisor `e` of `n / m`, both `e` and `e * m`
  divide `n`, so the divisor of `n` that follows `e` is at most `e * m` and the ratio at `e`
  is at least `1 / m`. Different `e` give different positions, so `τ(n / m) / m ≤ G n`.
-/

open _root_.Erdos673

namespace ErdosSwarm.Erdos673

/-- For `n > 0` the divisors of `n` form a finite set. -/
lemma finite_dvd {n : ℕ} (hn : 0 < n) : (Set.ofPred (· ∣ n)).Finite :=
  (Set.finite_Iic n).subset fun _ hx => Set.mem_Iic.2 (Nat.le_of_dvd hn hx)

lemma card_toFinset_dvd {n : ℕ} (hn : 0 < n) :
    (finite_dvd hn).toFinset.card = n.divisors.card := by
  congr 1
  ext x
  rw [Set.Finite.mem_toFinset, Nat.mem_divisors]
  exact ⟨fun h => ⟨h, hn.ne'⟩, fun h => h.1⟩

/-- `G n` as a sum over `Finset.range`. -/
lemma G_eq_sum_range (n : ℕ) : G n = ∑ i ∈ Finset.range (n.divisors.card - 1),
    (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) := by
  unfold G
  rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1))]

/-- Upper bound: `G n ≤ τ(n)`. -/
theorem G_le_card_divisors (n : ℕ) : G n ≤ n.divisors.card := by
  rw [G_eq_sum_range]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf := finite_dvd hn
  have hc := card_toFinset_dvd hn
  calc _ ≤ ∑ _i ∈ Finset.range (n.divisors.card - 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : i + 1 < hf.toFinset.card := by omega
        have hpos : 0 < Nat.nth (· ∣ n) (i + 1) :=
          Nat.pos_of_dvd_of_pos (Nat.nth_mem_of_lt_card (p := (· ∣ n)) hf h1) hn
        have hle : Nat.nth (· ∣ n) i ≤ Nat.nth (· ∣ n) (i + 1) :=
          Nat.nth_le_nth_of_lt_card hf (Nat.le_succ i) h1
        rw [div_le_one (by exact_mod_cast hpos)]
        exact_mod_cast hle
    _ ≤ _ := by simp

/-- Lower bound: `τ(n / m) / m ≤ G n` for `m ∣ n`, `m > 1`. -/
theorem card_divisors_div_le_G {n m : ℕ} (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n := by
  have hf := finite_dvd hn
  have hc := card_toFinset_dvd hn
  rw [G_eq_sum_range]
  set f : ℕ → ℝ := fun i => (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) with hfdef
  have hdvd : ∀ e ∈ (n / m).divisors, e ∣ n := fun e he =>
    (Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd hmn)
  have key : ∀ e ∈ (n / m).divisors, Nat.count (· ∣ n) e < n.divisors.card - 1 ∧
      (1 : ℝ) / m ≤ f (Nat.count (· ∣ n) e) := by
    intro e he
    have hen : e ∣ n := hdvd e he
    have hemn : e * m ∣ n := by
      rw [mul_comm]; exact Nat.mul_dvd_of_dvd_div hmn (Nat.dvd_of_mem_divisors he)
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hen hn
    have hlt : e < e * m := by nlinarith
    have h1 : Nat.count (· ∣ n) e < Nat.count (· ∣ n) (e * m) := Nat.count_strict_mono hen hlt
    have h2 : Nat.count (· ∣ n) (e * m) < hf.toFinset.card := Nat.count_lt_card hf hemn
    refine ⟨by omega, ?_⟩
    simp only [hfdef]
    rw [Nat.nth_count (p := (· ∣ n)) hen]
    have h3 : Nat.nth (· ∣ n) (Nat.count (· ∣ n) e + 1) ≤ e * m :=
      calc _ ≤ Nat.nth (· ∣ n) (Nat.count (· ∣ n) (e * m)) := Nat.nth_le_nth_of_lt_card hf h1 h2
        _ = e * m := Nat.nth_count (p := (· ∣ n)) hemn
    have h4 : 0 < Nat.nth (· ∣ n) (Nat.count (· ∣ n) e + 1) :=
      Nat.pos_of_dvd_of_pos (Nat.nth_mem_of_lt_card (p := (· ∣ n)) hf (by omega)) hn
    have h3' : ((Nat.nth (· ∣ n) (Nat.count (· ∣ n) e + 1) : ℕ) : ℝ) ≤ (e : ℝ) * m := by
      exact_mod_cast h3
    have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ hm' (by exact_mod_cast h4)]
    linarith
  calc ((n / m).divisors.card : ℝ) / m = ∑ _e ∈ (n / m).divisors, (1 : ℝ) / m := by
        simp [div_eq_mul_inv]
    _ ≤ ∑ e ∈ (n / m).divisors, f (Nat.count (· ∣ n) e) :=
        Finset.sum_le_sum fun e he => (key e he).2
    _ = ∑ j ∈ (n / m).divisors.image (Nat.count (· ∣ n)), f j := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        calc a = Nat.nth (· ∣ n) (Nat.count (· ∣ n) a) := (Nat.nth_count (p := (· ∣ n)) (hdvd a ha)).symm
          _ = Nat.nth (· ∣ n) (Nat.count (· ∣ n) b) := by rw [hab]
          _ = b := Nat.nth_count (p := (· ∣ n)) (hdvd b hb)
    _ ≤ ∑ j ∈ Finset.range (n.divisors.card - 1), f j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
          exact Finset.mem_range.2 (key e he).1
        · intro i _ _
          simp only [hfdef]
          positivity

/-- Tao's observation, the FC statement `Erdos673.erdos_673.variants.tao`. -/
theorem tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card :=
  ⟨card_divisors_div_le_G hn hm hmn, G_le_card_divisors n⟩

end ErdosSwarm.Erdos673
