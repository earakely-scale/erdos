import ErdosSwarm

/-! Checks for the count, lower density and endpoints of two-prime intervals. -/

open Filter Finset Real
open ErdosSwarm.Erdos5
open scoped Classical

example : ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ d > (0 : ℝ),
    (∀ᶠ X : ℕ in atTop, d * X < (((range X).filter fun x =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ p < q ∧ (q : ℝ) ≤ x + c * log x).card : ℝ)) ∧
    d ≤ (twoPrimeStarts c).lowerDensity Set.univ :=
  exists_twoPrimeStarts_bounds

example : ∃ c ∈ Set.Ioo (0 : ℝ) 1,
    0 < {x : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ p < q ∧
      (q : ℝ) ≤ x + c * log x}.lowerDensity Set.univ :=
  exists_lowerDensity_twoPrimeStarts_pos

example : ∃ d > (0 : ℝ), (∀ᶠ X : ℕ in atTop, d * X <
    (((range X).filter fun x => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ p < q ∧
      (q : ℝ) ≤ x + log x).card : ℝ)) ∧ 0 < (twoPrimeStarts 1).lowerDensity Set.univ := by
  obtain ⟨d, hd, hcount, hlower⟩ := twoPrimeStarts_one_bounds
  exact ⟨d, hd, by simpa only [twoPrimeStarts, Set.mem_ofPred_eq, one_mul] using hcount,
    hd.trans_le hlower⟩

example (c : ℝ) (x : ℕ) :
    x ∈ twoPrimeStarts c ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ p < q ∧ (q : ℝ) ≤ x + c * log x := Iff.rfl

private theorem three_lt_log_forty : 3 < log 40 := by
  have h : log ((2 : ℝ) ^ 5) ≤ log 40 := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

-- With c < 1, the interval (40, 43] includes the second prime at its right endpoint.
example : 3 / log 40 ∈ Set.Ioo (0 : ℝ) 1 ∧ 40 ∈ twoPrimeStarts (3 / log 40) := by
  have hlog : 0 < log 40 := log_pos (by norm_num)
  refine ⟨⟨by positivity, (div_lt_one hlog).mpr three_lt_log_forty⟩,
    41, 43, by decide, by decide, by decide, by decide, ?_⟩
  norm_num [div_mul_cancel₀ _ hlog.ne']

-- The interval (41, 43] has only one prime. Closing its left endpoint would count two.
example : 2 / log 41 ∈ Set.Ioo (0 : ℝ) 1 ∧ 41 ∉ twoPrimeStarts (2 / log 41) := by
  have hlog : 0 < log 41 := log_pos (by norm_num)
  have h : log 40 ≤ log 41 := log_le_log (by norm_num) (by norm_num)
  refine ⟨⟨by positivity, (div_lt_one hlog).mpr (by linarith [three_lt_log_forty])⟩, ?_⟩
  rintro ⟨p, q, hp, -, hxp, hpq, hend⟩
  norm_num [div_mul_cancel₀ _ hlog.ne'] at hend
  have hp42 : p = 42 := by omega
  exact (by decide : ¬ Nat.Prime 42) (hp42 ▸ hp)

#print axioms ErdosSwarm.Erdos5.exists_twoPrimeStarts_bounds
#print axioms ErdosSwarm.Erdos5.exists_lowerDensity_twoPrimeStarts_pos
#print axioms ErdosSwarm.Erdos5.twoPrimeStarts_one_bounds
