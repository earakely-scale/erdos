import ErdosSwarm

/-! Checks for both tails of the typical representation exponent of a radix digit basis
in Erdős #28, carries allowed. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

section

variable {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
  (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)

-- Upper tail: above the exponent, at least `n^β` representations is rare.
example {β : ℝ} (hβ : digitLogExponent q D < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 :=
  hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt hq hD hcover hβ

-- Lower tail: below the exponent, at most `n^α` representations is rare.
example {α : ℝ} (hα : 0 ≤ α) (hlt : α < digitLogExponent q D) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 :=
  hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent hq hD hcover hα hlt

end

-- The analytic implication for an arbitrary count `R ≥ 1`.
example {q : ℕ} {R : ℕ → ℕ} {τ β : ℝ} (hq : 1 < q) (hR : ∀ n, 1 ≤ R n)
    (hmean : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ range (q ^ k), Real.log (R n : ℝ) ≤ τ * (k * Real.log q) * (q : ℝ) ^ k)
    (hlow : ∀ α : ℝ, 0 ≤ α → α < τ → {n : ℕ | (R n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0)
    (hβ : τ < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (R n : ℝ)}.HasDensity 0 :=
  hasDensity_zero_rpow_le_of_sum_log_le hq hR hmean hlow hβ

-- Exponent zero: the constant count `R = 1` has mean `0`, the lower tail is vacuous, and
-- `n^β ≤ 1` is rare for every `β > 0`.
example {β : ℝ} (hβ : 0 < β) : {n : ℕ | (n : ℝ) ^ β ≤ ((1 : ℕ) : ℝ)}.HasDensity 0 :=
  hasDensity_zero_rpow_le_of_sum_log_le (q := 2) (R := fun _ => 1) (τ := 0) (by decide)
    (fun _ => le_rfl) (fun k _ => by simp) (fun _ hα h => absurd h (not_lt.mpr hα)) hβ

-- Binary digits `{0, 1}` carry (`1 + 1 = 2`). The exponent is at most one, so `n^β`
-- representations for any `β > 1` occur on a set of density zero.
example {β : ℝ} (hβ : 1 < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily 2 {0, 1}) n : ℝ)}.HasDensity 0 :=
  hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt (by decide) (by decide)
    (by decide) ((digitLogExponent_mem_Icc {0, 1} (by decide)).2.trans_lt hβ)

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_rpow_le_of_sum_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_rpow_le_of_sum_log_le

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_card_filter_log_ge_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_card_filter_log_ge_div_pow
