import ErdosSwarm.Erdos530Gap93.Main93
import ErdosSwarm.Erdos530Gap93.Bernoulli
import ErdosSwarm.Erdos530Gap93.Final93

/-!
# Uniformly chosen `N`-element hosts at 93/100 (Erdős #530)

Everything here is about the finite interval host `host M = {1, …, M}` (`Finset.Icc 1 M`).
Two probability spaces appear, and they are kept apart:

* the independent deletion law `deletionLaw (host M) p`: every point of `host M` is deleted
  independently with probability `p`, and `survivors M ω` is what stays;
* the uniform fixed-size sample: an `N`-element subset of `host M` chosen uniformly, so a family
  `F` of `N`-subsets has probability `F.card / M.choose N`. This is a ratio of counts; no
  measure on `N`-subsets is defined.

The bridge is the equal-mass identity: under the deletion law every `k`-subset survives with the
same mass `(1-p)^k p^(M-k)` (`Erdos530Gap78.prob_retained_eq`), so for any family
`F ⊆ (host M).powersetCard k`

  `P[survivors ∈ F] = F.card / M.choose k · P[#survivors = k]`  (`prob_survivors_mem_eq_ratio`).

This holds for every `k`, including `k = 0` and `k > M` (then `F = ∅`), and for `F = ∅`.

With H1 (`exact_size_mass`: for `M = host93 N`, `P[#survivors = N] ≥ 1/(M+1)`) and H2
(`host_bounds`: an `N`-subset with a Sidon subset of size `≥ (93/100)√N` contains a Sidon
subset of size `target M`), a Bernoulli bound `(M+1)·P[large Sidon] < exp(−√M/10^10)` turns
into the fixed-size count `exceptional_hosts_lt_of_bernoulli`: among the `N`-subsets of
`host (host93 N)`, the fraction with a Sidon subset of size `≥ (93/100)√N` is
`< exp(−√(host93 N)/10^10)`.

The Bernoulli bound is `large_event_exp_of_edge_rows` with the unconditional edge rows
`Final93.edge_rows`, so the count `exceptional_hosts_lt` holds for every `N ≥ 2^332` with no
hypotheses.
-/

namespace ErdosSwarm.Erdos530Gap93.FixedSize

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open scoped Classical

noncomputable section

/-- Equal mass: under independent deletion with probability `p`, a family `F` of `k`-subsets
of the interval host `host M` survives with probability `F.card · (1-p)^k · p^(M-k)`. -/
theorem prob_survivors_mem (p : unitInterval) {M k : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} =
      F.card * ((1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k)) := by
  have hpre : {ω | survivors M ω ∈ F} = (survivors M) ⁻¹' (F : Set (Finset ℕ)) := rfl
  have hcard : (host M).card = M := by simp [host, Nat.card_Icc]
  calc
    _ = ∑ S ∈ F, (deletionLaw (host M) p).real ((survivors M) ⁻¹' {S}) := by
      rw [hpre]
      exact (sum_measureReal_preimage_singleton F
        (fun _ _ => (Set.toFinite _).measurableSet)).symm
    _ = ∑ _S ∈ F, (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hsub, hSk⟩ := mem_powersetCard.mp (hF hS)
      simpa only [survivors, Set.preimage, Set.mem_singleton_iff, hSk, hcard] using
        Erdos530Gap78.prob_retained_eq (Subset.rfl : host M ⊆ host M) hsub p
    _ = _ := by simp [nsmul_eq_mul]

/-- The survivor count is binomial: `P[#survivors = k] = C(M,k) (1-p)^k p^(M-k)`. -/
theorem prob_card_eq (p : unitInterval) (M k : ℕ) :
    (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} =
      M.choose k * ((1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k)) := by
  have hpre : {ω | (survivors M ω).card = k} = {ω | survivors M ω ∈ (host M).powersetCard k} := by
    ext ω
    exact (mem_powersetCard.trans (and_iff_right sdiff_subset)).symm
  rw [hpre, prob_survivors_mem p Subset.rfl, card_powersetCard]
  simp [host, Nat.card_Icc]

/-- The equal-mass identity in product form, for every `k` and every family of `k`-subsets. -/
theorem prob_survivors_mem_mul_choose (p : unitInterval) {M k : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} * M.choose k =
      F.card * (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} := by
  rw [prob_survivors_mem p hF, prob_card_eq]
  ring

/-- The equal-mass identity: the deletion probability of a family of `k`-subsets is its
uniform fixed-size probability `F.card / C(M,k)` times the exact-size mass. For `k > M` the
family is empty and both sides vanish. -/
theorem prob_survivors_mem_eq_ratio (p : unitInterval) {M k : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} =
      (F.card : ℝ) / M.choose k * (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} := by
  by_cases hk : k ≤ M
  · have hC : (M.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [div_mul_eq_mul_div, ← prob_survivors_mem_mul_choose p hF, mul_div_cancel_right₀ _ hC]
  · have hempty : (host M).powersetCard k = ∅ :=
      powersetCard_eq_empty.mpr (by simp [host, Nat.card_Icc]; omega)
    have hF0 : F = ∅ := subset_empty.mp (hempty ▸ hF)
    subst hF0
    simp

/-- The Bernoulli input: the large-Sidon event of the deletion law, with the factor `M+1` and an
exponential margin. -/
def BernoulliMargin : Prop :=
  ∀ {M : ℕ}, LargeHost M →
    ((M : ℝ) + 1) * (deletionLaw (host M) delta).real
      {ω | containsSidon (survivors M ω) (target M)} < Real.exp (-Real.sqrt M / 10 ^ 10)

/-- The fixed-size count from the Bernoulli input. Among the `N`-element subsets of the finite
interval host `host M = {1, …, M}`, `M = host93 N = ⌊N/q⌋`, the fraction that contain a Sidon
set of size at least `(93/100)√N` is below `exp(−√M/10^10)`. -/
theorem exceptional_hosts_lt_of_bernoulli (hB : BernoulliMargin) (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    ((((host (host93 N)).powersetCard N).filter fun B : Finset ℕ =>
        ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧ (93 / 100 : ℝ) * Real.sqrt N ≤ S.card).card : ℝ) /
      ((host93 N).choose N : ℝ) < Real.exp (-Real.sqrt (host93 N) / 10 ^ 10) := by
  set M := host93 N with hMdef
  set F := ((host M).powersetCard N).filter fun B : Finset ℕ =>
    ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧ (93 / 100 : ℝ) * Real.sqrt N ≤ S.card with hFdef
  set μ := deletionLaw (host M) delta with hμ
  obtain ⟨hL, -, hk⟩ := host_bounds N hN
  set w : ℝ := (1 - (delta : ℝ)) ^ N * (delta : ℝ) ^ (M - N) with hw
  -- every member of `F` contains a Sidon set of size `target M`
  have hsub : {ω | survivors M ω ∈ F} ⊆ {ω | containsSidon (survivors M ω) (target M)} := by
    intro ω hω
    have hω' : survivors M ω ∈ F := hω
    rw [hFdef, mem_filter] at hω'
    obtain ⟨-, S, hSB, hsid, hS⟩ := hω'
    have hc : (1 - (1 - kappa)) * Real.sqrt M ≤ S.card := by
      have : (1 - (1 - kappa)) * Real.sqrt M = kappa * m M := by ring
      rw [this]
      exact hk.trans hS
    have htS : target M ≤ S.card := Nat.ceil_le.mpr hc
    obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq htS
    exact ⟨T, hTS.trans hSB, Set.IsSidon.subset hsid hTS, hT⟩
  have h1 : (F.card : ℝ) * w ≤ μ.real {ω | containsSidon (survivors M ω) (target M)} := by
    rw [← prob_survivors_mem delta (filter_subset _ _)]
    exact measureReal_mono hsub (measure_ne_top _ _)
  have h2 : 1 ≤ ((M : ℝ) + 1) * ((M.choose N : ℝ) * w) := by
    have hm : 1 / ((M : ℝ) + 1) ≤ μ.real {ω | (survivors M ω).card = N} := exact_size_mass N
    rw [hμ, prob_card_eq, div_le_iff₀ (by positivity)] at hm
    linarith only [hm]
  have hC : (M.choose N : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at h2
    norm_num at h2
  have hw0 : 0 < w := by
    have : 0 < (delta : ℝ) := by norm_num [delta]
    have : 0 < 1 - (delta : ℝ) := by norm_num [delta]
    positivity
  have h3 := hB hL
  calc (F.card : ℝ) / M.choose N = (F.card : ℝ) / M.choose N * 1 := (mul_one _).symm
    _ ≤ (F.card : ℝ) / M.choose N * (((M : ℝ) + 1) * ((M.choose N : ℝ) * w)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((F.card : ℝ) * w) * ((M : ℝ) + 1) := by field_simp
    _ ≤ μ.real {ω | containsSidon (survivors M ω) (target M)} * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ < Real.exp (-Real.sqrt M / 10 ^ 10) := by linarith only [h3]

/-- The Bernoulli input holds unconditionally: `large_event_exp_of_edge_rows` with the edge
rows `Final93.edge_rows`. -/
theorem bernoulliMargin : BernoulliMargin := fun hm =>
  large_event_exp_of_edge_rows Final93.edge_rows hm

/-- **Fixed-size count at 93/100, unconditional.** For every `N ≥ 2^332`, among the
`N`-element subsets of the finite interval host `host M = {1, …, M}`, `M = host93 N`, the
fraction containing a Sidon set of size at least `(93/100)√N` is below `exp(−√M/10^10)`. -/
theorem exceptional_hosts_lt (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    ((((host (host93 N)).powersetCard N).filter fun B : Finset ℕ =>
        ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧ (93 / 100 : ℝ) * Real.sqrt N ≤ S.card).card : ℝ) /
      ((host93 N).choose N : ℝ) < Real.exp (-Real.sqrt (host93 N) / 10 ^ 10) :=
  exceptional_hosts_lt_of_bernoulli bernoulliMargin N hN

end

end ErdosSwarm.Erdos530Gap93.FixedSize
