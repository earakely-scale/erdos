import ErdosSwarm.Erdos28HighRepDensity
import ErdosSwarm.Erdos28LocalMesh

/-!
# Lower density of sums with four ordered representations

For a cofinite additive basis with representation cap `M`, divide a cutoff `X`
into six blocks of length `m = X / 6` and a remainder. For every sufficiently
large `X`, one of the first three endpoints `N` has more than `(3/2)√N` elements
of the basis below it. The prefix collision bound then counts fourfold sums below `2N ≤ X`.
The remainder contributes at most five to the count inequality.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- At every sufficiently large cutoff, the loss in transferring the dense-prefix
count is at most the remainder modulo six. -/
theorem eventually_four_le_sumRep_count_mod_six (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    ∀ᶠ X : ℕ in atTop,
      X ≤ 96 * (M + 1) ^ 2 * ((range X).filter (fun s => 4 ≤ sumRep A s)).card + X % 6 := by
  let H (Y : ℕ) := ((range Y).filter (fun s => 4 ≤ sumRep A s)).card
  have hH : Monotone H := fun _ _ h =>
    card_le_card (filter_subset_filter _ (range_mono h))
  have hdiv := Nat.tendsto_div_const_atTop (by decide : 6 ≠ 0)
  filter_upwards [hdiv.eventually (eventually_exists_three_halves_prefixCount A hA),
    hdiv.eventually (eventually_ge_atTop ((8 * (M + 1)) ^ 2))] with X hj hlarge
  obtain ⟨j, hj₁, hj₃, hdense⟩ := hj
  let N := j * (X / 6)
  have hlo : X / 6 ≤ N := Nat.le_mul_of_pos_left _ hj₁
  have hhi : N ≤ 3 * (X / 6) := Nat.mul_le_mul_right _ hj₃
  change (3 / 2 : ℝ) * Real.sqrt N < (prefixCount A N : ℝ) at hdense
  have hsquare := pow_le_pow_left₀ (by positivity) hdense.le 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsquare
  have hsize : (9 : ℝ) * N ≤ 4 * (prefixCount A N : ℝ) ^ 2 := by linarith only [hsquare]
  have hcount := four_le_sumRep_count_of_dense_prefix A M N (fun s _ => hM s)
    (hlarge.trans hlo) (by exact_mod_cast hsize)
  have hcountX : 2 * N ≤ 32 * (M + 1) ^ 2 * H X :=
    hcount.trans (Nat.mul_le_mul_left _ (hH (show 2 * N ≤ X by omega)))
  calc
    X ≤ 3 * (2 * N) + X % 6 := by omega
    _ ≤ 3 * (32 * (M + 1) ^ 2 * H X) + X % 6 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hcountX) _
    _ = 96 * (M + 1) ^ 2 * H X + X % 6 := by ring

/-- Every sufficiently large cutoff is bounded by `96(M+1)²` times the number
of sums below it with at least four ordered representations, plus five. -/
theorem eventually_four_le_sumRep_count (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    ∀ᶠ X : ℕ in atTop,
      X ≤ 96 * (M + 1) ^ 2 * ((range X).filter (fun s => 4 ≤ sumRep A s)).card + 5 := by
  filter_upwards [eventually_four_le_sumRep_count_mod_six A hA M hM] with X hX
  omega

/-- In a cofinite additive basis with representation cap `M`, the sums with at
least four ordered representations have lower natural density at least `1/(96(M+1)²)`. -/
theorem one_div_le_lowerDensity_four_le_sumRep (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    1 / (96 * ((M : ℝ) + 1) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  let B : Set ℕ := {s | 4 ≤ sumRep A s}
  let C : ℝ := 96 * ((M : ℝ) + 1) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim : Tendsto (fun X : ℕ => (1 - 5 / (X : ℝ)) / C) atTop (𝓝 (1 / C)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat 5)).div_const C
  apply hlim.liminf_eq.ge.trans
  apply liminf_le_liminf _ hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le atTop (B.partialDensity_le_one Set.univ))
  filter_upwards [eventually_four_le_sumRep_count A hA M hM, eventually_gt_atTop 0]
    with X hcount hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hc : (X : ℝ) ≤ C * (((range X).filter (fun s => 4 ≤ sumRep A s)).card : ℝ) + 5 := by
    dsimp [C]
    exact_mod_cast hcount
  simp only [← Set.ncard_coe_finset, coe_filter, mem_range] at hc
  change (X : ℝ) ≤ C * ((Set.Iio X ∩ B).ncard : ℝ) + 5 at hc
  change (1 - 5 / (X : ℝ)) / C ≤ B.partialDensity Set.univ X
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  apply (div_le_div_iff₀ hC hXpos).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hXpos.ne', Set.inter_comm, mul_comm _ C]
  linarith only [hc]

end ErdosSwarm.Erdos28
